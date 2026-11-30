#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Mask = std::uint32_t;
using Word = std::uint64_t;
using Solutions = std::vector<std::vector<int>>;

__attribute__((always_inline)) inline int ctz32(Mask x) {
  return __builtin_ctz(x);
}

__attribute__((always_inline)) inline int ctz64(Word x) {
  return __builtin_ctzll(x);
}

__attribute__((always_inline)) inline int popcnt32(Mask x) {
  return __builtin_popcount(x);
}

__attribute__((always_inline)) inline Mask reverseMask(Mask m, int n) {
  m = ((m & 0x5555u) << 1) | ((m >> 1) & 0x5555u);
  m = ((m & 0x3333u) << 2) | ((m >> 2) & 0x3333u);
  m = ((m & 0x0f0fu) << 4) | ((m >> 4) & 0x0f0fu);
  return (((m & 255u) << 8) | (m >> 8)) >> (16 - n);
}

__attribute__((always_inline)) inline Mask nextSet(Mask set) {
  const Mask bit = set & (0u - set);
  const Mask carry = set + bit;
  return carry | (((carry ^ set) >> 2) >> ctz32(bit));
}

template <int N>
struct SmallD4Empty {
  static constexpr int M = N - 1;
  static constexpr Mask FULL = (1u << N) - 1u;
  static constexpr Mask HIGH_BIT = 1u << M;
  static constexpr int kOrbCap = (N <= 7) ? 16 : (N == 8 ? 32 : 96);

  Mask rowMask[N];
  Mask rowBit[N];
  int c0, mc0, deadlineM, deadline0;
  Mask bitMC0;
  Word orb8[kOrbCap];
  int orb8Cnt;
  Word sym[32];
  int symCnt;
  std::size_t total;

  __attribute__((always_inline)) inline Word packBits() const {
    Word p = 0;
    for (int r = M; r >= 0; --r) p = (p << 4) | Word(ctz32(rowBit[r]));
    return p;
  }

  __attribute__((always_inline)) inline void addOrb8(Word p) { orb8[orb8Cnt++] = p; total += 8; }
  __attribute__((always_inline)) inline void addSym(Word p, bool isOrb2) {
    sym[symCnt++] = p | (isOrb2 ? (Word{1} << 63) : 0ULL);
    total += isOrb2 ? 2 : 4;
  }

  inline void onInteriorLeaf(Mask colM1) {
    const bool tie180 = (colM1 == bitMC0);
    const bool tie90 = (rowBit[mc0] == 1u);
    const bool tie270 = (rowBit[c0] == HIGH_BIT);
    if (!(tie180 | tie90 | tie270)) { addOrb8(packBits()); return; }
    std::uint8_t cols[N];
    for (int r = 0; r < N; ++r) cols[r] = static_cast<std::uint8_t>(ctz32(rowBit[r]));
    bool sym180 = tie180;
    if (tie180) {
      for (int r = 1; r <= M / 2; ++r) {
        const int v = M - cols[M - r];
        if (v != cols[r]) { if (v < cols[r]) return; sym180 = false; break; }
      }
    }
    bool sym90 = false;
    if (tie90 | tie270) {
      std::uint8_t inv[N];
      for (int r = 0; r < N; ++r) inv[cols[r]] = static_cast<std::uint8_t>(r);
      if (tie90) {
        bool eq = true;
        for (int r = 1; r < N; ++r) {
          const int v = M - inv[r];
          if (v != cols[r]) { if (v < cols[r]) return; eq = false; break; }
        }
        if (eq) sym90 = true;
      }
      if (tie270 && !sym90) {
        bool eq = true;
        for (int r = 1; r < N; ++r) {
          const int v = inv[M - r];
          if (v != cols[r]) { if (v < cols[r]) return; eq = false; break; }
        }
        if (eq) sym90 = true;
      }
    }
    Word p = 0;
    for (int r = M; r >= 0; --r) p = (p << 4) | cols[r];
    if (sym90) addSym(p, true);
    else if (sym180) addSym(p, false);
    else addOrb8(p);
  }

  template <int Row, bool Corner>
  void dfs(Mask freeCol, Mask d1, Mask d2) {
    if constexpr (Row == N - 2) {
      const Mask a = freeCol & (0u - freeCol);
      const Mask c = freeCol ^ a;
      if (c == (a << 1)) return;
      const Mask okM2 = rowMask[N - 2] & ~(d1 | d2);
      const Mask okM1 = rowMask[N - 1] & ~((d1 << 1) | (d2 >> 1));
      if ((a & okM2) && (c & okM1)) {
        rowBit[N - 2] = a; rowBit[N - 1] = c;
        if constexpr (Corner) addOrb8(packBits()); else onInteriorLeaf(c);
      }
      if ((c & okM2) && (a & okM1)) {
        rowBit[N - 2] = c; rowBit[N - 1] = a;
        if constexpr (Corner) addOrb8(packBits()); else onInteriorLeaf(a);
      }
      return;
    } else {
      Mask avail = freeCol & rowMask[Row] & ~(d1 | d2);
      if constexpr (!Corner) {
        if (Row == deadlineM && (freeCol & HIGH_BIT)) avail &= HIGH_BIT;
        else if (Row == deadline0 && (freeCol & 1u)) avail &= 1u;
      }
      while (avail) {
        const Mask b = avail & (0u - avail);
        avail ^= b;
        rowBit[Row] = b;
        dfs<Row + 1, Corner>(freeCol ^ b, (d1 | b) << 1, (d2 | b) >> 1);
      }
    }
  }

  Solutions run() {
    orb8Cnt = 0; symCnt = 0; total = 0;
    rowBit[0] = 1u;
    for (int c1 = 2; c1 < M; ++c1) {
      const Mask b1 = 1u << c1;
      rowBit[1] = b1;
      if (c1 == M - 1) {
        for (int r = 2; r < M; ++r) {
          Mask m = FULL & ~2u;
          const int dc = 1 + M - r;
          if (dc < N) m &= ~(1u << dc);
          rowMask[r] = m;
        }
        rowMask[M] = 2u;
      } else {
        for (int r = 2; r < N; ++r) rowMask[r] = (r < c1) ? (FULL & ~2u) : FULL;
      }
      dfs<2, true>(FULL ^ (1u | b1), (2u | b1) << 1, b1 >> 1);
    }
    const Mask noSides = FULL & ~(1u | HIGH_BIT);
    constexpr int kMaxC0 = (N - 2) / 2;
    for (int c = 1; c <= kMaxC0; ++c) {
      c0 = c; mc0 = M - c; deadlineM = mc0 - 1; deadline0 = mc0; bitMC0 = 1u << mc0;
      const Mask b0 = 1u << c;
      rowBit[0] = b0;
      for (int r = 1; r < M; ++r) rowMask[r] = (r < c || r > mc0) ? noSides : FULL;
      rowMask[c] &= ~1u; rowMask[mc0] &= ~HIGH_BIT;
      rowMask[M] = (((1u << (N - 2 * c)) - 1u) << c) & ~b0;
      dfs<1, false>(FULL ^ b0, b0 << 1, b0 >> 1);
    }
    Solutions res;
    res.reserve(total);
    int b0[N], b1[N], b2[N], b3[N], b4[N], b5[N], b6[N], b7[N];
    for (int i = 0; i < orb8Cnt; ++i) {
      Word p = orb8[i];
      for (int r = 0; r < N; ++r) {
        const int c = static_cast<int>(p & 15u);
        p >>= 4;
        const int mc = M - c, mr = M - r;
        b0[r] = c; b1[r] = mc; b2[mr] = c; b3[mr] = mc;
        b4[c] = r; b5[c] = mr; b6[mc] = r; b7[mc] = mr;
      }
      res.emplace_back(b0, b0 + N); res.emplace_back(b1, b1 + N);
      res.emplace_back(b2, b2 + N); res.emplace_back(b3, b3 + N);
      res.emplace_back(b4, b4 + N); res.emplace_back(b5, b5 + N);
      res.emplace_back(b6, b6 + N); res.emplace_back(b7, b7 + N);
    }
    for (int i = 0; i < symCnt; ++i) {
      const Word entry = sym[i];
      const bool isOrb2 = (entry >> 63) != 0;
      Word p = entry;
      for (int r = 0; r < N; ++r) {
        const int c = static_cast<int>(p & 15u);
        p >>= 4;
        const int mc = M - c, mr = M - r;
        b0[r] = c; b1[r] = mc; b4[c] = r; b5[c] = mr;
      }
      res.emplace_back(b0, b0 + N); res.emplace_back(b1, b1 + N);
      if (!isOrb2) { res.emplace_back(b4, b4 + N); res.emplace_back(b5, b5 + N); }
    }
    return res;
  }
};

template <int N>
__attribute__((noinline)) Solutions runSmallD4Empty() {
  SmallD4Empty<N> s;
  return s.run();
}

template <int Height>
struct HalfLayoutsPre {
  static constexpr unsigned capacity = Height == 5 ? 120 : 720;
  Mask diagonals[capacity];
  Mask paths[capacity];
  unsigned size;
};

template <int N>
struct StripEmptyPre {
  static constexpr int HTop = N / 2;
  static constexpr int HBot = N - HTop;
  struct Layout {
    Word first;
    std::array<Word, 1 + (HBot / 2 - HTop / 2)> shifted;
    template <int Height>
    __attribute__((always_inline)) inline Word second() const { return shifted[Height / 2 - HTop / 2]; }
  };
  struct StripGroup { Layout items[6]; unsigned size; };
  static constexpr Mask board = (1u << N) - 1u;
  static constexpr Mask crossing = (1u << (2 * (N - 1))) - 1u;
  static constexpr int kBits0 = (N == 12) ? 6 : 5;
  static constexpr int kBits1 = (N == 12) ? 6 : 5;
  static constexpr int kBits2 = (N == 10) ? 4 : 5;
  static constexpr int kBits3 = (N == 10) ? 4 : 5;
  static constexpr int kShift1 = kBits0;
  static constexpr int kShift2 = kBits0 + kBits1;
  static constexpr int kShift3 = kBits0 + kBits1 + kBits2;
  static constexpr Mask kMask0 = (1u << kBits0) - 1u;
  static constexpr Mask kMask1 = (1u << kBits1) - 1u;
  static constexpr Mask kMask2 = (1u << kBits2) - 1u;
  static constexpr std::size_t kOrbCap = (N == 12) ? 4096 : (N == 11 ? 1024 : 384);

  std::uint8_t index[1u << N];
  StripGroup groups[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  unsigned groupCount;
  HalfLayoutsPre<HTop> top;
  HalfLayoutsPre<HBot> bottom;
  Word planes[32];
  Word blk0[1u << kBits0], blk1[1u << kBits1], blk2[1u << kBits2], blk3[1u << kBits3];
  Word orbits[kOrbCap];

  void prepareShortStrips() {
    groupCount = 0;
    Word ray[N];
    for (int c = 0; c < N; ++c) ray[c] = (Word{1} << (2 * c)) | (Word{2} << (2 * (N - 1 - c)));
    auto store = [](StripGroup& group, Word attacks, Mask columns) {
      auto& item = group.items[group.size++];
      const Word path = Word(columns) << 36;
      item.first = attacks | path;
      for (unsigned i = 0; i < item.shifted.size(); ++i) {
        const int offset = HTop / 2 + static_cast<int>(i);
        item.shifted[i] = (attacks << (2 * offset)) | (path << (4 * offset));
      }
    };
    for (int a = 0; a < N; ++a) {
      for (int b = a + 1; b < N; ++b) {
        const Mask pair = (1u << a) | (1u << b);
        if constexpr (N != 12) {
          index[pair] = static_cast<std::uint8_t>(++groupCount);
          auto& two = groups[groupCount]; two.size = 0;
          if (b - a > 1) {
            store(two, ray[a] | (ray[b] << 2), static_cast<Mask>(a | (b << 4)));
            store(two, ray[b] | (ray[a] << 2), static_cast<Mask>(b | (a << 4)));
          }
        }
        for (int c = b + 1; c < N; ++c) {
          index[pair | (1u << c)] = static_cast<std::uint8_t>(++groupCount);
          auto& three = groups[groupCount]; three.size = 0;
          auto middle = [&](int left, int mid, int right) {
            if (right - left == 2 || std::abs(left - mid) == 1 || std::abs(right - mid) == 1) return;
            const Word center = ray[mid] << 2;
            store(three, ray[left] | center | (ray[right] << 4), static_cast<Mask>(left | (mid << 4) | (right << 8)));
            store(three, ray[right] | center | (ray[left] << 4), static_cast<Mask>(right | (mid << 4) | (left << 8)));
          };
          middle(a, b, c); middle(b, a, c); middle(a, c, b);
        }
      }
    }
  }

  template <int Height>
  void buildHalf(Mask set, HalfLayoutsPre<Height>& result, int shift) {
    result.size = 0;
    Mask subset = set;
    if constexpr (Height % 2 == 0) subset ^= set & (0u - set);
    for (Mask first = subset; first; first &= first - 1u) {
      for (Mask second = first & (first - 1u); second; second &= second - 1u) {
        Mask a = (first & (0u - first)) | (second & (0u - second));
        if constexpr (Height == 6) a ^= subset;
        const auto& upperGroup = groups[index[a]];
        const auto& lowerGroup = groups[index[set ^ a]];
        for (unsigned j = 0; j < lowerGroup.size; j += 2) {
          for (unsigned i = 0; i < upperGroup.size; i += 2) {
            auto combine = [&](unsigned upper, unsigned lower) {
              const Word u = upperGroup.items[upper].first;
              const Word l = lowerGroup.items[lower].template second<Height>();
              const unsigned k = result.size;
              const bool valid = (u & l) == 0;
              const Word joined = u | l;
              result.diagonals[k] = Mask(joined >> (2 * shift)) & crossing;
              result.paths[k] = static_cast<Mask>(joined >> 36);
              if constexpr (Height % 2 == 0) {
                const Word rev = lowerGroup.items[lower ^ 1].first | upperGroup.items[upper ^ 1].template second<Height>();
                result.diagonals[k + 1] = Mask(rev >> (2 * shift)) & crossing;
                result.paths[k + 1] = static_cast<Mask>(rev >> 36);
                result.size += 2 * unsigned(valid);
              } else {
                result.size += unsigned(valid);
              }
            };
            combine(i, j); combine(i + 1, j); combine(i, j + 1); combine(i + 1, j + 1);
          }
        }
      }
    }
  }

  template <int Bits>
  __attribute__((always_inline)) inline void buildTable(Word* table, const Word* src) {
    table[0] = 0;
    for (int bit = 0; bit < Bits; ++bit) {
      const Word p = src[bit];
      const unsigned span = 1u << bit;
      for (unsigned m = 0; m < span; ++m) table[span + m] = table[m] | p;
    }
  }

  void indexUpperDiagonals(unsigned start, unsigned length) {
    for (unsigned lane = 0; lane < 32; ++lane) planes[lane] = 0;
    const unsigned lim0 = length < 32u ? length : 32u;
    for (unsigned lane = 0; lane < lim0; ++lane) planes[lane] = top.diagonals[start + lane];
    for (unsigned lane = 32u; lane < length; ++lane) planes[lane - 32u] |= Word(top.diagonals[start + lane]) << 32;
    auto transpose = [&](unsigned width, Word mask) {
      for (unsigned base = 0; base < 32; base += 2 * width)
        for (unsigned k = base; k < base + width; ++k) {
          const Word swap = ((planes[k] >> width) ^ planes[k + width]) & mask;
          planes[k] ^= swap << width;
          planes[k + width] ^= swap;
        }
    };
    transpose(1, 0x5555555555555555ull);
    transpose(2, 0x3333333333333333ull);
    transpose(4, 0x0f0f0f0f0f0f0f0full);
    transpose(8, 0x00ff00ff00ff00ffull);
    transpose(16, 0x0000ffff0000ffffull);
    buildTable<kBits0>(blk0, planes);
    buildTable<kBits1>(blk1, planes + kShift1);
    buildTable<kBits2>(blk2, planes + kShift2);
    buildTable<kBits3>(blk3, planes + kShift3);
  }

  Solutions runEmpty() {
    prepareShortStrips();
    std::size_t orbitCount = 0, total = 0;
    for (Mask a = (1u << HTop) - 1u; a < board; a = nextSet(a)) {
      const Mask b = board ^ a, m = reverseMask(a, N);
      if (m < a) continue;
      Mask images = (a == m) ? 1u : 3u;
      if constexpr (N % 2 == 0) {
        if (b < a || (board ^ m) < a) continue;
        if (b != m) images |= (b == (board ^ m) ? 4u : 12u);
      }
      Mask centerImages[N]{};
      if constexpr (N % 2 != 0) {
        bool any = false;
        for (Mask cells = b; cells; cells &= cells - 1u) {
          const Mask q = cells & (0u - cells);
          const Mask lower = b ^ q, revLower = reverseMask(lower, N);
          const int c = ctz32(q), rev = N - 1 - c;
          const Mask key = (a << 4) | Mask(c);
          unsigned imageMask = 0;
          if (key <= ((m << 4) | Mask(rev)) && a < lower &&
              key <= ((revLower << 4) | Mask(rev))) {
            imageMask = 15u;
            if (c == rev) {
              imageMask = (a == m) ? 1u : 3u;
              if (lower != m) imageMask |= (lower == revLower ? 4u : 12u);
            }
          }
          centerImages[c] = imageMask;
          any |= (imageMask != 0);
        }
        if (!any) continue;
      }
      buildHalf<HTop>(a, top, HTop);
      if (!top.size) continue;
      buildHalf<HBot>(b, bottom, 0);
      if (!bottom.size) continue;
      const unsigned imgPop = static_cast<unsigned>(popcnt32(images));
      for (unsigned start = 0; start < top.size; start += 64) {
        const unsigned length = (top.size - start < 64u) ? (top.size - start) : 64u;
        const Word valid = ~Word{0} >> (64 - length);
        if (length <= 10 || bottom.size <= 6) {
          for (unsigned j = 0; j < bottom.size; ++j) {
            Mask imageMask = (N % 2 != 0) ? centerImages[bottom.paths[j] & 15u] : images;
            if (!imageMask) continue;
            const unsigned curPop = (N % 2 != 0) ? static_cast<unsigned>(popcnt32(imageMask)) : imgPop;
            const Word prefix = (Word(bottom.paths[j]) << (4 * HTop)) | (Word(imageMask) << (4 * N));
            const Mask rays = bottom.diagonals[j];
            for (unsigned i = start; i < start + length; ++i) {
              if (top.diagonals[i] & rays) continue;
              orbits[orbitCount++] = prefix | top.paths[i];
              total += curPop;
            }
          }
          continue;
        }
        indexUpperDiagonals(start, length);
        for (unsigned j = 0; j < bottom.size; ++j) {
          Mask imageMask = (N % 2 != 0) ? centerImages[bottom.paths[j] & 15u] : images;
          if (!imageMask) continue;
          const Mask rays = bottom.diagonals[j];
          Word matches = valid & ~(blk0[rays & kMask0] | blk1[(rays >> kShift1) & kMask1] |
                                   blk2[(rays >> kShift2) & kMask2] | blk3[rays >> kShift3]);
          if (!matches) continue;
          const unsigned curPop = (N % 2 != 0) ? static_cast<unsigned>(popcnt32(imageMask)) : imgPop;
          const Word prefix = (Word(bottom.paths[j]) << (4 * HTop)) | (Word(imageMask) << (4 * N));
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            matches ^= bit;
            orbits[orbitCount++] = prefix | top.paths[start + ctz64(bit)];
            total += curPop;
          }
        }
      }
    }
    Solutions res;
    res.reserve(total);
    int r0[N], r1[N], r2[N], r3[N];
    constexpr int M = N - 1;
    for (std::size_t idx = 0; idx < orbitCount; ++idx) {
      Word path = orbits[idx];
      const unsigned images = static_cast<unsigned>(path >> (4 * N));
      if (images == 15u) {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = c; r1[M - r] = c; r2[r] = M - c; r3[M - r] = M - c;
        }
        res.emplace_back(r0, r0 + N); res.emplace_back(r1, r1 + N);
        res.emplace_back(r2, r2 + N); res.emplace_back(r3, r3 + N);
      } else {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = c; r1[M - r] = c;
        }
        res.emplace_back(r0, r0 + N);
        if (images & 4u) res.emplace_back(r1, r1 + N);
        if (images & 2u) {
          for (int r = 0; r < N; ++r) { r2[r] = M - r0[r]; r3[r] = M - r1[r]; }
          res.emplace_back(r2, r2 + N);
          if (images & 8u) res.emplace_back(r3, r3 + N);
        }
      }
    }
    return res;
  }
};

template <int N>
__attribute__((noinline)) Solutions runEmptyPreStrip() {
  StripEmptyPre<N> s;
  return s.runEmpty();
}

template <int N>
struct SingleQueenDFS {
  static constexpr int M = N - 1;
  static constexpr Mask FULL = (1u << N) - 1u;
  static constexpr std::size_t kCap = 2048;

  Mask forbid[N];
  int fixedR;
  Mask fixedBit;
  std::size_t count;
  Word buf[kCap];

  template <int Row>
  void dfsAfter(Mask free, Mask d1, Mask d2, Word path) {
    if constexpr (Row == N - 2) {
      if (free & (free >> 1)) return;
      const Mask ok0 = free & ~(d1 | d2);
      if (!ok0) return;
      const Mask ok1 = free & ~((d1 << 1) | (d2 >> 1));
      if (!ok1) return;
      const Mask a = free & (0u - free);
      const Mask b = free ^ a;
      if ((a & ok0) && (b & ok1))
        buf[count++] = path | (Word(ctz32(a)) << ((N - 2) << 2)) | (Word(ctz32(b)) << ((N - 1) << 2));
      if ((b & ok0) && (a & ok1))
        buf[count++] = path | (Word(ctz32(b)) << ((N - 2) << 2)) | (Word(ctz32(a)) << ((N - 1) << 2));
      return;
    } else {
      Mask avail = free & ~(d1 | d2);
      while (avail) {
        const Mask q = avail & (0u - avail);
        avail ^= q;
        dfsAfter<Row + 1>(free ^ q, (d1 | q) << 1, (d2 | q) >> 1,
                          path | (Word(ctz32(q)) << (Row << 2)));
      }
    }
  }

  template <int Row>
  void dfsBefore(Mask free, Mask d1, Mask d2, Word path) {
    if constexpr (Row < N - 2) {
      if (Row == fixedR) {
        dfsAfter<Row + 1>(free, (d1 | fixedBit) << 1, (d2 | fixedBit) >> 1, path);
        return;
      }
      Mask avail = free & ~forbid[Row] & ~(d1 | d2);
      while (avail) {
        const Mask q = avail & (0u - avail);
        avail ^= q;
        dfsBefore<Row + 1>(free ^ q, (d1 | q) << 1, (d2 | q) >> 1,
                           path | (Word(ctz32(q)) << (Row << 2)));
      }
    }
  }

  Solutions solve(int r0, int c0) {
    bool flipV = false, flipH = false, transposed = false;
    int r = r0, c = c0;
    const int dRow = (r < M - r) ? r : (M - r);
    const int dCol = (c < M - c) ? c : (M - c);
    if (dCol < dRow) { transposed = true; std::swap(r, c); }
    if (r > M - r) { flipV = true; r = M - r; }
    if (c > M - c) { flipH = true; c = M - c; }

    fixedR = r;
    fixedBit = 1u << c;
    for (int i = 0; i < r; ++i) {
      const int dist = r - i;
      Mask f = fixedBit;
      if (c + dist < N) f |= (1u << (c + dist));
      if (c - dist >= 0) f |= (1u << (c - dist));
      forbid[i] = f;
    }
    const Word initPath = Word(c) << (r << 2);
    count = 0;
    if (r == 0) {
      dfsAfter<1>(FULL ^ fixedBit, fixedBit << 1, fixedBit >> 1, initPath);
    } else {
      dfsBefore<0>(FULL ^ fixedBit, 0, 0, initPath);
    }
    if (!count) return {};
    Solutions res;
    res.reserve(count);
    int rowBuf[N];
    if (!transposed && !flipV && !flipH) {
      for (std::size_t i = 0; i < count; ++i) {
        Word p = buf[i];
        for (int ri = 0; ri < N; ++ri, p >>= 4) rowBuf[ri] = static_cast<int>(p & 15u);
        res.emplace_back(rowBuf, rowBuf + N);
      }
    } else {
      for (std::size_t i = 0; i < count; ++i) {
        Word p = buf[i];
        for (int ri = 0; ri < N; ++ri, p >>= 4) {
          const int rr = flipV ? (M - ri) : ri;
          const int cc = flipH ? (M - static_cast<int>(p & 15u)) : static_cast<int>(p & 15u);
          if (transposed) rowBuf[cc] = rr;
          else rowBuf[rr] = cc;
        }
        res.emplace_back(rowBuf, rowBuf + N);
      }
    }
    return res;
  }
};

template <int N>
__attribute__((noinline)) Solutions runSingleQueenDFS(int r0, int c0) {
  SingleQueenDFS<N> s;
  return s.solve(r0, c0);
}

struct PreplacedMRV {
  static constexpr std::size_t kStackCap = 2048;

  int n;
  int m;
  int mid;
  bool transposed;
  std::size_t count;
  std::size_t totalSolutions;
  bool overflowed;
  Solutions* directOut;
  Word buf[kStackCap];

  __attribute__((always_inline)) inline void emitDirect(Word entry, int pairKind) {
    int rowBuf[12], altBuf[12];
    if (!transposed) {
      for (int r = 0; r < n; ++r, entry >>= 4) {
        const int c = static_cast<int>(entry & 15u);
        rowBuf[r] = c;
        if (pairKind == 1) altBuf[r] = m - c;
        else if (pairKind == 2) altBuf[m - r] = m - c;
      }
    } else {
      for (int r = 0; r < n; ++r, entry >>= 4) {
        const int c = static_cast<int>(entry & 15u);
        rowBuf[c] = r;
        if (pairKind == 1) altBuf[m - c] = r;
        else if (pairKind == 2) altBuf[m - c] = m - r;
      }
    }
    directOut->emplace_back(rowBuf, rowBuf + n);
    if (pairKind) directOut->emplace_back(altBuf, altBuf + n);
  }

  template <bool Direct>
  __attribute__((always_inline)) inline void record(Word path, int pairKind = 0) {
    if constexpr (Direct) {
      emitDirect(path, pairKind);
    } else {
      if (count < kStackCap) buf[count] = path | (Word(pairKind) << 62);
      else overflowed = true;
      ++count;
      totalSolutions += pairKind ? 2 : 1;
    }
  }

  __attribute__((always_inline)) inline Mask legal(int row, Mask free, Mask rising, Mask falling) const {
    return free & ~((rising >> (m - row)) | (falling >> row));
  }

  template <bool Direct, int PairKind>
  __attribute__((always_inline)) inline void finishPair(
      int r0, int r1, Mask free, Mask rising, Mask falling, Word path) {
    if (free & (free >> (r1 - r0))) return;
    const Mask c1 = legal(r1, free, rising, falling);
    if (!c1) return;
    const Mask c0 = legal(r0, free, rising, falling);
    if (!c0) return;
    const Mask a = free & (0u - free);
    const Mask b = free ^ a;
    if ((a & c0) && (b & c1))
      record<Direct>(path | (Word(ctz32(a)) << (r0 << 2)) | (Word(ctz32(b)) << (r1 << 2)), PairKind);
    if ((b & c0) && (a & c1))
      record<Direct>(path | (Word(ctz32(b)) << (r0 << 2)) | (Word(ctz32(a)) << (r1 << 2)), PairKind);
  }

  template <bool Direct, int PairKind>
  void searchDual(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    for (;;) {
      int row = ctz32(rows);
      const Mask rest = rows & (rows - 1u);
      Mask choices = legal(row, free, rising, falling);
      if (!choices) return;

      if (!rest) {
        record<Direct>(path | (Word(ctz32(choices)) << (row << 2)), PairKind);
        return;
      }
      if (!(rest & (rest - 1u))) {
        finishPair<Direct, PairKind>(row, ctz32(rest), free, rising, falling, path);
        return;
      }

      int smallest = popcnt32(choices);
      Mask seen1 = choices, seen2 = 0, seen3 = 0;
      for (Mask scan = rest; scan; scan &= scan - 1u) {
        const int other = ctz32(scan);
        const Mask candidates = legal(other, free, rising, falling);
        if (!candidates) return;
        seen3 |= (seen2 & candidates);
        seen2 |= (seen1 & candidates);
        seen1 |= candidates;
        const int options = popcnt32(candidates);
        if (options < smallest) {
          row = other;
          choices = candidates;
          smallest = options;
        }
      }
      if (seen1 != free) return;

      if (smallest == 1) {
        rows ^= (Mask{1} << row);
        free ^= choices;
        rising |= (choices << (m - row));
        falling |= (choices << row);
        path |= (Word(ctz32(choices)) << (row << 2));
        continue;
      }
      if (seen2 != free) {
        const Mask singles = free ^ seen2;
        const Mask queen = singles & (0u - singles);
        for (Mask scan = rows; scan; scan &= scan - 1u) {
          row = ctz32(scan);
          if (legal(row, queen, rising, falling)) break;
        }
        rows ^= (Mask{1} << row);
        free ^= queen;
        rising |= (queen << (m - row));
        falling |= (queen << row);
        path |= (Word(ctz32(queen)) << (row << 2));
        continue;
      }
      if (smallest > 2 && seen3 != free) {
        const Mask colPairs = free ^ seen3;
        const Mask queen = colPairs & (0u - colPairs);
        const int colIdx = ctz32(queen);
        const Mask nextFree = free ^ queen;
        for (Mask scan = rows; scan; scan &= scan - 1u) {
          const int r = ctz32(scan);
          if (legal(r, queen, rising, falling)) {
            searchDual<Direct, PairKind>(rows ^ (Mask{1} << r), nextFree,
                                         rising | (queen << (m - r)), falling | (queen << r),
                                         path | (Word(colIdx) << (r << 2)));
          }
        }
        return;
      }

      const Mask nextRows = rows ^ (Mask{1} << row);
      const int shift = row << 2;
      const int upS = m - row;
      while (choices) {
        const Mask queen = choices & (0u - choices);
        choices ^= queen;
        searchDual<Direct, PairKind>(nextRows, free ^ queen, rising | (queen << upS),
                                     falling | (queen << row), path | (Word(ctz32(queen)) << shift));
      }
      return;
    }
  }

  template <bool Direct>
  void searchMirror(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    for (;;) {
      int row = ctz32(rows);
      const Mask rest = rows & (rows - 1u);
      Mask choices = legal(row, free, rising, falling);
      if (!choices) return;
      if (!rest) {
        const int c = ctz32(choices);
        if (c < mid) record<Direct>(path | (Word(c) << (row << 2)), 1);
        else if ((n & 1) && c == mid) record<Direct>(path | (Word(c) << (row << 2)), 0);
        return;
      }
      int smallest = popcnt32(choices);
      Mask seen = choices;
      for (Mask scan = rest; scan; scan &= scan - 1u) {
        const int other = ctz32(scan);
        const Mask candidates = legal(other, free, rising, falling);
        if (!candidates) return;
        seen |= candidates;
        const int options = popcnt32(candidates);
        if (options < smallest) { row = other; choices = candidates; smallest = options; }
      }
      if (seen != free) return;
      const Mask nextRows = rows ^ (Mask{1} << row);
      const int shift = row << 2;
      const int upS = m - row;
      Mask leftChoices = choices & ((Mask{1} << mid) - 1u);
      while (leftChoices) {
        const Mask queen = leftChoices & (0u - leftChoices);
        leftChoices ^= queen;
        searchDual<Direct, 1>(nextRows, free ^ queen, rising | (queen << upS),
                              falling | (queen << row), path | (Word(ctz32(queen)) << shift));
      }
      if (n & 1) {
        const Mask midQueen = choices & (Mask{1} << mid);
        if (midQueen) {
          rows = nextRows; free ^= midQueen;
          rising |= (midQueen << upS); falling |= (midQueen << row);
          path |= Word(mid) << shift;
          continue;
        }
      }
      return;
    }
  }

  template <bool Direct>
  void searchRot180(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    for (;;) {
      const int row = ctz32(rows);
      const Mask rest = rows & (rows - 1u);
      Mask choices = legal(row, free, rising, falling);
      if (!choices) return;
      if (!rest) {
        const int c = ctz32(choices);
        if (c < mid) record<Direct>(path | (Word(c) << (row << 2)), 2);
        else if ((n & 1) && c == mid) record<Direct>(path | (Word(c) << (row << 2)), 0);
        return;
      }
      const int partner = m - row;
      if (partner == row) {
        Mask leftC = choices & ((Mask{1} << mid) - 1u);
        const int sh = row << 2, upS = m - row;
        while (leftC) {
          const Mask q = leftC & (0u - leftC);
          leftC ^= q;
          searchDual<Direct, 2>(rest, free ^ q, rising | (q << upS), falling | (q << row),
                                path | (Word(ctz32(q)) << sh));
        }
        const Mask midQ = choices & (Mask{1} << mid);
        if (midQ) {
          rows = rest; free ^= midQ;
          rising |= (midQ << upS); falling |= (midQ << row);
          path |= Word(mid) << sh;
          continue;
        }
        return;
      }
      if (!legal(partner, free, rising, falling)) return;
      const Mask nextRows = rows ^ (Mask{1} << row) ^ (Mask{1} << partner);
      const int shR = row << 2, upR = m - row;
      const int shP = partner << 2, upP = m - partner;
      for (Mask ca = choices; ca; ca &= ca - 1u) {
        const Mask q1 = ca & (0u - ca);
        const int c1 = ctz32(q1);
        const Mask f1 = free ^ q1;
        const Mask r1 = rising | (q1 << upR);
        const Mask d1 = falling | (q1 << row);
        const Mask legalP = f1 & ~((r1 >> upP) | (d1 >> partner));
        if (!legalP) continue;
        const Word p1 = path | (Word(c1) << shR);
        const int mirC = m - c1;
        Mask ltMask = legalP & ((Mask{1} << mirC) - 1u);
        while (ltMask) {
          const Mask q2 = ltMask & (0u - ltMask);
          ltMask ^= q2;
          const Word p2 = p1 | (Word(ctz32(q2)) << shP);
          if (!nextRows) record<Direct>(p2, 2);
          else searchDual<Direct, 2>(nextRows, f1 ^ q2, r1 | (q2 << upP), d1 | (q2 << partner), p2);
        }
        const Mask eqQ = legalP & (Mask{1} << mirC);
        if (eqQ) {
          const Word p2 = p1 | (Word(mirC) << shP);
          if (!nextRows) record<Direct>(p2, 0);
          else searchRot180<Direct>(nextRows, f1 ^ eqQ, r1 | (eqQ << upP), d1 | (eqQ << partner), p2);
        }
      }
      return;
    }
  }

  Solutions solve(int nIn, const std::vector<std::pair<int, int>>& preplaced, int startMode, bool isTransposed) {
    n = nIn;
    m = nIn - 1;
    mid = nIn / 2;
    transposed = isTransposed;
    count = 0;
    totalSolutions = 0;
    overflowed = false;
    directOut = nullptr;

    const Mask FULL = (Mask{1} << n) - 1u;
    Mask rows = FULL, columns = 0, rising = 0, falling = 0;
    Word path = 0;
    for (const auto& q : preplaced) {
      const int r = isTransposed ? q.second : q.first;
      const int c = isTransposed ? q.first : q.second;
      const Mask rowBit = Mask{1} << r;
      const Mask queen = Mask{1} << c;
      if ((rows & rowBit) == 0) {
        if (static_cast<int>((path >> (r << 2)) & 15u) == c) continue;
        return {};
      }
      const Mask up = queen << (m - r);
      const Mask down = queen << r;
      if ((columns & queen) || (rising & up) || (falling & down)) return {};
      rows ^= rowBit;
      columns |= queen;
      rising |= up;
      falling |= down;
      path |= Word(c) << (r << 2);
    }

    const Mask initFree = FULL ^ columns;
    if (!rows) {
      record<false>(path, 0);
    } else if (startMode == 2) {
      searchMirror<false>(rows, initFree, rising, falling, path);
    } else if (startMode == 3) {
      searchRot180<false>(rows, initFree, rising, falling, path);
    } else {
      searchDual<false, 0>(rows, initFree, rising, falling, path);
    }

    if (!totalSolutions) return {};
    Solutions results;
    results.reserve(totalSolutions);
    if (!overflowed) {
      int rowBuf[12], altBuf[12];
      if (!transposed) {
        for (std::size_t i = 0; i < count; ++i) {
          Word entry = buf[i];
          const int pairKind = static_cast<int>(entry >> 62);
          for (int r = 0; r < n; ++r, entry >>= 4) {
            const int c = static_cast<int>(entry & 15u);
            rowBuf[r] = c;
            if (pairKind == 1) altBuf[r] = m - c;
            else if (pairKind == 2) altBuf[m - r] = m - c;
          }
          results.emplace_back(rowBuf, rowBuf + n);
          if (pairKind) results.emplace_back(altBuf, altBuf + n);
        }
      } else {
        for (std::size_t i = 0; i < count; ++i) {
          Word entry = buf[i];
          const int pairKind = static_cast<int>(entry >> 62);
          for (int r = 0; r < n; ++r, entry >>= 4) {
            const int c = static_cast<int>(entry & 15u);
            rowBuf[c] = r;
            if (pairKind == 1) altBuf[m - c] = r;
            else if (pairKind == 2) altBuf[m - c] = m - r;
          }
          results.emplace_back(rowBuf, rowBuf + n);
          if (pairKind) results.emplace_back(altBuf, altBuf + n);
        }
      }
      return results;
    }

    directOut = &results;
    if (!rows) emitDirect(path, 0);
    else if (startMode == 2) searchMirror<true>(rows, initFree, rising, falling, path);
    else if (startMode == 3) searchRot180<true>(rows, initFree, rising, falling, path);
    else searchDual<true, 0>(rows, initFree, rising, falling, path);
    return results;
  }
};

__attribute__((noinline)) Solutions runPreplacedMRV(
    int n, const std::vector<std::pair<int, int>>& preplaced, int startMode, bool isTransposed) {
  PreplacedMRV solver;
  return solver.solve(n, preplaced, startMode, isTransposed);
}

}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n < 1 || n > 12) return {};
  if (n == 1) {
    for (const auto& q : preplaced) if (q.first != 0 || q.second != 0) return {};
    Solutions r;
    r.reserve(1);
    r.emplace_back(1, 0);
    return r;
  }
  if (preplaced.empty()) {
    switch (n) {
      case 4:  return runSmallD4Empty<4>();
      case 5:  return runSmallD4Empty<5>();
      case 6:  return runSmallD4Empty<6>();
      case 7:  return runSmallD4Empty<7>();
      case 8:  return runSmallD4Empty<8>();
      case 9:  return runSmallD4Empty<9>();
      case 10: return runEmptyPreStrip<10>();
      case 11: return runEmptyPreStrip<11>();
      case 12: return runEmptyPreStrip<12>();
      default: return {};
    }
  }
  const int m = n - 1;
  bool colSym = (n & 1) != 0;
  bool rowSym = (n & 1) != 0;
  int rowToCol[12];
  for (int i = 0; i < n; ++i) rowToCol[i] = -1;
  int uniqCount = 0;
  int singleR = 0, singleC = 0;
  for (const auto& q : preplaced) {
    if (q.first < 0 || q.first >= n || q.second < 0 || q.second >= n) return {};
    if (rowToCol[q.first] == -1) {
      rowToCol[q.first] = q.second;
      singleR = q.first;
      singleC = q.second;
      ++uniqCount;
    } else if (rowToCol[q.first] != q.second) {
      return {};
    }
    if (2 * q.second != m) colSym = false;
    if (2 * q.first != m) rowSym = false;
  }

  if (uniqCount == 1 && n >= 10 && !colSym && !rowSym) {
    if (n == 10) return runSingleQueenDFS<10>(singleR, singleC);
    if (n == 11) return runSingleQueenDFS<11>(singleR, singleC);
    return runSingleQueenDFS<12>(singleR, singleC);
  }

  if (colSym) return runPreplacedMRV(n, preplaced, 2, false);
  if (rowSym) return runPreplacedMRV(n, preplaced, 2, true);

  bool rot180 = true;
  for (int r = 0; r < n; ++r) {
    if (rowToCol[r] != -1) {
      if (rowToCol[m - r] != m - rowToCol[r]) { rot180 = false; break; }
    }
  }
  if (rot180) return runPreplacedMRV(n, preplaced, 3, false);

  return runPreplacedMRV(n, preplaced, 0, false);
}
