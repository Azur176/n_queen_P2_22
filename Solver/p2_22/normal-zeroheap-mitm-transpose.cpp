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
using Results = std::vector<std::vector<int>>;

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

template <int N>
struct SmallD4Solver {
  static constexpr int M = N - 1;
  static constexpr Mask FULL = (1u << N) - 1u;
  static constexpr Mask HIGH_BIT = 1u << M;
  static constexpr int kOrbCap = (N <= 7) ? 16 : (N == 8 ? 32 : 96);

  Mask rowMask[N]{};
  Mask rowBit[N]{};
  int c0 = 0, mc0 = 0, deadlineM = 0, deadline0 = 0;
  Mask bitMC0 = 0;

  Word orb8[kOrbCap];
  int orb8Cnt = 0;
  Word sym[32];
  int symCnt = 0;
  std::size_t total = 0;

  __attribute__((always_inline)) inline Word packBits() const {
    Word p = 0;
    for (int r = M; r >= 0; --r) p = (p << 4) | static_cast<Word>(ctz32(rowBit[r]));
    return p;
  }

  __attribute__((always_inline)) inline void addOrb8(Word p) {
    orb8[orb8Cnt++] = p;
    total += 8;
  }

  __attribute__((always_inline)) inline void addSym(Word p, bool isOrb2) {
    sym[symCnt++] = p | (isOrb2 ? (Word{1} << 63) : 0ULL);
    total += isOrb2 ? 2 : 4;
  }

  inline void onInteriorLeaf(Mask colM1) {
    const bool tie180 = (colM1 == bitMC0);
    const bool tie90 = (rowBit[mc0] == 1u);
    const bool tie270 = (rowBit[c0] == HIGH_BIT);
    if (!(tie180 | tie90 | tie270)) {
      addOrb8(packBits());
      return;
    }
    std::uint8_t cols[N];
    for (int r = 0; r < N; ++r) cols[r] = static_cast<std::uint8_t>(ctz32(rowBit[r]));

    bool sym180 = tie180;
    if (tie180) {
      for (int r = 1; r <= M / 2; ++r) {
        const int v = M - cols[M - r];
        if (v != cols[r]) {
          if (v < cols[r]) return;
          sym180 = false;
          break;
        }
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
          if (v != cols[r]) {
            if (v < cols[r]) return;
            eq = false;
            break;
          }
        }
        if (eq) sym90 = true;
      }
      if (tie270 && !sym90) {
        bool eq = true;
        for (int r = 1; r < N; ++r) {
          const int v = inv[M - r];
          if (v != cols[r]) {
            if (v < cols[r]) return;
            eq = false;
            break;
          }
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
    if constexpr (Row == N - 3) {
      if constexpr (!Corner) {
        if ((freeCol & rowMask[N - 1]) == 0) return;
      }
      Mask avail = freeCol & rowMask[N - 3] & ~(d1 | d2);
      if constexpr (!Corner) {
        if (N - 3 == deadlineM && (freeCol & HIGH_BIT)) avail &= HIGH_BIT;
        else if (N - 3 == deadline0 && (freeCol & 1u)) avail &= 1u;
      }
      const Mask maskM2 = rowMask[N - 2], maskM1 = rowMask[N - 1];
      while (avail) {
        const Mask b = avail & (0u - avail);
        avail ^= b;
        const Mask rem2 = freeCol ^ b;
        const Mask a = rem2 & (0u - rem2);
        const Mask c = rem2 ^ a;
        if (c == (a << 1)) continue;
        const Mask nd1 = (d1 | b) << 1, nd2 = (d2 | b) >> 1;
        const Mask okM2 = maskM2 & ~(nd1 | nd2);
        const Mask okM1 = maskM1 & ~((nd1 << 1) | (nd2 >> 1));
        if ((a & okM2) && (c & okM1)) {
          rowBit[N - 3] = b; rowBit[N - 2] = a; rowBit[N - 1] = c;
          if constexpr (Corner) addOrb8(packBits());
          else onInteriorLeaf(c);
        }
        if ((c & okM2) && (a & okM1)) {
          rowBit[N - 3] = b; rowBit[N - 2] = c; rowBit[N - 1] = a;
          if constexpr (Corner) addOrb8(packBits());
          else onInteriorLeaf(a);
        }
      }
      return;
    } else if constexpr (Row == N - 2) {
      const Mask a = freeCol & (0u - freeCol);
      const Mask c = freeCol ^ a;
      if (c == (a << 1)) return;
      const Mask okM2 = rowMask[N - 2] & ~(d1 | d2);
      const Mask okM1 = rowMask[N - 1] & ~((d1 << 1) | (d2 >> 1));
      if ((a & okM2) && (c & okM1)) {
        rowBit[N - 2] = a; rowBit[N - 1] = c;
        if constexpr (Corner) addOrb8(packBits());
        else onInteriorLeaf(c);
      }
      if ((c & okM2) && (a & okM1)) {
        rowBit[N - 2] = c; rowBit[N - 1] = a;
        if constexpr (Corner) addOrb8(packBits());
        else onInteriorLeaf(a);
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

  Results run() {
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
      rowMask[c] &= ~1u;
      rowMask[mc0] &= ~HIGH_BIT;
      rowMask[M] = (((1u << (N - 2 * c)) - 1u) << c) & ~b0;
      dfs<1, false>(FULL ^ b0, b0 << 1, b0 >> 1);
    }

    Results res;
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
      res.emplace_back(b0, b0 + N);
      res.emplace_back(b1, b1 + N);
      if (!isOrb2) {
        res.emplace_back(b4, b4 + N);
        res.emplace_back(b5, b5 + N);
      }
    }
    return res;
  }
};

template <int Height>
struct HalfLayouts {
  static constexpr unsigned capacity = Height == 5 ? 120 : 720;
  Mask diagonals[capacity];
  Mask paths[capacity];
  unsigned size;
};

template <int N>
struct StripSearchFast {
  struct Layout {
    Word first;
    std::array<Word, 1 + ((N - N / 2) / 2 - (N / 2) / 2)> shifted;
    template <int Height>
    __attribute__((always_inline)) inline Word second() const {
      return shifted[Height / 2 - N / 4];
    }
  };
  struct StripGroup {
    Layout items[6];
    unsigned size;
  };

  static constexpr Mask board = (1u << N) - 1u;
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

  std::uint8_t index[1u << N];
  StripGroup groups[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  unsigned groupCount;
  HalfLayouts<N / 2> top;
  HalfLayouts<N - N / 2> bottom;
  Word planes[32];
  Word blk0[1u << kBits0];
  Word blk1[1u << kBits1];
  Word blk2[1u << kBits2];
  Word blk3[1u << kBits3];
  Word orbits[4096];

  void prepareShortStrips() {
    groupCount = 0;
    Word ray[N];
    for (int c = 0; c < N; ++c) {
      ray[c] = (Word{1} << (2 * c)) | (Word{2} << (2 * (N - 1 - c)));
    }
    auto store = [](StripGroup& group, Word attacks, Mask columns) {
      auto& item = group.items[group.size++];
      const Word path = Word(columns) << 36;
      item.first = attacks | path;
      for (unsigned i = 0; i < item.shifted.size(); ++i) {
        const int offset = N / 4 + static_cast<int>(i);
        item.shifted[i] = (attacks << (2 * offset)) | (path << (4 * offset));
      }
    };
    for (int a = 0; a < N; ++a) {
      for (int b = a + 1; b < N; ++b) {
        const Mask pair = (1u << a) | (1u << b);
        if constexpr (N != 12) {
          index[pair] = static_cast<std::uint8_t>(++groupCount);
          auto& two = groups[groupCount];
          two.size = 0;
          if (b - a > 1) {
            store(two, ray[a] | (ray[b] << 2), static_cast<Mask>(a | (b << 4)));
            store(two, ray[b] | (ray[a] << 2), static_cast<Mask>(b | (a << 4)));
          }
        }
        for (int c = b + 1; c < N; ++c) {
          index[pair | (1u << c)] = static_cast<std::uint8_t>(++groupCount);
          auto& three = groups[groupCount];
          three.size = 0;
          auto middle = [&](int left, int mid, int right) {
            if (right - left == 2 || std::abs(left - mid) == 1 || std::abs(right - mid) == 1) return;
            const Word center = ray[mid] << 2;
            store(three, ray[left] | center | (ray[right] << 4),
                  static_cast<Mask>(left | (mid << 4) | (right << 8)));
            store(three, ray[right] | center | (ray[left] << 4),
                  static_cast<Mask>(right | (mid << 4) | (left << 8)));
          };
          middle(a, b, c);
          middle(b, a, c);
          middle(a, c, b);
        }
      }
    }
  }

  template <int Height>
  void buildHalf(Mask set, HalfLayouts<Height>& result, int shift) {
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
              constexpr Mask crossing = (1u << (2 * (N - 1))) - 1u;
              const Word joined = u | l;
              result.diagonals[k] = Mask(joined >> (2 * shift)) & crossing;
              result.paths[k] = static_cast<Mask>(joined >> 36);
              if constexpr (Height % 2 == 0) {
                const Word rev =
                    lowerGroup.items[lower ^ 1].first |
                    upperGroup.items[upper ^ 1].template second<Height>();
                result.diagonals[k + 1] = Mask(rev >> (2 * shift)) & crossing;
                result.paths[k + 1] = static_cast<Mask>(rev >> 36);
                result.size += 2 * unsigned(valid);
              } else {
                result.size += unsigned(valid);
              }
            };
            combine(i, j);
            combine(i + 1, j);
            combine(i, j + 1);
            combine(i + 1, j + 1);
          }
        }
      }
    }
  }

  __attribute__((always_inline)) static inline Mask nextSet(Mask set) {
    const Mask bit = set & (0u - set);
    const Mask carry = set + bit;
    return carry | (((carry ^ set) >> 2) >> ctz32(bit));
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
    for (unsigned lane = 32u; lane < length; ++lane) {
      planes[lane - 32u] |= Word(top.diagonals[start + lane]) << 32;
    }
    auto transpose = [&](unsigned width, Word mask) {
      for (unsigned base = 0; base < 32; base += 2 * width) {
        for (unsigned k = base; k < base + width; ++k) {
          const Word swap = ((planes[k] >> width) ^ planes[k + width]) & mask;
          planes[k] ^= swap << width;
          planes[k + width] ^= swap;
        }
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

  Results run() {
    prepareShortStrips();
    std::size_t orbitCount = 0;
    std::size_t total = 0;

    for (Mask a = (1u << (N / 2)) - 1u; a < board; a = nextSet(a)) {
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

      buildHalf<N / 2>(a, top, N / 2);
      if (top.size == 0) continue;
      buildHalf<N - N / 2>(b, bottom, 0);
      if (bottom.size == 0) continue;

      const unsigned imgPop = static_cast<unsigned>(popcnt32(images));
      for (unsigned start = 0; start < top.size; start += 64) {
        const unsigned length = (top.size - start < 64u) ? (top.size - start) : 64u;
        const Word valid = ~Word{0} >> (64 - length);
        if (length <= 10 || bottom.size <= 6) {
          for (unsigned j = 0; j < bottom.size; ++j) {
            Mask imageMask = images;
            if constexpr (N % 2 != 0) imageMask = centerImages[bottom.paths[j] & 15u];
            if (!imageMask) continue;
            const unsigned curPop = (N % 2 != 0) ? static_cast<unsigned>(popcnt32(imageMask)) : imgPop;
            const Word prefix = (Word(bottom.paths[j]) << (4 * (N / 2))) |
                                (Word(imageMask) << (4 * N));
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
          Mask imageMask = images;
          if constexpr (N % 2 != 0) imageMask = centerImages[bottom.paths[j] & 15u];
          if (!imageMask) continue;
          const Mask rays = bottom.diagonals[j];
          const Word conflicts =
              blk0[rays & kMask0] |
              blk1[(rays >> kShift1) & kMask1] |
              blk2[(rays >> kShift2) & kMask2] |
              blk3[rays >> kShift3];
          Word matches = valid & ~conflicts;
          if (!matches) continue;
          const unsigned curPop = (N % 2 != 0) ? static_cast<unsigned>(popcnt32(imageMask)) : imgPop;
          const Word prefix = (Word(bottom.paths[j]) << (4 * (N / 2))) |
                              (Word(imageMask) << (4 * N));
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            const unsigned lane = static_cast<unsigned>(ctz64(bit));
            matches ^= bit;
            orbits[orbitCount++] = prefix | top.paths[start + lane];
            total += curPop;
          }
        }
      }
    }

    Results results;
    results.reserve(total);
    int r0[N], r1[N], r2[N], r3[N];
    constexpr int M = N - 1;
    for (std::size_t idx = 0; idx < orbitCount; ++idx) {
      Word path = orbits[idx];
      const unsigned images = static_cast<unsigned>(path >> (4 * N));
      if (images == 15u) {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          const int mc = M - c;
          const int mr = M - r;
          r0[r] = c;
          r1[mr] = c;
          r2[r] = mc;
          r3[mr] = mc;
        }
        results.emplace_back(r0, r0 + N);
        results.emplace_back(r1, r1 + N);
        results.emplace_back(r2, r2 + N);
        results.emplace_back(r3, r3 + N);
      } else {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = c;
          r1[M - r] = c;
        }
        results.emplace_back(r0, r0 + N);
        if (images & 4u) results.emplace_back(r1, r1 + N);
        if (images & 2u) {
          for (int r = 0; r < N; ++r) {
            r2[r] = M - r0[r];
            r3[r] = M - r1[r];
          }
          results.emplace_back(r2, r2 + N);
          if (images & 8u) results.emplace_back(r3, r3 + N);
        }
      }
    }
    return results;
  }
};

template <int N>
__attribute__((noinline)) Results runNormalStrip() {
  StripSearchFast<N> s;
  return s.run();
}

}

std::vector<std::vector<int>> solveNQueens(int n) {
  switch (n) {
    case 1: return {{0}};
    case 4: return SmallD4Solver<4>().run();
    case 5: return SmallD4Solver<5>().run();
    case 6: return SmallD4Solver<6>().run();
    case 7: return SmallD4Solver<7>().run();
    case 8: return SmallD4Solver<8>().run();
    case 9: return SmallD4Solver<9>().run();
    case 10: return runNormalStrip<10>();
    case 11: return runNormalStrip<11>();
    case 12: return runNormalStrip<12>();
    default: return {};
  }
}
