#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Mask = std::uint32_t;
using Word = std::uint64_t;
using Results = std::vector<std::vector<int>>;

__attribute__((always_inline)) inline int ctz32(Mask q) {
  return __builtin_ctz(q);
}

__attribute__((always_inline)) inline int ctz64(Word q) {
  return __builtin_ctzll(q);
}

__attribute__((always_inline)) inline int popcnt32(Mask q) {
  return __builtin_popcount(q);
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

template <int Bits>
__attribute__((always_inline)) inline void buildOrTable(Word* table, const Word* src) {
  table[0] = 0;
  for (int bit = 0; bit < Bits; ++bit) {
    const Word p = src[bit];
    const unsigned span = 1u << bit;
    for (unsigned m = 0; m < span; ++m) table[span + m] = table[m] | p;
  }
}

__attribute__((always_inline)) inline void transpose64x32(
    Word planes[32], const Mask* diags, unsigned start, unsigned length) {
  for (unsigned lane = 0; lane < 32; ++lane) planes[lane] = 0;
  const unsigned lim0 = length < 32u ? length : 32u;
  for (unsigned lane = 0; lane < lim0; ++lane) planes[lane] = diags[start + lane];
  for (unsigned lane = 32u; lane < length; ++lane)
    planes[lane - 32u] |= Word(diags[start + lane]) << 32;
  auto step = [&](unsigned width, Word mask) {
    for (unsigned base = 0; base < 32; base += 2 * width)
      for (unsigned k = base; k < base + width; ++k) {
        const Word swap = ((planes[k] >> width) ^ planes[k + width]) & mask;
        planes[k] ^= swap << width;
        planes[k + width] ^= swap;
      }
  };
  step(1, 0x5555555555555555ull);
  step(2, 0x3333333333333333ull);
  step(4, 0x0f0f0f0f0f0f0f0full);
  step(8, 0x00ff00ff00ff00ffull);
  step(16, 0x0000ffff0000ffffull);
}

template <int N>
struct SmallD4EmptyHoles {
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

  Results run() {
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
      res.emplace_back(b0, b0 + N); res.emplace_back(b1, b1 + N);
      if (!isOrb2) { res.emplace_back(b4, b4 + N); res.emplace_back(b5, b5 + N); }
    }
    return res;
  }
};

template <int N>
__attribute__((noinline)) Results runSmallD4EmptyHoles() {
  SmallD4EmptyHoles<N> s;
  return s.run();
}

template <int Height>
struct HalfBufH {
  static_assert(Height >= 4 && Height <= 6);
  static constexpr unsigned capacity = Height == 4 ? 24 : (Height == 5 ? 120 : 720);
  Mask diagonals[capacity];
  Mask paths[capacity];
  std::uint8_t orient[capacity];
  unsigned size;
};

template <int N>
struct StripSearch4Way {
  static constexpr int HTop = N / 2;
  static constexpr int HBot = N - HTop;
  struct Layout {
    Word first;
    std::array<Word, 1 + (HBot / 2 - HTop / 2)> shifted;
    template <int Height>
    __attribute__((always_inline)) inline Word second() const {
      return shifted[Height / 2 - HTop / 2];
    }
  };
  struct StripGroup {
    Layout items[6];
    unsigned size;
  };

  static constexpr Mask board = (1u << N) - 1u;
  static constexpr Mask crossing = (1u << (2 * (N - 1))) - 1u;
  static constexpr unsigned kDigits4 = (2 * (N - 1) + 3) / 4;
  static constexpr int kBits0 = (N == 12) ? 6 : (N >= 10 ? 5 : 4);
  static constexpr int kBits1 = (N == 12) ? 6 : (N >= 10 ? 5 : 4);
  static constexpr int kBits2 = (N >= 11) ? 5 : 4;
  static constexpr int kBits3 = (N >= 11) ? 5 : 4;
  static constexpr int kShift1 = kBits0;
  static constexpr int kShift2 = kBits0 + kBits1;
  static constexpr int kShift3 = kBits0 + kBits1 + kBits2;
  static constexpr Mask kMask0 = (1u << kBits0) - 1u;
  static constexpr Mask kMask1 = (1u << kBits1) - 1u;
  static constexpr Mask kMask2 = (1u << kBits2) - 1u;
  static constexpr std::size_t kHitCap = (N == 12) ? 4096 : (N == 11 ? 1024 : (N == 10 ? 384 : 192));

  std::uint8_t index[1u << N];
  StripGroup groups[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  unsigned groupCount;
  HalfBufH<HTop> top;
  HalfBufH<HBot> bottom;
  std::uint8_t orientCell[N][N];
  std::uint8_t pairOrient[6][256];
  Word planes[32];
  Word blk0[1u << kBits0], blk1[1u << kBits1], blk2[1u << kBits2], blk3[1u << kBits3];
  Word nibBlk[kDigits4][16];
  Word hitBuf[kHitCap];

  void prepareShortStrips() {
    groupCount = 0;
    Word ray[N];
    for (int c = 0; c < N; ++c)
      ray[c] = (Word{1} << (2 * c)) | (Word{2} << (2 * (N - 1 - c)));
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
          middle(a, b, c); middle(b, a, c); middle(a, c, b);
        }
      }
    }
  }

  template <int Height>
  void buildHalfBranchless(Mask set, HalfBufH<Height>& result, int shift) {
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
            combine(i, j); combine(i + 1, j); combine(i, j + 1); combine(i + 1, j + 1);
          }
        }
      }
    }
  }

  __attribute__((always_inline)) inline std::uint8_t evalTopOrient(Mask path) const {
    if constexpr (HTop == 6) {
      return pairOrient[0][path & 255u] & pairOrient[1][(path >> 8) & 255u] & pairOrient[2][path >> 16];
    } else if constexpr (HTop == 5) {
      return pairOrient[0][path & 255u] & pairOrient[1][(path >> 8) & 255u] & orientCell[4][path >> 16];
    } else {
      return pairOrient[0][path & 255u] & pairOrient[1][(path >> 8) & 255u];
    }
  }

  __attribute__((always_inline)) inline std::uint8_t evalBotOrient(Mask path) const {
    if constexpr (HBot == 6) {
      return pairOrient[3][path & 255u] & pairOrient[4][(path >> 8) & 255u] & pairOrient[5][path >> 16];
    } else {
      return pairOrient[3][path & 255u] & pairOrient[4][(path >> 8) & 255u] & orientCell[N - 1][path >> 16];
    }
  }

  template <int Mode>
  Results runImpl(const std::vector<std::string>& grid) {
    if constexpr (Mode != 0) {
      for (int r = 0; r < N; ++r)
        for (int c = 0; c < N; ++c)
          orientCell[r][c] = static_cast<std::uint8_t>(
              (grid[r][c] == '.') |
              ((grid[r][N - 1 - c] == '.') << 1) |
              ((grid[N - 1 - r][c] == '.') << 2) |
              ((grid[N - 1 - r][N - 1 - c] == '.') << 3));
      auto fillPair = [&](int slot, int r0, int r1) {
        for (int c1 = 0; c1 < N; ++c1) {
          const std::uint8_t m1 = orientCell[r1][c1];
          std::uint8_t* dst = pairOrient[slot] + (c1 << 4);
          for (int c0 = 0; c0 < N; ++c0) dst[c0] = static_cast<std::uint8_t>(orientCell[r0][c0] & m1);
        }
      };
      fillPair(0, 0, 1);
      fillPair(1, 2, 3);
      if constexpr (HTop == 6) fillPair(2, 4, 5);
      fillPair(3, HTop, HTop + 1);
      fillPair(4, HTop + 2, HTop + 3);
      if constexpr (HBot == 6) fillPair(5, HTop + 4, HTop + 5);
    }

    prepareShortStrips();
    std::size_t hitCount = 0, total = 0;
    for (Mask a = (1u << HTop) - 1u; a < board; a = nextSet(a)) {
      const Mask b = board ^ a, m = reverseMask(a, N);
      if (m < a) continue;
      Mask images = (a == m) ? 1u : 3u;
      if constexpr (N % 2 == 0) {
        if (b < a || (board ^ m) < a) continue;
        if (b != m) images |= (b == (board ^ m) ? 4u : 12u);
      }
      Mask centerImages[N]{};
      Mask unionImages = images;
      if constexpr (N % 2 != 0) {
        unionImages = 0;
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
          unionImages |= imageMask;
        }
        if (!unionImages) continue;
      }

      buildHalfBranchless<HTop>(a, top, HTop);
      if (!top.size) continue;

      std::uint8_t activeOrients = static_cast<std::uint8_t>(unionImages);
      if constexpr (Mode == 2) {
        unsigned w = 0;
        std::uint8_t achieved = 0;
        for (unsigned i = 0; i < top.size; ++i) {
          const Mask p = top.paths[i];
          const std::uint8_t om = static_cast<std::uint8_t>(evalTopOrient(p) & activeOrients);
          top.diagonals[w] = top.diagonals[i];
          top.paths[w] = p;
          top.orient[w] = om;
          achieved |= om;
          w += (om != 0);
        }
        top.size = w;
        if (!w) continue;
        activeOrients = achieved;
      }

      buildHalfBranchless<HBot>(b, bottom, 0);
      if (!bottom.size) continue;

      if constexpr (Mode == 2) {
        unsigned w = 0;
        for (unsigned j = 0; j < bottom.size; ++j) {
          const Mask p = bottom.paths[j];
          Mask img = (N % 2 != 0) ? centerImages[p & 15u] : activeOrients;
          const std::uint8_t om = static_cast<std::uint8_t>(evalBotOrient(p) & img & activeOrients);
          bottom.diagonals[w] = bottom.diagonals[j];
          bottom.paths[w] = p;
          bottom.orient[w] = om;
          w += (om != 0);
        }
        bottom.size = w;
        if (!w) continue;
      }

      const bool swapSides = (Mode == 2) && (top.size > bottom.size) && (top.size > 64u);
      if (swapSides) {
        for (unsigned start = 0; start < bottom.size; start += 64) {
          const unsigned length = (bottom.size - start < 64u) ? (bottom.size - start) : 64u;
          const Word valid = ~Word{0} >> (64 - length);
          if (length * top.size <= 320u || length <= 8u) {
            for (unsigned i = 0; i < top.size; ++i) {
              const Mask tOm = top.orient[i];
              const Mask rays = top.diagonals[i];
              const Mask tPath = top.paths[i];
              for (unsigned j = start; j < start + length; ++j) {
                if (bottom.diagonals[j] & rays) continue;
                const Mask om = tOm & bottom.orient[j];
                if (!om) continue;
                hitBuf[hitCount++] = Word(tPath) | (Word(bottom.paths[j]) << (4 * HTop)) | (Word(om) << (4 * N));
                total += static_cast<std::size_t>(popcnt32(om));
              }
            }
            continue;
          }
          transpose64x32(planes, bottom.diagonals, start, length);
          const bool use4Chunk = (top.size >= 40u);
          if (use4Chunk) {
            buildOrTable<kBits0>(blk0, planes);
            buildOrTable<kBits1>(blk1, planes + kShift1);
            buildOrTable<kBits2>(blk2, planes + kShift2);
            buildOrTable<kBits3>(blk3, planes + kShift3);
          } else {
            for (unsigned d = 0; d < kDigits4; ++d) buildOrTable<4>(nibBlk[d], planes + 4 * d);
          }
          for (unsigned i = 0; i < top.size; ++i) {
            Mask rays = top.diagonals[i];
            Word conflicts;
            if (use4Chunk) {
              conflicts = blk0[rays & kMask0] | blk1[(rays >> kShift1) & kMask1] |
                          blk2[(rays >> kShift2) & kMask2] | blk3[rays >> kShift3];
            } else {
              conflicts = 0;
              for (unsigned d = 0; d < kDigits4; ++d, rays >>= 4) conflicts |= nibBlk[d][rays & 15u];
            }
            Word matches = valid & ~conflicts;
            if (!matches) continue;
            const Mask tOm = top.orient[i];
            const Word tPath = top.paths[i];
            while (matches) {
              const Word bit = matches & (0ULL - matches);
              const unsigned lane = static_cast<unsigned>(ctz64(bit));
              matches ^= bit;
              const Mask om = tOm & bottom.orient[start + lane];
              if (!om) continue;
              hitBuf[hitCount++] = tPath | (Word(bottom.paths[start + lane]) << (4 * HTop)) | (Word(om) << (4 * N));
              total += static_cast<std::size_t>(popcnt32(om));
            }
          }
        }
        continue;
      }

      for (unsigned start = 0; start < top.size; start += 64) {
        const unsigned length = (top.size - start < 64u) ? (top.size - start) : 64u;
        const Word valid = ~Word{0} >> (64 - length);
        if (length * bottom.size <= 320u || length <= 8u || bottom.size <= 5u) {
          for (unsigned j = 0; j < bottom.size; ++j) {
            Mask imageMask;
            if constexpr (Mode == 2) {
              imageMask = bottom.orient[j];
            } else {
              imageMask = (N % 2 != 0) ? centerImages[bottom.paths[j] & 15u] : images;
              if (!imageMask) continue;
            }
            const Mask rays = bottom.diagonals[j];
            const Mask botPath = bottom.paths[j];
            const Word botPrefix = Word(botPath) << (4 * HTop);
            std::uint8_t botOm = 0;
            bool botComputed = false;
            for (unsigned i = start; i < start + length; ++i) {
              if (top.diagonals[i] & rays) continue;
              Mask om = imageMask;
              if constexpr (Mode == 2) {
                om &= top.orient[i];
              } else if constexpr (Mode == 1) {
                if (!botComputed) {
                  botOm = evalBotOrient(botPath);
                  botComputed = true;
                }
                om &= botOm;
                if (!om) break;
                om &= evalTopOrient(top.paths[i]);
              }
              if (!om) continue;
              hitBuf[hitCount++] = Word(top.paths[i]) | botPrefix | (Word(om) << (4 * N));
              total += static_cast<std::size_t>(popcnt32(om));
            }
          }
          continue;
        }

        transpose64x32(planes, top.diagonals, start, length);
        const bool use4Chunk = (bottom.size >= 48u);
        if (use4Chunk) {
          buildOrTable<kBits0>(blk0, planes);
          buildOrTable<kBits1>(blk1, planes + kShift1);
          buildOrTable<kBits2>(blk2, planes + kShift2);
          buildOrTable<kBits3>(blk3, planes + kShift3);
        } else {
          for (unsigned d = 0; d < kDigits4; ++d) buildOrTable<4>(nibBlk[d], planes + 4 * d);
        }

        for (unsigned j = 0; j < bottom.size; ++j) {
          Mask imageMask;
          if constexpr (Mode == 2) {
            imageMask = bottom.orient[j];
          } else {
            imageMask = (N % 2 != 0) ? centerImages[bottom.paths[j] & 15u] : images;
            if (!imageMask) continue;
          }
          Mask rays = bottom.diagonals[j];
          Word conflicts;
          if (use4Chunk) {
            conflicts = blk0[rays & kMask0] | blk1[(rays >> kShift1) & kMask1] |
                        blk2[(rays >> kShift2) & kMask2] | blk3[rays >> kShift3];
          } else {
            conflicts = 0;
            for (unsigned d = 0; d < kDigits4; ++d, rays >>= 4) conflicts |= nibBlk[d][rays & 15u];
          }
          Word matches = valid & ~conflicts;
          if (!matches) continue;
          const Mask botPath = bottom.paths[j];
          if constexpr (Mode == 1) {
            imageMask &= evalBotOrient(botPath);
            if (!imageMask) continue;
          }
          const Word botPrefix = Word(botPath) << (4 * HTop);
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            const unsigned lane = static_cast<unsigned>(ctz64(bit));
            matches ^= bit;
            Mask om = imageMask;
            if constexpr (Mode == 2) {
              om &= top.orient[start + lane];
            } else if constexpr (Mode == 1) {
              om &= evalTopOrient(top.paths[start + lane]);
            }
            if (!om) continue;
            hitBuf[hitCount++] = Word(top.paths[start + lane]) | botPrefix | (Word(om) << (4 * N));
            total += static_cast<std::size_t>(popcnt32(om));
          }
        }
      }
    }

    if (!total) return {};
    Results results;
    results.reserve(total);
    int r0[N], r1[N], r2[N], r3[N];
    constexpr int M = N - 1;
    for (std::size_t idx = 0; idx < hitCount; ++idx) {
      Word path = hitBuf[idx];
      const unsigned images = static_cast<unsigned>(path >> (4 * N));
      if (images == 15u) {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = c; r1[M - r] = c; r2[r] = M - c; r3[M - r] = M - c;
        }
        results.emplace_back(r0, r0 + N); results.emplace_back(r1, r1 + N);
        results.emplace_back(r2, r2 + N); results.emplace_back(r3, r3 + N);
      } else {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = c;
          if (images & 4u) r1[M - r] = c;
        }
        if (images & 1u) results.emplace_back(r0, r0 + N);
        if (images & 4u) results.emplace_back(r1, r1 + N);
        if (images & 10u) {
          for (int r = 0; r < N; ++r) {
            r2[r] = M - r0[r];
            if (images & 8u) r3[M - r] = M - r0[r];
          }
          if (images & 2u) results.emplace_back(r2, r2 + N);
          if (images & 8u) results.emplace_back(r3, r3 + N);
        }
      }
    }
    return results;
  }
};

template <int N>
__attribute__((noinline)) Results run4WayStrip(const std::vector<std::string>& grid, int mode) {
  StripSearch4Way<N> s;
  if constexpr (N >= 10) {
    if (mode == 0) return s.template runImpl<0>(grid);
  }
  if (mode == 1) return s.template runImpl<1>(grid);
  return s.template runImpl<2>(grid);
}

template <int N>
struct DenseHolesMRV {
  static constexpr int M = N - 1;
  static constexpr int MID = N / 2;
  static constexpr Mask FULL = (1u << N) - 1u;
  static constexpr std::size_t kStackCap =
      (N <= 7) ? 48 : (N == 8 ? 96 : (N == 9 ? 360 : (N == 10 ? 736 : (N == 11 ? 2688 : 4096))));

  Mask allowed[N];
  std::size_t count;
  std::size_t totalSolutions;
  bool overflowed;
  Results* directOut;
  bool transposed;
  Word buf[kStackCap];

  __attribute__((always_inline)) inline void emitDirect(Word path, bool mirrorPair) {
    int rowBuf[N], mirBuf[N];
    if (!transposed) {
      for (int r = 0; r < N; ++r, path >>= 4) {
        const int c = static_cast<int>(path & 15u);
        rowBuf[r] = c;
        if (mirrorPair) mirBuf[r] = M - c;
      }
    } else {
      for (int r = 0; r < N; ++r, path >>= 4) {
        const int c = static_cast<int>(path & 15u);
        rowBuf[c] = r;
        if (mirrorPair) mirBuf[M - c] = r;
      }
    }
    directOut->emplace_back(rowBuf, rowBuf + N);
    if (mirrorPair) directOut->emplace_back(mirBuf, mirBuf + N);
  }

  __attribute__((always_inline)) inline void record(Word path, bool mirrorPair = false) {
    if (directOut) { emitDirect(path, mirrorPair); return; }
    if (count < kStackCap) buf[count] = path | (mirrorPair ? (Word{1} << 63) : 0ULL);
    else overflowed = true;
    ++count;
    totalSolutions += mirrorPair ? 2 : 1;
  }

  __attribute__((always_inline)) inline Mask legal(int row, Mask free, Mask rising, Mask falling) const {
    return allowed[row] & free & ~((rising >> (M - row)) | (falling >> row));
  }

  template <bool MirrorPair>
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
      record(path | (Word(ctz32(a)) << (r0 << 2)) | (Word(ctz32(b)) << (r1 << 2)), MirrorPair);
    if ((b & c0) && (a & c1))
      record(path | (Word(ctz32(b)) << (r0 << 2)) | (Word(ctz32(a)) << (r1 << 2)), MirrorPair);
  }

  template <bool MirrorPair>
  __attribute__((always_inline)) inline void finishTriple(
      int r0, int r1, int r2, Mask free, Mask rising, Mask falling, Word path) {
    const Mask m0 = legal(r0, free, rising, falling);
    if (!m0) return;
    const Mask m1 = legal(r1, free, rising, falling);
    if (!m1) return;
    const Mask m2 = legal(r2, free, rising, falling);
    if (!m2) return;
    if ((m0 | m1 | m2) != free) return;
    int p0 = popcnt32(m0), p1 = popcnt32(m1), p2 = popcnt32(m2);
    int br = r0, o1 = r1, o2 = r2;
    Mask bm = m0;
    if (p1 < p0) { p0 = p1; br = r1; o1 = r0; o2 = r2; bm = m1; }
    if (p2 < p0) { br = r2; o1 = r0; o2 = r1; bm = m2; }
    const int shift = br << 2;
    const int upS = M - br;
    while (bm) {
      const Mask q = bm & (0u - bm);
      bm ^= q;
      finishPair<MirrorPair>(o1, o2, free ^ q, rising | (q << upS), falling | (q << br),
                             path | (Word(ctz32(q)) << shift));
    }
  }

  template <int Mode>
  void search(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    for (;;) {
      int row = ctz32(rows);
      const Mask rest = rows & (rows - 1u);
      Mask choices = legal(row, free, rising, falling);
      if (!choices) return;

      if (!rest) {
        const int c = ctz32(choices);
        if constexpr (Mode == 2) {
          if (c < MID) record(path | (Word(c) << (row << 2)), true);
          else if constexpr ((N & 1) != 0) {
            if (c == MID) record(path | (Word(c) << (row << 2)), false);
          }
        } else {
          record(path | (Word(c) << (row << 2)), Mode == 1);
        }
        return;
      }

      if constexpr (Mode != 2) {
        const Mask rest2 = rest & (rest - 1u);
        if (!rest2) {
          finishPair<Mode == 1>(row, ctz32(rest), free, rising, falling, path);
          return;
        }
        if (!(rest2 & (rest2 - 1u))) {
          finishTriple<Mode == 1>(row, ctz32(rest), ctz32(rest2), free, rising, falling, path);
          return;
        }
      }

      int smallest = popcnt32(choices);
      Mask seen = choices, repeated = 0;
      for (Mask scan = rest; scan; scan &= scan - 1u) {
        const int other = ctz32(scan);
        const Mask candidates = legal(other, free, rising, falling);
        if (!candidates) return;
        repeated |= (seen & candidates);
        seen |= candidates;
        const int options = popcnt32(candidates);
        if (options < smallest) {
          row = other;
          choices = candidates;
          smallest = options;
        }
      }
      if (seen != free) return;

      if constexpr (Mode != 2) {
        if (smallest == 1) {
          rows ^= (Mask{1} << row);
          free ^= choices;
          rising |= (choices << (M - row));
          falling |= (choices << row);
          path |= Word(ctz32(choices)) << (row << 2);
          continue;
        }
        if (repeated != free) {
          const Mask singles = free ^ repeated;
          const Mask q = singles & (0u - singles);
          for (Mask scan = rows; scan; scan &= scan - 1u) {
            row = ctz32(scan);
            if (legal(row, q, rising, falling)) break;
          }
          rows ^= (Mask{1} << row);
          free ^= q;
          rising |= (q << (M - row));
          falling |= (q << row);
          path |= Word(ctz32(q)) << (row << 2);
          continue;
        }
      }

      const Mask nextRows = rows ^ (Mask{1} << row);
      const int shift = row << 2;
      const int upS = M - row;

      if constexpr (Mode == 2) {
        Mask leftChoices = choices & ((Mask{1} << MID) - 1u);
        while (leftChoices) {
          const Mask queen = leftChoices & (0u - leftChoices);
          leftChoices ^= queen;
          search<1>(nextRows, free ^ queen, rising | (queen << upS),
                    falling | (queen << row), path | (Word(ctz32(queen)) << shift));
        }
        if constexpr ((N & 1) != 0) {
          const Mask midQueen = choices & (Mask{1} << MID);
          if (midQueen) {
            rows = nextRows;
            free ^= midQueen;
            rising |= (midQueen << upS);
            falling |= (midQueen << row);
            path |= Word(MID) << shift;
            continue;
          }
        }
        return;
      }

      while (choices) {
        const Mask queen = choices & (0u - choices);
        choices ^= queen;
        search<Mode>(nextRows, free ^ queen, rising | (queen << upS),
                     falling | (queen << row), path | (Word(ctz32(queen)) << shift));
      }
      return;
    }
  }

  Results run(const Mask inAllowed[N], bool mirrorSym, bool isTransposed,
              Mask initRows, Mask initFree, Mask initRising, Mask initFalling, Word initPath) {
    for (int r = 0; r < N; ++r) allowed[r] = inAllowed[r];
    count = 0;
    totalSolutions = 0;
    overflowed = false;
    directOut = nullptr;
    transposed = isTransposed;

    if (mirrorSym) {
      search<2>(FULL, FULL, 0, 0, 0);
    } else if (!initRows) {
      record(initPath, false);
    } else {
      search<0>(initRows, initFree, initRising, initFalling, initPath);
    }

    if (!totalSolutions) return {};
    Results results;
    results.reserve(totalSolutions);
    if (!overflowed) {
      int rowBuf[N], mirBuf[N];
      for (std::size_t i = 0; i < count; ++i) {
        Word entry = buf[i];
        const bool mirrorPair = (entry >> 63) != 0;
        if (!transposed) {
          for (int r = 0; r < N; ++r, entry >>= 4) {
            const int c = static_cast<int>(entry & 15u);
            rowBuf[r] = c;
            if (mirrorPair) mirBuf[r] = M - c;
          }
        } else {
          for (int r = 0; r < N; ++r, entry >>= 4) {
            const int c = static_cast<int>(entry & 15u);
            rowBuf[c] = r;
            if (mirrorPair) mirBuf[M - c] = r;
          }
        }
        results.emplace_back(rowBuf, rowBuf + N);
        if (mirrorPair) results.emplace_back(mirBuf, mirBuf + N);
      }
      return results;
    }
    directOut = &results;
    if (mirrorSym) {
      search<2>(FULL, FULL, 0, 0, 0);
    } else if (!initRows) {
      emitDirect(initPath, false);
    } else {
      search<0>(initRows, initFree, initRising, initFalling, initPath);
    }
    return results;
  }
};

template <int N>
__attribute__((noinline)) Results runDenseMRV(
    const Mask allowed[N], bool mirrorSym, bool transposed,
    Mask initRows, Mask initFree, Mask initRising, Mask initFalling, Word initPath) {
  DenseHolesMRV<N> solver;
  return solver.run(allowed, mirrorSym, transposed, initRows, initFree, initRising, initFalling, initPath);
}

template <int N>
Results dispatchHoles(const std::vector<std::string>& grid) {
  constexpr int M = N - 1;
  constexpr Mask FULL = (1u << N) - 1u;
  Mask allowed[N];
  int holes = 0;
  Mask cover = 0;
  bool mirrorH = true;
  for (int r = 0; r < N; ++r) {
    if (grid[r].size() != static_cast<unsigned>(N)) return {};
    Mask rowM = 0, revM = 0;
    for (int c = 0; c < N; ++c) {
      if (grid[r][c] == '.') {
        rowM |= (1u << c);
        revM |= (1u << (M - c));
      } else {
        ++holes;
      }
    }
    if (!rowM) return {};
    if (rowM != revM) mirrorH = false;
    allowed[r] = rowM;
    cover |= rowM;
  }
  if (cover != FULL) return {};

  if (holes == 0) {
    if constexpr (N <= 9) return runSmallD4EmptyHoles<N>();
    else return run4WayStrip<N>(grid, 0);
  }

  bool mirrorV = false;
  if (!mirrorH) {
    mirrorV = true;
    for (int r = 0; r < N / 2; ++r)
      if (allowed[r] != allowed[M - r]) { mirrorV = false; break; }
  }

  Mask initRows = FULL, initFree = FULL, initRising = 0, initFalling = 0;
  Word initPath = 0;
  int remRows = N;
  if (!mirrorH && !mirrorV) {
    bool changed = true;
    while (changed && initRows != 0u) {
      changed = false;
      Mask seen = 0u, repeated = 0u;
      for (Mask scan = initRows; scan; scan &= scan - 1u) {
        const int r = ctz32(scan);
        const Mask cand = allowed[r] & initFree & ~((initRising >> (M - r)) | (initFalling >> r));
        if (!cand) return {};
        if (!(cand & (cand - 1u))) {
          const Mask up = cand << (M - r), down = cand << r;
          if (!(initFree & cand) || (initRising & up) || (initFalling & down)) return {};
          initRows ^= (Mask{1} << r);
          initFree ^= cand;
          initRising |= up;
          initFalling |= down;
          initPath |= Word(ctz32(cand)) << (r << 2);
          --remRows;
          changed = true;
        } else {
          repeated |= (seen & cand);
          seen |= cand;
        }
      }
      if (!changed && initRows != 0u) {
        if (seen != initFree) return {};
        Mask singles = initFree & ~repeated;
        while (singles) {
          const Mask q = singles & (0u - singles);
          singles ^= q;
          for (Mask scan = initRows; scan; scan &= scan - 1u) {
            const int r = ctz32(scan);
            if (allowed[r] & q & ~((initRising >> (M - r)) | (initFalling >> r))) {
              const Mask up = q << (M - r), down = q << r;
              if (!(initFree & q) || (initRising & up) || (initFalling & down)) return {};
              initRows ^= (Mask{1} << r);
              initFree ^= q;
              initRising |= up;
              initFalling |= down;
              initPath |= Word(ctz32(q)) << (r << 2);
              --remRows;
              changed = true;
              break;
            }
          }
        }
      }
    }
    if (remRows == 0) {
      int rowBuf[N];
      Word p = initPath;
      for (int r = 0; r < N; ++r, p >>= 4) rowBuf[r] = static_cast<int>(p & 15u);
      Results res;
      res.reserve(1);
      res.emplace_back(rowBuf, rowBuf + N);
      return res;
    }
  }

  if constexpr (N <= 8) {
    if (mirrorV) {
      Mask trans[N]{};
      for (int r = 0; r < N; ++r)
        for (int c = 0; c < N; ++c)
          if (allowed[r] & (1u << c)) trans[c] |= (1u << r);
      return runDenseMRV<N>(trans, true, true, FULL, FULL, 0, 0, 0);
    }
    return runDenseMRV<N>(allowed, mirrorH, false, initRows, initFree, initRising, initFalling, initPath);
  } else {
    const bool useMRV = (remRows <= 8) || (holes * 100 >= N * N * 30);
    if (useMRV) {
      if (mirrorV) {
        Mask trans[N]{};
        for (int r = 0; r < N; ++r)
          for (int c = 0; c < N; ++c)
            if (allowed[r] & (1u << c)) trans[c] |= (1u << r);
        return runDenseMRV<N>(trans, true, true, FULL, FULL, 0, 0, 0);
      }
      return runDenseMRV<N>(allowed, mirrorH, false, initRows, initFree, initRising, initFalling, initPath);
    }
    const int mode = (holes * 100 >= N * N * 12) ? 2 : 1;
    return run4WayStrip<N>(grid, mode);
  }
}

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (grid.size() != static_cast<unsigned>(n)) return {};
  switch (n) {
    case 4:  return dispatchHoles<4>(grid);
    case 5:  return dispatchHoles<5>(grid);
    case 6:  return dispatchHoles<6>(grid);
    case 7:  return dispatchHoles<7>(grid);
    case 8:  return dispatchHoles<8>(grid);
    case 9:  return dispatchHoles<9>(grid);
    case 10: return dispatchHoles<10>(grid);
    case 11: return dispatchHoles<11>(grid);
    case 12: return dispatchHoles<12>(grid);
    default: return {};
  }
}
