#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;
using Solutions = std::vector<Board>;
using Mask = std::uint32_t;
using Word = std::uint64_t;
using Bits = std::array<Word, 3>;
using Candidates = std::array<Bits, 2>;

constexpr int maxSide = 12;
constexpr int maxCells = maxSide * maxSide;
constexpr int slots = 3 * 64;

__attribute__((always_inline)) inline int ctz32(Mask x) { return __builtin_ctz(x); }
__attribute__((always_inline)) inline int ctz64(Word x) { return __builtin_ctzll(x); }
__attribute__((always_inline)) inline int popcnt32(Mask x) { return __builtin_popcount(x); }
__attribute__((always_inline)) inline int popcnt64(Word x) { return __builtin_popcountll(x); }

__attribute__((always_inline)) inline Mask reverseMask(Mask m, int n) {
  m = ((m & 0x5555u) << 1) | ((m >> 1) & 0x5555u);
  m = ((m & 0x3333u) << 2) | ((m >> 2) & 0x3333u);
  m = ((m & 0x0f0fu) << 4) | ((m >> 4) & 0x0f0fu);
  return (((m & 255u) << 8) | (m >> 8)) >> (16 - n);
}

template <int NW>
__attribute__((always_inline)) inline int popcntBits(const Bits& b) {
  int s = popcnt64(b[0]);
  if constexpr (NW >= 2) s += popcnt64(b[1]);
  if constexpr (NW >= 3) s += popcnt64(b[2]);
  return s;
}

template <int NW>
__attribute__((always_inline)) inline Word anyBits(const Bits& b) {
  Word a = b[0];
  if constexpr (NW >= 2) a |= b[1];
  if constexpr (NW >= 3) a |= b[2];
  return a;
}

template <int N>
struct SmallD4WalledEmpty {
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
    Cell b0[N], b1[N], b2[N], b3[N], b4[N], b5[N], b6[N], b7[N];
    for (int i = 0; i < orb8Cnt; ++i) {
      Word p = orb8[i];
      for (int r = 0; r < N; ++r) {
        const int c = static_cast<int>(p & 15u);
        p >>= 4;
        const int mc = M - c, mr = M - r;
        b0[r] = {r, c}; b1[r] = {r, mc}; b2[mr] = {mr, c}; b3[mr] = {mr, mc};
        b4[c] = {c, r}; b5[c] = {c, mr}; b6[mc] = {mc, r}; b7[mc] = {mc, mr};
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
        b0[r] = {r, c}; b1[r] = {r, mc}; b4[c] = {c, r}; b5[c] = {c, mr};
      }
      res.emplace_back(b0, b0 + N); res.emplace_back(b1, b1 + N);
      if (!isOrb2) { res.emplace_back(b4, b4 + N); res.emplace_back(b5, b5 + N); }
    }
    return res;
  }
};

template <int Height>
struct HalfLayoutsW {
  static constexpr unsigned capacity = Height == 5 ? 120 : 720;
  Mask diagonals[capacity];
  Mask paths[capacity];
  unsigned size;
};

template <int N>
struct StripEmptyWalled {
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
  HalfLayoutsW<HTop> top;
  HalfLayoutsW<HBot> bottom;
  std::uint8_t orientCell[N][N];
  std::uint8_t pairOrient[6][256];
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
  void buildHalf(Mask set, HalfLayoutsW<Height>& result, int shift) {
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

  static inline Mask nextSet(Mask set) {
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

  __attribute__((always_inline)) inline std::uint8_t evalTopOrient(Mask path) const {
    if constexpr (HTop == 6) {
      return pairOrient[0][path & 255u] & pairOrient[1][(path >> 8) & 255u] & pairOrient[2][path >> 16];
    } else {
      return pairOrient[0][path & 255u] & pairOrient[1][(path >> 8) & 255u] & orientCell[4][path >> 16];
    }
  }

  __attribute__((always_inline)) inline std::uint8_t evalBotOrient(Mask path) const {
    if constexpr (HBot == 6) {
      return pairOrient[3][path & 255u] & pairOrient[4][(path >> 8) & 255u] & pairOrient[5][path >> 16];
    } else {
      return pairOrient[3][path & 255u] & pairOrient[4][(path >> 8) & 255u] & orientCell[N - 1][path >> 16];
    }
  }

  template <bool FilterWalls>
  Solutions runImpl(const std::vector<std::string>* grid) {
    if constexpr (FilterWalls) {
      for (int r = 0; r < N; ++r)
        for (int c = 0; c < N; ++c)
          orientCell[r][c] = static_cast<std::uint8_t>(
              ((*grid)[r][c] == '.') |
              (((*grid)[r][N - 1 - c] == '.') << 1) |
              (((*grid)[N - 1 - r][c] == '.') << 2) |
              (((*grid)[N - 1 - r][N - 1 - c] == '.') << 3));
      auto fillPair = [&](int slot, int r0, int r1) {
        for (int c1 = 0; c1 < N; ++c1) {
          const std::uint8_t m1 = orientCell[r1][c1];
          std::uint8_t* dst = pairOrient[slot] + (c1 << 4);
          for (int c0 = 0; c0 < N; ++c0) dst[c0] = static_cast<std::uint8_t>(orientCell[r0][c0] & m1);
        }
      };
      fillPair(0, 0, 1); fillPair(1, 2, 3);
      if constexpr (HTop == 6) fillPair(2, 4, 5);
      fillPair(3, HTop, HTop + 1); fillPair(4, HTop + 2, HTop + 3);
      if constexpr (HBot == 6) fillPair(5, HTop + 4, HTop + 5);
    }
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

      for (unsigned start = 0; start < top.size; start += 64) {
        const unsigned length = (top.size - start < 64u) ? (top.size - start) : 64u;
        const Word valid = ~Word{0} >> (64 - length);
        if (length <= 10 || bottom.size <= 6) {
          for (unsigned j = 0; j < bottom.size; ++j) {
            Mask imageMask = (N % 2 != 0) ? centerImages[bottom.paths[j] & 15u] : images;
            if (!imageMask) continue;
            const Mask botPath = bottom.paths[j];
            if constexpr (FilterWalls) {
              imageMask &= evalBotOrient(botPath);
              if (!imageMask) continue;
            }
            const Word botPrefix = Word(botPath) << (4 * HTop);
            const Mask rays = bottom.diagonals[j];
            for (unsigned i = start; i < start + length; ++i) {
              if (top.diagonals[i] & rays) continue;
              const Mask om = FilterWalls ? (imageMask & evalTopOrient(top.paths[i])) : imageMask;
              if (!om) continue;
              orbits[orbitCount++] = Word(top.paths[i]) | botPrefix | (Word(om) << (4 * N));
              total += static_cast<std::size_t>(popcnt32(om));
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
          const Mask botPath = bottom.paths[j];
          if constexpr (FilterWalls) {
            imageMask &= evalBotOrient(botPath);
            if (!imageMask) continue;
          }
          const Word botPrefix = Word(botPath) << (4 * HTop);
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            const unsigned lane = static_cast<unsigned>(ctz64(bit));
            matches ^= bit;
            const Mask om = FilterWalls ? (imageMask & evalTopOrient(top.paths[start + lane])) : imageMask;
            if (!om) continue;
            orbits[orbitCount++] = Word(top.paths[start + lane]) | botPrefix | (Word(om) << (4 * N));
            total += static_cast<std::size_t>(popcnt32(om));
          }
        }
      }
    }
    if (!total) return {};
    Solutions res;
    res.reserve(total);
    Cell r0[N], r1[N], r2[N], r3[N];
    constexpr int M = N - 1;
    for (std::size_t idx = 0; idx < orbitCount; ++idx) {
      Word path = orbits[idx];
      const unsigned images = static_cast<unsigned>(path >> (4 * N));
      if (images == 15u) {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = {r, c}; r1[M - r] = {M - r, c}; r2[r] = {r, M - c}; r3[M - r] = {M - r, M - c};
        }
        res.emplace_back(r0, r0 + N); res.emplace_back(r1, r1 + N);
        res.emplace_back(r2, r2 + N); res.emplace_back(r3, r3 + N);
      } else {
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(path & 15u);
          path >>= 4;
          r0[r] = {r, c};
          if (images & 4u) r1[M - r] = {M - r, c};
        }
        if (images & 1u) res.emplace_back(r0, r0 + N);
        if (images & 4u) res.emplace_back(r1, r1 + N);
        if (images & 10u) {
          for (int r = 0; r < N; ++r) {
            r2[r] = {r, M - r0[r].second};
            if (images & 8u) r3[M - r] = {M - r, M - r0[r].second};
          }
          if (images & 2u) res.emplace_back(r2, r2 + N);
          if (images & 8u) res.emplace_back(r3, r3 + N);
        }
      }
    }
    return res;
  }
};

template <int N>
__attribute__((noinline)) Solutions runEmptyWalledStrip(const std::vector<std::string>* grid, bool filterWalls) {
  StripEmptyWalled<N> s;
  return filterWalls ? s.template runImpl<true>(grid) : s.template runImpl<false>(nullptr);
}

class FullLineSearch {
 public:
  static constexpr std::size_t kStackCap = 4096;

  Solutions run(int n, const std::vector<std::string>& grid) {
    n_ = n;
    Mask masks[2][maxSide]{};
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c)
        if (grid[r][c] == '.') {
          masks[0][r] |= (1u << c);
          masks[1][c] |= (1u << r);
        }
    for (int a = 0; a < 2; ++a) {
      bool onePerLine = true;
      for (int r = 0; r < n; ++r) {
        const Mask starts = masks[a][r] & ~(masks[a][r] << 1);
        if (!starts || (starts & (starts - 1u))) { onePerLine = false; break; }
      }
      if (!onePerLine) continue;
      for (int r = 0; r < n; ++r) open_[r] = masks[a][r];
      for (int r = 0; r < n; ++r)
        for (int c = 0; c < n; ++c)
          cells_[r][c] = (a == 0) ? Cell{r, c} : Cell{c, r};
      prefixCount_ = 0;
      count_ = 0;
      overflowed_ = false;
      directOut_ = nullptr;
      search(0, 0, 0, 0, 0);
      if (count_ == 0) continue;
      Solutions boards;
      boards.reserve(count_);
      if (!overflowed_) {
        Cell path[maxSide];
        for (std::size_t idx = 0; idx < prefixCount_; ++idx) {
          Word packed = lineBuf_[idx];
          Mask choices = static_cast<Mask>(packed & 0xfffu);
          packed >>= 12;
          for (int r = n - 2; r >= 0; --r, packed >>= 4) path[r] = cells_[r][packed & 15u];
          while (choices) {
            path[n - 1] = cells_[n - 1][ctz32(choices)];
            boards.emplace_back(path, path + n);
            choices &= choices - 1u;
          }
        }
        return boards;
      }
      directOut_ = &boards;
      search(0, 0, 0, 0, 0);
      return boards;
    }
    return {};
  }

 private:
  void search(int row, Mask columns, Mask left, Mask right, Word path) {
    const Mask open = open_[row];
    columns &= open;
    left &= open;
    right &= open;
    Mask choices = open & ~(columns | left | right);
    if (!choices) return;
    if (row == n_ - 2) {
      const Mask openLast = open_[n_ - 1];
      while (choices) {
        const Mask q = choices & (0u - choices);
        choices ^= q;
        const Mask c2 = (columns | q) & openLast;
        const Mask l2 = ((left | q) << 1) & openLast;
        const Mask r2 = ((right | q) >> 1) & openLast;
        Mask last = openLast & ~(c2 | l2 | r2);
        if (!last) continue;
        const Word nextPath = (path << 4) | Word(ctz32(q));
        if (directOut_) {
          Cell buf[maxSide];
          Word p = nextPath;
          for (int r = n_ - 2; r >= 0; --r, p >>= 4) buf[r] = cells_[r][p & 15u];
          while (last) {
            buf[n_ - 1] = cells_[n_ - 1][ctz32(last)];
            directOut_->emplace_back(buf, buf + n_);
            last &= last - 1u;
          }
        } else {
          if (prefixCount_ < kStackCap) lineBuf_[prefixCount_] = (nextPath << 12) | last;
          else overflowed_ = true;
          ++prefixCount_;
          count_ += static_cast<std::size_t>(popcnt32(last));
        }
      }
      return;
    }
    while (choices) {
      const Mask queen = choices & (0u - choices);
      choices ^= queen;
      search(row + 1, columns | queen, (left | queen) << 1, (right | queen) >> 1,
             (path << 4) | Word(ctz32(queen)));
    }
  }

  int n_ = 0;
  Mask open_[maxSide];
  Cell cells_[maxSide][maxSide];
  Word lineBuf_[kStackCap];
  std::size_t prefixCount_ = 0;
  std::size_t count_ = 0;
  bool overflowed_ = false;
  Solutions* directOut_ = nullptr;
};

struct Segment {
  std::uint8_t cells[maxSide];
  int size = 0;
};

struct Lines {
  Segment segments[maxCells];
  int count = 0;
};

struct Axis {
  Bits ends{};
  std::uint8_t slot[maxCells]{};
  std::uint8_t cell[slots]{};
  Word segmentMask[slots]{};
  Bits crossMask[slots]{};
  int maxPos = 0;

  void pack(const Lines& lines) {
    ends = {};
    maxPos = 0;
    int ord[maxCells];
    for (int i = 0; i < lines.count; ++i) ord[i] = i;
    std::sort(ord, ord + lines.count, [&](int a, int b) {
      return lines.segments[a].size < lines.segments[b].size;
    });
    int binUsed[3] = {0, 0, 0};
    for (int idx = 0; idx < lines.count; ++idx) {
      const Segment& seg = lines.segments[ord[idx]];
      int b = 0;
      while (b < 2 && binUsed[b] + seg.size > 64) ++b;
      int pos = b * 64 + binUsed[b];
      const Word mask = ((Word{1} << seg.size) - 1ULL) << binUsed[b];
      for (int j = 0; j < seg.size; ++j, ++pos) {
        slot[seg.cells[j]] = static_cast<std::uint8_t>(pos);
        cell[pos] = seg.cells[j];
      }
      binUsed[b] += seg.size;
      const int end = pos - 1;
      segmentMask[end] = mask;
      ends[b] |= (Word{1} << (end % 64));
      if (pos > maxPos) maxPos = pos;
    }
  }

  template <int NW>
  __attribute__((always_inline)) inline int activeSegments(const Bits& free, Bits& active) const {
    int count = 0;
    for (int i = 0; i < NW; ++i) {
      active[i] = ends[i] & (free[i] | ~(ends[i] - (free[i] & ~ends[i])));
      count += popcnt64(active[i]);
    }
    return count;
  }
};

struct CompactBitsStore {
  static constexpr std::size_t kStackCap = 4096;
  Bits buf[kStackCap];
  std::size_t count = 0;
  bool overflowed = false;

  __attribute__((always_inline)) inline void reset() {
    count = 0;
    overflowed = false;
  }

  __attribute__((always_inline)) inline void add(const Bits& b) {
    if (count < kStackCap) buf[count] = b;
    else overflowed = true;
    ++count;
  }
};

class FastTwoPassBBMC {
 public:
  void prepare(const std::uint8_t* compCells, int V, const Bits* cellAdj) {
    V_ = V;
    int cellToIdx[maxCells];
    for (int i = 0; i < maxCells; ++i) cellToIdx[i] = -1;
    for (int i = 0; i < V; ++i) cellToIdx[compCells[i]] = i;

    Bits rawAdj[maxCells]{};
    int deg[maxCells];
    for (int i = 0; i < V; ++i) {
      const int u = compCells[i];
      const Bits& a = cellAdj[u];
      Bits loc{};
      int d = 0;
      for (int w = 0; w < 3; ++w) {
        for (Word m = a[w]; m; m &= m - 1ULL) {
          const int j = cellToIdx[64 * w + ctz64(m)];
          if (j >= 0 && j != i) {
            loc[j / 64] |= (Word{1} << (j % 64));
            ++d;
          }
        }
      }
      rawAdj[i] = loc;
      deg[i] = d;
    }

    int order[maxCells];
    Bits alive{};
    for (int i = 0; i < V; ++i) alive[i / 64] |= (Word{1} << (i % 64));
    int curDeg[maxCells];
    for (int i = 0; i < V; ++i) curDeg[i] = deg[i];
    for (int pos = V - 1; pos >= 0; --pos) {
      int bestI = -1, maxD = -1;
      for (int w = 0; w < 3; ++w) {
        for (Word m = alive[w]; m; m &= m - 1ULL) {
          const int i = 64 * w + ctz64(m);
          if (curDeg[i] > maxD) { maxD = curDeg[i]; bestI = i; }
        }
      }
      order[pos] = bestI;
      alive[bestI / 64] ^= (Word{1} << (bestI % 64));
      for (int w = 0; w < 3; ++w) {
        for (Word m = alive[w] & rawAdj[bestI][w]; m; m &= m - 1ULL) {
          --curDeg[64 * w + ctz64(m)];
        }
      }
    }

    int rank[maxCells];
    allCandidates_ = {};
    for (int i = 0; i < V; ++i) {
      const int oldIdx = order[i];
      origCell_[i] = compCells[oldIdx];
      rank[oldIdx] = i;
      allCandidates_[i / 64] |= (Word{1} << (i % 64));
      blocked_[i] = {};
    }
    for (int i = 0; i < V; ++i) {
      const int oldIdx = order[i];
      blocked_[i][i / 64] |= (Word{1} << (i % 64));
      for (int w = 0; w < 3; ++w) {
        for (Word m = rawAdj[oldIdx][w]; m; m &= m - 1ULL) {
          const int otherNew = rank[64 * w + ctz64(m)];
          blocked_[i][otherNew / 64] |= (Word{1} << (otherNew % 64));
        }
      }
    }
  }

  void estimateBounds(int& lbOut, int& ubOut) const {
    if (V_ <= 64) {
      lbOut = greedyLB<1>(allCandidates_);
      ubOut = rootColorUB<1>(allCandidates_);
    } else if (V_ <= 128) {
      lbOut = greedyLB<2>(allCandidates_);
      ubOut = rootColorUB<2>(allCandidates_);
    } else {
      lbOut = greedyLB<3>(allCandidates_);
      ubOut = rootColorUB<3>(allCandidates_);
    }
  }

  int solvePrepared(
      int initLB,
      Bits* outBuf, std::size_t outCap, std::size_t& outCount, bool& outOverflow,
      int n, const Cell* fixedCells, int fixedCnt) {
    n_ = n;
    outBuf_ = outBuf;
    outCap_ = outCap;
    outCount_ = 0;
    outOverflow_ = false;
    directRes_ = nullptr;
    fixedCells_ = fixedCells;
    fixedCnt_ = fixedCnt;

    if (V_ == 0) {
      best_ = 0;
      record(Bits{});
      outCount = outCount_;
      outOverflow = outOverflow_;
      return 0;
    }
    if (V_ == 1) {
      best_ = 1;
      record(Bits{1ULL, 0ULL, 0ULL});
      outCount = outCount_;
      outOverflow = outOverflow_;
      return 1;
    }

    best_ = initLB;
    placed_ = {};
    if (V_ <= 64) {
      findBest<1>(0, allCandidates_);
      emitExact<1>(0, allCandidates_);
    } else if (V_ <= 128) {
      findBest<2>(0, allCandidates_);
      emitExact<2>(0, allCandidates_);
    } else {
      findBest<3>(0, allCandidates_);
      emitExact<3>(0, allCandidates_);
    }

    outCount = outCount_;
    outOverflow = outOverflow_;
    return best_;
  }

  void reEmitDirect(int targetBest, Solutions* directRes) {
    directRes_ = directRes;
    best_ = targetBest;
    placed_ = {};
    if (V_ <= 64) emitExact<1>(0, allCandidates_);
    else if (V_ <= 128) emitExact<2>(0, allCandidates_);
    else emitExact<3>(0, allCandidates_);
  }

  const std::uint8_t* origCells() const { return origCell_; }

 private:
  __attribute__((always_inline)) inline void record(const Bits& b) {
    if (directRes_) {
      Cell buf[maxCells];
      int len = 0;
      for (int i = 0; i < fixedCnt_; ++i) buf[len++] = fixedCells_[i];
      for (int w = 0; w < 3; ++w) {
        for (Word m = b[w]; m; m &= m - 1ULL) {
          const int cell = origCell_[64 * w + ctz64(m)];
          buf[len++] = {cell / n_, cell % n_};
        }
      }
      directRes_->emplace_back(buf, buf + len);
      return;
    }
    if (outCount_ < outCap_) outBuf_[outCount_] = b;
    else outOverflow_ = true;
    ++outCount_;
  }

  template <int NW>
  int rootColorUB(Bits remaining) const {
    int color = 0;
    while (anyBits<NW>(remaining)) {
      ++color;
      Bits group = remaining;
      for (int w = 0; w < NW; ++w) {
        while (group[w]) {
          const Word bit = group[w] & (0ULL - group[w]);
          const int v = 64 * w + ctz64(bit);
          remaining[w] ^= bit;
          group[w] ^= bit;
          for (int j = w; j < NW; ++j) group[j] &= blocked_[v][j];
        }
      }
    }
    return color;
  }

  template <int NW>
  int greedyLB(const Bits& all) const {
    int bestLB = 0;
    {
      Bits rem = all;
      Bits chosen{};
      int sz = 0;
      for (int w = 0; w < NW; ++w) {
        while (rem[w]) {
          const Word bit = rem[w] & (0ULL - rem[w]);
          const int v = 64 * w + ctz64(bit);
          chosen[w] |= bit;
          ++sz;
          for (int j = w; j < NW; ++j) rem[j] &= ~blocked_[v][j];
        }
      }
      bool improved = true;
      while (improved) {
        improved = false;
        for (int w = 0; w < NW && !improved; ++w) {
          for (Word cm = chosen[w]; cm; cm &= cm - 1ULL) {
            const Word bit = cm & (0ULL - cm);
            Bits withoutU = chosen;
            withoutU[w] ^= bit;
            Bits avail = all;
            for (int j = 0; j < NW; ++j) avail[j] &= ~withoutU[j];
            for (int ww = 0; ww < NW; ++ww)
              for (Word m = withoutU[ww]; m; m &= m - 1ULL) {
                const int x = 64 * ww + ctz64(m);
                for (int j = 0; j < NW; ++j) avail[j] &= ~blocked_[x][j];
              }
            avail[w] &= ~bit;
            for (int wa = 0; wa < NW && !improved; ++wa) {
              for (Word ma = avail[wa]; ma; ma &= ma - 1ULL) {
                const Word ba = ma & (0ULL - ma);
                const int a = 64 * wa + ctz64(ba);
                for (int wb = wa; wb < NW; ++wb) {
                  Word mb = avail[wb] & ~blocked_[a][wb];
                  if (wb == wa) mb &= ~(ba | (ba - 1ULL));
                  if (mb) {
                    const Word bb = mb & (0ULL - mb);
                    chosen = withoutU;
                    chosen[wa] |= ba;
                    chosen[wb] |= bb;
                    ++sz;
                    improved = true;
                    break;
                  }
                }
                if (improved) break;
              }
            }
          }
        }
      }
      if (sz > bestLB) bestLB = sz;
    }
    {
      Bits rem = all;
      int sz = 0;
      while (anyBits<NW>(rem)) {
        int bestV = -1, bestD = maxCells + 1;
        for (int w = 0; w < NW; ++w) {
          for (Word m = rem[w]; m; m &= m - 1ULL) {
            const int v = 64 * w + ctz64(m);
            int d = 0;
            for (int j = 0; j < NW; ++j) d += popcnt64(rem[j] & blocked_[v][j]);
            if (d < bestD) { bestD = d; bestV = v; if (d <= 1) break; }
          }
          if (bestD <= 1) break;
        }
        ++sz;
        for (int j = 0; j < NW; ++j) rem[j] &= ~blocked_[bestV][j];
      }
      if (sz > bestLB) bestLB = sz;
    }
    return bestLB;
  }

  template <int NW>
  void findBest(int depth, Bits pool) {
    const int need = best_ + 1 - depth;
    const int remPop = popcntBits<NW>(pool);
    if (remPop < need) return;
    if (need <= 1) {
      if (remPop > 0) best_ = depth + 1;
      if (remPop < 2) return;
    }

    const int skipColors = best_ - depth;
    Bits remaining = pool;
    int built = 0;
    for (int c = 0; c < skipColors; ++c) {
      if (!anyBits<NW>(remaining)) return;
      Bits group = remaining;
      for (int w = 0; w < NW; ++w) {
        while (group[w]) {
          const Word bit = group[w] & (0ULL - group[w]);
          const int v = 64 * w + ctz64(bit);
          remaining[w] ^= bit;
          group[w] ^= bit;
          for (int j = w; j < NW; ++j) group[j] &= blocked_[v][j];
        }
      }
      ++built;
    }
    if (!anyBits<NW>(remaining)) return;

    std::uint8_t ordV[maxCells], ordC[maxCells];
    int ordSz = 0;
    for (int color = built + 1; anyBits<NW>(remaining); ++color) {
      Bits group = remaining;
      for (int w = 0; w < NW; ++w) {
        while (group[w]) {
          const Word bit = group[w] & (0ULL - group[w]);
          const int v = 64 * w + ctz64(bit);
          ordV[ordSz] = static_cast<std::uint8_t>(v);
          ordC[ordSz] = static_cast<std::uint8_t>(color);
          ++ordSz;
          remaining[w] ^= bit;
          group[w] ^= bit;
          for (int j = w; j < NW; ++j) group[j] &= blocked_[v][j];
        }
      }
    }

    for (int i = ordSz - 1; i >= 0; --i) {
      if (depth + static_cast<int>(ordC[i]) <= best_) break;
      const int v = ordV[i];
      pool[v / 64] ^= (Word{1} << (v % 64));
      Bits next{};
      Word anyNext = 0;
      for (int j = 0; j < NW; ++j) {
        next[j] = pool[j] & ~blocked_[v][j];
        anyNext |= next[j];
      }
      if (anyNext) {
        findBest<NW>(depth + 1, next);
      } else if (depth + 1 > best_) {
        best_ = depth + 1;
      }
    }
  }

  template <int NW>
  void emitExact(int depth, Bits pool) {
    const int need = best_ - depth;
    if (need == 1) {
      for (int w = 0; w < NW; ++w) {
        for (Word m = pool[w]; m; m &= m - 1ULL) {
          const Word bit = m & (0ULL - m);
          placed_[w] ^= bit;
          record(placed_);
          placed_[w] ^= bit;
        }
      }
      return;
    }
    const int remPop = popcntBits<NW>(pool);
    if (remPop < need) return;
    if (need == 2) {
      for (int w1 = 0; w1 < NW; ++w1) {
        Word rem1 = pool[w1];
        while (rem1) {
          const Word b1 = rem1 & (0ULL - rem1);
          rem1 ^= b1;
          const int v1 = 64 * w1 + ctz64(b1);
          placed_[w1] ^= b1;
          Word same = rem1 & ~blocked_[v1][w1];
          while (same) {
            const Word b2 = same & (0ULL - same);
            same ^= b2;
            placed_[w1] ^= b2;
            record(placed_);
            placed_[w1] ^= b2;
          }
          for (int w2 = w1 + 1; w2 < NW; ++w2) {
            Word other = pool[w2] & ~blocked_[v1][w2];
            while (other) {
              const Word b2 = other & (0ULL - other);
              other ^= b2;
              placed_[w2] ^= b2;
              record(placed_);
              placed_[w2] ^= b2;
            }
          }
          placed_[w1] ^= b1;
        }
      }
      return;
    }

    const int skipColors = need - 1;
    Bits remaining = pool;
    int built = 0;
    for (int c = 0; c < skipColors; ++c) {
      if (!anyBits<NW>(remaining)) return;
      Bits group = remaining;
      for (int w = 0; w < NW; ++w) {
        while (group[w]) {
          const Word bit = group[w] & (0ULL - group[w]);
          const int v = 64 * w + ctz64(bit);
          remaining[w] ^= bit;
          group[w] ^= bit;
          for (int j = w; j < NW; ++j) group[j] &= blocked_[v][j];
        }
      }
      ++built;
    }
    if (!anyBits<NW>(remaining)) return;

    std::uint8_t ordV[maxCells], ordC[maxCells];
    int ordSz = 0;
    for (int color = built + 1; anyBits<NW>(remaining); ++color) {
      Bits group = remaining;
      for (int w = 0; w < NW; ++w) {
        while (group[w]) {
          const Word bit = group[w] & (0ULL - group[w]);
          const int v = 64 * w + ctz64(bit);
          ordV[ordSz] = static_cast<std::uint8_t>(v);
          ordC[ordSz] = static_cast<std::uint8_t>(color);
          ++ordSz;
          remaining[w] ^= bit;
          group[w] ^= bit;
          for (int j = w; j < NW; ++j) group[j] &= blocked_[v][j];
        }
      }
    }

    for (int i = ordSz - 1; i >= 0; --i) {
      if (depth + static_cast<int>(ordC[i]) < best_) break;
      const int v = ordV[i];
      const int vw = v / 64;
      const Word vbit = Word{1} << (v % 64);
      pool[vw] ^= vbit;
      Bits next{};
      Word anyNext = 0;
      for (int j = 0; j < NW; ++j) {
        next[j] = pool[j] & ~blocked_[v][j];
        anyNext |= next[j];
      }
      if (!anyNext) continue;
      placed_[vw] ^= vbit;
      emitExact<NW>(depth + 1, next);
      placed_[vw] ^= vbit;
    }
  }

  int n_ = 0;
  int V_ = 0;
  int best_ = 0;
  Bits allCandidates_{};
  std::uint8_t origCell_[maxCells];
  Bits blocked_[maxCells];
  Bits placed_{};
  Bits* outBuf_ = nullptr;
  std::size_t outCap_ = 0;
  std::size_t outCount_ = 0;
  bool outOverflow_ = false;
  Solutions* directRes_ = nullptr;
  const Cell* fixedCells_ = nullptr;
  int fixedCnt_ = 0;
};

class SegmentSearch {
 public:
  Solutions run(int n, const std::vector<std::string>& grid) {
    n_ = n;
    Lines lines[4];
    constexpr int dr[] = {0, 1, 1, 1}, dc[] = {1, 0, 1, -1};
    auto open = [&](int r, int c) {
      return r >= 0 && c >= 0 && r < n && c < n && grid[r][c] == '.';
    };
    for (int d = 0; d < 4; ++d) {
      for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
          if (!open(r, c) || open(r - dr[d], c - dc[d])) continue;
          auto& seg = lines[d].segments[lines[d].count++];
          seg.size = 0;
          for (int i = r, j = c; open(i, j); i += dr[d], j += dc[d]) {
            seg.cells[seg.size++] = static_cast<std::uint8_t>(i * n + j);
          }
        }
      }
    }
    int order[4] = {0, 1, 2, 3};
    std::sort(order, order + 4, [&](int a, int b) {
      return lines[a].count != lines[b].count ? lines[a].count < lines[b].count : a < b;
    });
    if (lines[order[0]].count == 0) return {Board{}};

    const int nCells = n * n;
    Bits cellAdj[maxCells]{};
    Bits openMask{};
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c)
        if (grid[r][c] == '.') {
          const int id = r * n + c;
          openMask[id / 64] |= (Word{1} << (id % 64));
        }
    for (int d = 0; d < 4; ++d) {
      for (int s = 0; s < lines[d].count; ++s) {
        const Segment& seg = lines[d].segments[s];
        Bits members{};
        for (int j = 0; j < seg.size; ++j) {
          const int u = seg.cells[j];
          members[u / 64] |= (Word{1} << (u % 64));
        }
        for (int j = 0; j < seg.size; ++j) {
          const int u = seg.cells[j];
          for (int w = 0; w < 3; ++w) cellAdj[u][w] |= members[w];
        }
      }
    }
    Cell fixedCells[maxCells];
    int fixedCnt = 0;
    Bits remCells{};
    for (int u = 0; u < nCells; ++u) {
      if (!(openMask[u / 64] & (Word{1} << (u % 64)))) continue;
      cellAdj[u][u / 64] &= ~(Word{1} << (u % 64));
      if ((cellAdj[u][0] | cellAdj[u][1] | cellAdj[u][2]) == 0) {
        fixedCells[fixedCnt++] = {u / n, u % n};
      } else {
        remCells[u / 64] |= (Word{1} << (u % 64));
      }
    }
    if ((remCells[0] | remCells[1] | remCells[2]) == 0) {
      Solutions res;
      res.reserve(1);
      res.emplace_back(fixedCells, fixedCells + fixedCnt);
      return res;
    }

    std::uint8_t compLists[maxCells];
    int compStart[maxCells + 1];
    int numComps = 0;
    int listPos = 0;
    Bits unvisited = remCells;
    while (unvisited[0] | unvisited[1] | unvisited[2]) {
      compStart[numComps] = listPos;
      int w0 = unvisited[0] ? 0 : (unvisited[1] ? 1 : 2);
      int first = 64 * w0 + ctz64(unvisited[w0]);
      unvisited[w0] ^= (Word{1} << (first % 64));
      Bits frontier{};
      frontier[w0] = (Word{1} << (first % 64));
      compLists[listPos++] = static_cast<std::uint8_t>(first);
      while (frontier[0] | frontier[1] | frontier[2]) {
        Bits nextF{};
        for (int w = 0; w < 3; ++w) {
          for (Word m = frontier[w]; m; m &= m - 1ULL) {
            const int u = 64 * w + ctz64(m);
            for (int j = 0; j < 3; ++j) {
              const Word discovered = unvisited[j] & cellAdj[u][j];
              if (discovered) {
                unvisited[j] ^= discovered;
                nextF[j] |= discovered;
              }
            }
          }
        }
        for (int w = 0; w < 3; ++w)
          for (Word m = nextF[w]; m; m &= m - 1ULL)
            compLists[listPos++] = static_cast<std::uint8_t>(64 * w + ctz64(m));
        frontier = nextF;
      }
      ++numComps;
    }
    compStart[numComps] = listPos;

    if (numComps >= 2) {
      return solveComponents(n, numComps, compLists, compStart, cellAdj, fixedCells, fixedCnt);
    }

    const int minSegs = lines[order[0]].count;
    if (minSegs >= 2 * n) {
      FastTwoPassBBMC clique;
      clique.prepare(compLists, listPos, cellAdj);
      int greedyLB = 0, colorUB = minSegs;
      clique.estimateBounds(greedyLB, colorUB);
      std::size_t cnt = 0;
      bool ovf = false;
      const int best = clique.solvePrepared(
          greedyLB, sols_.buf, CompactBitsStore::kStackCap, cnt, ovf, n, fixedCells, fixedCnt);
      Solutions result;
      result.reserve(cnt);
      if (!ovf) {
        const std::uint8_t* orig = clique.origCells();
        Cell buf[maxCells];
        for (int i = 0; i < fixedCnt; ++i) buf[i] = fixedCells[i];
        for (std::size_t idx = 0; idx < cnt; ++idx) {
          const Bits& b = sols_.buf[idx];
          int len = fixedCnt;
          for (int w = 0; w < 3; ++w)
            for (Word m = b[w]; m; m &= m - 1ULL) {
              const int cell = orig[64 * w + ctz64(m)];
              buf[len++] = {cell / n, cell % n};
            }
          result.emplace_back(buf, buf + len);
        }
        return result;
      }
      clique.reEmitDirect(best, &result);
      return result;
    }

    for (int a = 0; a < 2; ++a) axes_[a].pack(lines[order[a]]);
    for (int i = 0; i < n * n; ++i) conflicts_[i] = {};
    Candidates initial{};
    for (int d = 0; d < 4; ++d) {
      for (int s = 0; s < lines[d].count; ++s) {
        const Segment& seg = lines[d].segments[s];
        Candidates members{};
        for (int a = 0; a < 2; ++a) {
          for (int j = 0; j < seg.size; ++j) {
            const int slot = axes_[a].slot[seg.cells[j]];
            members[a][slot / 64] |= (Word{1} << (slot % 64));
          }
        }
        for (int a = 0; a < 2; ++a) {
          if (d == order[a]) {
            const int end = axes_[a].slot[seg.cells[seg.size - 1]];
            axes_[a].crossMask[end] = members[1 - a];
          }
          for (int w = 0; w < 3; ++w) initial[a][w] |= members[a][w];
          for (int j = 0; j < seg.size; ++j) {
            auto& attacked = conflicts_[seg.cells[j]][a];
            for (int w = 0; w < 3; ++w) attacked[w] |= members[a][w];
          }
        }
      }
    }

    sols_.reset();
    placed_ = {};
    directOut_ = nullptr;
    const int maxSlots = std::max(axes_[0].maxPos, axes_[1].maxPos);
    for (int target = minSegs; target > 0; --target) {
      if (maxSlots <= 64) search<1>(initial, target);
      else if (maxSlots <= 128) search<2>(initial, target);
      else search<3>(initial, target);
      if (sols_.count) {
        Solutions result;
        result.reserve(sols_.count);
        if (!sols_.overflowed) {
          Cell buf[maxCells];
          for (std::size_t idx = 0; idx < sols_.count; ++idx) {
            const Bits& placement = sols_.buf[idx];
            int len = 0;
            for (int w = 0; w < 3; ++w)
              for (Word bits = placement[w]; bits; bits &= bits - 1ULL) {
                const int cell = axes_[0].cell[64 * w + ctz64(bits)];
                buf[len++] = {cell / n, cell % n};
              }
            result.emplace_back(buf, buf + len);
          }
          return result;
        }
        directOut_ = &result;
        placed_ = {};
        if (maxSlots <= 64) search<1>(initial, target);
        else if (maxSlots <= 128) search<2>(initial, target);
        else search<3>(initial, target);
        return result;
      }
    }
    return {Board{}};
  }

 private:
  Solutions solveComponents(
      int n, int numComps, const std::uint8_t* compLists, const int* compStart,
      const Bits* cellAdj, const Cell* fixedCells, int fixedCnt) {
    static constexpr std::size_t kPoolCap = 4096;
    Bits pool[kPoolCap];
    std::size_t poolUsed = 0;
    std::size_t compOff[maxCells];
    std::size_t compCnt[maxCells];
    std::uint8_t compOrig[maxCells];
    int compOrigOff[maxCells];
    int totalOrig = 0;
    std::size_t totalProduct = 1;
    bool anyOverflow = false;

    for (int c = 0; c < numComps; ++c) {
      const int start = compStart[c];
      const int vCnt = compStart[c + 1] - start;
      compOff[c] = poolUsed;
      compOrigOff[c] = totalOrig;
      if (vCnt == 2) {
        compOrig[totalOrig++] = compLists[start];
        compOrig[totalOrig++] = compLists[start + 1];
        if (poolUsed + 2 <= kPoolCap) {
          pool[poolUsed++] = {1ULL, 0ULL, 0ULL};
          pool[poolUsed++] = {2ULL, 0ULL, 0ULL};
        } else {
          anyOverflow = true;
        }
        compCnt[c] = 2;
        totalProduct *= 2;
        continue;
      }
      FastTwoPassBBMC solver;
      solver.prepare(compLists + start, vCnt, cellAdj);
      int lb = 0, ub = 0;
      solver.estimateBounds(lb, ub);
      std::size_t cnt = 0;
      bool ovf = false;
      const std::size_t avail = (poolUsed < kPoolCap) ? (kPoolCap - poolUsed) : 0;
      solver.solvePrepared(lb, pool + poolUsed, avail, cnt, ovf, n, nullptr, 0);
      if (ovf) anyOverflow = true;
      const std::uint8_t* orig = solver.origCells();
      for (int i = 0; i < vCnt; ++i) compOrig[totalOrig++] = orig[i];
      compCnt[c] = cnt;
      poolUsed += (cnt < avail) ? cnt : avail;
      totalProduct *= cnt;
    }

    if (anyOverflow) {
      std::uint8_t allList[maxCells];
      int totalV = compStart[numComps];
      for (int i = 0; i < totalV; ++i) allList[i] = compLists[i];
      FastTwoPassBBMC clique;
      clique.prepare(allList, totalV, cellAdj);
      int lb = 0, ub = 0;
      clique.estimateBounds(lb, ub);
      std::size_t cnt = 0;
      bool ovf = false;
      const int best = clique.solvePrepared(lb, sols_.buf, CompactBitsStore::kStackCap, cnt, ovf, n, fixedCells, fixedCnt);
      Solutions result;
      result.reserve(cnt);
      clique.reEmitDirect(best, &result);
      return result;
    }

    Solutions result;
    result.reserve(totalProduct);
    Cell curBoard[maxCells];
    for (int i = 0; i < fixedCnt; ++i) curBoard[i] = fixedCells[i];

    auto expandProd = [&](auto&& self, int ci, int curLen) -> void {
      if (ci == numComps) {
        result.emplace_back(curBoard, curBoard + curLen);
        return;
      }
      const std::size_t off = compOff[ci];
      const std::size_t cnt = compCnt[ci];
      const std::uint8_t* orig = compOrig + compOrigOff[ci];
      for (std::size_t s = 0; s < cnt; ++s) {
        const Bits& b = pool[off + s];
        int len = curLen;
        for (int w = 0; w < 3; ++w)
          for (Word m = b[w]; m; m &= m - 1ULL) {
            const int cell = orig[64 * w + ctz64(m)];
            curBoard[len++] = {cell / n, cell % n};
          }
        self(self, ci + 1, len);
      }
    };
    expandProd(expandProd, 0, fixedCnt);
    return result;
  }

  struct Choice {
    int axis = 0, end = 0, size = maxSide + 1;
    Word options = 0;
  };

  __attribute__((always_inline)) inline void emitPlaced() {
    if (directOut_) {
      Cell buf[maxCells];
      int len = 0;
      for (int w = 0; w < 3; ++w)
        for (Word bits = placed_[w]; bits; bits &= bits - 1ULL) {
          const int cell = axes_[0].cell[64 * w + ctz64(bits)];
          buf[len++] = {cell / n_, cell % n_};
        }
      directOut_->emplace_back(buf, buf + len);
    } else {
      sols_.add(placed_);
    }
  }

  template <int NW>
  __attribute__((always_inline)) inline void select(
      int a, const Bits& free, const Bits& active, Choice& best) const {
    for (int w = 0; w < NW; ++w) {
      for (Word ends = active[w]; ends; ends &= ends - 1ULL) {
        const int end = 64 * w + ctz64(ends);
        const Word options = free[w] & axes_[a].segmentMask[end];
        if (!(options & (options - 1ULL))) {
          best = {a, end, 1, options};
          return;
        }
        const int size = popcnt64(options);
        if (size < best.size) {
          best = {a, end, size, options};
        }
      }
    }
  }

  template <int NW>
  void search(const Candidates& free, int need) {
    if (need == 1) {
      for (int w = 0; w < NW; ++w) {
        for (Word cells = free[0][w]; cells; cells &= cells - 1ULL) {
          const Word queen = cells & (0ULL - cells);
          placed_[w] ^= queen;
          emitPlaced();
          placed_[w] ^= queen;
        }
      }
      return;
    }
    if (need == 2) {
      for (int w1 = 0; w1 < NW; ++w1) {
        Word rem1 = free[0][w1];
        while (rem1) {
          const Word q1 = rem1 & (0ULL - rem1);
          rem1 ^= q1;
          const int slot1 = 64 * w1 + ctz64(q1);
          const Bits& conf = conflicts_[axes_[0].cell[slot1]][0];
          placed_[w1] ^= q1;
          Word same = rem1 & ~conf[w1];
          while (same) {
            const Word q2 = same & (0ULL - same);
            same ^= q2;
            placed_[w1] ^= q2;
            emitPlaced();
            placed_[w1] ^= q2;
          }
          for (int w2 = w1 + 1; w2 < NW; ++w2) {
            Word other = free[0][w2] & ~conf[w2];
            while (other) {
              const Word q2 = other & (0ULL - other);
              other ^= q2;
              placed_[w2] ^= q2;
              emitPlaced();
              placed_[w2] ^= q2;
            }
          }
          placed_[w1] ^= q1;
        }
      }
      return;
    }

    Bits active0{}, active1{};
    const int h = axes_[0].activeSegments<NW>(free[0], active0);
    if (h < need) return;
    const int v = axes_[1].activeSegments<NW>(free[1], active1);
    if (v < need) return;

    Choice best;
    const int primary = (h <= v) ? 0 : 1;
    select<NW>(primary, free[primary], primary == 0 ? active0 : active1, best);
    if (h == v && best.size > 1) {
      select<NW>(1 - primary, free[1 - primary], primary == 0 ? active1 : active0, best);
    }

    const int axis = best.axis, word = best.end / 64;
    for (Word choices = best.options; choices; choices &= choices - 1ULL) {
      const int cell = axes_[axis].cell[word * 64 + ctz64(choices)];
      const int slot = axes_[0].slot[cell];
      const Word queen = Word{1} << (slot % 64);
      Candidates next{};
      for (int a = 0; a < 2; ++a)
        for (int w = 0; w < NW; ++w)
          next[a][w] = free[a][w] & ~conflicts_[cell][a][w];
      placed_[slot / 64] ^= queen;
      search<NW>(next, need - 1);
      placed_[slot / 64] ^= queen;
    }
    if ((axis == 0 ? h : v) > need) {
      Candidates skipped = free;
      skipped[axis][word] &= ~best.options;
      for (int w = 0; w < NW; ++w)
        skipped[1 - axis][w] &= ~axes_[axis].crossMask[best.end][w];
      search<NW>(skipped, need);
    }
  }

  int n_ = 0;
  Axis axes_[2];
  std::array<Candidates, maxCells> conflicts_{};
  Bits placed_{};
  CompactBitsStore sols_;
  Solutions* directOut_ = nullptr;
};

__attribute__((noinline)) Solutions runFullLine(int n, const std::vector<std::string>& grid) {
  FullLineSearch lines;
  return lines.run(n, grid);
}

__attribute__((noinline)) Solutions runSegment(int n, const std::vector<std::string>& grid) {
  SegmentSearch search;
  return search.run(n, grid);
}

bool hasNoSplittingWall(int n, const std::vector<std::string>& grid) {
  constexpr int dr[4] = {0, 1, 1, 1};
  constexpr int dc[4] = {1, 0, 1, -1};
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'W') continue;
      for (int d = 0; d < 4; ++d) {
        bool leftFree = false, rightFree = false;
        for (int rr = r - dr[d], cc = c - dc[d]; rr >= 0 && cc >= 0 && rr < n && cc < n; rr -= dr[d], cc -= dc[d]) {
          if (grid[rr][cc] == '.') { leftFree = true; break; }
        }
        if (!leftFree) continue;
        for (int rr = r + dr[d], cc = c + dc[d]; rr >= 0 && cc >= 0 && rr < n && cc < n; rr += dr[d], cc += dc[d]) {
          if (grid[rr][cc] == '.') { rightFree = true; break; }
        }
        if (rightFree) return false;
      }
    }
  }
  return true;
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n < 4 || n > maxSide || static_cast<int>(grid.size()) != n) return {};
  int wallCount = 0;
  for (const auto& row : grid) {
    if (static_cast<int>(row.size()) != n) return {};
    for (char ch : row) if (ch == 'W') ++wallCount;
  }
  if (wallCount == 0) {
    switch (n) {
      case 4:  return SmallD4WalledEmpty<4>().run();
      case 5:  return SmallD4WalledEmpty<5>().run();
      case 6:  return SmallD4WalledEmpty<6>().run();
      case 7:  return SmallD4WalledEmpty<7>().run();
      case 8:  return SmallD4WalledEmpty<8>().run();
      case 9:  return SmallD4WalledEmpty<9>().run();
      case 10: return runEmptyWalledStrip<10>(nullptr, false);
      case 11: return runEmptyWalledStrip<11>(nullptr, false);
      case 12: return runEmptyWalledStrip<12>(nullptr, false);
      default: return {};
    }
  }
  if (n >= 10 && wallCount <= 16 && hasNoSplittingWall(n, grid)) {
    Solutions mitm;
    if (n == 10) mitm = runEmptyWalledStrip<10>(&grid, true);
    else if (n == 11) mitm = runEmptyWalledStrip<11>(&grid, true);
    else mitm = runEmptyWalledStrip<12>(&grid, true);
    if (!mitm.empty()) return mitm;
  }
  auto full = runFullLine(n, grid);
  if (!full.empty()) return full;
  return runSegment(n, grid);
}
