#include <array>
#include <cstdint>
#include <memory>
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

struct Layout {
  Word diagonals;
  Mask path;
};

struct StripGroup {
  Layout items[6];
  unsigned size;
};

template <int Height>
struct HalfLayouts {
  static constexpr unsigned capacity = (Height == 5) ? 128 : 728;
  Mask diagonals[capacity];
  Mask paths[capacity];
  unsigned size;
};

template <int N>
struct PendingNormalOrbits {
  static constexpr unsigned kStackCap = (N == 10) ? 256 : (N == 11 ? 800 : 128);
  struct Block {
    std::unique_ptr<Block> previous;
    std::array<Word, 256> paths;
    unsigned used = 0;
  };
  std::array<Word, kStackCap> stackPaths;
  unsigned stackUsed = 0;
  std::unique_ptr<Block> last;
  std::size_t total = 0;

  __attribute__((always_inline)) inline void add(Word hit) {
    if (stackUsed < kStackCap) {
      stackPaths[stackUsed++] = hit;
      return;
    }
    if (!last || last->used == last->paths.size()) {
      std::unique_ptr<Block> next(new Block);
      next->previous = std::move(last);
      last = std::move(next);
    }
    last->paths[last->used++] = hit;
  }

  Results expand() {
    Results results;
    results.reserve(total);
    auto emit = [&](Word hit) {
      Word path = hit;
      const unsigned images = static_cast<unsigned>(hit >> (4 * N));
      std::array<int, N> rows;
      for (auto& c : rows) {
        c = static_cast<int>(path & 15u);
        path >>= 4;
      }
      results.emplace_back(rows.begin(), rows.end());
      if (images & 4u) results.emplace_back(rows.rbegin(), rows.rend());
      if (images & 2u) {
        for (auto& c : rows) c = N - 1 - c;
        results.emplace_back(rows.begin(), rows.end());
        if (images & 8u) results.emplace_back(rows.rbegin(), rows.rend());
      }
    };
    while (last) {
      for (unsigned i = 1; i < last->used; ++i) emit(last->paths[i]);
      const Word finalPath = last->paths[0];
      auto prev = std::move(last->previous);
      last = std::move(prev);
      emit(finalPath);
    }
    for (unsigned i = 0; i < stackUsed; ++i) emit(stackPaths[i]);
    return results;
  }
};

template <int N>
struct StripSearchNormal {
  static constexpr Mask board = (1u << N) - 1u;
  std::array<std::uint8_t, 1u << N> index{};
  std::array<StripGroup, 1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6> groups;
  unsigned groupCount = 0;
  HalfLayouts<N / 2> top;
  HalfLayouts<N - N / 2> bottom;

  void generateShortStrips(int row, Mask used, Word diagonals, Mask path,
                           Word reversedDiagonals, Mask reversedPath) {
    if (row >= 2 && path < reversedPath) {
      if constexpr (N == 12) {
        if (row == 3) {
          auto& g = groups[index[used]];
          g.items[g.size++] = {reversedDiagonals, reversedPath};
          g.items[g.size++] = {diagonals, path};
        }
      } else {
        auto& g = groups[index[used]];
        g.items[g.size++] = {reversedDiagonals, reversedPath};
        g.items[g.size++] = {diagonals, path};
      }
    }
    if (row == 3) return;
    for (Mask free = board ^ used; free; free &= free - 1u) {
      const Mask bit = free & (0u - free);
      const int col = ctz32(bit);
      const Word d = ((Word(bit) << 32) | (1u << (N - 1 - col))) << row;
      if (!(d & diagonals)) {
        generateShortStrips(
            row + 1, used | bit, diagonals | d, path | (col << (4 * row)),
            (reversedDiagonals << 1) | (d >> row), (reversedPath << 4) | col);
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
              const auto u = upperGroup.items[upper], l = lowerGroup.items[lower];
              const Word d = l.diagonals << (Height / 2);
              const unsigned k = result.size;
              const bool valid = (d & u.diagonals) == 0;
              const Word attacks = (d | u.diagonals) >> shift;
              result.diagonals[k] = ((attacks >> 16) & 0x7fff0000u) | (attacks & 0x7fffu);
              result.paths[k] = u.path | (l.path << (4 * (Height / 2)));
              if constexpr (Height % 2 == 0) {
                const auto ru = upperGroup.items[upper ^ 1], rl = lowerGroup.items[lower ^ 1];
                const Word rev = (rl.diagonals | (ru.diagonals << (Height / 2))) >> shift;
                result.diagonals[k + 1] = ((rev >> 16) & 0x7fff0000u) | (rev & 0x7fffu);
                result.paths[k + 1] = rl.path | (ru.path << (4 * (Height / 2)));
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

  static Mask nextSet(Mask set) {
    const Mask bit = set & (0u - set);
    const Mask carry = set + bit;
    return carry | (((carry ^ set) >> 2) >> ctz32(bit));
  }

  void run(PendingNormalOrbits<N>& pending) {
    for (int i = 0; i < N; ++i) {
      for (int j = i + 1; j < N; ++j) {
        const Mask pair = (1u << i) | (1u << j);
        if constexpr (N != 12) {
          index[pair] = static_cast<std::uint8_t>(++groupCount);
          groups[groupCount].size = 0;
        }
        for (int k = j + 1; k < N; ++k) {
          index[pair | (1u << k)] = static_cast<std::uint8_t>(++groupCount);
          groups[groupCount].size = 0;
        }
      }
    }
    generateShortStrips(0, 0, 0, 0, 0, 0);

    for (Mask a = (1u << (N / 2)) - 1u; a < board; a = nextSet(a)) {
      const Mask b = board ^ a, m = reverseMask(a, N);
      if (m < a) continue;
      Mask images = (a == m) ? 1u : 3u;
      if constexpr (N % 2 == 0) {
        if (b < a || (board ^ m) < a) continue;
        if (b != m) images |= (b == (board ^ m) ? 4u : 12u);
      }
      std::array<Mask, N> centerImages{};
      if constexpr (N % 2 != 0) {
        bool any = false;
        for (Mask cells = b; cells; cells &= cells - 1u) {
          const Mask q = cells & (0u - cells);
          const Mask lower = b ^ q, revLower = reverseMask(lower, N);
          const int c = ctz32(q), rev = N - 1 - c;
          const std::array<Mask, 4> keys{
              (a << 4) | Mask(c), (m << 4) | Mask(rev),
              (lower << 4) | Mask(c), (revLower << 4) | Mask(rev)};
          unsigned imageMask = 1u;
          for (int i = 1; i < 4; ++i) {
            if (keys[i] < keys[0]) {
              imageMask = 0;
              break;
            }
            bool dup = false;
            for (int j = 0; j < i; ++j) dup |= (keys[i] == keys[j]);
            if (!dup) imageMask |= (1u << i);
          }
          centerImages[c] = imageMask;
          any |= (imageMask != 0);
        }
        if (!any) continue;
      }

      buildHalf<N / 2>(a, top, N / 2);
      buildHalf<N - N / 2>(b, bottom, 0);

      const unsigned padded = (top.size + 7u) & ~7u;
      for (unsigned k = top.size; k < padded; ++k) top.diagonals[k] = 0x7fffffffu;

      const unsigned imgPop = static_cast<unsigned>(popcnt32(images));
      for (unsigned j = 0; j < bottom.size; ++j) {
        Mask imageMask = images;
        if constexpr (N % 2 != 0) imageMask = centerImages[bottom.paths[j] & 15u];
        if (!imageMask) continue;
        const Mask attacks = bottom.diagonals[j];
        const Word repeated = attacks | (Word(attacks) << 32);
        constexpr Word highBits = 0x8000000080000000ull;
        const Word prefix = (Word(bottom.paths[j]) << (4 * (N / 2))) |
                            (Word(imageMask) << (4 * N));
        const unsigned curPop = (N % 2 != 0) ? static_cast<unsigned>(popcnt32(imageMask)) : imgPop;

        for (unsigned start = 0; start < top.size; start += 8) {
          Word matches = 0;
          for (unsigned pair = 0; pair < 4; ++pair) {
            const unsigned k = start + 2 * pair;
            const Word both = top.diagonals[k] | (Word(top.diagonals[k + 1]) << 32);
            const Word overlap = both & repeated;
            matches |= ((highBits - overlap) & highBits) >> (31 - pair);
          }
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            const unsigned position = static_cast<unsigned>(ctz64(bit));
            const unsigned lane = 2 * (position & 3u) + (position >> 5);
            matches ^= bit;
            pending.add(top.paths[start + lane] | prefix);
            pending.total += curPop;
          }
        }
      }
    }
  }
};

template <int N>
Results runNormalStrip() {
  PendingNormalOrbits<N> pending;
  {
    StripSearchNormal<N> search;
    search.run(pending);
  }
  return pending.expand();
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
