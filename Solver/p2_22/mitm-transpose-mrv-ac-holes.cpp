#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <memory>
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

template <int Height>
struct HalfLayouts {
  static_assert(Height >= 4 && Height <= 6);
  static constexpr unsigned capacity =
      Height == 4 ? 24 : (Height == 5 ? 120 : 720);
  Mask diagonals[capacity];
  Mask paths[capacity];
  unsigned size;
};

template <int N>
struct PendingBoards {
  struct Block {
    std::unique_ptr<Block> previous;
    std::array<Word, (N < 8 ? 4 : (N < 10 ? 16 : 128))> paths;
    unsigned used = 0;
  };
  std::unique_ptr<Block> last;
  std::size_t count = 0, total = 0;
  Word firstPath = 0;
  std::array<std::array<unsigned char, N>, N> orientations;

  explicit PendingBoards(const std::vector<std::string>& grid) {
    for (int r = 0; r < N; ++r) {
      for (int c = 0; c < N; ++c) {
        orientations[r][c] = static_cast<unsigned char>(
            (grid[r][c] == '.') |
            ((grid[r][N - 1 - c] == '.') << 1) |
            ((grid[N - 1 - r][c] == '.') << 2) |
            ((grid[N - 1 - r][N - 1 - c] == '.') << 3));
      }
    }
  }

  __attribute__((always_inline)) inline void add(Word path) {
    Mask images = static_cast<Mask>(path >> (4 * N));
    Word cols = path;
    for (int r = 0; r < N && images; ++r, cols >>= 4) {
      images &= orientations[r][cols & 15u];
    }
    if (!images) return;
    total += static_cast<std::size_t>(popcnt32(images));
    path = (path & ((Word{1} << (4 * N)) - 1ULL)) | (Word(images) << (4 * N));
    if (count == 0) {
      firstPath = path;
      ++count;
      return;
    }
    if (!last || last->used == last->paths.size()) {
      std::unique_ptr<Block> next(new Block);
      next->previous = std::move(last);
      last = std::move(next);
    }
    last->paths[last->used++] = path;
    ++count;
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
      if (images & 1u) results.emplace_back(rows.begin(), rows.end());
      if (images & 4u) results.emplace_back(rows.rbegin(), rows.rend());
      if (images & 10u) {
        for (auto& c : rows) c = N - 1 - c;
        if (images & 2u) results.emplace_back(rows.begin(), rows.end());
        if (images & 8u) results.emplace_back(rows.rbegin(), rows.rend());
      }
    };
    while (last) {
      for (unsigned i = 1; i < last->used; ++i) emit(last->paths[i]);
      const Word finalPath = last->paths[0];
      auto previous = std::move(last->previous);
      last = std::move(previous);
      emit(finalPath);
    }
    if (count) emit(firstPath);
    return results;
  }
};

template <int N>
struct StripSearch {
  struct Layout {
    Word first;
    std::array<Word, 1 + ((N - N / 2) / 2 - (N / 2) / 2)> shifted;
    template <int Height>
    Word second() const {
      return shifted[Height / 2 - N / 4];
    }
  };
  struct StripGroup {
    Layout items[6];
    unsigned size;
  };
  static constexpr Mask board = (1u << N) - 1u;
  static_assert((N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6 <= 255);
  std::array<std::uint8_t, 1u << N> index{};
  std::array<StripGroup, 1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6> groups;
  unsigned groupCount = 0;
  HalfLayouts<N / 2> top;
  HalfLayouts<N - N / 2> bottom;
  static constexpr unsigned digits = (2 * (N - 1) + 3) / 4;
  std::array<Word, 32> planes;
  Word blocked[digits][16];

  void prepareShortStrips() {
    std::array<Word, N> ray;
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

  static Mask nextSet(Mask set) {
    const Mask bit = set & (0u - set);
    const Mask carry = set + bit;
    return carry | (((carry ^ set) >> 2) >> ctz32(bit));
  }

  void indexUpperDiagonals(unsigned start, unsigned length) {
    planes.fill(0);
    for (unsigned lane = 0; lane < std::min(length, 32u); ++lane) {
      planes[lane] = top.diagonals[start + lane];
    }
    for (unsigned lane = 32; lane < length; ++lane) {
      planes[lane - 32] |= Word(top.diagonals[start + lane]) << 32;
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
    for (unsigned digit = 0; digit < digits; ++digit) {
      auto& table = blocked[digit];
      table[0] = 0;
      for (unsigned bit = 0; bit < 4; ++bit) {
        for (unsigned m = 0; m < (1u << bit); ++m) {
          table[(1u << bit) + m] = table[m] | planes[4 * digit + bit];
        }
      }
    }
  }

  void run(PendingBoards<N>& pending) {
    prepareShortStrips();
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
      buildHalf<N - N / 2>(b, bottom, 0);

      for (unsigned start = 0; start < top.size; start += 64) {
        const unsigned length = std::min(64u, top.size - start);
        const Word valid = ~Word{0} >> (64 - length);
        if (length <= 8 || bottom.size <= 4) {
          for (unsigned j = 0; j < bottom.size; ++j) {
            Mask imageMask = images;
            if constexpr (N % 2 != 0) imageMask = centerImages[bottom.paths[j] & 15u];
            if (!imageMask) continue;
            const Word prefix = (Word(bottom.paths[j]) << (4 * (N / 2))) |
                                (Word(imageMask) << (4 * N));
            for (unsigned i = start; i < start + length; ++i) {
              if (top.diagonals[i] & bottom.diagonals[j]) continue;
              pending.add(prefix | top.paths[i]);
            }
          }
          continue;
        }
        indexUpperDiagonals(start, length);
        for (unsigned j = 0; j < bottom.size; ++j) {
          Mask imageMask = images;
          if constexpr (N % 2 != 0) imageMask = centerImages[bottom.paths[j] & 15u];
          if (!imageMask) continue;
          Mask rays = bottom.diagonals[j];
          Word conflicts = 0;
          for (unsigned digit = 0; digit < digits; ++digit, rays >>= 4) {
            conflicts |= blocked[digit][rays & 15u];
          }
          Word matches = valid & ~conflicts;
          while (matches) {
            const Word bit = matches & (0ULL - matches);
            const unsigned lane = static_cast<unsigned>(ctz64(bit));
            matches ^= bit;
            pending.add(top.paths[start + lane] |
                        (Word(bottom.paths[j]) << (4 * (N / 2))) |
                        (Word(imageMask) << (4 * N)));
          }
        }
      }
    }
  }
};

template <int N>
Results searchStrips(const std::vector<std::string>& grid) {
  PendingBoards<N> pending(grid);
  {
    std::unique_ptr<StripSearch<N>> search(new StripSearch<N>);
    search->run(pending);
  }
  return pending.expand();
}

struct DenseHolesSearch {
  static constexpr std::size_t kBatchSize = 128;
  using Batch = std::array<Word, kBatchSize>;

  int n;
  int mid;
  std::array<Mask, 12> allowed{};
  Batch first;
  std::vector<std::unique_ptr<Batch>> extra;
  std::size_t count = 0;
  std::size_t totalSolutions = 0;

  __attribute__((always_inline)) inline void record(Word path, bool mirrorPair = false) {
    const Word entry = path | (mirrorPair ? (Word{1} << 63) : 0ULL);
    if (count < kBatchSize) {
      first[count] = entry;
    } else {
      const std::size_t slot = count % kBatchSize;
      if (!slot) extra.push_back(std::make_unique<Batch>());
      (*extra.back())[slot] = entry;
    }
    ++count;
    totalSolutions += mirrorPair ? 2 : 1;
  }

  Results materialize() {
    Results results;
    results.reserve(totalSolutions);
    std::array<int, 12> rowBuf;
    const int m = n - 1;
    auto append = [&](const Batch& batch, std::size_t size) {
      for (std::size_t i = 0; i < size; ++i) {
        Word entry = batch[i];
        const bool mirrorPair = (entry >> 63) != 0;
        for (int r = 0; r < n; ++r, entry >>= 4) {
          rowBuf[r] = static_cast<int>(entry & 15u);
        }
        results.emplace_back(rowBuf.begin(), rowBuf.begin() + n);
        if (mirrorPair) {
          for (int r = 0; r < n; ++r) rowBuf[r] = m - rowBuf[r];
          results.emplace_back(rowBuf.begin(), rowBuf.begin() + n);
        }
      }
    };
    const std::size_t onStack = (count < kBatchSize) ? count : kBatchSize;
    std::size_t remaining = count - onStack;
    for (auto& batch : extra) {
      const std::size_t size = (remaining < kBatchSize) ? remaining : kBatchSize;
      append(*batch, size);
      batch.reset();
      remaining -= size;
    }
    append(first, onStack);
    return results;
  }

  __attribute__((always_inline)) inline Mask legal(int row, Mask free, Mask rising, Mask falling) const {
    return allowed[row] & free & ~((rising >> (n - 1 - row)) | (falling >> row));
  }

  template <bool MirrorPair>
  __attribute__((always_inline)) inline void finishPair(
      int firstRow, int secondRow, Mask free, Mask rising, Mask falling, Word path) {
    if (free & (free >> (secondRow - firstRow))) return;
    const Mask lastChoices = legal(secondRow, free, rising, falling);
    if (!lastChoices) return;
    for (Mask choices = legal(firstRow, free, rising, falling); choices; choices &= choices - 1u) {
      const Mask queen = choices & (0u - choices);
      const Mask last = free ^ queen;
      if (lastChoices & last) {
        const Word p = path |
                       (static_cast<Word>(ctz32(queen)) << (firstRow << 2)) |
                       (static_cast<Word>(ctz32(last)) << (secondRow << 2));
        record(p, MirrorPair);
      }
    }
  }

  template <int Mode>
  void search(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    int row = ctz32(rows);
    const Mask rest = rows & (rows - 1u);
    Mask choices = legal(row, free, rising, falling);
    if (!choices) return;

    if (!rest) {
      const int c = ctz32(choices);
      if constexpr (Mode == 2) {
        if (c < mid) {
          record(path | (static_cast<Word>(c) << (row << 2)), true);
        } else if ((n & 1) && c == mid) {
          record(path | (static_cast<Word>(c) << (row << 2)), false);
        }
      } else {
        record(path | (static_cast<Word>(c) << (row << 2)), Mode == 1);
      }
      return;
    }

    if constexpr (Mode != 2) {
      if (!(rest & (rest - 1u))) {
        finishPair<Mode == 1>(row, ctz32(rest), free, rising, falling, path);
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
      if (smallest > 1 && repeated != free) {
        const Mask singles = free ^ repeated;
        choices = singles & (0u - singles);
        for (Mask scan = rows; scan; scan &= scan - 1u) {
          row = ctz32(scan);
          if (legal(row, choices, rising, falling)) break;
        }
      }
    }

    const Mask nextRows = rows ^ (Mask{1} << row);
    const int shift = row << 2;

    if constexpr (Mode == 2) {
      Mask leftChoices = choices & ((Mask{1} << mid) - 1u);
      while (leftChoices) {
        const Mask queen = leftChoices & (0u - leftChoices);
        leftChoices ^= queen;
        const Word nextPath = path | (static_cast<Word>(ctz32(queen)) << shift);
        search<1>(nextRows, free ^ queen, rising | (queen << (n - 1 - row)),
                  falling | (queen << row), nextPath);
      }
      if (n & 1) {
        const Mask midQueen = choices & (Mask{1} << mid);
        if (midQueen) {
          const Word nextPath = path | (static_cast<Word>(mid) << shift);
          search<2>(nextRows, free ^ midQueen, rising | (midQueen << (n - 1 - row)),
                    falling | (midQueen << row), nextPath);
        }
      }
      return;
    }

    while (choices) {
      const Mask queen = choices & (0u - choices);
      choices ^= queen;
      const Word nextPath = path | (static_cast<Word>(ctz32(queen)) << shift);
      search<Mode>(nextRows, free ^ queen, rising | (queen << (n - 1 - row)),
                   falling | (queen << row), nextPath);
    }
  }
};

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n < 4 || n > 12 || grid.size() != static_cast<unsigned>(n)) return {};
  DenseHolesSearch dense{};
  dense.n = n;
  dense.mid = n / 2;
  int holes = 0;
  Mask cover = 0;
  bool mirrorSym = true;
  for (int r = 0; r < n; ++r) {
    if (grid[r].size() != static_cast<unsigned>(n)) return {};
    Mask rowM = 0, revM = 0;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == '.') {
        rowM |= (1u << c);
        revM |= (1u << (n - 1 - c));
      } else {
        ++holes;
      }
    }
    if (!rowM) return {};
    if (rowM != revM) mirrorSym = false;
    dense.allowed[r] = rowM;
    cover |= rowM;
  }
  const Mask full = (1u << n) - 1u;
  if (cover != full) return {};

  if (n <= 8 || holes * 4 >= n * n) {
    if (mirrorSym) {
      dense.search<2>(full, full, 0, 0, 0);
      return dense.materialize();
    }

    Mask rows = full, freeCols = full, rising = 0, falling = 0;
    Word path = 0;
    bool changed = true;
    while (changed && rows != 0u) {
      changed = false;
      Mask seen = 0u, repeated = 0u;
      for (Mask scan = rows; scan; scan &= scan - 1u) {
        const int r = ctz32(scan);
        const Mask cand = dense.legal(r, freeCols, rising, falling);
        if (!cand) return {};
        if (!(cand & (cand - 1u))) {
          const Mask up = cand << (n - 1 - r), down = cand << r;
          if (!(freeCols & cand) || (rising & up) || (falling & down)) return {};
          rows ^= (Mask{1} << r);
          freeCols ^= cand;
          rising |= up;
          falling |= down;
          path |= static_cast<Word>(ctz32(cand)) << (r << 2);
          changed = true;
        } else {
          repeated |= (seen & cand);
          seen |= cand;
        }
      }
      if (!changed && rows != 0u) {
        if (seen != freeCols) return {};
        Mask singles = freeCols & ~repeated;
        while (singles) {
          const Mask queen = singles & (0u - singles);
          singles ^= queen;
          for (Mask scan = rows; scan; scan &= scan - 1u) {
            const int r = ctz32(scan);
            if (dense.legal(r, queen, rising, falling)) {
              const Mask up = queen << (n - 1 - r), down = queen << r;
              if (!(freeCols & queen) || (rising & up) || (falling & down)) return {};
              rows ^= (Mask{1} << r);
              freeCols ^= queen;
              rising |= up;
              falling |= down;
              path |= static_cast<Word>(ctz32(queen)) << (r << 2);
              changed = true;
              break;
            }
          }
        }
      }
    }
    if (!rows) dense.record(path, false);
    else dense.search<0>(rows, freeCols, rising, falling, path);
    return dense.materialize();
  }

  switch (n) {
    case 9:  return searchStrips<9>(grid);
    case 10: return searchStrips<10>(grid);
    case 11: return searchStrips<11>(grid);
    default: return searchStrips<12>(grid);
  }
}
