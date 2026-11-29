#include <array>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Mask = std::uint32_t;
using Word = std::uint64_t;
using Rows = std::array<int, 12>;
using Solutions = std::vector<std::vector<int>>;

struct OrbitSearch {
  int n;
  Mask board;
  Rows cols{};
  std::array<Mask, 12> allowed{};
  std::vector<Word> orbits;
  std::size_t count = 0;

  int column(const Rows& original, const Rows& inverse, int image, int row) const {
    const auto& positions = (image & 4) ? inverse : original;
    const int c = positions[(image & 2) ? (n - 1 - row) : row];
    return (image & 1) ? (n - 1 - c) : c;
  }

  void record() {
    Rows inverse;
    for (int r = 0; r < n; ++r) inverse[cols[r]] = r;
    unsigned images = 1u;
    bool hasSymmetry = false;
    for (int t = 1; t < 8; ++t) {
      int r = 0;
      while (r < n && column(cols, inverse, t, r) == cols[r]) ++r;
      if (r == n) hasSymmetry = true;
      else if (column(cols, inverse, t, r) < cols[r]) return;
    }
    for (int t = 1; t < 8; ++t) {
      bool duplicate = false;
      if (hasSymmetry) {
        for (unsigned seen = images; seen; seen &= seen - 1u) {
          const int other = __builtin_ctz(seen);
          int r = 0;
          while (r < n && column(cols, inverse, t, r) == column(cols, inverse, other, r)) ++r;
          if (r == n) {
            duplicate = true;
            break;
          }
        }
      }
      if (!duplicate) images |= (1u << t);
    }
    Word packed = images;
    for (int r = n - 1; r >= 0; --r) packed = (packed << 4) | static_cast<Word>(cols[r]);
    orbits.push_back(packed);
    count += static_cast<std::size_t>(__builtin_popcount(images));
  }

  void search(int row, Mask free, Mask left, Mask right) {
    Mask choices = allowed[row] & free & ~(left | right);
    if (row == n - 2) {
      if (free & (free >> 1)) return;
      while (choices) {
        const Mask q = choices & (0u - choices);
        choices ^= q;
        const Mask last = free ^ q;
        if (!(allowed[row + 1] & last) || (last & ((left << 1) | (right >> 1)))) continue;
        cols[row] = __builtin_ctz(q);
        cols[row + 1] = __builtin_ctz(last);
        record();
      }
      return;
    }
    while (choices) {
      const Mask q = choices & (0u - choices);
      choices ^= q;
      cols[row] = __builtin_ctz(q);
      search(row + 1, free ^ q, (left | q) << 1, (right | q) >> 1);
    }
  }

  Solutions run() {
    for (int first = 0; first <= (n - 1) / 2; ++first) {
      allowed.fill(board);
      cols[0] = first;
      const Mask q = Mask{1} << first;
      const Mask nearCorner = q - 1u;
      allowed[n - 1] &= ~(nearCorner | (nearCorner << (n - first)));
      const Mask sideEdges = 1u | (1u << (n - 1));
      for (int r = 1; r < first; ++r) allowed[r] &= ~sideEdges;
      for (int r = n - first; r < n; ++r) allowed[r] &= ~sideEdges;
      if (first == 0) {
        for (int c = 2; c < n; ++c) {
          if (c > 2) allowed[c - 1] &= ~2u;
          const Mask next = Mask{1} << c;
          cols[1] = c;
          search(2, board ^ q ^ next, ((q << 1) | next) << 1, next >> 1);
        }
      } else {
        search(1, board ^ q, q << 1, q >> 1);
      }
    }
    Solutions results;
    results.reserve(count);
    for (auto packed : orbits) {
      Rows original, inverse;
      for (int r = 0; r < n; ++r, packed >>= 4) {
        original[r] = static_cast<int>(packed & 15u);
        inverse[original[r]] = r;
      }
      for (unsigned scan = static_cast<unsigned>(packed); scan; scan &= scan - 1u) {
        const int t = __builtin_ctz(scan);
        results.emplace_back(n);
        auto& out = results.back();
        for (int r = 0; r < n; ++r) out[r] = column(original, inverse, t, r);
      }
    }
    return results;
  }
};

struct PackedPreplacedSearch {
  static constexpr std::size_t kBatchSize = 128;
  using Batch = std::array<Word, kBatchSize>;

  int n;
  int mid;
  Word basePacked = 0;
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

  Solutions materialize() {
    Solutions results;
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
    return free & ~((rising >> (n - 1 - row)) | (falling >> row));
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
                       (static_cast<Word>(__builtin_ctz(queen)) << (firstRow << 2)) |
                       (static_cast<Word>(__builtin_ctz(last)) << (secondRow << 2));
        record(p, MirrorPair);
      }
    }
  }

  template <int Mode>
  void search(Mask rows, Mask free, Mask rising, Mask falling, Word path) {
    int row = __builtin_ctz(rows);
    const Mask rest = rows & (rows - 1u);
    Mask choices = legal(row, free, rising, falling);
    if (!choices) return;

    if (!rest) {
      const int c = __builtin_ctz(choices);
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
        finishPair<Mode == 1>(row, __builtin_ctz(rest), free, rising, falling, path);
        return;
      }
    }

    int smallest = __builtin_popcount(choices);
    Mask seen = choices, repeated = 0;
    for (Mask scan = rest; scan; scan &= scan - 1u) {
      const int other = __builtin_ctz(scan);
      const Mask candidates = legal(other, free, rising, falling);
      if (!candidates) return;
      repeated |= (seen & candidates);
      seen |= candidates;
      const int options = __builtin_popcount(candidates);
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
          row = __builtin_ctz(scan);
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
        const Word nextPath = path | (static_cast<Word>(__builtin_ctz(queen)) << shift);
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
      const Word nextPath = path | (static_cast<Word>(__builtin_ctz(queen)) << shift);
      search<Mode>(nextRows, free ^ queen, rising | (queen << (n - 1 - row)),
                   falling | (queen << row), nextPath);
    }
  }
};

}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n < 1 || n > 12) return {};
  if (preplaced.empty()) {
    if (n < 4) return n == 1 ? Solutions{{0}} : Solutions{};
    OrbitSearch freeBoard{};
    freeBoard.n = n;
    freeBoard.board = (Mask{1} << n) - 1u;
    return freeBoard.run();
  }

  const Mask board = (Mask{1} << n) - 1u;
  PackedPreplacedSearch s;
  s.n = n;
  s.mid = n / 2;
  Mask rows = board, columns = 0, rising = 0, falling = 0;
  Word path = 0;
  bool centerSym = (n & 1) != 0;

  for (const auto& q : preplaced) {
    const int r = q.first;
    const int c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    const Mask rowBit = Mask{1} << r;
    const Mask queen = Mask{1} << c;
    if ((rows & rowBit) == 0) {
      if (static_cast<int>((path >> (r << 2)) & 15u) == c) continue;
      return {};
    }
    const Mask up = queen << (n - 1 - r);
    const Mask down = queen << r;
    if ((columns & queen) || (rising & up) || (falling & down)) return {};
    rows ^= rowBit;
    columns |= queen;
    rising |= up;
    falling |= down;
    path |= static_cast<Word>(c) << (r << 2);
    if (2 * c != n - 1) centerSym = false;
  }

  if (!centerSym) {
    bool changed = true;
    while (changed && rows != 0u) {
      changed = false;
      const Mask freeCols = board ^ columns;
      Mask seen = 0u, repeated = 0u;
      for (Mask scan = rows; scan; scan &= scan - 1u) {
        const int r = __builtin_ctz(scan);
        const Mask cand = s.legal(r, freeCols, rising, falling);
        if (!cand) return {};
        if (!(cand & (cand - 1u))) {
          const Mask up = cand << (n - 1 - r), down = cand << r;
          if ((columns & cand) || (rising & up) || (falling & down)) return {};
          rows ^= (Mask{1} << r);
          columns |= cand;
          rising |= up;
          falling |= down;
          path |= static_cast<Word>(__builtin_ctz(cand)) << (r << 2);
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
            const int r = __builtin_ctz(scan);
            if (s.legal(r, queen, rising, falling)) {
              const Mask up = queen << (n - 1 - r), down = queen << r;
              if ((columns & queen) || (rising & up) || (falling & down)) return {};
              rows ^= (Mask{1} << r);
              columns |= queen;
              rising |= up;
              falling |= down;
              path |= static_cast<Word>(__builtin_ctz(queen)) << (r << 2);
              changed = true;
              break;
            }
          }
        }
      }
    }
  }

  if (!rows) {
    s.record(path, false);
  } else if (centerSym) {
    s.search<2>(rows, board ^ columns, rising, falling, path);
  } else {
    s.search<0>(rows, board ^ columns, rising, falling, path);
  }
  return s.materialize();
}
