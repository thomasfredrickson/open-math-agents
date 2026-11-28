// Exhaustively count passing label tournaments on every prefix of a Paley label list.
// Input lines: column mask, number of labels, then those labels in their chosen order.
// Requires C++17 and the GCC/Clang 64-bit count-leading-zeros/popcount builtins.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int columns = 5;
constexpr int max_labels = 12;

class Census {
    using FiveRows = std::array<Word, columns>;
    std::array<std::array<bool, columns>, columns> arrow{};
    std::array<std::vector<FiveRows>, max_labels> red_rows;
    std::array<std::array<Word, columns * max_labels>, 2> lower{};
    std::array<Word, max_labels + 1> count{};
    int length;

    static bool paley_red(int x, int y) {
        const int d = (y - x + 17) % 17;
        for (int a = 1; a <= 8; ++a)
            if (a * a % 17 == d) return true;
        return false;
    }

    // Choose vertices in descending order. lower[c][v] stores the neighbors below v.
    bool find_clique(int color, Word pool, int needed, Word& witness) const {
        while (__builtin_popcountll(pool) >= needed) {
            const int v = 63 - __builtin_clzll(pool);
            const Word bit = Word(1) << v;
            pool ^= bit;
            if (needed == 1 || find_clique(color, pool & lower[color][v], needed - 1, witness)) {
                witness |= bit;
                return true;
            }
        }
        return false;
    }

    // Only the five cells belonging to the new label can be largest in a new six-clique.
    Word install(int depth, int incoming) {
        for (int row = 0; row < columns; ++row) {
            const int v = columns * depth + row;
            const Word below = (Word(1) << v) - 1;
            lower[1][v] = red_rows[depth][incoming][row];
            lower[0][v] = below ^ lower[1][v];
            for (int c = 0; c < 2; ++c) {
                Word witness = 0;
                if (find_clique(c, lower[c][v], 5, witness))
                    return witness | (Word(1) << v);
            }
        }
        return 0;
    }

    void visit(int depth) {
        ++count[depth];
        if (depth == length) return;
        const int choices = 1 << depth;
        std::array<bool, 1 << (max_labels - 1)> rejected{};
        for (int incoming = 0; incoming < choices; ++incoming) {
            if (rejected[incoming]) continue;
            const Word witness = install(depth, incoming);
            if (!witness) {
                visit(depth + 1);
                continue;
            }
            // Changing arrows to old labels absent from these six cells preserves
            // their colors. Reject every such extension of this same parent.
            int free = 0;
            for (int y = 0; y < depth; ++y)
                if (((witness >> (columns * y)) & 31) == 0) free |= 1 << y;
            for (int subset = free; ; subset = (subset - 1) & free) {
                rejected[incoming ^ subset] = true;
                if (!subset) break;
            }
        }
    }

public:
    Census(int mask, const std::vector<int>& labels) : length(static_cast<int>(labels.size())) {
        int bit = 0;
        for (int i = 0; i < columns; ++i)
            for (int j = i + 1; j < columns; ++j) {
                arrow[i][j] = (mask >> bit++) & 1;
                arrow[j][i] = !arrow[i][j];
            }
        for (int x = 0; x < length; ++x) {
            red_rows[x].resize(1 << x);
            for (int incoming = 0; incoming < (1 << x); ++incoming)
                for (int i = 0; i < columns; ++i) {
                    Word neighbors = 0;
                    for (int v = 0; v < columns * x + i; ++v) {
                        const int y = v / columns, j = v % columns;
                        bool red;
                        if (x == y) red = i - j == 1 || i - j == 4;
                        else if (i == j) red = paley_red(labels[y], labels[x]);
                        else red = arrow[j][i] == bool((incoming >> y) & 1);
                        if (red) neighbors |= Word(1) << v;
                    }
                    red_rows[x][incoming][i] = neighbors;
                }
        }
    }

    void print_counts() {
        visit(0);
        for (int i = 0; i <= length; ++i) std::cout << (i ? " " : "") << count[i];
        std::cout << std::endl;
    }
};

int main() {
    int mask, length;
    while (std::cin >> mask >> length) {
        if (mask < 0 || mask >= 1024 || length < 1 || length > max_labels) return 2;
        std::vector<int> labels(length);
        std::array<bool, 17> used{};
        for (int& x : labels) {
            if (!(std::cin >> x) || x < 0 || x >= 17 || used[x]) return 2;
            used[x] = true;
        }
        Census(mask, labels).print_counts();
    }
    return std::cin.eof() ? 0 : 2;
}
