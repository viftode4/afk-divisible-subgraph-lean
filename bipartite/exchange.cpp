#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <vector>

constexpr int rank = 15;
constexpr int types = 35;
using Row = std::array<int, rank>;
struct Candidate {
    Row row;
    std::array<int, types> values;
};
using Basis = std::array<int, rank>;
using Matrix = std::array<Row, rank>;

Matrix inverse(const Matrix &rows, int p) {
    Matrix left = rows;
    Matrix right{};
    for (int i = 0; i < rank; ++i) right[i][i] = 1;
    for (int j = 0; j < rank; ++j) {
        int pivot = j;
        while (pivot < rank && left[pivot][j] % p == 0) ++pivot;
        if (pivot == rank) throw std::runtime_error("dependent rows");
        std::swap(left[j], left[pivot]);
        std::swap(right[j], right[pivot]);
        int inv = left[j][j] % p;
        for (int k = 0; k < rank; ++k) {
            left[j][k] = inv * left[j][k] % p;
            right[j][k] = inv * right[j][k] % p;
        }
        for (int i = 0; i < rank; ++i) {
            if (i == j) continue;
            int factor = left[i][j] % p;
            for (int k = 0; k < rank; ++k) {
                left[i][k] = (left[i][k] + (p-factor)*left[j][k]) % p;
                right[i][k] = (right[i][k] + (p-factor)*right[j][k]) % p;
            }
        }
    }
    return right;
}

int cost(int total, int largest) {
    if (total == 1) return 0;
    if (largest == 1 && total <= 6) return 1;
    return 1 + std::max({2, largest, (total + 4) / 5});
}

int main() {
    std::array<int, types> multiplicities;
    for (int &entry : multiplicities) if (!(std::cin >> entry)) return 1;
    Basis seed;
    for (int &index : seed) std::cin >> index;
    std::vector<Candidate> pool;
    for (Candidate candidate; std::cin >> candidate.row[0];) {
        for (int i = 1; i < rank; ++i) std::cin >> candidate.row[i];
        for (int &value : candidate.values) std::cin >> value;
        pool.push_back(candidate);
    }
    Basis current = seed;
    Basis best = seed;
    int record = 90;
    std::mt19937 generator(402191);
    for (int pass = 0; pass < 65; ++pass) {
        Matrix rows;
        for (int j = 0; j < rank; ++j) rows[j] = pool[current[j]].row;
        Matrix inv2 = inverse(rows, 2);
        Matrix inv3 = inverse(rows, 3);
        int minimal = 500;
        std::vector<std::pair<int,int>> choices;
        const bool escape = pass % 8 == 7;
        if (escape) current = best;
        if (escape) {
            for (int j = 0; j < rank; ++j) rows[j] = pool[current[j]].row;
            inv2 = inverse(rows, 2);
            inv3 = inverse(rows, 3);
        }
        int omitted = generator() % rank;
        for (int j = 0; j < rank; ++j) {
            if (escape && j != omitted) continue;
            std::array<int, types> sums{};
            std::array<int, types> maxima{};
            for (int i = 0; i < rank; ++i) {
                if (i == j) continue;
                for (int k = 0; k < types; ++k) {
                    const int value = pool[current[i]].values[k];
                    sums[k] += value;
                    maxima[k] = std::max(maxima[k], value);
                }
            }
            int threshold = minimal;
            for (int i = 0; i < static_cast<int>(pool.size()); ++i) {
                const Candidate &candidate = pool[i];
                int parity = 0;
                int ternary = 0;
                for (int k = 0; k < rank; ++k) {
                    parity += candidate.row[k] * inv2[k][j];
                    ternary += candidate.row[k] * inv3[k][j];
                }
                if (parity % 2 == 0 || ternary % 3 == 0 || i == current[j]) continue;
                int score = 0;
                for (int k = 0; k < types; ++k) {
                    int value = candidate.values[k];
                    score += multiplicities[k] * cost(sums[k] + value, std::max(maxima[k], value));
                }
                if (score > threshold) continue;
                if (score < minimal) {
                    minimal = score;
                    if (!escape) choices.clear();
                    threshold = minimal + (escape ? 5 : 0);
                }
                choices.emplace_back(j, i);
            }
        }
        if (choices.empty()) break;
        auto [row, candidate] = choices[generator() % choices.size()];
        current[row] = candidate;
        if (minimal < record && !escape) {
            record = minimal;
            best = current;
            std::cout << "interiors " << record << " pass " << pass << '\n';
            for (int index : current) {
                for (int x : pool[index].row) std::cout << x << ' ';
                std::cout << '\n';
            }
            std::cout << std::flush;
        }
        if (pass % 8 == 6) std::cerr << "pass " << pass << ", current " << minimal << '\n';
    }
}
