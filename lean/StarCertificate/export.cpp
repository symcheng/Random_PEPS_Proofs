// Export isolated stars as integer witness rows.
// The manuscript search only guides choices. Reprice each emitted row
// using sorted factors and the checker's 99999/100000 radial rate.
#ifdef NDEBUG
#error "Compile with assertions enabled for checked integer arithmetic"
#endif

// Reuse geometry, arithmetic and search without running the eight-star driver.
// Its unused, renamed main loses C++'s implicit return 0.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main check_manuscript_stars
#include "../../notes/theory_2026-12-03/checkerboard_six_star_check.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
// g = general bound, b = black star (uppercase if trimmed),
// r = restart, e = reference to a previously emitted expansion.
struct Receipt {
    Fixed upper;
    char kind;
    size_t node = 0;
};

struct Input {
    State state;
    Fixed divisor;
    Fixed restart;
    int nextResets;
    bool canExpand;
};
struct Plan {
    char tag;
    Fixed estimate;
    std::vector<Input> inputs;
};

constexpr Fixed infinite = std::numeric_limits<Fixed>::max();
size_t nextNode = 0;
std::unordered_map<std::string, Receipt> expanded;

Fixed sorted_product(Fixed initial, std::vector<Fixed> weights) {
    std::sort(weights.begin(), weights.end());
    for (Fixed weight : weights) initial = product(initial, weight);
    return initial;
}

State trim(State s) {
    s.deleted.erase(std::remove_if(s.deleted.begin(), s.deleted.end(), [&](Point h) {
        for (auto v : s.frontier)
            if (std::abs(v.x - h.x) + std::abs(v.y - h.y) <= 2) return false;
        return true;
    }), s.deleted.end());
    return s;
}

Receipt stop(const State& s, bool allow) {
    if (s.frontier.empty()) return {0, 'g'};
    int b = black_count(s);
    std::vector<Fixed> weights;
    for (auto v : s.frontier) weights.push_back(price[color(v)][v.legs][extra_traces(s, v)].weight);
    Fixed upper = sorted_product(mixed[b], std::move(weights));
    if (allow && b == static_cast<int>(s.frontier.size())) {
        Fixed star = star_upper[1][star_shape(s.frontier)];
        if (star <= upper) return {star, 'b'};
    }
    return {upper, 'g'};
}

Fixed total(const State& s, size_t index, char tag, Fixed V, Fixed U) {
    auto root = s.frontier[index];
    const auto& tariff = price[color(root)][root.legs][extra_traces(s, root)];
    if (tag == 'd') return product(tariff.detached, V);
    if (tag == 's') return product(tariff.signed_price, V);
    std::vector<Fixed> haar;
    for (size_t j = 0; j < s.frontier.size(); ++j) if (j != index) {
        auto p = s.frontier[j];
        haar.push_back(price[color(p)][p.legs][extra_traces(s, p)].haar);
    }
    U = product(sorted_product(unit, std::move(haar)), U);
    return add(add(product(tariff.matrix, V), product(tariff.scalar, U)),
               product(tariff.cross, geometric_mean(V, U)));
}

Fixed radial(Fixed x) {
    return ceiling(Wide(x) * 100000, 99999);
}

// In each subset's order, a mixed expansion records matrix then scalar.
// A signed expansion keeps only the matrix branches.
Plan plan(const State& s, size_t index, int depth, int resets) {
    auto root = s.frontier[index];
    State child = s;
    child.deleted.push_back({root.x, root.y, 0});
    child.frontier.erase(child.frontier.begin() + index);
    std::vector<Point> neighbors;
    for (auto [dx, dy] : directions)
        if (!deleted(s, root.x + dx, root.y + dy))
            neighbors.push_back({root.x + dx, root.y + dy, 1});
    if (neighbors.empty())
        return {'d', radial(total(s, index, 'd', evaluate(child, depth - 1, scalar_lookahead), 0)),
                {{child, 1, infinite, scalar_lookahead, true}}};
    assert(neighbors.size() <= 3);
    std::vector<Input> inputs;
    Fixed V = 0, U = 0;
    for (unsigned mask = 0; mask < (1U << neighbors.size()); ++mask) {
        State matrix = child, scalar{child.deleted, {}};
        for (size_t j = 0; j < neighbors.size(); ++j) if (mask & (1U << j)) {
            select(matrix.frontier, neighbors[j]);
            select(scalar.frontier, neighbors[j]);
        }
        size_t count = scalar.frontier.size();
        Fixed restart = count ? star_upper[1 - color(root)][star_shape(scalar.frontier)] : 0;
        Fixed divisor = six_power[neighbors.size() - count];
        Fixed matrixRestart = child.frontier.empty() ? restart : infinite;
        Fixed v = std::min(matrixRestart, evaluate(matrix, depth - 1, scalar_lookahead));
        Fixed u = resets > 0 ? std::min(restart, evaluate(scalar, depth - 1, resets - 1)) : restart;
        V = add(V, ceiling(v, divisor));
        U = add(U, ceiling(u, divisor));
        inputs.push_back({std::move(matrix), divisor, matrixRestart, scalar_lookahead, true});
        inputs.push_back({std::move(scalar), divisor, restart, resets - 1, resets > 0});
    }
    Fixed mixedCost = total(s, index, 'm', V, U);
    if (s.frontier.size() == 1) {
        Fixed signedCost = total(s, index, 's', V, 0);
        if (signedCost <= mixedCost) {
            std::vector<Input> matrix;
            for (size_t i = 0; i < inputs.size(); i += 2) matrix.push_back(std::move(inputs[i]));
            return {'s', radial(signedCost), std::move(matrix)};
        }
    }
    return {'m', radial(mixedCost), std::move(inputs)};
}

// An expansion can be replaced by an allowed stop. To estimate how
// much this would affect the root, perturb one input sum at a time.
// The estimate is only used to select rows, never as a certificate.
struct Choice {
    Receipt fallback;
    size_t reference;
    Fixed divisor;
    unsigned lane;
    Fixed numerator;
    Fixed denominator;
    bool keep = false;
    Fixed impact(Fixed parent) const {
        return ceiling(Wide(parent) * numerator, denominator);
    }
};

struct WitnessRow {
    State state;
    size_t root;
    int horizon, resets;
    bool allow;
    char tag;
    Fixed upper;
    std::vector<Choice> choices;
    Fixed impact = 0;
    Fixed work = 0;

    Fixed cost(const std::array<Fixed, 2>& sums) const {
        return radial(total(state, root, tag, sums[0], sums[1]));
    }

    void write(size_t index, const std::vector<Receipt>& receipts) const {
        auto p = state.frontier[root];
        std::cout << index << ' ' << upper << ' ' << horizon << ' ' << resets << ' ' << allow
                  << ' ' << tag << ' ' << p.x << ' ' << p.y << ' ' << state.deleted.size();
        for (auto h : state.deleted) std::cout << ' ' << h.x << ' ' << h.y;
        std::cout << ' ' << state.frontier.size();
        for (auto v : state.frontier) std::cout << ' ' << v.x << ' ' << v.y << ' ' << v.legs;
        std::cout << ' ' << receipts.size();
        for (auto r : receipts) std::cout << ' ' << r.kind << ' ' << r.upper << ' ' << r.node;
        std::cout << '\n';
    }

    void record(const std::vector<Input>& inputs, const std::vector<Receipt>& receipts) {
        std::array<Fixed, 2> sums{};
        for (size_t i = 0; i < inputs.size(); ++i) {
            const auto& input = inputs[i];
            auto fallback = stop(input.state, true);
            if (input.restart <= fallback.upper) fallback = {input.restart, 'r'};
            unsigned lane = tag == 'm' && i % 2;
            sums[lane] = add(sums[lane], ceiling(receipts[i].upper, input.divisor));
            choices.push_back({fallback, receipts[i].node, input.divisor, lane, 0, 0});
        }
        assert(cost(sums) == upper);
        for (unsigned lane = 0; lane < 2; ++lane) {
            auto raised = sums;
            const Fixed step = 1 + sums[lane] / 1000;
            raised[lane] = add(raised[lane], step);
            const Fixed increase = cost(raised) - upper;
            for (auto& c : choices) if (c.lane == lane) {
                c.numerator = increase;
                c.denominator = step * c.divisor;
            }
        }
    }
};

// References use one-based indices, with children written before parents.
std::vector<WitnessRow> rows(1);
Fixed penalty = 0;
bool twoStepGuide = false;

Receipt prune(size_t root) {
    // Sum the contributions of all parents to shared rows. Impact has
    // scale 10^12, and work (estimated number of rows) has scale 10^4.
    assert(root > 0 && root < rows.size());
    rows[root].impact = 1000000000000ULL;
    for (size_t i = root; i > 0; --i) {
        const auto& row = rows[i];
        for (const auto& c : row.choices) if (c.reference) {
            assert(c.reference < i);
            auto& child = rows[c.reference];
            child.impact = add(child.impact, c.impact(row.impact));
        }
    }
    for (size_t i = 1; i <= root; ++i) {
        auto& row = rows[i];
        std::array<Fixed, 2> sums{};
        row.work = 10000;
        for (auto& c : row.choices) {
            const auto& child = rows[c.reference];
            c.keep = c.reference && child.upper < c.fallback.upper &&
                Wide(c.fallback.upper - child.upper) * child.impact >
                    Wide(penalty) * 100000000 * child.work;
            if (c.keep) {
                row.work = add(row.work, ceiling(Wide(child.work) * c.impact(row.impact), child.impact));
            }
            Fixed value = c.keep ? child.upper : c.fallback.upper;
            sums[c.lane] = add(sums[c.lane], ceiling(value, c.divisor));
        }
        row.upper = row.cost(sums);
    }

    // Drop dead rows, then remap every remaining edge to its new index.
    std::vector<bool> live(root + 1);
    live[root] = true;
    for (size_t i = root; i > 0; --i) if (live[i]) {
        for (const auto& c : rows[i].choices) if (c.keep) live[c.reference] = true;
    }
    std::vector<Receipt> remap(root + 1);
    size_t count = 0;
    for (size_t i = 1; i <= root; ++i) if (live[i]) {
        const auto& row = rows[i];
        std::vector<Receipt> receipts;
        for (const auto& c : row.choices)
            receipts.push_back(c.keep ? remap[c.reference] : c.fallback);
        remap[i] = {row.upper, 'e', ++count};
        row.write(count, receipts);
    }
    return remap[root];
}

// Spend slack on cheaper stops or shallower searches. The cap guides
// search only: always return the cost recomputed from actual child rows.
Receipt witness(const State& input, int d, int resets, bool allow, Fixed cap) {
    Receipt leaf = stop(input, allow);
    if (leaf.upper <= cap || d == 0) return leaf;
    State s = trim(input);
    Receipt trimmedStop = stop(s, allow);
    if (trimmedStop.upper <= cap) return {trimmedStop.upper, static_cast<char>(trimmedStop.kind - 'a' + 'A')};
    for (int horizon = 1; horizon < d; ++horizon) {
        if (evaluate(s, horizon, resets, allow) <= cap) {
            d = horizon;
            break;
        }
    }
    const auto key = geometry_key(s, d, resets, allow);
    auto seen = expanded.find(key);
    if (seen != expanded.end() && seen->second.upper <= cap) return seen->second;
    auto chosen = s.frontier.size();
    Plan best{'?', infinite, {}};
    const bool black = black_count(s) > 0;
    const bool guide = twoStepGuide && d > 2;
    Fixed pilot = infinite;
    for (size_t i = 0; i < s.frontier.size(); ++i) {
        if (black && !color(s.frontier[i])) continue;
        if (guide) {
            Fixed trial = remove_at(s, i, 2, resets);
            if (trial < pilot) {
                pilot = trial;
                chosen = i;
            }
            continue;
        }
        auto next = plan(s, i, d, resets);
        if (next.estimate < best.estimate) {
            best = std::move(next);
            chosen = i;
        }
    }
    if (guide && chosen < s.frontier.size()) best = plan(s, chosen, d, resets);
    if (chosen == s.frontier.size() || best.estimate >= trimmedStop.upper)
        return {trimmedStop.upper, static_cast<char>(trimmedStop.kind - 'a' + 'A')};
    std::vector<Fixed> prices;
    for (const auto& branch : best.inputs) {
        Fixed guide = branch.canExpand ? evaluate(branch.state, d - 1, branch.nextResets) : infinite;
        prices.push_back(std::min(guide, branch.restart));
    }
    auto charge = [&](Fixed scale) {
        Fixed lanes[] = {0, 0};
        for (size_t i = 0; i < best.inputs.size(); ++i) {
            const auto& branch = best.inputs[i];
            Fixed price = std::min(branch.restart, ceiling(Wide(prices[i]) * scale, unit));
            unsigned lane = best.tag == 'm' && i % 2;
            lanes[lane] = add(lanes[lane], ceiling(price, branch.divisor));
        }
        return radial(total(s, chosen, best.tag, lanes[0], lanes[1]));
    };
    // Increase the child budgets together, capping each at its restart.
    Fixed lo = unit, hi = 4 * unit;
    while (lo < hi) {
        Fixed mid = lo + (hi - lo + 1) / 2;
        if (charge(mid) <= cap) lo = mid;
        else hi = mid - 1;
    }
    std::vector<Receipt> receipts;
    Fixed sums[] = {0, 0};
    for (size_t i = 0; i < best.inputs.size(); ++i) {
        const auto& branch = best.inputs[i];
        const Fixed budget = ceiling(Wide(prices[i]) * lo, unit);
        Receipt result{branch.restart, 'r'};
        if (budget < branch.restart) {
            assert(branch.canExpand);
            result = witness(branch.state, d - 1, branch.nextResets, true, budget);
            if (result.upper > branch.restart) result = {branch.restart, 'r'};
        }
        assert(result.upper != infinite);
        unsigned lane = best.tag == 'm' && i % 2;
        sums[lane] = add(sums[lane], ceiling(result.upper, branch.divisor));
        receipts.push_back(result);
    }
    Fixed upper = radial(total(s, chosen, best.tag, sums[0], sums[1]));
    if (upper > trimmedStop.upper)
        return {trimmedStop.upper, static_cast<char>(trimmedStop.kind - 'a' + 'A')};
    size_t id = ++nextNode;
    WitnessRow row{s, chosen, d, resets, allow, best.tag, upper, {}};
    if (penalty == 0) {
        row.write(id, receipts);
    } else {
        row.record(best.inputs, receipts);
        assert(rows.size() == id);
        rows.push_back(std::move(row));
    }
    Receipt result{upper, 'e', id};
    expanded[key] = result;
    return result;
}
}

int main(int argc, char** argv) {
    const std::string args = argc == 4 ?
        std::string(argv[1]) + " " + argv[2] + " " + argv[3] : "";
    // Fixed pruning penalties by (depth, receiver color, spoke mask).
    // Zero keeps the original opposite-pair output byte-identical.
    const std::unordered_map<std::string, Fixed> penalties{
        {"8 0 1", 5776}, {"7 0 3", 0}, {"9 0 5", 6669}, {"10 0 7", 648},
        {"10 1 1", 942}, {"9 1 3", 6260}, {"9 1 5", 6095}, {"9 1 7", 3248}
    };
    if (!penalties.count(args)) {
        std::cerr << "Expected a supported depth, receiver color and spoke mask. See check.py.\n";
        return 2;
    }
    const int horizon = std::stoi(argv[1]);
    const int receiver = std::stoi(argv[2]);
    const unsigned mask = std::stoul(argv[3]);
    penalty = penalties.at(args);
    twoStepGuide = horizon == 10;
    Fixed precision;
    if (!(std::cin >> precision) || precision != unit) return 2;
    for (int q = 0; q <= 1; ++q) for (int o = 1; o <= 4; ++o) for (int c = 0; c <= 4 - o; ++c) {
        auto& z = price[q][o][c];
        if (!(std::cin >> z.weight >> z.haar >> z.detached >> z.matrix >> z.scalar >> z.cross >> z.signed_price)) return 2;
    }
    for (int q = 0; q <= 1; ++q) for (int shape = 0; shape < 4; ++shape)
        if (!(std::cin >> star_lower[q][shape] >> star_upper[q][shape])) return 2;
    std::cin >> std::ws;
    if (!std::cin.eof()) return 2;
    // Odd displacement puts the white center at (1,0) for black receivers.
    State initial{{{receiver, 0, 0}}, {}};
    for (unsigned j = 0; j < directions.size(); ++j) if (mask & (1U << j)) {
        auto [dx, dy] = directions[j];
        initial.frontier.push_back({dx + receiver, dy, 1});
    }
    auto target = star_lower[receiver][star_shape(initial.frontier)];
    if (target == 0) return 2;
    auto result = witness(initial, horizon, scalar_lookahead, false, target - 1);
    const auto prices = cache.size();
    if (penalty && result.kind == 'e') {
        cache.clear();
        cache.rehash(0);
        expanded.clear();
        expanded.rehash(0);
        result = prune(result.node);
    }
    if (!std::cout.flush()) return 2;
    std::cerr << "Root " << result.kind << result.node << ": " << result.upper << " / " << target
              << ", generated " << nextNode << " rows, " << prices << " guiding prices\n";
    return result.kind == 'e' && result.upper < target ? 0 : 3;
}
