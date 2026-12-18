// Integer upper bounds for the eight small checkerboard frontiers.
// checkerboard_six_star_check.py supplies the rational one-site tariffs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Fixed = std::uint64_t;
using Wide = unsigned __int128;
constexpr Fixed unit = 10000000000ULL;
constexpr int depth = 10;
constexpr int scalar_lookahead = 2;
constexpr std::array<Fixed, 4> mixed = {unit, 113*unit/100, 128*unit/100, 145*unit/100};
constexpr std::array<Fixed, 4> six_power = {1,6,36,216};

Fixed ceiling(Wide numerator, Fixed denominator) {
    assert(denominator != 0);
    Wide result = numerator / denominator + (numerator % denominator != 0);
    assert(result <= std::numeric_limits<Fixed>::max());
    return static_cast<Fixed>(result);
}

Fixed product(Fixed x, Fixed y) {
    return ceiling(Wide(x)*y,unit);
}

Fixed add(Fixed x, Fixed y) {
    assert(x <= std::numeric_limits<Fixed>::max()-y);
    return x+y;
}

Fixed geometric_mean(Fixed x, Fixed y) {
    Wide value = Wide(x)*y;
    // The floating estimate only initializes the integer square-root search.
    Fixed r = static_cast<Fixed>(std::sqrt(static_cast<long double>(value)));
    while (Wide(r)*r < value) ++r;
    while (r && Wide(r-1)*(r-1) >= value) --r;
    return r;
}

Fixed one_step(Fixed value) {
    return ceiling(Wide(value)*1000,995);
}

struct Point {
    int x, y;
    int legs; // zero for a deleted vertex
};

struct State {
    std::vector<Point> deleted, frontier;
};

struct Tariff {
    Fixed weight, haar, detached, matrix, scalar, cross, signed_price;
};

constexpr std::array<std::pair<int,int>,4> directions = {{{1,0},{-1,0},{0,1},{0,-1}}};
Tariff price[2][5][4];
Fixed star_lower[2][4], star_upper[2][4];
std::unordered_map<std::string,Fixed> cache;

int color(Point v) {
    return (v.x+v.y)%2 == 0 ? 1 : 0; // black = 1
}

bool deleted(const State& s, int x, int y) {
    for (auto v : s.deleted) if (v.x==x && v.y==y) return true;
    return false;
}

int extra_traces(const State& s, Point v) {
    int incident = 0;
    for (auto [dx,dy] : directions) incident += deleted(s,v.x+dx,v.y+dy);
    assert(v.legs >= 1 && v.legs <= incident && incident <= 4);
    return incident-v.legs;
}

void select(std::vector<Point>& frontier, Point p) {
    for (auto& v : frontier) {
        if (v.x==p.x && v.y==p.y) {
            ++v.legs;
            return;
        }
    }
    frontier.push_back({p.x,p.y,1});
}

int star_shape(const std::vector<Point>& frontier) {
    assert(!frontier.empty() && frontier.size()<=3);
    if (frontier.size()==1) return 0;
    if (frontier.size()==3) return 3;
    auto a=frontier[0], b=frontier[1];
    return (a.x==b.x || a.y==b.y) ? 1 : 2;
}

int black_count(const State& s) {
    int b=0;
    for (auto v:s.frontier) b+=color(v);
    assert(b<=3);
    return b;
}

Fixed general_bound(const State& s, int b) {
    Fixed value = mixed[b];
    for (auto v:s.frontier)
        value = product(value,price[color(v)][v.legs][extra_traces(s,v)].weight);
    return value;
}

// The minimum over eight exact byte encodings identifies only translations
// preserving colors and rotations/reflections of the square. No hash digest
// is used to decide equality of geometries.
std::string geometry_key(const State& s, int steps, int resets, bool allow_star_stop) {
    std::vector<Point> all=s.deleted;
    all.insert(all.end(),s.frontier.begin(),s.frontier.end());
    std::string best;
    for (int g=0;g<8;++g) {
        std::vector<Point> transformed;
        int xmin=1000,ymin=1000;
        for (auto v:all) {
            if (g&1) std::swap(v.x,v.y);
            if (g&2) v.x=-v.x;
            if (g&4) v.y=-v.y;
            xmin=std::min(xmin,v.x); ymin=std::min(ymin,v.y);
            transformed.push_back(v);
        }
        std::vector<unsigned> code;
        for (auto v:transformed) {
            unsigned x=v.x-xmin,y=v.y-ymin;
            assert(x<64 && y<64 && v.legs>=0 && v.legs<=4);
            code.push_back((x*64+y)*8+v.legs);
        }
        std::sort(code.begin(),code.end());
        std::string current;
        current.push_back(static_cast<char>((xmin+ymin)%2!=0));
        current.push_back(static_cast<char>(steps));
        current.push_back(static_cast<char>(resets));
        current.push_back(static_cast<char>(allow_star_stop));
        for (auto v:code) {
            current.push_back(static_cast<char>(v/256));
            current.push_back(static_cast<char>(v%256));
        }
        if (g==0 || current<best) best=std::move(current);
    }
    return best;
}

Fixed evaluate(const State& input, int steps, int resets, bool allow_star_stop=true);

Fixed remove_at(const State& s, size_t index, int steps, int resets) {
    assert(steps>0);
    auto x=s.frontier[index];
    int q=color(x), c=extra_traces(s,x);
    const auto& cost=price[q][x.legs][c];
    State child=s;
    child.deleted.push_back({x.x,x.y,0});
    child.frontier.erase(child.frontier.begin()+index);
    std::vector<Point> inputs;
    for (auto [dx,dy]:directions)
        if (!deleted(s,x.x+dx,x.y+dy)) inputs.push_back({x.x+dx,x.y+dy,1});
    if (inputs.empty())
        return one_step(product(cost.detached,evaluate(child,steps-1,scalar_lookahead)));
    assert(inputs.size()<=3);
    Fixed spectator=unit;
    for (auto v:child.frontier)
        spectator=product(spectator,price[color(v)][v.legs][extra_traces(s,v)].haar);
    Fixed matrix_sum=0,scalar_sum=0;
    for (unsigned mask=0;mask<(1U<<inputs.size());++mask) {
        State matrix_child=child, scalar_child{child.deleted,{}};
        for (size_t j=0;j<inputs.size();++j) if (mask&(1U<<j)) {
            select(matrix_child.frontier,inputs[j]);
            select(scalar_child.frontier,inputs[j]);
        }
        size_t j=scalar_child.frontier.size();
        Fixed restart = j ? star_upper[1-q][star_shape(scalar_child.frontier)] : 0;
        Fixed v=evaluate(matrix_child,steps-1,scalar_lookahead);
        if (child.frontier.empty()) v=std::min(v,restart);
        if (resets>0)
            restart=std::min(restart,evaluate(scalar_child,steps-1,resets-1));
        Fixed divisor=six_power[inputs.size()-j];
        matrix_sum=add(matrix_sum,ceiling(v,divisor));
        scalar_sum=add(scalar_sum,ceiling(restart,divisor));
    }
    Fixed signal=product(spectator,scalar_sum);
    Fixed total=add(product(cost.matrix,matrix_sum),product(cost.scalar,signal));
    total=add(total,product(cost.cross,geometric_mean(matrix_sum,signal)));
    if (child.frontier.empty()) total=std::min(total,product(cost.signed_price,matrix_sum));
    return one_step(total);
}

Fixed evaluate(const State& input, int steps, int resets, bool allow_star_stop) {
    if (input.frontier.empty()) return 0;
    const int b=black_count(input);
    auto black_star_bound=[&](Fixed value) {
        if (allow_star_stop && b==static_cast<int>(input.frontier.size()))
            return std::min(value,star_upper[1][star_shape(input.frontier)]);
        return value;
    };
    if (steps==0) return black_star_bound(general_bound(input,b));
    State s=input;
    // Remove only deleted vertices beyond distance two of every selected site.
    // Every specified cut-edge endpoint remains present.
    auto can_erase=[&](Point h) {
        for (auto v:s.frontier) if (std::abs(v.x-h.x)+std::abs(v.y-h.y)<=2) return false;
        return true;
    };
    s.deleted.erase(std::remove_if(s.deleted.begin(),s.deleted.end(),can_erase),s.deleted.end());
    auto key=geometry_key(s,steps,resets,allow_star_stop);
    auto found=cache.find(key);
    if (found!=cache.end()) return found->second;
    Fixed best=black_star_bound(general_bound(s,b));
    size_t chosen=0;
    Fixed pilot=std::numeric_limits<Fixed>::max();
    for (size_t j=0;j<s.frontier.size();++j) {
        if (b && !color(s.frontier[j])) continue;
        if (steps<=2) {
            best=std::min(best,remove_at(s,j,steps,resets));
        } else {
            // Any deterministic choice is valid; the two-step lookahead only
            // selects a feasible endpoint before evaluating its full horizon.
            Fixed trial=remove_at(s,j,2,resets);
            if (trial<pilot) {pilot=trial;chosen=j;}
        }
    }
    if (steps>2) best=std::min(best,remove_at(s,chosen,steps,resets));
    cache.emplace(std::move(key),best);
    return best;
}

int main() {
#ifdef NDEBUG
    return 2;
#endif
    Fixed precision;
    if (!(std::cin>>precision) || precision!=unit) return 2;
    for (int q=0;q<=1;++q) for (int o=1;o<=4;++o) for (int c=0;c<=4-o;++c) {
        auto& z=price[q][o][c];
        if (!(std::cin>>z.weight>>z.haar>>z.detached>>z.matrix>>z.scalar>>z.cross>>z.signed_price))
            return 2;
    }
    for (int q=0;q<=1;++q) for (int shape=0;shape<4;++shape)
        if (!(std::cin>>star_lower[q][shape]>>star_upper[q][shape])) return 2;
    for (int q=0;q<=1;++q) for (unsigned mask : {1U,3U,5U,7U}) {
        State s{{{q,0,0}},{}};
        for (int j=0;j<4;++j) if (mask&(1U<<j)) {
            auto [dx,dy]=directions[j];
            s.frontier.push_back({q+dx,dy,1});
        }
        int shape=star_shape(s.frontier);
        Fixed upper=evaluate(s,depth,scalar_lookahead,false);
        Fixed goal=star_lower[q][shape];
        std::cout<<"receiver "<<q<<", shape "<<shape<<": "<<upper<<" / "<<goal<<std::endl;
        assert(upper<goal);
    }
    std::cout<<"Eight squared star prices passed; "<<cache.size()<<" stored geometries.\n";
}
