// Exhaust both strategies of the independence criterion on small designs.
// Read a line system, derive the required witnesses and play the whole game.
// This file is independent of the fixed 9-by-9 engine in board.h.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using U = std::uint64_t;
using Mask = std::uint16_t;
using std::array;
using std::pair;
using std::string;
constexpr int cap = 9;
constexpr int free_choice = cap;
int n, all, h, deadline;
std::vector<int> lines;
int third[cap][cap], last[cap], opening_line[cap], target[cap];
bool universal[cap], attack[cap], wins[1 << cap];
int bit(int i) { return 1 << i; }
int count(int s) { return std::popcount(unsigned(s)); }
void need(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}
int pick(int s) {
    need(s != 0, "empty selection");
    return std::countr_zero(unsigned(s));
}
bool line(int a, int b, int c) { return wins[bit(a) | bit(b) | bit(c)]; }
int indices(int a, int b) { return all & ~(bit(a) | bit(b)); }
void initialise() {
    int size;
    need(bool(std::cin >> n >> h >> size), "missing system");
    need(7 <= n && n <= cap && 1 <= h && h <= n-3 && 0 < size && size <= 12,
         "bad parameters");
    all = bit(n)-1;
    deadline = 4*n - 3 + 2*h;
    for (auto& row : third) for (auto& e : row) e = -1;
    for (int k=0; k<size; k++) {
        int t;
        need(bool(std::cin >> t) && t > 0 && t <= all && count(t)==3,"not a triple");
        lines.push_back(t);
        for (int j=t; j; j&=j-1) for (int k=t; k; k&=k-1) {
            int a=pick(j), b=pick(k);
            if (a==b) continue;
            need(third[a][b] < 0, "repeated pair");
            third[a][b]=pick(t ^ bit(a) ^ bit(b));
        }
        for (int i=t; i<=all; ++i) if ((i&t)==t) wins[i]=true;
    }
    int attackers=0;
    for (int a=0; a<n; ++a) {
        universal[a] = true;
        for (int b=0; b<n; ++b)
            if (b!=a && third[a][b]<0) universal[a] = false;
        attack[a]=universal[a];
        last[a]=-1;
        for (int b=0; b<n; ++b) if (b!=a) {
            int Z=indices(a,b), d=third[a][b];
            if (!universal[a] && d>=0) continue;
            need(wins[Z], "two-point cover");
            int best=0;
            if (universal[a]) {
                for (int t=Z; t; t=(t-1)&Z) {
                    if (!wins[t] && (t & bit(d)) && count(t)>count(best)) best=t;
                }
                if (count(best)>h) attack[a]=false;
                if (count(best)<=count(target[a])) continue;
            } else if (last[a]>=0) continue;
            last[a]=b;
            for (int l : lines) if ((l&Z)==l) { opening_line[a]=l; break; }
            target[a]=best;
        }
        need(last[a]>=0 && (!universal[a] || count(target[a])>=h), "missing defensive witness");
        if (attack[a]) ++attackers;
    }
    need(attackers>0, "missing attack witness");
    std::cout << "n " << n << " lines " << size << " h " << h
              << " first " << attackers << " deadline " << deadline << '\n';
}

// Ownership is remembered independently of the marks. A full target
// is represented by free_choice, even if some of its neighbours are full.
struct Game {
    array<array<Mask,cap>,2> row{};
    array<Mask,2> won{};
    int next = free_choice;
    bool operator==(const Game&) const = default;
    int open(int i) const {
        need(i>=0 && i<n, "invalid field");
        return all & ~(row[0][i] | row[1][i]);
    }
    Game move(int who, int i, int j) const {
        need(i>=0 && i<n && j>=0 && j<n && (next==free_choice || next==i)
             && (open(i)&bit(j)), "illegal move");
        Game g=*this;
        g.row[who][i] |= bit(j);
        if (!((won[0]|won[1])&bit(i)) && wins[g.row[who][i]]) g.won[who] |= bit(i);
        g.next = g.open(j) ? j : free_choice;
        return g;
    }
};

enum Phase { Initial, Centre, Pair, Second, Exit, Hold, Scatter, Independent, Two };
struct Memory {
    Phase phase = Initial;
    int a=free_choice,b=free_choice,c=free_choice,k=free_choice,T=0;
    bool operator==(const Memory&) const = default;
};
pair<int,int> send(const Game& g, int i, int j, Memory& m) {
    int f=g.next;
    if (m.phase==Initial) {
        if (i==j) m={Centre,i};
        else m={Pair,i,j};
    }
    int a=m.a, b=m.b;
    if (m.phase==Centre) {
        if (j==a) {
            int available=g.open(a);
            if (!available) {
                m={Hold,a,i,0,0,indices(a,i)};
                return {i,i};
            }
            int row=available & opening_line[a];
            int other=available & ~bit(last[a]);
            return {a, pick(row ? row : (other ? other : available))};
        }
        b=j;
        m={(!g.open(a) && i==j) ? Second : Pair,a,b};
    }
    int Z=indices(a,b);
    if (m.phase==Pair) {
        if (g.open(f) & bit(b)) return {f,b};
        if ((Z & bit(f)) && ((g.won[1]&bit(a)) || !line(a,b,f))) {
            int more=0;
            for (int s=Z & ~bit(f); s; s&=s-1) more |= g.open(pick(s)) & bit(a);
            if (!more) {
                m={Exit,a,b,f};
                return {f,f};
            }
        }
        if (!g.open(a)) m={Scatter,a,b,0,0,Z};
        return {f,a};
    }
    if (m.phase==Second) {
        if (j==b) {
            int choices = g.open(b) & Z;
            if (choices) return {b,pick(choices)};
            if (universal[a]) m={Independent,a,b};
            else m={Scatter,a,b,0,0,Z};
            return {b,a};
        }
        m={Exit,a,b,j,i};
        return {j, i==j ? b : j};
    }
    if (m.phase==Exit) {
        if (f!=free_choice) return {f,(f==a || (i==m.c && f==m.k)) ? b : i};
        int W=Z & ~bit(m.c);
        for (int s=W; s; s&=s-1) {
            int p=pick(s);
            if (line(b,m.c,p)) continue;
            if (m.k==free_choice) {
                if (line(a,b,p) || line(a,m.c,p)) continue;
            } else if (p==m.k) continue;
            int S=(W ^ bit(p)) & g.open(b) & g.open(m.c);
            m={Hold,a,b,0,0,S};
            return {p,p};
        }
        throw std::runtime_error("no safe point");
    }
    if (m.phase==Independent) {
        if (!m.T && i!=j) {
            m={Two,a,b,j,i};
            return {j,j};
        }
        m.T=target[a];
        need((m.T&bit(third[a][b])) && !wins[m.T] && count(m.T)>=h, "unsafe target");
        need(!(g.won[0]&~m.T), "win outside independent set");
        return {f,pick(g.open(f) & m.T & ~bit(f))};
    }
    if (m.phase==Two) {
        need(i==m.c && j==f, "third source");
        if (j==m.k) {
            m={Two,a,b,j};
            return {j,j};
        }
        return {j,i};
    }
    if (m.phase==Hold && g.open(i)) return {f,i};
    need(m.phase==Hold || m.phase==Scatter, "invalid phase");
    m.phase=Scatter;
    m.T &= ~bit(i);
    if (!m.T) {
        // Only the extra move in the pendant-pair case can reach this
        // line. All outside fields have received at most one visit.
        if (f==free_choice) {
            f=0;
            while (f<n && !g.open(f)) ++f;
        }
        return {f,pick(g.open(f))};
    }
    if (f==free_choice) return {pick(m.T),pick(m.T)};
    if (m.T & bit(f)) return {f,f};
    if (g.open(f)&m.T) return {f,pick(g.open(f)&m.T)};
    need(f==b && count(g.open(f))==1, "no distribution");
    return {b,pick(g.open(f))};
}

pair<int,int> take(const Game& g, int t, Memory& m) {
    int a=m.a;
    if (!t) return {a,a};
    int i=g.next;
    if (t<2*n-2) return {i,a};
    if (t==2*n-2) {
        m.b=i;
        return {i,i};
    }
    int b=m.b, d=third[a][b];
    if (i==free_choice) i=d;
    return {i,(g.open(i)&bit(b)) ? b : d};
}

struct Frame {
    Game g;
    Memory m;
    bool operator==(const Frame&) const = default;
};
struct Hash {
    std::size_t operator()(const Frame& x) const {
        auto& g=x.g;
        auto& m=x.m;
        U s=U(g.next) | U(g.won[0])<<4 | U(g.won[1])<<13 |
            U(m.phase)<<22 | U(m.a)<<26 | U(m.b)<<30 | U(m.c)<<34 |
            U(m.k)<<38 | U(m.T)<<42;
        for (int f=0; f<n; ++f) {
            U z = g.row[0][f] | (U(g.row[1][f]) << 9);
            s = (s ^ z) * 0x9e3779b97f4a7c15ULL;
            s ^= s >> 29;
        }
        return s;
    }
};
std::unordered_set<Frame,Hash> seen;
U nodes, choices, wins_o, wins_x, limits;
int limit, path[cap*cap], last_ply;
void record(int t, int i, int j) {
    need(t>=0 && t<n*n, "past full board");
    path[t]=10*i+j;
    last_ply=t+1;
}

// X fixes one move at even t. On O's turn every legal move must work.
// In the other direction X branches and O fixes one reply. At a merge
// the exact board, routing and memory agree. t is determined by the board.
template<bool upper>
void play(const Game& g, int t, const Memory& mem) {
    if (wins[g.won[0]]) {
        need(upper, "early X win");
        ++wins_x; return;
    }
    if (wins[g.won[1]]) {
        need(!upper, "early O win");
        ++wins_o; return;
    }
    if (t==limit) {
        need(!upper, "unmet deadline");
        ++limits; return;
    }
    if (upper && !(t%2)) {
        Memory m=mem;
        auto [i,j]=take(g,t,m);
        record(t,i,j);
        play<upper>(g.move(0,i,j),t+1,m);
        return;
    }
    need((t%2)==int(upper), "wrong player");
    if (!seen.insert({g,mem}).second) return;
    ++nodes;
    int sources=g.next==free_choice ? all : bit(g.next);
    bool legal=false;
    for (int s=sources; s; s&=s-1) {
        int i=pick(s);
        for (int r=g.open(i); r; r&=r-1) {
            int j=pick(r);
            record(t,i,j);
            ++choices;
            legal=true;
            Game q=g.move(int(upper),i,j);
            if (upper || t+1==limit || wins[q.won[0]]) {
                play<upper>(q,t+1,mem);
            } else {
                Memory m=mem;
                auto [u,v]=send(q,i,j,m);
                record(t+1,u,v);
                play<upper>(q.move(1,u,v),t+2,m);
            }
        }
    }
    need(legal, "no move before deadline");
}

// Both strategies must meet exactly at the claimed deadline.
void meet(int a) {
    Game g;
    Memory m{Initial,a}, o;
    for (int t=0; t<deadline; t+=2) {
        auto [i,j]=take(g,t,m);
        record(t,i,j);
        g=g.move(0,i,j);
        need(wins[g.won[0]]==(t+1==deadline), "wrong meeting time");
        if (t+1==deadline) break;
        // After surviving through F(h)-2, the last O move is arbitrary.
        // No extension of the defensive policy beyond its horizon is needed.
        if (t+3==deadline) {
            int u=g.next;
            if (u==free_choice) {
                u=0;
                while (u<n && !g.open(u)) ++u;
            }
            int v=pick(g.open(u));
            record(t+1,u,v);
            g=g.move(1,u,v);
            need(!wins[g.won[1]], "O wins at the final reply");
            continue;
        }
        auto [u,v]=send(g,i,j,o);
        record(t+1,u,v);
        g=g.move(1,u,v);
        need(!wins[g.won[1]], "attack loses");
    }
    std::cout << "meet";
    for (int t=0; t<deadline; t++) std::cout << ' ' << path[t]/10 << path[t]%10;
    std::cout << '\n';
}
void run(bool short_deadline) {
    int openers=0;
    limit=deadline-(short_deadline?2:0);
    for (int a=0; a<n; a++) if (attack[a]) {
        meet(a);
        seen.clear();
        play<true>(Game{},0,Memory{Initial,a});
        ++openers;
    }
    need(openers && wins_x, "missing attack");
    std::cout << "attack roots " << openers << " O nodes " << nodes
              << " O moves " << choices << " X wins " << wins_x << std::endl;
    nodes=choices=0;
    for (int a=0; a<n; ++a) {
        U before=nodes;
        for (int b=0; b<n; ++b) {
            limit=(a==b && universal[a]) ? 4*n-5+2*count(target[a]) : 6*n-9;
            seen.clear();
            record(0,a,b);
            ++choices;
            Game g=Game{}.move(0,a,b);
            Memory m;
            auto [i,j]=send(g,a,b,m);
            record(1,i,j);
            play<false>(g.move(1,i,j),2,m);
        }
        std::cout << "field " << a << " expanded " << nodes-before << std::endl;
    }
    need(limits>0, "no surviving play");
    std::cout << "defence roots " << n*n << " X nodes " << nodes << " X moves " << choices
              << " O wins " << wins_o << " horizon " << limits << '\n';
    std::cout << "ACCEPT " << deadline << '\n';
}
} // namespace

int main(int argc, char** argv) {
    try {
        initialise();
        bool bad = argc==2 && string(argv[1])=="early";
        need(argc==1 || bad, "unknown option");
        run(bad);
    } catch (const std::exception& e) {
        std::cerr << "REJECT " << e.what();
        if (last_ply) std::cerr << " path";
        for (int t=0; t<last_ply; t++) std::cerr << ' ' << path[t]/10 << path[t]%10;
        std::cerr << '\n';
        return 2;
    }
}
