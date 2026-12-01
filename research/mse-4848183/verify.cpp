// 3 x 3 x 3 grid covering trees. Compile: c++ -std=c++20 -O2 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using std::array;
using std::vector;
using Mask = std::uint32_t;
constexpr Mask grid = (Mask(1) << 27) - 1;

void check(bool condition) {
    if (!condition) throw std::runtime_error("certificate failed");
}

// Elements of Z[sqrt(2)]. All the fixed witness calculations use small integers.
struct K {
    long long a, b;
    K(long long rational=0, long long radical=0): a(rational), b(radical) {}
    K operator+(K y) const { return {a+y.a,b+y.b}; }
    K operator-(K y) const { return {a-y.a,b-y.b}; }
    K operator*(K y) const { return {a*y.a+2*b*y.b,a*y.b+b*y.a}; }
    bool operator==(const K&) const = default;
    int sign() const {
        if (!b || (a>0 && b>0) || (a<0 && b<0)) return (a>0)-(a<0);
        if (a==0) return (b>0)-(b<0);
        return ((a*a>2*b*b) ? (a>0)-(a<0) : (b>0)-(b<0));
    }
};

template<class T> using V = array<T,3>;
template<class T> V<T> sub(V<T> x,V<T> y) {
    return {x[0]-y[0],x[1]-y[1],x[2]-y[2]};
}
template<class T> V<T> cross(V<T> x,V<T> y) {
    return {x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]};
}
template<class T> T dot(V<T> x,V<T> y) {
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];
}
template<class T> bool zero(V<T> v) { return v==V<T>{}; }
template<class T> struct Line { V<T> p,d; };
template<class T> bool incident(Line<T> l,V<T> p) { return zero(cross(sub(p,l.p),l.d)); }
template<class T> bool intersect(Line<T> a,Line<T> b) {
    auto n=cross(a.d,b.d);
    return !zero(n) && dot(sub(b.p,a.p),n)==T(0);
}
bool in_segment(K numerator,K denominator) {
    check(denominator.sign()>0);
    return (K(4)*denominator-numerator).sign()>=0 && (K(4)*denominator+numerator).sign()>=0;
}
void upper() {
    const K s(0,1), ms(0,-1);
    const vector<Line<K>> L={
      {{-1,-1,-1},{0,1,1}},  {{-1,-1,0},{0,1,-1}}, {{-1,-1,1},{1,0,-1}},
      {{-1,0,1},{1,0,0}},    {{-1,1,-1},{1,0,1}},   {{-1,1,0},{1,-1,0}},
      {{0,-1,-1},{0,1,0}},   {{0,-1,1},{0,1,0}},    {{1,-1,1},{0,1,-1}},
      {{1,0,-1},{0,1,1}},    {{0,s,-1},{1,1,ms}}};
    int covered=0;
    for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++) {
        V<K> p={x,y,z};
        bool yes=false;
        for(auto l:L) if (incident(l,p) && in_segment(dot(sub(p,l.p),l.d),dot(l.d,l.d))) yes=true;
        covered+=yes;
    }
    check(covered==27);
    vector<int> component(L.size());for(int i=0;i<(int)L.size();i++)component[i]=i;
    int edges=0;
    for(int i=0;i<(int)L.size();i++)for(int j=0;j<i;j++) {
        auto a=L[i],b=L[j];auto n=cross(a.d,b.d);auto w=sub(b.p,a.p);
        if(zero(n)) {check(!incident(a,b.p));continue;}
        if(dot(w,n)!=K(0)) continue;
        auto den=dot(n,n);
        if(!in_segment(dot(cross(w,b.d),n),den)||!in_segment(dot(cross(w,a.d),n),den)) continue;
        check(component[i]!=component[j]);
        int from=component[i],to=component[j];
        for(auto& value:component)if(value==from)value=to;
        edges++;
    }
    check(edges==10 && std::all_of(component.begin(),component.end(),[&](int c){return c==component[0];}));
    std::cout<<"Upper bound: 27 points, 11 segments, intersection graph a tree with 10 edges.\n";
}

vector<V<int>> P;
vector<Line<int>> A;
vector<Mask> masks;
vector<vector<int>> through(27);
vector<vector<bool>> adjacent;
void anchors() {
    for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++)P.push_back({x,y,z});
    for(int i=0;i<27;i++)for(int j=0;j<i;j++) {
        Line<int> l{P[j],sub(P[i],P[j])};
        Mask m=0; for(int k=0;k<27;k++)if(incident(l,P[k]))m|=Mask(1)<<k;
        if(std::find(masks.begin(),masks.end(),m)!=masks.end())continue;
        int id=A.size();A.push_back(l);masks.push_back(m);
        for(int k=0;k<27;k++)if(m>>k&1)through[k].push_back(id);
    }
    adjacent.assign(A.size(),vector<bool>(A.size(),false));
    for(int i=0;i<(int)A.size();i++)for(int j=0;j<i;j++)
        adjacent[i][j]=adjacent[j][i]=intersect(A[i],A[j]);
}

// A line traversing two distinct parallel lines must lie in their plane.
// Two disjoint parallel planes thus certify that no single line meets all four.
bool incompatible_pairs(const vector<int>& ids) {
    struct Plane {V<int> p,n;};
    vector<Plane> planes;
    for(int i:ids)for(int j:ids)if(i<j && zero(cross(A[i].d,A[j].d))) {
        auto n=cross(A[i].d,sub(A[j].p,A[i].p));check(!zero(n));
        planes.push_back({A[i].p,n});
    }
    for(auto u:planes)for(auto v:planes)
        if(zero(cross(u.n,v.n)) && dot(u.n,sub(u.p,v.p))!=0)return true;
    return false;
}
vector<int> picked;
vector<bool> banned;
int budget, hole;
std::set<vector<int>> covers;
void record(int first) {
    if((int)picked.size()==budget) {
        auto ids=picked;std::sort(ids.begin(),ids.end());covers.insert(ids);return;
    }
    for(int j=first;j<(int)A.size();j++) {
        if(hole>=0 && ((masks[j]>>hole)&1)) continue;
        if(std::find(picked.begin(),picked.end(),j)!=picked.end()) continue;
        picked.push_back(j);record(j+1);picked.pop_back();
    }
}
// Branch on a missing point. Previously tried lines through that pivot are
// forbidden to later siblings: every cover belongs to its first available branch.
void search(Mask missing) {
    if(!missing){record(0);return;}
    int slots=budget-picked.size(), count=std::popcount(missing);
    if(count>3*slots || slots==0)return;
    int required=std::max(1,count-3*(slots-1));
    vector<int> best;
    for(Mask r=missing;r;r&=r-1) {
        vector<int> options;
        for(int id:through[std::countr_zero(r)]) {
            if(banned[id] || (hole>=0 && ((masks[id]>>hole)&1))) continue;
            if(std::popcount(missing&masks[id])>=required)options.push_back(id);
        }
        if(options.empty())return;
        if(best.empty() || options.size()<best.size())best.swap(options);
    }
    for(int id:best) {
        banned[id]=true;picked.push_back(id);search(missing&~masks[id]);picked.pop_back();
    }
    for(int id:best)banned[id]=false;
}
int components(const vector<int>& ids) {
    unsigned unseen=(1u<<ids.size())-1;int count=0;
    while(unseen) {
        ++count;unsigned seen=unseen&(-unseen),prev;
        do {
            prev=seen;
            for(unsigned r=seen;r;r&=r-1)for(unsigned u=unseen;u;u&=u-1) {
                int i=std::countr_zero(r),j=std::countr_zero(u);
                if(adjacent[ids[i]][ids[j]])seen|=1u<<j;
            }
        }while(seen!=prev);
        unseen&=~seen;
    }
    return count;
}
void run(int size,int omitted) {
    budget=size;hole=omitted;banned.assign(A.size(),false);covers.clear();
    search(hole<0?grid:grid^(Mask(1)<<hole));
}
void lower() {
    anchors();run(10,-1);
    int min_components=10;
    for(auto& ids:covers)min_components=std::min(min_components,components(ids));
    check(!covers.empty() && min_components>1);
    std::cout<<"10 anchors covering 27: "<<covers.size()<<"; fewest components: "<<min_components<<".\n";
    for(int i=0;i<27;i++){run(9,i);check(covers.empty());}
    std::cout<<"9 anchors covering exactly 26: none.\n";
    run(9,-1);check(!covers.empty());
    for(auto& ids:covers)check(components(ids)==9 && incompatible_pairs(ids));
    std::cout<<"9 anchors covering 27: "<<covers.size()<<"; no common transversal for any.\n";
}
int main() {upper();lower();}
