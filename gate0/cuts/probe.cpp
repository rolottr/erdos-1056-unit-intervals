#include <algorithm>
#include <array>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Long = long long;
void require(bool ok, const string& msg) {
    if (!ok) {
        cerr << "VIOLATION: " << msg << '\n';
        exit(10);
    }
}
bool prime(int p) {
    for (int d=2; d<=p/d; ++d) if (p%d==0) return false;
    return p>=2;
}
int root(int x) {
    int a=0;
    while ((a+1)*(a+1)<=x) ++a;
    return a;
}
vector<int> factorials(int p) {
    vector<int> f(p,1);
    for (int i=1;i<p;++i) f[i]=Long(i)*f[i-1]%p;
    return f;
}
int maximum(const vector<int>& v) {
    return *max_element(v.begin(),v.end());
}
void calibrate(int p, int want) {
    vector<int> mult(p);
    for (int y:factorials(p)) ++mult[y];
    require(maximum(mult)==want,"wrong FC maximum at "+to_string(p));
}
void census(int p, const vector<int>& f) {
    vector<int> m(p);
    for (int n=1;n<p;++n) ++m[f[n]];
    int pos=maximum(m);
    ++m[1];
    int r=max_element(m.begin(),m.end())-m.begin();
    cout<<"F "<<p<<" "<<pos<<" "<<m[r]<<" "<<r;
    for (int n=0;n<p;++n) if (f[n]==r) cout<<" "<<n;
    cout<<'\n';
    for (int y=1;y<p;++y) if (m[y]) {
        bool free=Long(y)*y%p!=1 && Long(y)*y%p!=p-1;
        for (Long h=1;h<=min(p,64);++h) {
            Long lhs=h*h*m[y]*m[y];
            require(3*lhs<=(p+h-1)*(3*h*m[y]+h*(h*h-1)),"packing");
            if (free && h%2==0)
                require(4*lhs<=(p+h-1)*(4*h*m[y]+h*h*h),"reflected packing");
        }
    }
}
void masks(int p, const vector<int>& f, const vector<int>& inv) {
    int q=p-1;
    vector<vector<int>> hits(p,vector<int>(p));
    vector<array<Long,3>> sums(p+1);
    vector<int> initial(p);
    for (int n=1;n<p;++n) ++initial[f[n]];
    int missing=count(initial.begin()+1,initial.end(),0);
    for (int a=1;a<p;++a) {
        for (int s=0;s<p;++s) {
            vector<int> order(p),left(p),right=initial;
            for (int n=0;n<p;++n) order[a*inv[(n+s)%p]%p]=n;
            ++hits[a*inv[s]%p][a*inv[(s+1)%p]%p];
            int u=q,v=missing;
            for (int j=0;j<=p;++j) {
                sums[j][0]+=u;
                sums[j][1]+=v;
                sums[j][2]+=u*v;
                if (j==p || order[j]==0) continue;
                int y=f[order[j]];
                if (++left[y]==1) --u;
                if (--right[y]==0) ++v;
            }
        }
        if (a==root(p) || a==q) {
            for (int j=0;j<=p;++j) {
                auto [u,v,w]=sums[j];
                cout<<"C "<<p<<" "<<a<<" "<<j<<" "<<u<<" "<<v<<" "<<w<<'\n';
                if (a==q && j>=2 && j<p) {
                    Long base=q*q*(p-j)+missing*j*(j-1);
                    require(u>=base && (u>base)==(maximum(initial)>=3),"pair test");
                }
            }
        }
    }
    for (int x=0;x<p;++x) for (int y=0;y<p;++y)
        require(hits[x][y]==(x!=y),"pair permutation");
}
void zero_modes(int p, const vector<int>& inv) {
    for (int r=1;r<=min(3,p);++r) {
        int cases=0,peak=0;
        vector<int> vals(p);
        function<void(int,int)> visit=[&](int depth,int lo) {
            if (depth==r) {
                ++cases;
                int nz=count(vals.begin(),vals.end(),0);
                require(nz<=2*r-1,"poles");
                peak=max(peak,nz);
                return;
            }
            for (int n=lo;n<p;++n) {
                for (int h=1;h<=(depth?p-1:1);++h) {
                    for (int s=0;s<p;++s) vals[s]=(vals[s]+h*inv[(s+n)%p])%p;
                    visit(depth+1,n+1);
                    for (int s=0;s<p;++s) vals[s]=(vals[s]+(p-h)*inv[(s+n)%p])%p;
                }
            }
        };
        visit(0,0);
        cout<<"Z "<<p<<" "<<r<<" "<<cases<<" "<<peak<<'\n';
    }
}
void supports(int n) {
    vector<vector<int>> groups;
    for (int p=2*n+1;p<=2*n+root(n);++p) if (prime(p)) {
        auto f=factorials(p);
        vector<int> g;
        for (int i=2;i<=n;++i) if (f[i]==1) g.push_back(i);
        if (!g.empty()) groups.push_back(g);
    }
    if (groups.empty()) return;
    for (int l:{2,3,5,7}) {
        vector<int> totals(l+1);
        for (int bits=0;bits<(1<<l);++bits) {
            int k=0;
            for (int i=0;i<l;++i) k+=(bits>>i)&1;
            for (const auto& g:groups)
                if (any_of(g.begin(),g.end(),[&](int x){return (bits>>(x%l))&1;}))
                    ++totals[k];
        }
        cout<<"S "<<n<<" "<<l<<" "<<groups.size();
        for (int t:totals) cout<<" "<<t;
        cout<<'\n';
    }
}
void lee() {
    int p=169916011;
    vector<int> indices={1309627,18412281,44736402,44831451,46789287,57243054,59449242,
        86843187,108076990,108853377,111309733,121283195,129898421,144445796,
        145598172,151727983,157387059};
    require(prime(p),"Lee prime");
    Long f=1;
    int n=0;
    cout<<"W "<<p<<" 140320727";
    for (int k:indices) {
        require(k>n && k<p,"Lee order");
        while (n<k) f=f*(++n)%p;
        require(f==140320727,"Lee factorial");
        cout<<" "<<k;
    }
    cout<<'\n';
}
int main(int argc, char** argv) {
    string arg=argc>1?argv[1]:"";
    calibrate(5,arg=="--fault"?2:3);
    calibrate(11,3);
    calibrate(17,5);
    calibrate(23,6);
    calibrate(71,7);
    if (arg=="--self-test") {
        cout<<"CONTROL_OK\n";
        return 0;
    }
    require(arg.empty(),"argument");
    for (int p=2;p<=257;++p) if (prime(p)) {
        auto f=factorials(p);
        census(p,f);
        if (p<=47) {
            vector<int> inv(p);
            for (int i=1;i<p;++i) for (int j=1;j<p;++j) if (i*j%p==1) inv[i]=j;
            masks(p,f,inv);
            if (p<=11) zero_modes(p,inv);
        }
    }
    for (int p:{599,3011,52163}) census(p,factorials(p));
    for (int n=4;n<=128;++n) supports(n);
    lee();
}
