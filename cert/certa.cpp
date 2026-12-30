// complete certificate in floating point: cells in (t=r/y, y), polynomials in (xi,eta), generation by Taylor recursion, Gershgorin test with coefficient norms
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <cstring>
using namespace std;
typedef vector<double> V;
struct T3{double a;int n;double z;};typedef vector<T3> EP;
map<string,EP> fn;V zz;vector<V> tau,Om;double B0[3],B1;
const int NV=13;
bool Zi=false;                 // block y >= Y1: s=1/y=s0(1+eta), s0=1/(2 Y1), y0=2 Y1, r independent of eta
bool Z0=false;                 // block y in [0,Y0]: y=y0(1+eta), y0=Y0/2, r independent of eta
int PX=11,PE=7;                 // degrees of the given functions
// ---- polynomials in xi (row) , eta (col)
struct P2{int p,q;V c;P2(int p_=0,int q_=0):p(p_),q(q_),c((p_+1)*(q_+1),0.){} double&at(int i,int j){return c[i*(q+1)+j];}double at(int i,int j)const{return c[i*(q+1)+j];}double nrm()const{double s=0;for(double x:c)s+=fabs(x);return s;}};
double DROP=0;
P2 mul(const P2&a,const P2&b,int p,int q){P2 o(p,q);for(int i=0;i<=a.p;i++)for(int j=0;j<=a.q;j++){double x=a.at(i,j);if(x!=0)for(int k=0;k<=b.p;k++)for(int l=0;l<=b.q;l++){double y=x*b.at(k,l);if(i+k<=p&&j+l<=q)o.at(i+k,j+l)+=y;else DROP+=fabs(y);}}return o;}
void axpy(P2&o,double s,const P2&a){for(int i=0;i<=a.p&&i<=o.p;i++)for(int j=0;j<=a.q&&j<=o.q;j++)o.at(i,j)+=s*a.at(i,j);}
P2 full(){return P2(PX,PE);}
double binom(double n,int k){double r=1;for(int i=0;i<k;i++)r*=(n-i)/(i+1);return r;}
struct Cell{double y0,d,t0,h,rc;P2 vp[NV+1];P2 r;double ha,hx;
  Cell(double y,double d_,double t,double h_):y0(y),d(d_),t0(t),h(h_){rc=y0*t0;P2 v(1,1);v.at(0,1)=Z0||Zi?0:d;v.at(1,0)=h;v.at(1,1)=Z0||Zi?0:h*d;vp[0]=P2(0,0);vp[0].at(0,0)=1;for(int k=1;k<=NV;k++)vp[k]=mul(vp[k-1],v,min(k,PX),min(k,PE));r=P2(1,1);r.at(0,0)=rc;r.at(0,1)=Z0||Zi?0:rc*d;r.at(1,0)=rc*h;r.at(1,1)=Z0||Zi?0:rc*h*d;}
  // Taylor coefficients in v of sum a r^(n+sh) e^{-z r}
  void tay(const EP&f,int sh,double*A)const{for(int k=0;k<=NV;k++)A[k]=0;map<double,V> g;for(auto&t:f){double x=t.z*rc;if(x>60)continue;auto it=g.find(t.z);if(it==g.end()){V e(NV+1);double u=exp(-x);for(int i=0;i<=NV;i++){e[i]=u;u*=-x/(i+1);}it=g.insert({t.z,e}).first;}const V&e=it->second;int n=t.n+sh;double w=t.a*pow(rc,n);for(int a=0;a<=NV&&(n<0||a<=n);a++){double b=w*binom(n,a);for(int k=a;k<=NV;k++)A[k]+=b*e[k-a];}}}
  P2 poly(const double*A)const{P2 o=full();for(int k=0;k<=NV;k++)axpy(o,A[k],vp[k]);return o;}
  P2 F(const EP&f,int sh)const{double A[NV+1];tay(f,sh,A);return poly(A);}
  P2 F(const string&s,int sh)const{return F(fn[s],sh);}
  P2 two(const vector<V>&X,int sh,bool tr,double yf=-1)const{double y0=yf>0?yf:this->y0,d=yf>0?0:this->d; // r^sh sum_ij e^{-z_i r} X_ij e^{-z_j y}  (tr: roles exchanged)
    int n=zz.size();P2 o=full();for(int b=0;b<=PE;b++){EP f;for(int i=0;i<n;i++){double c=0;for(int j=0;j<n;j++){double u=-zz[j]*y0*d,e=exp(-zz[j]*y0);for(int k=1;k<=b;k++)e*=u/k;c+=(tr?X[j][i]:X[i][j])*e;}f.push_back({c,0,zz[i]});}double A[NV+1];tay(f,sh,A);for(int k=0;k<=NV;k++)for(int i=0;i<=vp[k].p;i++)for(int j=0;j<=vp[k].q&&j+b<=PE;j++)o.at(i,j+b)+=A[k]*vp[k].at(i,j);}return o;}
  P2 yt(int n)const{ // y t^n
    if(Zi){int q=n-1;/* r^n s^(n-1) */P2 o(PX,min(q,PE));for(int k=0;k<=PX;k++){double a=y0*pow(t0,n)*binom(n,k)*pow(h,k);for(int j=0;j<=q&&j<=PE;j++)o.at(k,j)=a*binom(q,j);}return o;}
    if(Z0){int q=1-n;/* y^q r^(1-q) */P2 o(PX,min(q,PE));if(q>PE)return o;for(int k=0;k<=PX;k++){double a=pow(y0,q)*pow(rc,n)*binom(n,k)*pow(h,k);for(int j=0;j<=q;j++)o.at(k,j)=a*binom(q,j);}return o;}
    P2 o(PX,1);for(int k=0;k<=PX;k++){double a=y0*pow(t0,n)*binom(n,k)*pow(h,k);o.at(k,0)=a;o.at(k,1)=a*d;}return o;}
  P2 xi(const V&c)const{P2 o(c.size()-1,0);o.c=c;return o;}
};
// matrix polynomials
struct MP{int p,q,n,m;V c;MP(int p_=0,int q_=0,int n_=0,int m_=0):p(p_),q(q_),n(n_),m(m_),c((size_t)(p_+1)*(q_+1)*n_*m_,0.){} double*b(int i,int j){return &c[((size_t)i*(q+1)+j)*n*m];}const double*b(int i,int j)const{return &c[((size_t)i*(q+1)+j)*n*m];}};
void put(MP&M,int i,int j,const P2&a,double s=1){for(int x=0;x<=a.p&&x<=M.p;x++)for(int e=0;e<=a.q&&e<=M.q;e++)M.b(x,e)[i*M.m+j]+=s*a.at(x,e);}
// o += s * A(x1,e1) * B : (n,k)(k,m)
void gemm(double*o,const double*a,const double*b,int n,int k,int m,double s){for(int i=0;i<n;i++)for(int l=0;l<k;l++){double x=s*a[i*k+l];if(x!=0){const double*bb=b+l*m;double*oo=o+i*m;for(int j=0;j<m;j++)oo[j]+=x*bb[j];}}}
void gemtm(double*o,const double*a,const double*b,int n,int k,int m,double s){for(int l=0;l<k;l++)for(int i=0;i<n;i++){double x=s*a[l*n+i];if(x!=0){const double*bb=b+l*m;double*oo=o+i*m;for(int j=0;j<m;j++)oo[j]+=x*bb[j];}}}
struct Par{double jp=3e-6,jr=3e-6,jc=3e-6;double dw=5e-4,dh=2e-5,dh2=2e-4,dc=1e-4,ds=1e-3,ds2=1e-3,dq=1e-4,dq2=2e-4;int p=10,q=9;int verb=1;double sub=4;double tol=3e-15;};
struct Fld{bool on=false;double t1,t2,a0,am,t3,t4,t5,t6;};        // al = S((t-t1)/(t2-t1)) (1-S((t-t5)/(t6-t5))), a = a0 al^am, then to .985 between t3,t4
double S_(double u){u=min(1.,max(0.,u));return u*u*(3-2*u);}
double alf(const Fld&f,double t){return f.on?S_((t-f.t1)/(f.t2-f.t1))*(1-S_((t-f.t5)/(f.t6-f.t5))):0;}
double aaf(const Fld&f,double t){double al=alf(f,t);if(al<=1e-12)return 0;double v=S_((t-f.t3)/(f.t4-f.t3));double b=min(1.6,max(0.,2.5*(1-f.am)));return f.a0*al*(1+b*(1-al))+(.985-f.a0)*v*al;}
P2 fitx(double(*g)(void*,double),void*u,int n){ // polynomial in xi by interpolation at Chebyshev nodes
  int N=n+1;vector<V> A(N,V(N+1));for(int i=0;i<N;i++){double x=cos(M_PI*(i+.5)/N),w=1;for(int j=0;j<N;j++){A[i][j]=w;w*=x;}A[i][N]=g(u,x);}for(int i=0;i<N;i++){int p=i;for(int k=i;k<N;k++)if(fabs(A[k][i])>fabs(A[p][i]))p=k;swap(A[i],A[p]);for(int k=0;k<N;k++)if(k!=i){double f=A[k][i]/A[i][i];for(int j=i;j<=N;j++)A[k][j]-=f*A[i][j];}}P2 o(n,0);for(int i=0;i<N;i++)o.at(i,0)=A[i][N]/A[i][i];return o;}
double ckc(int l,int k,int l2,int m){ // <Y_lm|P_k|Y_l2m> by Gauss quadrature, cached
  static map<int,double> C;int key=((l*64+k)*64+l2)*64+m;auto it=C.find(key);if(it!=C.end())return it->second;static V X,W;if(X.empty()){int n=48;for(int i=0;i<n;i++){double x=cos(M_PI*(i+.75)/(n+.5)),dp=1;for(int s=0;s<50;s++){double p0=1,p1=x;for(int j=2;j<=n;j++){double p=((2*j-1)*x*p1-(j-1)*p0)/j;p0=p1;p1=p;}dp=n*(x*p1-p0)/(x*x-1);x-=p1/dp;}X.push_back(x);W.push_back(2/((1-x*x)*dp*dp));}}
  auto Pn=[&](int l,int m,double x){double pmm=1,s=sqrt(1-x*x);for(int i=1;i<=m;i++)pmm*=(2*i-1)*s;double n=(2*l+1)/2.;for(int i=l-m+1;i<=l+m;i++)n/=i;if(l==m)return pmm*sqrt(n);double p1=x*(2*m+1)*pmm,p0=pmm;for(int j=m+2;j<=l;j++){double p=((2*j-1)*x*p1-(j+m-1)*p0)/(j-m);p0=p1;p1=p;}return p1*sqrt(n);};
  double s=0;for(size_t i=0;i<X.size();i++){double p0=1,p1=X[i],pk=k==0?1:X[i];for(int j=2;j<=k;j++){double p=((2*j-1)*X[i]*p1-(j-1)*p0)/j;p0=p1;p1=p;pk=p;}s+=W[i]*Pn(l,m,X[i])*Pn(l2,m,X[i])*pk;}return C[key]=s;}
struct Sec{int L,m,nc,ne,ns,nq,n,k;vector<int> xl,xk,xf;V xw;vector<int> sl;vector<string> sn;vector<int> ql;vector<string> qn;V kv;vector<int> qs;
  Sec(int L_,int m_,bool src):L(L_),m(m_){nc=L-m+1;auto ad=[&](int l,int k,int f,double w){xl.push_back(l-m);xk.push_back(k);xf.push_back(f);xw.push_back(w);};if(m==0){ad(0,0,0,1);ad(0,0,1,1);ad(0,1,2,sqrt(3.));}if(m<=1){ad(1,1,0,1);ad(1,1,1,1);ad(1,0,2,1);ad(1,2,2,sqrt(2.));}ne=xl.size();
    if(m==0){for(string s:{"P0","P1","g0","g1"}){sl.push_back(0);sn.push_back(s);}}if(m<=1)for(string s:{"P2","g2"}){sl.push_back(1-m);sn.push_back(s);}ns=sl.size();
    if(src){auto aq=[&](int l,string s,int o){if(l>=m){ql.push_back(l-m);qn.push_back(s);qs.push_back(o);}};aq(0,"P0",-1);aq(0,"P1",-1);aq(0,"H0",1);aq(0,"H1",1);aq(0,"K0",1);aq(0,"K1",1);aq(1,"P2",-1);aq(1,"H2",1);aq(1,"Y2",1);aq(2,"J0",1);aq(2,"J1",1);aq(2,"K0f",1);aq(2,"K1f",1);aq(3,"Y2f",1);}
    nq=ql.size();n=nc+ne;k=ns+nq;}
};
struct Mats{V kp;MP M,F1,N;V eM;P2 r;bool ok;V Kv;double al,a;};
double tailsum(double t,int K){ // sum_{j>=0} t^{2j}/(2(K+j)+1), t<1
  double s=0,u=1;for(int j=0;j<20000;j++){s+=u/(2*(K+j)+1);u*=t*t;if(u<1e-18)break;}return s;}
int AC=0;vector<double> ER,EV;double DEL=0;double epsv(double r){if(DEL<=0)return 0;double q=log(r);int n=ER.size();double u=(q-ER[0])/(ER[1]-ER[0]);int i=max(0,min(n-2,(int)floor(u)));u=min(1.,max(0.,u-i));return DEL*DEL*(EV[i]*(1-u)+EV[i+1]*u);}
struct AP{const Fld*f;double t0,h,y0;};
double geps(void*u,double x){AP*a=(AP*)u;return epsv(a->y0*a->t0*(1+a->h*x));}
inline double aac(AP*a,double t){return AC?max(aaf(*a->f,a->t0),.02*alf(*a->f,a->t0*(1+a->h))):aaf(*a->f,t);}
double gki(void*u,double x){AP*a=(AP*)u;double t=a->t0*(1+a->h*x);return 2/(1-max(1e-9,aac(a,t)));}
double gka(void*u,double x){AP*a=(AP*)u;double t=a->t0*(1+a->h*x);double q=max(1e-9,aac(a,t)),al=alf(*a->f,t);return al*al/(8*q);}
double gmk(void*u,double x){return 2/gki(u,x);}
double gal(void*u,double x){AP*a=(AP*)u;return alf(*a->f,a->t0*(1+a->h*x));}
double grd(void*u,double x){AP*a=(AP*)u;double t=a->t0*(1+a->h*x),e=1e-5*t;return t*(alf(*a->f,t+e)-alf(*a->f,t-e))/(2*e);}     // t d/dt al = r d/dr al
V CS;double UC=.003;double RC=20,RL=.012;       // tau(r,y) = tau0(clip r, clip y), clip to [RL,RC]
P2 tauc(const Cell&c){double dq_=Z0||Zi?0:c.d,lo=c.rc*(1-dq_)*(1-c.h),hi=c.rc*(1+dq_)*(1+c.h);double yc=c.y0<RL?RL:c.y0>RC?RC:-1;int n=zz.size();   // tau0(clip r, clip y)
  auto ev=[&](double r,double y){y=min(RC,max(y,RL));double z=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)z+=exp(-zz[i]*r)*tau[i][j]*exp(-zz[j]*y);return z;};
  auto cst=[&](double R0){P2 g(0,PE);double yy=yc>0?yc:c.y0,dd=yc>0?0:c.d;for(int b=0;b<=PE;b++){double z=0;for(int j=0;j<n;j++){double u=-zz[j]*yy*dd,e=exp(-zz[j]*yy);for(int k=1;k<=b;k++)e*=u/k;double q=0;for(int i=0;i<n;i++)q+=exp(-zz[i]*R0)*tau[i][j];z+=q*e;}g.at(0,b)=z;}return g;};
  auto r2=[&](const P2&g){return mul(g,mul(c.r,c.r,2,2),PX,PE);};
  if(hi<=RL*(1+1e-9))return r2(cst(RL));if(lo>=RC*(1-1e-9))return r2(cst(RC));
  P2 o=c.two(tau,2,false,yc);
  for(double K:{RL,RC})if(lo<K&&hi>K){double w=0,a0=K==RL?lo:K,a1=K==RL?K:hi;for(int a=-1;a<=1;a++)for(int k=0;k<=8;k++){double y=c.y0*(1+a*c.d),r=a0+(a1-a0)*k/8.;w=max(w,ev(r,y)-ev(K,y));}P2 g(0,0);g.at(0,0)=-w*1.1;axpy(o,1,r2(g));}
  return o;}
Mats mats(const Cell&c,const Sec&s,const Fld&f,const Par&pr,double thc,double epsn){
  Mats o;int L=s.L,m=s.m;o.M=MP(PX,PE,s.n,s.n);o.F1=MP(PX,PE,s.k,s.n);o.N=MP(PX,PE,s.n,s.k);o.eM=V(s.n,0.);o.r=c.r;o.ok=true;double A0=(L+1.)*(L+2.);
  AP ap={&f,c.t0,c.h,c.y0};double al0=alf(f,c.t0);bool fo=f.on&&(al0>0||alf(f,c.t0*(1+c.h))>0||alf(f,c.t0*(1-c.h))>0);P2 al(0,0),ra(0,0);if(fo){al=fitx(gal,&ap,8);ra=fitx(grd,&ap,8);}
  double a=fo?aaf(f,c.t0):0;if(fo&&a<1e-3)a=1e-3;o.al=al0;o.a=a;P2 one(0,0);one.at(0,0)=1;P2 oal(al.p,0);axpy(oal,1,one);axpy(oal,-1,al);
  P2 kp(0,0),am2(0,0),al2a(0,0);kp.at(0,0)=2;am2.at(0,0)=1;if(fo){kp=fitx(gki,&ap,AC?0:4);am2=fitx(gmk,&ap,AC?0:8);al2a=fitx(gka,&ap,8);}o.kp=V();for(int i=0;i<=kp.p;i++)o.kp.push_back(kp.at(i,0));o.Kv=V(s.n,1.);for(int i=0;i<s.nc;i++)o.Kv[i]=kp.at(0,0);
  P2 r2W=c.F("W0",2),r2t=tauc(c),hs=c.F("h01",2),hp=c.F("pp",2);P2 W=full();axpy(W,1,r2W);axpy(W,1,r2t);
  if(fo){P2 r2=mul(c.r,c.r,2,2);axpy(W,-1,mul(al2a,r2,PX,PE));}
  if(DEL>0){P2 r2=mul(c.r,c.r,2,2);P2 e=fitx(geps,&ap,6);axpy(W,-1,mul(e,r2,PX,PE));}
  // multipoles: r^2 res_k = y t^(k+1) [ (1-al)/2 t - (ra/4) nr'_k ]
  bool in=Zi||c.t0<1,nomul=Zi&&al0>=1-1e-12&&alf(f,c.t0*(1-c.h))>=1-1e-12;double tp=in?c.t0*(1+c.h):1/(c.t0*(1-c.h));
  vector<P2> res(2*L+2);V tv={c.t0,c.t0*c.h};P2 tx=c.xi(tv);
  for(int k=0;k<=2*L+1;k++){res[k]=full();if(nomul)continue;
    axpy(res[k],1,mul(c.yt(in?k+2:1-k),oal,PX,PE));for(double&x:res[k].c)x*=.5;
    if(fo){ // - r * (r al')/4 * nr_k ;  r*nr_k = y*(t^{k+2} ...)
      P2 g(PX,1);double c1=k?k/(2.*k-1):0,c2=(k+1.)/(2*k+3);if(in){axpy(g,1-c2,c.yt(k+2));if(k)axpy(g,-c1,c.yt(k));}else{axpy(g,1,c.yt(1-k));if(k)axpy(g,-c1,c.yt(1-k+0));axpy(g,-c2,c.yt(-1-k));}
      axpy(res[k],-.25,mul(g,ra,PX,PE));}}
  double th=thc>0?thc:0;
  auto addM=[&](int i,int j,const P2&p,double w){put(o.M,i,j,p,w);};
  for(int i=0;i<s.nc;i++){int l=i+m;addM(i,i,am2,l*(l+1)/2.);addM(i,i,W,1);if(l>1){addM(i,i,hs,-1/6.);addM(i,i,hp,l==2?-.9:-.5);}
    for(int j=0;j<s.nc;j++){int l2=j+m;for(int k=abs(l-l2);k<=l+l2;k+=2){addM(i,j,res[k],-ckc(l,k,l2,m));if(th>0&&!nomul){P2 w0=full();axpy(w0,.5,mul(c.yt(in?k+2:1-k),oal,PX,PE));addM(i,j,w0,-ckc(l,k,l2,m)*th);}}}if(th>0&&fo){double rm_=0;for(double x:{-1.,0.,1.})rm_=max(rm_,fabs(grd(&ap,x)));addM(i,i,c.r,-rm_/4);}}
  for(int e=0;e<s.ne;e++){P2 q0(0,0);q0.at(0,0)=s.xk[e]*(s.xk[e]+1.);addM(s.nc+e,s.nc+e,q0,1);P2 g=c.F(s.xf[e]==0?"P0":s.xf[e]==1?"P1":"P2",1);addM(s.xl[e],s.nc+e,g,-s.xw[e]);addM(s.nc+e,s.xl[e],g,-s.xw[e]);}
  for(int b=0;b<s.ns;b++){P2 g=c.F(s.sn[b],1);put(o.F1,b,s.sl[b],g);}
  if(s.nq){P2 w1=full(),w2=full();axpy(w1,1,one);axpy(w1,-1,c.two(Om,0,true));axpy(w2,1,one);axpy(w2,1,c.two(Om,0,false));for(int b=0;b<s.nq;b++){P2 g=c.F(s.qn[b],1);put(o.N,s.ql[b],s.ns+b,mul(g,s.qs[b]<0?w1:w2,PX,PE),CS.empty()?1.:CS[b]);}}
  // high degrees
  P2 G=full();P2 k0(0,0);k0.at(0,0)=1;axpy(G,1,W);axpy(G,-1/6.,hs);axpy(G,-.5,hp);double om=1-al0;double ram=fabs(grd(&ap,0));for(double x:{-1.,1.})ram=max(ram,fabs(grd(&ap,x)));if(!fo)ram=0;
  double sum=0;auto low=[&](const P2&g){return 2*g.at(0,0)-g.nrm();};
  if(th>0){double x=1+1/th,a2=min(c.rc/sqrt(A0),.99*(1-a)/x/max(om,1e-6));P2 g=G;axpy(g,A0/2*(1-a-x*a2*om),k0);axpy(g,-x*om/(2*a2),mul(c.r,c.r,2,2));axpy(g,-x*om,c.r);axpy(g,-2*ram/4,c.r);if(low(g)<=0)o.ok=false;return o;}
  double a2=min(max(om,1e-3)*c.rc/sqrt(A0),.97-a);a2=max(a2,1e-3);
  P2 g1=G;axpy(g1,A0/2*(1-a-a2),k0);{P2 u=mul(oal,oal,PX,0);axpy(g1,-1/(2*a2),mul(u,mul(c.r,c.r,2,2),PX,PE));axpy(g1,-1,mul(oal,c.r,PX,PE));axpy(g1,-ram/4,c.r);}
  P2 g2=G;axpy(g2,A0/2*(1-a),k0);{struct Q{const Cell*c;const Fld*f;}qq={&c,&f};auto fr=[](void*u,double x){Q*q=(Q*)u;double t=q->c->t0*(1+q->c->h*x),t2=t*(Zi?2:Z0?.5:1);return (1-alf(*q->f,t))*t2/(2*fabs(t2-1)+1e-9);};P2 u=fitx(fr,&qq,8);double e=0;for(int i=0;i<=40;i++){double x=-1+i/20.,s_=0,w=1;for(int j=0;j<=8;j++){s_+=w*u.at(j,0);w*=x;}e=max(e,fr(&qq,x)-s_);}u.at(0,0)+=e*1.05;axpy(g2,-1,mul(u,c.r,PX,PE));axpy(g2,-ram/4,c.r);}
  double rcx=c.rc;
  // penalty: r^2 pen_l = lam_l sqrt(B_l) y t^(L-l+2)(or t^{-(L-l)}) * beta(xi,eta)
  V lam(s.nc),Bl(s.nc);double sc=0;for(int i=0;i<s.nc;i++){int l=i+m;lam[i]=sqrt(.01*c.rc*c.rc+.1*l*(l+1)/2.+epsn);}
  P2 Sg=full();vector<P2> ql(s.nc);
  for(int i=0;i<s.nc;i++){int l=i+m,K=L-l+1;double B=0;if(nomul){Bl[i]=0;ql[i]=P2(0,0);continue;}for(int x=-4;x<=4;x++){double t=c.t0*(1+c.h*x/4.)*(Zi?2:Z0?.5:1),o1=1-alf(f,Zi?t/2:t),rr=fo?grd(&ap,x/4.)/4:0,u2=in?t*t:1/(t*t),s1=0,s2=0,u=1;if(fabs(1-t)<1e-7)t=1-1e-7;for(int k=K;k<K+40000;k++){double c1=k/(2.*k-1),c2=(k+1.)/(2*k+3),z=in?(1-c2)-c1/(t*t):(1-c1)-c2/(t*t);{double q_=o1/2-rr*z;s1+=u*q_*q_/(2*k+1);}u*=u2;if(u<1e-14)break;}(void)s2;B=max(B,s1);}
    B*=(2*l+1)*1.002;Bl[i]=sqrt(B);if(Zi){ql[i]=P2(0,0);ql[i].at(0,0)=c.y0/2*pow(2*c.t0*(1+c.h),K+2);}else if(Z0){ql[i]=P2(0,0);ql[i].at(0,0)=c.y0*2*pow(c.t0*(1-c.h)/2,1-K);}else ql[i]=c.yt(in?K+2:1-K);axpy(Sg,Bl[i]/lam[i],ql[i]);(void)sc;}
  P2 best;double bst=1e99;for(P2*g:{&g1,&g2}){if(low(*g)<=0){ // sample
      bool pos=true;for(int i=-4;i<=4;i++)for(int j=-2;j<=2;j++){double z=0;for(int a_=0;a_<=PX;a_++)for(int b_=0;b_<=PE;b_++)z+=g->at(a_,b_)*pow(i/4.,a_)*pow(j/2.,b_);if(z<=0)pos=false;}if(!pos)continue;}
    // beta by truncated series division Sg/g
    P2 be(6,3);for(int i=0;i<=6;i++)for(int j=0;j<=3;j++){double z=i<=Sg.p&&j<=Sg.q?Sg.at(i,j):0;for(int a_=0;a_<=i;a_++)for(int b_=0;b_<=j;b_++)if((a_||b_)&&a_<=g->p&&b_<=g->q)z-=g->at(a_,b_)*be.at(i-a_,j-b_);be.at(i,j)=z/g->at(0,0);}
    P2 w=mul(be,*g,PX+6,PE+3);double r=0;P2 df(PX+6,PE+3);axpy(df,1,w);axpy(df,-1,Sg);r=df.nrm();double eps=1.02*r/(low(*g)>0?low(*g):g->at(0,0)*.3);if(getenv("DP"))printf("P %.4f g %.4f nrm %.4f low %.4f be0 %.6f eps %.6f r %.2e\n",rcx,g->at(0,0),g->nrm(),low(*g),be.at(0,0),eps,r);be.at(0,0)+=eps;double sz=be.nrm();if(sz<bst){bst=sz;best=be;}}
  if(bst>1e90){o.ok=false;return o;}
  for(int i=0;i<s.nc;i++)addM(i,i,mul(ql[i],best,PX,PE),-lam[i]*Bl[i]);
  return o;}
V start(const Sec&s,double R,double sw){int N=s.n+s.k;V S(N*N,0.);for(int i=0;i<s.nc;i++)S[i*N+i]=sw*R;for(int e=0;e<s.ne;e++)S[(s.nc+e)*(N+1)]=s.xk[e]+1-.02;
  int o=s.n;if(s.m==0){S[o*N+o]=B0[0];S[o*N+o+1]=S[(o+1)*N+o]=B0[1];S[(o+1)*N+o+1]=B0[2];for(int i=0;i<2;i++)S[(o+i)*N+o+2+i]=S[(o+2+i)*N+o+i]=1;o+=4;}if(s.m<=1){S[o*N+o]=B1;S[o*N+o+1]=S[(o+1)*N+o]=1;}return S;}
struct Res{bool ok;double wm,cm,sm;};
struct Out{bool ok;int cells,bad;V K;double wmin,cmin,smin;};
// Taylor recursion about a point: M(z)=sum M_k z^k etc. (1/h + x0 + z) dS/dz = rhs
void taylor(const Mats&A,const Mats&Ares,const Sec&s,double g0,const vector<V>&S0,int p,int q,vector<vector<V>>&C,const MP&M,const MP&F1,const MP&N,const P2&r,const V&dsv){
  int n=s.n,k=s.k,NN=n+k;C.assign(p+1,vector<V>(q+1,V(NN*NN,0.)));C[0]=S0;const V&Kv=A.Kv;
  // KP rows: K*[P Q]
  vector<vector<V>> KC(p+1,vector<V>(q+1));auto mk=[&](int i){for(int e=0;e<=q;e++){KC[i][e]=V(n*NN);for(int a=0;a<n;a++)for(int b=0;b<NN;b++)KC[i][e][a*NN+b]=Kv[a]*C[i][e][a*NN+b];}};mk(0);
  vector<vector<V>> X(p+1,vector<V>(q+1));
  for(int o=0;o<p;o++){vector<V> R(q+1,V(NN*NN,0.));
    // T = [P;Q^T] K [P Q]  order o ; H part needs multiplication with r
    vector<V> T(q+1,V(NN*NN,0.));for(int i=0;i<=o;i++)for(int e=0;e<=q;e++)for(int f=0;e+f<=q;f++)gemtm(T[e+f].data(),C[i][e].data(),KC[o-i][f].data(),NN,n,NN,1.);
    X[o]=T;
    // F terms: SF = S[:,s]*rF
    vector<V> SF(q+1,V(NN*n,0.));for(int i=0;i<=o;i++){int j=o-i;if(j>F1.p)continue;for(int e=0;e<=q;e++)for(int f=0;e+f<=q&&f<=F1.q;f++){const double*F=F1.b(j,f);const V&Ci=C[i][e];double*O=SF[e+f].data();for(int a=0;a<NN;a++)for(int b=0;b<s.ns;b++){double x=Ci[a*NN+n+b];if(x!=0)for(int c=0;c<n;c++)O[a*n+c]+=x*F[b*n+c];}}}
    static vector<vector<V>> SFs;if(o==0)SFs.assign(p+1,vector<V>());SFs[o]=SF;
    for(int e=0;e<=q;e++){V&Re=R[e];
      for(int a=0;a<n;a++)for(int b=0;b<NN;b++)Re[a*NN+b]+=-C[o][e][a*NN+b]+T[e][a*NN+b];
      if(o<=M.p&&e<=M.q){const double*Mb=M.b(o,e);for(int a=0;a<n;a++)for(int b=0;b<n;b++)Re[a*NN+b]-=Mb[a*n+b];const double*Nb=N.b(o,e);for(int a=0;a<n;a++)for(int b=0;b<k;b++)Re[a*NN+n+b]-=Nb[a*k+b];}
      // w-w : - r (QF+F^TQ^T)
      for(int x=0;x<=1&&x<=o;x++)for(int f=0;f<=1&&f<=e;f++){double rr=r.at(x,f);const V&Z=SFs[o-x][e-f];for(int a=0;a<n;a++)for(int b=0;b<n;b++)Re[a*NN+b]-=rr*(Z[a*n+b]+Z[b*n+a]);const V&TT=X[o-x][e-f];for(int a=0;a<k;a++)for(int b=0;b<k;b++)Re[(n+a)*NN+n+b]+=rr*TT[(n+a)*NN+n+b];if(o-x==0&&e-f==0)for(int a=0;a<k;a++)Re[(n+a)*NN+n+a]+=rr*dsv[a];}
      for(int a=0;a<n;a++)for(int b=0;b<k;b++)Re[a*NN+n+b]-=SF[e][(n+b)*n+a];
      for(int a=0;a<k;a++)for(int b=0;b<n;b++)Re[(n+a)*NN+b]=Re[b*NN+n+a];
      for(int a=0;a<NN*NN;a++)C[o+1][e][a]=(Re[a]-o*C[o][e][a])/(g0*(o+1));}
    mk(o+1);}
}
int main(int ac,char**av){
  FILE*fp=fopen("/home/claude/cert/data.txt","r");char nm[64];int cnt;while(fscanf(fp,"%63s",nm)==1){string s=nm;if(s=="b0"){if(fscanf(fp,"%lf %lf %lf",B0,B0+1,B0+2)!=3)return 1;}else if(s=="b1"){if(fscanf(fp,"%lf",&B1)!=1)return 1;}else if(s=="tau"||s=="Om"){int n=zz.size();auto&X=s=="tau"?tau:Om;X.assign(n,V(n));for(auto&r:X)for(double&x:r)if(fscanf(fp,"%lf",&x)!=1)return 1;}else if(s=="z"){if(fscanf(fp,"%d",&cnt)!=1)return 1;zz.resize(cnt);for(double&x:zz)if(fscanf(fp,"%lf",&x)!=1)return 1;}else{if(fscanf(fp,"%d",&cnt)!=1)return 1;EP e(cnt);for(auto&t:e)if(fscanf(fp,"%lf %d %lf",&t.a,&t.n,&t.z)!=3)return 1;fn[s]=e;}}
  fclose(fp);double y=atof(av[1]),d=atof(av[2]);int L=atoi(av[3]),m=atoi(av[4]);Par pr;double q0=11/9.,qf=1.1,q1=5/3.,rq=.02,R=31.999/(1+d),rmin=.006,near=1,sw=-.99;bool src=y<6;Fld f;double epsn=1e-4;double thm=.0005;int chk=1;string kout;
  for(int i=5;i<ac;i++){string s=av[i];auto e=s.find('=');string k=s.substr(0,e);double x=atof(s.c_str()+e+1);if(k=="dw")pr.dw=x;if(k=="jp")pr.jp=x;if(k=="jr")pr.jr=x;if(k=="jc")pr.jc=x;if(k=="dh")pr.dh=x;if(k=="dh2")pr.dh2=x;if(k=="dc")pr.dc=x;if(k=="ds")pr.ds=x;if(k=="ds2")pr.ds2=x;if(k=="dq")pr.dq=x;if(k=="dq2")pr.dq2=x;if(k=="p")pr.p=x;if(k=="tol")pr.tol=x;if(k=="sub")pr.sub=x;if(k=="q")pr.q=x;if(k=="v")pr.verb=x;if(k=="q0")q0=x;if(k=="R")R=x;if(k=="rmin")rmin=x;if(k=="q1")q1=x;if(k=="qf")qf=x;if(k=="rq")rq=x;if(k=="sw")sw=x;if(k=="src")src=x;if(k=="chk")chk=x;if(k=="pe")PE=x;if(k=="px")PX=x;if(k=="out")kout=s.substr(e+1);if(k=="epsn")epsn=x;
    if(k=="inf"){Zi=true;y=2*x;d=1;R=32;}
    if(k=="zero"){Z0=true;y=x/2;d=1;R=32;}
    if(k=="rcl")RC=x;if(k=="uc")UC=x;if(k=="cs"){CS.clear();char*q=const_cast<char*>(s.c_str())+e+1;while(*q){CS.push_back(strtod(q,&q));if(*q)q++;}}if(k=="eps"){FILE*fe=fopen(s.c_str()+e+1,"r");int n_;if(fscanf(fe,"%d",&n_)!=1)return 1;for(int j=0;j<n_;j++){double a,b;if(fscanf(fe,"%lf %lf",&a,&b)!=2)return 1;ER.push_back(log(a));EV.push_back(b);}fclose(fe);}if(k=="del")DEL=x;if(k=="ac")AC=x;
    if(k=="bump"){double A,a,b;sscanf(s.c_str()+e+1,"%lf,%lf,%lf",&A,&a,&b);for(size_t i=0;i<zz.size();i++){double w=zz[i]==a?-A:zz[i]==b?A:0;tau[i][0]+=w;tau[0][i]-=w;}}
    if(k=="fld"){f.on=true;double w[8];sscanf(s.c_str()+e+1,"%lf,%lf,%lf,%lf,%lf,%lf,%lf,%lf",w,w+1,w+2,w+3,w+4,w+5,w+6,w+7);f.t1=w[0]/y;f.t2=(w[0]+w[1])/y;f.a0=w[2];f.am=w[3];f.t3=w[4]/y;f.t4=(w[4]+w[5])/y;f.t5=w[6]/y;f.t6=(w[6]+w[7])/y;}}
  (void)near;Sec s(L,m,src);int n=s.n,k=s.k,NN=n+k;
  V nr=f.on?V{.15,.115,.09,.07,.054,.04,.03,.022,.016,.0105,.0065,.004,.0025,.0015,.0007}:V{.15,.1,.065,.043,.028,.018,.012,.0075,.0045,.0027,.0015,.0007};V ed={1.};for(double u:nr){ed.push_back(1+u);ed.push_back(1-u);}double u=1+nr[0];while(u*y*(f.on&&u<f.t6*1.02?qf:q0)<R){u*=(f.on&&u<f.t6*1.02?qf:q0);ed.push_back(u);}ed.push_back(R/y);u=1-nr[0];while(u*y>rmin){u/=(u*y<rq?q1:(f.on&&u>f.t1*.98?qf:q0));ed.push_back(u);}
  if(!Z0&&!Zi){double q=RC/y;vector<double> e2;for(double e:ed)if(fabs(e/q-1)>.03||fabs(e-1)<.03)e2.push_back(e);ed=e2;for(double u:{.985,.995,1.005,1.015})if(fabs(q*u-1)>.03)ed.push_back(q*u);}
  if(Z0||Zi){ed.clear();double u=R/y;while(u*y>rmin){ed.push_back(u);u/=(u*y<rq?q1:Zi&&u*y>5?qf:q0);}ed.push_back(rmin/y);}
  if(f.on)for(double t:{f.t1,f.t2,f.t3,f.t4,f.t5,f.t6})if(t*y<R){bool cl=false;for(double e:ed)if(fabs(e/t-1)<.02&&fabs(e-1)>.02)cl=true;(void)cl;ed.push_back(t);}
  {double top=*max_element(ed.begin(),ed.end());double z=1;V TQ=y<.045?V{.995,.995,.993,.99,.985,.98,.97,.96,.94,.92}:V{.99,.985,.98,.97,.96,.94,.92};for(double q:TQ){z*=q;ed.push_back(top*z);}vector<double> e2;for(double e:ed)if(!(e<top*.999&&e>top*z*1.001))e2.push_back(e);double zz_=1;for(double q:TQ){zz_*=q;e2.push_back(top*zz_);}ed=e2;}
  sort(ed.begin(),ed.end());for(size_t i=1;i<ed.size();)if(ed[i]/ed[i-1]-1<1e-6)ed.erase(ed.begin()+i);else i++;
  {double yy=Z0?RL:Zi?RC:min(RC,max(RL,y)),t20=0;for(size_t i=0;i<zz.size();i++)for(size_t j=0;j<zz.size();j++)t20+=exp(-zz[i]*RC)*tau[i][j]*exp(-zz[j]*yy);double q=sqrt(max(.1,t20+.16)/2);vector<double> e2={ed[0]};for(size_t i=1;i<ed.size();i++){double r=ed[i]*y,hm=min(.3,1.6/(q*r)),h=(ed[i]-ed[i-1])/(ed[i]+ed[i-1]);int c=max(1,(int)ceil(h/hm));for(int k=1;k<=c;k++)e2.push_back(k==c?ed[i]:ed[i-1]*pow(ed[i]/ed[i-1],double(k)/c));}ed=e2;}
  double A0=(L+1.)*(L+2.);double om1=1-alf(f,1.),a1_=aaf(f,1.);double xx=.93*(A0/2*(1-a1_))/((sqrt(A0)+1)*y*(1+d)*(1+nr.back())*max(om1,1e-3)),TH=1/(xx-1);if(om1<1e-3)TH=1;
  double Rm=ed.back()*y;V S1=start(s,Rm,sw);vector<V> S(pr.q+1,V(NN*NN,0.));S[0]=S1;if(pr.q>0)for(int i=0;i<s.nc;i++)S[1][i*NN+i]=sw*Rm*d;int bad=0,nce=0;double wm=1e9,cm=1e9,sm=1e9,sx=1e9;
  if(sw<=0){double tc=ed.back(),h=1e-3;Cell c(y,d,tc,h);Mats A=mats(c,s,f,pr,0,epsn);V rat(s.nc,1.);
    if(!A.ok){printf("far start fails\n");return 1;}
    for(double u:{1.03,1.1,1.2,1.35,1.6,2.,3.,5.,10.,30.,1000.}){Cell cu(y,d,tc*u,1e-4);Mats B=mats(cu,s,f,pr,0,epsn);if(!B.ok){printf("far zone fails at factor %g\n",u);return 1;}for(int i=0;i<s.nc;i++){double lo=2*B.M.b(0,0)[i*n+i];for(int a=0;a<=PX;a++)for(int b=0;b<=PE;b++)lo-=fabs(B.M.b(a,b)[i*n+i]);rat[i]=min(rat[i],lo/(u*u)/A.M.b(0,0)[i*n+i]*A.Kv[i]/B.Kv[i]);}}
    if(getenv("FAR")){printf("far ratio");for(double z:rat)printf(" %.4f",z);printf(" | M/r2 %.4f\n",A.M.b(0,0)[0]/(c.rc*c.rc));}
    for(int i=0;i<s.nc;i++)if(!(rat[i]>0)){printf("far zone not positive l=%d\n",i+m);return 1;}
    for(int i=0;i<s.nc;i++){V v(pr.q+1,0.);double m0=A.M.b(0,0)[i*n+i];double p=m0>0?-sw*sqrt(m0/A.Kv[i]):0;for(int e=0;e<=pr.q;e++)S[e][i*NN+i]=0;if(m0>0){V me(pr.q+1,0.),sq(pr.q+1,0.);for(int b=0;b<=PE&&b<=pr.q;b++)for(int a=0;a<=PX;a++)me[b]+=A.M.b(a,b)[i*n+i];sq[0]=sqrt(me[0]);for(int b=1;b<=pr.q;b++){double z=me[b];for(int a=1;a<b;a++)z-=sq[a]*sq[b-a];sq[b]=z/(2*sq[0]);}for(int b=0;b<=pr.q;b++)S[b][i*NN+i]=-sw*sqrt(rat[i])*sq[b]/sqrt(A.Kv[i]);}(void)p;}}

  // ---- adaptive version: cell size and degrees chosen by cost
  struct Pick{double lo,cost,met;int p,q;vector<V> S;};auto costf=[&](int p,int q,int KD){double Lb=(2*q+2)*(2*p+2+KD)*62/64.,M=Lb>30?.06*pow(Lb/500,1.5)+.0004:.0004+Lb*Lb*3e-7;return (double(n)*n*(n+2*k)+2.*n*k*(n+k)+double(k)*k*n)*M/1000;};
  vector<pair<int,int>> dg0;for(int a=3;a<=pr.p;a++)for(int b=min(2,pr.q);b<=pr.q;b++)dg0.push_back({a,b});sort(dg0.begin(),dg0.end(),[&](auto x,auto y){return costf(x.first,x.second,0)<costf(y.first,y.second,0);});
  double JP=pr.jp,JR=pr.jr;
  vector<V> S0_;
  auto cellf=[&](double lo,double hi,bool cross,Pick&out,double cmax)->double{double tc=(lo+hi)/2,h=(hi-lo)/(hi+lo);Cell c(y,d,tc,h);double rc=c.rc;double th=cross?1:0;
    Mats A;if(th>0){for(double q:{.01,.02,.03,.045,.06,.08,.1,.13,.17,.22,.3,.4,.55,.75,1.,1.5,2.5,4.,6.,9.,14.,22.}){A=mats(c,s,f,pr,q,epsn);if(A.ok){static int pr1=0;if(!pr1++&&pr.verb>1)printf("theta %.3f\n",q);break;}}}else A=mats(c,s,f,pr,th,epsn);if(!A.ok)return -1.;
    if(getenv("DM")){printf("M %.6f %.4f %.4f th %.3f :",rc,A.al,A.a,th);for(int i=0;i<4;i++)printf(" %.6f",A.M.b(0,0)[i*n+i]);printf(" | %.6f %.6f\n",A.M.b(0,0)[1],A.M.b(0,0)[2]);}
    MP Mr=A.M;P2 r2=mul(c.r,c.r,2,2);double nz=1/(1+pow(rc/.15,4));for(int i=0;i<s.nc;i++)put(Mr,i,i,r2,-pr.dw);double dsx=0,stf=.015*max(0.,A.M.b(0,0)[0]-s.m*(s.m+1)/2.-12);for(int i=0;i<n;i++)Mr.b(0,0)[i*n+i]-=(i<s.nc?pr.dh+pr.dh2*nz+stf:pr.dc+min(3e-4,1e-3*stf));if(stf>0)dsx=min(2e-3,.01*stf);
    double dsv=dsx/pow(1+rc,1.5)+pr.ds/pow(1+rc,1.5)+pr.ds2/(rc+.001)*nz;V dv(k,dsv);for(int b=s.ns;b<k;b++)dv[b]=pr.dq/pow(1+rc,1.5)+pr.dq2/(rc+.001)*nz;
    // integrate at the nodes in eta, interpolate at Chebyshev nodes in xi
    int p=pr.p,q=pr.q;static vector<V> Vx,Ve;static V xn,en;if(Vx.empty()){auto inv=[&](const V&x){int N=x.size();vector<V> A(N,V(2*N,0.));for(int i=0;i<N;i++){double w=1;for(int j=0;j<N;j++){A[i][j]=w;w*=x[i];}A[i][N+i]=1;}for(int i=0;i<N;i++){int g=i;for(int k=i;k<N;k++)if(fabs(A[k][i])>fabs(A[g][i]))g=k;swap(A[i],A[g]);double f=A[i][i];for(double&z:A[i])z/=f;for(int k=0;k<N;k++)if(k!=i){double f=A[k][i];if(f!=0)for(int j=0;j<2*N;j++)A[k][j]-=f*A[i][j];}}vector<V> o(N,V(N));for(int i=0;i<N;i++)for(int j=0;j<N;j++)o[i][j]=A[i][N+j];return o;};
      for(int i=0;i<=p;i++)xn.push_back(cos(M_PI*(i+.5)/(p+1)));for(int i=0;i<=q;i++)en.push_back(cos(M_PI*(i+.5)/(q+1)));Vx=inv(xn);Ve=inv(en);}
    vector<vector<V>> C(p+1,vector<V>(q+1,V(NN*NN,0.))),Ch=C;vector<V> Se(q+1),Sm(q+1);
    double pm=0;for(int a=0;a<n;a++)pm=max(pm,A.Kv[a]*fabs(S[0][a*NN+a]));
    for(int g=0;g<=q;g++){V X(NN*NN,0.);double w=1;for(int e=0;e<=q;e++){for(int a=0;a<NN*NN;a++)X[a]+=w*S[e][a];w*=en[g];}
      // matrices at eta node as polynomials in xi
      vector<V> Mx(PX+1,V(n*n,0.)),Fx(PX+1,V(k*n,0.)),Nx(PX+1,V(n*k,0.));for(int i=0;i<=PX;i++){double w=1;for(int e=0;e<=PE;e++){const double*u=Mr.b(i,e);for(int a=0;a<n*n;a++)Mx[i][a]+=w*u[a];u=A.F1.b(i,e);for(int a=0;a<k*n;a++)Fx[i][a]+=w*u[a];u=A.N.b(i,e);for(int a=0;a<n*k;a++)Nx[i][a]+=w*u[a];w*=en[g];}}
      V Mg(n*n),Fg(k*n),Ng(n*k);double rg=0;auto ev=[&](double x){fill(Mg.begin(),Mg.end(),0.);fill(Fg.begin(),Fg.end(),0.);fill(Ng.begin(),Ng.end(),0.);double w=1;for(int i=0;i<=PX;i++){for(int a=0;a<n*n;a++)Mg[a]+=w*Mx[i][a];for(int a=0;a<k*n;a++)Fg[a]+=w*Fx[i][a];for(int a=0;a<n*k;a++)Ng[a]+=w*Nx[i][a];w*=x;}rg=c.r.at(0,0)+c.r.at(0,1)*en[g]+x*(c.r.at(1,0)+c.r.at(1,1)*en[g]);};
      V T(NN*NN),K(n*NN),SF(NN*n);auto rhs=[&](const V&X,double x,V&R){double kx=0;{double w=1;for(double z:A.kp){kx+=w*z;w*=x;}}for(int a=0;a<n;a++)for(int b=0;b<NN;b++)K[a*NN+b]=(a<s.nc?kx:A.Kv[a])*X[a*NN+b];fill(T.begin(),T.end(),0.);gemtm(T.data(),X.data(),K.data(),NN,n,NN,1.);fill(SF.begin(),SF.end(),0.);for(int a=0;a<NN;a++)for(int b=0;b<s.ns;b++){double z=X[a*NN+n+b];if(z!=0)for(int j=0;j<n;j++)SF[a*n+j]+=z*Fg[b*n+j];}
        for(int a=0;a<n;a++)for(int b=0;b<n;b++)R[a*NN+b]=-X[a*NN+b]-Mg[a*n+b]+T[a*NN+b]-rg*(SF[a*n+b]+SF[b*n+a]);
        for(int a=0;a<n;a++)for(int b=0;b<k;b++)R[(n+b)*NN+a]=R[a*NN+n+b]=-X[a*NN+n+b]+T[a*NN+n+b]-Ng[a*k+b]-SF[(n+b)*n+a];
        for(int a=0;a<k;a++)for(int b=0;b<k;b++)R[(n+a)*NN+n+b]=rg*(T[(n+a)*NN+n+b]+(a==b?dv[a]:0));double w=1/(1/h+x);for(double&z:R)z*=w;};
      V k1(NN*NN),k2(NN*NN),k3(NN*NN),k4(NN*NN),Y(NN*NN);
      double x=1;for(int nd=0;nd<=p+1;nd++){double x1=nd<=p?xn[nd]:-1.;int ns_=max(4,(int)ceil((x-x1)*h*max(6.,2*pm)*pr.sub));double dx=(x1-x)/ns_;for(int st=0;st<ns_;st++){ev(x);rhs(X,x,k1);for(int a=0;a<NN*NN;a++)Y[a]=X[a]+dx/2*k1[a];ev(x+dx/2);rhs(Y,x+dx/2,k2);for(int a=0;a<NN*NN;a++)Y[a]=X[a]+dx/2*k2[a];rhs(Y,x+dx/2,k3);for(int a=0;a<NN*NN;a++)Y[a]=X[a]+dx*k3[a];ev(x+dx);rhs(Y,x+dx,k4);for(int a=0;a<NN*NN;a++)X[a]+=dx/6*(k1[a]+2*k2[a]+2*k3[a]+k4[a]);x+=dx;}
        x=x1;if(nd<=p)for(int i=0;i<=p;i++)for(int e=0;e<=q;e++){double w=(i?2.:1.)/(p+1)*cos(M_PI*i*(nd+.5)/(p+1))*(e?2.:1.)/(q+1)*cos(M_PI*e*(g+.5)/(q+1));V&Ci=Ch[i][e];for(int a=0;a<NN*NN;a++)Ci[a]+=w*X[a];}}}

    static vector<vector<double>> TT;if(TT.empty()){int N=max(p,q)+1;TT.assign(N,vector<double>(N,0.));TT[0][0]=1;if(N>1)TT[1][1]=1;for(int i=2;i<N;i++)for(int j=0;j<N;j++)TT[i][j]=(j?2*TT[i-1][j-1]:0)-TT[i-2][j];}
    int pf=p,qf_=q;
    // quick lower bound for the degree: chebyshev tails of the w-block
    for(auto dq:dg0){int p=dq.first,q=dq.second;double cst=costf(p,q,(int)A.kp.size()-1);if(cst>=cmax)break;
      double tl=0;for(int i=0;i<=pf;i++)for(int e=0;e<=qf_;e++)if(i>p||e>q)for(int a=0;a<n;a++)tl=max(tl,fabs(Ch[i][e][a*NN+a])*(i>p?i/h:1));if(tl>.2+20*(pr.dh+pr.dw*rc*rc))continue;
      vector<vector<V>> C(p+1,vector<V>(q+1,V(NN*NN,0.)));for(int a=0;a<NN*NN;a++)for(int i=0;i<=p;i++)for(int e=0;e<=q;e++){double z=Ch[i][e][a];if(z!=0)for(int j=i&1;j<=i;j+=2)for(int g=e&1;g<=e;g+=2)C[j][g][a]+=z*TT[i][j]*TT[e][g];}
      // jump condition at the upper edge
      {V E(NN*NN,0.),D0(NN*NN,0.);for(int e=0;e<=pr.q;e++)for(int a=0;a<NN*NN;a++){double z=S0_[e][a];if(e<=q)for(int i=0;i<=p;i++)z-=C[i][e][a];if(e==0)D0[a]=z;E[a]+=fabs(z);}
       double rr=hi*y;bool jo=false;for(double lam=1e-4;lam<1e4&&!jo;lam*=2){bool g=true;for(int a=0;a<NN&&g;a++){double z=D0[a*NN+a]-(E[a*NN+a]-fabs(D0[a*NN+a]));for(int b=0;b<NN;b++)if(b!=a)z-=E[a*NN+b]*((a<n)==(b<n)?1:a<n?lam:rr/lam);if(z<0)g=false;}jo=g;}if(!jo)continue;}
      bool okk=false;
    double wmin=1e9,cmin=1e9,smin=1e9,qmin=1e9;if(chk){
      int P=2*p+1,Q=2*q+1;P=max(P,PX)+(int)A.kp.size()-1;MP D(P,Q,NN,NN);
      int KD=A.kp.size()-1;MP T(2*p+KD,2*q,NN,NN);{MP T1(2*p,2*q,NN,NN),T2=T1;for(int i=0;i<=p;i++)for(int j=0;j<=p;j++)for(int e=0;e<=q;e++)for(int g=0;g<=q;g++){gemtm(T1.b(i+j,e+g),C[i][e].data(),C[j][g].data(),NN,s.nc,NN,-1.);if(s.ne)gemtm(T2.b(i+j,e+g),C[i][e].data()+s.nc*NN,C[j][g].data()+s.nc*NN,NN,s.ne,NN,-1.);}
        size_t sz=(size_t)(2*q+1)*NN*NN;for(int i=0;i<=2*p;i++){const double*z=T1.b(i,0);for(int k_=0;k_<=KD;k_++){double*o=T.b(i+k_,0);double w=A.kp[k_];for(size_t t=0;t<sz;t++)o[t]+=w*z[t];}z=T2.b(i,0);double*o=T.b(i,0);for(size_t t=0;t<sz;t++)o[t]+=z[t];}}
      MP SF(p+PX,q+PE,NN,n);for(int i=0;i<=p;i++)for(int j=0;j<=PX;j++)for(int e=0;e<=q;e++)for(int g=0;g<=PE;g++){const double*F=A.F1.b(j,g);double*O=SF.b(i+j,e+g);for(int a=0;a<NN;a++)for(int b=0;b<s.ns;b++){double x=C[i][e][a*NN+n+b];if(x!=0)for(int cc=0;cc<n;cc++)O[a*n+cc]+=x*F[b*n+cc];}}
      auto at=[&](int i,int e)->double*{static V dummy;if(i<=P&&e<=Q)return D.b(i,e);dummy.assign(NN*NN,0);return dummy.data();};
      for(int i=0;i<=p;i++)for(int e=0;e<=q;e++){double*o0=at(i,e);for(int a=0;a<NN*NN;a++){o0[a]+=i*C[i][e][a];}for(int a=0;a<NN;a++)for(int b=0;b<NN;b++)if(a<n||b<n)o0[a*NN+b]+=C[i][e][a*NN+b];if(i>0){double*o1=at(i-1,e);for(int a=0;a<NN*NN;a++)o1[a]+=i/h*C[i][e][a];}}
      for(int i=0;i<=2*p+KD;i++)for(int e=0;e<=2*q;e++){const double*t=T.b(i,e);double*o0=at(i,e);for(int a=0;a<NN;a++)for(int b=0;b<NN;b++)if(a<n||b<n)o0[a*NN+b]+=t[a*NN+b];for(int x=0;x<2;x++)for(int g=0;g<2;g++){double*o1=at(i+x,e+g);double rr=c.r.at(x,g);for(int a=n;a<NN;a++)for(int b=n;b<NN;b++)o1[a*NN+b]+=rr*t[a*NN+b];}}
      for(int i=0;i<=PX;i++)for(int e=0;e<=PE;e++){const double*Mb=A.M.b(i,e);const double*Nb=A.N.b(i,e);double*o0=at(i,e);for(int a=0;a<n;a++)for(int b=0;b<n;b++)o0[a*NN+b]+=Mb[a*n+b];for(int a=0;a<n;a++)for(int b=0;b<k;b++){o0[a*NN+n+b]+=Nb[a*k+b];}}
      for(int i=0;i<=p+PX;i++)for(int e=0;e<=q+PE;e++){const double*z=SF.b(i,e);double*o0=at(i,e);for(int a=0;a<n;a++)for(int b=0;b<k;b++)o0[a*NN+n+b]+=z[(n+b)*n+a];for(int x=0;x<2;x++)for(int g=0;g<2;g++){double*o1=at(i+x,e+g);double rr=c.r.at(x,g);for(int a=0;a<n;a++)for(int b=0;b<n;b++)o1[a*NN+b]+=rr*(z[a*n+b]+z[b*n+a]);}}
      V nm_(NN*NN,0.);for(int i=0;i<=P;i++)for(int e=0;e<=Q;e++){const double*z=D.b(i,e);for(int a=0;a<n;a++)for(int b=0;b<NN;b++)nm_[a*NN+b]+=fabs(z[a*NN+b]);for(int a=n;a<NN;a++)for(int b=n;b<NN;b++)nm_[a*NN+b]+=fabs(z[a*NN+b]);}
      V dg(NN),gr(NN,0.);for(int a=0;a<NN;a++){double c0=D.b(0,0)[a*NN+a],o_=0;for(int b=(a<n?0:n);b<(a<n?n:NN);b++)o_+=nm_[a*NN+b];dg[a]=2*max(c0,0.)-o_+min(c0,0.)*0;if(c0<0)dg[a]=c0;}
      for(int a=0;a<n;a++)for(int b=n;b<NN;b++){gr[a]+=nm_[a*NN+b];gr[b]+=nm_[a*NN+b];}
      if(false){for(int a=0;a<n;a++)for(int b=n;b<NN;b++)if(nm_[a*NN+b]>1e-5){double bg=0;int bi=0,be=0;for(int i=0;i<=P;i++)for(int e=0;e<=Q;e++){double z=fabs(D.b(i,e)[a*NN+b]);if(z>bg){bg=z;bi=i;be=e;}}printf("G %d %d %.2e max coef %.2e at xi^%d eta^%d  Q=%.3g\n",a,b-n,nm_[a*NN+b],bg,bi,be,C[0][0][a*NN+b]);}for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(nm_[a*NN+b]>1e-4||a==b){double bg=0;int bi=0,be=0;for(int i=0;i<=P;i++)for(int e=0;e<=Q;e++)if(i+e){double z=fabs(D.b(i,e)[a*NN+b]);if(z>bg){bg=z;bi=i;be=e;}}printf("D %d %d %.2e c0 %.2e max coef %.2e at xi^%d eta^%d\n",a,b,nm_[a*NN+b],D.b(0,0)[a*NN+b],bg,bi,be);}for(int a=n;a<NN;a++)for(int b=n;b<NN;b++)if(nm_[a*NN+b]>1e-6){double bg=0;int bi=0,be=0;for(int i=0;i<=P;i++)for(int e=0;e<=Q;e++){double z=fabs(D.b(i,e)[a*NN+b]);if(z>bg){bg=z;bi=i;be=e;}}printf("H %d %d %.2e max coef %.2e at xi^%d eta^%d  R=%.3g\n",a-n,b-n,nm_[a*NN+b],bg,bi,be,C[0][0][a*NN+b]);}}
      double r1_=rc*(1+(Z0||Zi?0:d))*(1+h);double bw=-1e9,bl=1;for(double lam=1e-5;lam<1e5;lam*=1.5){double z=1e9;for(int a=0;a<n;a++)z=min(z,(dg[a]-lam*gr[a])/(a<s.nc?1.:1.));for(int a=n;a<NN;a++)z=min(z,(dg[a]-r1_/lam*gr[a])/max(1.,1.));if(z>bw){bw=z;bl=lam;}}
      for(int a=0;a<n;a++){double z=dg[a]-bl*gr[a];if(a<s.nc)wmin=min(wmin,z);else cmin=min(cmin,z);}for(int a=n;a<NN;a++){double z=(dg[a]-r1_/bl*gr[a])/rc;if(a<n+s.ns)smin=min(smin,z);else qmin=min(qmin,z);}
      okk=wmin>0&&cmin>0&&smin>0&&qmin>0;(void)0;}

      if(!okk)continue;
      out.S.assign(pr.q+1,V(NN*NN,0.));for(int i=0;i<=p;i++)for(int e=0;e<=q;e++)for(int a=0;a<NN*NN;a++)out.S[e][a]+=(i%2?-1.:1.)*C[i][e][a];
      double mp=0;for(int a=0;a<n;a++)mp=max(mp,fabs(out.S[0][a*NN+a]));if(!(mp<1e3))return -1.;
      out.lo=lo;out.cost=cst;out.p=p;out.q=q;return cst;}
    return -1.;};
  vector<double> fe;{double q=RC/y;if(!Z0&&!Zi){fe.push_back(q*1.005);fe.push_back(q*.995);}else{fe.push_back(q);}if(f.on)for(double t:{f.t1,f.t2,f.t3,f.t4,f.t5,f.t6})fe.push_back(t);fe.push_back(rmin/y);}sort(fe.rbegin(),fe.rend());
  double pos=ed.back(),bot=rmin/y,totc=0;int nfail=0;
  while(pos>bot*(1+1e-9)){double nx=bot;for(double t:fe)if(t<pos*(1-1e-6)){nx=max(nx,t);break;}
    S0_=S;for(int a=0;a<NN;a++)S[0][a*NN+a]-=a<n?JP:a<n+s.ns?JR:pr.jc;  // room for truncation errors
    double u=pos-1;Pick best;best.met=1e99;int npass=0;
    auto cand=[&](double lo,bool cross,double len){Pick o;double cm=best.met*len;vector<V> keep=S;double z=cellf(lo,pos,cross,o,cm);S=keep;if(z>=0){npass++;o.met=z/len;if(o.met<best.met)best=o;}};
    if(!Z0&&!Zi&&u>0&&u<min(.013,UC/y))cand(1-u,true,1.2);
    if(npass==0||u>min(.0016,UC/y))for(int c=0;c<11;c++){static const double RR[11]={2.2,1.8,1.5,1.35,1.22,1.12,1.06,1.03,1.015,1.007,1.0035},QQ[11]={4,3,2.4,1.9,1.55,1.3,1.15,1.07,1.035,1.017,1.008};double lo=pos/RR[c],len=0;if(!Z0&&!Zi){if(u>0)lo=max(lo,1+u/QQ[c]);else lo=max(lo,1+u*QQ[c]);}lo=max(lo,nx);if((lo-nx)/nx<.004)lo=nx;
      len=log(pos/lo);if(!Z0&&!Zi&&fabs(u)<.35)len=max(len,.45*fabs(log(fabs((lo-1)/(pos-1)))));cand(lo,false,len);if(npass>=2&&c>1)break;if(npass&&lo==nx)break;}
    if(best.met>1e90){nfail++;printf("no cell passes at t %.5f r %.4f\n",pos,pos*y);bad++;break;}
    if(pr.verb>1)printf("t %.5f -> %.5f r %.4f p %d q %d cost %.3f\n",pos,best.lo,best.lo*y,best.p,best.q,best.cost);
    pos=best.lo;S=best.S;totc+=best.cost;nce++;}
  printf("adaptive cost %.2f s\n",totc);ed={pos};

  printf("y %.5f L %d m %d cells %d bad %d  min w %.2e chi %.2e s %.2e c %.2e  | Pdiag end:",y,L,m,nce,bad,wm,cm,sm,sx);for(int i=0;i<min(n,6);i++)printf(" %.3f",S[0][i*NN+i]);printf("\n");
  { // near zone (0,r_b]: P = const matrix (integrated value, lowered on the exchange fields and slightly on w), Q const, R_cc' = Q^T kap Q + G^T D^-1 G ; accumulators get C/r
    double rb=ed[0]*y,rt=rb*(1+(Z0||Zi?0:d));auto jac=[&](V A,int N){for(int sw_=0;sw_<30;sw_++){double of=0;for(int i=0;i<N;i++)for(int j=0;j<i;j++)of+=A[i*N+j]*A[i*N+j];if(of<1e-22)break;for(int p_=0;p_<N;p_++)for(int q_=p_+1;q_<N;q_++){double g=A[p_*N+q_];if(fabs(g)<1e-18)continue;double th_=(A[q_*N+q_]-A[p_*N+p_])/(2*g),t=(th_>=0?1:-1)/(fabs(th_)+sqrt(th_*th_+1)),c=1/sqrt(t*t+1),z=t*c;for(int k_=0;k_<N;k_++){double u=A[k_*N+p_],v=A[k_*N+q_];A[k_*N+p_]=c*u-z*v;A[k_*N+q_]=z*u+c*v;}for(int k_=0;k_<N;k_++){double u=A[p_*N+k_],v=A[q_*N+k_];A[p_*N+k_]=c*u-z*v;A[q_*N+k_]=z*u+c*v;}}}double mn=1e9;for(int i=0;i<N;i++)mn=min(mn,A[i*N+i]);return mn;};
    auto kv=[&](int i){return i<s.nc?2.:1.;};V P0(n*n),D0(n*n),bP,bD;double bm=-1e9,bx=0,bw=0;double vr=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++){double z=0;for(int e=1;e<=pr.q;e++)z+=fabs(S[e][i*NN+j]);vr=max(vr,z);}
    double pmn=1e9;for(double ex:{.05,.1,.2,.3,.45,.6})for(double ew:{.002,.01,.03}){double zz2=1e9,pz=1e9;V Pc,Dc;for(double et:{-1.,-.5,.5,1.,0.}){double rbe=rb*(1+(Z0||Zi?0:d)*et);for(int i=0;i<n;i++)for(int j=0;j<n;j++){double z=0,w=1;for(int e=0;e<=pr.q;e++){z+=w*S[e][i*NN+j];w*=et;}P0[i*n+j]=z-(i==j?(i<s.nc?ew:ex):0);}
      for(int i=0;i<n;i++)for(int j=0;j<n;j++){double z=P0[i*n+j];for(int k_=0;k_<n;k_++)z-=P0[i*n+k_]*kv(k_)*P0[k_*n+j];if(i==j){double k0=i<s.nc?i+m:s.xk[i-s.nc];z+=k0*(k0+1)/kv(i)-(i<s.nc?9.4*rbe:0);}D0[i*n+j]=z;}
      zz2=min(zz2,jac(D0,n));pz=min(pz,jac(P0,n));}
      if(zz2>bm){bm=zz2;pmn=pz;bx=ex;bw=ew;bP=P0;bD=D0;}}
    double pmin=pmn;bool ok=bm>0&&pmin>0;int nq=k-s.ns;V X(n*nq),G(n*nq);for(int i=0;i<n;i++)for(int b=0;b<nq;b++){double z=S[0][i*NN+n+s.ns+b];for(int k_=0;k_<n;k_++)z-=bP[i*n+k_]*kv(k_)*S[0][k_*NN+n+s.ns+b];G[i*nq+b]=X[i*nq+b]=z;}
    if(ok&&nq){V A=bD;for(int i=0;i<n;i++){double f_=A[i*n+i];for(int j=0;j<n;j++)A[i*n+j]/=f_;for(int j=0;j<nq;j++)X[i*nq+j]/=f_;for(int k_=0;k_<n;k_++)if(k_!=i){double g=A[k_*n+i];if(g!=0){for(int j=0;j<n;j++)A[k_*n+j]-=g*A[i*n+j];for(int j=0;j<nq;j++)X[k_*nq+j]-=g*X[i*nq+j];}}}}
    double K0=0,KX=0;V KM(nq*nq);for(int b=0;b<nq;b++){K0-=S[0][(n+s.ns+b)*(NN+1)];for(int b2=0;b2<nq;b2++){double z=0;for(int i=0;i<n;i++)z+=kv(i)*S[0][i*NN+n+s.ns+b]*S[0][i*NN+n+s.ns+b2]+G[i*nq+b]*X[i*nq+b2];KM[b*nq+b2]=z*rb;}KX+=KM[b*nq+b];}
    if(kout.size()){string f2=kout+".near";FILE*o=fopen(f2.c_str(),"w");for(int b=0;b<nq;b++){for(int b2=0;b2<nq;b2++)fprintf(o,"%.12g ",KM[b*nq+b2]);fprintf(o,"\n");}fclose(o);}
    printf("near: r_b %.4g eig D %.4f P %.4f (ex %.2f ew %.3f var %.1e)  trK %.5g extra %.4g %s\n",rb,bm,pmin,bx,bw,vr,K0,KX,ok?"":"NEARBAD");}
  if(getenv("END")){printf("near end r %.5g\n",ed[0]*y);for(int a=0;a<NN;a++){printf("%2d %s",a,a<s.nc?"w":a<n?"x":a<n+s.ns?"s":"c");for(int b=0;b<=a;b++)printf(" %9.3g",S[0][a*NN+b]);printf("\n");}}
  if(kout.size()){FILE*o=fopen(kout.c_str(),"w");fprintf(o,"%d %d\n",s.nq,pr.q);for(int b=0;b<s.nq;b++)fprintf(o,"%s %d\n",s.qn[b].c_str(),s.ql[b]+m);for(int e=0;e<=pr.q;e++)for(int a=0;a<s.nq;a++){for(int b=0;b<s.nq;b++)fprintf(o,"%.12g ",-S[e][(n+s.ns+a)*NN+n+s.ns+b]);fprintf(o,"\n");}fclose(o);}
  return bad?2:0;}
