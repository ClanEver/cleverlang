/* Vesta MSM: lib/crypto/vesta.clvr (Clever) against zakura-pasta-curves 4.0.0's
   try_multiexp_vartime (the GLV path halo2's best_multiexp takes first), on the same
   points ([s]G for seeded s) and seeded scalars. For each size: the Clever result must equal
   Zakura's at every window width c = 5..14; then the best width's time (best of 5) against
   Zakura's (best of 5); then the fixed-base API (vesta_prepare + vesta_msm_fixed) against
   Zakura's prepared path. Single thread: run with RAYON_NUM_THREADS=1 (run.sh does). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
void rs_vesta_points(uint64_t*,size_t,uint64_t); uint32_t rs_vesta_msm(uint64_t*,const uint64_t*,const uint64_t*,size_t);
double rs_vesta_msm_bench(uint64_t*,const uint64_t*,const uint64_t*,size_t,uint32_t);
uint64_t vesta_msm_scratch_len(uint64_t,uint64_t); _Bool vesta_msm(uint64_t*,const uint64_t*,uint64_t,const uint64_t*,uint64_t,uint64_t*,uint64_t,uint64_t,uint64_t);
void vesta_to_mont(uint64_t*,uint64_t,uint64_t);
double rs_vesta_prepared_bench(uint64_t*,const uint64_t*,const uint64_t*,size_t,uint32_t);
uint64_t vesta_fixed_table_len(uint64_t,uint64_t); uint64_t vesta_fixed_scratch_len(uint64_t,uint64_t);
void vesta_prepare(uint64_t*,uint64_t,const uint64_t*,uint64_t,uint64_t*,uint64_t,uint64_t,uint64_t);
_Bool vesta_msm_fixed(uint64_t*,const uint64_t*,uint64_t,const uint64_t*,uint64_t,uint64_t*,uint64_t,uint64_t,uint64_t);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
int main(int argc,char**argv){
  size_t ns[]={256,1024,2048,4096,16384};
  for(int k=0;k<5;k++){size_t n=ns[k];
    uint64_t*p=malloc(64*n),*pm=malloc(64*n),*s=malloc(32*n),o1[8],o2[8];
    rs_vesta_points(p,n,42+n); memcpy(pm,p,64*n); vesta_to_mont(pm,8*n,n);
    uint64_t x=88172645463325252ull^n;for(size_t i=0;i<4*n;i++){x^=x<<13;x^=x>>7;x^=x<<17;s[i]=x;} for(size_t i=0;i<n;i++)s[4*i+3]&=0x3fffffffffffffffull;
    rs_vesta_msm(o1,p,s,n);
    int okall=1; double bestc=1e18; int bestw=0;
    for(uint64_t c=5;c<=14;c++){ size_t L=vesta_msm_scratch_len(n,c); uint64_t*sc=malloc(8*L);
      memset(o2,0,64); vesta_msm(o2,pm,8*n,s,4*n,sc,L,n,c); int ok=!memcmp(o1,o2,64); okall&=ok;
      double b=1e18; for(int r=0;r<5;r++){double t=now();for(int q=0;q<(n<4096?10:2);q++)vesta_msm(o2,pm,8*n,s,4*n,sc,L,n,c);t=(now()-t)/(n<4096?10:2);if(t<b)b=t;}
      if(b<bestc){bestc=b;bestw=c;} if(!ok)printf("  c=%llu WRONG\n",(unsigned long long)c); free(sc);}
    double br=1e18;for(int r=0;r<5;r++){double t=rs_vesta_msm_bench(o1,p,s,n,n<4096?10:2);if(t<br)br=t;}
    printf("n=%6zu  correct=%d  clever best c=%d %9.1f us | zakura %9.1f us | clever/zakura %.3f\n",n,okall,bestw,bestc/1e3,br/1e3,bestc/br);
    /* fixed bases: vesta_prepare once, then vesta_msm_fixed; Zakura's prepared path (a
       different precomputation, try_prepare_zero_check) where it has one */
    double bestf=1e18; int bestfw=0, okf=1;
    for(uint64_t c=9;c<=16;c++){ size_t T=vesta_fixed_table_len(n,c),L=vesta_fixed_scratch_len(n,c); uint64_t*tb=malloc(8*T),*sc=malloc(8*L);
      vesta_prepare(tb,T,pm,8*n,sc,L,n,c); memset(o2,0,64); vesta_msm_fixed(o2,tb,T,s,4*n,sc,L,n,c); okf&=!memcmp(o1,o2,64);
      double b=1e18; for(int r=0;r<5;r++){double t=now();for(int q=0;q<(n<4096?10:2);q++)vesta_msm_fixed(o2,tb,T,s,4*n,sc,L,n,c);t=(now()-t)/(n<4096?10:2);if(t<b)b=t;}
      if(b<bestf){bestf=b;bestfw=c;} free(tb); free(sc);}
    double bp=1e18;for(int r=0;r<5;r++){double t=rs_vesta_prepared_bench(o2,p,s,n,n<4096?10:2);if(t<bp)bp=t;}
    if(bp>0) printf("          fixed correct=%d  clever best c=%d %9.1f us | zakura prepared %9.1f us | ratio %.3f\n",okf,bestfw,bestf/1e3,bp/1e3,bestf/bp);
    else printf("          fixed correct=%d  clever best c=%d %9.1f us | zakura prepared: none\n",okf,bestfw,bestf/1e3);
  }
}
