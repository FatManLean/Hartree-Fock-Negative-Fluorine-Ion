# Checkpoints for H3 (F⁻, Hartree-Fock)

Automatic saves of work in progress, so nothing depends on one machine. **Work in progress, not a proof.**

- H1 and H2 are proved in Lean: see `src/` on the main branch of FatManLean/Hartree-Fock-Negative-Fluorine-Ion.
- H3 (energy of neutral F is at least -99.4592) is open.

## Resume here
1. `numerics/`: all scripts and logs. `onecert.py` is the current idea: one certificate for every hole.
2. Idea: gamma is a rank-9 projection, h a unit vector in Ran P with gamma h = 0, v the normalised 2p part of h, g = P - |v><v|.
   Then <v|gamma|v> <= |s part of h|^2 <= tr P_core (1-gamma), so a multiplier kappa moves weight from the core to v.
   The operator C stays spherical and does not depend on h, so no cover of the angles is needed.
3. RESULT (floating point, small grid): `onesearch.py` with a general density eta in D(rho_delta+eta)>=0 passes: lowest eigenvalue 0.037, cost 0.025 < 0.050 (`onesearch_kinetic.json`).
3a. Independent check (`test_reduction.py`, separate 3D spinor code): on 8000 random rank-9 projections, near and far from P, the lower bound
   never exceeds the energy (smallest gap 0.015), and both operator inequalities hold to rounding error.
3b. Finer grid A, same parameters: lowest eigenvalue 0.024, cost 0.026. Better parameters on the small grid: 0.062 and 0.038.
3c. Halogen screen (`anion_gap.py`, numerical HF, agrees with published values): gap E(neutral)-E(anion) = F 0.0501, Cl 0.0949, Br 0.0949, I 0.0950.
   Cl has the fewest electrons among the 0.095 group, so it is the best candidate. H1 holds for every N, so only R1/H2/H3 numbers change (N=18, Z=17).
3d. Same certificate for Cl (`gen_atom.py`, `atomsearch.py`, small grid): eigenvalue 0.056, cost 0.067 against 0.0948 allowed, search still improving.
4. Exact statement (S''): spherical C, density eta, mu, kappa, eps with
   - on Q+v: F_g - V_eta + mu + kappa|v><v| >= C, using J_v-K_v <= U=Y0+2/5 Y2 on Q, <v|F_P|v>=eps_2p, (J_v-K_v)v=0
   - on core+p' : -F_g + V_eta - mu - kappa P_core >= C
   - H = C_x+C_y-V' >= (1/2 eps)|Lambda_v><Lambda_v| for all unit v in 2p x spin, D(eta)/2 + eps < 1/20
   Point that needs care: dropping the PP-QQ exchange coupling also drops -lambda X(|v><v|,A_QQ). It is covered because the bound
   J_v-K_v <= U ignores +tr K_v A_QQ, and lambda <= 1.
5. Plan for the rigorous version: local lower bound W(r) for the one-body part (no exchange operator), one-body bound 1/|x-y| <= K_x+K_y off
   finitely many orbitals, then Lehmann-type bound: if H >= H_b, H_b has n eigenvalues below nu and U is an n-dim trial space on which H-nu < 0, then
   H - nu >= |(H-nu)U> G^-1 <(H-nu)U|, G=<U|(H-nu)|U>. Only n x n matrices are needed (n about 36 per symmetry class).
   Use Cartesian orbitals and reflection parity instead of spherical harmonics in Lean.
6. `lean/`: the separate parts of the H1 and H2 proofs before they were merged into single files.
7. `tools/run.sh` pushes and compiles on GitHub; `tools/checkpoint.sh` makes these saves.

## Formalising the reduction (Lean, files `lean/h3parts/Y_*.lean`)
Abstract version over a complex vector space V with forms S (inner product), h (one-body), W(a,b,c,d) = double integral of conj a b (x) conj c d (y)/|x-y|.
All kernels are signed sums of rank-ones: delta = sum |phi_i><phi_i| - sum |p_a><p_a| + |v><v|.
Hypotheses: D(rho+eta) >= 0; X(A,B) >= 0 for A,B >= 0; one-body inequalities (h1) on the complement of g, including +K_v on Q, and (h2) on g;
two-body inequality (S) for every signed family. Conclusion: E(phi) >= E(g_v) - D(eta)/2 - eps for every orthonormal family with |P|-1 members.
Key steps: unit h in span P orthogonal to all phi_i; v = normalised valence part; lambda <= core holes by Bessel; P delta P <= |v><v|, so the dropped
exchange coupling is at most tr K_v A_QQ.

**Done (Dec 24, 19:50 ET): the abstract reduction is proved in Lean** (`Y_A`-`Y_D`, theorem `HR.single`, standard axioms only).
Next: `Y_E` concrete version: V = H1 spinors (submodule of pairs function/weak gradient), forms S, h, W as integrals, Coulomb positivity
(D(rho+eta) >= 0 and X(A,B) >= 0), and the identity between `en` and `hfEnergy`. After that H3 needs only one thing: a certificate (`HR.Cert`).
Chlorine with exact sets of 15 shells (4,4,4,2,1): eigenvalue 0.042, cost 0.074 of 0.0948. With 11 shells (3,3,3,2,0) it fails so far (-0.008).

## NEW ROUTE (Dec 25): non-commutative Perron-Frobenius ("PF scheme"), files numerics pf1..pf4.py
Fact: V(x-y) positive definite => delta -> V.delta (Schur product) is completely positive.  For C_R G + G C_R - R(V.G)R >= R(V.S)R with G>=0
(one-body operator inequality on R) the form <Y,(C_L+C_R)Y> - <Y,V.Y> on operators R->R is >=0 and its coupling to M: v->R is bounded by
4 tr M Q^-1 M^t (V.G) with S=Q on v (Schwarz inequality for CP maps; Q may differ for every multipole k; shift of Kraus operators by constants
replaces V by V-phi_x-phi_y+d for k=0 and fixes C_{vR}=phi).  So NO two-particle analysis: only one-body operator inequalities + a small finite block on v.
v = 3s,3p + a few virtual shells.  Result Cl, v=(3s,3p,+1s,1p,1d), small grid (pf4_v111.json): lowest eigenvalue 0.058, cost 0.045 of allowed 0.102 (theta=0.23).
theta = multiplier for "adding an electron does not lower the energy" (E(gamma)-theta <h|F_gamma|h>), allowed = 0.0948+0.0328 theta.
Proof of PF in finite dimension: the minimiser delta of the quotient can be replaced by |delta| (CP map), then pair the eigen-equation with G.

## Decision (Dec 24, 22:50 ET): go with the PF scheme
- Realistic basis (lmax 4, 13 radial functions per l, exponents .15-60), Cl, v = 3s,3p + 1s,1p,1d: eigenvalue 0.050, cost 0.051 of 0.101 (numerics/wide/pf4_w.json). Basis-robust.
- The purely local version "S3" (s3*.py, cma3.py) fails so far on realistic bases; dropped for now.
- If Cl is used: H1 is generic and is reused, but H2 must be redone for Cl- (N=18, Z=17) and a new reduction R2 is needed. F keeps R1/H2: test running (wide/pf4F.py).
- Lean next: Y_H = non-commutative Perron-Frobenius lemma (only POSITIVITY of the map is needed for q>=0: replace the minimiser rho by |rho|).

## CORRECTION (Dec 24, 23:10 ET)
- `Y_H.lean` (theorem HR.pf, Perron-Frobenius/Barta criterion in finite dimension) is PROVED, standard axioms, run 51721063045.
- The coupling bound "4 tr M Q^-1 M^t (V.G)" used in pf1..pf4 is FALSE in general (needs <Z,TZ> <= tr W1 T W2, wrong; 39/300 random failures).
  Numbers at those parameters are still fine with the exact elimination: Cl lowest eigenvalue 0.0505, cost 0.051 of 0.101 (wide/check_exact.py).
- FIX being tested (scaling trick), v=P all occupied, r=Q:  for zeta=[0,M*;M,Y] (zero PP corner) use Kraus operators
  A_rr=f_rr/eps, A_rv=eps f_rv, A_vv=(2-eps^2) eps f_vv.  Then X(zeta) <= X'(zeta) (YY gets 1/eps^2, MY exactly 1, MM direct 2-eps^2 >= 1+(1-eps^2)*exchange),
  and the corner N couples only with eps^2, so HR.pf applies to the whole v+r space with C' = C - Lambda.  Result: q(zeta) >= 2 tr Lambda zeta^2.
  PP corner alpha is then a small finite matrix, coupling alpha-M is finite rank, alpha-QQ is dropped by sign.

## Result (Dec 24, 23:20 ET): the scaling trick FAILS numerically
- scal2.py, two CMA runs: best lowest eigenvalue -0.133 (needs > 0).  Reason: any argument that only uses "Phi maps positive to positive" sees the
  PP-QQ coupling in the L=0 sector, and full V there gives -0.095.  So HR.pf can only be used for the QQ (RR) block: q_RR >= 2 tr Lam Y^2.
- Valid ways left for the M-Y coupling: (a) direct quadratic elimination with weights Lam_a+Lam_b (needs two-electron matrices of ~100 x 800 per sector),
  (b) exact finite two-electron matrices with energy cutoff Ec=3..5 (zscheme3.py, zs4.py; 50-110 dims per L sector after exchange symmetry, loss 0.005-0.02),
  both still need the infinite-dimensional complement bound.  (c) local version S3 (fails so far on realistic bases).

## NEW VALID IDEA (Dec 24, 23:50 ET): "D-scheme" (numerics/dsch.py)
Pick alpha(r) with alpha(|x|)+alpha(|y|) <= 1/(|x|+|y|) <= 1/|x-y| for all x,y.  dV = 1/|x-y| - alpha(x)-alpha(y) >= 0 POINTWISE.
v=P (all occupied), zeta = M+Y (M: PQ, Y: QQ).  Set C_PQ := alpha_PQ (C_PQ is free).  Then the M-Y coupling is only -dV and
-dV(M+Y) >= -(1+s) dV(M) - (1+1/s) dV(Y)  (pointwise Cauchy-Schwarz, s>0).  So M and Y decouple:
  Y:  (C+alpha/s)_L+(C+alpha/s)_R - (1+1/s) V >= 0 on QQ : provable by HR.pf (one-body!)
  M:  C_P+C_Q - V - s dV  one-particle problem ;  PP finite, coupled to M only (PP-QQ dropped by sign).
Simple alpha: A=1/(4 rho), alpha=A for r<=rho, 1/(r+rho)-A for r>=rho.

## D-scheme with constant s: DEAD (Dec 25, 00:15 ET)
Y needs (1+1/s)V with s~.3, i.e. coupling 4x: a bound pair costs -(1+1/s)^2/4, not visible with l<=3.  Always check pair inequalities with large l.
Next: "E-scheme": PF on QQ at strength 1:  (C-Lam)+(C-Lam) >= V on QQ  =>  q_QQ(Y) >= 2 tr Lam Y^2 ; eliminate Y with the diagonal weights Lam_a+Lam_b
(quadratic in M, valid), F = PP + P x virt + virt x virt exact, M = P x R exact one-body.

## E-SCHEME PASSES (Dec 25, 00:30 ET)  numerics wide/esch.py, esch_v111.pkl
Cl: v111 l<=3: eigenvalue 0.060, cost 0.043 of 0.103; v221 l<=4: 0.050, 0.054 of 0.104. All steps valid:
 1. QQ block: (C-Lam)_L+(C-Lam)_R - V >= pf on QQ from HR.pf (one-body criterion, needs G on Q) => q_QQ(Y) >= sum (Lam_a+Lam_b+pf)|Y_ab|^2
 2. exact: PP, PQ, virt x virt.  Y = QQ minus virt^2 eliminated with these diagonal weights (weights as small as 0.04 are enough: the coupling is weak)
 3. PP-QQ coupling dropped by sign; linear terms as before.
- F passes too (eschF.py, eschF_v332.pkl): eigenvalue 0.025, cost 0.027 of 0.050, theta=0.  DECISION: use F (H1,H2,R1 unchanged). Cl is the backup.
- Plan for rigor: Y eliminated with 1/(Lam_a+Lam_b) <= 1/(lam_min+Lam_b) => local potential N_ij(x)=2 sum_b (phi_ib-b_ib)(phi_jb-b_jb)/(lam0+Lam_b) on M.
  M-operator calM >= nu crude; costs via trial functions W: sup <= 2<L,W>-calM(W)+|L-calM W|^2/nu.

## Formal plan for the E-scheme (Dec 25, 00:55 ET)
The crude reduced version (rsch.py: weight only on the partner of p, no virt) FAILS (F -0.039, Cl -0.03).  Keep: PP, PQ, virt^2 exact, weights Lam_a+Lam_b.
Slack: F 0.023 (theta=0), Cl 0.060 (theta .24).
One-body space Q = B (finite, STO, ~5 radial per l, l<=4) + w (complement).
 (Z1) SOS bound:  1/|x-y| <= t/2 p_x^2 + t/2 p_y^2 + Vhat,  Vhat = (1-f)/s - f'/2 + f^2/(4t), f=exp(-beta s): positive definite kernel, bounded.
 (Z2) C_Q-Lam-t/2 p^2 >= Ct_B + c_w(r) on w : one-body, per l; needs partial waves or an equivalent.
 (Z3) HR.pf on E = finite space containing B, G = G_fin + eps (1_E - B): works exactly because 1_E-B commutes; needs c_w >= Vhat(r,r)/2 + ...
 (Z4) finite matrices on P x B, PP, virt^2 (parity sectors, ~60 dims) and the weights sum over B x B.
 (Z5) w-couplings, linear terms, energy of the reference, final assembly with HR.lower.
- (00:45 ET) `Z_A.lean` PROVED (HR.field): for f in H1, C1 bounded field A, weight a: int (div A/2 - |A|^2/(2a))|f|^2 <= 1/2 int a|grad f|^2.  run 51733815902.

## State at 01:00 ET, Dec 25
- E-scheme with all l up to 8 (lconv.py): Cl QQ lowest 0.158 (0.168 at l<=4), pf -0.139 (-0.112); F 0.083, -0.534.  Margins survive for Cl; weights shift by about 0.03.
- Searches running in background: esch.py v221 (Cl, best 0.0508), eschF.py v332 (F, best 0.0266).
- BIGGEST OPEN DESIGN POINT: the one-body inequality on the infinite complement, accurate to about 0.03 on low states, with integrals that stay rational.
  Candidate A: inertia lemma  D >= D B (B D B)^-1 B D  when D has at most dim B negative directions (crude count per l) and B D B < 0.
  Candidate B: radial finite elements: int u'^2 = int (I_h u)'^2 + int ((u - I_h u)')^2 exactly in 1D, bubbles have energy >= pi^2/(2 h^2) everywhere (also far out),
  so near/far needs no special treatment; P-orbitals as piecewise polynomials; logs of node ratios need rational enclosures.
  2p channel: write M=(m_1s, m_2s, vector field v); direct potential of 2p is diagonal in radial/tangential parts of v, kinetic coupling
  int|grad v|^2 = int b'^2+c'^2+((L(L+1)+2) b^2 + L(L+1) c^2 - 4 sqrt(L(L+1)) b c)/r^2 for v = b Y rhat + c grad Y/sqrt(L(L+1)).
- Needed in every design: angular decomposition on the sphere (polynomials dense + Casimir L p = n(n+1)p - r^2 Lap p, Bessel for (L_1 p, L_2 p, L_3 p)).

## State at 02:15 ET, Dec 25: what the rigorous version of the E-scheme still lacks
- Virtual pairs are NOT needed: E-scheme with virt=0 and weights Lam=f*C+const passes (e0_Cl_v0.pkl 0.054, e0_F_v0.pkl 0.024, l<=4, 9 radial functions per l).
- Ways to bound the elimination of Y (QQ block) that would make the infinite part explicit, all tested in floating point:
  constant weight on QQ: fails badly (cw.py).  Weight = local function of r: Cl -0.036, F -0.025 (lw.py).
  One-sided weight, hermiticity of Y dropped: Cl 0.022 (av.py px=1); also dropping the projection of x: -0.077 (av.py px=0, avv.py).
  Exact on B x B, one-sided operator weight on the rest (bv.py): needs >= 6 radial functions per l; 0.032 in the 9-function basis,
  but only 0.017-0.020 after re-tuning in larger bases (12 per l, or l<=5).  Constant weight outside B (cv.py): fails badly (core region).
  => NO version with explicit error bounds has a demonstrated margin yet.  The tail needs weights that grow with the kinetic energy.
- Alkali anions (uhf_alkali.py): Li-, Na-, K- do not bind in spherical UHF, the opposite-spin electron has no bound state in the static field.
- Useful idea for one-particle parts: dynamic programming in r (Riccati matrices on a grid), orthogonality constraints as running integrals,
  exchange attraction as an auxiliary potential channel: -D(f,f) = min over phi of (1/4pi) int |grad phi|^2 - 2 int f phi.  No finite basis needed there.

## BREAKTHROUGH (Dec 25, about 6:15 AM ET): FINITE-RANK BOUND, no tail at all  (numerics wide/frb.py, frt.py)
Identity: 1/|x-y| = K_x + K_y - L*L,  K = 1/2 p a p + 1/(8a),  L_x f = sqrt(a/2)(grad f + n f/(2a)).
Hence for any finite space B:  K+K-V >= S on B x B and 0 on the complement, S = (B H'^-1 B)^-1 (Schur complement), i.e.
   V <= K_x + K_y - sum G^-1_ij |h_i><h_j|,  h_i in B x B, G_ij = Gram matrix of fields chi_i with L* chi_i = h_i (dual / Bazley-Fox).
Then all infinite-dimensional work is ONE-BODY:  C - K >= Chat_B + 0 on P+Q.  The rest is finite matrices on (P+B)^2.
Tests: Cl, B=(8,8,7,6,5) functions for l=0..4 inside 14..18 functions per l: score 0.053.  F same: 0.026.  No loss against the exact values.
Dual with rational integrals: K_eps with (1+eps)V <= K+K, so K+K-V >= L*L + eps V.  h = L*L g + r, cost <g,(K+K-(1+eps)V)g> + (1/eps) int int s r^2,
kernels 1/s, 1, s only.  a = A(1-exp(-k r)), b = (1+eps)^2/(8A) (1+1/(k r)) >= (1+eps)^2/(8a): everything stays in the STO algebra.

## CAREFUL (Dec 25, morning): missing condition in frb.py
On B x w the one-body term Chat_B x 1 must also be >= 0, i.e. Chat_B >= 0 (frb.py only tested D_ww >= 0).  Local K_a gives min(C-K_a) on Q = -0.11 (F), -0.39 (Cl).
Being tested: K = K_a - kappa_B (finite rank lowering), then K+K-V must stay positive on the complement of B x B.  frmin results (0.034 with B=(4,4,3,2)) are NOT yet valid.

## Corrected design (Dec 25, morning)
- With the condition Chat_B>=0 included (frk.py): B=(8,8,7,6,5) still gives F 0.029, Cl 0.061 (valid).  Small B results (frmin) are INVALID.
- Key facts: V = (K_x - L_x*L_x) + (K_y - L_y*L_y), with K_x - V/2 >= 0 for every FIXED y.  For hermitian Psi the two halves are equal.
- Sharp finite-rank bound S follows from CRUDE positivity (modulo finite rank on (P+B)^2) + explicit dual functions g (residual paid by eps V, kernels 1/s,1,s).
- Numerics (unif.py): C_Q - (1/2)/|x-y| >= 0.02..0.06 on Q for EVERY point y (F and Cl).  P part: negative (-0.2) only for y inside the atom,
  to be paid by a reserved local function nu(r) on Q (Step 2: C2_Q + omega P >= nu(r)).
- Being tested: is there a purely local K = 1/2 p a p + b(r) with K - V_y/2 >= 0 for all y and K <= C_Q?  (convex problem in (a,b))
- A single local K for all y does NOT exist for F: best t = -0.031 (locLP.py, cutting planes, converged).  Next: K may depend on |y|
  (SOS with a(x,|y|) is allowed because each half is a one-particle form for fixed y); test t*(y) for each y separately.

## SIMPLIFICATION (Dec 25, morning): no big matrices at all
Let H = C+C-V on Psi = M+M*+Y (no PP part).  If H_eps >= 0 is known CRUDELY, then min over Psi of H(Psi)+2<l,Psi> >= -(dual bound), and the sources l are only
the A-M coupling functions and the linear terms: about 2-6 per sector.  So the sharp part needs only trial functions g_j (sums of products) and tiny Gram matrices,
kernels 1/s, 1, s.  Crude part: (i) H_eps + omega P x P >= 0:
   for every y:  C - (1+s) Q nu Q - (1+eps)/2 V_y + nu(y) P >= 0 on P+Q   (one particle, x),   and  Q nu Q(1+s) + omega P >= nu(r).
F: with K depending on |y| (local SOS) t*(y) >= 0.010 for all y on Q (locLPy.py).  Cl fails there at y=0.9 => use F.
- step1.py: condition (i) holds for F: t* = 0.0079 (s=.1, eps=.01), 0.0224 with mu shifted by +0.02.  Cl: -0.085, fails.  DECISION: F.
- Remaining numerics before Lean: N1 joint choice of C (E1 margin >= .015, final slack >= .02); N2 E1 via spherical K^y (field A = (1+eps)/2 n + beta(r) xhat)
  and a radial matrix-Riccati certificate; N3 size of trial functions g for the few sources, cost  <g,H_eps g> + int int r^2/(eps/s+2t).

## CRUDE HALF NEARLY SHARP (Dec 25, about 6:40 AM ET)  numerics wide/step1r.py
For hermitian Psi, <Psi,(rho(y)-rho(x))Psi> = 0 for any function rho.  Adding it to (i):
   for every y:  C - (1+s) Q nu Q - rho(x) + rho(y) + nu(y) P - (1+eps)/2 V_y - tau T_Q >= t     (one particle in x)
F, mu shift 0: t* = 0.0356 (eps .02, tau 0), 0.0235 (tau .03), 0.0153 (eps .1).  True value (lowest eig of C+C-V on no-PP) / 2 = 0.039.
SHARP HALF (n3.py, bookkeeping corrected): reserve W = eps V + 2t + tau (T_Q + T_Q); cost(l) = <g,(H-W)g> + <r,W^-1 r>, r = l-(H-W)g.
With products of (8,8,7,6,5) functions, eps .02, t .005, tau .04: lowest eigenvalue 0.022 against exact 0.032.
EARLIER n3 numbers without that correction are INVALID.
- COMBINED (final1.py): allowed 0.05, cost 0.030, all other eigenvalues >= 0.02 with eps .02, t .015, tau .03, products of (8,8,7,6,5).  Final slack about 0.02.
- Plan for proving E1: spherical K^y = 1/2 p a p + b with field A = alpha(r)(1+eps)/2 n + beta(r) xhat, i.e.
  b(r) >= sup_angle (1+eps)(1-alpha)/(2s) + [alpha^2(1+eps)^2/4 + alpha(1+eps)beta c + beta^2]/(2a) - (1+eps)alpha' c/4 - (beta'+2beta/r)/2, c = n.xhat = (r^2+s^2-y^2)/(2 r s).
  Then one radial inequality per l (exchange attraction via auxiliary potentials phi, orthogonality via running integrals), certified by a
  piecewise polynomial matrix S(r):  d/dr(X^T S X) completes the square, pointwise LMI checked with Bernstein coefficients.

## Lean plan for E1 (angular reduction), Dec 25, 6:50 AM ET
 B1 density in H1 of (radial cutoff) x (polynomial): C1-approximation of f in Cc-infinity by polynomials: approximate d1 d2 d3 f uniformly, integrate three times.
 B2 harmonic decomposition of polynomials by induction on the degree with L^2 p = n(n+1)p - r^2 Lap p;  orthogonality from int w(r) L_i F = 0.
 B3 exchange: D_k(g,g) = 2 int int_{s<r} s^(k+2) g(s) r^(1-k) g(r): a running integral t' = s^(k+2) g and a first-order coupling, NO auxiliary potential needed.
 B4 one-dimensional LMI lemma: state X = (u, running integrals), piecewise polynomial S(r), d/dr (X^T S X).
 B6 pointwise SOS for K^y.   B7 integrate E1 over y.   B8 dual bound for the sources.

## Dec 25, 7:35 AM ET
- FREE KINETIC RESERVE: W = theta*(K_a+K_a-(1+eps)V) + eps V + 2t.  theta=.15..2, a=.8(1-exp(-.5r)), eps=.02, t=.01, products (8,8,7,6,5):
  final score .020-.024 (exact .0295, allowed .05), H0 >= .011-.020 (thw.py).  High-l tail is negligible (cusp.py).
- Spherical K^y (one local potential for all l) loses ~.028 in E1: joint optimum about .008 (tau 0).  With coefficients depending on the class of l (0,1,2+): ~.01 at fixed nu,rho.
- NEW: E1gen: replace P by Pi = P + B (few low functions b):  C - (1+s)Q_B nu Q_B - rho(x) + rho(y) + nu(y) Pi - (1+eps)/2 V_y >= reserve.
  Then the block Pi x Pi is an exact finite block and only Psi' = delta - Pi delta Pi needs the crude bound.  Test: e1gen.py.
- (7:55 AM ET) E1gen with SPHERICAL K^y and exact block Pi = P + (3,3,2,1): t* = +0.0058 at theta .15 on 9 values of y (e1g_b.pkl).  Non-spherical optimum 0.045.
  => the crude half reduces to radial inequalities per l (for finitely many cells of |y|) + one pointwise inequality.
- Lean started: Z_B.lean = fibre lemma (one-particle inequality for every y  =>  two-particle inequality).
- (8:10 AM ET) `Z_B.lean` PROVED: HR.fibre (run 51783689822).  Weighted one-particle inequality for every point y => two-particle inequality for every kernel sum z_k b_k(x) conj a_k(y).
- Preference: block Pi with s and p functions only (pp block = 3x3 matrices: trace, antisymmetric, symmetric traceless).  Testing e1gen --nB (3,3,0,0,0), (4,4,0,0,0).
- (8:20 AM ET) E1gen spherical with Pi = P + 4 s + 4 p functions (no d,f): t* = +0.0206 at theta .15 (e1g_44.pkl);  3 s + 3 p: 0.0074.  USE (4,4,0,0,0).
- The H2 files (h2parts W_A..W_G) already contain an exact engine for int int ev A(|x|) ev B(|y|) |x-y|^(2m-1), m<=2 (kernels 1/s, s, s^3) on Slater-type lists.
- Next: replace the family K^y by two operators: near (|y|<=R0): K_a with b = c^2/(2a), c=(1+eps)(1-theta)/2 (exact square), far (|y|>=R0).
- !!! (9:20 AM ET) INVALID: e1gen/e1two results with coarse y-grids (0.0058, 0.0074, 0.0206, 0.016): rho,nu oscillate between the sampled y.
  Rule: the knots of rho,nu must be exactly the sampled y values (plus 0 and infinity).  step1r.py (28 values of y, 16 knots, all covered) stays valid: 0.0356.
- (9:55 AM ET) Valid again (lcls2.py, rho,nu from the valid 'full' solution e1f_44.pkl, Pi = P + 4s + 4p, theta .15): with K^y local but with coefficients depending on the
  class of l (l=0, l=1, l>=2) the margin is t = 0.024..0.036 at every tested y in .1..9.  One class only: fails for y < 2, passes for y >= 2.2 (.004..0.03).
- (10:15 AM ET) Explicit candidate for the class-dependent bound (f = f_low (l<=1) + f_2 (l>=2), c=(1+eps)(1-theta)/2):
  c V|f|^2 <= c V f_low^2 + c eta (V-m) f_low^2 + c V f_2^2 + (c/eta)(V-m) f_2^2,  m = 1/(r+|y|) (allowed: f_low and f_2 are orthogonal on spheres, V-m >= 0).
  f_low parts: exact angular averages, no kinetic energy needed.  f_2 part: square identity.  Cells of |y| with ratio about 1.2..1.5 (lcls3.py).
- (11:05 AM ET) One local bound for all l cannot work for |y| < 2 (blocked by the low s,p functions), works for |y| >= 2.2.  Splitting only l<=1 / l>=2 with Cauchy-Schwarz fails (-0.3).
  Being tested: exact coupled channels l<=L (multipoles of 1/|x-y|) + tail l>L with square identity, for |y| < 2.2 (chan.py).
- (11:30 AM ET) NEW SPLIT for E1: f = beta + w (beta in Pi, w orthogonal).  2 c V beta w <= c V (eta(r) beta^2 + w^2/eta(r)), eta(r) small inside, large outside.
  Then E1 <= (a) finite matrix function of y on Pi (smooth potentials) + (b) spherical local problem on w with c(1+1/eta(r)) V_y (square identity).  Test: split.py

## PLAN for E1 (11:55 AM ET, Dec 25): coupled radial channels
- Pi = P only (no B).  C^2 := nu(r) (local, no projection), C^1 = C - nu(x);  C := local + finite rank on P (choose C_PQ so that C = h_loc + sum Gamma_ij |p_i><p_j|).
- For fixed y: channels l=0..4 for every m with the exact multipoles r<^k/r>^(k+1); constraints/finite rank only in m=0 (1s,2s,2p) and m=1 (2p).
- Tail l>=5: positive block e_t(r) by the square identity; coupling estimated in L2 of the sphere: c^2 N_L(r)^2 / e_t(r), N_L^2 = sum_{k>L-l} q^(2k)/((2k+1) r>^2) (log singularity at r=y,
  integrable: use Z' u^2 = (Z u^2)' - 2 Z u u').  Size about c^2/L^3 = .003.
- LMI is linear in (S, V): S linear in y between nodes y_i, node ratio about 1.2 (about 25 nodes); y >= 10 by one local bound.
- Exchange: one separate step E0: C <= allowed operator (few LMIs with running integrals for the exchange).
- (12:10 PM ET) EXCHANGE IS FREE for F: on Q the exchange operator K_P can be replaced by ONE local function W_x(r) for all l (K_P <= W_x as operators, no finite rank);
  the lowest eigenvalues of C on Q do not change (exch.py).  So C = 1/2 p^2 + U(r) + finite rank on P.  No exchange anywhere else.
- (12:40 PM ET) nf.py: new formulation for F.  C_QQ = 1/2p^2+U(r) local (exchange -> W_x), C_{2p,Q} = m0 = Q(F_P - V_eta)2p (then no kx term), C_{1s,Q} = local or 0,
  C_{2s,Q} = Q phi 2s.  Exact final slack .025-.026 before re-optimising (allowed .05).
- (1:15 PM ET) e1n.py: E1 with the new C (no free cross terms), nu projected: t = .024 (theta 0), .0046 (theta .15) before re-optimising; nu not projected fails.
  Joint optimisation running: opt_nf.py (optnf_a1.pkl, optnf_a2.pkl), objective = final slack with the dual bound using the E1 margin as reserve.
- Lean plan for E1, axis e3: class D = chi(|x|) q(x); with zeta = x1+i x2: q = sum_m zeta^m p_m(r^2, z), so for fixed m functions of (r, t=z/r):
  (1-t^2)^(m/2) * polynomial in t.  S p = -(1-t^2)p'' + 2(m+1) t p' + m(m+1) p,  S t^n = (n+m)(n+m+1) t^n - n(n-1) t^(n-2)  (triangular => tail eigenvalue bound).
- (Dec 25, before 9 AM ET) The dual loss shrinks with the product basis: with (9,9,8,6,5) it is about .005 even at t = .004 (chk.py).  New joint optimisation: opt_nf2.py -> optnf_b1.pkl, optnf_b3.pkl.
- Lean next: Z_C.lean = density of polynomials in H1 of a ball (convolution with the polynomial kernel (1-|x|^2)^n, derivative commutes).
- (Dec 25, 9:10 AM ET, measured) User sent arXiv 2612.12980 (Lieb-Oxford constant < 1.4508, Lean archive scatterer/lieb-oxford-lean-archive, Lean/Mathlib 4.36, Apache 2). Checked: useless for H3, bound on F indirect energy -18.1 vs true about -10, allowed error .05.
- (Dec 25, 10:00 AM ET) LEAN: Z_C.lean PROVED (HR.poly_approx: C1 approximation by polynomials on a ball), Z_D.lean PROVED (HR.polar, sphere moments sI, sI_up, sI_rot, sI_zero), run 51799615622.
- Tail l>L in E1 (chan4/chan5.py): Cauchy-Schwarz with eta fails; coupling with angular energy weight (Tw, delta .4-.7) loses .005-.01 (L=4), .01 (L=3), .02 (L=2); margin of E1 with Pi=P is only .003.
- FIX: Pi = P + B with FEW compact functions raises the E1 margin at theta .17 from .003 to .025 (1s+1p, exponent 1.0) and .041 (2s+2p, exponents .6 and 4) (e1c.py).
- Exact elimination of the block Pi x Pi (pi2.py) makes the sharp half worse (sources H beta are singular); testing a FINITE penalty on Pi x Pi instead (pi5.py): G = D_zz + D_zm (Pen^-1 - D_mm)^-1 D_mz.
- (Dec 25, 10:40 AM ET) DESIGN CHANGE: theta=0.  Product trial functions need the kinetic reserve theta=.17, which eats the E1 margin (.0026).  With theta=0, eps=.01 E1 margin is .0285.
  So use trial functions with cusp factor: g = sum of products x (1, s) in Hylleraas coordinates (r1,r2,s), cost = <g,H0 g> + int int r^2/(eps/s+2t), H0 = H-eps V-2t, r = l-H0 g (r free in PxP).
  Penalty/finite-rank enlargement of P (Pi) is worse (pi5.py).  General antisymmetric tau(|x|,|y|) gains only .006 (e1t.py).
  Joint choice of C: opt_nf4.py (exact slack, E1 margin >= T0 at theta 0) -> optnf_c1.pkl, optnf_c2.pkl.
- (Dec 25, 11:10 AM ET) CRUDE HALF WITH ALL ANGULAR LOSSES: e1L.py, theta 0, c=.505, C from snap_c2.pkl: L=4 for y<1.5, L=6 for y>=1.5, tail coupling paid with delta=.45 (.3 for y>5) of the
  angular energy: t = +0.0221.  Tail l>L positive by the radial local bound at every y.  Exact final slack for the same C: .023.
- (Dec 25, 11:55 AM ET) Z_E.lean, Z_F.lean PROVED (HR.Lam_top, HR.byparts, HR.gap_poly, HR.gap_low): spectral gap of the angular Laplacian on the sphere for polynomials.
- Hylleraas trial functions (hy*.py) converge too slowly (374 functions: sector-0 slack .0087 against exact .033); products need a kinetic reserve that eats E1.
- *** NEW IDEA (kq.py): NO two-particle trial functions.  Psi = M + Y, M = sum p_i x m_i + h.c. (m_i in Q), Y in QxQ.  For Y use the fixed-y inequality on Q ONLY, WITH SOURCES:
  for every y:  <u,(C_Q - V_y/2 - rho(x) + rho(y))u> - 2 Re sum_i w_i <u, p_i V_y> + w* K(y) w >= 0  (u in Q, w in C^5)
  => H(Psi) >= H(M) - 2 int m(y)* K(y) m(y) dy : only a radial one-particle problem for (m_i) is left (exactly solvable by 1D certificates).
- *** (Dec 25, 12:20 PM ET) THE NEW SCHEME WORKS NUMERICALLY (kq2.py, kq2o.py): whole final slack +.0200 (exact .0246) with NO two-particle trial functions, C from snap_c1.pkl,
  antisymmetric multiplier tau(|x|,|y|) optimised by L-BFGS (concave problem).  Even rho = 1.5 exp(-r) gives +.0079.  No nu, no P-block in E1.
- (12:30 PM ET) With E1-on-Q margin reserved t0: slack .0216 (t0 .01), .0200 (t0 .02), .0164 (t0 .03) for optnf_c1.pkl (kq2t.py).  So both parts have about .02 to spare.
- !!! (12:50 PM ET) CORRECTION: the +.02 of kq2.py was WRONG (coupling C_PQ between M and Y missing in the source: S_i = V_y p_i - c_i).  With it: sector 0 = -.03 for snap_c1.
  c_2s, c_1s are free (no constraint in Cert couples core to Q), c_2p = Q(F_P - V_eta)2p must vanish => choose P = eigenfunctions of F_P - V_eta (kq3.py), allowed = EP - eps + 99.4592.
- RULE (Dec 25, 10:20 AM ET measured; the "12:xx PM" stamps above are guesses, real time was about 10:00-10:20 AM): report a margin to the user ONLY after (1) Lean verified it or (2) an independent second calculation agrees.
  Required check for the new scheme: K_hat - G_QQ(exact) >= 0 in every sector (kqx.py).  A violation means a missing term.
- (Dec 25, ~10:45 AM ET) ds.py: independent direct evaluation agrees with the K-tensor code (b=1: -1.0144 vs -1.0140).  New freedom: the c_i part of the source may be put on the other side
  (weights b_i): G = -(1-b_i) c_i(y) m_i(x).  b=(0,0) better.  Joint optimisation: ns3.py (18 parameters) -> ns3_*.pkl.
- (Dec 25, ~11:05 AM ET) NEW GAIN: C may depend on v (Cert.C : V -> SF V, trivial change).  On the 2p shell use C_v = const + (J_v - K_v) + s|v><v| instead of the smallest eigenvalue F0-.2F2.
  J_v-K_v on v^perp: 3P: F0-.2F2, 1D: F0+.04F2, 1S: F0+.4F2; trace excess .6F2.  With Delta_v >= 0: Tr(Delta A^2) >= gain*|A_trace|^2 - kappa2*|A'|^2,
  gain = TrDelta/6*(2t-t^2) - t^2|Delta'|^2/(6 kappa2) ~ .043 (single count) for kappa2=.1, delta_v=.3F2.  This raises the critical (0,+) direction.  In ds.py: gA, k2, dv.
- (Dec 25, 11:25 AM ET) Z_G.lean PROVED (HR.gap: spectral gap on the sphere for all C1 compactly supported functions; HR.grad_split), run 51810522441.
- ds.py/ns4.py with b=(0,0), v-dependent C on 2p: value +.0048 with t0=.01 (NOT yet enough: angular tail loss .016 not included).  Adding the same gain for M (index shift) and .38*Y2 potential gain for M in sector 0.
- (11:40 AM ET) ds.py with gains (k2=.05, x=.2, M gains): t0=.01 -> raw .0217; t0=.025 -> raw .0135 (UNVERIFIED).  Next: fullcheck.py = brute-force minimisation of the real h3 functional
  in a small basis for explicit v (p_z up, p_+ up, entangled), compared with the bound of ds.py in the same basis; plus direct test of h1, h2 for the v-dependent C.
- (Dec 25, 11:55 AM ET) INDEPENDENT CHECK DONE (fullcheck.py, small basis (3,3,2,1,1)): brute-force minimum of the true h3 functional for v = p_z up, p_+ up, mixed: -.0041,-.0028,-.0029; bound of ds.py in the same
  basis -.0054 => consistent lower bound.  h1 ok (-9e-5 = LP tolerance of W_x).  h2 violated by .0085: C_{1s,2s} was overwritten by phi (pf3.C) -> must be -O_v(1s,2s).  FIXED in ns4/ds via build().
- Next: include the angular tail l>4 (matrix TT: T -= TT/4, S += TT_qp/2, K += TT_pp) in ds.py.
- (Dec 25, 11:17 AM ET measured) FULL SCHEME WITH ANGULAR TAIL: tl.py lm=6, t0=.004, tM=.002: raw +.0176, all sectors positive (tl_6.pkl; C from ns4_a.pkl, k2=.05, x=.2).  L=4 everywhere: not feasible.
  CHECK running (lmchk.py): same multiplier with lm=8 and NO tail estimate must give a value >= the lm=6 one.
- (11:27 AM ET) CHECK PASSED (lmchk.py): lm=8 exact channels without tail estimate >= lm=6 + tail estimate at every y (after using the same W_x).  Value .0169 (lm6+tail, t0 .004, tM .002), .0201 (lm8).
- Y_D/Y_G changed: Cert.C : V -> SF V (operator may depend on the hole v).
- Still to check numerically: denser radial basis, denser y nodes, positivity of the block l>6, sectors L>=3 of M.
- (11:40 AM ET) DENSE CHECK FAILED for y >= 5: with a finer radial basis min T_y drops to -.02..-.03 there (cusp at large y was not resolved).  NOT reported as margin to the user.  Core/mid region (y<4) is converged.
  Asymptotically T_y -> mu - 1/8 = .037.  Now: fe.py = finite elements adapted to y, re-optimise tau at large y.
- *** (Dec 25, 11:50 AM ET) feloc.py: for |y| >= 4 the PURELY RADIAL bound (field al(r) n/2, kinetic weight a(r)) with tau = 0 gives T_y >= .013..035 on Q for all l (finite elements, converged).
  Idea: complete the square so that the source is absorbed: -V|u|^2/2 - 2 V Re(u wp) = -V|u+2wp|^2/2 + 2V|wp|^2 and bound V|u+2wp|^2/2 by the radial form K: then only l=0,1 carry sources and
  no angular levels up to 6 are needed.  Testing whether the radial bound also works for |y| < 4 with the multiplier tau.
- (Dec 25, ~12:30 PM ET) feloc2/rs/rnt: purely radial field al(r) n/2 alone has margin ~0 (interior point optimum +.0005): NOT enough.  RICHER CLASS (rich.py, richfe.py) works in finite elements:
  V_y/2 <= 1/2 p ar(r) p + as(r) l(l+1)/2r^2 + W(r) with field F: F_r = al n_r/4 + de(r) cos + ga(r), F_th = al n_th/4 + be(r) sin,
  W >= max_theta [(1-al)/(2d) - al' n_r/4 - (de'+2de/r)cos - (ga'+2ga/r) - 2 be cos/r + 2F_r^2/ar + 2F_th^2/as].  Recovers most of the exact margin (.046 of .055 at y=.86).
- sc.py = independent finite-element code of the whole scheme (exact coupled or scalar): with tau = tl_6 tau damped to 0 between |x|=11 and 22: raw +.0181 (tM .002, t0 0), all sectors > 0, min T_y > 0 at all y.
  => second calculation agrees with tl.py (.0176..0.0201).  Still open: density of the M-basis.  sc2.py: scalar version for this tau.
- *** (Dec 25, ~2:00 PM ET) KEY FIX: the shift mu was too small.  muu.py: v[6] += .02 raises min T_y by .02 at EVERY y and the exact value goes UP (.0173 -> .0194, t0=tM=.002).  This makes the SCALAR scheme viable.
  (Loss of the scalar scheme: K>=V/2 must hold on all L2, not only on Q (qq1.py): about .015-.03 for y in 2.5..6.)  Separable bound V<=K_x+K_y (kk1/kk2.py): NOT feasible (T<0).
  Files: sc.py/sc2.py (FE scalar scheme), sj.py/sj2.py (joint Newton), rich2.py (angular order J), pery.py (per-y Levenberg-Newton with cost), ex1.py (exact M-state -> per-y scalar fields).
- (Dec 25, ~2:20 PM ET) scalar scheme with mu+.022 (base.pkl), J=2 fields: per-y costs only +25% over exact; joint Newton sj2.py (env JJ=2) runs: sj2_d.pkl -> sj2_e.pkl (elastic shift s -> 0).  Once s=0: value printed is the final slack of the scalar scheme (needs second check).
- *** (Dec 25, ~3:00 PM ET) NEW SHORT ROUTE "FULL FIBRE" (ff1.py, tb1.py, tb2.py, ofb.py): apply the fixed-y inequality to the WHOLE kernel delta(x,y), P included:
  Phi = int dy <delta_y,(C - V_y/2 + tau(|x|,|y|)) delta_y> + linear.  With multiplicative antisymmetric tau the loss against the exact two-body minimum is only ~.007.
  After re-optimising C (ofb_a.pkl, ofb_b.pkl): T_y >= t on ALL of L2 for every y with t=+.0092 (slack .0106) resp. +.0163 (slack .0016) in a small basis (lm=3).  => NO M-problem, no angular sectors, only ONE family of
  one-body inequalities + a linear source.  TO DO: convergence (lm up to 8, finite elements), source cost in fibre form, scalar K_y version, then Lean.
- (Dec 25, ~4:15 PM ET) FULL FIBRE status: ofb_c.pkl (exact exchange K_P in C_Q instead of local W): two-body min .0313, t=+.024 (lm=3 basis), slack .0061 (gap0-D-src, D=.052).  ff2.py (FE, channels to l=8) confirms t>0 for set b (W local).
  FE class CF in ff2.py: C = QFQ + PCP + cross on every y-basis.  Purely radial K_y FAILS for the full fibre (first-order s-p coupling), so: LOW CHANNELS l<=L EXACT + local Schur bound for l>L:
    -V/2: low-low exact multipoles; cross terms v_h exactly, gap_h=(1-a-a2)h(h+1)/2r^2+U+tau-al^2/(8a)-(1-al)^2/(8a2); optional whole-u field al(r) n/4 with weight a(r); tail-tail by field a2 (rl2.py, rl3.py).
    y<=2: L=4 loses only .002-.005 (al=0,a=0).  y=4..8: needs joint re-optimisation of tau (tail gap >0) -> jf.py.
- LEAN PLAN (new): per y an LQR/Riccati certificate: state x=(u_0..u_L, s_i=int p_i u, 1), Sigma(r) symmetric, linear matrix inequality in Sigma on (r,y) cells, linear interpolation in y; angular part by HR.gap with general L;
  multipoles of 1/|x-y| by the substitution t=|x-y| (polynomial integrals).
- *** (Dec 25, ~4:50 PM ET) jf.py (joint Newton, converged): FULL FIBRE with channels l<=4 exact + local tail bound, finite elements at 27 distances, exact K_P: t = +.0078 at ALL y (set c, slack gap0-D-src=.0061).  Output jf_c.pkl (x=tau, Z=(a,al,a2) knots per y).
- (Dec 25, ~5:35 PM ET) jf_c2.pkl (n=6 elements, l<=5): t=+.0088 at all 27 y; CHECKED with other elements (n=7,8: min .007) and with the exact coupled operator (l<=6, elements (5,2)): >= .0126.  Positivity part confirmed by a 2nd calculation.
  Linear term (src1.py): cost in fibre form .034 with "x in Q, y in P" weights, budget gap0-D=.0174 (two-body optimum .0118) => next: jg.py = joint optimisation of tau, fields, source weights w(x,y) and C.
- *** (Dec 25, ~6:00 PM ET) jg.py / wd.py: COMPLETE new scheme (positivity T_y>=.002 at all 27 y  AND linear term): value = gap0 - D - cost.  jg_c.pkl: ~0; after optimising the C-parameters inside the full scheme (wd.py): wd_c.pkl +.0020 and rising
  (wd_d.pkl continues, log wd_d.txt).  Needs second check when done (other elements n=8, more y-nodes for the y-integral, m=1,2 sectors with tail).
- *** (Dec 25, 6:50 PM ET) LEAN: Z_H (HR.fibreS: fibre lemma with linear term), Z_I (HR.single2: certificate WITHOUT xpq / K_v), Z_J (HR.lower2, HR.h3_of_points) PROVED and pushed.
  => H3 follows from: Cert2 data (hO,hOh,hVe,hC,hκ,hD,h1,h2) + pointwise inequality `pt` for every y, tau, u + reference energy.
- wd_d.pkl: value +.0040 (T0=.002, exact K_P, l<=5) -- one program only.
- IDEAS to widen: for fixed P everything is a CONCAVE maximisation in (tau, fields, mu, eta, C_1sQ, C_2sQ, source weights) => put mu, eta, C_iQ as extra global variables into the joint Newton; only P outer.
  Exchange in Lean: C contains exact K_P; per y use a convex combination of a few verified local bounds W^(j) >= K_P.
- !!! (Dec 25, 3:52 PM ET measured) clock stamps in the notes above from noon on were guesses and up to 3 hours fast. Always run date.
- *** (Dec 25, 4:25 PM ET measured) gw.py/gwo.py: joint concave optimisation with ALL linear freedom (tau, fields, mu, eta with 10 combinations, C_1sQ and C_2sQ with 10 functions each, source weights) at fixed P: value +.0118 (was +.0040), T0=.002, L=5.
  gwo_a.pkl.  Next: P orbitals (gwp.py), second check with other elements/y-nodes, then use the room to simplify (small L, constant tail gap, local exchange).
- (Dec 25, 5:00 PM ET measured) SECOND CHECK of gwo_a.pkl (chk2.py): other elements (n=8): value +.0122, min T_y >= .0014 (t=0), y-integral by three rules agrees (.0178). P-orbital optimisation gives little (gradient ~.01 per unit) -> skipped.
  Now simplifying the scheme with this room: smaller L, constant tail gap (L+1)(L+2), local exchange.
- (Dec 25, 5:55 PM ET) Z_K.lean: uR,dR, HR.ip_deriv, HR.kin_polar, HR.pot_polar, HR.polarR PROVED; bessel_sph being fixed.
- Simplification tests: PHI=loc (C_iQ := local operator) is NOT possible (value -.18).  EXCH=loc (one local W_x) works: value +.0025 and rising.  Next: LMAX=4, CGAP=1, FIXAL=1.
  In phase 1 the weight of t must be large (WT=30), otherwise it stops where d value/dt=-1.
- ANGULAR TAIL in Lean: l=0: |r-y| log singularity of sum_h v_h^2/const gap => need either al(y)=1 (bounded residual) or gaps h(h+1) for h<=H plus small remainder.
- (Dec 25, 6:10 PM ET) VERIFICATION DESIGN (Riccati integrator, computed by the Lean kernel, almost no data):
  per y: states X=(w_l=r u_l, s_k=int r q_k w, 1); cost on [r,inf) >= X^T Sigma(r) X; Sigma' = -[M + (Sigma A + A^T Sigma) - (2/kappa) Sigma_{.w} Sigma_{w.}] + delta I backward from R; exact finite-rank terms and exact
  exchange (extra states s_k^-=int_0^r r'^k p u) come for free; LMI is linear in Sigma so linear interpolation in y is allowed; Sigma piecewise quadratic in r (trapezoid) => second order errors only.
  Tail h>L: gap_h; remainder of the multipole sum is harmless if al(y)=1 (bounded residual) -> testing FIXAL=1 CGAP=1.
- *** (Dec 25, 6:20 PM ET) ric.py: Riccati prototype WORKS: at y=.9 and 3.7 Sigma stays finite down to r=.002 (T_y>=0 : third independent method), N=30..35 states, 1500 RK4 steps < 1 s, cost of the linear term <= FE cost.
  For the kernel version use t=r/y (kink of V at t=1 for all y), parameter eta=1/y, Hermite cubic Sigma, defect bounded cell by cell.
- (Dec 25, 6:20 PM ET) Z_L.lean PROVED: HR.dens (C1 compactly supported functions dense in H1).  FIXAL=1 variant: optimiser stuck, dropped.
- NEW TAIL IDEA: since the Riccati certificate is cheap in the number of channels take L=8 exact and bound the rest crudely: P_{>L}(V Y_l) only sees multipoles k>L-l:
  ||P_{>L}(V/2 Y_l)|| <= e_l = 1/2 sqrt(2l+1) sqrt(sum_{k>L-l} w_k^2/(2k+1)), E_l = e_l^2/(theta_l gap), gap = (1-a2)(L+1)(L+2)/2r^2 + U + tau - 1/(8 a2).  Log singularity at r=y handled by its antiderivative in Sigma.  Test: ric2.py
- *** (Dec 25, 6:20 PM ET) ric3.py/t13.py: NO FIELD AT ALL is needed for y<=6.4 if L=13..16 channels are exact and the tail is the crude bound with r-dependent weights theta_l ~ e_l/sqrt(b_l), b_l=.01+.1 l(l+1)/2r^2:
  t_max = .010(y=2.6) .0009(3.1) .0064 .0048 .0059 .0037(6.4) with the old tau.  y>6.4: field al=1 outside a core radius (testing).
- *** (Dec 25, 6:32 PM ET) SCHEME S* (all tests with ric3.py, SCH=1, EXL=2, nst=1200): no field for y<=5.3, L=13 exact channels, exchange exact for l<=2 (Riccati states), for l>=3 closed form
  K_l <= sum (2a+1) c_lka 2/(k+1/2) r p_a(r)^2, crude tail.  t_max>0 at all y<=5.3 with the OLD tau (.002-.044).  y>5: field al=S((r-r1)/w), a=a0 S^m, L=12: >0 up to y=20.
- OPERATOR IN CLOSED FORM: C = h+J_P-K_P-U-V_eta+mu + sum_i(|p_i><g_i|+h.c.) + b_ij|p_i><p_j| ;  2p: g=U p (forced by h1), 1s,2s: g_i free.
  h1 <=> J_v<=U, K_v>=0, kappa>=b+<p|U|p>.   h2 = finite matrix on P.
- NEXT: fin.py = clean implementation with explicit functions (Slater-type P with exponents in Z/4, eta density, g_1s, g_2s, smooth tau) -> final certificate data -> Lean.
- (Dec 25, 7:10 PM ET) KERNEL SPEED (CI, decide +kernel): Int list mult-add ~5e3-1e4 per s (LDL n=12: .12 s, n=25: 1 s); big-number ops (6400 bit mul+add+mod) >5e3 per s.  => certificates must use PACKED arithmetic
  (matrix of polynomials = one Nat by Kronecker substitution, product = one Nat.mul, smallness check by Nat.land mask).  Plan: Sigma(t,y) polynomial on cells (t=r/y), computed by the kernel by Taylor recursion (rounding irrelevant), only the
  defect polynomial must be small (Gershgorin) -> ~600 cells.
- Explicit scheme running: fy.py (scheme S*, Slater orbitals sto.py, eta/chi Slater functions), optimiser fyo.py -> fyo_a.pkl/.txt.
- Lean simplification ideas: |m|>=2 crude scalar bound; y>30: V_y/2 constant on r<25 (no channels); small L with explicit harmonics if the margin allows.
- (Dec 25, 8:05 PM ET) Tried: P exact / Q purely radial field (qr.py): FAILS (t_max -.11 at y=2.15).  Provable local Schur bound for K_P (wc.py): far too large (LP bound uses orthogonality to P).
- *** EXCHANGE IDEA FOR LEAN (Dec 25, 8:05 PM ET): -D(p_a u,p_a u) = inf_Phi [ (1/4pi) int|grad Phi|^2 - 2 int p_a u Phi ]  =>  T_y >= 0 follows from a purely LOCAL form in the vector (u,Phi_1s,Phi_2s,Phi_2p[3]) :
  every exchange term becomes an extra channel function chi_{a,k} with its own kinetic energy (k(k+1)/r^2); tail: K_l <= sum_a 4 pi p_a^2 r^2/(k(k+1)).  No multipole expansion of 1/|x-x'| in two variables needed.
- fy.py: setfield(par) with 6 parameters (r1,wd,a0,am,r3,w3); tf.py tunes the outer field; tm.py prints t_max per distance.  fyo_c = current run (from fyo_b.pkl.p1).
- CI: no run is created for pushes after 7:03 PM (commits d70905d, 94934fe).  Z_M.lean (Riccati lemma) waits for its first compile; wip/order is temporarily "Z_M", full order in /home/claude/order.full
- *** (Dec 25, 8:30 PM ET) Explicit scheme S* started from a WRONG translation before (loader error: mu/shift mixed up).  Correct chain: ldq.py(loadq, env OLDN=1) -> ws1.py -> ws2.py -> ws2.pkl (gwo_a solution in the explicit basis; already t_max >= -.006 for y<5,
  retuned outer field makes y=28,20,15.5,5.3 feasible).  C_iQ needs 14 functions r^m e^{-zr} per orbital (W.cb).
- tau and Omega now in 18 exponentials e^{-z r} (env SM=1, PSI in fy.py; conv.py converts): t_max stays >= -.036 before re-optimisation.  Running: SM=1 fyo.py ws2s.pkl fyo_e.pkl (log fyo_e.txt).
- certificate geometry: outer field al = S((t-t1)/(t2-t1)) with t=r/y, constants per y-cell (fields may jump in y).
- *** (Dec 25, 8:38 PM ET) CLOSED FORM reached: fy.py `explicit()` builds C = h+J-K-U-V_eta+mu + sum(|p_i><g_i|+h.c.) + b_ij|p_i><p_j| from pure functions (Slater P, g_2p = U p, g_1s,g_2s = 12 functions r^m e^{-zr} (W.cb), eta Slater shells, tau/Omega 18 exponentials).
  t_max per distance unchanged (>= -.006 except y=4.4,5.3 from the tau conversion).  Running: SM=1 fyo.py ws7.pkl fyo_f.pkl (log fyo_f.txt).
- *** (Dec 25, 8:53 PM ET) TWO INDEPENDENT METHODS AGREE: rx.py (Riccati from plain numbers, r0=2e-5) and fy.py (finite elements, now with exact orbitals and exact exchange integrals: explicit(), kacc()) give the same lowest shift at y=2.15 for L=0,1,2,13 (.0912/.0491/.0278/.0127 both).
  The operator definition is therefore settled.  dat.py: solution -> plain-number data; H includes -V_eta everywhere; g_1s,g_2s pure functions r^m e^{-zr}; g_2p = U p.
  Running: SM=1 MU1=4e-6 fyo.py fyo_g0.pkl fyo_h.pkl (log fyo_h.txt).
- *** (Dec 25, 9:05 PM ET) CELL COUNT (cell.py): Riccati solution on cells t=r/y with ratio 1.22 and y-cells of +-5% is a polynomial of degree (8,4) up to relative 1e-5: about 47 x 40 = 1900 cells per sector, matrices 27 x 27.  Packed kernel check ~ .3-.5 s per cell => feasible.
  Reserve delta*I on ALL states (also s- and exchange states).
- Exchange for Lean: EXL=1 (exact only for l=0,1) with K_l <= sum (2a+1)C3(l,k,a)(2k+1)/(k(k+1)) p_a^2 for l>=2 costs only .003 (rx.CRU=1).
- Lean drafts pushed but NOT compiled (CI down since 7:34 PM ET): Z_M.lean (Riccati lemma), Z_N.lean (packed polynomials, mask check).
- *** (Dec 25, 9:18 PM ET) Phase 1 of the closed-form scheme DONE: T_y >= .002 at all 27 distances (fyo_h.pkl, SM=1, L=13/12, crude tail, exact K for l<=2).  Phase 2 (cost) running, first value -.022, rising.
- Regions still to be covered analytically: y<~1e-3 (Hardy: |V_y-V_0| <= 4 y * kinetic, one y-independent certificate), y>300 or drop slow exponentials (z>=1/8) and one certificate for large y.
- Z_O.lean: Legendre polynomials (rec, ode, orth, nrm, M_eq = multipole integrals), draft, not compiled.
- *** (Dec 25, 9:37 PM ET) VALUE POSITIVE in the closed-form scheme: fyo_h_final.pkl +.0076 (T0=.002).  SECOND PROGRAM cost.py/cost2.py (sources from their 3D definition, Riccati) gives total cost .02036 against .01987 (FE) => value +.0067; gap0 (.074258) and D/2 (.047175) agree to 6 digits.
  Differences: (a) y<.13: cost larger in the 2nd program because the old 1s orbital had no nuclear cusp (residual r^0 term) -> FIXED: new SB=[(1,11),(2,2.25),(2,3.5),(2,9),(2,10)] with exact cusp condition; (b) y>=20: RK4 unstable for R=59 (use R=45).
  Running: fyo.py fyo_h.pkl fyo_i.pkl with the new orbitals.
- *** (Dec 25, 9:44 PM ET) FINAL SCHEME F now in both programs (fy.py env EXLF=1,CRUF=1 defaults; rx.py defaults): exchange exact only for l=0,1, K_l <= sum (2a+1)C3(l,k,a)(2k+1)/(k(k+1)) p_a^2 for l>=2, new cusp orbitals, distances extended to y=45,80,160,320 (L=4).
  conv2.py re-fits tau (frozen beyond 30).  Running: SM=1 fyo.py fyo_i2.pkl fyo_j.pkl (log fyo_j.txt).
- *** (Dec 25, 10:05 PM ET) Outer field improved: fieldf() with 8 parameters (r1,wd,a0,am,r3,w3,r4,w4): al switches ON before y and OFF again at r=1.4y..2.6y; tau faded out at large arguments (conv5.py).  All y>=5 (also 45..320) now have slack.  Running: SM=1 fyo.py fyo_i5_.3.pkl fyo_k.pkl (log fyo_k.txt).
- |m|>=3: scalar bound (m3.py) fails slightly for 4.6<y<15 => take m=3 exact as well (no P, no exchange states), |m|>=4 scalar.
- Lean drafts pushed, not compiled: Z_M,Z_N,Z_O,Z_P,Z_Q (Z_Q: angular Laplacian of (x0+ix1)^m q(x2)).  CI produced no run since 7:03 PM ET.  live.lean-lang.org opens in the cloud browser but its server never starts there.
- *** (Dec 25, 10:09 PM ET) CERTIFICATE FORMAT TESTED (cell2.py): Sigma as polynomial of degree (8,4) on cells (t ratio 1.22, y +-5%) satisfies the Riccati inequality with defect <= 1.2e-5/r^2 on the w-block (margin T0=.002; near the nucleus reserve 2e-5/r^2).
  Exception: the two cells touching t=1, where the tail term has a log singularity.  FIX: for |t-1|<.02 bound the coupling low-high by 2|int K f_A f_H| <= int K (theta |f_A|^2 + |f_H|^2/theta) (no K^2, no log), elsewhere artanh(t).
- sup bound |Y_lm|^2 <= (2l+1)/4pi: addition theorem via La_p(sum |Y|^2)=0 => constant.  Full explicit family Jx/Yx in Z_S.lean (draft).
- (Dec 25, 11:04 PM ET) LOCAL LEAN: building Lean 4.33.1 from source in /home/claude/src/lean4/build/release (make -j3 stage1 > mk2.log; clang, USE_GMP=OFF, libuv in /home/claude/src/uv, export PKG_CONFIG_PATH=/home/claude/src/uv/lib/pkgconfig).  Then build the needed part of Mathlib in /home/claude/ml.
- KERNEL PLAN (cost model): per cell and sector everything inside the kernel with packed numbers: matrix product by one multiplication (Kronecker (i,k,j)), transposition by "spread" = one multiplication + one and; RHS ~ 130 big ops ~ 10 ms; ~160 RHS to generate Sigma + verification ~ 2 s per cell-sector; ~2250 cells x ~2.2 sector equivalents => ~3 h kernel time in several files.
  Alternative: generate Sigma by an elaborator and store literals (~85 kB per cell-sector).
- fyo_l.pkl = current solution of the final scheme F (value +.0049 with T0=.002 at 31 distances, one program); second check (cost.py) still to do for it.
- *** (Dec 25, 11:17 PM ET) SCHEME F CONFIRMED BY THE SECOND PROGRAM: fyo_l.pkl/datl.pkl: gap0 .073505, D/2 .048518 (both), cost FE .01985, independent .01899 => value +.0051 (FE), +.0060 (independent), with T0=.002 kept in reserve; T_y >= .002 for m=0,1,2,3 at all 31 distances (big.py).
- *** (Dec 25, 11:23 PM ET) TAIL SIMPLIFIED (rx.SPH=1, t43.py): no 3D field for the high part.  For every sphere radius r: 1/2 int K|f|^2 <= min( nq f/(2|r-s|), a/2 ad f/r^2 + (1/(2a)+1/r) nq f ), K=1/|r w - s e|.
  Proof: field grad_S d, d=|r w-s e|: |grad_S d|<=r, Lap_S d >= r^2 K - 2r.  With L+2 (15 resp. 14 channels) t_max >= .0025 at all distances.  => everything about the tail is POINTWISE in r (no u_H in H1 needed).
- *** (Dec 25, 11:58 PM ET) Lean drafts now Z_M..Z_Z, V_A..V_G (none compiled yet): V_B sph_pot = potential on a sphere with ALL sectors, V_C ex_s / V_F ex_p = exchange on a sphere (fields Phi), Z_Z en_le = field energy <= 4 pi x Coulomb energy, V_G kin_ball = radial kinetic energy.
  PROVABLE exchange bound (CRUF=2 in fy.py, rx.CRU=2): l=0,1 exact fields; s orbitals p^2/6 for l>=2; 2p: .9 p^2 for l=2, .5 p^2 for l>=3.  PROVABLE tail = sphere tail (SPHF=1 / rx.SPH=1), L=14 for 5.5<y<40, 8 beyond.
  Re-optimisation with exactly these bounds: SM=1 SPHF=1 CRUF=2 MU1=4e-6 fyo.py fyo_l.pkl fyo_m.pkl 40000 (log fyo_m.txt).
  ALL sectors m=0..L are done by the matrix certificate (no scalar bound for |m|>=4).
- FAST LOCAL MATHLIB: /home/claude/ml/lakefile.lean has debug.byAsSorry=true (proofs skipped => PROVISIONAL checks only); final check needs the real Mathlib (CI or a second full build).  proofwidgets lakefile patched (no npm), js placeholders.  Needed modules: /home/claude/mb/tops.txt without Mathlib.Tactic (3042 modules).
- *** (Dec 26, 12:23 AM ET) FE program was too PESSIMISTIC by ~.0025 (coarse quadrature of the log-singular penalty near r=y).  Fixed: env ACCQ=1 (product integration).  Now FE and Riccati agree to 1e-4 with the provable bounds (y=2.15 .0027/.0027, 5.3 .0022/.0023, 9.5 .0027/.0027).
  Restarted: ACCQ=1 SM=1 SPHF=1 CRUF=2 MU1=4e-6 fyo.py fyo_l.pkl fyo_m.pkl 40000.  cz.py (third program, exchange as fields) agrees without field (y<=3.7), still wrong with the outer field (y>=5.3) -> debug.
- *** (Dec 26, 12:48 AM ET) LOCAL LEAN WORKS: /home/claude/src/lean4/build/release/stage1/bin (lean, lake).  Mathlib part building: cd /home/claude/ml; lake build $(grep -v '^Mathlib.Tactic$' /home/claude/mb/tops.txt) > /home/claude/mb/ml.log.  Our files: /home/claude/lw (sync.sh copies, lb.py NAMES compiles in order, logs *.log).
- cz.py = third program = PROVABLE form (exchange as fields, control = r d/dr, x'=x/r+control; terminal chi block (k+1)/r); agrees with rx.py at all 6 tested distances.  g_i must be orthogonalised against P (cz.orth) => all |Sigma| <= 55.
- cc.py = cell test of the provable form: t ratio 1.22, y +-5%, degree (8,4), extra cells near t=1 (ratio 2.5 down to |t-1|=.002, then sph_pot1 with theta): Gershgorin margins positive with reserves dw=1e-3, dh=2e-5/r^2, dchi=1e-4/r^2, ds=1e-3(e^-r+.1/(1+r)^2); outer field needs cell edges at its knots.
- Certificates: Sigma generated by meta code (or in the kernel), check = exact ring operations on packed integers + mask with per-slot thresholds.

# STATE as of Dec 29, 11:41 PM ET (supersedes everything above about the numerical certificate)
- cert/ holds the current programs. `cert.cpp` (cells t=r/y, polynomials in xi, eta), `fs2.py` (L rule, field), `drive.py` (all distance cells x all sectors, log drive.log), `costk.py` (true cost from K matrices for hole z-up).
- tau is CLAMPED: tau(r,y)=tau0(clip(r),clip(y)), clip to [.012,32]; two bumps added (.009,4,12 / .004,.25,1). Below y=.012 the multiplier is frozen, so y in [0,.012] only varies through the Coulomb term.
- Fixed: `d=` option of fscan was never read (all earlier runs were d=.025). Fixed: H0,H1 in export.py lacked -Y0(p^2)P_i (sources now agree with cost.py to 1e-6 relative at every distance).
- Far zone r>=R=32/(1+d): start P = .99*sqrt(kappa^-1 min_{r>=R} M) * r. Near zone r<=1e-3: P const matrix = integrated minus (ex on exchange fields, ew on w), Q const, R' = Q^T kap Q + G^T D^-1 G.
- Allowances now ds=1.5e-4 dw=2e-4 dc=3e-5 dh2=5e-5 dh=1e-5. Total cost with these: .02139 + near .00159 = .0230 against the limit gap0-D/2=.0251 -> value +.0021 (ONE PROGRAM).
- Open numerically: y in [0,.002], y>=20, second-program confirmation, other holes v with these K.
- The `sorry` seen in local logs comes only from ring/linarith/field_simp of the reduced Mathlib (269 declarations, 11573 occurrences, 0 of any other type).
- GitHub Actions is DISABLED on the repo (since Dec 25).  No full Mathlib check until then.
- (Dec 30, 12:37 AM ET) multiplier clamp is now [.012,20] in both variables (certy.cpp/certa.cpp); block y in [0,.001] (`zero=`) and block y>=60 (`inf=`) exist; scan with d=.05: drive3.py/drive3.log. certa.cpp chooses cell size and degrees by the estimated kernel cost; `ac=1` = constant kinetic share per cell (no polynomial Kv needed).
- Official Lean 4.33.1 in /home/claude/lo (GMP: about 15x faster multiplication than the local build). Full Mathlib (no proofs skipped) is being built in /home/claude/mf by build.sh (log build.log, DONE when finished). Then check all h3parts there.
- Kernel timing test: /home/claude/bench (mk.py makes a test cell, R3.lean times it with the official binary). n=14,k=10,q=7,p=8,w=112: 1.8 s with the machine loaded.
- New Lean files (local check only): W_J (sector = quadratic form), W_K (bound of one sector between two radii), W_L (coefficients along the radius), W_M (sum over sectors).

## 1:10 AM Dec 30
- W_R (ms_lc: multipole matrix = sum of Legendre coefficients; Pd_rec, ga_rec recurrences) compiles locally, 0 errors.
- W_S (rk2 residual kernel coefficients lc_rk, lc_rk0) compiles; tail_geo and lc_rk_lt still have `sorry`.
- order.full extended with W_N..W_S.

## about 1:27 AM Dec 30 : DESIGN "v3" (replaces cellck for the final certificate)
- W_T done (hpot_away, hpot_near). near zone: K_near is lossy because P(l=0) const>0; new near cell: P polynomial in r with exact zero orders (P_00 = 9/2 r + ..., Q_1 = 9 Q_0).
- eps.py now contains the rank-term loss (env RK, default 1 = as local potential, pessimistic). delta=.02 passes everywhere for .025<=y if the rank loss is treated exactly: add 2 accumulators psi_k (m=0) and 1 (m=1).  Cost at delta=.02: .0224 + near .0012 (limit .0251), delta=.01 .0222.
- Source rank for one hole: 4 (m=0), 2 (m=1), 2 (m=2) instead of 14,8,5.
- Kernel timing (official Lean): Nat-only dot product step ~30 us whatever the size (<40 kbit).  Taylor recursion for S row-wise with packing over (order,k): ~N steps per order.
- v3 = Taylor recursion of the Riccati system from the upper edge of the cell, orders < p cancel by construction (floor rounding), only the tail orders >= p need a norm bound.
- y-grid: nodes ratio 1.02 from .001 to 20; y<.001 by kinetic bound; y>20: nodes in 1/y, unscaled, fixed field.

## 1:34 AM Dec 30 : FINAL KERNEL DESIGN ("test a posteriori, generator from anchors")
- Kernel speed trick: UNROLLED product closures (def dotn b0..b_{n-1} A := sum land(shiftRight A (w i)) mask * b_i): 4 us per term (small numbers), 19 us per term at 40 kbit rows. Row-wise product of xi-packed matrices N=32,n=22: 13 ms (list recursion was 28 us per term).
- number of channels L_c(t) may vary with t=r/y (zones; dens_low holds for every L>=2 at each r; Schur complement at the interface when channels drop): no loss in trK (certc.cpp, env LA=2 LMIN=5: L_c=ceil(LA/|ln t|)).  Taylor order p=10..12 optimal.
- cells at fixed t=r/y for all nodes y_i; S polynomials for node i by polynomial interpolation in ln y from in-kernel ANCHORS (every ~10 nodes, Taylor recursion, unverified); every cell of every node is then TESTED (verified part).
- r^2 V_y = y * Vtab(t): one table per t-cell when the field is off.
- uniform Riccati form: with Qh=r Q, Rh=r R, S=[[P,Qh],[Qh^T,Rh]]:  r S' + D o S - S K S + S G + G^T S + A >= 0, D_ij = 1 - #(s-indices among i,j).

## 1:47 AM Dec 30: files U_*
- U_A (namespace HU): qf, mv, Xq, uni_point, UCert (S uniform), UCert.bound, Xm (residual as matrix), Xq_eq, dom (weighted diagonal dominance).  0 errors locally.
- NEXT U_B: kernel cell test for the uniform form (rows, unrolled products dotK, corrections with bias, row test with weights, jump test by one mask).
- Optimiser running: hfion/wide/fyo.py with NODE=.02 (grid loss inside T), T0=.0006, start fyo_m.pkl -> fyo_p.pkl, log fyo_p.txt.  fy_old.py = version without the loss.

## 2:15 AM Dec 30: verified fast cell test DONE locally
- U_B..U_K: uck (kernel test of one cell, uniform form) and PU.uck_sound (soundness). Side conditions: structure Fit. Bench /home/claude/bench/u (mkdefs.py extracts the defs, mkcell.py makes a random cell, R.lean times it): N=32,n=22,ka=6,p=12,w=92: 163-209 ms with load 6.
- Optimiser: with grid loss at 2% and T0=.0006 the value is +.00492 (one program), fyo_p.pkl; when finished: dat.py -> datp.pkl, export.py, then certc for all distances.
- NEXT: U_L = sector_low with UCert; then data module (Taylor polynomials of the given functions with error bounds), near/far cells, interpolation, assembly.

## 2:22 AM Dec 30
- Session restarted 2:19 AM; jobs survived. Author name for commits is now FatManLean (config of the clone and checkpoint.sh changed; old commits untouched).
- U_L (HU.sector_lowU: one sector, uniform certificate) and U_M (PU.Mo: packed polynomial models, add/smul/mul/widen/const) compile locally.
- NEXT U_N: rounding/truncation of models, model of exp(-r/32) on a cell, powers, r^n, 1/r.

## 2:28 AM Dec 30
- U_N (digitwise shift), U_O (MD, rnd, rnd_is), U_P (MC, madd, mz, mm, mr, mc, mrad, mw, hl = Horner) compile locally, 0 errors.
- Plan for the data: text-generated let-chain of model operations per (node, cell) with a parallel chain of "Is" proofs (no interpreter); constants w=136,q=18,s=60; exp(-r/128) by Horner with 10! = 2^8*14175; 1/r by residual check.

## 2:39 AM Dec 30
- fyo_p.pkl (31 distances, value +.0053) is NOT valid between its test distances (certc: fails at y=.15,.2,.3,.7,.9,1.75,2.3,3 at delta .02).  New run: YSX=1 NODE=.02 T0=.001 fyo.py fyo_p_31.pkl fyo_q.pkl (54 distances; log fyo_q.txt).  Certificate programs for the new operator: /home/claude/certp (mkall.sh datfile; nodec.py; RK=0 LA=3, no BP).
- U_Q: mex (exp of a small argument), mi (inverse), mn (renorm), Is_le (bound), mpl (polynomial from list). s=60 fixed for mex.
- Decision: constant L per node (no zones); near zone r<=rho1 and far zone r>=R by explicit simple S: near P_00=p0+4.5r+p'r^2, P_ll=const, Qh_0b=q_b r, others 0; far P_ll=beta r, fields const, accumulators B-eps(...).
- NEXT U_R: cell_ok (uck_sound + model errors => 0<=Xq on the cell).

## 7:30 AM Dec 30 (machine was off 3:01-7:23)
- U_R (cell_ok, exports digit bound), U_S (jck_sound: continuity by one number equality; mk_cert; sR_top/sR_bot) compile locally.
- Full Mathlib check runs in /home/claude/lf (runall.sh, run.log, RUNDONE).  HFM = list of real library modules.
- Optimiser restarted from fyo_q_0300.pkl -> fyo_r.pkl (log fyo_r.txt).  Exported fyo_q_0300 -> datq.pkl -> certp/data_r.txt.  certp/scan.py Ys ms delta: with delta=.02 all tested distances pass except .012,.15,.2 (m=0), which pass with delta=.01; m=2..10 pass at 6 sample distances.  Fine scan: scan_q02.txt.

## 7:55 AM Dec 30: numerics + kernel time
- fine scan (scan_q02.txt, operator fyo_q_0300 = datq): delta=.02 passes for all y in .0105..5.2 (m=0,1) except .15-.20 (m=0), which passes with .01.
- wider spacing: m=1 passes with delta=.06 for y<12; m=0 passes with .06 for y<.07, .04 for .07-.1 and 2.5-12, .02 else.  => sector-wise y-grids: about 320 nodes (m=0), 165 nodes (m>=1).
- KERNEL TIME PROBLEM: uck takes 160-200 ms CPU for N=34,n=25,p=12,w=100 (bench/u/P.lean = profiler, CPU time from schedstat).  Parts: rows of S from big numbers 38 ms (page faults of 3 Mbit numbers), symmetry 27-47, products 70, tests ~30.
- NEW DESIGN uck2: S given as rows -> list over orders (no N^2 numbers); half symmetry test; channel number varies per cell (zones, Schur step tested by dominance); local coordinate x=(r-hi)*h/hi in [-1,0] (expansion at the upper end, so generation by Taylor recursion needs no re-centering, continuity: S'_0 = sum (-1)^a S_a); generator = Taylor recursion in the kernel for every node (est. 25 ms per cell).
- estimate after that: about 1 h kernel time in total, i.e. 7 leaves of ~10 min.

## 8:55 AM Dec 30
- 101 H3 files accepted by official Lean + real library modules (dir /home/claude/lf, list wip/VERIFIED.md), pushed fc1a697 to lean-check-hartree-fock, push verified.
- New files (local check): T_A (row digit test mkr, derivatives by masks drv), T_B (ukc core), T_C (accumulator couplings as part of the rows), T_D (cell_core with x in [-1,0], Mo.good, Acp_good), T_E (ucv = one test, cell_go = meaning), T_F (Fm: several models packed in one number: rnd, get), T_G (ho: packed Horner for sum a r^n exp(-z r), ho_ok), T_H (mR radius of a cell, me = exp at scale 48).
- PLAN for the kernel data: data slots w_d=144, scale 48; test slots w=96, s=28; functions converted once.  Multipoles: powers of t computed in w=96.  Generator: Taylor recursion at anchor distances, other distances by interpolation of the packed rows in ln y (about 2 ms per cell).
- t cells must be the same for all y of a group; outer radius 12, node spacing: m=0: .06 (y<.07), .04 (.07-.1), .02 (.1-2.5) but .01 (.145-.205), .04 (2.5-12), .02 (12-20); m>=1: .06 (<9), .04 (9-12), .02.
- y=.012 and y=20 (kinks of the clipped multiplier) must be nodes.

## 9:19 AM Dec 30: PROTOTYPE RUNS IN THE KERNEL (dir /home/claude/proto)
- mkdefs.py (extracts kernel defs from h3parts -> KD.lean), KG.lean, proto.py y delta OP.lean (constants + cells), KR.lean (dat, resid, gstep, gen, nxt, test), Lib0.lean (runner), an.py (float analysis of dumps).
- y=.3, m=0, L=11 (N=28,n=19), 70 cells from r=12 to .001: 61 cells pass ucv (the proven test); failures: cells 0,1,3 (steps too large), 25, 28, 36-40 (near r=y: larger margins needed since h large).
- parameters: w=104, s=34, e=2, b=40, p=12, Dx=27; data slots 176 bit, scale 60, 24 slots per function; base exp(-r/256) by mx.
- CPU per cell: data 400 ms, gen 600 ms, test 45-95 ms.  NEXT: speed of data (duplicate evaluation?) and generator.

## 9:34 AM Dec 30: kernel speed, hash-collision idea TESTED, NOT the main cause
- Idea: Nat literal hash uses only the low 64 bits, so packed numbers with equal low slot collide in the whnf cache.  (Read from gdb samples, NOT confirmed as the main cost.)
- Test Prof6 (one run each, few-ms timer resolution): 12 rows 30.9 ms plain vs 25.0 ms tagged; 6 rows 11.5 plain vs 12.5 tagged.  So tags give at most ~20 percent, maybe nothing.  Do NOT build on it without a repeated measurement.
- Row product itself is ~2.1-2.6 ms per row once U is known (12 rows ~25-31 ms); measured full cell data step was ~600 ms, so the rest is elsewhere.

## 9:43 AM Dec 30: real timings, and a decision about the site's rules
- T_A..T_H confirmed with real Mathlib, pushed & verified: commit de70d85 (109 files).
- ~550 ms of the "600 ms data per cell" = constants (CAB, cM*) re-evaluated in every separate kernel call + packing by multiplication in my harness.  Inside ONE call (manys, 2 vs 10 cells, one run): families ~16 ms/cell, matrix stage 3 ~51 ms/cell, stage 5 ~21 ms/cell.
- Generator really costs ~650 ms/cell (12 residuals of ~55 ms).  Plan: anchors + interpolation; blocks of 3-4 orders per residual (estimate only, x2).
- DECISION: do NOT use Mathlib's `eval%` (or any other compile-time evaluation) to generate Sigma.  tools/lint.py does not list the token, but its stated purpose is "everything that could execute code at compile time is refused outright".  Using it would be going around the site's rule.  Same for any trick that hides code from the lint.  Everything is generated in the kernel.
- Official repo (partial clone, read only): /home/claude/upst/r ; lint copy /home/claude/upst/lint.py (run `python3 -I lint.py --code FILE` on final files; also: no double quotes, set_option only with `in`).

## 9:56 AM Dec 30: FIRST FULL CHAIN: y=.3, m=0, delta=.02: 75 of 75 cells (r=12 -> .001) pass the exact kernel test `ucv`
- Fixes: (1) generator `nwd` now rounds to NEAREST (was floor -> spurious -1 ulp in all orders, amplified by h near r=y); (2) steps: first cell h=64, r>10 x1.8 (if h<20), 8.5-10 x1.45, 1.4-3.6 x1.17 (proto.py `fac`); (3) debug dump cut at 2^22 bits -> 2^23.
- an3.py i:h ... = float residual per row and order from dumps.  Dbg28.lean = each part of the kernel test separately (real test uses k = 9).
- What this does NOT show: the data (A, G) are produced by unverified kernel functions (conversion, assembly, multipoles not yet proved = true operator); near zone r<.001 is reported NEARBAD by certc for this run (eig D -.052); tau not clipped below .012 in the prototype; only one distance, one sector.
- Test average 116 ms/cell in separate calls.
- Optimiser fyo_s: mu 1e-6 finished 9:48: value +.00373, rd 3 (float, one program).

## 9:59 AM Dec 30: CORRECTION to the 9:56 entry
- The 9:56 run (75/75) used a STALE loss table (/tmp/pe_0.3 made for another operator).  Redone with the right table: y=.3, m=0, delta=.02: 72 of 72 cells pass the kernel test; near zone r<.001 OK in float (eig D +.024).  "NEARBAD" came from the stale table only.
- eps.tabname(y): table names now contain a hash of the operator files and switches; nothing has to be deleted by hand any more.

## 10:40 AM Dec 30: prototype 2 (/home/claude/proto/p2), new Lean files T_I, T_J, T_K
- T_I (rq, cvF: exact change of digit distance), T_J (Mo.lin, row_dig, arow_eq: rows of the matrix), T_K (HR.mc_rec, mc_zero, mc_one: normalised angular coefficients, recursion) pass the LOCAL check; full-library check started 10:40.
- p2.py y delta OUT (env GF=8): sector m=0, chooses the steps itself with chain.py (float copy of generator + test).  w=112, s=34, e=10 (coupling scale 2^44): needed because the error budget uses |S| <= (p+1) 2^b.  Penalty of dropped channels = coefficient * power of t (scalars T_j already there).
- Couplings G MUST be cut to 15 digits (theorem: p + dG < Dx = 27); with 24 digits the products spill into the next slot (cell 19 failed because of this).
- U in the operator is 1/(2|x-y|) (factor 1/2!).  chain.py had it wrong at first.
- y=.3: 60 cells chosen (72 before), all pass in floats; kernel run pending.
- fyo_s.pkl (+.0037): FAILS certc for m=0 at all scanned y in .139-.245 (NEARBAD).  Not used.  Operator of record stays q0300 (+.0013).  fyo_t (T0=.003, started 10:25 from fyo_s) is running.
- Certified cost of q0300 with source weights NOT yet recomputed: cmpc.py failed (Cholesky) with the env used; cost files restored.

## 11:11 AM Dec 30: NEW CERTIFICATE PROGRAM chain2.py (proto/p2) — much larger reserve
- Exact node at t=r/y=1; cells next to it use hpot_near (theta) on |t-1|<3e-4; penalty weights c_l=1/(1+l(l+1)/KP), KP=3 (free choice in Cauchy-Schwarz); steps chosen automatically (1-2 s per chain, ~60 cells).
- Kernel: y=.3 (old chooser, 60 cells), y=.02 (84 cells), y=1 L=9 (57 cells, chain2) all pass `ucv` exactly.
- eig at r=.001 for q0300, planned delta: >= .08 at all 18 cost distances < 4.3 (needs ~ >.0045+).  m=1,2,3 have huge reserve (delta .04-.06 fine).
- Large y (>= ~5) NEEDS the outer field (not yet in chain2; formulas in certc.cpp mats()).
- Certified cost (float, one program, hole z-up, y<4.3, weights W per operator in /home/claude/ops/{q,s}): q .01813 vs limit .02084 -> +.0026 ; s .01870 vs limit .02391 -> +.0051 (y>=4.3 adds ~1e-4).  cost3.py.
- s (fyo_s) fails only near y=.17-.18: eig -.003 at delta .01.
- Penalty lemma with kinetic part (second formula for G in pen()) still has NO Lean proof.
- T_L (vs_err: error of the integer angular table) local OK.

## 12:35 PM Dec 30: machine was off 11:24-12:34; state
- Pushed & verified f299019 (114 files).  T_L (vs_err), T_M (hpot_kin, pen_wts) confirmed with real Mathlib; T_N (tT'_eq list = recursion, aq_chk) local OK, NOT yet in the full-library run.
- Cost over 8 hole orientations (operator s, y<4.3): z-up is the worst (.0191), others .0089-.0187.
- fyo_t (T0=.003) gave only -.002: too demanding.  Running from 12:35: fyo_u (T0=.0018, MU1=1e-6, from fyo_s).
- NEXT LEAN: T_O = fast sums (rl2/hoF of p2.py: level value P+dtN cp E - (M+dtN cn E)) equal to ho; cut of the couplings to 15 digits; then rows -> hAs/hGb/hgq of cell_go.

## 1:04 PM Dec 30: ONE repository
- ALL work now goes to github.com/FatManLean/Hartree-Fock-Negative-Fluorine-Ion, clone /home/claude/hartree-fock-negative-fluorine-ion, branch main (Lean, certificate, write-up) and branch h3-checkpoints (automatic backup, every 10 min).
- The fork open-math-agents is ONLY for submissions to the site (PR #356109, later H1, H2, H3).  Its branches lean-check-hartree-fock and h3-checkpoints are frozen; no more pushes there except the pointer in the README.
- After a stop: run /home/claude/resume.sh.
- Confirm a file: ./sync.sh in /home/claude/lf, add the name to /home/claude/order.full, run runall.sh, then python3 /home/claude/pushok.py NAME; commit in the new clone; push; compare ls-remote.
- New since 12:35: T_N..T_T confirmed and pushed; T_U (Mx_sc: true sector matrix through powers of r/y) confirmed; T_V (cell_sec: kernel test true => Riccati inequality for the TRUE sector matrix) local OK, real library running.
- NEXT LEAN: concrete data for the operator (exponentials, potentials, loss polynomial, zone constants) -> cell_sec -> jc_sound/glue -> sector_lowU; penalty condition on cells; near/far zones; outer field; node theorem; interpolation in y; cost integral; reference energy; assembly.
- License of the own repo: Apache 2.0 (user's decision, 1:12 PM Dec 30).
- DOI of v1.0.0: 10.5281/zenodo.25805340 (Zenodo switch is on; a new GitHub release makes a new version; the user must press Publish, this session cannot create releases).

## 2:47 PM ET Dec 30: PAUSED BY THE USER ("Pause and save")
- Resume only when the user says so. After a stop: /home/claude/resume.sh.
- main = 6528e68: 140 files confirmed with the real library, push verified. Sources (linear terms) are now constant states of the same certificate: T_V, T_Z, S_A..S_H changed, S_I..S_M unchanged and re-confirmed.
- S_N (HR.BM, HR.sr_bm: sector densities are bounded and measurable) confirmed with the real library and pushed: main = 060d648, 141 files.
- S_O = DRAFT with one sorry in PU.sec_low (one real sector: certificate => bound with accumulators acS and sources lnS). Only the lemmas before it are done. Next: finish sec_low with HU.sector_lowU (e = eI, kpv = 1/2 or 1, hs from acS_deriv, hN from NS/lnS_pt), then sum over sectors = version of HR.all_low that allows finitely many excluded radii (r = y and the cell edges).
- Penalty b(r) for the node: indicator of the OPEN cell times beta*power/r^2, zero at the edges, so chain_cert's hbp holds on closed cells and nothing there has to change.
- After S_O: near zone r <= .001, far zone r >= 12, outer field for y >= 5, interpolation in y with the loss, e(y) and its integral, y -> 0 and y -> infinity, reference energy, final assembly.
- Compute: about 240 distances (one program, float). Kernel time per distance not yet measured with sources for all m; it may need several nested submissions.
- H3 is OPEN.

## 3:01 PM ET Dec 30: PAUSED BY THE USER (usage limit). Resume only when the user says so.
USER'S ORDER (2:52 PM, supersedes "stop Lean"): same strategy, three tasks: (1) cert/kernel without local paths, run the generator for all distances and sectors, export whole numbers, total cost below .0208; (2) Lean: rational data => PU.CI.data and the operator in HR.h3_of_points, all sectors and distances, also y >= 4.3; (3) src/H3.lean, lake build.
- Told him: .0182 vs .0208 is one float program, y < 4.3, one hole orientation; still missing in Lean: end zones, step between distances, very small/large y, cost for all orientations, reference energy.
- TASK 1 so far: in cert/kernel new opdata.py (loader), chain.py (= chain3 without local paths; multiplier now cut to r in [.012,20], MB=1e-5), cost.py, scan_far.py, eps.py cleaned, ops/{q,s}/data_r.txt + weights.json. Checked: costs agree with the old numbers (y=.3: .001786, .000753, .000591 for m=0,1,2, operator s). NOT yet converted: p2.py, cost3.py, costall.py, cmp2.py, mkdefs.py, export.py, certc.cpp, nodec.py, sweep/tune/t3/dmax2 (delete the superseded ones; a new exporter is needed anyway).
- y >= 4.3 WITHOUT the outer field passes with more partial waves (m=0, delta .02, float, one program): y=5 L=22; y=6 L=28; y=8 L=28 with KP=100 (penalty weights) or L=34 with KP=3.  Fails: y=8 L=22, y=5 L=14/16.  So L about 3y+4 with KP~100.  Alternative: outer field (HR.node_field is proved) with L=17.
- Kernel time guess (not measured): about 28 h for y < 4.3 with the present generator; anchors + interpolation in ln y needed.
- far.py (proto/p2): radial test for one block y >= Y with the field and one block y in [0,y0] (charge at 0, kinetic share lost 4*y0 by Hardy).  Output so far is above/below in the log; rerun if empty.
- Hole orientations: the cost is an affine function of two invariants of v (parts of v x v with S=1,L=0 / S=1,L=2 / S=0,L=1), so three orientations determine all (derived on paper, not checked).
- LEAN next: S_O.sec_low (draft with one sorry), then the sum over sectors.
- far.py RESULT so far: the l=0 numbers (about -1892) are a BUG in the test (the innermost basis function does not vanish at r=2e-4, so -9/r is not balanced), not a result.  Fix: drop the first basis function or set it linear in r.  l=1 with the charge at the origin: .0389, and it stays positive up to about .6 percent lost kinetic share (y0 <= .0015 by the 4*y0 bound).  Large-Y numbers must be redone.
- main now also has the converted programs of cert/kernel.  Autosave and check-in are OFF.

## 6:32 PM ET Dec 30: kernel generator (folder /home/claude/kg, backed up by checkpoint.sh)
- extract.py -> KD2.lean (all proved kernel functions, for timing), GN.py -> GN.lean (new generator), KF.lean (forced evaluation: frc/frI/frM/frL/datF/rowL/RLA), kx.py y m delta OUT.lean (exact exporter, format of cellB), RunG.lean (timing, log rung.log), RunP.lean (parts).
- FOUND: the proved functions (CI.ph, RLf, cellB...) are lazy, the kernel recomputes shared numbers: data of one cell 46 s or worse.  With forced evaluation: .19 s (no sources), .5-.6 s (with), rows .16 s, row constants 1.5 s once per sector (y=.3, m=0, N=42).  Needs lemmas frc_eq etc. and a cellB variant with literal rows.
- GN: 5 s per cell and still wrong: row 0 differs from the float program from order 1 on (rows 1, 2 agree at order 1).  gnV must be written with forced evaluation (frL for every order).  Bias rule: (o+1)*a*cg*B once; coupling rows need the 15-digit cg (P.cg).
- Fit.N43: at most 43 states; m=0 with sources needs 46 from L=15 (y>=.64).
- far.py corrected: one block y>=20 lowest value +.0055, 16: -.018; y->0 block up to about .0015 (l=1).  Float, one program.
- Status report PDF sent to the user (/home/claude/report).

- (Dec 30, 6:47 PM ET) TIMING: use the OFFICIAL Lean (kg/lo.sh compile into kg/of, kg/ro.sh run); local build has no GMP.  Kernel tables look numbers up by the LOWEST 64 BITS: numbers with equal low digits collide and get compared in full. frcT / frH (TF.lean) put a mark into the lowest 64 bits -> generator 5.4 -> 1.8 s, main test ucvF .1 s.
- GN bug fixed (factor Fs=2^44 for S-terms; replay dbg.py).  FIRST CELL y=.3 m=0 PASSES ucvF (RunT.py -> RunT.lean, runt.log; t5=1).  Side conditions failing: KG/DG (coupling bound), DA, er: coupling error 9*2^tA (tA=40 far too loose) and |S|<=13*2^40 bound; wants rescaled accumulators (list sc) or a sharper bound for S.

- (Dec 30, 6:54 PM ET) NEW ERROR BUDGET (kg/ch3.py class Ch, kg/bnd.py): row by row: er_i >= sum_t c_it delta_t (c_it = sum_j |cm_itj|, digit sums of RW.cp/cn) + rounding of the angular tables (nc * sum B_t) + couplings [al a = i] sigma_a d_a + sum_a sigma_a d_a, sigma_a = sum of |digits| of row a of S (kernel function mS).  e of a family = Horner with per-exponential, per-function bounds (not the uniform FK).  Fields rescaled lam=[1,1,2,2,64,64,1,2,64] (m=0), [1,2,64] (m=1); source margins times 1+(r/5)^3; EF=.3.  Result y=.3: 62/61/59 cells for m=0/1/2, no more cells than before.  Lean changes needed: L1 per-function bounds in ho_ok/famS (T_G,T_X,T_Z), L2 S_A OD.Ok, L3 row budgets in cell_sec (T_V), S_C, S_G, L4 bound sigma in cell_core/cell_go, L5 frc lemmas.

- (Dec 30, 7:00 PM ET) MILESTONE: kernel step stepN/stD (kg/NF.py -> NF.lean, exporter kn.py -> OPN.lean, runner RunN.py -> RunN.lean, runn.log): y=.3 m=0, ALL 62 cells: main inequality test and row-by-row error budget pass in the official Lean kernel (chain of start values computed inside the kernel).  Only flags left: size constants BT (bnd3) and KG in the outer cells (exporter constants).  2.2 s per cell.

- (Dec 30, 7:11 PM ET) y=.3 m=0: ALL 62 CELLS PASS EVERY FLAG in the official kernel (go.sh .3 0 .02; 146 s, 2.35 s per cell).  Couplings: gl = rnd 112 15 24 s2 (mz s1 (fO ..)) so the kernel computes the cut-off error itself (no tA/tB).

- (Dec 30, 7:29 PM ET) Faster: families packed over all powers (FR/FN/ON, famN), frH marks, dq/tq products with fixed shifts; 62 cells y=.3 m=0 in 98 s (1.57 s per cell), all flags pass.  OPN.lean elaborates in 2 min (long lists of Int literals: improve later).

- (Dec 30, 7:48 PM ET) LEAN (h3parts, local quick check, not yet real library): S_P cell_core2/cell_go2 (digit sums sbd), S_Q Fv (per-function bounds), S_R frc.. = plain, S_S sumv/block, S_T hoV, S_U selG/FR.Ok, S_V famN_ok, S_W/S_X datN_ok (cell data = models of C.fn and R.G).  Kernel definitions in kg/NF.py final form: budF with rtl (angular sums) and exact jb; all 62 cells y=.3 m=0 pass (94 s); m=1,2,3 passed with the previous budget (rerun with go2.sh).
- NEXT: S_Y = SecC (explicit cmS, row sums), cell_sec2 with row budgets, stepN soundness, then target theorems S_G/S_H..S_N for the new cells.

- (Dec 30, 8:14 PM ET) Penalty test (penB / nearB) is in the kernel step: PD data from kg/pen.py, exact positions as fractions, K=4096, y = Ych/2^43; y=.3 m=1: all 61 cells pass ALL 18 flags.  ri needs 24 terms when h<12.  LEAN: S_Y (SecC, column sums), S_Z cell_sec2, R_A cell_true2 compile (quick check).
- NEXT: R_B: soundness of stepN (conclusion like cellB_sound + penB/nearB facts), chain over cells, then sector theorem.

## PLAN "NODE" (Dec 30, 9:00 PM ET) - how the pieces after the kernel chain fit together
Lean (h3parts, quick check): R_C ucvF_eq, R_D sig_ok, R_E rtl_ok, R_F budF_un, R_G bud_ok, R_H kernel step definitions (stepN, gnF, mkKN...), R_I equalities, R_J stepN_sound, R_K chN/chF_sound + chain_cert2, R_L geoB (exact positions),
R_M all_low_ae, R_N UCert.front/back (extra cell at either end), S_O sec_low closed.  tlM/RM now use the exact size p+p/h (old 2p made the powers fail at y=.64).
Kernel chain runs from outside (R=t0*y>=12) to r_end~.001.  Source block of S is 0 at the outer end; at the inner end S_src = -64*r_end*K : K = cost matrix of the sector.  Accumulator block at the outer end = R*(D B D)-1e-6, B = [[b,1],[1,0]] rank terms of C.
1. Near zone (0,a]: S0(r) = diag(sig_i) + acc/src block (-r K' + om r^2), sig=(l+1)/2(1-eta) waves, (k+1)(1-eta) fields.  Needs only r^2 W >= -c r (W may be bounded below), rows of |r^2 M - kac| <= c r, |sources|,|G/r| bounded.  Boundary term at eps -> 0: -K'(h,h).
2. Far zone [R,inf): S1(r) = const diag + (r B~ - c/r) on acc/src; r^2(W-eps)-r^2/(2|r-y|) >= value at R; multipole matrix <= sup of the kernel.  Boundary at infinity: B~(acc,acc).
3. sum over sectors all_low_ae: hden from dens_away/dens_near for a.e. r (cells differ per m; near cells next to y must be THE SAME for all m, same theta) .
4. Node theorem: for node y_i: int den(D_i) + rank terms + 2 linear >= -sum_m K_m(h,h).
5. Interpolation: int_interp/form_interp (W_N, W_O) with the loss eps.
6. y<=.002: Hardy  near(u,y) <= near(u,y1)+4|y-y1| |grad u|^2 : node .002 with a small kinetic loss.  Large y: last node + monotone argument.
7. h_v(y) and the integral of the cost for all hole orientations; Cert2 (hO,hD,h1,h2,h3 by h3_of_points), reference energy, H3.
Idea to save kernel time: |m|>=4 without chains if the tail bound with l>=4 suffices.

## 10:55 PM ET Dec 30: Astra review done; interpolation loss CORRECTED
- Astra ZIP (/home/claude/astra_v2): taken over: orientation formula (cost = a+bX+cd, checked numerically two ways: only R and M matter when R>=C), start-entry cap 62, L~3y+4 with KP=100 for y>5.  Never on GitHub.
- Source scale per function (chain.SRCF: P2 factor 4) fixed y=2.15,2.6,3.7.  Total cost (operator s, y<4.3, all m, kg/total.py cost_o.log cost_p.log): R .01876 C .00864 M .01846, limit .02391.
- The old loss table missed the cross terms 2 q(l,l'') of the rank part.  Complete loss: kg/loss.py: rank one terms L0 (P0'+g0'/b00) and A0 (b00 P0''+b01 P1''+g0''), b00 lowered by delta^2 AL/8 (AL=2000), everything else as a local potential v0,v1.
  Then L1 and L2 are not needed any more (m=0: P0,P1,g0,g1,L0,A0; m=1: P2,g2).  Needs delta .0045 at y=.17, .013-.015 elsewhere with operator s.  Optimiser with the complete loss runs: fyo_w (log hfion/wide/fyo_w.txt), rule nd(y) in fy.py.
- DESIGN for Lean: W_i(r) = W0 + tau_y_i - delta_i^2 E_c(r), E_c = sum of r^k e^(-z r) for a few classes of y (kg/env.py), one 2D check of the loss for all nodes; nodes exactly at y=.012 and y=20 (kinks of the cut multiplier).
- PHYSICAL FORM of the interpolation: psi(s)=u(y s); E_y(u)/y: kinetic const, charge linear in y, y^2 W(ys), Exq(y^2 R(ys) psi) convex, rank q(l), l=y^(5/2) int p(ys) psi.

## MASTER PLAN for the rest of H3 (Dec 30, 11 PM ET)
A. Node inequality (standard nodes y_i): node_low generalised: true density dn(r) >= sum of sector densities a.e. (chain cells: dens_away/dens_near; ZONES WITH lam=0: near zone r<rho_M: W-(1/(2a)+1/r), b_l=a l(l+1)/(2r^2) (angular kinetic share a, HR.sph bound); far zone r>rho_0: W-1/(2(r-y)), b=0).
B. Interpolation in physical form (psi fixed, s=y_i/y): T const, N linear, s^2 W(rs), Exq(s^2 A(s x)) convex + local loss with Y0[f]=4pi int f r dr, rank q(l) with l=s^(5/2) int p(sx)u: loss as rank one terms L0,A0,P0 + local potential, linear terms: same h at both nodes, error absorbed by nu|u|^2.
   e(y) <= max of the two node costs with h(y) + tiny |h|^2.
C. y in (0,y0]: one chain with data of y0, loss |y-y0|/((r-y)(r-y0)) for r>rho_M>=2 y0 inside W, near zone as in A for every y<=y0.
D. y in [Y1,Y2] (about 5..26): chain on [0,R1], R1=.6 y, start value -R1/4 for the waves: outside, 1/2|grad u + n u/2|^2 >= 0 gives int_{r>R1} >= -1/8|u|^2 - (1/4) boundary; W-1/8 >= 0 there.  y>=Y2: one chain with R1=12, charge bounded by 1/(2(Y2-r)).
E. Cost: h_k(y), three orientations (R, C, M; formula a+bX+cd), integral over y by intervals.
F. Rotation to general direction of y, spinor components, density of C1_c in H1 (HR.dens).
G. Cert2 fields hO hOh hVe hC hk hD h1 h2; reference energy; src/H3.lean.

## 11:30 PM ET Dec 30: PU.node_fin PROVED (real library) and pushed
- node_fin (Q_K): secB for every m<=L (cgF chain with operator lists per cell, literal end matrices T0,T1, Cholesky factor ch) + positions geoB + NearF/FarF bounds + keys k1..k4 => costL <= T/2 + int W|u|^2 - N/2 - Exq + 2 linS.
- Zones have lam=0 (no multipoles).  Chain should start at rho0 >= 20 (multiplier constant beyond) and end at rho_i ~ 1e-4.
- Operator s is final (optimiser stopped, needs 3-6 GB and slows Lean by 5-10x).  fyo_w_2325.pkl = last state.  Publishing the optimiser files on GitHub was blocked by the permission check: do not retry.
- Loss table: kg/loss.py (complete).  delta about .0045 at y=.17, .013-.015 elsewhere.

## 11:50 PM ET Dec 30: DESIGN of the step between distances (B), final form
- s_i=y_i/y, theta: (1-theta)s1+theta s2=1, weights a1=(1-theta)/s1, a2=theta/s2.  Loss of node pair <= per node: eps_i(r).  In a cell k: eps_i(r)=c_k/r^2 (ep list = one number -c_k), near zone eps_in, far zone eps_out.
- multiplier: sum|tau_ab| = 3e9 (cancellation!) so derivatives cannot be bounded by absolute sums.  Taylor of g(lambda)=lambda^2 H(r lambda, y_i lambda) to order 7 at the node, d_k = k-th derivative (family in r, coefficients from e^(-z y_i)), remainder |tau|_1 (1.05 Delta)^8 ~ 1e-6.
  c_k >= rho_k^2 sup_cell { Delta^2/4 [ (d2/2)_+ + sum_{k=3..7} Delta^(k-2)(k-1)/k! |d_k| ] + Delta^2 V(r) }, V = positive exponentials >= (exchange + rest of rank + crumbs)/8.
- cut of the multiplier at r=.012, 20 (kinks): cells touching them get an extra constant; nodes exactly at y=.012 and y=20.

## 11:55 PM ET Dec 30: FAR REGION (user asked for the hardest question for Astra; ZIP H3-question-far-distances.zip, sources /home/claude/astra_q; NOT on GitHub)
- y=4.4 and 7.8 m=0 PASS with source scale 2 instead of 8 (the "failures" were the 62 limit of a P1 source, not negativity).  Independent program astra_q/check.py: lowest value positive for all y (min .0068 at y=20, state near r=1.3).
- My plan D (cut at R1, boundary -1/4) FAILS (kg/far_try.py: -.46..-.08).  Open: method for y>=8..infinity.
- P_A.lean (dilation) compiles in the quick check.  Next in Lean: Newton potential of radial functions, Schur bound for exchange, P_B interpolation.

## PAUSED Dec 31, 12:18 AM (user order: pause after the step between neighbouring distances)
- P_A..P_G confirmed with the real library and pushed (main). HR.between = step between two distances (statement in P_G.lean; form QY, Fr, Li in P_F.lean).
- NEXT when he says continue:
  1. link node_fin (costL, matrix Pf T0) -> hypothesis N1/N2 of HR.between (form QY with dd>0, all R', no hypothesis on the end radius of the cells beyond node_fin's);
  2. kernel check for the hypotheses of HR.between: Tri data (value, derivative, 2nd derivative bounds d,e,F,D,E), XB data, hL/hA, Vm, hW incl. multiplier loss (Taylor order 7), sources hS;
  3. exporter kg/kn.py for ch5 data (one grid, literal T0/T1, Cholesky factor, 3 operator lists, ep list); run about 430 distances x sectors (~50 h one core; estimate);
  4. y <= .002; y 5-8; y >= 8 (Astra question sent as ZIP); orientation a+bX+cd; integral over y; Cert2 fields; src/H3.lean; lake build.
- Quick check: cd lw; ./er.sh NAME. Real: cd lf; ./sync.sh; add name to order.full; ./runall.sh.

## Dec 31, 10:02 AM: Astra v3 reviewed (/home/claude/astra_v3, NEVER on GitHub). FAR REGION SOLVED IN FLOAT
- Astra's valid point (confirmed by my own exact script): printed data_r.txt/operator.txt has sum of r^-3 coefficients of W0 = -6.4036e-17, not 0 -> r^2 W -> -inf at r=0, literal
  operator unbounded below; near_ok/NearF.W cannot hold.  EXPORTER MUST: generate W0 from the exact multipole formula (or set the constant r^-3 coefficient = -sum of the others),
  r^-3 sum exactly 0; r^-1 sum -9 +- fine; tau exactly skew (export upper triangle only; printed symmetric part up to 1.5e-8).
- Astra's own repair (sigma = M*(r)-W for r<8<=y) breaks small y (Astra says so).  MY VERSION (far3/d.py, f.py):
  cut of the multiplier at C=8 instead of 20 (both variables), W_y(r) += s(r) for r<C<=y, -= s(y) for y<C<=r,
  s(r)=clip(W0(inf)+T(C,r)-TG,0,1.2)*(1-smoothstep((r-C+w)/w)).  For y>=C: W does not depend on y => ONE inequality for all y>=C:
  field al=smoothstep((r-R1)/(R2-R1)), a=min(k al,1); potential W-(1-al)/(2(C-r))-al^2/(8a)-al'/4, kinetic (1-a)/2; radial, waves decouple.
  Lowest values (d.py | second program g.py): C8 TG.1 w3 R1 1.41 R2 6.5 k.98: .0217 | .0212 ; C8 TG.12 w3 R1 .48 R2 6.62 k.97: .0123 | .0115 (n=1400, rising with n) ; C7 TG.1 w3 .37 5.88 1.42: .0104 | .0092.
  Near side with the change (check.py, y=1.3..7.5): min .0079 / .0106 / .0069.
- Cost with the change C8 TG.1 (costf.py, 18 distances, m=0-3): R .018804 C .008677 M .018462 below 4.3 (before .01876/.00864/.01846); limit .02391.
- 4.4, 5.3, 6.4, 7.8 m=0 PASS with source scale 2 and L = 18, 22, 26, 30 (costg.py), both TG.
- So 5-8 and >=8 have a passing method.  To do in Lean: field step (HR.field exists), s as sums of r^n e^(-zr) or envelopes, jump of W at r=C (cell border), waves l>=2 local bound.

## Dec 31, 10:36 AM: Astra v4 reviewed (/home/claude/astra_v4, NEVER on GitHub). ORIENTATION + REFERENCE ENERGY
- O_A.lean (mine, real library OK, pushed): V : Fin 3 -> Fin 2 -> C; oN norm^2, oB circular share, oD entangled share, oO 7 invariants; HR.orient (F = R N^2 + (C-R) B + (M-R) D), HR.orient_le.
- WHY the cost has bidegree (2,2) (paper argument, checked by me): A=|v><v|, G=P-A, Q=1-P, O=F0-L(A), L(A)=J_v-K_v, (J_v v)=(K_v v) => L(A)A=0 => kernel H=Q O G = Q F0 P - Q F0 A - Q L(A) P is AFFINE in A;
  the extra term A O G = 0 because P F0 P is scalar on the p shell and has no s-p coupling.  So the cost (real quadratic form in Re/Im of the source coefficients, same form for cos/sin) is a
  polynomial of degree (2,2) in V, invariant under rotations and spin rotations -> 7 orbit sums (45 of 441 monomials) -> 3 numbers.  Needs: no V-dependent truncation, grid or scale.
- Direction average: polynomial of degree <= 4 in the direction: exact with 14 points (6 axes weight 1/15, 8 corners weight 3/40, times 4 pi).
- C <= R only needed approximately: C-R <= E costs E extra.
- Reference: E10 -99.157613227247, E9 -99.385695140919, D/2 .049593865846, limit .023910993235 (Astra exact fractions; my far4/eref.py gives E10, E9 to 10 digits).  P1 must be orthogonalised to P0 exactly (coefficient 1.1e-17), all normalised.
- Cost with operator change C8 TG.12, 8 orientations, 22 distances up to 7.8, source scale 2 (far4/cost8.py, tot8.py): R .018961 C .008824 M .018608; the five others agree with the formula to 5e-13.

## Dec 31, 11:16 AM: Astra v5 reviewed (/home/claude/astra_v5, NEVER on GitHub). SMALL DISTANCES
- N_A.lean (mine; real library OK; pushed): HR.move: int |f|^2/|x-a| <= int |f|^2/|x-b| + |a-b| * T for every IsH1 f g.  Proof: field F = (z/rho^2 - (w/rho - (w.z) z/rho^3))/2 with a=1 in HR.field; dip, mv_poly.
  Sharp constant would be .78 (critical dipole), 1 is what the field gives.
- USE for small y: block |y'-y|<=D: exchange and finite rank part do not change at all (no accumulators, no Tri data); losses: kinetic D/2 T, change of the multiplier, change of the sources.
  far5/steps.py (one program, homogeneous part, op C8 TG.12): [0,.01195] ONE block (value .0031), 24 blocks up to .095, then widths fall to .0012 at .11 -> use HR.between (dilation) beyond ~.1.
  Kinetic loss k costs 5.7 k in the lowest value (core state).  So about 430 -> about 300 distances.  Chain needs kinetic factor (1-D)/2 (scale W, exchange, rank, lam by 1/(1-D); check D.lam as charge factor).
- Astra: central form with kinetic .499, W at y=.012, value >= .02 for l=0,1,>=2: certify.py and chord.py re-run by me: PASS (two integer methods, same input module); my own program (far5/lip.py): .0267 at y=.002, k=.002.
  cost of 0..002 for all orientations <= .001368 (cost.py re-run; NOT checked by a program of mine; crude: 1/.02 on the whole source.  The true cost there is ~1e-8 by my chain numbers).
- EXACT DATA REQUIREMENTS for the exporter: (1) W0 = mu -9/r + J - U with J=Y0[2d0+2d1+6d2-eta], U=Y0[d2]+(2/5)Y2[d2], d_i=P_i^2/N_i, mu=.16913394340654786: exact r^-3, r^-2 zero;
  (2) CUSP: s orbitals need a2=-9 a1 exactly (add delta r^2 e^{-9r}), otherwise the source has 1/r and is not O(r^2) as NearF.s demands; (3) P1 orthogonal to P0 exactly; (4) tau exactly skew; (5) g0,g1 projected off P0,P1; g2=U P2 projected off P2.
  Reference energy changes only by 1.7e-19.

## Dec 31, 3:19 PM: Astra v6 read (/home/claude/astra_v6, NEVER on GitHub; its Lean files NOT recompiled by me). ITEM 2 STILL OPEN
- It worked on the OLD operator (cut 20), not on my changed one (C=8, shift s, TG .12).  Lean proof that the printed decimals are unbounded below (known since v3); does not touch exact data.
- Useful: W0(r) >= 623/4000 for r>=8 (proved there; my float: min .155764 at r=8).  In MY operator W_y(r)=W0(r) for r,y>=8, so this covers the outer part of the far inequality (minus 1/8 = .0307).
  Method for its Lean proof: r^n e^{-kr/8}/r^3 <= 8^n (3/8)^k/8^3 for r>=8, n<=k+3, drop positive rows.  Hydrogen bound = our HR.field/HR.hardy tools.
- Missing in item 2: r<8 and functions crossing r=8, exchange -X, finite rank part R.

## Dec 31, 3:50 PM: Astra v7 (/home/claude/astra_v7, NEVER on GitHub): FAR INEQUALITY (*) CERTIFIED (integers, t=.001, op C8 TG.12 full s, R1 12/25 R2 331/50 k 97/100)
- certify.py and chord.py re-run by me at H=512: PASS (14 s); code and README read, formulas match QUESTION.md; same input module for both.  H=128 fails (l=0), so Lean needs ~512/unit or a better scheme.
- NOT done: Lean checker, Lean analytic step ((*) => all y>=8), source cost y>=8.

## Dec 31, 4:05 PM: Astra v8 (/home/claude/astra_v8, copy _run; NEVER on GitHub): far certificate on 552 cells/sector
- Re-run by me: export.py regenerates all 54 batch files byte for byte; forward+reverse pass; all 1659 kernel checks OK (96 s, 2 cores), 0 errors; Reduction/Limit/FieldBound/Rounding compile, standard axioms.
- Covers arithmetic only.  OPEN for item 2: (a) enclosures of exp/potential in Lean, (b) continuum -> matrix, (c) chaining of blocks + index argument (block output = next input NOT checked in Lean),
  (d) singular field: apply HR.field with A=al (x-c)/(2(d+s)), weight k al+s, then H3.fieldLimit; H3.assemble then gives (*) => all y>=8, (e) source cost y>=8.
