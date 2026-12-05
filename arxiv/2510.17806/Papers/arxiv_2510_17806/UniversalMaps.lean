module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17806.ArbitraryOrderMaps

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Edelman Universal Discrete Convolution Maps and Joint Luchko Dynamics Witness

Formalizes the reduction of first-order and arbitrary-order general fractional nonlocal mappings to
Mark Edelman's universal discrete convolution map from Section 6 ("Conclusion") of Vasily E.
Tarasov, *General Fractional Dynamics*, arXiv:2510.17806v1, together with a joint intended-domain
non-vacuity theorem for nonlinear second-order Luchko kicked dynamics, under standard Lean axioms:
1. **Edelman's rescaled kick nonlinearity and universal discrete convolution map (`edelmanG0`,
   `universalDiscreteMap`, `sum_eq_universalDiscreteMap`,
   `kickedLimitSeq_eq_universalDiscreteMap`)**:
   $$G^0(x) := -\lambda\,T\,\mathcal{G}(x), \qquad
     X_n = X_0 - \sum_{k=1}^{n-1} U(n - k)\,G^0(X_k),$$
   identifying every autonomous cumulative pre-kick convolution sum with a discrete convolution in
   Edelman's canonical form.
2. **First-order GFD and GFI universal map representations (`kickedCaputo_eq_universalDiscreteMap`,
   `kickedRL_eq_universalDiscreteMap`, `kickedGFI_eq_universalDiscreteMap`)**: reductions of the
   kicked Caputo GFD, Riemann–Liouville GFD, and GFI pre-kick sequences to `universalDiscreteMap`
   with discrete kernels $U(m) = M(m T)$ and $U(m) = K^{(1)}(m T)$.
3. **Arbitrary-order GFI, Riemann–Liouville GFD, and Caputo GFD universal map representations
   (`kickedGFIOrd_eq_universalDiscreteMap`, `kickedRLOrd_eq_universalDiscreteMap`,
   `kickedRLOrd_momP_eq_universalDiscreteMap`, `kickedRLOrd_momP_sub_poly_eq_universalDiscreteMap`,
   `kickedCaputoOrd_eq_universalDiscreteMap`, `kickedCaputoOrd_momPStar_eq_universalDiscreteMap`,
   `kickedCaputoOrd_momPStar_sub_poly_eq_universalDiscreteMap`)**: discrete-convolution reductions
   for $V_{k, m}$, $X_m$, $P_{k, m}$, and $P^*_{k, m}$ across all orders $n \ge 1$ and $k < n$.
4. **Joint intended-domain non-vacuity witness
   (`exists_nonlinear_luchkoPair_two_distributional_and_nonlocalMap`)**: constructs the canonical
   second-order Luchko pair $(M, K) = (h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ with nonlinear
   autonomous kick forcing $\mathcal{G}(t, x) = 1 + x^2$ and global causal trajectory
   $X_\epsilon = \mathrm{causalKickedTrajectory}\ 0\ 1\ 1\ \mathcal{G}\ M\ \epsilon$, proving
   jointly second-order distributional solvability on $\mathcal{D}'((0, s), \mathbb{R})$, exact
   inter-kick satisfaction of `kickedRLSolution`, pre-kick convergence as $\epsilon \to 0^+$,
   satisfaction of both the $\Omega_{(M)}$ nonlocal discrete map and `universalDiscreteMap`, and
   strictly nonlinear state feedback.

## Main declarations

- `Papers.«arxiv-2510.17806».edelmanG0`, `Papers.«arxiv-2510.17806».universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».sum_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedLimitSeq_eq_universalDiscreteMap`.
- `Papers.«arxiv-2510.17806».kickedCaputo_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedRL_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedGFI_eq_universalDiscreteMap`.
- `Papers.«arxiv-2510.17806».kickedGFIOrd_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_sub_poly_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_momPStar_eq_universalDiscreteMap`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_momPStar_sub_poly_eq_universalDiscreteMap`.
- `Papers.«arxiv-2510.17806».exists_nonlinear_luchkoPair_two_distributional_and_nonlocalMap`,
  `Papers.«arxiv-2510.17806».exists_nonlinear_caputo_luchkoPair_two_with_momentum_and_nonlocalMap`.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 6,
  lines 1818–1901):
  - `\eqref{Universal}` and unnumbered kernel/nonlinearity equations (lines 1840–1862):
    `edelmanG0`, `universalDiscreteMap`, `sum_eq_universalDiscreteMap`,
    `kickedLimitSeq_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th2-5b}` (lines 1828–1831): `kickedCaputo_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th3-5b}` (lines 1832–1835): `kickedRL_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th6-5b}` (lines 1836–1839): `kickedGFI_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th10-7b-Conclusion}` (lines 1868–1872): `kickedGFIOrd_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th11-9a-Conclusion}` (lines 1873–1876): `kickedRLOrd_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th11-9b-Conclusion}` (lines 1877–1883):
    `kickedRLOrd_momP_eq_universalDiscreteMap`,
    `kickedRLOrd_momP_sub_poly_eq_universalDiscreteMap`.
  - `\eqref{Proof-Th12-9-Conclusion}` (lines 1884–1890):
    `kickedCaputoOrd_eq_universalDiscreteMap`,
    `kickedCaputoOrd_momPStar_eq_universalDiscreteMap`,
    `kickedCaputoOrd_momPStar_sub_poly_eq_universalDiscreteMap`.
-/

public section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Nat Real Topology

namespace Papers.arxiv_2510_17806

private lemma continuousAt_uncurry_snd {G0 : ℝ → ℝ} {t x : ℝ} (h : ContinuousAt G0 x) :
    ContinuousAt (uncurry fun (_ : ℝ) y ↦ G0 y) (t, x) :=
  ContinuousAt.comp (g := G0) (f := Prod.snd) h continuousAt_snd

/-! ### Edelman's Rescaled Kick Function and Universal Discrete Convolution Map -/

/-- Edelman's rescaled autonomous kick nonlinearity
$G^0(x) := -\lambda\,T\,\mathcal{G}(x)$. -/
def edelmanG0 (lam T : ℝ) (G0 : ℝ → ℝ) (x : ℝ) : ℝ :=
  -lam * T * G0 x

/-- Definitional unfolding of `edelmanG0`. -/
lemma edelmanG0_def (lam T : ℝ) (G0 : ℝ → ℝ) (x : ℝ) :
    edelmanG0 lam T G0 x = -lam * T * G0 x := by rfl

/-- Evaluation simp lemma for `edelmanG0`. -/
@[simp, grind =] theorem edelmanG0_apply (lam T : ℝ) (G0 : ℝ → ℝ) (x : ℝ) :
    edelmanG0 lam T G0 x = -lam * T * G0 x := by rfl

/-- Edelman's universal discrete convolution map
$$X_n = X_0 - \sum_{k=1}^{n-1} U(n - k)\,G^0(X_k)$$
with initial offset $X_0 \in \mathbb{R}$, discrete memory kernel $U : \mathbb{N} \to \mathbb{R}$,
and nonlinearity $G^0 : \mathbb{R} \to \mathbb{R}$. -/
def universalDiscreteMap (X0 : ℝ) (U : ℕ → ℝ) (G0 : ℝ → ℝ) (X_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  X0 - ∑ k ∈ Finset.Icc 1 (n - 1), U (n - k) * G0 (X_seq k)

/-- Definitional unfolding of `universalDiscreteMap`. -/
lemma universalDiscreteMap_def (X0 : ℝ) (U : ℕ → ℝ) (G0 : ℝ → ℝ) (X_seq : ℕ → ℝ) (n : ℕ) :
    universalDiscreteMap X0 U G0 X_seq n =
      X0 - ∑ k ∈ Finset.Icc 1 (n - 1), U (n - k) * G0 (X_seq k) := by rfl

/-- Before the first kick ($n \le 1$), `universalDiscreteMap` evaluates to the initial offset
$X_0$. -/
@[simp, grind =] theorem universalDiscreteMap_of_le_one (X0 : ℝ) (U : ℕ → ℝ) (G0 : ℝ → ℝ)
    (X_seq : ℕ → ℝ) {n : ℕ} (hn : n ≤ 1) :
    universalDiscreteMap X0 U G0 X_seq n = X0 := by
  have hsub : n - 1 = 0 := by omega
  simp [universalDiscreteMap_def, hsub]

/-- Algebraic equivalence rewriting any autonomous cumulative kick convolution sum
$X_0 + \lambda\,T \sum_{k=1}^{n-1} W((n - k) T)\,\mathcal{G}_0(X_k)$ as Edelman's universal discrete
convolution map with $U(d) = W(d T)$ and $G^0 = \mathrm{edelmanG0}\ \lambda\ T\ \mathcal{G}_0$. -/
theorem sum_eq_universalDiscreteMap (X0 T lam : ℝ) (W : ℝ → ℝ) (G0 : ℝ → ℝ)
    (X_seq : ℕ → ℝ) (n : ℕ) :
    X0 + lam * T * (∑ k ∈ Finset.Icc 1 (n - 1),
        W (((n - k : ℕ) : ℝ) * T) * G0 (X_seq k)) =
      universalDiscreteMap X0 (fun d ↦ W ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq n := by
  rw [universalDiscreteMap_def, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edelmanG0_def]
  ring

/-- For any autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$, the recursive pre-kick limit
sequence `kickedLimitSeq` satisfies Edelman's universal discrete convolution map at every step
$n \in \mathbb{N}$. -/
theorem kickedLimitSeq_eq_universalDiscreteMap (X0 T lam : ℝ) (W : ℝ → ℝ) (G0 : ℝ → ℝ) (n : ℕ) :
    let X_seq := kickedLimitSeq X0 T lam (fun _ x ↦ G0 x) W
    X_seq n =
      universalDiscreteMap X0 (fun d ↦ W ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq n := by
  intro X_seq
  have happ := kickedLimitSeq_apply X0 T lam (fun _ x ↦ G0 x) W n
  dsimp only [X_seq]
  rw [happ, sum_eq_universalDiscreteMap]

/-! ### First-Order Nonlocal Mappings in Universal Discrete Convolution Form -/

/-- **Universal discrete convolution representation of the kicked Caputo general fractional
differential mapping**: for autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$, the pre-kick
limit sequence $X_n$ satisfies
$$X_n = X_0 - \sum_{k=1}^{n-1} M((n - k) T)\,G^0(X_k)$$
with $G^0(x) = -\lambda\,T\,\mathcal{G}_0(x)$. -/
theorem kickedCaputo_eq_universalDiscreteMap {X0 T lam : ℝ} {G0 : ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedCaputoSolution X0 T lam (fun _ x ↦ G0 x) M (X_eps eps) eps (n - 1)
          (kickTime T eps n))
    (hlim_n : Tendsto (fun eps ↦ X_eps eps (kickTime T eps n)) (𝓝[>] 0) (𝓝 (X_seq n)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (n - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG0 : ∀ k ∈ Finset.Icc 1 (n - 1), ContinuousAt G0 (X_seq k)) :
    X_seq n =
      universalDiscreteMap X0 (fun d ↦ M ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq n := by
  have hlim := kickedCaputo_limit_eq (G := fun _ x ↦ G0 x) heq hlim_n hlim_k fun k hk ↦
    continuousAt_uncurry_snd (hG0 k hk)
  rw [hlim, sum_eq_universalDiscreteMap]

/-- **Universal discrete convolution representation of the kicked Riemann–Liouville general
fractional differential mapping**: for autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$,
the pre-kick limit sequence $X_n$ satisfies `universalDiscreteMap` with initial offset $X_0 = 0$
and discrete kernel $U(d) = M(d T)$. -/
theorem kickedRL_eq_universalDiscreteMap {T lam : ℝ} {G0 : ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedRLSolution T lam (fun _ x ↦ G0 x) M (X_eps eps) eps (n - 1) (kickTime T eps n))
    (hlim_n : Tendsto (fun eps ↦ X_eps eps (kickTime T eps n)) (𝓝[>] 0) (𝓝 (X_seq n)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (n - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG0 : ∀ k ∈ Finset.Icc 1 (n - 1), ContinuousAt G0 (X_seq k)) :
    X_seq n =
      universalDiscreteMap 0 (fun d ↦ M ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq n := by
  have hlim := kickedRL_limit_eq (G := fun _ x ↦ G0 x) heq hlim_n hlim_k fun k hk ↦
    continuousAt_uncurry_snd (hG0 k hk)
  rw [hlim, ← zero_add (lam * T * _), sum_eq_universalDiscreteMap]

/-- **Universal discrete convolution representation of the kicked general fractional integral
mapping**: for autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$, the pre-kick limit
sequence $X_n$ satisfies `universalDiscreteMap` with initial offset $X_0 = 0$ and discrete kernel
$U(d) = K^{(1)}(d T)$. -/
theorem kickedGFI_eq_universalDiscreteMap {T lam : ℝ} {G0 : ℝ → ℝ} {K : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedGFISolution T lam (fun _ x ↦ G0 x) K (X_eps eps) eps (n - 1) (kickTime T eps n))
    (hlim_n : Tendsto (fun eps ↦ X_eps eps (kickTime T eps n)) (𝓝[>] 0) (𝓝 (X_seq n)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (n - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG0 : ∀ k ∈ Finset.Icc 1 (n - 1), ContinuousAt G0 (X_seq k)) :
    X_seq n =
      universalDiscreteMap 0 (fun d ↦ deriv K ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq n := by
  have hlim := kickedGFI_limit_eq (G := fun _ x ↦ G0 x) heq hlim_n hlim_k fun k hk ↦
    continuousAt_uncurry_snd (hG0 k hk)
  rw [hlim, ← zero_add (lam * T * _), sum_eq_universalDiscreteMap]

/-! ### Arbitrary-Order Nonlocal Mappings in Universal Discrete Convolution Form -/

/-- **Universal discrete convolution representation for the arbitrary-order kicked GFI momentum
$V_{k, m}$** ($r = n - k$): for autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$,
$$V_{k, m} = -\sum_{j=1}^{m-1} K^{(r)}((m - j) T)\,G^0(X_j).$$ -/
theorem kickedGFIOrd_eq_universalDiscreteMap {r : ℕ} {T lam : ℝ} {G0 : ℝ → ℝ} {K : ℝ → ℝ}
    {V_eps X_eps : ℝ → ℝ → ℝ} {V_seq X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      V_eps eps (kickTime T eps m) =
        kickedGFISolutionOrd r T lam (fun _ x ↦ G0 x) K (X_eps eps) eps (m - 1)
          (kickTime T eps m))
    (hlim_Vm : Tendsto (fun eps ↦ V_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (V_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    V_seq m =
      universalDiscreteMap 0 (fun d ↦ _root_.iteratedDeriv r K ((d : ℝ) * T))
        (edelmanG0 lam T G0) X_seq m := by
  have hlim := kickedGFIOrd_limit_eq (G := fun _ x ↦ G0 x) heq hlim_Vm hlim_Xj fun j hj ↦
    continuousAt_uncurry_snd (hG0 j hj)
  rw [hlim, ← zero_add (lam * T * _), sum_eq_universalDiscreteMap]

/-- **Universal discrete convolution representation for $X_m$ under the arbitrary-order kicked
Riemann–Liouville GFD equation**: for autonomous forcing $\mathcal{G}(t, x) = \mathcal{G}_0(x)$,
$$X_m = -\sum_{j=1}^{m-1} M((m - j) T)\,G^0(X_j).$$ -/
theorem kickedRLOrd_eq_universalDiscreteMap {T lam : ℝ} {G0 : ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedRLSolution T lam (fun _ x ↦ G0 x) M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_m : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_j : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    X_seq m =
      universalDiscreteMap 0 (fun d ↦ M ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq m :=
  kickedRL_eq_universalDiscreteMap heq hlim_m hlim_j hG0

/-- **Universal discrete convolution representation for the generalized Riemann–Liouville momentum
$P_{k, m}$** ($1 \le k < n$, $m \ge 1$, $T > 0$): for autonomous forcing
$\mathcal{G}(t, x) = \mathcal{G}_0(x)$, $P_{k, m}$ equals `universalDiscreteMap` with polynomial
drift $\sum_{j=0}^{n-k-1} P_k^{(j)}(0)\,h_{j+1}(m T)$ and discrete kernel $U(d) = h_{n-k}(d T)$. -/
theorem kickedRLOrd_momP_eq_universalDiscreteMap {n k : ℕ} {initP : ℕ → ℝ} {T lam : ℝ}
    {G0 : ℝ → ℝ} {P_eps X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      P_eps eps (kickTime T eps m) =
        kickedPolyKernelSolution (n - k) initP T lam (fun _ x ↦ G0 x)
          (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ P_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (P_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    P_seq m =
      universalDiscreteMap
        (∑ j ∈ Finset.range (n - k), initP j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T))
        (fun d ↦ powerKernel ((n - k : ℕ) : ℝ) ((d : ℝ) * T))
        (edelmanG0 lam T G0) X_seq m := by
  have hlim := kickedRLOrd_momP_limit_eq (G := fun _ x ↦ G0 x) hm hT heq hlim_Pm hlim_Xj
    fun j hj ↦ continuousAt_uncurry_snd (hG0 j hj)
  rw [hlim, sum_eq_universalDiscreteMap]

/-- Subtracting the initial-value polynomial drift from $P_{k, m}$ isolates the homogeneous
universal discrete convolution map with kernel $U(d) = h_{n-k}(d T)$:
$$P_{k, m} - \sum_{j=0}^{n-k-1} P_k^{(j)}(0)\,h_{j+1}(m T) =
  -\sum_{j=1}^{m-1} h_{n-k}((m - j) T)\,G^0(X_j).$$ -/
theorem kickedRLOrd_momP_sub_poly_eq_universalDiscreteMap {n k : ℕ} {initP : ℕ → ℝ} {T lam : ℝ}
    {G0 : ℝ → ℝ} {P_eps X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      P_eps eps (kickTime T eps m) =
        kickedPolyKernelSolution (n - k) initP T lam (fun _ x ↦ G0 x)
          (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ P_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (P_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    P_seq m -
        (∑ j ∈ Finset.range (n - k), initP j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) =
      universalDiscreteMap 0 (fun d ↦ powerKernel ((n - k : ℕ) : ℝ) ((d : ℝ) * T))
        (edelmanG0 lam T G0) X_seq m := by
  have hP := kickedRLOrd_momP_eq_universalDiscreteMap hm hT heq hlim_Pm hlim_Xj hG0
  rw [hP, universalDiscreteMap_def, universalDiscreteMap_def]
  ring

/-- **Universal discrete convolution representation for $X_m$ under the arbitrary-order kicked
Caputo GFD equation** ($m \ge 1$, $T > 0$): for autonomous forcing
$\mathcal{G}(t, x) = \mathcal{G}_0(x)$, $X_m$ equals `universalDiscreteMap` with initial-derivative
polynomial drift $\sum_{j=0}^{n-1} X^{(j)}(0)\,h_{j+1}(m T)$ and discrete kernel $U(d) = M(d T)$. -/
theorem kickedCaputoOrd_eq_universalDiscreteMap {n : ℕ} {initX : ℕ → ℝ} {T lam : ℝ}
    {G0 : ℝ → ℝ} {M : ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedPolyKernelSolution n initX T lam (fun _ x ↦ G0 x) M (X_eps eps) eps (m - 1)
          (kickTime T eps m))
    (hlim_Xm : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    X_seq m =
      universalDiscreteMap
        (∑ j ∈ Finset.range n, initX j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T))
        (fun d ↦ M ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq m := by
  have hlim := kickedCaputoOrd_limit_eq (G := fun _ x ↦ G0 x) hm hT heq hlim_Xm hlim_Xj
    fun j hj ↦ continuousAt_uncurry_snd (hG0 j hj)
  rw [hlim, sum_eq_universalDiscreteMap]

/-- **Universal discrete convolution representation for the generalized differential momentum
$P^*_{k, m}$** ($k < n$, $m \ge 1$, $T > 0$): for autonomous forcing
$\mathcal{G}(t, x) = \mathcal{G}_0(x)$, $P^*_{k, m}$ equals `universalDiscreteMap` with polynomial
drift $\sum_{j=0}^{n-k-1} (P^*_k)^{(j)}(0)\,h_{j+1}(m T)$ and discrete kernel
$U(d) = M_{n-k}(d T)$. -/
theorem kickedCaputoOrd_momPStar_eq_universalDiscreteMap {n k : ℕ} {initPStar : ℕ → ℝ} {T lam : ℝ}
    {G0 : ℝ → ℝ} {μ : ℝ → ℝ} {PStar_eps X_eps : ℝ → ℝ → ℝ} {PStar_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      PStar_eps eps (kickTime T eps m) =
        kickedPolyKernelSolution (n - k) initPStar T lam (fun _ x ↦ G0 x)
          (luchkoKernel (n - k) μ) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ PStar_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (PStar_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    PStar_seq m =
      universalDiscreteMap
        (∑ j ∈ Finset.range (n - k), initPStar j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T))
        (fun d ↦ luchkoKernel (n - k) μ ((d : ℝ) * T))
        (edelmanG0 lam T G0) X_seq m := by
  have hlim := kickedCaputoOrd_momPStar_limit_eq (G := fun _ x ↦ G0 x) hm hT heq hlim_Pm hlim_Xj
    fun j hj ↦ continuousAt_uncurry_snd (hG0 j hj)
  rw [hlim, sum_eq_universalDiscreteMap]

/-- Subtracting the initial-derivative polynomial drift from $P^*_{k, m}$ isolates the homogeneous
universal discrete convolution map with kernel $U(d) = M_{n-k}(d T)$:
$$P^*_{k, m} - \sum_{j=0}^{n-k-1} (P^*_k)^{(j)}(0)\,h_{j+1}(m T) =
  -\sum_{j=1}^{m-1} M_{n-k}((m - j) T)\,G^0(X_j).$$ -/
theorem kickedCaputoOrd_momPStar_sub_poly_eq_universalDiscreteMap {n k : ℕ} {initPStar : ℕ → ℝ}
    {T lam : ℝ} {G0 : ℝ → ℝ} {μ : ℝ → ℝ} {PStar_eps X_eps : ℝ → ℝ → ℝ}
    {PStar_seq X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      PStar_eps eps (kickTime T eps m) =
        kickedPolyKernelSolution (n - k) initPStar T lam (fun _ x ↦ G0 x)
          (luchkoKernel (n - k) μ) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ PStar_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (PStar_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG0 : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt G0 (X_seq j)) :
    PStar_seq m -
        (∑ j ∈ Finset.range (n - k),
          initPStar j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) =
      universalDiscreteMap 0 (fun d ↦ luchkoKernel (n - k) μ ((d : ℝ) * T))
        (edelmanG0 lam T G0) X_seq m := by
  have hP := kickedCaputoOrd_momPStar_eq_universalDiscreteMap hm hT heq hlim_Pm hlim_Xj hG0
  rw [hP, universalDiscreteMap_def, universalDiscreteMap_def]
  ring

/-! ### Joint Intended-Domain Non-Vacuity Witness on $\mathcal{L}_{2, 0}$ -/

/-- **Joint intended-domain non-vacuity theorem for nonlinear second-order general fractional
dynamics**: there exist a genuine second-order Luchko kernel pair $(M, K) = (h_{3/2}, h_{1/2}) \in
\mathcal{L}_{2, 0}$ smooth on $(0, \infty)$, period $T > 0$, amplitude $\lambda > 0$, jointly
continuous nonlinear kick forcing $\mathcal{G}(t, x) = 1 + x^2$, causal continuous-time trajectories
$X_\epsilon : \mathbb{R} \to \mathbb{R}$, and discrete pre-kick limit sequence $X_{\mathrm{seq}} :
\mathbb{N} \to \mathbb{R}$ jointly satisfying:
1. $(M, K) \in \mathcal{L}_{2, 0}$ with $M, K \in C^\infty(0, \infty)$;
2. for every $0 < \epsilon < T$, $m \in \mathbb{N}$, and $s \le (m + 1) T - \epsilon$,
   $\partial_t (\partial_t (K * X_\epsilon)) = \mathrm{kickedImpulseDist}\ s\ T\ \lambda\
   \mathcal{G}\ X_\epsilon\ \epsilon$ in $\mathcal{D}'((0, s), \mathbb{R})$;
3. for every $0 < \epsilon < T$, $m \in \mathbb{N}$, and $t \in (m T - \epsilon, (m + 1) T -
   \epsilon]$, $X_\epsilon(t) = \mathrm{kickedRLSolution}\ T\ \lambda\ \mathcal{G}\ M\ X_\epsilon\
   \epsilon\ m\ t$;
4. at every kick index $m \ge 1$, $\lim_{\epsilon \to 0^+} X_\epsilon(m T - \epsilon) =
   X_{\mathrm{seq}}(m)$;
5. at every step $m \ge 1$, $X_{\mathrm{seq}}$ satisfies both the $\Omega_{(M)}$ nonlocal discrete
   mapping and Edelman's `universalDiscreteMap`; and
6. the trajectory exhibits genuine nonlinear state feedback:
   $X_{\mathrm{seq}}(1) = 0$, $X_{\mathrm{seq}}(2) = M(T) > 0$, and
   $X_{\mathrm{seq}}(3) = M(2 T) + M(T)(1 + M(T)^2) > M(2 T) + M(T)$. -/
theorem exists_nonlinear_luchkoPair_two_distributional_and_nonlocalMap :
    ∃ (M K : ℝ → ℝ) (T lam : ℝ) (G0 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
      (X_eps : ℝ → ℝ → ℝ) (X_seq : ℕ → ℝ),
      IsLuchkoPair 2 M K ∧
      ContDiffOn ℝ ∞ M (Ioi 0) ∧
      ContDiffOn ℝ ∞ K (Ioi 0) ∧
      0 < T ∧ 0 < lam ∧
      (∀ t x, G t x = G0 x) ∧
      Continuous (uncurry G) ∧
      (∀ (eps : ℝ) (m : ℕ) (s : ℝ),
        0 < eps → eps < T → s ≤ ((m + 1 : ℕ) : ℝ) * T - eps →
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
            (Distribution.ofFun (openIoo 0 s) (laplaceConv K (X_eps eps)) volume ⊤)) =
          kickedImpulseDist s T lam G (X_eps eps) eps) ∧
      (∀ (eps : ℝ) (m : ℕ) (t : ℝ),
        (m : ℝ) * T - eps < t → t ≤ ((m + 1 : ℕ) : ℝ) * T - eps →
        X_eps eps t = kickedRLSolution T lam G M (X_eps eps) eps m t) ∧
      (∀ m : ℕ, 1 ≤ m →
        Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m))) ∧
      (∀ m : ℕ, 1 ≤ m →
        X_seq (m + 1) =
          X_seq m + lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
            lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
              omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j)) ∧
      (∀ m : ℕ,
        X_seq m =
          universalDiscreteMap 0 (fun d ↦ M ((d : ℝ) * T)) (edelmanG0 lam T G0) X_seq m) ∧
      X_seq 1 = 0 ∧
      X_seq 2 = M T ∧ 0 < X_seq 2 ∧
      X_seq 3 = M (2 * T) + M T * (1 + M T ^ 2) ∧
      M (2 * T) + M T < X_seq 3 := by
  let M : ℝ → ℝ := powerKernel (3 / 2)
  let K : ℝ → ℝ := powerKernel (1 / 2)
  let G0 : ℝ → ℝ := fun x ↦ 1 + x ^ 2
  let G : ℝ → ℝ → ℝ := fun _ x ↦ G0 x
  let X_eps : ℝ → ℝ → ℝ := causalKickedTrajectory 0 1 1 G M
  let X_seq : ℕ → ℝ := kickedLimitSeq 0 1 1 G M
  have hMK : IsLuchkoPair 2 M K := by
    have hpair :=
      isLuchkoPair_powerKernel (n := 2) (α := 1 / 2) (by omega) (by norm_num) (by norm_num)
    rwa [show ((2 : ℕ) : ℝ) - 1 + 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpair
  have hG_cont : Continuous (uncurry G) :=
    continuous_const.add (continuous_snd.pow 2)
  have hM1_pos : 0 < M 1 := by
    dsimp [M]
    rw [powerKernel_def, Real.one_rpow]
    exact div_pos zero_lt_one (Real.Gamma_pos_of_pos (by norm_num))
  have hX1 : X_seq 1 = 0 := kickedLimitSeq_one 0 1 1 G M
  have hX2 : X_seq 2 = M 1 := by
    dsimp [X_seq]
    rw [kickedLimitSeq_apply]
    simp [G, G0]
  have hX3 : X_seq 3 = M 2 + M 1 * (1 + M 1 ^ 2) := by
    have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    dsimp [X_seq]
    rw [kickedLimitSeq_apply, show (3 - 1 : ℕ) = 2 by rfl, hIcc2]
    norm_num [G, G0, show kickedLimitSeq 0 1 1 G M 1 = 0 from hX1,
      show kickedLimitSeq 0 1 1 G M 2 = M 1 from hX2]
  refine ⟨M, K, 1, 1, G0, G, X_eps, X_seq, hMK,
    contDiffOn_powerKernel_Ioi (3 / 2), contDiffOn_powerKernel_Ioi (1 / 2),
    zero_lt_one, zero_lt_one, fun _ _ ↦ rfl, hG_cont, ?_, ?_, ?_, ?_, ?_,
    hX1, ?_, ?_, ?_, ?_⟩
  · intro eps m s heps0 hepsT hsm1
    exact lineDerivOp_two_ofFun_laplaceConv_causalKickedTrajectory hMK zero_lt_one heps0 hepsT hsm1
  · intro eps m t ht_gt ht_le
    exact causalKickedTrajectory_zero_eq_kickedRLSolution zero_lt_one ht_gt ht_le
  · intro m hm
    exact tendsto_causalKickedTrajectory_kickTime zero_lt_one hm hG_cont
  · intro m hm
    have hmap := kickedLimitSeq_nonlocalMap 0 1 1 G M hm
    dsimp only [X_seq]
    rw [hmap]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1)
    rw [omegaKernel_nat_sub M 1 hjm]
  · intro m
    exact kickedLimitSeq_eq_universalDiscreteMap 0 1 1 M G0 m
  · simpa using hX2
  · rw [hX2]
    exact hM1_pos
  · simpa using hX3
  · rw [hX3, mul_one]
    have hcube : 0 < M 1 * M 1 ^ 2 := mul_pos hM1_pos (sq_pos_of_pos hM1_pos)
    linarith

/-- **Joint intended-domain non-vacuity theorem for nonlinear second-order Caputo dynamics with
nonzero initial traces and generalized differential momentum $P^*_1$**: on the canonical Sonin pair
$(\mu, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with $M = M_2 = \{1\} * \mu \in \mathcal{L}_{2,
0}$, nonzero initial traces `initX 0 = 1`, `initX 1 = 2`, period $T = 1$, amplitude $\lambda = 1$,
and nonlinear autonomous forcing $\mathcal{G}(t, x) = 1 + x^2$, the causal trajectory
$X_\epsilon = \mathrm{causalPolyKickedTrajectory}\ 2\ \mathrm{initX}\ 1\ 1\ \mathcal{G}\ M\
\epsilon$ jointly satisfies:
1. $(M, K) \in \mathcal{L}_{2, 0}$ via `isLuchkoPair_luchkoKernel`;
2. the second-order Caputo distributional equation
   $\partial_t^2 (K * (X_\epsilon - \mathrm{initPoly}\ 2\ \mathrm{initX})) =
   \mathrm{kickedImpulseDist}$ on $\mathcal{D}'((0, s), \mathbb{R})$;
3. inter-kick identities for both $X_\epsilon$ and its generalized momentum
   $P^*_1 = \mathrm{genMomPStar}\ 1\ X_\epsilon$;
4. pre-kick convergence of both $X_\epsilon$ and $P^*_1$ as $\epsilon \to 0^+$;
5. the arbitrary-order Caputo nonlocal discrete mappings for both $X_{m+1}$ and $P^*_{1, m+1}$; and
6. nontrivial initial polynomial drift $X_{\mathrm{seq}}(1) = 3 \ne 0$ and strictly nonlinear state
   feedback at $m = 2$. -/
theorem exists_nonlinear_caputo_luchkoPair_two_with_momentum_and_nonlocalMap :
    ∃ (μ M K : ℝ → ℝ) (initX : ℕ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
      (X_eps : ℝ → ℝ → ℝ) (PStar_pre : ℝ → ℕ → ℝ) (X_seq PStar_seq : ℕ → ℝ),
      IsSoninPair μ K ∧
      M = luchkoKernel 2 μ ∧
      IsLuchkoPair 2 M K ∧
      0 < T ∧ 0 < lam ∧ initX 0 ≠ 0 ∧ initX 1 ≠ 0 ∧
      Continuous (uncurry G) ∧
      (∀ (eps : ℝ) (r : ℕ) (s : ℝ),
        0 < eps → eps < T → s ≤ kickTime T eps (r + 1) →
        (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[2]
            (Distribution.ofFun (openIoo 0 s)
              (laplaceConv K (fun τ ↦ X_eps eps τ - initPoly 2 initX τ)) volume ⊤) =
          kickedImpulseDist s T lam G (X_eps eps) eps) ∧
      (∀ (eps : ℝ) (r : ℕ) (t : ℝ),
        0 < t → t ∈ Ioo (kickTime T eps r) (kickTime T eps (r + 1)) →
        X_eps eps t = kickedPolyKernelSolution 2 initX T lam G M (X_eps eps) eps r t ∧
        genMomPStar 1 (X_eps eps) t =
          kickedPolyKernelSolution 1 (fun i ↦ initX (i + 1)) T lam G
            (luchkoKernel 1 μ) (X_eps eps) eps r t) ∧
      (∀ m : ℕ, 1 ≤ m →
        Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m))) ∧
      (∀ (eps : ℝ) (j : ℕ), 0 < eps → eps < T → 1 ≤ j →
        Tendsto (genMomPStar 1 (X_eps eps)) (𝓝[<] (kickTime T eps j)) (𝓝 (PStar_pre eps j))) ∧
      (∀ m : ℕ, 1 ≤ m →
        Tendsto (fun eps ↦ PStar_pre eps m) (𝓝[>] 0) (𝓝 (PStar_seq m))) ∧
      (∀ m : ℕ, 1 ≤ m →
        X_seq (m + 1) =
          X_seq m +
            (∑ j ∈ Finset.range 2,
              initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
            lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
            lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
              omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j)) ∧
      (∀ m : ℕ, 1 ≤ m →
        PStar_seq (m + 1) =
          PStar_seq m +
            (∑ j ∈ Finset.range 1,
              initX (j + 1) * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
            lam * T * luchkoKernel 1 μ T * G ((m : ℝ) * T) (X_seq m) +
            lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
              omegaKernel (luchkoKernel 1 μ) T ((m - j : ℕ) : ℝ) *
                G ((j : ℝ) * T) (X_seq j)) ∧
      X_seq 1 = 3 ∧
      X_seq 2 = 5 + 10 * M 1 ∧
      PStar_seq 1 = 2 := by
  let μ : ℝ → ℝ := powerKernel (1 / 2)
  let K : ℝ → ℝ := powerKernel (1 / 2)
  let M : ℝ → ℝ := luchkoKernel 2 μ
  let initX : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 2
  let G : ℝ → ℝ → ℝ := fun _ x ↦ 1 + x ^ 2
  let X_eps : ℝ → ℝ → ℝ := causalPolyKickedTrajectory 2 initX 1 1 G M
  let X_seq : ℕ → ℝ := kickedPolyLimitSeq 2 initX 1 1 G M
  let PStar_pre : ℝ → ℕ → ℝ := fun eps j ↦
    kickedPolyKernelSolution 1 (fun i ↦ initX (i + 1)) 1 1 G (luchkoKernel 1 μ)
      (X_eps eps) eps (j - 1) (kickTime 1 eps j)
  let PStar_seq : ℕ → ℝ := fun j ↦
    (∑ i ∈ Finset.range 1, initX (i + 1) * powerKernel ((i + 1 : ℕ) : ℝ) ((j : ℝ) * 1)) +
      1 * 1 * ∑ i ∈ Finset.Icc 1 (j - 1),
        luchkoKernel 1 μ (((j - i : ℕ) : ℝ) * 1) * G ((i : ℝ) * 1) (X_seq i)
  have hμK : IsSoninPair μ K := by
    have hpair := isSoninPair_powerKernel (α := 1 / 2) (by norm_num) (by norm_num)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpair
  have hMK : IsLuchkoPair 2 M K := isLuchkoPair_luchkoKernel (by omega) hμK
  have hG_cont : Continuous (uncurry G) := continuous_const.add (continuous_snd.pow 2)
  have hX1 : X_seq 1 = 3 := by
    dsimp [X_seq]
    rw [kickedPolyLimitSeq_apply, initPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      mul_zero, add_zero, zero_add, Nat.cast_one, mul_one, initX, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, powerKernel_one zero_lt_one,
      powerKernel_nat_succ 1 zero_lt_one]
    norm_num
  have hX2 : X_seq 2 = 5 + 10 * M 1 := by
    dsimp [X_seq]
    rw [kickedPolyLimitSeq_apply, initPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
      zero_add, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, initX, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, powerKernel_one two_pos, powerKernel_nat_succ 1 two_pos,
      G, show kickedPolyLimitSeq 2 initX 1 1 G M 1 = 3 from hX1]
    norm_num; ring
  have hP1 : PStar_seq 1 = 2 := by
    dsimp [PStar_seq]
    simp only [Finset.sum_singleton, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      mul_zero, add_zero, zero_add, Nat.cast_one, mul_one, initX,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, powerKernel_one zero_lt_one]
  have hbase := fun (m : ℕ) (hm : 1 ≤ m) ↦
    causalPolyKickedTrajectory_nonlocalMap (n := 2) (k := 1) (initX := initX)
      (T := 1) (lam := 1) (G := G) (m := m) (by omega) hμK zero_lt_one hm hG_cont
  refine ⟨μ, M, K, initX, 1, 1, G, X_eps, PStar_pre, X_seq, PStar_seq, hμK, rfl, hMK,
    zero_lt_one, zero_lt_one, by simp [initX], by simp [initX], hG_cont,
    (hbase 1 le_rfl).1, (hbase 1 le_rfl).2.1,
    fun m hm ↦ tendsto_causalPolyKickedTrajectory_kickTime zero_lt_one hm hG_cont,
    (hbase 1 le_rfl).2.2.2.1,
    fun m hm ↦ (hbase m hm).2.2.2.2.1 m (Finset.mem_Icc.mpr ⟨hm, Nat.le_succ m⟩),
    fun m hm ↦ (hbase m hm).2.2.2.2.2.1,
    fun m hm ↦ (hbase m hm).2.2.2.2.2.2,
    hX1, hX2, hP1⟩

end Papers.arxiv_2510_17806
