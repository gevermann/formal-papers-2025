module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aly Bouke, "Fractal Attractors in
   Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional
   Properties", arXiv:2505.18849 (v1), https://arxiv.org/abs/2505.18849v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18849.CaseStudy

/-!
# Formalization Notes Counterexamples and Sharp Repairs

This module formalizes counterexamples on genuine canonical carriers together with sharp repaired
theorems for the two mathematical discrepancies identified in Mohamed Aly Bouke, *Fractal
Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional
Properties* (`arXiv:2505.18849v1`):

1. **Section 2.5 (Inverted dimension ratio and reversed inequality)**:
   The paper writes $\dim_H(A) \le (\sum_{i=1}^N p_i \log s_i) / (\sum_{i=1}^N p_i \log p_i)$.
   On the classical Sierpiński triangle IFS ($N = 3$, $s_i = 1/2$, $p_i = 1/3$), the right-hand
   side evaluates to $\log 2 / \log 3 < 1 \le \dim_H(A)$ (`erratum_hausdorff_bound_counterexample`).
   Using Gibbs' inequality ($\log t \le t - 1$), we prove the sharp repaired bound
   $(\sum_{i \in \iota} p_i \log p_i) / (\sum_{i \in \iota} p_i \log s_i) \le d$ whenever
   $\sum_{i \in \iota} s_i^d = 1$, with equality when $p_i = s_i^d$
   (`repaired_lyapunov_dim_le_similarity_dim`, `repaired_lyapunov_dim_eq_of_self_similar`).
2. **Section 3.2 (Pointwise negative expected log-derivative norm does not imply unique invariant
   measure or initial-state-independent convergence)**:
   On the compact interval $X = [-1, 1]$ with $p_1 = p_2 = 1/2$ and smooth orientation-preserving
   diffeomorphisms $f_1(x) = \phi(x)$, $f_2(x) = -\phi(-x)$ where
   $\phi(x) = \frac{2e^{3x} - (e^3 + e^{-3})}{e^3 - e^{-3}}$, we prove that
   $\frac{1}{2}\log\|Df_1(x)\| + \frac{1}{2}\log\|Df_2(x)\| \le \frac{1}{2}\log(36/49) < 0$
   uniformly for every $x \in [-1, 1]$, yet both $\delta_{-1}$ and $\delta_1$ are distinct
   invariant probability measures whose trajectory laws remain constant for all $n$
   (`erratum_stability_counterexample`). The sharp repair under uniform derivative-norm
   contractivity is proved in `tendsto_orbitLaw_of_deriv_contractive` (`Stability.lean`).

## Main declarations

- `Papers.arxiv_2505_18849.erratum_hausdorff_bound_counterexample`: strict failure of the
  Section 2.5 inequality on the classical Sierpiński triangle.
- `Papers.arxiv_2505_18849.repaired_lyapunov_dim_le_similarity_dim`,
  `Papers.arxiv_2505_18849.repaired_lyapunov_dim_eq_of_self_similar`: sharp Gibbs inequality
  upper bound and self-similar equality for the Lyapunov/information dimension ratio.
- `Papers.arxiv_2505_18849.erratumTwoMap0`, `Papers.arxiv_2505_18849.erratumTwoMap1`,
  `Papers.arxiv_2505_18849.erratumTwoMaps`, `Papers.arxiv_2505_18849.erratumTwoWeights`:
  smooth $C^\infty$ RNIFS on $[-1, 1]$.
- `Papers.arxiv_2505_18849.erratum_stability_counterexample`: counterexample to Section 3.2
  (Theorem 2) under uniform pointwise negative expected log-derivative norm.

## Source correspondence

- `eq:hausdorff_bound` (Section 2.5): `erratum_hausdorff_bound_counterexample`,
  `repaired_lyapunov_dim_le_similarity_dim`, `repaired_lyapunov_dim_eq_of_self_similar`.
- `thm:stability` (Section 3.2): `erratumTwoMap0`, `erratumTwoMap1`, `erratumTwoMaps`,
  `erratumTwoWeights`, `erratum_stability_counterexample`.

## Formalization Notes

This module formalizes the two source discrepancies documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_18849

section DimensionRatioErratum

/-- **Erratum 1 Counterexample (`arXiv:2505.18849v1`, Section 2.5)**:
On the classical Sierpiński triangle IFS (`sierpinskiMaps`, `sierpinskiWeights` on
$\overline{B}(0, 2) \subset \mathbb{R}^2$, where $s_i = 1/2$ and $p_i = 1/3$), the paper's
dimension bound
$$\dim_H(A) \le \frac{\sum_{i=1}^N p_i \log s_i}{\sum_{i=1}^N p_i \log p_i}$$
fails strictly: the right-hand side equals $\log 2 / \log 3 < 1 \le \dim_H(A)$. -/
theorem erratum_hausdorff_bound_counterexample :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
    have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
    let sys := restrictRNIFS sierpinskiMaps sierpinskiWeights
      (fun i ↦ (isContractingSimilarity_sierpinskiMaps i).continuous)
      (fun _ ↦ by simp)
      (by simp)
      mapsTo_closedBall_two_sierpinski
    have hc : IsContractiveRNIFSWith (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) sys :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun i x y ↦ ((isContractingSimilarity_sierpinskiMaps i).dist_eq x.1 y.1).le⟩
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      Subtype.val '' RNIFS.attractor (sys.invariantMeasure hc.isContractiveOnAverage)
    let rhs_paper : ℝ :=
      (∑ i : Fin 3, sierpinskiWeights i * Real.log (1 / 2 : ℝ)) /
        (∑ i : Fin 3, sierpinskiWeights i * Real.log (sierpinskiWeights i))
    rhs_paper = Real.log 2 / Real.log 3 ∧
      ENNReal.ofReal rhs_paper < 1 ∧
      (1 : ℝ≥0∞) ≤ dimH A ∧
      ¬ (dimH A ≤ ENNReal.ofReal rhs_paper) := by
  intro _ _ _ _ sys hc A rhs_paper
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := hlog2_pos.trans hlog2_lt_log3
  have hratio : rhs_paper = Real.log 2 / Real.log 3 := by
    simp only [rhs_paper, sierpinskiWeights_apply, Fin.sum_univ_three]
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog3 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
    rw [hlog2, hlog3]
    have hne : Real.log 3 ≠ 0 := hlog3_pos.ne'
    field_simp [hne]
  have hlt1 : rhs_paper < 1 := by
    rw [hratio, div_lt_one hlog3_pos]
    exact hlog2_lt_log3
  have henn_lt1 : ENNReal.ofReal rhs_paper < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hlt1
  have hdim_ge1 : (1 : ℝ≥0∞) ≤ dimH A := one_le_dimH_sierpinskiAttractor
  refine ⟨hratio, henn_lt1, hdim_ge1, ?_⟩
  exact not_le_of_gt (henn_lt1.trans_le hdim_ge1)

/-- **Sharp Repair for Section 2.5 (`arXiv:2505.18849v1`)**:
For any probability vector $(p_i)_{i \in \iota}$ ($p_i > 0$, $\sum p_i = 1$), contraction ratios
$s_i \in (0, 1)$, and Moran similarity exponent $d \ge 0$ satisfying $\sum_{i \in \iota} s_i^d = 1$,
Gibbs' inequality implies that the inverted Lyapunov/information dimension ratio is bounded above
by the similarity dimension $d$:
$$\frac{\sum_{i \in \iota} p_i \log p_i}{\sum_{i \in \iota} p_i \log s_i} \le d.$$ -/
theorem repaired_lyapunov_dim_le_similarity_dim {ι : Type*} [Fintype ι]
    {p s : ι → ℝ} {d : ℝ} (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    (hs_pos : ∀ i : ι, 0 < s i) (hs_lt_one : ∀ i : ι, s i < 1)
    (hmoran : ∑ i : ι, (s i) ^ d = 1) :
    (∑ i : ι, p i * Real.log (p i)) / (∑ i : ι, p i * Real.log (s i)) ≤ d := by
  have hne_univ : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpsum
  have hden_neg : ∑ i : ι, p i * Real.log (s i) < 0 := by
    refine Finset.sum_neg ?_ hne_univ
    intro i _
    exact mul_neg_of_pos_of_neg (hp_pos i) (Real.log_neg (hs_pos i) (hs_lt_one i))
  have hterm : ∀ i : ι, d * (p i * Real.log (s i)) - p i * Real.log (p i) ≤
      (s i) ^ d - p i := by
    intro i
    have hrpow_pos : 0 < (s i) ^ d := Real.rpow_pos_of_pos (hs_pos i) d
    have hdiv_pos : 0 < (s i) ^ d / p i := div_pos hrpow_pos (hp_pos i)
    have hlog_ineq : Real.log ((s i) ^ d / p i) ≤ (s i) ^ d / p i - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hrpow_pos.ne' (hp_pos i).ne', Real.log_rpow (hs_pos i)] at hlog_ineq
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq (hp_pos i).le
    have hne_p : p i ≠ 0 := (hp_pos i).ne'
    calc d * (p i * Real.log (s i)) - p i * Real.log (p i)
        = p i * (d * Real.log (s i) - Real.log (p i)) := by ring
      _ ≤ p i * ((s i) ^ d / p i - 1) := hmul
      _ = (s i) ^ d - p i := by field_simp [hne_p]
  have hsum_le : d * (∑ i : ι, p i * Real.log (s i)) - (∑ i : ι, p i * Real.log (p i)) ≤ 0 := by
    calc d * (∑ i : ι, p i * Real.log (s i)) - (∑ i : ι, p i * Real.log (p i))
        = ∑ i : ι, (d * (p i * Real.log (s i)) - p i * Real.log (p i)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ i : ι, ((s i) ^ d - p i) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι, (s i) ^ d) - (∑ i : ι, p i) := by rw [Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hmoran, hpsum]
      _ = 0 := sub_self 1
  rw [div_le_iff_of_neg hden_neg]
  linarith

/-- Equality holds in `repaired_lyapunov_dim_le_similarity_dim` when $p_i = s_i^d$. -/
theorem repaired_lyapunov_dim_eq_of_self_similar {ι : Type*} [Fintype ι]
    {p s : ι → ℝ} {d : ℝ} (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    (hs_pos : ∀ i : ι, 0 < s i) (hs_lt_one : ∀ i : ι, s i < 1)
    (hself : ∀ i : ι, p i = (s i) ^ d) :
    (∑ i : ι, p i * Real.log (p i)) / (∑ i : ι, p i * Real.log (s i)) = d := by
  have hne_univ : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpsum
  have hden_ne : ∑ i : ι, p i * Real.log (s i) ≠ 0 := by
    refine (Finset.sum_neg ?_ hne_univ).ne
    intro i _
    exact mul_neg_of_pos_of_neg (hp_pos i) (Real.log_neg (hs_pos i) (hs_lt_one i))
  have hnum : ∑ i : ι, p i * Real.log (p i) = d * ∑ i : ι, p i * Real.log (s i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hself i, Real.log_rpow (hs_pos i)]
    ring
  rw [hnum, mul_div_cancel_right₀ d hden_ne]

end DimensionRatioErratum

section StabilityErratum

/-- Smooth diffeomorphism $\phi(x) = \frac{2 e^{3x} - (e^3 + e^{-3})}{e^3 - e^{-3}}$ on
$[-1, 1]$ fixing $-1$ and $1$. -/
noncomputable def erratumTwoMap0 (x : ℝ) : ℝ :=
  (2 * Real.exp (3 * x) - (Real.exp 3 + Real.exp (-3))) / (Real.exp 3 - Real.exp (-3))

/-- Reflection-conjugate diffeomorphism $f_2(x) = -\phi(-x)$ on $[-1, 1]$. -/
noncomputable def erratumTwoMap1 (x : ℝ) : ℝ :=
  -erratumTwoMap0 (-x)

/-- Two-map family $\{f_1, f_2\}$ on $\mathbb{R}$ leaving $[-1, 1]$ invariant. -/
noncomputable def erratumTwoMaps : Fin 2 → ℝ → ℝ
  | 0 => erratumTwoMap0
  | 1 => erratumTwoMap1

/-- Uniform weights $(1/2, 1/2)$ for the stability counterexample. -/
noncomputable def erratumTwoWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma exp_three_sub_exp_neg_three_ge_seven :
    7 ≤ Real.exp 3 - Real.exp (-3) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hsplit : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hsplit]
    nlinarith
  have he_neg3 : Real.exp (-3) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (by linarith)
  linarith

private lemma exp_three_sub_exp_neg_three_pos :
    0 < Real.exp 3 - Real.exp (-3) := by
  linarith [exp_three_sub_exp_neg_three_ge_seven]

/-- Both maps in `erratumTwoMaps` are $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_erratumTwoMaps (i : Fin 2) : ContDiff ℝ ⊤ (erratumTwoMaps i) := by
  have hexp3 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (3 * x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have h0 : ContDiff ℝ ⊤ erratumTwoMap0 := by
    unfold erratumTwoMap0
    exact (((ContDiff.mul (contDiff_const (c := (2 : ℝ))) hexp3).sub contDiff_const).div_const _)
  fin_cases i
  · exact h0
  · exact (h0.comp contDiff_neg).neg

/-- Derivative of `erratumTwoMap0` at $x$: $\phi'(x) = \frac{6 e^{3x}}{e^3 - e^{-3}}$. -/
lemma hasDerivAt_erratumTwoMap0 (x : ℝ) :
    HasDerivAt erratumTwoMap0 (6 * Real.exp (3 * x) / (Real.exp 3 - Real.exp (-3))) x := by
  unfold erratumTwoMap0
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (3 * t) - (Real.exp 3 + Real.exp (-3)))
      (6 * Real.exp (3 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (3 * t)) (Real.exp (3 * x) * 3) x :=
      (Real.hasDerivAt_exp (3 * x)).comp x h1
    convert (h2.const_mul (2 : ℝ)).sub_const (Real.exp 3 + Real.exp (-3)) using 1
    ring
  exact hd.div_const _

/-- Derivative of `erratumTwoMap1` at $x$: $f_2'(x) = \frac{6 e^{-3x}}{e^3 - e^{-3}}$. -/
lemma hasDerivAt_erratumTwoMap1 (x : ℝ) :
    HasDerivAt erratumTwoMap1 (6 * Real.exp (-3 * x) / (Real.exp 3 - Real.exp (-3))) x := by
  unfold erratumTwoMap1
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have hcomp : HasDerivAt (fun t : ℝ ↦ erratumTwoMap0 (-t))
      ((6 * Real.exp (3 * (-x)) / (Real.exp 3 - Real.exp (-3))) * (-1)) x :=
    (hasDerivAt_erratumTwoMap0 (-x)).comp x hneg
  convert hcomp.neg using 1
  ring_nf

/-- Endpoint fixation: $f_i(-1) = -1$ and $f_i(1) = 1$ for $i \in \{0, 1\}$. -/
theorem erratumTwoMaps_fixed_endpoints (i : Fin 2) :
    erratumTwoMaps i (-1) = -1 ∧ erratumTwoMaps i 1 = 1 := by
  have hne : Real.exp 3 - Real.exp (-3) ≠ 0 := exp_three_sub_exp_neg_three_pos.ne'
  have h0m : erratumTwoMap0 (-1) = -1 := by
    unfold erratumTwoMap0
    have harg : (3 : ℝ) * (-1) = -3 := by norm_num
    rw [harg]
    field_simp [hne]
    ring
  have h0p : erratumTwoMap0 1 = 1 := by
    unfold erratumTwoMap0
    have harg : (3 : ℝ) * 1 = 3 := by norm_num
    rw [harg]
    field_simp [hne]
    ring
  fin_cases i
  · exact ⟨h0m, h0p⟩
  · simp [erratumTwoMaps, erratumTwoMap1, h0m, h0p]

/-- Forward invariance of $[-1, 1]$ under `erratumTwoMaps i`. -/
theorem mapsTo_Icc_erratumTwoMaps (i : Fin 2) :
    MapsTo (erratumTwoMaps i) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  have hmono0 : Monotone erratumTwoMap0 := by
    intro a b hab
    unfold erratumTwoMap0
    refine div_le_div_of_nonneg_right ?_ exp_three_sub_exp_neg_three_pos.le
    have hexp : Real.exp (3 * a) ≤ Real.exp (3 * b) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  have hmono1 : Monotone erratumTwoMap1 := by
    intro a b hab
    unfold erratumTwoMap1
    exact neg_le_neg (hmono0 (neg_le_neg hab))
  intro x hx
  have hfix := erratumTwoMaps_fixed_endpoints i
  fin_cases i
  · exact ⟨hfix.1 ▸ hmono0 hx.1, hfix.2 ▸ hmono0 hx.2⟩
  · exact ⟨hfix.1 ▸ hmono1 hx.1, hfix.2 ▸ hmono1 hx.2⟩

/-- Uniform negative expected log-derivative norm at **every** $x \in \mathbb{R}$:
$$\sum_{i=1}^2 \frac{1}{2} \log \|Df_i(x)\| \le \frac{1}{2} \log \frac{36}{49} < 0.$$ -/
theorem erratumTwo_uniform_neg_log_deriv (x : ℝ) :
    ∑ i : Fin 2, erratumTwoWeights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x‖ ≤
      (1 / 2 : ℝ) * Real.log (36 / 49) ∧
    ∑ i : Fin 2, erratumTwoWeights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x‖ < 0 := by
  have hden_pos : 0 < Real.exp 3 - Real.exp (-3) := exp_three_sub_exp_neg_three_pos
  have hden_ge7 : 7 ≤ Real.exp 3 - Real.exp (-3) := exp_three_sub_exp_neg_three_ge_seven
  have hd0 : ‖fderiv ℝ erratumTwoMap0 x‖ =
      6 * Real.exp (3 * x) / (Real.exp 3 - Real.exp (-3)) := by
    rw [(hasDerivAt_erratumTwoMap0 x).hasFDerivAt.fderiv,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
      abs_of_pos (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hden_pos)]
  have hd1 : ‖fderiv ℝ erratumTwoMap1 x‖ =
      6 * Real.exp (-3 * x) / (Real.exp 3 - Real.exp (-3)) := by
    rw [(hasDerivAt_erratumTwoMap1 x).hasFDerivAt.fderiv,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
      abs_of_pos (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hden_pos)]
  have hpos0 : 0 < ‖fderiv ℝ erratumTwoMap0 x‖ := by
    rw [hd0]
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hden_pos
  have hpos1 : 0 < ‖fderiv ℝ erratumTwoMap1 x‖ := by
    rw [hd1]
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hden_pos
  have hprod : ‖fderiv ℝ erratumTwoMap0 x‖ * ‖fderiv ℝ erratumTwoMap1 x‖ =
      36 / (Real.exp 3 - Real.exp (-3)) ^ 2 := by
    rw [hd0, hd1]
    have hexp_cancel : Real.exp (3 * x) * Real.exp (-3 * x) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [div_mul_div_comm, ← sq]
    have hnum : (6 * Real.exp (3 * x)) * (6 * Real.exp (-3 * x)) = 36 := by
      calc (6 * Real.exp (3 * x)) * (6 * Real.exp (-3 * x))
          = 36 * (Real.exp (3 * x) * Real.exp (-3 * x)) := by ring
        _ = 36 := by rw [hexp_cancel, mul_one]
    rw [hnum]
  have hprod_le : 36 / (Real.exp 3 - Real.exp (-3)) ^ 2 ≤ 36 / 49 := by
    gcongr
    nlinarith
  have hsum_eq :
      ∑ i : Fin 2, erratumTwoWeights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x‖ =
        (1 / 2 : ℝ) * Real.log (36 / (Real.exp 3 - Real.exp (-3)) ^ 2) := by
    simp only [Fin.sum_univ_two, erratumTwoWeights, erratumTwoMaps]
    rw [← mul_add, ← Real.log_mul hpos0.ne' hpos1.ne', hprod]
  have hle : ∑ i : Fin 2, erratumTwoWeights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x‖ ≤
      (1 / 2 : ℝ) * Real.log (36 / 49) := by
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.log_le_log (div_pos (by norm_num) (sq_pos_of_pos hden_pos)) hprod_le
  have hneg : (1 / 2 : ℝ) * Real.log (36 / 49) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨hle, hle.trans_lt hneg⟩

/-- **Erratum 2 Counterexample (`arXiv:2505.18849v1`, Section 3.2)**:
On the compact metric Borel interval $X = [-1, 1] \subset \mathbb{R}$ with uniform weights
$p_1 = p_2 = 1/2$, the $C^\infty$ RNIFS `sys` generated by `erratumTwoMaps` satisfies the
expected log-derivative condition
$$\sum_{i=1}^2 p_i \log \|Df_i(x)\| \le \frac{1}{2} \log \frac{36}{49} < 0$$
uniformly for **every** $x \in [-1, 1]$, yet admits two distinct invariant probability measures
$\delta_{-1} \neq \delta_1$ whose trajectory laws remain constant for all $n \in \mathbb{N}$
(`sys.orbitLaw (-1) n = δ_{-1}` and `sys.orbitLaw 1 n = δ_1`), so $\mathrm{Law}(x_n)$ does not
converge to a unique stationary measure independent of $x_0$. -/
theorem erratum_stability_counterexample :
    have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨-1, by norm_num⟩⟩
    have : CompactSpace (Set.Icc (-1 : ℝ) 1) :=
      isCompact_iff_compactSpace.1 isCompact_Icc
    let sys := restrictRNIFS erratumTwoMaps erratumTwoWeights
      (fun i ↦ (contDiff_erratumTwoMaps i).continuous)
      (fun _ ↦ by simp [erratumTwoWeights])
      (by simp [erratumTwoWeights])
      mapsTo_Icc_erratumTwoMaps
    let xMinus : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    let xPlus : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    (∀ (i : Fin 2), ContDiff ℝ 1 (erratumTwoMaps i)) ∧
    (∀ x : Set.Icc (-1 : ℝ) 1,
      ∑ i : Fin 2, sys.weights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x.1‖ ≤
        (1 / 2 : ℝ) * Real.log (36 / 49) ∧
      ∑ i : Fin 2, sys.weights i * Real.log ‖fderiv ℝ (erratumTwoMaps i) x.1‖ < 0) ∧
    MeasureTheory.diracProba xMinus ≠ MeasureTheory.diracProba xPlus ∧
    sys.IsInvariantMeasure (MeasureTheory.diracProba xMinus) ∧
    sys.IsInvariantMeasure (MeasureTheory.diracProba xPlus) ∧
    (∀ n : ℕ, sys.orbitLaw xMinus n = MeasureTheory.diracProba xMinus) ∧
    (∀ n : ℕ, sys.orbitLaw xPlus n = MeasureTheory.diracProba xPlus) := by
  intro _ _ sys xMinus xPlus
  have hfix_sub : ∀ (i : Fin 2),
      sys.maps i xMinus = xMinus ∧ sys.maps i xPlus = xPlus := by
    intro i
    have hf := erratumTwoMaps_fixed_endpoints i
    exact ⟨Subtype.ext hf.1, Subtype.ext hf.2⟩
  have hinv_dirac : ∀ (z : Set.Icc (-1 : ℝ) 1),
      (∀ i : Fin 2, sys.maps i z = z) →
      sys.IsInvariantMeasure (MeasureTheory.diracProba z) := by
    intro z hfz
    rw [RNIFS.isInvariantMeasure_iff]
    ext E hE
    rw [sys.hutchinsonOp_apply_of_measurableSet _ hE]
    change ∑ i : Fin 2, ENNReal.ofReal (sys.weights i) *
        (Measure.dirac z) (sys.maps i ⁻¹' E) = (Measure.dirac z) E
    have hpre : ∀ i : Fin 2, (Measure.dirac z) (sys.maps i ⁻¹' E) = (Measure.dirac z) E := by
      intro i
      rw [Measure.dirac_apply' _ ((sys.continuous_maps i).measurable hE),
        Measure.dirac_apply' _ hE]
      by_cases hz : z ∈ E <;> simp [Set.indicator, hz, hfz]
    simp_rw [hpre]
    by_cases hzE : z ∈ E
    · change ∑ i : Fin 2, ENNReal.ofReal (erratumTwoWeights i) * (Measure.dirac z) E =
        (Measure.dirac z) E
      simp only [Measure.dirac_apply' _ hE, Set.indicator_of_mem hzE, Pi.one_apply, mul_one,
        Fin.sum_univ_two, erratumTwoWeights]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp [hzE]
  have horb_dirac : ∀ (z : Set.Icc (-1 : ℝ) 1),
      (∀ i : Fin 2, sys.maps i z = z) →
      ∀ n : ℕ, sys.orbitLaw z n = MeasureTheory.diracProba z := by
    intro z hfz n
    induction n with
    | zero => exact sys.orbitLaw_zero z
    | succ n ih =>
      rw [sys.orbitLaw_eq_iterate_hutchinsonOp z (n + 1), Function.iterate_succ_apply',
        ← sys.orbitLaw_eq_iterate_hutchinsonOp z n, ih, hinv_dirac z hfz]
  refine ⟨fun i ↦ (contDiff_erratumTwoMaps i).of_le le_top,
    fun x ↦ erratumTwo_uniform_neg_log_deriv x.1,
    ?_,
    hinv_dirac xMinus (fun i ↦ (hfix_sub i).1),
    hinv_dirac xPlus (fun i ↦ (hfix_sub i).2),
    horb_dirac xMinus (fun i ↦ (hfix_sub i).1),
    horb_dirac xPlus (fun i ↦ (hfix_sub i).2)⟩
  intro hdir_eq
  have hval := congrArg (fun μ : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1) ↦
    (μ : Measure (Set.Icc (-1 : ℝ) 1)) {xMinus}) hdir_eq
  change (Measure.dirac xMinus) {xMinus} = (Measure.dirac xPlus) {xMinus} at hval
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _)] at hval
  have hne_pt : xMinus ≠ xPlus := by
    intro hpt
    have := congrArg Subtype.val hpt
    norm_num [xMinus, xPlus] at this
  simp [hne_pt] at hval

end StabilityErratum

end Papers.arxiv_2505_18849
