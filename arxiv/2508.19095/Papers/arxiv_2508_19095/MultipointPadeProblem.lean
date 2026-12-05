module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.WatsonLemma
public import PaperLib.NumericalAnalysis.Approximation.MultipointPade.Basic
public import Papers.arxiv_2508_19095.ExponentialSumLaplace
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Multi-Point Padé Laplace Formulation, Proposition 1, and Worked Degree-$[1/2]$ Example

This module formalizes the multi-point Padé Laplace approximation problem, Proposition 1
(uniqueness and reality of the interpolating rational function), the worked degree-$[1/2]$
continued-fraction reconstruction of Section 2, and a concrete non-degenerate intended-domain
witness in $L^1(0, \infty)$, following Sections 1 and 2 of Alexey Kuznetsov and Armin
Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential sums*
(`arXiv:2508.19095v2`), proved under standard Lean axioms:
1. Specialization of Watson's lemma
   (`LaplaceTransform.isBigO_realLaplace_sub_sum_closedSector`) and derivative-boundedness
   Taylor criteria (`LaplaceTransform.isBigO_realLaplace_of_deriv_bdd`) to
   `LaplaceTransform.realLaplace`, together with the three-way equivalence between asymptotic
   rational matching at $\infty$, moment matching at $0$ for `LaplaceTransform.expSum`, and
   $f(x) - \phi(x) = O(x^{n_\infty})$ as $x \to 0^+$
   (`LaplaceTransform.isBigO_simplePoleSum_iff_isBigO_sub_expSum`).
2. The multi-point Padé Laplace predicates `LaplaceTransform.IsLaplaceMultipointPade` (simple-pole
   partial-fraction form) and `LaplaceTransform.IsGeneralLaplaceMultipointPade` (denominator degree
   at most $M$), and Proposition 1 (`LaplaceTransform.prop_unique_and_real_laplaceMultipointPade`)
   establishing uniqueness at $p + n_\infty = 2 M$ and conjugation invariance, real polynomial
   coefficients, real values on $\mathbb{R}$, and lifting to `RatFunc ℝ`, along with its
   specialization to `LaplaceTransform.sectorBoundaryNode`.
3. Complete verification of the worked degree-$[1/2]$ example (`LaplaceTransform.workedExampleR2`,
   `LaplaceTransform.workedExampleR1`, `LaplaceTransform.workedExampleR`), including the standard
   rational form $(z + 1) / (z^2 - z + 1)$, exact degree $[1/2]$, pole-free finite evaluations,
   asymptotic expansions at $\infty$, uniqueness, and conjugation invariance.
4. A concrete non-degenerate intended-domain witness `LaplaceTransform.dampedCosSinWitness`
   ($\mathrm{e}^{-x}(\cos x + 3 \sin x) \in L^1(0, \infty)$) jointly inhabiting all hypotheses of
   Proposition 1, Watson's lemma, `LaplaceTransform.sectorBoundaryNode`, and simple-pole
   exponential-sum recovery (`LaplaceTransform.isLaplaceMultipointPade_dampedCosSinWitness`).

## Main declarations

- `LaplaceTransform.isBigO_realLaplace_sub_sum_closedSector`,
  `LaplaceTransform.isBigO_realLaplace_of_deriv_bdd`,
  `LaplaceTransform.isBigO_simplePoleSum_iff_iteratedDeriv_expSum_zero`,
  `LaplaceTransform.isBigO_simplePoleSum_iff_isBigO_sub_expSum`
- `LaplaceTransform.IsLaplaceMultipointPade`, `LaplaceTransform.IsGeneralLaplaceMultipointPade`,
  `LaplaceTransform.eq_of_isLaplaceMultipointPade`,
  `LaplaceTransform.prop_unique_and_real_laplaceMultipointPade`,
  `LaplaceTransform.prop_unique_and_real_sectorBoundaryNode`
- `LaplaceTransform.workedExampleR2`, `LaplaceTransform.workedExampleR1`,
  `LaplaceTransform.workedExampleR`, `LaplaceTransform.workedExampleR_eq_div`,
  `LaplaceTransform.hasExactDegree_workedExampleR`,
  `LaplaceTransform.unique_isMultipointPade_workedExampleR`
- `LaplaceTransform.dampedCosSinWitness`, `LaplaceTransform.dampedCosSinRatFunc`,
  `LaplaceTransform.realLaplace_dampedCosSinWitness`,
  `LaplaceTransform.isLaplaceMultipointPade_dampedCosSinWitness`

## Source correspondence

- `revised_version.tex`, Section 1 (`\label{eqn:f_at_zero}`,
  `\label{eqn:F_at_infinity}`, `\label{eqn:Phi_at_z_j}`, `\label{eqn:Phi_at_infty}`):
  `LaplaceTransform.isBigO_realLaplace_sub_sum_closedSector`,
  `LaplaceTransform.isBigO_realLaplace_of_deriv_bdd`,
  `LaplaceTransform.isBigO_simplePoleSum_iff_iteratedDeriv_expSum_zero`,
  `LaplaceTransform.isBigO_simplePoleSum_iff_sum_pow_eq`,
  `LaplaceTransform.isBigO_simplePoleSum_iff_isBigO_sub_expSum`.
- `revised_version.tex`, Section 1, Proposition 1
  (`\label{prop_unique}`): `LaplaceTransform.IsLaplaceMultipointPade`,
  `LaplaceTransform.IsGeneralLaplaceMultipointPade`,
  `LaplaceTransform.eq_of_isGeneralLaplaceMultipointPade`,
  `LaplaceTransform.eq_of_isLaplaceMultipointPade`,
  `LaplaceTransform.prop_unique_and_real_laplaceMultipointPade`,
  `LaplaceTransform.prop_unique_and_real_sectorBoundaryNode`.
- `revised_version.tex`, Section 2 (`\label{R_conditions_at_zj}`,
  `\label{eqn:R_at_infty2}`, `\label{R_conditions_at_zi}`, `\label{R_conditions_at_infty}`,
  `\label{R_in_terms_of_R1}`, `\label{R1_in_terms_of_R}`, `\label{R1_conditions_at_zi}`,
  `\label{R1_conditions_at_infty}`, `\label{R1_in_terms_of_R2}`, `\label{R2_conditions_at_infty}`,
  `\label{R2_cf_at_infty}`): `LaplaceTransform.workedExampleR2`,
  `LaplaceTransform.workedExampleR1`, `LaplaceTransform.workedExampleR`,
  `LaplaceTransform.workedExampleR_eq_div`, `LaplaceTransform.hasExactDegree_workedExampleR`,
  `LaplaceTransform.evalAt_workedExampleR_one_add_I`,
  `LaplaceTransform.evalAt_workedExampleR_one_sub_I`,
  `LaplaceTransform.evalAt_workedExampleR1_one_sub_I`,
  `LaplaceTransform.isBigO_workedExampleR2`, `LaplaceTransform.isBigO_workedExampleR1`,
  `LaplaceTransform.isBigO_workedExampleR`,
  `LaplaceTransform.unique_isMultipointPade_workedExampleR`,
  `LaplaceTransform.mapRingEquiv_conj_workedExampleR`.
- Intended-domain joint non-vacuity witness: `LaplaceTransform.dampedCosSinWitness`,
  `LaplaceTransform.dampedCosSinRatFunc`, `LaplaceTransform.realLaplace_dampedCosSinWitness`,
  `LaplaceTransform.isLaplaceMultipointPade_dampedCosSinWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory Asymptotics
open scoped Topology Polynomial

namespace LaplaceTransform

open _root_.LaplaceTransform

/-! ### 1. Watson's Lemma and Small-$x$ / Large-$z$ Exponential-Sum Equivalence -/

section WatsonAndEquivalence

/-- Specialization of Watson's lemma to `LaplaceTransform.realLaplace`: if $f \in L^1(0, \infty)$
satisfies $f(x) - \sum_{j < n_\infty} \xi_j x^j / j! = O(x^{n_\infty})$ as $x \to 0^+$, then for
every $\theta \in (0, \pi / 2)$, $F(z) - \sum_{j < n_\infty} \xi_j z^{-(j + 1)} =
O(\|z\|^{-(n_\infty + 1)})$ uniformly on the closed sector `Complex.closedSector θ`. -/
theorem isBigO_realLaplace_sub_sum_closedSector {n_inf : ℕ} {f : ℝ → ℝ}
    {ξ : Fin n_inf → ℝ} {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j : Fin n_inf, ξ j * (x ^ j.1 / (j.1.factorial : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) :
    (fun z : ℂ ↦ realLaplace f z - ∑ j : Fin n_inf, (ξ j : ℂ) * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ ⊓ 𝓟 (Complex.closedSector θ)]
        (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹) := by
  let ξ_nat : ℕ → ℝ := fun j ↦ if h : j < n_inf then ξ ⟨j, h⟩ else 0
  have hf_range : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n_inf,
      ξ_nat j * (x ^ j / (j.factorial : ℝ))) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
    refine hf_asymp.congr_left fun x ↦ congrArg (f x - ·) ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ξ_nat j * (x ^ j / (j.factorial : ℝ)))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ξ_nat, j.isLt]
  refine (MeasureTheory.isBigO_ofReal_laplace_sub_sum_closedSector hθ hf_int
    hf_range).congr_left fun z ↦ ?_
  have hint_eq : (∫ x in Ioi (0 : ℝ), (f x : ℂ) * Complex.exp (-z * (x : ℂ))) =
      realLaplace f z := by
    rw [realLaplace_def, complexLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  rw [hint_eq]
  refine congrArg (realLaplace f z - ·) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (ξ_nat j : ℂ) * (z ^ (j + 1))⁻¹)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [ξ_nat, j.isLt]

/-- Sufficient condition via boundedness of $f^{(n_\infty)}$ on an interval $(0, c)$ ($c > 0$):
yields both the right-hand Taylor expansion at $0^+$ with $\xi_j = f^{(j)}(0^+)$ and the sectorial
Laplace asymptotic expansion on `Complex.closedSector θ`. -/
theorem isBigO_realLaplace_of_deriv_bdd {m : ℕ} {f : ℝ → ℝ} {c B θ : ℝ}
    (hc : 0 < c) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_cd : ContDiffOn ℝ m f (Icc 0 c))
    (hf_diff : DifferentiableOn ℝ (iteratedDeriv m f) (Ioo 0 c))
    (hB : ∀ y ∈ Ioo 0 c, ‖iteratedDeriv (m + 1) f y‖ ≤ B) :
    ((fun x : ℝ ↦ f x - ∑ j : Fin (m + 1),
        iteratedDerivWithin j.1 f (Icc 0 c) 0 * (x ^ j.1 / (j.1.factorial : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (m + 1))) ∧
    ((fun z : ℂ ↦ realLaplace f z - ∑ j : Fin (m + 1),
        ((iteratedDerivWithin j.1 f (Icc 0 c) 0 : ℝ) : ℂ) * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ ⊓ 𝓟 (Complex.closedSector θ)]
        (fun z : ℂ ↦ (‖z‖ ^ (m + 2))⁻¹)) := by
  have htaylor_range :=
    MeasureTheory.isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_norm_iteratedDeriv_le hc hf_cd
      hf_diff hB
  have htaylor : (fun x : ℝ ↦ f x - ∑ j : Fin (m + 1),
      iteratedDerivWithin j.1 f (Icc 0 c) 0 * (x ^ j.1 / (j.1.factorial : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (m + 1)) := by
    refine htaylor_range.congr_left fun x ↦ congrArg (f x - ·) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
  exact ⟨htaylor, isBigO_realLaplace_sub_sum_closedSector hθ hf_int htaylor⟩

/-- Algebraic characterization of the asymptotic expansion at $\infty$ for a partial-fraction
rational function `RatFunc.simplePoleSum c lam`: matching $\xi_j z^{-(j+1)}$ up to
$O(\|z\|^{-(n_\infty + 1)})$ is equivalent to the moment equations
$\sum_{k=1}^M c_k (-\lambda_k)^j = \xi_j$ for $0 \le j < n_\infty$. -/
theorem isBigO_simplePoleSum_iff_sum_pow_eq {M n_inf : ℕ} (c lam : Fin M → ℂ)
    (ξ : Fin n_inf → ℂ) :
    ((fun z : ℂ ↦ RatFunc.evalAt z (RatFunc.simplePoleSum c lam) -
        ∑ j : Fin n_inf, ξ j * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹)) ↔
      ∀ j : Fin n_inf, ∑ k : Fin M, c k * (-lam k) ^ j.1 = ξ j := by
  rw [RatFunc.isBigO_evalAt_sub_sum_fin_iff]
  refine ⟨fun ⟨_, hcoeff⟩ j ↦ ?_, fun hsum ↦
    ⟨RatFunc.degree_num_lt_degree_denom_simplePoleSum c lam, fun j ↦ ?_⟩⟩
  · rw [← RatFunc.coeff_succ_inftySeries_simplePoleSum c lam j.1, hcoeff j]
  · rw [RatFunc.coeff_succ_inftySeries_simplePoleSum c lam j.1, hsum j]

/-- Analytic characterization of the asymptotic expansion at $\infty$ for
`RatFunc.simplePoleSum c lam` in terms of the derivatives at $0$ of `expSum c lam`. -/
theorem isBigO_simplePoleSum_iff_iteratedDeriv_expSum_zero {M n_inf : ℕ} (c lam : Fin M → ℂ)
    (ξ : Fin n_inf → ℂ) :
    ((fun z : ℂ ↦ RatFunc.evalAt z (RatFunc.simplePoleSum c lam) -
        ∑ j : Fin n_inf, ξ j * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹)) ↔
      ∀ j : Fin n_inf, iteratedDeriv j.1 (expSum c lam) 0 = ξ j := by
  rw [isBigO_simplePoleSum_iff_sum_pow_eq]
  exact forall_congr' fun j ↦ by rw [iteratedDeriv_expSum_zero]

private lemma isBigO_expSum_sub_taylor {M : ℕ} (c lam : Fin M → ℂ) (n_inf : ℕ) :
    (fun x : ℝ ↦ expSum c lam x -
        ∑ j : Fin n_inf, iteratedDeriv j.1 (expSum c lam) 0 *
          ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
  have hcd_all : ContDiff ℝ (⊤ : ℕ∞) (expSum c lam) :=
    (contDiff_expSum c lam (n := ⊤)).of_le (by exact_mod_cast le_top)
  have hcd_on : ContDiffOn ℝ n_inf (expSum c lam) (Icc 0 1) :=
    (hcd_all.of_le (by exact_mod_cast le_top)).contDiffOn
  have hrange := MeasureTheory.isBigO_complex_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn
    zero_lt_one hcd_on
  refine hrange.congr_left fun x ↦ congrArg (expSum c lam x - ·) ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hcd_all.contDiffAt.of_le (by exact_mod_cast le_top)) (left_mem_Icc.mpr zero_le_one)]

private lemma eq_zero_of_sum_pow_isBigO_nhdsGT {n : ℕ} {d : ℕ → ℂ}
    (hO : (fun x : ℝ ↦ ∑ i ∈ Finset.range n, d i * (x : ℂ) ^ i)
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n)) :
    ∀ j < n, d j = 0 := by
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hO
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC_ev
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjn
    let R_poly : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.Ico (j + 1) n, d k * (x : ℂ) ^ (k - (j + 1))
    have hsplit : ∀ x : ℝ, ∑ i ∈ Finset.range n, d i * (x : ℂ) ^ i =
        (x : ℂ) ^ j * (d j + (x : ℂ) * R_poly x) := fun x ↦ by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hjn), Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range j, d i * (x : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hjn), zero_mul]
      rw [hzero, zero_add, mul_add]
      congr 1
      · exact mul_comm _ _
      · dsimp [R_poly]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : (x : ℂ) ^ j * ((x : ℂ) * (x : ℂ) ^ (k - (j + 1))) = (x : ℂ) ^ k := by
          rw [← mul_assoc, ← pow_succ, ← pow_add, show j + 1 + (k - (j + 1)) = k by omega]
        linear_combination d k * hpow.symm
    have hlim_lhs : Tendsto (fun x : ℝ ↦ ‖d j + (x : ℂ) * R_poly x‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖d j‖) := by
      have hcont : Continuous (fun x : ℝ ↦ ‖d j + (x : ℂ) * R_poly x‖) := by
        dsimp [R_poly]; fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto (0 : ℝ))
    have hlim_rhs : Tendsto (fun x : ℝ ↦ C * x ^ (n - j)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpos_exp : n - j ≠ 0 := by omega
      have hcont : Continuous (fun x : ℝ ↦ C * x ^ (n - j)) := by fun_prop
      simpa [zero_pow hpos_exp] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto (0 : ℝ))
    have hle_ev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ‖d j + (x : ℂ) * R_poly x‖ ≤ C * x ^ (n - j) := by
      filter_upwards [Ioc_mem_nhdsGT hδ_pos] with x hx
      have hx_bd : ‖∑ i ∈ Finset.range n, d i * (x : ℂ) ^ i‖ ≤ C * ‖x ^ n‖ := hδ hx
      rw [hsplit x, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
        Real.norm_of_nonneg (pow_nonneg hx.1.le n)] at hx_bd
      have hpow_split : x ^ n = x ^ j * x ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn.le]
      rw [hpow_split, ← mul_assoc, mul_comm C (x ^ j), mul_assoc] at hx_bd
      exact le_of_mul_le_mul_left hx_bd (pow_pos hx.1 j)
    have hnorm_le : ‖d j‖ ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
    exact norm_le_zero_iff.mp hnorm_le

/-- Exact equivalence between the rational asymptotic condition at $\infty$ for
`RatFunc.simplePoleSum c lam` and the small-$x$ approximation order
$f(x) - \phi(x) = O(x^{n_\infty})$ as $x \to 0^+$ when $f$ admits the order-$n_\infty$ expansion
with coefficients $\xi_j$. -/
theorem isBigO_simplePoleSum_iff_isBigO_sub_expSum {M n_inf : ℕ} {f : ℝ → ℝ}
    (c lam : Fin M → ℂ) {ξ : Fin n_inf → ℝ}
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j : Fin n_inf, ξ j * (x ^ j.1 / (j.1.factorial : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) :
    ((fun z : ℂ ↦ RatFunc.evalAt z (RatFunc.simplePoleSum c lam) -
        ∑ j : Fin n_inf, (ξ j : ℂ) * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ (n_inf + 1))⁻¹)) ↔
      ((fun x : ℝ ↦ (f x : ℂ) - expSum c lam x) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf)) := by
  rw [isBigO_simplePoleSum_iff_iteratedDeriv_expSum_zero]
  have hf_c : (fun x : ℝ ↦ (f x : ℂ) -
      ∑ j : Fin n_inf, (ξ j : ℂ) * ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp hf_asymp
    rw [isBigO_iff]
    refine ⟨C, hC.mono fun x hx ↦ ?_⟩
    have hcast : (f x : ℂ) - ∑ j : Fin n_inf,
        (ξ j : ℂ) * ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ) =
        ((f x - ∑ j : Fin n_inf, ξ j * (x ^ j.1 / (j.1.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rwa [hcast, Complex.norm_real]
  have hφ_c := isBigO_expSum_sub_taylor c lam n_inf
  constructor
  · intro hmatch
    have hφ_ξ : (fun x : ℝ ↦ expSum c lam x -
        ∑ j : Fin n_inf, (ξ j : ℂ) * ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ))
        =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
      refine hφ_c.congr_left fun x ↦ congrArg (expSum c lam x - ·) ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hmatch j]
    exact (hf_c.sub hφ_ξ).congr_left fun x ↦ by ring
  · intro hdiff
    have hpoly_fin : (fun x : ℝ ↦ ∑ j : Fin n_inf,
        ((ξ j : ℂ) - iteratedDeriv j.1 (expSum c lam) 0) *
          ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ))
        =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
      refine ((hdiff.sub hf_c).add hφ_c).congr_left fun x ↦ ?_
      have hring : (f x : ℂ) - expSum c lam x -
            ((f x : ℂ) - ∑ j : Fin n_inf, (ξ j : ℂ) *
              ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ)) +
            (expSum c lam x - ∑ j : Fin n_inf, iteratedDeriv j.1 (expSum c lam) 0 *
              ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ)) =
          ∑ j : Fin n_inf, (ξ j : ℂ) * ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ) -
            ∑ j : Fin n_inf, iteratedDeriv j.1 (expSum c lam) 0 *
              ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ) := by ring
      rw [hring, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
    let d : ℕ → ℂ := fun i ↦
      if h : i < n_inf then
        ((ξ ⟨i, h⟩ : ℂ) - iteratedDeriv i (expSum c lam) 0) / (i.factorial : ℂ)
      else 0
    have hpoly_range : (fun x : ℝ ↦ ∑ i ∈ Finset.range n_inf, d i * (x : ℂ) ^ i)
        =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ n_inf) := by
      refine hpoly_fin.congr_left fun x ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [d, j.isLt, ↓reduceDIte]
      push_cast
      ring
    intro j
    have hdj := eq_zero_of_sum_pow_isBigO_nhdsGT hpoly_range j.1 j.isLt
    simp only [d, j.isLt, ↓reduceDIte] at hdj
    have hfac_ne : (j.1.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
    have hsub0 : (ξ j : ℂ) - iteratedDeriv j.1 (expSum c lam) 0 = 0 :=
      (div_eq_zero_iff.mp hdj).resolve_right hfac_ne
    exact (sub_eq_zero.mp hsub0).symm

end WatsonAndEquivalence

/-! ### 2. Proposition 1: Uniqueness and Reality of Multi-Point Padé Laplace Approximants -/

section PropositionOne

/-- A rational function `R : RatFunc ℂ` solves the simple-pole multi-point Padé Laplace problem of
order `M` for `f : ℝ → ℝ` at nodes `z : Fin p → ℂ` and asymptotic coefficients `ξ : Fin n_inf → ℝ`
when `R` is a `simplePoleSum` of `M` terms interpolating `realLaplace f` at `z` and matching the
prescribed $z^{-1}$-expansion at $\infty$. -/
def IsLaplaceMultipointPade (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) : Prop :=
  (∃ c lam : Fin M → ℂ, R = RatFunc.simplePoleSum c lam) ∧
    (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
    ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹))

lemma isLaplaceMultipointPade_def (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) :
    IsLaplaceMultipointPade M f z ξ R =
      ((∃ c lam : Fin M → ℂ, R = RatFunc.simplePoleSum c lam) ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
        ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
          =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹))) := rfl

@[simp, grind =]
lemma isLaplaceMultipointPade_iff (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) :
    IsLaplaceMultipointPade M f z ξ R ↔
      (∃ c lam : Fin M → ℂ, R = RatFunc.simplePoleSum c lam) ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
        ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
          =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹)) := Iff.rfl

/-- General denominator-degree-`≤ M` multi-point Padé Laplace predicate (allowing arbitrary pole
multiplicities with `R.denom.natDegree ≤ M`). -/
def IsGeneralLaplaceMultipointPade (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) : Prop :=
  R.denom.natDegree ≤ M ∧
    (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
    ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹))

lemma isGeneralLaplaceMultipointPade_def (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) :
    IsGeneralLaplaceMultipointPade M f z ξ R =
      (R.denom.natDegree ≤ M ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
        ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
          =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹))) := rfl

@[simp, grind =]
lemma isGeneralLaplaceMultipointPade_iff (M : ℕ) {p n_inf : ℕ} (f : ℝ → ℝ) (z : Fin p → ℂ)
    (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) :
    IsGeneralLaplaceMultipointPade M f z ξ R ↔
      R.denom.natDegree ≤ M ∧
        (∀ j : Fin p, ¬ R.HasPoleAt (z j) ∧ RatFunc.evalAt (z j) R = realLaplace f (z j)) ∧
        ((fun w : ℂ ↦ RatFunc.evalAt w R - ∑ j : Fin n_inf, (ξ j : ℂ) * (w ^ (j.1 + 1))⁻¹)
          =O[cocompact ℂ] (fun w : ℂ ↦ (‖w‖ ^ (n_inf + 1))⁻¹)) := Iff.rfl

/-- Equivalence between `IsGeneralLaplaceMultipointPade` and `RatFunc.IsMultipointPade`. -/
theorem isGeneralLaplaceMultipointPade_iff_isMultipointPade {M p n_inf : ℕ} (f : ℝ → ℝ)
    (z : Fin p → ℂ) (ξ : Fin n_inf → ℝ) (R : RatFunc ℂ) :
    IsGeneralLaplaceMultipointPade M f z ξ R ↔
      RatFunc.IsMultipointPade M z (fun j ↦ realLaplace f (z j)) (fun k ↦ (ξ k : ℂ)) R := by
  rw [isGeneralLaplaceMultipointPade_iff, RatFunc.isMultipointPade_iff,
    RatFunc.isBigO_evalAt_sub_sum_fin_iff]
  tauto

/-- Every simple-pole solution `IsLaplaceMultipointPade` satisfies
`IsGeneralLaplaceMultipointPade`. -/
theorem IsLaplaceMultipointPade.toGeneral {M p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ}
    {ξ : Fin n_inf → ℝ} {R : RatFunc ℂ} (hR : IsLaplaceMultipointPade M f z ξ R) :
    IsGeneralLaplaceMultipointPade M f z ξ R := by
  rcases hR with ⟨⟨c, lam, rfl⟩, hint, hasymp⟩
  exact ⟨RatFunc.natDegree_denom_simplePoleSum_le c lam, hint, hasymp⟩

/-- Uniqueness of `IsGeneralLaplaceMultipointPade` when $p + n_\infty = 2 M$ and `z` is
injective. -/
theorem eq_of_isGeneralLaplaceMultipointPade {M p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ}
    {ξ : Fin n_inf → ℝ} {R₁ R₂ : RatFunc ℂ} (hdim : p + n_inf = 2 * M)
    (hz : Function.Injective z) (h₁ : IsGeneralLaplaceMultipointPade M f z ξ R₁)
    (h₂ : IsGeneralLaplaceMultipointPade M f z ξ R₂) : R₁ = R₂ :=
  RatFunc.eq_of_isMultipointPade hdim hz
    ((isGeneralLaplaceMultipointPade_iff_isMultipointPade f z ξ R₁).mp h₁)
    ((isGeneralLaplaceMultipointPade_iff_isMultipointPade f z ξ R₂).mp h₂)

/-- Uniqueness of `IsLaplaceMultipointPade` when $p + n_\infty = 2 M$ and `z` is injective. -/
theorem eq_of_isLaplaceMultipointPade {M p n_inf : ℕ} {f : ℝ → ℝ} {z : Fin p → ℂ}
    {ξ : Fin n_inf → ℝ} {R₁ R₂ : RatFunc ℂ} (hdim : p + n_inf = 2 * M)
    (hz : Function.Injective z) (h₁ : IsLaplaceMultipointPade M f z ξ R₁)
    (h₂ : IsLaplaceMultipointPade M f z ξ R₂) : R₁ = R₂ :=
  eq_of_isGeneralLaplaceMultipointPade hdim hz h₁.toGeneral h₂.toGeneral

/-- Canonical injection of real rational functions `RatFunc ℝ` into `RatFunc ℂ`. -/
noncomputable def ofRealRatFuncHom : RatFunc ℝ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ Complex.ofReal_injective))

lemma ofRealRatFuncHom_def :
    ofRealRatFuncHom =
      RatFunc.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ Complex.ofReal_injective)) := rfl

private lemma exists_real_poly_of_im_coeff_eq_zero {P : ℂ[X]} (hP : ∀ m : ℕ, (P.coeff m).im = 0) :
    ∃ P_real : ℝ[X], P_real.map Complex.ofRealHom = P := by
  refine ⟨∑ m ∈ P.support, Polynomial.monomial m (P.coeff m).re, ?_⟩
  ext m
  rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · have hsingle : ∀ k ∈ P.support, k ≠ m → (Finsupp.single k (P.coeff k).re) m = 0 := by
      intro k _ hkm
      rw [Finsupp.single_apply]
      split_ifs with h
      · exact absurd h hkm
      · rfl
    rw [Finset.sum_eq_single m hsingle (fun hnot ↦ absurd hm hnot), Finsupp.single_eq_same]
    exact Complex.ext rfl (hP m).symm
  · have hsum0 : ∑ k ∈ P.support, (Finsupp.single k (P.coeff k).re) m = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs with h
      · exact absurd (h ▸ hk) hm
      · rfl
    rw [hsum0, map_zero, Polynomial.notMem_support_iff.mp hm]

private lemma exists_ofRealRatFuncHom_eq_of_im_eq_zero {R : RatFunc ℂ}
    (hnum : ∀ m : ℕ, (R.num.coeff m).im = 0) (hden : ∀ m : ℕ, (R.denom.coeff m).im = 0) :
    ∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = R := by
  obtain ⟨P_real, hP⟩ := exists_real_poly_of_im_coeff_eq_zero hnum
  obtain ⟨Q_real, hQ⟩ := exists_real_poly_of_im_coeff_eq_zero hden
  refine ⟨algebraMap ℝ[X] (RatFunc ℝ) P_real / algebraMap ℝ[X] (RatFunc ℝ) Q_real, ?_⟩
  rw [ofRealRatFuncHom_def, map_div₀, RatFunc.mapRingHom_algebraMap,
    RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom, hP, hQ, RatFunc.num_div_denom]

/-- **Uniqueness and reality for general denominator-degree-`≤ M` Laplace Padé approximants**:
when $p + n_\infty = 2 M$, the finite nodes `z` are pairwise distinct, and $z_{p + 1 - j} =
\overline{z}_j$, there is at most one solution `R`, and any such `R` is conjugation-invariant, has
real numerator and denominator coefficients, takes real values on $\mathbb{R}$, and lifts to
`RatFunc ℝ`. -/
theorem prop_unique_and_real_generalLaplaceMultipointPade {M p n_inf : ℕ} {f : ℝ → ℝ}
    {z : Fin p → ℂ} {ξ : Fin n_inf → ℝ} (hdim : p + n_inf = 2 * M)
    (hz : Function.Injective z) (hz_symm : ∀ j : Fin p, z (Fin.rev j) = star (z j)) :
    (∀ {R₁ R₂ : RatFunc ℂ}, IsGeneralLaplaceMultipointPade M f z ξ R₁ →
      IsGeneralLaplaceMultipointPade M f z ξ R₂ → R₁ = R₂) ∧
    (∀ {R : RatFunc ℂ}, IsGeneralLaplaceMultipointPade M f z ξ R →
      TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv R = R ∧
      (∀ m : ℕ, (R.num.coeff m).im = 0 ∧ (R.denom.coeff m).im = 0) ∧
      (∀ x : ℝ, (RatFunc.evalAt (x : ℂ) R).im = 0) ∧
      (∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = R)) := by
  refine ⟨fun h₁ h₂ ↦ eq_of_isGeneralLaplaceMultipointPade hdim hz h₁ h₂, fun {R} hR ↦ ?_⟩
  have hmp := (isGeneralLaplaceMultipointPade_iff_isMultipointPade f z ξ R).mp hR
  have hz_conj : ∀ j : Fin p, z (Fin.rev j) = starRingEnd ℂ (z j) := fun j ↦ by
    rw [hz_symm j, RCLike.star_def]
  have ha_conj : ∀ j : Fin p,
      realLaplace f (z (Fin.rev j)) = starRingEnd ℂ (realLaplace f (z j)) := fun j ↦ by
    rw [hz_symm j, realLaplace_conj, RCLike.star_def]
  have hξ_conj : ∀ k : Fin n_inf, starRingEnd ℂ (ξ k : ℂ) = (ξ k : ℂ) := fun k ↦
    Complex.conj_ofReal (ξ k)
  have hfix : TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv R = R :=
    RatFunc.mapRingEquiv_eq_self_of_isMultipointPade Complex.conjAe.toRingEquiv hdim hz hz_conj
      ha_conj hξ_conj hmp
  have hnum : ∀ m : ℕ, (R.num.coeff m).im = 0 :=
    RatFunc.im_coeff_num_eq_zero_of_isMultipointPade hdim hz hz_conj ha_conj hξ_conj hmp
  have hden : ∀ m : ℕ, (R.denom.coeff m).im = 0 :=
    RatFunc.im_coeff_denom_eq_zero_of_isMultipointPade hdim hz hz_conj ha_conj hξ_conj hmp
  have heval : ∀ x : ℝ, (RatFunc.evalAt (x : ℂ) R).im = 0 :=
    RatFunc.im_evalAt_ofReal_eq_zero_of_isMultipointPade hdim hz hz_conj ha_conj hξ_conj hmp
  exact ⟨hfix, fun m ↦ ⟨hnum m, hden m⟩, heval, exists_ofRealRatFuncHom_eq_of_im_eq_zero hnum hden⟩

/-- **Uniqueness and reality of simple-pole multi-point Padé Laplace approximants**: when
$p + n_\infty = 2 M$, the nodes `z` are pairwise distinct, and $z_{p + 1 - j} = \overline{z}_j$,
at most one rational function `R` satisfies `IsLaplaceMultipointPade M f z ξ R`, and any such `R`
is a real rational function. -/
theorem prop_unique_and_real_laplaceMultipointPade {M p n_inf : ℕ} {f : ℝ → ℝ}
    {z : Fin p → ℂ} {ξ : Fin n_inf → ℝ} (hdim : p + n_inf = 2 * M)
    (hz : Function.Injective z) (hz_symm : ∀ j : Fin p, z (Fin.rev j) = star (z j)) :
    (∀ {R₁ R₂ : RatFunc ℂ}, IsLaplaceMultipointPade M f z ξ R₁ →
      IsLaplaceMultipointPade M f z ξ R₂ → R₁ = R₂) ∧
    (∀ {R : RatFunc ℂ}, IsLaplaceMultipointPade M f z ξ R →
      TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv R = R ∧
      (∀ m : ℕ, (R.num.coeff m).im = 0 ∧ (R.denom.coeff m).im = 0) ∧
      (∀ x : ℝ, (RatFunc.evalAt (x : ℂ) R).im = 0) ∧
      (∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = R)) := by
  obtain ⟨huniq, hreal⟩ := prop_unique_and_real_generalLaplaceMultipointPade
    (f := f) (ξ := ξ) hdim hz hz_symm
  exact ⟨fun h₁ h₂ ↦ huniq h₁.toGeneral h₂.toGeneral, fun hR ↦ hreal hR.toGeneral⟩

/-- Specialization of uniqueness and reality to the sector-boundary nodes
`sectorBoundaryNode p A B` for $p \ge 2$ and $B > 0$. -/
theorem prop_unique_and_real_sectorBoundaryNode {M p n_inf : ℕ} {f : ℝ → ℝ} {A B : ℝ}
    {ξ : Fin n_inf → ℝ} (hdim : p + n_inf = 2 * M) (hp : 2 ≤ p) (hB : 0 < B) :
    (∀ {R₁ R₂ : RatFunc ℂ},
      IsLaplaceMultipointPade M f (sectorBoundaryNode p A B) ξ R₁ →
      IsLaplaceMultipointPade M f (sectorBoundaryNode p A B) ξ R₂ → R₁ = R₂) ∧
    (∀ {R : RatFunc ℂ}, IsLaplaceMultipointPade M f (sectorBoundaryNode p A B) ξ R →
      TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv R = R ∧
      (∀ m : ℕ, (R.num.coeff m).im = 0 ∧ (R.denom.coeff m).im = 0) ∧
      (∀ x : ℝ, (RatFunc.evalAt (x : ℂ) R).im = 0) ∧
      (∃ R_real : RatFunc ℝ, ofRealRatFuncHom R_real = R)) :=
  prop_unique_and_real_laplaceMultipointPade hdim (injective_sectorBoundaryNode hB)
    (sectorBoundaryNode_rev hp A B)

end PropositionOne

/-! ### 3. Section 2 Worked Degree-$[1/2]$ Continued-Fraction Example -/

section WorkedExample

/-- Terminal rational approximant $R_2(z) = -\frac{3/5}{z - 1/5 + 3\mathrm{i}/5}$ in the worked
degree-$[1/2]$ example. -/
noncomputable def workedExampleR2 : RatFunc ℂ :=
  -RatFunc.C (3 / 5 : ℂ) /
    (RatFunc.X - RatFunc.C (1 / 5 : ℂ) + RatFunc.C (3 / 5 * Complex.I))

lemma workedExampleR2_def :
    workedExampleR2 =
      -RatFunc.C (3 / 5 : ℂ) /
        (RatFunc.X - RatFunc.C (1 / 5 : ℂ) + RatFunc.C (3 / 5 * Complex.I)) := rfl

/-- Intermediate rational function $R_1(z) = \frac{2/5 - 4\mathrm{i}/5}{1 + (z - 1 + \mathrm{i})
R_2(z)}$ in the worked degree-$[1/2]$ example. -/
noncomputable def workedExampleR1 : RatFunc ℂ :=
  RatFunc.C (2 / 5 - 4 / 5 * Complex.I) /
    (1 + (RatFunc.X - RatFunc.C (1 - Complex.I)) * workedExampleR2)

lemma workedExampleR1_def :
    workedExampleR1 =
      RatFunc.C (2 / 5 - 4 / 5 * Complex.I) /
        (1 + (RatFunc.X - RatFunc.C (1 - Complex.I)) * workedExampleR2) := rfl

/-- Reconstructed rational function $R(z) = \frac{1 - 2\mathrm{i}}{1 + (z - 1 - \mathrm{i}) R_1(z)}$
in the worked degree-$[1/2]$ example. -/
noncomputable def workedExampleR : RatFunc ℂ :=
  RatFunc.C (1 - 2 * Complex.I) /
    (1 + (RatFunc.X - RatFunc.C (1 + Complex.I)) * workedExampleR1)

lemma workedExampleR_def :
    workedExampleR =
      RatFunc.C (1 - 2 * Complex.I) /
        (1 + (RatFunc.X - RatFunc.C (1 + Complex.I)) * workedExampleR1) := rfl

private lemma ratFunc_linear_ne_zero (c : ℂ) : (RatFunc.X + RatFunc.C c : RatFunc ℂ) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
  exact RatFunc.algebraMap_ne_zero (Polynomial.monic_X_add_C c).ne_zero

private lemma ratFunc_C_ne_zero {c : ℂ} (hc : c ≠ 0) : (RatFunc.C c : RatFunc ℂ) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)

private lemma workedExampleR2_eq_algebraMap_div :
    workedExampleR2 =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (-(3 / 5 : ℂ))) /
        algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.X + Polynomial.C (-(1 / 5 : ℂ) + 3 / 5 * Complex.I)) := by
  rw [workedExampleR2_def, Polynomial.C_neg, map_neg, RatFunc.algebraMap_C, map_add,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_add, map_neg, sub_eq_add_neg, add_assoc]

private lemma workedExampleR1_eq_div :
    workedExampleR1 =
      (RatFunc.C (1 - 2 * Complex.I) * RatFunc.X + RatFunc.C (1 + Complex.I)) /
        (RatFunc.X + 1) := by
  have hden2 : (RatFunc.X - RatFunc.C (1 / 5 : ℂ) + RatFunc.C (3 / 5 * Complex.I) :
      RatFunc ℂ) ≠ 0 := by
    have heq : (RatFunc.X - RatFunc.C (1 / 5 : ℂ) + RatFunc.C (3 / 5 * Complex.I) : RatFunc ℂ) =
        RatFunc.X + RatFunc.C (-(1 / 5 : ℂ) + 3 / 5 * Complex.I) := by
      rw [map_add, map_neg, sub_eq_add_neg, add_assoc]
    exact heq ▸ ratFunc_linear_ne_zero _
  have hden1 : (RatFunc.X + 1 : RatFunc ℂ) ≠ 0 := by simpa using ratFunc_linear_ne_zero 1
  have hinner : (1 + (RatFunc.X - RatFunc.C (1 - Complex.I)) * workedExampleR2 : RatFunc ℂ) =
      (RatFunc.C (2 / 5 : ℂ) * (RatFunc.X + 1)) /
        (RatFunc.X - RatFunc.C (1 / 5 : ℂ) + RatFunc.C (3 / 5 * Complex.I)) := by
    rw [workedExampleR2_def, ← mul_div_assoc, one_add_div hden2, div_left_inj₀ hden2]
    have h1 : (1 - Complex.I : ℂ) = (1 : ℂ) - Complex.I := rfl
    rw [h1, map_sub, map_one, show (3 / 5 * Complex.I : ℂ) = (3 / 5 : ℂ) * Complex.I from rfl,
      map_mul]
    simp only [map_div₀, map_one, map_ofNat]
    ring
  have h25 : (RatFunc.C (2 / 5 : ℂ) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero (by norm_num)
  rw [workedExampleR1_def, hinner, div_div_eq_mul_div,
    div_eq_div_iff (mul_ne_zero h25 hden1) hden1]
  have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat, map_div₀]
  linear_combination (-(12 / 25 : RatFunc ℂ)) * (RatFunc.X + 1) * hI2

/-- Standard rational form $R(z) = \frac{z + 1}{z^2 - z + 1}$ of `workedExampleR`. -/
theorem workedExampleR_eq_div :
    workedExampleR = (RatFunc.X + 1) / (RatFunc.X ^ 2 - RatFunc.X + 1) := by
  have hden1 : (RatFunc.X + 1 : RatFunc ℂ) ≠ 0 := by simpa using ratFunc_linear_ne_zero 1
  have hc_ne : (RatFunc.C (1 - 2 * Complex.I) : RatFunc ℂ) ≠ 0 :=
    ratFunc_C_ne_zero fun h0 ↦ by have him := congrArg Complex.im h0; simp at him
  have hinner : (1 + (RatFunc.X - RatFunc.C (1 + Complex.I)) * workedExampleR1 : RatFunc ℂ) =
      (RatFunc.C (1 - 2 * Complex.I) * (RatFunc.X ^ 2 - RatFunc.X + 1)) / (RatFunc.X + 1) := by
    rw [workedExampleR1_eq_div, ← mul_div_assoc, one_add_div hden1, div_left_inj₀ hden1]
    have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
    linear_combination ((2 * RatFunc.X : RatFunc ℂ) - 1) * hI2
  rw [workedExampleR_def, hinner, div_div_eq_mul_div, mul_div_mul_left _ _ hc_ne]

private lemma workedExampleR_eq_algebraMap_div :
    workedExampleR =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + 1) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2 - Polynomial.X + 1) := by
  rw [workedExampleR_eq_div]; simp [map_add, map_sub, map_pow]

/-- `workedExampleR` has exact rational degree $[1 / 2]$. -/
theorem hasExactDegree_workedExampleR : workedExampleR.HasExactDegree 1 2 := by
  let p : ℂ[X] := Polynomial.X + 1
  let q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hp0 : p ≠ 0 := (Polynomial.monic_X_add_C 1).ne_zero
  have hq_monic : q.Monic := by
    dsimp [q]
    have hdeg_lt : (-Polynomial.X + 1 : ℂ[X]).degree < (Polynomial.X ^ 2 : ℂ[X]).degree := by
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_) <;> simp
    rw [sub_eq_add_neg, add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hpq : IsCoprime p q := by
    refine ⟨Polynomial.C (1 / 3 : ℂ) * (-Polynomial.X + 2), Polynomial.C (1 / 3 : ℂ), ?_⟩
    have hpoly : Polynomial.C (1 / 3 : ℂ) * (-Polynomial.X + 2) * p +
        Polynomial.C (1 / 3 : ℂ) * q =
        Polynomial.C (1 / 3 : ℂ) * ((-Polynomial.X + 2) * (Polynomial.X + 1) +
          (Polynomial.X ^ 2 - Polynomial.X + 1)) := by dsimp [p, q]; ring
    have h3 : (-Polynomial.X + 2) * (Polynomial.X + 1) +
        (Polynomial.X ^ 2 - Polynomial.X + 1 : ℂ[X]) = Polynomial.C 3 := by
      calc (-Polynomial.X + 2) * (Polynomial.X + 1) +
            (Polynomial.X ^ 2 - Polynomial.X + 1 : ℂ[X])
        _ = 3 := by ring
        _ = Polynomial.C 3 := (map_ofNat Polynomial.C 3).symm
    rw [hpoly, h3, ← Polynomial.C_mul]; norm_num
  have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hq_deg : q.natDegree = 2 := by
    have hdeg_lt : (-Polynomial.X + 1 : ℂ[X]).natDegree < (Polynomial.X ^ 2 : ℂ[X]).natDegree := by
      have hle : (-Polynomial.X + 1 : ℂ[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;> simp
      have : (-Polynomial.X + 1 : ℂ[X]).natDegree < 2 := Nat.lt_succ_of_le hle
      rwa [Polynomial.natDegree_X_pow]
    dsimp [q]
    rw [sub_eq_add_neg, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt,
      Polynomial.natDegree_X_pow]
  rw [workedExampleR_eq_algebraMap_div]
  exact RatFunc.hasExactDegree_of_isCoprime hp0 hq_monic.ne_zero hpq hp_deg hq_deg

/-- Pole-free evaluation $R(1 + \mathrm{i}) = 1 - 2\mathrm{i}$ for `workedExampleR`. -/
theorem evalAt_workedExampleR_one_add_I :
    ¬ workedExampleR.HasPoleAt (1 + Complex.I) ∧
      RatFunc.evalAt (1 + Complex.I) workedExampleR = 1 - 2 * Complex.I := by
  let q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hq_ev : q.eval (1 + Complex.I) = Complex.I := by
    dsimp [q]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    linear_combination Complex.I_sq
  have hq_ne : q.eval (1 + Complex.I) ≠ 0 := by rw [hq_ev]; exact Complex.I_ne_zero
  rw [workedExampleR_eq_algebraMap_div]
  refine ⟨RatFunc.not_hasPoleAt_div_algebraMap hq_ne, ?_⟩
  rw [RatFunc.evalAt_div_algebraMap hq_ne, hq_ev, div_eq_iff Complex.I_ne_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination (2 : ℂ) * Complex.I_sq

/-- Pole-free evaluation $R(1 - \mathrm{i}) = 1 + 2\mathrm{i}$ for `workedExampleR`. -/
theorem evalAt_workedExampleR_one_sub_I :
    ¬ workedExampleR.HasPoleAt (1 - Complex.I) ∧
      RatFunc.evalAt (1 - Complex.I) workedExampleR = 1 + 2 * Complex.I := by
  let q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hq_ev : q.eval (1 - Complex.I) = -Complex.I := by
    dsimp [q]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    linear_combination Complex.I_sq
  have hq_ne : q.eval (1 - Complex.I) ≠ 0 := by
    rw [hq_ev]; exact neg_ne_zero.mpr Complex.I_ne_zero
  rw [workedExampleR_eq_algebraMap_div]
  refine ⟨RatFunc.not_hasPoleAt_div_algebraMap hq_ne, ?_⟩
  rw [RatFunc.evalAt_div_algebraMap hq_ne, hq_ev,
    div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination (2 : ℂ) * Complex.I_sq

/-- Pole-free evaluation $R_1(1 - \mathrm{i}) = \frac{2}{5} - \frac{4}{5}\mathrm{i}$ for
`workedExampleR1`. -/
theorem evalAt_workedExampleR1_one_sub_I :
    ¬ workedExampleR1.HasPoleAt (1 - Complex.I) ∧
      RatFunc.evalAt (1 - Complex.I) workedExampleR1 = 2 / 5 - 4 / 5 * Complex.I := by
  let p : ℂ[X] := Polynomial.C (1 - 2 * Complex.I) * Polynomial.X + Polynomial.C (1 + Complex.I)
  let q : ℂ[X] := Polynomial.X + 1
  have halg : workedExampleR1 =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [workedExampleR1_eq_div]; simp [p, q, map_add, map_mul]
  have hq_ev : q.eval (1 - Complex.I) = 2 - Complex.I := by
    dsimp [q]; simp [Polynomial.eval_add]; ring
  have h2I_ne : (2 - Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hq_ne : q.eval (1 - Complex.I) ≠ 0 := by rw [hq_ev]; exact h2I_ne
  rw [halg]
  refine ⟨RatFunc.not_hasPoleAt_div_algebraMap hq_ne, ?_⟩
  rw [RatFunc.evalAt_div_algebraMap hq_ne, hq_ev, div_eq_iff h2I_ne]
  dsimp [p]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  linear_combination (6 / 5 : ℂ) * Complex.I_sq

/-- Asymptotic expansion $R_2(z) = -\frac{3}{5} z^{-1} - (\frac{3}{25} - \frac{9}{25}\mathrm{i})
z^{-2} + O(\|z\|^{-3})$ as $z \to \infty$ for `workedExampleR2`. -/
theorem isBigO_workedExampleR2 :
    (fun z : ℂ ↦ RatFunc.evalAt z workedExampleR2 -
        (-(3 / 5 : ℂ) * z⁻¹ - (3 / 25 - 9 / 25 * Complex.I) * (z ^ 2)⁻¹))
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹) := by
  let a : ℂ := 1 / 5 - 3 / 5 * Complex.I
  have ha_norm : ‖a‖ ≤ 1 := by
    calc ‖a‖ ≤ ‖(1 / 5 : ℂ)‖ + ‖(3 / 5 : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = 1 / 5 + 3 / 5 := by norm_num
      _ ≤ 1 := by norm_num
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) 3).compl_mem_cocompact] with z hz_ball
  have hz3 : 3 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hza_lb : ‖z‖ / 2 ≤ ‖z - a‖ := by
    have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    linarith
  have hza_ne : z - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let q : ℂ[X] := Polynomial.X + Polynomial.C (-(1 / 5 : ℂ) + 3 / 5 * Complex.I)
  have hq_ev : q.eval z = z - a := by dsimp [q, a]; simp; ring
  have hev : RatFunc.evalAt z workedExampleR2 = -(3 / 5 : ℂ) / (z - a) := by
    rw [workedExampleR2_eq_algebraMap_div, RatFunc.evalAt_div_algebraMap (hq_ev ▸ hza_ne), hq_ev]
    simp
  have hrem : -(3 / 5 : ℂ) / (z - a) -
      (-(3 / 5 : ℂ) * z⁻¹ - (3 / 25 - 9 / 25 * Complex.I) * (z ^ 2)⁻¹) =
      (-(3 / 5 : ℂ) * a ^ 2) / (z ^ 2 * (z - a)) := by
    have ha_coeff : (3 / 25 - 9 / 25 * Complex.I : ℂ) = (3 / 5 : ℂ) * a := by dsimp [a]; ring
    rw [ha_coeff]
    field_simp [hz0, hza_ne]
    ring
  rw [hev, hrem, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3)),
    div_le_iff₀ (mul_pos (pow_pos (by linarith) 2) (by linarith))]
  have hnum_le : ‖-(3 / 5 : ℂ)‖ * ‖a‖ ^ 2 ≤ 1 := by
    have h1 : ‖-(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
    have h2 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha_norm
    rw [h1]; linarith
  have hden_lb : (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * (‖z‖ / 2)) = 1 / 2 := by
    have hz_ne : ‖z‖ ≠ 0 := by linarith
    field_simp [hz_ne]
  have hstep : 1 ≤ 2 * (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * ‖z - a‖) := by
    calc (1 : ℝ) = 2 * ((‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * (‖z‖ / 2))) := by rw [hden_lb]; ring
      _ ≤ 2 * ((‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * ‖z - a‖)) := by gcongr
      _ = 2 * (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * ‖z - a‖) := by ring
  exact hnum_le.trans hstep

/-- Asymptotic expansion $R_1(z) = (1 - 2\mathrm{i}) + 3\mathrm{i} z^{-1} + O(\|z\|^{-2})$ as
$z \to \infty$ for `workedExampleR1`. -/
theorem isBigO_workedExampleR1 :
    (fun z : ℂ ↦ RatFunc.evalAt z workedExampleR1 - ((1 - 2 * Complex.I) + (3 * Complex.I) * z⁻¹))
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) 3).compl_mem_cocompact] with z hz_ball
  have hz3 : 3 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hz1_lb : ‖z‖ / 2 ≤ ‖z + 1‖ := by
    have htri : ‖z‖ - ‖(-1 : ℂ)‖ ≤ ‖z - (-1 : ℂ)‖ := norm_sub_norm_le z (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one] at htri
    linarith
  have hz1_ne : z + 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let p : ℂ[X] := Polynomial.C (1 - 2 * Complex.I) * Polynomial.X + Polynomial.C (1 + Complex.I)
  let q : ℂ[X] := Polynomial.X + 1
  have halg : workedExampleR1 =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [workedExampleR1_eq_div]; simp [p, q, map_add, map_mul]
  have hq_ev : q.eval z = z + 1 := by dsimp [q]; simp
  have hev : RatFunc.evalAt z workedExampleR1 =
      ((1 - 2 * Complex.I) * z + (1 + Complex.I)) / (z + 1) := by
    rw [halg, RatFunc.evalAt_div_algebraMap (hq_ev ▸ hz1_ne), hq_ev]
    dsimp [p]; simp
  have hrem : ((1 - 2 * Complex.I) * z + (1 + Complex.I)) / (z + 1) -
      ((1 - 2 * Complex.I) + (3 * Complex.I) * z⁻¹) = (-3 * Complex.I) / (z * (z + 1)) := by
    field_simp [hz0, hz1_ne]; ring
  rw [hev, hrem, norm_div, norm_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 2)),
    div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hnum : ‖(-3 : ℂ)‖ * ‖Complex.I‖ = 3 := by norm_num
  have hden : (‖z‖ ^ 2)⁻¹ * (‖z‖ * (‖z‖ / 2)) = 1 / 2 := by
    have hz_ne : ‖z‖ ≠ 0 := by linarith
    field_simp [hz_ne]
  rw [hnum]
  calc (3 : ℝ) = 6 * ((‖z‖ ^ 2)⁻¹ * (‖z‖ * (‖z‖ / 2))) := by rw [hden]; ring
    _ ≤ 6 * ((‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖z + 1‖)) := by gcongr
    _ = 6 * (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖z + 1‖) := by ring

/-- Asymptotic expansion $R(z) = z^{-1} + 2 z^{-2} + O(\|z\|^{-3})$ as $z \to \infty$ for
`workedExampleR`. -/
theorem isBigO_workedExampleR :
    (fun z : ℂ ↦ RatFunc.evalAt z workedExampleR - (z⁻¹ + 2 * (z ^ 2)⁻¹))
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) 3).compl_mem_cocompact] with z hz_ball
  have hz3 : 3 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hquad_lb : ‖z‖ ^ 2 / 2 ≤ ‖z ^ 2 - z + 1‖ := by
    have htri1 : ‖z ^ 2‖ - ‖z - 1‖ ≤ ‖z ^ 2 - (z - 1)‖ := norm_sub_norm_le (z ^ 2) (z - 1)
    have htri2 : ‖z - 1‖ ≤ ‖z‖ + 1 := (norm_sub_le z 1).trans_eq (by simp)
    rw [norm_pow, show z ^ 2 - (z - 1) = z ^ 2 - z + 1 by ring] at htri1
    nlinarith
  have hquad_pos : 0 < ‖z ^ 2 - z + 1‖ := lt_of_lt_of_le (by positivity) hquad_lb
  have hquad_ne : z ^ 2 - z + 1 ≠ 0 := norm_ne_zero_iff.mp hquad_pos.ne'
  let q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hq_ev : q.eval z = z ^ 2 - z + 1 := by dsimp [q]; simp
  have hev : RatFunc.evalAt z workedExampleR = (z + 1) / (z ^ 2 - z + 1) := by
    rw [workedExampleR_eq_algebraMap_div, RatFunc.evalAt_div_algebraMap (hq_ev ▸ hquad_ne), hq_ev]
    simp
  have hrem : (z + 1) / (z ^ 2 - z + 1) - (z⁻¹ + 2 * (z ^ 2)⁻¹) =
      (z - 2) / (z ^ 2 * (z ^ 2 - z + 1)) := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hsum : z⁻¹ + 2 * (z ^ 2)⁻¹ = (z + 2) / z ^ 2 := by
      rw [eq_div_iff hz2, add_mul, mul_assoc, inv_mul_cancel₀ hz2, mul_one,
        show z ^ 2 = z * z by ring, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul, add_comm]
    rw [hsum, div_sub_div _ _ hquad_ne hz2, div_eq_div_iff (mul_ne_zero hquad_ne hz2)
      (mul_ne_zero hz2 hquad_ne)]
    ring
  rw [hev, hrem, norm_div, norm_mul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3)),
    div_le_iff₀ (mul_pos (pow_pos (by linarith) 2) hquad_pos)]
  have hnum_ub : ‖z - 2‖ ≤ 2 * ‖z‖ := by
    have htri : ‖z - 2‖ ≤ ‖z‖ + 2 := (norm_sub_le z 2).trans_eq (by norm_num)
    linarith
  have hden : (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * (‖z‖ ^ 2 / 2)) = ‖z‖ / 2 := by
    have hz_ne : ‖z‖ ≠ 0 := by linarith
    field_simp [hz_ne]
  calc ‖z - 2‖ ≤ 2 * ‖z‖ := hnum_ub
    _ = 4 * ((‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * (‖z‖ ^ 2 / 2))) := by rw [hden]; ring
    _ ≤ 4 * ((‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * ‖z ^ 2 - z + 1‖)) := by gcongr
    _ = 4 * (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2 * ‖z ^ 2 - z + 1‖) := by ring

/-- `workedExampleR` satisfies `RatFunc.IsMultipointPade 2` for nodes `![1 + i, 1 - i]`, values
`![1 - 2i, 1 + 2i]`, and asymptotic coefficients `![1, 2]`, and is the unique such rational
approximant. -/
theorem unique_isMultipointPade_workedExampleR :
    RatFunc.IsMultipointPade 2 ![1 + Complex.I, 1 - Complex.I]
        ![1 - 2 * Complex.I, 1 + 2 * Complex.I] ![1, 2] workedExampleR ∧
      ∀ S : RatFunc ℂ,
        RatFunc.IsMultipointPade 2 ![1 + Complex.I, 1 - Complex.I]
          ![1 - 2 * Complex.I, 1 + 2 * Complex.I] ![1, 2] S → S = workedExampleR := by
  have hdeg := hasExactDegree_workedExampleR
  rw [RatFunc.hasExactDegree_iff] at hdeg
  have hasymp : (fun z : ℂ ↦ RatFunc.evalAt z workedExampleR -
      ∑ j : Fin 2, (![(1 : ℂ), 2] j) * (z ^ (j.1 + 1))⁻¹)
      =O[cocompact ℂ] (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹) := by
    refine isBigO_workedExampleR.congr_left fun z ↦ ?_
    rw [Fin.sum_univ_two]
    simp [pow_one]
  obtain ⟨hlt, hinf⟩ := (RatFunc.isBigO_evalAt_sub_sum_fin_iff workedExampleR ![1, 2]).mp hasymp
  have hmp : RatFunc.IsMultipointPade 2 ![1 + Complex.I, 1 - Complex.I]
      ![1 - 2 * Complex.I, 1 + 2 * Complex.I] ![1, 2] workedExampleR := by
    rw [RatFunc.isMultipointPade_iff]
    refine ⟨hdeg.2.2.le, hlt, fun j ↦ ?_, hinf⟩
    fin_cases j
    · exact evalAt_workedExampleR_one_add_I
    · exact evalAt_workedExampleR_one_sub_I
  have hinj : Function.Injective (![1 + Complex.I, 1 - Complex.I] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · have him := congrArg Complex.im hij; simp at him; linarith
    · have him := congrArg Complex.im hij; simp at him; linarith
  exact ⟨hmp, fun S hS ↦ RatFunc.eq_of_isMultipointPade rfl hinj hS hmp⟩

/-- Conjugation invariance (`workedExampleR` is a real rational function). -/
theorem mapRingEquiv_conj_workedExampleR :
    TauCeti.RatFunc.mapRingEquiv Complex.conjAe.toRingEquiv workedExampleR = workedExampleR := by
  rw [workedExampleR_eq_div]
  simp

end WorkedExample

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witness on $L^1(0, \infty)$ -/

section IntendedDomainWitness

/-- Non-degenerate real-valued damped-sinusoid target
$f(x) = \mathrm{e}^{-x}(\cos x + 3 \sin x)$ on $[0, \infty)$. -/
noncomputable def dampedCosSinWitness (x : ℝ) : ℝ :=
  Real.exp (-x) * (Real.cos x + 3 * Real.sin x)

lemma dampedCosSinWitness_def (x : ℝ) :
    dampedCosSinWitness x = Real.exp (-x) * (Real.cos x + 3 * Real.sin x) := rfl

/-- Rational Laplace transform $R_{\mathrm{wit}}(z) = \frac{z + 4}{z^2 + 2 z + 2}$ of
`dampedCosSinWitness`. -/
noncomputable def dampedCosSinRatFunc : RatFunc ℂ :=
  (RatFunc.X + RatFunc.C 4) / (RatFunc.X ^ 2 + RatFunc.C 2 * RatFunc.X + RatFunc.C 2)

lemma dampedCosSinRatFunc_def :
    dampedCosSinRatFunc =
      (RatFunc.X + RatFunc.C 4) / (RatFunc.X ^ 2 + RatFunc.C 2 * RatFunc.X + RatFunc.C 2) := rfl

/-- Complex exponential-sum representation of `dampedCosSinWitness` with conjugate-pair residues
$\frac{1 \mp 3\mathrm{i}}{2}$ and exponents $1 \mp \mathrm{i}$. -/
theorem ofReal_dampedCosSinWitness_eq_expSum (x : ℝ) :
    (dampedCosSinWitness x : ℂ) =
      expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
        ![1 - Complex.I, 1 + Complex.I] x := by
  rw [dampedCosSinWitness_def, expSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [Complex.cos, Complex.sin]
  have he1 : -(1 - Complex.I) * (x : ℂ) = -(x : ℂ) + (x : ℂ) * Complex.I := by ring
  have he2 : -(1 + Complex.I) * (x : ℂ) = -(x : ℂ) + (-(x : ℂ) * Complex.I) := by ring
  rw [he1, he2, Complex.exp_add, Complex.exp_add]
  ring

@[simp, grind =]
lemma dampedCosSinWitness_zero : dampedCosSinWitness 0 = 1 := by
  simp [dampedCosSinWitness_def]

/-- `dampedCosSinWitness 0` is nonzero ($\xi_0 = 1 \ne 0$). -/
theorem dampedCosSinWitness_zero_ne_zero : dampedCosSinWitness 0 ≠ 0 := by
  simp

/-- `dampedCosSinWitness` belongs to $L^1(0, \infty)$. -/
theorem integrableOn_dampedCosSinWitness_Ioi :
    IntegrableOn dampedCosSinWitness (Ioi 0) volume := by
  have hexp : IntegrableOn
      (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
        ![1 - Complex.I, 1 + Complex.I]) (Ioi 0) volume := by
    refine integrableOn_expSum_Ioi fun j _ ↦ ?_
    fin_cases j <;> simp
  have hre : (fun x : ℝ ↦ (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
      ![1 - Complex.I, 1 + Complex.I] x).re) = dampedCosSinWitness := by
    ext x; rw [← ofReal_dampedCosSinWitness_eq_expSum, Complex.ofReal_re]
  exact hre ▸ hexp.re

private lemma iteratedDeriv_zero_expSum_dampedCosSin :
    iteratedDeriv 0
        (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
          ![1 - Complex.I, 1 + Complex.I]) 0 = 1 ∧
      iteratedDeriv 1
        (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
          ![1 - Complex.I, 1 + Complex.I]) 0 = 2 := by
  rw [iteratedDeriv_expSum_zero, iteratedDeriv_expSum_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one]
  refine ⟨by ring, ?_⟩
  linear_combination (-3 : ℂ) * Complex.I_sq

/-- Small-$x$ asymptotic expansion $\mathrm{e}^{-x}(\cos x + 3 \sin x) - (1 + 2 x) = O(x^2)$ as
$x \to 0^+$. -/
theorem isBigO_dampedCosSinWitness_sub_linear :
    (fun x : ℝ ↦ dampedCosSinWitness x - (1 + 2 * x)) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ 2) := by
  have hφ := isBigO_expSum_sub_taylor
    ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2] ![1 - Complex.I, 1 + Complex.I] 2
  obtain ⟨hd0, hd1⟩ := iteratedDeriv_zero_expSum_dampedCosSin
  obtain ⟨C, hC⟩ := isBigO_iff.mp hφ
  rw [isBigO_iff]
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  have hcast : expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
        ![1 - Complex.I, 1 + Complex.I] x -
      ∑ j : Fin 2, iteratedDeriv j.1
        (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
          ![1 - Complex.I, 1 + Complex.I]) 0 *
        ((x ^ j.1 / (j.1.factorial : ℝ) : ℝ) : ℂ) =
      ((dampedCosSinWitness x - (1 + 2 * x) : ℝ) : ℂ) := by
    rw [← ofReal_dampedCosSinWitness_eq_expSum, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hd0, hd1, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, pow_zero, pow_one]
    push_cast; ring
  rwa [hcast, Complex.norm_real] at hx

/-- Closed-form Laplace transform $F(z) = \frac{z + 4}{z^2 + 2 z + 2}$ of `dampedCosSinWitness` for
all $z \in \mathbb{C}$ with $\mathrm{Re}(z) > -1$. -/
theorem realLaplace_dampedCosSinWitness {z : ℂ} (hz : -1 < z.re) :
    realLaplace dampedCosSinWitness z = (z + 4) / (z ^ 2 + 2 * z + 2) := by
  have heq : realLaplace dampedCosSinWitness z =
      complexLaplace (expSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
        ![1 - Complex.I, 1 + Complex.I]) z := by
    rw [realLaplace_def]
    congr 1; ext x; exact ofReal_dampedCosSinWitness_eq_expSum x
  have hpos : ∀ j : Fin 2, 0 < (z + (![1 - Complex.I, 1 + Complex.I] j)).re := fun j ↦ by
    fin_cases j <;> (simp; linarith)
  have hne0 : z + (1 - Complex.I) ≠ 0 := fun h0 ↦ by
    have := hpos 0; simp [h0] at this
  have hne1 : z + (1 + Complex.I) ≠ 0 := fun h0 ↦ by
    have := hpos 1; simp [h0] at this
  have hprod : (z + (1 - Complex.I)) * (z + (1 + Complex.I)) = z ^ 2 + 2 * z + 2 := by
    linear_combination -Complex.I_sq
  have hquad_ne : z ^ 2 + 2 * z + 2 ≠ 0 := hprod ▸ mul_ne_zero hne0 hne1
  rw [heq, complexLaplace_expSum_of_pos_re _ hpos, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_add_div _ _ hne0 hne1, hprod, div_left_inj₀ hquad_ne]
  linear_combination (-3 : ℂ) * Complex.I_sq

/-- Partial-fraction decomposition of `dampedCosSinRatFunc` as `RatFunc.simplePoleSum`. -/
theorem dampedCosSinRatFunc_eq_simplePoleSum :
    dampedCosSinRatFunc =
      RatFunc.simplePoleSum ![(1 - 3 * Complex.I) / 2, (1 + 3 * Complex.I) / 2]
        ![1 - Complex.I, 1 + Complex.I] := by
  have hne0 : (RatFunc.X + RatFunc.C (1 - Complex.I) : RatFunc ℂ) ≠ 0 :=
    ratFunc_linear_ne_zero _
  have hne1 : (RatFunc.X + RatFunc.C (1 + Complex.I) : RatFunc ℂ) ≠ 0 :=
    ratFunc_linear_ne_zero _
  have hprod : (RatFunc.X + RatFunc.C (1 - Complex.I)) *
      (RatFunc.X + RatFunc.C (1 + Complex.I)) =
      (RatFunc.X ^ 2 + RatFunc.C 2 * RatFunc.X + RatFunc.C 2 : RatFunc ℂ) := by
    have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [map_sub, map_add, map_one, map_ofNat]
    linear_combination -hI2
  have hquad_ne : (RatFunc.X ^ 2 + RatFunc.C 2 * RatFunc.X + RatFunc.C 2 : RatFunc ℂ) ≠ 0 :=
    hprod ▸ mul_ne_zero hne0 hne1
  rw [dampedCosSinRatFunc_def, RatFunc.simplePoleSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_add_div _ _ hne0 hne1, hprod, div_left_inj₀ hquad_ne]
  have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat]
  linear_combination (3 : RatFunc ℂ) * hI2

/-- `dampedCosSinRatFunc` has exact rational degree $[1 / 2]$. -/
theorem hasExactDegree_dampedCosSinRatFunc : dampedCosSinRatFunc.HasExactDegree 1 2 := by
  let p : ℂ[X] := Polynomial.X + Polynomial.C 4
  let q : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have halg : dampedCosSinRatFunc =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [dampedCosSinRatFunc_def]; simp [p, q, map_add, map_mul, map_pow]
  have hp0 : p ≠ 0 := (Polynomial.monic_X_add_C 4).ne_zero
  have hq_monic : q.Monic := by
    dsimp [q]
    have hdeg_lt : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℂ[X]).degree <
        (Polynomial.X ^ 2 : ℂ[X]).degree := by
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le 2).trans_lt (by simp)
      · exact Polynomial.degree_C_le.trans_lt (by simp)
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hpq : IsCoprime p q := by
    refine ⟨Polynomial.C (1 / 10 : ℂ) * (-Polynomial.X + Polynomial.C 2),
      Polynomial.C (1 / 10 : ℂ), ?_⟩
    have hpoly : Polynomial.C (1 / 10 : ℂ) * (-Polynomial.X + Polynomial.C 2) * p +
        Polynomial.C (1 / 10 : ℂ) * q =
        Polynomial.C (1 / 10 : ℂ) * ((-Polynomial.X + Polynomial.C 2) * p + q) := by ring
    have h10 : (-Polynomial.X + Polynomial.C 2) * p + q = Polynomial.C 10 := by
      calc (-Polynomial.X + Polynomial.C 2) * p + q
        _ = (Polynomial.C 2 - Polynomial.C 4 + Polynomial.C 2) * Polynomial.X +
              (Polynomial.C 2 * Polynomial.C 4 + Polynomial.C 2) := by dsimp [p, q]; ring
        _ = Polynomial.C 10 := by
          simp only [← Polynomial.C_sub, ← Polynomial.C_mul, ← Polynomial.C_add]
          norm_num
    rw [hpoly, h10, ← Polynomial.C_mul]; norm_num
  have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_add_C 4
  have hq_deg : q.natDegree = 2 := by
    have hdeg_lt : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℂ[X]).natDegree <
        (Polynomial.X ^ 2 : ℂ[X]).natDegree := by
      have hle : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℂ[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (by simp)
        · simp
      have : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℂ[X]).natDegree < 2 :=
        Nat.lt_succ_of_le hle
      rwa [Polynomial.natDegree_X_pow]
    dsimp [q]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt,
      Polynomial.natDegree_X_pow]
  rw [halg]
  exact RatFunc.hasExactDegree_of_isCoprime hp0 hq_monic.ne_zero hpq hp_deg hq_deg

/-- Joint intended-domain non-vacuity theorem: `dampedCosSinWitness` belongs to $L^1(0, \infty)$,
satisfies the small-$x$ Taylor asymptotic with $\xi = [1, 2]$, and `dampedCosSinRatFunc` solves
`IsLaplaceMultipointPade 2` at `sectorBoundaryNode 2 1 1` with exact degree $[1/2]$. -/
theorem isLaplaceMultipointPade_dampedCosSinWitness :
    IntegrableOn dampedCosSinWitness (Ioi 0) volume ∧
      ((fun x : ℝ ↦ dampedCosSinWitness x - ∑ j : Fin 2, (![1, 2] j) * (x ^ j.1 / j.1.factorial))
        =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ 2)) ∧
      dampedCosSinRatFunc.HasExactDegree 1 2 ∧
      IsLaplaceMultipointPade 2 dampedCosSinWitness (sectorBoundaryNode 2 1 1) ![1, 2]
        dampedCosSinRatFunc := by
  refine ⟨integrableOn_dampedCosSinWitness_Ioi, ?_, hasExactDegree_dampedCosSinRatFunc, ?_⟩
  · refine isBigO_dampedCosSinWitness_sub_linear.congr_left fun x ↦ ?_
    rw [Fin.sum_univ_two]; norm_num
  · rw [isLaplaceMultipointPade_iff]
    refine ⟨⟨_, _, dampedCosSinRatFunc_eq_simplePoleSum⟩, fun j ↦ ?_, ?_⟩
    · let p : ℂ[X] := Polynomial.X + Polynomial.C 4
      let q : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
      have halg : dampedCosSinRatFunc =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
        rw [dampedCosSinRatFunc_def]; simp [p, q, map_add, map_mul, map_pow]
      have hz_re : -1 < (sectorBoundaryNode 2 1 1 j).re := by
        have hnn := sectorBoundaryNode_re_nonneg (by norm_num : (0 : ℝ) ≤ 1) (B := 1) j
        linarith
      have hq_ne : q.eval (sectorBoundaryNode 2 1 1 j) ≠ 0 := by
        fin_cases j
        · rw [sectorBoundaryNode_zero (by omega) 1 1]
          dsimp [q]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, one_mul]
          intro h0
          have him := congrArg Complex.im h0
          simp [sq] at him
          norm_num at him
        · rw [show (⟨1, by omega⟩ : Fin 2) = ⟨2 - 1, by omega⟩ from rfl,
            sectorBoundaryNode_last (by omega) 1 1]
          dsimp [q]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, one_mul]
          intro h0
          have him := congrArg Complex.im h0
          simp [sq] at him
          norm_num at him
      rw [halg]
      refine ⟨RatFunc.not_hasPoleAt_div_algebraMap hq_ne, ?_⟩
      rw [RatFunc.evalAt_div_algebraMap hq_ne, realLaplace_dampedCosSinWitness hz_re]
      dsimp [p, q]; simp
    · rw [dampedCosSinRatFunc_eq_simplePoleSum,
        isBigO_simplePoleSum_iff_iteratedDeriv_expSum_zero]
      obtain ⟨hd0, hd1⟩ := iteratedDeriv_zero_expSum_dampedCosSin
      intro j
      fin_cases j
      · simpa using hd0
      · simpa using hd1

end IntendedDomainWitness

end LaplaceTransform

end Papers.arxiv_2508_19095
