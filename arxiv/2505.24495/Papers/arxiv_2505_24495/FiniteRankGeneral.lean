module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Kumar Maiti, Satyajit Sahoo,
   Gorachand Chakraborty, "Convexity of the Berezin range of operators on
   $\mathcal{H}_\gamma(\mathbb{D})$", arXiv:2505.24495, https://arxiv.org/abs/2505.24495. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24495.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Convexity of Berezin Ranges of Finite-Rank Operators on $\mathcal{H}_\gamma(\mathbb{D})$

Formalizes finite-rank and infinite orthogonal rank-one sum Berezin range theorems on
$\mathcal{H}_\gamma(\mathbb{D})$ (`Complex.WeightedHardySpace (hγWeight γ)`), Case-1
disproofs/repairs for the infinite series, and the non-convex rank-one counterexample.

## Main declarations & source correspondence (`main.tex`)

* Helpers: `berezinTransform_{zero,add,sub,smul,finset_sum}`, `berezinRange_zero`,
  `tendsto_hγWeight_atTop_nhds_zero`, `tendsto_hγWeight_atTop_atTop`.
* Theorem 3.3 (`\label{th:finite sum of inner product}`, L356–376) & Remark 3.5 (L377–379):
  `finiteMonomialSumOp`, `berezinTransform_finiteMonomialSumOp`, `thm_3_3`,
  `remark_3_3_hardy_bergman`.
* Theorem 3.4 (`\label{th:sum_infty}`, L408–453) & Remark 3.6 (L454–456):
  `geomRankOneKernelBerezin`, `hasSum_berezinTransform_geomRankOne`, `thm_3_4_kernel_range`,
  `thm_3_4_unbounded_disproof`, `T₁`, `thm_3_4_gamma_one_not_compact`,
  `thm_3_4_zero_coeff_disproof`, `T_gt1`, `thm_3_4_compact_op_of_one_lt`, `remark_3_4_bergman`.
* Theorem 3.5 (`\label{th:generalized finite sum}`, L486–505): `selfAdjointFiniteRankOp`,
  `berezinTransform_selfAdjointFiniteRankOp`, `thm_3_5`.
* Theorem 3.6 (`\label{th:more generalized finite sum}`, L535–563) & Corollary 3.1
  (`\label{cor:real_part}`, L564–572): `generalFiniteRankOp`,
  `berezinTransform_generalFiniteRankOp_conj`, `thm_3_6`, `cor_3_1`.
* Example 3.1 (L574–611): `example_3_1_op`, `berezinTransform_example_3_1_op`,
  `example_3_1_not_convex`.

## Formalization Notes

* **Theorem 3.4** (`main.tex:408-418`): (1) for $0 < \gamma < 1$, $\beta_n(\gamma) \to \infty$,
  so no bounded operator realizes the sum ($a \neq 0$) or has range $[0, \infty)$
  (`thm_3_4_unbounded_disproof`); (2) for $\gamma = 1, a \neq 0$, the SOT limit `T₁ a` has range
  $[0, |a|^2)$ and is self-adjoint but not compact (`thm_3_4_gamma_one_not_compact`); (3) for
  $a = 0 \in \mathbb{D}, \gamma \le 1$, the operator is $0$ with range $\{0\}$, disagreeing with
  $\emptyset$ and $[0, \infty)$ (`thm_3_4_zero_coeff_disproof`); (4) for $1 < \gamma \le 2$,
  $\sum_n \|\langle \cdot, a z^n \rangle a z^n\|$ diverges, though orthogonal partial sums
  converge in operator norm to `T_gt1` (`thm_3_4_compact_op_of_one_lt`).
* **Remarks 3.5 and 3.6** (`main.tex:378, 455`): typos omitting $a_i$ in Remark 3.5 and
  $\sum_{n=1}^\infty$ in Remark 3.6; formalized with the intended formulas.
-/

public section

noncomputable section

open Complex (WeightedHardySpace)
open Complex.WeightedHardySpace (monomial hilbertBasis reproducingKernel reproducingKernel_ne_zero)
open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open scoped Papers.arxiv_2505_24495

namespace Papers.arxiv_2505_24495

/-! ### Section 1: Berezin Linearity, Finite-Rank Compactness, and Weight Asymptotics -/

section Helpers

variable {β : ℕ → ℝ} [Complex.IsDiscWeight β]

/-- The Berezin transform of the zero operator vanishes identically. -/
@[simp, grind =]
theorem berezinTransform_zero (z : ℂ) :
    berezinTransform (0 : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) z = 0 := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
    simp [berezinTransform_apply_of_mem_ball, berezinTransform_apply_of_notMem_ball, hz]

/-- Additivity of `berezinTransform` in the operator argument. -/
theorem berezinTransform_add (S T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) (z : ℂ) :
    berezinTransform (S + T) z = berezinTransform S z + berezinTransform T z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
    simp [berezinTransform_apply_of_mem_ball, berezinTransform_apply_of_notMem_ball, hz,
      inner_add_right]

/-- Subtracting operators subtracts their Berezin transforms. -/
theorem berezinTransform_sub (S T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) (z : ℂ) :
    berezinTransform (S - T) z = berezinTransform S z - berezinTransform T z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
    simp [berezinTransform_apply_of_mem_ball, berezinTransform_apply_of_notMem_ball, hz,
      inner_sub_right]

/-- Complex linearity of `berezinTransform` under scalar multiplication of operators. -/
theorem berezinTransform_smul (c : ℂ) (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)
    (z : ℂ) : berezinTransform (c • T) z = c * berezinTransform T z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
    simp [berezinTransform_apply_of_mem_ball, berezinTransform_apply_of_notMem_ball, hz,
      inner_smul_right]

/-- Finite additivity of `berezinTransform` over a `Finset`. -/
theorem berezinTransform_finset_sum {ι : Type*} (s : Finset ι)
    (T : ι → WeightedHardySpace β →L[ℂ] WeightedHardySpace β) (z : ℂ) :
    berezinTransform (∑ i ∈ s, T i) z = ∑ i ∈ s, berezinTransform (T i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, berezinTransform_add, ih]

/-- The Berezin range of the zero operator is `{0}`. -/
@[simp, grind =]
theorem berezinRange_zero :
    berezinRange (0 : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) = {(0 : ℂ)} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨berezinRange_nonempty _, fun w hw ↦ ?_⟩
  obtain ⟨z, _, rfl⟩ := mem_berezinRange_iff.mp hw; exact berezinTransform_zero z

private lemma berezinRange_eq_image_of_eqOn
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) {f : ℂ → ℂ}
    (hf : ∀ {lam : ℂ}, lam ∈ ball (0 : ℂ) 1 → berezinTransform T lam = f lam) :
    berezinRange T = f '' ball (0 : ℂ) 1 := by
  refine Set.ext fun w ↦ ?_; simp only [mem_berezinRange_iff, Set.mem_image]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h ▸ (hf hz).symm⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h ▸ hf hz⟩⟩

private lemma norm_berezinTransform_le_opNorm
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) (z : ℂ) :
    ‖berezinTransform T z‖ ≤ ‖T‖ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [berezinTransform_eq_rkhsBerezinTransform T hz]
    exact @norm_rkhsBerezinTransform_le_opNorm ℂ (WeightedHardySpace β) _ _ _
      (Complex.WeightedHardySpace.rkhs β) T z
  · rw [berezinTransform_apply_of_notMem_ball T hz, norm_zero]; exact norm_nonneg T

private lemma hasFiniteRange_rankOneOp (g h : WeightedHardySpace β) :
    ((rankOneOp g h : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) :
      WeightedHardySpace β →ₗ[ℂ] WeightedHardySpace β).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]; refine (Submodule.fg_span_singleton h).of_le ?_
  rintro _ ⟨f, rfl⟩; rw [ContinuousLinearMap.coe_coe, rankOneOp_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton h))

private lemma hasFiniteRange_finset_sum_rankOneOp {ι : Type*} (s : Finset ι)
    (g h : ι → WeightedHardySpace β) :
    (((∑ i ∈ s, rankOneOp (g i) (h i) : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) :
      WeightedHardySpace β →ₗ[ℂ] WeightedHardySpace β)).HasFiniteRange := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.HasFiniteRange.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ContinuousLinearMap.toLinearMap_add]
    exact (hasFiniteRange_rankOneOp (g i) (h i)).add ih

private lemma not_finiteDimensional_weightedHardySpace :
    ¬ FiniteDimensional ℂ (WeightedHardySpace β) := fun _ ↦ by
  have hlt := (hilbertBasis β).orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  simp only [Cardinal.mk_nat, lt_self_iff_false] at hlt

/-- For `1 < γ`, the weight sequence `hγWeight γ n` converges to `0` as `n → ∞`. -/
theorem tendsto_hγWeight_atTop_nhds_zero {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (hγWeight γ) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have heq : hγWeight γ = fun n : ℕ ↦
      Real.Gamma γ * (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + γ)) :=
    funext fun n ↦ by rw [hγWeight_apply_of_pos hγ0, Real.Gamma_nat_eq_factorial]; ring
  rw [heq]; simpa only [mul_zero] using
    (Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop hγ).const_mul (Real.Gamma γ)

/-- For `0 < γ < 1`, the weight sequence `hγWeight γ n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_hγWeight_atTop_atTop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (hγWeight γ) atTop atTop := by
  have hnhds : Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + γ) / Real.Gamma ((n : ℝ) + 1))
      atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop hγ1, Eventually.of_forall fun n ↦
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))⟩
  refine (hnhds.inv_tendsto_nhdsGT_zero.const_mul_atTop (Real.Gamma_pos_of_pos hγ0)).congr
    fun n ↦ ?_
  rw [Pi.inv_apply, inv_div, Real.Gamma_nat_eq_factorial, hγWeight_apply_of_pos hγ0]; ring

end Helpers

/-! ### Section 2: Finite Monomial Sums on $\mathcal{H}_\gamma(\mathbb{D})$ -/

section FiniteMonomialSums

/-- Finite-rank self-adjoint operator $\sum_{i=1}^n \langle \cdot, a_i z^i \rangle a_i z^i$ on
$\mathcal{H}_\gamma(\mathbb{D})$. -/
def finiteMonomialSumOp (γ : ℝ) (n : ℕ) (a : ℕ → ℂ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  ∑ i ∈ Finset.Icc 1 n, rankOneOp (a i • monomial (hγWeight γ) i) (a i • monomial (hγWeight γ) i)

theorem finiteMonomialSumOp_def (γ : ℝ) (n : ℕ) (a : ℕ → ℂ) :
    finiteMonomialSumOp γ n a = ∑ i ∈ Finset.Icc 1 n,
      rankOneOp (a i • monomial (hγWeight γ) i) (a i • monomial (hγWeight γ) i) := by rfl

@[simp, grind =]
theorem finiteMonomialSumOp_apply (γ : ℝ) (n : ℕ) (a : ℕ → ℂ)
    (f : WeightedHardySpace (hγWeight γ)) :
    finiteMonomialSumOp γ n a f = ∑ i ∈ Finset.Icc 1 n,
      ⟪a i • monomial (hγWeight γ) i, f⟫_ℂ • (a i • monomial (hγWeight γ) i) := by
  rw [finiteMonomialSumOp_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ rankOneOp_apply _ _ f

/-- Explicit Berezin transform of `finiteMonomialSumOp γ n a` on the open unit disc. -/
theorem berezinTransform_finiteMonomialSumOp {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (a : ℕ → ℂ)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (finiteMonomialSumOp γ n a) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ∑ i ∈ Finset.Icc 1 n, ‖a i‖ ^ 2 * ‖lam‖ ^ (2 * i) : ℝ) : ℂ) := by
  rw [finiteMonomialSumOp_def, berezinTransform_finset_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam]
  simp only [Complex.WeightedHardySpace.smul_apply,
    Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hlam, map_mul, map_pow,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hmul_a : starRingEnd ℂ (a i) * a i = (‖a i‖ : ℂ) ^ 2 := Complex.conj_mul' (a i)
  have hmul_l : starRingEnd ℂ lam ^ i * lam ^ i = (‖lam‖ : ℂ) ^ (2 * i) := by
    rw [← mul_pow, Complex.conj_mul', ← pow_mul]
  rw [show starRingEnd ℂ (a i) * starRingEnd ℂ lam ^ i * (a i * lam ^ i) =
      (starRingEnd ℂ (a i) * a i) * (starRingEnd ℂ lam ^ i * lam ^ i) by ring, hmul_a, hmul_l]

/-- Exact Berezin range `[0, M]` and convexity for `finiteMonomialSumOp γ n a`. -/
theorem thm_3_3 {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (a : ℕ → ℂ) :
    let M := sSup ((fun r : ℝ ↦ (1 - r ^ 2) ^ γ *
      ∑ i ∈ Finset.Icc 1 n, ‖a i‖ ^ 2 * r ^ (2 * i)) '' Set.Ico 0 1)
    berezinRange (finiteMonomialSumOp γ n a) = ((↑) : ℝ → ℂ) '' Set.Icc 0 M ∧
      Convex ℝ (berezinRange (finiteMonomialSumOp γ n a)) := by
  let φ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ γ * ∑ i ∈ Finset.Icc 1 n, ‖a i‖ ^ 2 * r ^ (2 * i)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]; rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero], mul_zero]
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hφ_cont.continuousOn
  obtain ⟨r_max, hr_max_mem, hr_max_le⟩ :
      ∃ r_max ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Ico (0 : ℝ) 1, φ r ≤ φ r_max := by
    rcases eq_or_lt_of_le hr₀_mem.2 with rfl | hr₀_lt
    · exact ⟨0, left_mem_Ico.mpr zero_lt_one, fun r hr ↦
        (hr₀_max (Set.Ico_subset_Icc_self hr)).trans_eq
          ((by simp [φ, Real.zero_rpow hγ.ne'] : φ 1 = 0).trans hφ0.symm)⟩
    · exact ⟨r₀, ⟨hr₀_mem.1, hr₀_lt⟩, fun r hr ↦ hr₀_max (Set.Ico_subset_Icc_self hr)⟩
  have hM_eq : sSup (φ '' Set.Ico 0 1) = φ r_max := le_antisymm
    (csSup_le ((Set.nonempty_Ico.mpr zero_lt_one).image φ) fun _ ⟨r, hr, h⟩ ↦ h ▸ hr_max_le r hr)
    (le_csSup ⟨φ r_max, fun _ ⟨r, hr, h⟩ ↦ h ▸ hr_max_le r hr⟩ ⟨r_max, hr_max_mem, rfl⟩)
  have himg_φ : φ '' Set.Ico 0 1 = Set.Icc 0 (φ r_max) := by
    refine Set.Subset.antisymm (fun _ ⟨r, hr, h⟩ ↦ h ▸ ⟨mul_nonneg
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) γ) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)), hr_max_le r hr⟩) fun y hy ↦ ?_
    have hivt := intermediate_value_Icc hr_max_mem.1 hφ_cont.continuousOn
    rw [hφ0] at hivt; obtain ⟨r, hr, rfl⟩ := hivt hy
    exact ⟨r, ⟨hr.1, hr.2.trans_lt hr_max_mem.2⟩, rfl⟩
  have hrange_eq :
      berezinRange (finiteMonomialSumOp γ n a) = ((↑) : ℝ → ℂ) '' Set.Icc 0 (φ r_max) := by
    rw [← himg_φ, ← Set.image_comp]; refine Set.ext fun w ↦ ?_
    simp only [mem_berezinRange_iff, Set.mem_image, Function.comp_apply]
    refine ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨‖lam‖, ⟨norm_nonneg lam, mem_ball_zero_iff.mp hlam⟩,
      h ▸ (berezinTransform_finiteMonomialSumOp hγ n a hlam).symm⟩, fun ⟨r, hr, h⟩ ↦ ?_⟩
    have hrc : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, Real.norm_of_nonneg hr.1] using hr.2
    exact ⟨(r : ℂ), hrc, by
      rw [← h, berezinTransform_finiteMonomialSumOp hγ n a hrc, Complex.norm_real,
        Real.norm_of_nonneg hr.1]⟩
  refine ⟨by rw [hM_eq]; exact hrange_eq, ?_⟩
  rw [hrange_eq]; exact (convex_Icc 0 (φ r_max)).linear_image Complex.ofRealCLM.toLinearMap

/-- Specializations of the finite monomial-sum Berezin range to Hardy (`γ = 1`) and Bergman
(`γ = 2`) spaces, including conjugation to `TauCeti.HardySpace`. -/
theorem remark_3_3_hardy_bergman (n : ℕ) (a : ℕ → ℂ) :
    (berezinRange (finiteMonomialSumOp 1 n a) = ((↑) : ℝ → ℂ) '' Set.Icc 0 (sSup
        ((fun r : ℝ ↦ (1 - r ^ 2) * ∑ i ∈ Finset.Icc 1 n, ‖a i‖ ^ 2 * r ^ (2 * i)) ''
          Set.Ico 0 1)) ∧
      Convex ℝ (berezinRange (finiteMonomialSumOp 1 n a)) ∧
      TauCeti.HardySpace.berezinRange
          ((hγOneEquiv : WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L
            finiteMonomialSumOp 1 n a ∘L
            (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] WeightedHardySpace (hγWeight 1))) =
        berezinRange (finiteMonomialSumOp 1 n a)) ∧
    (berezinRange (finiteMonomialSumOp 2 n a) = ((↑) : ℝ → ℂ) '' Set.Icc 0 (sSup
        ((fun r : ℝ ↦ (1 - r ^ 2) ^ 2 * ∑ i ∈ Finset.Icc 1 n, ‖a i‖ ^ 2 * r ^ (2 * i)) ''
          Set.Ico 0 1)) ∧
      Convex ℝ (berezinRange (finiteMonomialSumOp 2 n a))) := by
  have h1 := thm_3_3 zero_lt_one n a; have h2 := thm_3_3 (by norm_num : (0 : ℝ) < 2) n a
  simp only [Real.rpow_one] at h1; norm_cast at h2
  exact ⟨⟨h1.1, h1.2, berezinRange_hγOneEquiv_conj (finiteMonomialSumOp 1 n a)⟩, h2⟩

end FiniteMonomialSums

/-! ### Section 3: Infinite Geometric Rank-One Sums (`γ > 1`, `γ = 1`, `0 < γ < 1`) -/

section InfiniteMonomialSum

/-- Formal Berezin kernel $|a|^2 |\lambda|^2 (1 - |\lambda|^2)^{\gamma - 1}$ for the series
$\sum_{n=1}^\infty \langle \cdot, a z^n \rangle a z^n$. -/
def geomRankOneKernelBerezin (γ : ℝ) (a lam : ℂ) : ℂ :=
  ((‖a‖ ^ 2 * ‖lam‖ ^ 2 * (1 - ‖lam‖ ^ 2) ^ (γ - 1) : ℝ) : ℂ)

theorem geomRankOneKernelBerezin_def (γ : ℝ) (a lam : ℂ) :
    geomRankOneKernelBerezin γ a lam =
      ((‖a‖ ^ 2 * ‖lam‖ ^ 2 * (1 - ‖lam‖ ^ 2) ^ (γ - 1) : ℝ) : ℂ) := by rfl

/-- Pointwise summation of the Berezin transforms of the rank-one terms
$\langle \cdot, a z^{n+1} \rangle a z^{n+1}$ on `ball (0 : ℂ) 1`. -/
theorem hasSum_berezinTransform_geomRankOne {γ : ℝ} (hγ : 0 < γ) (a : ℂ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ berezinTransform (rankOneOp
      (a • monomial (hγWeight γ) (n + 1)) (a • monomial (hγWeight γ) (n + 1))) lam)
      (geomRankOneKernelBerezin γ a lam) := by
  have hr_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hpos : 0 < 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
  have hgeom := hasSum_geometric_of_lt_one (sq_nonneg ‖lam‖) (by nlinarith [norm_nonneg lam])
  have hlim : (1 - ‖lam‖ ^ 2) ^ γ * ‖a‖ ^ 2 * ‖lam‖ ^ 2 * (1 - ‖lam‖ ^ 2)⁻¹ =
      ‖a‖ ^ 2 * ‖lam‖ ^ 2 * (1 - ‖lam‖ ^ 2) ^ (γ - 1) := by
    rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]; ring
  have hcpx : HasSum (fun n : ℕ ↦
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖a‖ ^ 2 * ‖lam‖ ^ 2 * (‖lam‖ ^ 2) ^ n : ℝ) : ℂ))
      (geomRankOneKernelBerezin γ a lam) := by
    simpa only [Complex.ofRealCLM_apply, geomRankOneKernelBerezin_def] using
      Complex.ofRealCLM.hasSum (hlim ▸ hgeom.mul_left ((1 - ‖lam‖ ^ 2) ^ γ * ‖a‖ ^ 2 * ‖lam‖ ^ 2))
  refine hcpx.congr_fun fun n ↦ ?_
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam]
  simp only [Complex.WeightedHardySpace.smul_apply,
    Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hlam, map_mul, map_pow,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hmul_l : starRingEnd ℂ lam ^ (n + 1) * lam ^ (n + 1) =
      (‖lam‖ : ℂ) ^ 2 * ((‖lam‖ : ℂ) ^ 2) ^ n := by rw [← mul_pow, Complex.conj_mul', pow_succ']
  rw [show starRingEnd ℂ a * starRingEnd ℂ lam ^ (n + 1) * (a * lam ^ (n + 1)) =
      (starRingEnd ℂ a * a) * (starRingEnd ℂ lam ^ (n + 1) * lam ^ (n + 1)) by ring,
    Complex.conj_mul' a, hmul_l]; ring

private lemma rpow_sub_one_mul_bound {γ : ℝ} (hγ : 1 < γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t * (1 - t) ^ (γ - 1) ≤ (γ - 1) ^ (γ - 1) / γ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_mul]; positivity
  · have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hu : 0 < γ * t := mul_pos hγ0 ht_pos
    have hv : 0 < γ * (1 - t) / (γ - 1) := div_pos (mul_pos hγ0 h1t) hδ
    have hrhs : (γ - 1) * (γ * (1 - t) / (γ - 1) - 1) = 1 - γ * t := by field_simp [hδ.ne']; ring
    have hexp := Real.exp_le_exp.mpr (by
      linarith [Real.log_le_sub_one_of_pos hu,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hδ.le] :
      Real.log (γ * t) + (γ - 1) * Real.log (γ * (1 - t) / (γ - 1)) ≤ 0)
    rw [Real.exp_zero, Real.exp_add, Real.exp_log hu, mul_comm (γ - 1), ← Real.rpow_def_of_pos hv,
      mul_div_assoc, Real.mul_rpow hγ0.le (div_nonneg h1t.le hδ.le),
      Real.div_rpow h1t.le hδ.le] at hexp
    have hγ_pow : γ * γ ^ (γ - 1) = γ ^ γ := by
      nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ0, add_sub_cancel]
    have hcomb : t * (1 - t) ^ (γ - 1) * (γ ^ γ / (γ - 1) ^ (γ - 1)) ≤ 1 := by
      rw [show t * (1 - t) ^ (γ - 1) * (γ ^ γ / (γ - 1) ^ (γ - 1)) =
        γ * t * (γ ^ (γ - 1) * ((1 - t) ^ (γ - 1) / (γ - 1) ^ (γ - 1))) by rw [← hγ_pow]; ring]
      exact hexp
    calc t * (1 - t) ^ (γ - 1) ≤ 1 / (γ ^ γ / (γ - 1) ^ (γ - 1)) :=
          (le_div_iff₀ (by positivity)).mpr hcomb
      _ = (γ - 1) ^ (γ - 1) / γ ^ γ := by rw [one_div, inv_div]

/-- Exact image and convexity of the formal Berezin kernel `geomRankOneKernelBerezin γ a` over
`ball (0 : ℂ) 1` when `a ≠ 0` across `γ > 1`, `γ = 1`, and `0 < γ < 1`. -/
theorem thm_3_4_kernel_range {γ : ℝ} (hγ : 0 < γ) {a : ℂ} (ha : a ≠ 0) :
    (1 < γ → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * (γ - 1) ^ (γ - 1) / γ ^ γ)) ∧
      (γ = 1 → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
        ((↑) : ℝ → ℂ) '' Set.Ico 0 (‖a‖ ^ 2)) ∧
      (γ < 1 → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
        ((↑) : ℝ → ℂ) '' Set.Ici 0) ∧
      Convex ℝ (geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1) := by
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  let ψ : ℝ → ℝ := fun t ↦ ‖a‖ ^ 2 * t * (1 - t) ^ (γ - 1)
  have himg_eq : geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
      ((↑) : ℝ → ℂ) '' (ψ '' Set.Ico 0 1) := by
    rw [← Set.image_comp]
    refine Set.Subset.antisymm (fun _ ⟨lam, hlam, h⟩ ↦ h ▸ ⟨‖lam‖ ^ 2, ⟨sq_nonneg _,
      by nlinarith [norm_nonneg lam, mem_ball_zero_iff.mp hlam]⟩, rfl⟩) fun _ ⟨t, ht, h⟩ ↦ ?_
    have hr_ball : ((Real.sqrt t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
        Real.sqrt_lt' zero_lt_one]; simpa using ht.2
    refine ⟨((Real.sqrt t : ℝ) : ℂ), hr_ball, ?_⟩
    rw [← h]; change geomRankOneKernelBerezin γ a ((Real.sqrt t : ℝ) : ℂ) = (ψ t : ℂ)
    rw [geomRankOneKernelBerezin_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      Real.sq_sqrt ht.1]
  have hψ_cont : ContinuousOn ψ (Set.Ico 0 1) := (continuousOn_const.mul continuousOn_id).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ ht ↦
      Or.inl (sub_ne_zero.mpr ht.2.ne'))
  have h1 : 1 < γ → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
      ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * (γ - 1) ^ (γ - 1) / γ ^ γ) := fun hgt ↦ by
    rw [himg_eq]; congr 1
    have ht₀ : γ⁻¹ ∈ Set.Ico (0 : ℝ) 1 := ⟨inv_nonneg.mpr hγ.le, inv_lt_one_of_one_lt₀ hgt⟩
    have hψ_t₀ : ψ γ⁻¹ = ‖a‖ ^ 2 * (γ - 1) ^ (γ - 1) / γ ^ γ := by
      have hγpow : γ * γ ^ (γ - 1) = γ ^ γ := by
        nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ, add_sub_cancel]
      dsimp only [ψ]; rw [show (1 : ℝ) - γ⁻¹ = (γ - 1) / γ by field_simp [hγ.ne'],
        Real.div_rpow (sub_nonneg.mpr hgt.le) hγ.le, ← hγpow]; field_simp [hγ.ne']
    refine Set.Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸ ⟨mul_nonneg (mul_nonneg ha_pos.le ht.1)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _), ?_⟩) fun y hy ↦ ?_
    · rw [show ψ t = ‖a‖ ^ 2 * (t * (1 - t) ^ (γ - 1)) by dsimp only [ψ]; ring]
      exact (mul_le_mul_of_nonneg_left (rpow_sub_one_mul_bound hgt ht.1 ht.2) ha_pos.le).trans_eq
        (mul_div_assoc _ _ _).symm
    · have hivt := intermediate_value_Icc ht₀.1 (hψ_cont.mono (Set.Icc_subset_Ico_right ht₀.2))
      rw [show ψ 0 = 0 by simp [ψ], hψ_t₀] at hivt
      obtain ⟨t, ht, rfl⟩ := hivt hy; exact ⟨t, ⟨ht.1, ht.2.trans_lt ht₀.2⟩, rfl⟩
  have h2 : γ = 1 → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
      ((↑) : ℝ → ℂ) '' Set.Ico 0 (‖a‖ ^ 2) := by
    rintro rfl; rw [himg_eq]; congr 1
    have hψ_eq : ∀ t : ℝ, ψ t = ‖a‖ ^ 2 * t := fun t ↦ by simp [ψ]
    refine Set.Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) fun y hy ↦
      ⟨y / ‖a‖ ^ 2, ⟨div_nonneg hy.1 ha_pos.le, (div_lt_one ha_pos).mpr hy.2⟩,
        by rw [hψ_eq, mul_div_cancel₀ _ ha_pos.ne']⟩
    rw [hψ_eq]; exact ⟨mul_nonneg ha_pos.le ht.1, (mul_lt_iff_lt_one_right ha_pos).mpr ht.2⟩
  have h3 : γ < 1 → geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1 =
      ((↑) : ℝ → ℂ) '' Set.Ici 0 := fun hlt ↦ by
    rw [himg_eq]; congr 1
    refine Set.Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸ mul_nonneg (mul_nonneg ha_pos.le ht.1)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)) fun y hy ↦ ?_
    have hpos_α : 0 < 1 - γ := sub_pos.mpr hlt
    have ht_one_nhds : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    have hrpow_zero : Tendsto (fun t : ℝ ↦ (1 - t) ^ (1 - γ)) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [Real.zero_rpow hpos_α.ne'] using ht_one_nhds.rpow_const (.inr hpos_α.le),
        eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos (sub_pos.mpr ht) _⟩
    have hinv_top : Tendsto (fun t : ℝ ↦ (1 - t) ^ (γ - 1)) (𝓝[<] 1) atTop :=
      hrpow_zero.inv_tendsto_nhdsGT_zero.congr' <| by
        filter_upwards [eventually_nhdsWithin_of_forall fun t (ht : t < 1) ↦ ht] with t ht
        rw [Pi.inv_apply, ← Real.rpow_neg (sub_pos.mpr ht).le, neg_sub]
    have hconst : Tendsto (fun t : ℝ ↦ ‖a‖ ^ 2 * t) (𝓝[<] 1) (𝓝 (‖a‖ ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := ‖a‖ ^ 2)).mul tendsto_id).mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    obtain ⟨t₁, ht₁_mem, ht₁_le⟩ := (Filter.Eventually.and (Ico_mem_nhdsLT zero_lt_one)
      ((hconst.pos_mul_atTop ha_pos hinv_top).eventually_ge_atTop y)).exists
    have hivt :=
      intermediate_value_Icc ht₁_mem.1 (hψ_cont.mono (Set.Icc_subset_Ico_right ht₁_mem.2))
    rw [show ψ 0 = 0 by simp [ψ]] at hivt
    obtain ⟨t, ht, rfl⟩ := hivt ⟨hy, ht₁_le⟩; exact ⟨t, ⟨ht.1, ht.2.trans_lt ht₁_mem.2⟩, rfl⟩
  have hconv : Convex ℝ (geomRankOneKernelBerezin γ a '' ball (0 : ℂ) 1) := by
    rcases lt_trichotomy γ 1 with hlt | rfl | hgt
    · rw [h3 hlt]; exact (convex_Ici 0).linear_image Complex.ofRealCLM.toLinearMap
    · rw [h2 rfl]; exact (convex_Ico 0 _).linear_image Complex.ofRealCLM.toLinearMap
    · rw [h1 hgt]; exact (convex_Icc 0 _).linear_image Complex.ofRealCLM.toLinearMap
  exact ⟨h1, h2, h3, hconv⟩

/-- Disproof of boundedness and unbounded Berezin range when `0 < γ < 1` and `a ≠ 0`. -/
theorem thm_3_4_unbounded_disproof {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {a : ℂ} (ha : a ≠ 0) :
    (¬ ∃ T : WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ),
        berezinRange T = ((↑) : ℝ → ℂ) '' Set.Ici 0) ∧
    (¬ ∃ T : WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ),
        ∀ m : ℕ, 1 ≤ m → T (monomial (hγWeight γ) m) =
          ((‖a‖ ^ 2 * hγWeight γ m : ℝ) : ℂ) • monomial (hγWeight γ) m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    obtain ⟨z, _, hz⟩ := mem_berezinRange_iff.mp
      (hT ▸ ⟨‖T‖ + 1, Set.mem_Ici.mpr (by positivity), rfl⟩ :
        ((‖T‖ + 1 : ℝ) : ℂ) ∈ berezinRange T)
    have hle := norm_berezinTransform_le_opNorm T z
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg T])] at hle; linarith
  · rintro ⟨T, hT⟩
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    have hbound : ∀ m : ℕ, 1 ≤ m → hγWeight γ m ≤ ‖T‖ / ‖a‖ ^ 2 := fun m hm ↦ by
      have hnorm_m : 0 < ‖monomial (hγWeight γ) m‖ := by
        rw [Complex.WeightedHardySpace.norm_monomial]; exact Real.sqrt_pos.mpr (hγWeight_pos γ m)
      have hle := T.le_opNorm (monomial (hγWeight γ) m)
      rw [hT m hm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ha_pos.le (hγWeight_pos γ m).le)] at hle
      exact (le_div_iff₀ ha_pos).mpr (by linarith [le_of_mul_le_mul_right hle hnorm_m])
    obtain ⟨m, hm1, hm_gt⟩ := ((eventually_ge_atTop 1).and
      ((tendsto_hγWeight_atTop_atTop hγ0 hγ1).eventually_gt_atTop (‖T‖ / ‖a‖ ^ 2))).exists
    linarith [hbound m hm1]

/-- Strong-operator limit `|a|² (I - P₀)` of $\sum_{n=1}^\infty \langle \cdot, a z^n \rangle a z^n$
on $\mathcal{H}_1(\mathbb{D})$. -/
def T₁ (a : ℂ) : WeightedHardySpace (hγWeight 1) →L[ℂ] WeightedHardySpace (hγWeight 1) :=
  (‖a‖ ^ 2 : ℂ) • (ContinuousLinearMap.id ℂ _ -
    rankOneOp (monomial (hγWeight 1) 0) (monomial (hγWeight 1) 0))

theorem T₁_def (a : ℂ) :
    T₁ a = (‖a‖ ^ 2 : ℂ) • (ContinuousLinearMap.id ℂ _ -
      rankOneOp (monomial (hγWeight 1) 0) (monomial (hγWeight 1) 0)) := by rfl

@[simp, grind =]
theorem T₁_apply (a : ℂ) (f : WeightedHardySpace (hγWeight 1)) :
    T₁ a f = (‖a‖ ^ 2 : ℂ) • (f - ⟪monomial (hγWeight 1) 0, f⟫_ℂ • monomial (hγWeight 1) 0) := by
  rw [T₁_def, smul_apply, sub_apply, ContinuousLinearMap.id_apply, rankOneOp_apply]

private lemma rankOneOp_smul_monomial_apply {γ : ℝ} (a : ℂ) (k : ℕ)
    (f : WeightedHardySpace (hγWeight γ)) :
    rankOneOp (a • monomial (hγWeight γ) k) (a • monomial (hγWeight γ) k) f =
      (((‖a‖ ^ 2 * hγWeight γ k : ℝ) : ℂ) * f.coeff k) • monomial (hγWeight γ) k := by
  rw [rankOneOp_apply, inner_smul_left, smul_smul, Complex.WeightedHardySpace.inner_def,
    tsum_eq_single k (fun m hm ↦ by simp [hm])]
  simp only [Complex.WeightedHardySpace.coeff_monomial, ↓reduceIte, map_one, one_mul]
  congr 1; rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul' a]; ring

/-- For `γ = 1`, the partial sums converge in SOT to `T₁ a`, which is bounded and self-adjoint
with Berezin range `[0, |a|²)` for `a ≠ 0`, yet not compact. -/
theorem thm_3_4_gamma_one_not_compact (a : ℂ) :
    (∀ f : WeightedHardySpace (hγWeight 1),
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          rankOneOp (a • monomial (hγWeight 1) (n + 1)) (a • monomial (hγWeight 1) (n + 1)) f)
          atTop (𝓝 (T₁ a f))) ∧
      (T₁ a).adjoint = T₁ a ∧
      (a ≠ 0 → berezinRange (T₁ a) = ((↑) : ℝ → ℂ) '' Set.Ico 0 (‖a‖ ^ 2) ∧
        Convex ℝ (berezinRange (T₁ a)) ∧ ¬ IsCompactOperator (T₁ a)) := by
  have hsot : ∀ f : WeightedHardySpace (hγWeight 1),
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        rankOneOp (a • monomial (hγWeight 1) (n + 1)) (a • monomial (hγWeight 1) (n + 1)) f)
        atTop (𝓝 (T₁ a f)) := fun f ↦ by
    have hsum := (Complex.WeightedHardySpace.hasSum_coeff_smul_monomial f).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    have hinner0 : ⟪monomial (hγWeight 1) 0, f⟫_ℂ = f.coeff 0 := by
      rw [Complex.WeightedHardySpace.inner_def, tsum_eq_single 0 (fun m hm ↦ by simp [hm])]; simp
    have hbase : Tendsto (fun N : ℕ ↦ (‖a‖ ^ 2 : ℂ) •
        ((∑ n ∈ Finset.range (N + 1), f.coeff n • monomial (hγWeight 1) n) -
          f.coeff 0 • monomial (hγWeight 1) 0)) atTop (𝓝 (T₁ a f)) := by
      rw [T₁_apply, hinner0]
      exact (hsum.sub tendsto_const_nhds).const_smul (‖a‖ ^ 2 : ℂ)
    refine hbase.congr' (Eventually.of_forall fun N ↦ ?_)
    rw [Finset.sum_range_succ', add_sub_cancel_right, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [rankOneOp_smul_monomial_apply, hγWeight_one, mul_one, smul_smul, Complex.ofReal_pow]
  have hadj : (T₁ a).adjoint = T₁ a := by
    rw [T₁_def, map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_id, adjoint_rankOneOp,
      ← Complex.ofReal_pow, Complex.conj_ofReal]
  refine ⟨hsot, hadj, fun ha ↦ ?_⟩
  have hbt : ∀ {lam : ℂ}, lam ∈ ball (0 : ℂ) 1 →
      berezinTransform (T₁ a) lam = geomRankOneKernelBerezin 1 a lam := fun {lam} hlam ↦ by
    rw [T₁_def, berezinTransform_smul, berezinTransform_sub,
      berezinTransform_rankOneOp_hγWeight zero_lt_one _ _ hlam]
    have hid : berezinTransform
        (ContinuousLinearMap.id ℂ (WeightedHardySpace (hγWeight 1))) lam = 1 := by
      rw [berezinTransform_apply_of_mem_ball _ hlam, ContinuousLinearMap.id_apply,
        inner_self_eq_norm_sq_to_K, NormedSpace.norm_normalize (reproducingKernel_ne_zero _ hlam)]
      simp
    rw [hid, Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hlam, pow_zero, map_one,
      mul_one, mul_one, Real.rpow_one, geomRankOneKernelBerezin_def, sub_self, Real.rpow_zero,
      mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    push_cast; ring
  have hk := thm_3_4_kernel_range zero_lt_one ha
  rw [← berezinRange_eq_image_of_eqOn (T₁ a) hbt] at hk
  refine ⟨hk.2.1 rfl, hk.2.2.2, fun hcomp ↦ ?_⟩
  have hne : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne'
  have hid_eq : ((‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ • T₁ a +
      rankOneOp (monomial (hγWeight 1) 0) (monomial (hγWeight 1) 0) =
      ContinuousLinearMap.id ℂ _ := by
    rw [T₁_def, Complex.ofReal_pow, smul_smul, inv_mul_cancel₀ (by simpa using hne), one_smul,
      sub_add_cancel]
  have hid_comp : IsCompactOperator
      (id : WeightedHardySpace (hγWeight 1) → WeightedHardySpace (hγWeight 1)) := by
    change IsCompactOperator (ContinuousLinearMap.id ℂ (WeightedHardySpace (hγWeight 1)))
    rw [← hid_eq]; exact (hcomp.smul _).add (hasFiniteRange_rankOneOp _ _).isCompactOperator
  exact not_finiteDimensional_weightedHardySpace
    (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hid_comp)

/-- Case `a = 0 ∈ 𝔻`: for `γ = 1` and `γ : ℝ` (including `0 < γ < 1`), the operator is `0` with
Berezin range `{0}`, refuting the formula `∅` (`γ = 1`) and `[0, ∞)` (`0 < γ < 1`). -/
theorem thm_3_4_zero_coeff_disproof (γ : ℝ) :
    berezinRange (T₁ 0) = {(0 : ℂ)} ∧
      berezinRange (T₁ 0) ≠ ((↑) : ℝ → ℂ) '' Set.Ico 0 (‖(0 : ℂ)‖ ^ 2) ∧
      berezinRange
          (0 : WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ)) =
        {(0 : ℂ)} ∧
      berezinRange
          (0 : WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ)) ≠
        ((↑) : ℝ → ℂ) '' Set.Ici 0 := by
  have hT₁0 : T₁ 0 = 0 := by rw [T₁_def]; simp
  rw [hT₁0, berezinRange_zero]
  refine ⟨rfl, fun h ↦ ?_, berezinRange_zero, fun h ↦ ?_⟩
  · have h0 : (0 : ℂ) ∈ ((↑) : ℝ → ℂ) '' Set.Ico 0 (‖(0 : ℂ)‖ ^ 2) := h ▸ Set.mem_singleton 0
    simp at h0
  · have h1 : (1 : ℂ) ∈ ((↑) : ℝ → ℂ) '' Set.Ici 0 := ⟨1, Set.mem_Ici.mpr zero_le_one, rfl⟩
    rw [← h, berezinRange_zero] at h1; simp at h1

private lemma diag_weight_le {γ : ℝ} (hγ : 1 < γ) (a : ℂ) (n : ℕ) :
    ‖if n = 0 then (0 : ℂ) else ((‖a‖ ^ 2 * hγWeight γ n : ℝ) : ℂ)‖ ≤ ‖a‖ ^ 2 := by
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hγWeight_pos γ n).le)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (hγWeight_zero (zero_lt_one.trans hγ) ▸ hγWeight_antitone hγ.le (Nat.zero_le n))

private lemma lp_summable_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) : Summable fun n ↦ ‖x n‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private lemma norm_diag_lp_le {d : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (x y : lp (fun _ : ℕ ↦ ℂ) 2) (hy : ∀ n, y n = d n * x n) : ‖y‖ ≤ C * ‖x‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hly := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    have hlx := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hly hlx
    rw [hly, mul_pow, hlx, ← tsum_mul_left]
    refine (lp_summable_sq y).tsum_le_tsum (fun n ↦ ?_) ((lp_summable_sq x).mul_left _)
    rw [hy n, norm_mul, mul_pow]; have hdn := hd n; gcongr
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

/-- Repaired compact self-adjoint operator on $\mathcal{H}_\gamma(\mathbb{D})$ (`1 < γ`) acting
diagonally in `Complex.WeightedHardySpace.hilbertBasis (hγWeight γ)` with eigenvalues `0` at `0`
and `|a|² β_n(γ)` at `n ≥ 1`. -/
def T_gt1 (γ : ℝ) (hγ : 1 < γ) (a : ℂ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  let b := hilbertBasis (hγWeight γ)
  let d : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((‖a‖ ^ 2 * hγWeight γ n : ℝ) : ℂ)
  have hmem : ∀ f, Memℓp (fun n ↦ d n * b.repr f n) 2 := fun f ↦ memℓp_gen <| by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((lp_summable_sq (b.repr f)).mul_left ((‖a‖ ^ 2) ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    have hdn := diag_weight_le hγ a n; gcongr
  LinearMap.mkContinuous
    { toFun := fun f ↦ b.repr.symm ⟨fun n ↦ d n * b.repr f n, hmem f⟩
      map_add' := fun f g ↦ b.repr.injective (by
        ext n; simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add,
          Pi.add_apply]; ring)
      map_smul' := fun c f ↦ b.repr.injective (by
        ext n; simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
    (‖a‖ ^ 2) fun f ↦ by
      change ‖b.repr.symm ⟨fun n ↦ d n * b.repr f n, hmem f⟩‖ ≤ ‖a‖ ^ 2 * ‖f‖
      rw [LinearIsometryEquiv.norm_map, ← b.repr.norm_map]
      exact norm_diag_lp_le (sq_nonneg _) (diag_weight_le hγ a) (b.repr f) _ fun _ ↦ rfl

theorem T_gt1_repr_apply {γ : ℝ} (hγ : 1 < γ) (a : ℂ) (f : WeightedHardySpace (hγWeight γ))
    (n : ℕ) :
    (hilbertBasis (hγWeight γ)).repr (T_gt1 γ hγ a f) n =
      (if n = 0 then (0 : ℂ) else ((‖a‖ ^ 2 * hγWeight γ n : ℝ) : ℂ)) *
        (hilbertBasis (hγWeight γ)).repr f n := by
  change (hilbertBasis (hγWeight γ)).repr ((hilbertBasis (hγWeight γ)).repr.symm _) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem T_gt1_hilbertBasis_zero {γ : ℝ} (hγ : 1 < γ) (a : ℂ) :
    T_gt1 γ hγ a (hilbertBasis (hγWeight γ) 0) = 0 := by
  apply (hilbertBasis (hγWeight γ)).repr.injective
  ext n; rw [T_gt1_repr_apply, LinearIsometryEquiv.map_zero, lp.coeFn_zero, Pi.zero_apply]
  simp only [Complex.WeightedHardySpace.hilbertBasis_repr_apply,
    Complex.WeightedHardySpace.coeff_hilbertBasis]; split_ifs <;> simp

@[simp, grind =]
theorem T_gt1_hilbertBasis_succ {γ : ℝ} (hγ : 1 < γ) (a : ℂ) (n : ℕ) :
    T_gt1 γ hγ a (hilbertBasis (hγWeight γ) (n + 1)) =
      ((‖a‖ ^ 2 * hγWeight γ (n + 1) : ℝ) : ℂ) • hilbertBasis (hγWeight γ) (n + 1) := by
  apply (hilbertBasis (hγWeight γ)).repr.injective
  ext m; rw [T_gt1_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Complex.WeightedHardySpace.hilbertBasis_repr_apply,
    Complex.WeightedHardySpace.coeff_hilbertBasis]; split_ifs <;> simp_all

@[simp, grind =]
theorem coeff_T_gt1 {γ : ℝ} (hγ : 1 < γ) (a : ℂ) (f : WeightedHardySpace (hγWeight γ)) (n : ℕ) :
    (T_gt1 γ hγ a f).coeff n =
      (if n = 0 then (0 : ℂ) else ((‖a‖ ^ 2 * hγWeight γ n : ℝ) : ℂ)) * f.coeff n := by
  have hsq : (Real.sqrt (hγWeight γ n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγWeight_pos γ n)).ne'
  have h := T_gt1_repr_apply hγ a f n
  simp only [Complex.WeightedHardySpace.hilbertBasis_repr_apply] at h
  exact mul_right_cancel₀ hsq (by rw [h]; ring)

private lemma rankOneOp_smul_monomial_repr {γ : ℝ} (a : ℂ) (k : ℕ)
    (f : WeightedHardySpace (hγWeight γ)) (m : ℕ) :
    (hilbertBasis (hγWeight γ)).repr
      (rankOneOp (a • monomial (hγWeight γ) k) (a • monomial (hγWeight γ) k) f) m =
      if m = k then ((‖a‖ ^ 2 * hγWeight γ k : ℝ) : ℂ) * (hilbertBasis (hγWeight γ)).repr f k
      else 0 := by
  rw [rankOneOp_smul_monomial_apply, Complex.WeightedHardySpace.hilbertBasis_repr_apply,
    Complex.WeightedHardySpace.coeff_smul, Complex.WeightedHardySpace.coeff_monomial,
    Complex.WeightedHardySpace.hilbertBasis_repr_apply]
  split_ifs with hmk
  · subst hmk; ring
  · simp

/-- For `1 < γ`, orthogonal finite-rank partial sums converge in operator norm to `T_gt1 γ hγ a`,
which is compact, self-adjoint, and has Berezin range `[0, |a|² (γ-1)^{γ-1} / γ^γ]`. -/
theorem thm_3_4_compact_op_of_one_lt {γ : ℝ} (hγ : 1 < γ) (a : ℂ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        rankOneOp (a • monomial (hγWeight γ) (n + 1)) (a • monomial (hγWeight γ) (n + 1)))
        atTop (𝓝 (T_gt1 γ hγ a)) ∧
      IsCompactOperator (T_gt1 γ hγ a) ∧ (T_gt1 γ hγ a).adjoint = T_gt1 γ hγ a ∧
      berezinRange (T_gt1 γ hγ a) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * (γ - 1) ^ (γ - 1) / γ ^ γ) ∧
      Convex ℝ (berezinRange (T_gt1 γ hγ a)) := by
  let b := hilbertBasis (hγWeight γ)
  let S : ℕ → WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
    fun N ↦ ∑ n ∈ Finset.range N,
      rankOneOp (a • monomial (hγWeight γ) (n + 1)) (a • monomial (hγWeight γ) (n + 1))
  have hS_repr : ∀ N f m, b.repr (S N f) m =
      if 1 ≤ m ∧ m ≤ N then ((‖a‖ ^ 2 * hγWeight γ m : ℝ) : ℂ) * b.repr f m else 0 := by
    intro N f m; dsimp only [S]; simp_rw [sum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
    have hterm : ∀ n ∈ Finset.range N, b.repr (rankOneOp (a • monomial (hγWeight γ) (n + 1))
        (a • monomial (hγWeight γ) (n + 1)) f) m =
        if m = n + 1 then ((‖a‖ ^ 2 * hγWeight γ m : ℝ) : ℂ) * b.repr f m else 0 :=
      fun n _ ↦ by dsimp only [b]; rw [rankOneOp_smul_monomial_repr]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : 1 ≤ m ∧ m ≤ N
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, Finset.sum_eq_single (m - 1)
        (fun n _ hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn (by omega)).elim)
        (fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim),
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
      exact Finset.sum_eq_zero fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ (hm (by have := Finset.mem_range.mp hn; omega)).elim
  have hnorm_sub : ∀ N : ℕ, ‖T_gt1 γ hγ a - S N‖ ≤ ‖a‖ ^ 2 * hγWeight γ (N + 1) := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (sq_nonneg _) (hγWeight_pos γ (N + 1)).le) fun f ↦ ?_
    let dtail : ℕ → ℂ := fun m ↦ if N < m then ((‖a‖ ^ 2 * hγWeight γ m : ℝ) : ℂ) else 0
    have hdtail : ∀ m, ‖dtail m‖ ≤ ‖a‖ ^ 2 * hγWeight γ (N + 1) := fun m ↦ by
      dsimp only [dtail]; split_ifs with hm
      · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hγWeight_pos γ m).le)]
        exact mul_le_mul_of_nonneg_left (hγWeight_antitone hγ.le (by omega)) (sq_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (sq_nonneg _) (hγWeight_pos γ (N + 1)).le
    rw [← b.repr.norm_map, ← b.repr.norm_map]
    refine norm_diag_lp_le (mul_nonneg (sq_nonneg _) (hγWeight_pos γ (N + 1)).le) hdtail
      (b.repr f) (b.repr ((T_gt1 γ hγ a - S N) f)) fun m ↦ ?_
    rw [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply]
    change b.repr (T_gt1 γ hγ a f) m - b.repr (S N f) m = dtail m * b.repr f m
    dsimp only [dtail]; rw [T_gt1_repr_apply, hS_repr]; dsimp only [b]
    split_ifs <;> first | omega | simp only [zero_mul, sub_zero, sub_self]
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖T_gt1 γ hγ a - S N‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_hγWeight_atTop_nhds_zero hγ).comp (tendsto_add_atTop_nat 1)).const_mul (‖a‖ ^ 2))
      (fun _ ↦ norm_nonneg _) hnorm_sub
  have htend : Tendsto S atTop (𝓝 (T_gt1 γ hγ a)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (htend_norm.congr fun N ↦ norm_sub_rev _ _)
  have hcomp : IsCompactOperator (T_gt1 γ hγ a) := isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun N ↦ (hasFiniteRange_finset_sum_rankOneOp (Finset.range N)
      (fun n ↦ a • monomial (hγWeight γ) (n + 1))
      (fun n ↦ a • monomial (hγWeight γ) (n + 1))).isCompactOperator)
  have hadj : (T_gt1 γ hγ a).adjoint = T_gt1 γ hγ a := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← b.repr.inner_map_map,
      ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [b]; simp only [T_gt1_repr_apply, RCLike.inner_apply]
    split_ifs <;> simp [Complex.conj_ofReal]; ring
  have hbt : ∀ {lam : ℂ}, lam ∈ ball (0 : ℂ) 1 →
      berezinTransform (T_gt1 γ hγ a) lam = geomRankOneKernelBerezin γ a lam := fun {lam} hlam ↦ by
    let khat := NormedSpace.normalize (reproducingKernel (hγWeight γ) hlam)
    have hcont : Continuous (fun T : WeightedHardySpace (hγWeight γ) →L[ℂ]
        WeightedHardySpace (hγWeight γ) ↦ ⟪khat, T khat⟫_ℂ) :=
      Continuous.inner continuous_const (ContinuousLinearMap.apply ℂ _ khat).continuous
    have ht1 : Tendsto (fun N ↦ berezinTransform (S N) lam) atTop
        (𝓝 (berezinTransform (T_gt1 γ hγ a) lam)) := by
      rw [berezinTransform_apply_of_mem_ball _ hlam]
      exact (hcont.continuousAt.tendsto.comp htend).congr fun N ↦
        (berezinTransform_apply_of_mem_ball (S N) hlam).symm
    have ht2 : Tendsto (fun N ↦ berezinTransform (S N) lam) atTop
        (𝓝 (geomRankOneKernelBerezin γ a lam)) :=
      ((hasSum_berezinTransform_geomRankOne (zero_lt_one.trans hγ) a hlam).tendsto_sum_nat).congr
        fun N ↦ (berezinTransform_finset_sum _ _ _).symm
    exact tendsto_nhds_unique ht1 ht2
  have hrange : berezinRange (T_gt1 γ hγ a) =
      ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * (γ - 1) ^ (γ - 1) / γ ^ γ) := by
    by_cases ha : a = 0
    · subst ha
      have hT0 : T_gt1 γ hγ 0 = 0 := ContinuousLinearMap.ext fun f ↦ b.repr.injective (by
        ext n; dsimp only [b]; rw [T_gt1_repr_apply, zero_apply,
          LinearIsometryEquiv.map_zero, lp.coeFn_zero, Pi.zero_apply]; simp)
      rw [hT0, berezinRange_zero, norm_zero, zero_pow two_ne_zero, zero_mul, zero_div,
        Set.Icc_self, Set.image_singleton]; simp
    · rw [berezinRange_eq_image_of_eqOn (T_gt1 γ hγ a) hbt]
      exact (thm_3_4_kernel_range (zero_lt_one.trans hγ) ha).1 hγ
  refine ⟨htend, hcomp, hadj, hrange, ?_⟩
  rw [hrange]; exact (convex_Icc 0 _).linear_image Complex.ofRealCLM.toLinearMap

/-- Specialization of the compact infinite orthogonal rank-one sum to the Bergman space (`γ = 2`):
Berezin range `[0, |a|² / 4]`. -/
theorem remark_3_4_bergman (a : ℂ) :
    IsCompactOperator (T_gt1 2 one_lt_two a) ∧
      (T_gt1 2 one_lt_two a).adjoint = T_gt1 2 one_lt_two a ∧
      berezinRange (T_gt1 2 one_lt_two a) = ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 / 4) ∧
      Convex ℝ (berezinRange (T_gt1 2 one_lt_two a)) := by
  obtain ⟨_, hcomp, hadj, hrange, hconv⟩ := thm_3_4_compact_op_of_one_lt one_lt_two a
  have hval : (‖a‖ ^ 2 * ((2 : ℝ) - 1) ^ ((2 : ℝ) - 1) / (2 : ℝ) ^ (2 : ℝ)) = ‖a‖ ^ 2 / 4 := by
    norm_num
  rw [hval] at hrange; exact ⟨hcomp, hadj, hrange, hconv⟩

end InfiniteMonomialSum

/-! ### Section 4: Arbitrary Self-Adjoint Finite-Rank Operators -/

section SelfAdjointFiniteRank

/-- Self-adjoint finite-rank operator $\sum_{i \in s} \langle \cdot, g_i \rangle g_i$ on
$\mathcal{H}_\gamma(\mathbb{D})$. -/
def selfAdjointFiniteRankOp {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → WeightedHardySpace (hγWeight γ)) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  ∑ i ∈ s, rankOneOp (g i) (g i)

theorem selfAdjointFiniteRankOp_def {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → WeightedHardySpace (hγWeight γ)) :
    selfAdjointFiniteRankOp s g = ∑ i ∈ s, rankOneOp (g i) (g i) := by rfl

@[simp, grind =]
theorem selfAdjointFiniteRankOp_apply {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → WeightedHardySpace (hγWeight γ)) (f : WeightedHardySpace (hγWeight γ)) :
    selfAdjointFiniteRankOp s g f = ∑ i ∈ s, ⟪g i, f⟫_ℂ • g i := by
  rw [selfAdjointFiniteRankOp_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ rankOneOp_apply _ _ f

/-- Explicit real-valued Berezin transform formula for `selfAdjointFiniteRankOp s g`. -/
theorem berezinTransform_selfAdjointFiniteRankOp {γ : ℝ} (hγ : 0 < γ) {ι : Type*} (s : Finset ι)
    (g : ι → WeightedHardySpace (hγWeight γ)) {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (selfAdjointFiniteRankOp s g) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ∑ i ∈ s, ‖g i lam‖ ^ 2 : ℝ) : ℂ) := by
  rw [selfAdjointFiniteRankOp_def, berezinTransform_finset_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam, Complex.conj_mul', Complex.ofReal_pow]

/-- Convexity of the Berezin range of any finite sum $\sum_{i \in s} \langle \cdot, g_i \rangle g_i$
on $\mathcal{H}_\gamma(\mathbb{D})$. -/
theorem thm_3_5 {γ : ℝ} (hγ : 0 < γ) {ι : Type*} (s : Finset ι)
    (g : ι → WeightedHardySpace (hγWeight γ)) :
    Convex ℝ (berezinRange (selfAdjointFiniteRankOp s g)) := by
  have hreal : ∀ w ∈ berezinRange (selfAdjointFiniteRankOp s g), w.im = 0 := fun w hw ↦ by
    obtain ⟨lam, hlam, rfl⟩ := mem_berezinRange_iff.mp hw
    rw [berezinTransform_selfAdjointFiniteRankOp hγ s g hlam, Complex.ofReal_im]
  have himg_eq : berezinRange (selfAdjointFiniteRankOp s g) =
      ((↑) : ℝ → ℂ) '' (Complex.re '' berezinRange (selfAdjointFiniteRankOp s g)) := by
    refine Set.Subset.antisymm (fun w hw ↦
      ⟨w.re, ⟨w, hw, rfl⟩, Complex.ext rfl (hreal w hw).symm⟩) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl (hreal w hw).symm]
  have hconv_re : Convex ℝ (Complex.re '' berezinRange (selfAdjointFiniteRankOp s g)) :=
    ((isConnected_berezinRange (selfAdjointFiniteRankOp s g)).image Complex.re
      Complex.continuous_re.continuousOn).isPreconnected.ordConnected.convex
  rw [himg_eq]; exact hconv_re.linear_image Complex.ofRealCLM.toLinearMap

end SelfAdjointFiniteRank

/-! ### Section 5: General Finite-Rank Operators with Real Taylor Coefficients -/

section GeneralFiniteRank

/-- General finite-rank operator $\sum_{i \in s} \langle \cdot, g_i \rangle h_i$ on
$\mathcal{H}_\gamma(\mathbb{D})$. -/
def generalFiniteRankOp {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g h : ι → WeightedHardySpace (hγWeight γ)) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  ∑ i ∈ s, rankOneOp (g i) (h i)

theorem generalFiniteRankOp_def {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g h : ι → WeightedHardySpace (hγWeight γ)) :
    generalFiniteRankOp s g h = ∑ i ∈ s, rankOneOp (g i) (h i) := by rfl

@[simp, grind =]
theorem generalFiniteRankOp_apply {γ : ℝ} {ι : Type*} (s : Finset ι)
    (g h : ι → WeightedHardySpace (hγWeight γ)) (f : WeightedHardySpace (hγWeight γ)) :
    generalFiniteRankOp s g h f = ∑ i ∈ s, ⟪g i, f⟫_ℂ • h i := by
  rw [generalFiniteRankOp_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ rankOneOp_apply _ _ f

private lemma apply_conj_eq_conj_apply_of_real_coeff {γ : ℝ} {f : WeightedHardySpace (hγWeight γ)}
    (hf : ∀ m : ℕ, (f.coeff m).im = 0) (z : ℂ) :
    f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  have hschwarz : Complex.WeightedHardySpace.schwarzConj (hγWeight γ) f = f :=
    Complex.WeightedHardySpace.ext_coeff fun m ↦ by
      rw [Complex.WeightedHardySpace.coeff_schwarzConj, Complex.star_def,
        Complex.conj_eq_iff_im.mpr (hf m)]
  have h := Complex.WeightedHardySpace.schwarzConj_apply (w := hγWeight γ) f (starRingEnd ℂ z)
  rw [hschwarz] at h; simpa [Complex.star_def] using h

/-- Conjugation equivariance of `berezinTransform` for `generalFiniteRankOp s g h` with real
Taylor coefficients. -/
theorem berezinTransform_generalFiniteRankOp_conj {γ : ℝ} (hγ : 0 < γ) {ι : Type*} (s : Finset ι)
    {g h : ι → WeightedHardySpace (hγWeight γ)}
    (hreal : ∀ i ∈ s, ∀ m : ℕ, ((g i).coeff m).im = 0 ∧ ((h i).coeff m).im = 0)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (generalFiniteRankOp s g h) (starRingEnd ℂ lam) =
      starRingEnd ℂ (berezinTransform (generalFiniteRankOp s g h) lam) := by
  have hlam' : starRingEnd ℂ lam ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hlam
  rw [generalFiniteRankOp_def, berezinTransform_finset_sum, berezinTransform_finset_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam',
    berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
    apply_conj_eq_conj_apply_of_real_coeff (fun m ↦ (hreal i hi m).1) lam,
    apply_conj_eq_conj_apply_of_real_coeff (fun m ↦ (hreal i hi m).2) lam]
  simp only [Complex.norm_conj, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

/-- Symmetry of `berezinRange (generalFiniteRankOp s g h)` under complex conjugation when all
Taylor coefficients of `g_i` and `h_i` are real. -/
theorem thm_3_6 {γ : ℝ} (hγ : 0 < γ) {ι : Type*} (s : Finset ι)
    {g h : ι → WeightedHardySpace (hγWeight γ)}
    (hreal : ∀ i ∈ s, ∀ m : ℕ, ((g i).coeff m).im = 0 ∧ ((h i).coeff m).im = 0) :
    (∀ lam ∈ ball (0 : ℂ) 1,
        berezinTransform (generalFiniteRankOp s g h) (starRingEnd ℂ lam) =
          starRingEnd ℂ (berezinTransform (generalFiniteRankOp s g h) lam)) ∧
      (∀ w ∈ berezinRange (generalFiniteRankOp s g h),
        starRingEnd ℂ w ∈ berezinRange (generalFiniteRankOp s g h)) := by
  refine ⟨fun _ hlam ↦ berezinTransform_generalFiniteRankOp_conj hγ s hreal hlam, fun w hw ↦ ?_⟩
  obtain ⟨lam, hlam, rfl⟩ := mem_berezinRange_iff.mp hw
  have hlam' : starRingEnd ℂ lam ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hlam
  exact mem_berezinRange_iff.mpr
    ⟨starRingEnd ℂ lam, hlam', berezinTransform_generalFiniteRankOp_conj hγ s hreal hlam⟩

/-- Under convexity and real Taylor coefficients, the real part of every Berezin transform value
lies in the Berezin range. -/
theorem cor_3_1 {γ : ℝ} (hγ : 0 < γ) {ι : Type*} (s : Finset ι)
    {g h : ι → WeightedHardySpace (hγWeight γ)}
    (hreal : ∀ i ∈ s, ∀ m : ℕ, ((g i).coeff m).im = 0 ∧ ((h i).coeff m).im = 0)
    (hconv : Convex ℝ (berezinRange (generalFiniteRankOp s g h))) :
    ∀ lam ∈ ball (0 : ℂ) 1,
      ((berezinTransform (generalFiniteRankOp s g h) lam).re : ℂ) ∈
        berezinRange (generalFiniteRankOp s g h) := by
  intro lam hlam
  let w := berezinTransform (generalFiniteRankOp s g h) lam
  have hw1 : w ∈ berezinRange (generalFiniteRankOp s g h) :=
    mem_berezinRange_iff.mpr ⟨lam, hlam, rfl⟩
  have hw2 : starRingEnd ℂ w ∈ berezinRange (generalFiniteRankOp s g h) :=
    (thm_3_6 hγ s hreal).2 w hw1
  have hre_eq : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • starRingEnd ℂ w = ((w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul]; ring
  rw [← hre_eq]; exact hconv hw1 hw2 (by norm_num) (by norm_num) (by norm_num)

end GeneralFiniteRank

/-! ### Section 6: Counterexample to Convexity for Non-Self-Adjoint Rank-One Operators -/

section Counterexample

/-- The rank-one operator $f \mapsto \langle f, 1 - z \rangle (1 - z^2)$ on
$\mathcal{H}_\gamma(\mathbb{D})$. -/
def example_3_1_op (γ : ℝ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  rankOneOp (monomial (hγWeight γ) 0 - monomial (hγWeight γ) 1)
    (monomial (hγWeight γ) 0 - monomial (hγWeight γ) 2)

theorem example_3_1_op_def (γ : ℝ) :
    example_3_1_op γ = rankOneOp (monomial (hγWeight γ) 0 - monomial (hγWeight γ) 1)
      (monomial (hγWeight γ) 0 - monomial (hγWeight γ) 2) := by rfl

@[simp, grind =]
theorem example_3_1_op_apply (γ : ℝ) (f : WeightedHardySpace (hγWeight γ)) :
    example_3_1_op γ f = ⟪monomial (hγWeight γ) 0 - monomial (hγWeight γ) 1, f⟫_ℂ •
      (monomial (hγWeight γ) 0 - monomial (hγWeight γ) 2) := by
  rw [example_3_1_op_def, rankOneOp_apply]

/-- Explicit Berezin transform of `example_3_1_op γ` on `ball (0 : ℂ) 1`. -/
theorem berezinTransform_example_3_1_op {γ : ℝ} (hγ : 0 < γ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (example_3_1_op γ) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ : ℝ) : ℂ) * (starRingEnd ℂ (1 - lam) * (1 - lam ^ 2)) := by
  rw [example_3_1_op_def, berezinTransform_rankOneOp_hγWeight hγ _ _ hlam]
  simp only [Complex.WeightedHardySpace.sub_apply,
    Complex.WeightedHardySpace.monomial_apply_of_mem _ _ hlam, pow_zero, pow_one]

/-- At `γ = 1 / 10`, the Berezin range of `example_3_1_op (1 / 10)` is not convex in `ℂ`. -/
theorem example_3_1_not_convex : ¬ Convex ℝ (berezinRange (example_3_1_op (1 / 10))) := by
  intro hconv
  have hγ : (0 : ℝ) < 1 / 10 := by norm_num
  let gfn : Unit → WeightedHardySpace (hγWeight (1 / 10)) :=
    fun _ ↦ monomial (hγWeight (1 / 10)) 0 - monomial (hγWeight (1 / 10)) 1
  let hfn : Unit → WeightedHardySpace (hγWeight (1 / 10)) :=
    fun _ ↦ monomial (hγWeight (1 / 10)) 0 - monomial (hγWeight (1 / 10)) 2
  have hop_eq : example_3_1_op (1 / 10) = generalFiniteRankOp Finset.univ gfn hfn := by
    rw [example_3_1_op_def, generalFiniteRankOp_def, Finset.univ_unique, Finset.sum_singleton]
  have hreal : ∀ i ∈ (Finset.univ : Finset Unit), ∀ m : ℕ,
      ((gfn i).coeff m).im = 0 ∧ ((hfn i).coeff m).im = 0 := fun _ _ m ↦ by
    dsimp only [gfn, hfn]
    simp only [Complex.WeightedHardySpace.coeff_sub, Complex.WeightedHardySpace.coeff_monomial,
      Complex.sub_im]; split_ifs <;> simp
  let z₀ : ℂ := (-1 / 10 : ℝ) + (1 / 2 : ℝ) * Complex.I
  have hz₀_norm_sq : ‖z₀‖ ^ 2 = 13 / 50 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₀]; norm_num
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg z₀, hz₀_norm_sq]
  rw [hop_eq] at hconv
  obtain ⟨lam, hlam, hlam_eq⟩ := mem_berezinRange_iff.mp
    (hop_eq ▸ cor_3_1 hγ Finset.univ hreal hconv z₀ hz₀_mem)
  have hlam_norm : ‖lam‖ ^ 2 < 1 := by
    have := mem_ball_zero_iff.mp hlam; nlinarith [norm_nonneg lam]
  have hlam_xy : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlam_im : lam.im = 0 := by
    have him_zero : (berezinTransform (example_3_1_op (1 / 10)) lam).im = 0 := by
      rw [hlam_eq, Complex.ofReal_im]
    rw [berezinTransform_example_3_1_op hγ hlam] at him_zero
    have hfactor : (starRingEnd ℂ (1 - lam) * (1 - lam ^ 2)).im = 0 :=
      (mul_eq_zero.mp (by simpa [Complex.re_ofReal_mul] using him_zero)).resolve_left
        (Real.rpow_pos_of_pos (sub_pos.mpr hlam_norm) _).ne'
    have him_expr : (starRingEnd ℂ (1 - lam) * (1 - lam ^ 2)).im =
        lam.im * ((1 - lam.re) ^ 2 + lam.im ^ 2) := by
      simp [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, sq]
      ring
    rw [him_expr] at hfactor
    have hsq_pos : 0 < (1 - lam.re) ^ 2 + lam.im ^ 2 := by
      by_contra hle; push Not at hle
      have h0a : (1 - lam.re) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - lam.re), sq_nonneg lam.im]
      have hre1 : lam.re = 1 := by nlinarith
      nlinarith [hlam_xy, hlam_norm, sq_nonneg lam.im]
    exact (mul_eq_zero.mp hfactor).resolve_right hsq_pos.ne'
  have hre_lam_bound : (berezinTransform (example_3_1_op (1 / 10)) lam).re < 6 / 5 := by
    rw [berezinTransform_example_3_1_op hγ hlam]
    have hnorm_lam : ‖lam‖ ^ 2 = lam.re ^ 2 := by rw [hlam_xy, hlam_im]; ring
    have hx_bounds : -1 < lam.re ∧ lam.re < 1 :=
      ⟨by nlinarith [hnorm_lam], by nlinarith [hnorm_lam]⟩
    have hre_val : ((((1 - ‖lam‖ ^ 2) ^ (1 / 10 : ℝ) : ℝ) : ℂ) *
        (starRingEnd ℂ (1 - lam) * (1 - lam ^ 2))).re =
        (1 - lam.re ^ 2) ^ (1 / 10 : ℝ) * ((1 - lam.re) * (1 - lam.re ^ 2)) := by
      rw [hnorm_lam, Complex.re_ofReal_mul]; congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        hlam_im, sq]
    rw [hre_val]
    have h27 : (1 - lam.re) * (1 - lam.re ^ 2) ≤ 32 / 27 := by
      have hpoly : 32 - 27 * ((1 - lam.re) * (1 - lam.re ^ 2)) =
          (3 * lam.re + 1) ^ 2 * (5 - 3 * lam.re) := by ring
      linarith [mul_nonneg (sq_nonneg (3 * lam.re + 1)) (by linarith : 0 ≤ 5 - 3 * lam.re)]
    have hrpow_le_one : (1 - lam.re ^ 2) ^ (1 / 10 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by nlinarith) (by nlinarith [sq_nonneg lam.re]) (by norm_num)
    linarith [mul_le_mul hrpow_le_one h27 (mul_nonneg (by linarith) (by linarith)) zero_le_one]
  have hre_z0_gt : (6 / 5 : ℝ) < (berezinTransform (example_3_1_op (1 / 10)) z₀).re := by
    rw [berezinTransform_example_3_1_op hγ hz₀_mem, hz₀_norm_sq, Complex.re_ofReal_mul]
    have hpart : (starRingEnd ℂ (1 - z₀) * (1 - z₀ ^ 2)).re = 657 / 500 := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        sq]; simp [z₀]; norm_num
    have hpow_gt : (19 / 20 : ℝ) < (1 - 13 / 50 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [show (19 / 20 : ℝ) = ((19 / 20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [hpart]; nlinarith
  have hre_eq := congrArg Complex.re hlam_eq
  rw [Complex.ofReal_re] at hre_eq; linarith

end Counterexample

end Papers.arxiv_2505_24495
