module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.Korpelevich
public import Papers.arxiv_2509_12613.KorpelevichInvAvg
public import Papers.arxiv_2509_12613.Popov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Formalization Notes: Verified Discrepancies and Counterexamples

Formal disproofs and counterexamples for the five discrepancies identified in
`main.tex` (`arXiv:2509.12613v3`), together with the two
corrected convergence results for the logarithmic sample-size schedule.

## Main declarations

- `popovLitFilt`, `popovLitFilt_zero`, `popovLitFilt_succ`,
  `erratum_korpelevich_not_F0_measurable`, `erratum_popov_litFilt_not_measurable`:
  refutations of the measurability claims for the source filtrations in `\eqref{sigma_algebra}`
  (`main.tex` lines 647–650, specifically line 649) and Section 6 (`main.tex` lines 1215–1218,
  specifically line 1217).
- `erratum_infeasTermPaper_refuted`: counterexample to the gap-decomposition inequality
  `\eqref{inf_rel}` (`main.tex` lines 920–924, specifically line 923) using `infeasTermPaper`
  (whereas `infeasTerm` repairs `\eqref{inf_rel}` while preserving the Cauchy–Schwarz bound
  `\eqref{terminfes_error}` at line 945).
- `erratum_thm_Kor1_Kor2_uncapped_refuted`: counterexample showing all three uncapped rate
  inequalities of `\label{thm_Kor1}` (`main.tex` lines 1053–1062, constant step at line 1060)
  and `\label{thm_Kor2}` (`main.tex` lines 1110–1116) fail when the step-size threshold on
  `αbar` is violated.
- `erratum_lem_Popov2_coeff_four_refuted`: counterexample showing the coefficient `4` on
  `‖b̄_{k+1}‖^2` in `\label{lem_Popov2}` (`main.tex` lines 1297–1329, statement line 1302,
  proof lines 1323–1328) fails, whereas `5` holds.
- `erratum_log_schedule_infeas_converges_popov`,
  `erratum_log_schedule_infeas_converges_korpelevich`: proofs that under `1 / 2 < a < 1`, the
  logarithmic-schedule expected infeasibility term converges to `0` (`main.tex` lines 1381–1393,
  specifically line 1392).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), lines 647–650,
920–924, 945, 1053–1062, 1110–1116, 1215–1218, 1297–1329, and 1381–1393.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2509_12613

noncomputable section

section CommonHelpers

private lemma hilbertSubdiff_affine_real {m b z d : ℝ}
    (hd : d ∈ Optimization.hilbertSubdiff (fun x : ℝ ↦ m * x + b) z) : d = m := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hd
  have h1 := hd (z + 1)
  have h2 := hd (z - 1)
  simp only [RCLike.inner_apply, conj_trivial, add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
  linarith

private lemma hilbertSubdiff_const_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} {z d : H}
    (hd : d ∈ Optimization.hilbertSubdiff (fun _ : H ↦ c) z) : d = 0 := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hd
  have h := hd (z + d)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
  have hsq : ‖d‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma eucl2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma eucl2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, eucl2_inner]
  ring

private lemma eucl2_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, eucl2_norm_sq]
  simp

private lemma comap_const_eq_bot {Ω α : Type*} (mα : MeasurableSpace α) (c : α) :
    mα.comap (fun _ : Ω ↦ c) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro s ⟨t, _, rfl⟩
  by_cases hc : c ∈ t <;> simp [hc]

private lemma not_measurable_bot_of_ne {f : Bool → ℝ} (hne : f true ≠ f false) :
    ¬ @Measurable Bool ℝ ⊥ inferInstance f := by
  intro hm
  have hset : MeasurableSet[⊥] (f ⁻¹' {f true}) := hm (measurableSet_singleton (f true))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hset with h | h
  · have : (true : Bool) ∈ (∅ : Set Bool) := h ▸ rfl
    exact this
  · have : (false : Bool) ∈ f ⁻¹' {f true} := h ▸ Set.mem_univ false
    exact hne this.symm

end CommonHelpers

section FiltrationDiscrepancy

/-- Literal Popov filtration from `main.tex` lines 1215–1218 (line 1217, `arXiv:2509.12613v3`)
(`ℱ₀ = m₀`, and
`ℱ_{k+1} = σ(m₀, {ω_t^i : 1 ≤ i ≤ N_t, 1 ≤ t ≤ k + 1}, {ξ_t : 1 ≤ t ≤ k + 2})`, omitting
`ξ₀`). -/
@[instance_reducible]
def popovLitFilt {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]
    (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) : ℕ → MeasurableSpace Ω
  | 0 => m₀
  | k + 1 =>
      m₀ ⊔ (⨆ t ∈ Finset.Icc 1 (k + 1), ⨆ i ∈ Finset.Icc 1 (Nseq t), mα.comap (ω t i)) ⊔
        (⨆ t ∈ Finset.Icc 1 (k + 2), mΞ.comap (ξ t))

/-- Base value `popovLitFilt m₀ ξ ω Nseq 0 = m₀`. -/
@[simp, grind =]
theorem popovLitFilt_zero {Ω Ξ α : Type*} [MeasurableSpace Ξ] [MeasurableSpace α]
    (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) :
    popovLitFilt m₀ ξ ω Nseq 0 = m₀ := by
  rw [popovLitFilt.eq_1]

/-- Recursive step for `popovLitFilt` (`main.tex` line 1217, `arXiv:2509.12613v3`). -/
@[simp, grind =]
theorem popovLitFilt_succ {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]
    (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    popovLitFilt m₀ ξ ω Nseq (k + 1) =
      m₀ ⊔ (⨆ t ∈ Finset.Icc 1 (k + 1), ⨆ i ∈ Finset.Icc 1 (Nseq t), mα.comap (ω t i)) ⊔
        (⨆ t ∈ Finset.Icc 1 (k + 2), mΞ.comap (ξ t)) := by
  rw [popovLitFilt.eq_2]

private lemma bool_prob_measure_eq :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_bool_half_count (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) =
      (1 / 2 : ℝ) * (f false + f true) := by
  rw [integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, Fintype.sum_bool]
  ring

private lemma filtration_unit_interval_base :
    let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
    let g : Unit → ℝ → ℝ := fun _ x ↦ x - 1
    let subgradSel : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let F : ℝ → ℝ := fun x ↦ x
    feasibleSet Y g = Y ∧ IsClosed Y ∧ Convex ℝ Y ∧ (feasibleSet Y g).Nonempty ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ (4 : ℝ)) ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      (∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
        subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) ∧
      (∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ (1 : ℝ)) ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ (1 : ℝ) * ‖u - v‖ + 0) := by
  intro Y g subgradSel F
  have hSY : feasibleSet Y g = Y := by
    ext x
    simp only [mem_feasibleSet_iff, Y, g, Set.mem_Icc, and_iff_right_iff_imp]
    intro hx _
    linarith [hx.2]
  refine ⟨hSY, isClosed_Icc, convex_Icc (-1) 1, ⟨0, by rw [hSY]; simp [Y]⟩, ?_,
    fun _ ↦ continuous_id.sub continuous_const, fun _ ↦ ⟨convex_univ, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    have hle : |u - v| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u - v)]
  · intro x _ y _ c₁ c₂ _ _ hc
    simp only [g, smul_eq_mul]
    nlinarith
  · intro _ z hz hpos
    exfalso
    have hgz : g () z ≤ 0 := by simp only [g]; linarith [hz.2]
    rw [max_eq_right hgz] at hpos
    linarith
  · intro _ z _ d hd
    have hd1 : d = 1 := hilbertSubdiff_affine_real (m := 1) (b := -1)
      (by convert hd using 2; ext x; simp only [g]; ring)
    subst hd1; norm_num
  · rw [GameTheory.isMonotoneOperatorOn_iff]
    intro u _ v _
    simp only [F, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - v)]
  · intro u _ v _
    simp only [F]
    norm_num [Real.norm_eq_abs]

/-- **Filtration measurability, Korpelevich (`main.tex` lines 647–650, line 649,
`\eqref{sigma_algebra}`, `arXiv:2509.12613v3`):**
Under the paper's `ℱ₀ = σ(x₀)`, all standing assumptions of Algorithm 1 (Assumptions 1–6,
including unbiasedness and variance bounds for both `ξ₁` and `ξ₂`, independence, and the
step-size cap `α_k ≤ √(1 - w₄) / (√2 L)`) hold on `Ω = Bool` with
`P = (2 : ℝ≥0∞)⁻¹ • Measure.count`, deterministic `x₀ = 0`, `F x = x`, `Fhat u r = u + r`,
`αseq _ = 1 / 2`, `ξ₁ _ _ = 0`, and `ξ₂ 1 b = if b then -1 else 1`, yet `korpelevichV ... 1` is
not `m₀`-measurable. -/
theorem erratum_korpelevich_not_F0_measurable :
    let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
    let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let g : Unit → ℝ → ℝ := fun _ x ↦ x - 1
    let subgradSel : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let d₀ : ℝ := 1
    let β : ℝ := 1
    let M_g : ℝ := 1
    let D : ℝ := 4
    let c : ℝ := 2
    let w₄ : ℝ := 1 / 2
    let αseq : ℕ → ℝ := fun _ ↦ 1 / 2
    let Nseq : ℕ → ℕ := fun _ ↦ 1
    let F : ℝ → ℝ := fun x ↦ x
    let Fhat : ℝ → ℝ → ℝ := fun u r ↦ u + r
    let L : ℝ := 1
    let M : ℝ := 0
    let σ : ℝ := 1
    let x₀ : Bool → ℝ := fun _ ↦ 0
    let m₀ : MeasurableSpace Bool := MeasurableSpace.comap x₀ ⊤
    let ξ₁ : ℕ → Bool → ℝ := fun _ _ ↦ 0
    let ξ₂ : ℕ → Bool → ℝ := fun k b ↦ if k = 1 then (if b then -1 else 1) else 0
    let ω : ℕ → ℕ → Bool → Unit := fun _ _ _ ↦ ()
    let v₁ : Bool → ℝ := fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) 1
    IsProbabilityMeasure P ∧ IsClosed Y ∧ Convex ℝ Y ∧ (feasibleSet Y g).Nonempty ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      (∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
        subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) ∧
      (∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g) ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) ∧
      (∀ k, αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ∧
      Measurable[m₀] x₀ ∧ (∀ s, x₀ s ∈ Y) ∧
      (∀ k, Indep (MeasurableSpace.comap (ξ₁ k) inferInstance)
        (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P) ∧
      (∀ k, Indep (MeasurableSpace.comap (ξ₂ k) inferInstance)
        (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P) ∧
      (∀ t i, Indep (MeasurableSpace.comap (ω t i) inferInstance)
        (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P) ∧
      (∀ t i, ∀ x ∈ Y, Metric.infDist x (feasibleSet Y g) ^ 2 ≤
        c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) ∧
      (∀ k, ∀ x ∈ Y, ∫ s, Fhat x (ξ₁ k s) ∂P = F x) ∧
      (∀ k, ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x) ∧
      (∀ k, ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ k, ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      ¬ Measurable[m₀] v₁ := by
  intro Y P g subgradSel d₀ β M_g D c w₄ αseq Nseq F Fhat L M σ x₀ m₀ ξ₁ ξ₂ ω v₁
  have hP : IsProbabilityMeasure P := bool_prob_measure_eq
  obtain ⟨hSY, hYcl, hYconv, hSne, hdiam, hgcont, hgconv, hsel, hMg, hmono, hgrowth⟩ :=
    filtration_unit_interval_base
  have hm₀_bot : m₀ = ⊥ := comap_const_eq_bot ⊤ (0 : ℝ)
  have hkorMid0 : korFiltMid m₀ ξ₁ ξ₂ ω Nseq 0 = ⊥ := by
    rw [korFiltMid_def, korFiltU_zero, hm₀_bot, comap_const_eq_bot inferInstance (0 : ℝ),
      bot_sup_eq]
  refine ⟨hP, hYcl, hYconv, hSne, hdiam, hgcont, hgconv, hsel, hMg, hmono,
    hgrowth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    dsimp only [αseq, w₄, L]
    rw [mul_one, ← Real.sqrt_div (by norm_num),
      show (1 - (1 : ℝ) / 2) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · exact measurable_iff_comap_le.mpr (le_rfl.trans (MeasurableSpace.comap_mono le_top))
  · intro _; simp [Y, x₀]
  · intro k
    rw [comap_const_eq_bot inferInstance (0 : ℝ)]
    exact ProbabilityTheory.indep_bot_left _
  · intro k
    rcases eq_or_ne k 1 with rfl | hk
    · rw [hkorMid0]
      exact ProbabilityTheory.indep_bot_right _
    · have hconst : (ξ₂ k) = fun _ : Bool ↦ (0 : ℝ) := by ext b; simp [ξ₂, hk]
      rw [hconst, comap_const_eq_bot inferInstance (0 : ℝ)]
      exact ProbabilityTheory.indep_bot_left _
  · intro t i
    rw [comap_const_eq_bot inferInstance ()]
    exact ProbabilityTheory.indep_bot_left _
  · intro t i x hx
    rw [hSY, Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num [c]) (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro k x _
    rw [integral_bool_half_count]
    simp only [Fhat, F, ξ₁]
    ring
  · intro k x _
    rw [integral_bool_half_count]
    by_cases hk : k = 1 <;> simp [Fhat, F, ξ₂, hk] <;> ring
  · intro k x _
    rw [integral_bool_half_count]
    simp [Fhat, F, ξ₁, σ]
  · intro k x _
    rw [integral_bool_half_count]
    by_cases hk : k = 1
    · simp [Fhat, F, ξ₂, hk, σ]; norm_num
    · simp [Fhat, F, ξ₂, hk, σ]
  · have hv_true : v₁ true = 1 / 2 := by
      dsimp only [v₁]
      rw [korpelevichV_succ, korpelevichU_succ, korpelevichX_zero]
      simp only [x₀, αseq, Fhat, ξ₁, ξ₂, smul_eq_mul, zero_add, mul_zero, sub_zero, ↓reduceIte]
      rw [Optimization.metricProj_eq_self (by norm_num [Y] : (0 : ℝ) ∈ Y)]
      have harg : (0 : ℝ) - (1 / 2 : ℝ) * (0 + -1) = 1 / 2 := by ring
      rw [harg]
      exact Optimization.metricProj_eq_self (by norm_num [Y] : (1 / 2 : ℝ) ∈ Y)
    have hv_false : v₁ false = -1 / 2 := by
      dsimp only [v₁]
      rw [korpelevichV_succ, korpelevichU_succ, korpelevichX_zero]
      simp only [x₀, αseq, Fhat, ξ₁, ξ₂, smul_eq_mul, zero_add, mul_zero, sub_zero,
        Bool.false_eq_true, ↓reduceIte]
      rw [Optimization.metricProj_eq_self (by norm_num [Y] : (0 : ℝ) ∈ Y)]
      have harg : (0 : ℝ) - (1 / 2 : ℝ) * (0 + 1) = -1 / 2 := by ring
      rw [harg]
      exact Optimization.metricProj_eq_self (by norm_num [Y] : (-1 / 2 : ℝ) ∈ Y)
    rw [hm₀_bot]
    exact not_measurable_bot_of_ne (by rw [hv_true, hv_false]; norm_num)

/-- **Filtration measurability, Popov (`main.tex` lines 1215–1218, line 1217,
`arXiv:2509.12613v3`):**
With `popovLitFilt` omitting `ξ₀`, all standing assumptions of Algorithm 3 (Assumptions 1–6,
including unbiasedness and variance bounds for every `ξ t`, and filtration independence) hold on
`Ω = Bool` with `P = (2 : ℝ≥0∞)⁻¹ • Measure.count`, `x₀ _ = 0`, `F x = x`, `Fhat u r = u + r`,
`ξ 0 b = if b then 1 else -1`, and `ξ (t + 1) _ = 0`, yet `popovLitFilt m₀ ξ ω Nseq k = ⊥` for
every `k : ℕ`, and none of `popovU ... 1`, `popovV ... 1`, or `popovX ... 1` is `m₀`-measurable or
`popovLitFilt m₀ ξ ω Nseq k`-measurable for any `k : ℕ`. -/
theorem erratum_popov_litFilt_not_measurable :
    let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
    let αseq : ℕ → ℝ := fun _ ↦ 1
    let Nseq : ℕ → ℕ := fun _ ↦ 1
    let F : ℝ → ℝ := fun x ↦ x
    let Fhat : ℝ → ℝ → ℝ := fun u r ↦ u + r
    let g : Unit → ℝ → ℝ := fun _ x ↦ x - 1
    let subgradSel : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let D : ℝ := 4
    let c : ℝ := 2
    let d₀ : ℝ := 1
    let β : ℝ := 1
    let M_g : ℝ := 1
    let L : ℝ := 1
    let M : ℝ := 0
    let σ : ℝ := 1
    let x₀ : Bool → ℝ := fun _ ↦ 0
    let m₀ : MeasurableSpace Bool := MeasurableSpace.comap x₀ ⊤
    let ω : ℕ → ℕ → Bool → Unit := fun _ _ _ ↦ ()
    let ξ : ℕ → Bool → ℝ := fun t b ↦ match t with | 0 => (if b then 1 else -1) | _ + 1 => 0
    let u₁ : Bool → ℝ := fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) 1
    let v₁ : Bool → ℝ := fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) 1
    let x₁ : Bool → ℝ := fun s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) 1
    IsProbabilityMeasure P ∧ IsClosed Y ∧ Convex ℝ Y ∧ (feasibleSet Y g).Nonempty ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      (∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
        subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) ∧
      (∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g) ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) ∧
      Measurable[m₀] x₀ ∧ (∀ s, x₀ s ∈ Y) ∧
      Indep (MeasurableSpace.comap (ξ 0) inferInstance) m₀ P ∧
      (∀ k, Indep (MeasurableSpace.comap (ξ (k + 1)) inferInstance)
        (popovFiltU m₀ ξ ω Nseq k) P) ∧
      (∀ t i, Indep (MeasurableSpace.comap (ω t i) inferInstance)
        (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P) ∧
      (∀ t i, ∀ x ∈ Y, Metric.infDist x (feasibleSet Y g) ^ 2 ≤
        c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) ∧
      (∀ t, ∀ x ∈ Y, ∫ s, Fhat x (ξ t s) ∂P = F x) ∧
      (∀ t, ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ t s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ k : ℕ, popovLitFilt m₀ ξ ω Nseq k = ⊥) ∧
      (¬ Measurable[m₀] u₁ ∧ ¬ Measurable[m₀] v₁) ∧
      (∀ k : ℕ, ¬ Measurable[popovLitFilt m₀ ξ ω Nseq k] u₁ ∧
        ¬ Measurable[popovLitFilt m₀ ξ ω Nseq k] v₁ ∧
        ¬ Measurable[popovLitFilt m₀ ξ ω Nseq k] x₁) := by
  intro P Y αseq Nseq F Fhat g subgradSel D c d₀ β M_g L M σ x₀ m₀ ω ξ u₁ v₁ x₁
  have hP : IsProbabilityMeasure P := bool_prob_measure_eq
  obtain ⟨hSY, hYcl, hYconv, hSne, hdiam, hgcont, hgconv, hsel, hMg, hmono, hgrowth⟩ :=
    filtration_unit_interval_base
  have hm₀_bot : m₀ = ⊥ := comap_const_eq_bot ⊤ (0 : ℝ)
  have hfilt_bot : ∀ k : ℕ, popovLitFilt m₀ ξ ω Nseq k = ⊥ := by
    intro k
    cases k with
    | zero => rw [popovLitFilt_zero, hm₀_bot]
    | succ m =>
        rw [popovLitFilt_succ, hm₀_bot]
        have hω_bot : (⨆ t ∈ Finset.Icc 1 (m + 1), ⨆ i ∈ Finset.Icc 1 (Nseq t),
            (inferInstance : MeasurableSpace Unit).comap (ω t i)) = ⊥ := by
          apply le_antisymm _ bot_le
          refine iSup₂_le fun t _ ↦ iSup₂_le fun i _ ↦ ?_
          rw [comap_const_eq_bot inferInstance ()]
        have hξ_bot : (⨆ t ∈ Finset.Icc 1 (m + 2),
            (inferInstance : MeasurableSpace ℝ).comap (ξ t)) = ⊥ := by
          apply le_antisymm _ bot_le
          refine iSup₂_le fun t ht ↦ ?_
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp
            (Finset.mem_Icc.mp ht).1)
          have hξ_const : ξ (j + 1) = fun _ : Bool ↦ (0 : ℝ) := rfl
          rw [hξ_const, comap_const_eq_bot inferInstance (0 : ℝ)]
        rw [hω_bot, hξ_bot, sup_bot_eq, bot_sup_eq]
  have hu_true : u₁ true = -1 := by
    dsimp only [u₁]
    rw [popovU_succ, popovX_zero, popovU_zero]
    simp only [x₀, αseq, Fhat, ξ, one_smul, zero_add, zero_sub]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (-1 : ℝ) ∈ Y)
  have hu_false : u₁ false = 1 := by
    dsimp only [u₁]
    rw [popovU_succ, popovX_zero, popovU_zero]
    simp only [x₀, αseq, Fhat, ξ, one_smul, zero_add, Bool.false_eq_true, ↓reduceIte,
      sub_neg_eq_add]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (1 : ℝ) ∈ Y)
  have hv_true : v₁ true = 1 := by
    dsimp only [v₁]
    rw [popovV_succ, popovX_zero]
    change Optimization.metricProj Y (x₀ true - αseq 0 • Fhat (u₁ true) (ξ 1 true)) = 1
    rw [hu_true]
    simp only [x₀, αseq, Fhat, ξ, one_smul, add_zero, sub_neg_eq_add, zero_add]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (1 : ℝ) ∈ Y)
  have hv_false : v₁ false = -1 := by
    dsimp only [v₁]
    rw [popovV_succ, popovX_zero]
    change Optimization.metricProj Y (x₀ false - αseq 0 • Fhat (u₁ false) (ξ 1 false)) = -1
    rw [hu_false]
    simp only [x₀, αseq, Fhat, ξ, one_smul, add_zero, zero_sub]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (-1 : ℝ) ∈ Y)
  have hx_true : x₁ true = 1 := by
    dsimp only [x₁]
    rw [popovX_succ]
    change feasIter Y g subgradSel d₀ β (v₁ true) (fun i ↦ ω 1 i true) 1 = 1
    rw [hv_true, feasIter_succ, feasIter_zero, feasStep_def, polyakFeasStep_def]
    simp only [g, sub_self, max_self, mul_zero, zero_div, zero_smul, sub_zero]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (1 : ℝ) ∈ Y)
  have hx_false : x₁ false = -1 := by
    dsimp only [x₁]
    rw [popovX_succ]
    change feasIter Y g subgradSel d₀ β (v₁ false) (fun i ↦ ω 1 i false) 1 = -1
    rw [hv_false, feasIter_succ, feasIter_zero, feasStep_def, polyakFeasStep_def]
    have hmax : max (g () (-1)) 0 = 0 := max_eq_right (by norm_num [g])
    rw [hmax, mul_zero, zero_div, zero_smul, sub_zero]
    exact Optimization.metricProj_eq_self (by norm_num [Y] : (-1 : ℝ) ∈ Y)
  have hu_nm : ¬ @Measurable Bool ℝ ⊥ inferInstance u₁ :=
    not_measurable_bot_of_ne (by rw [hu_true, hu_false]; norm_num)
  have hv_nm : ¬ @Measurable Bool ℝ ⊥ inferInstance v₁ :=
    not_measurable_bot_of_ne (by rw [hv_true, hv_false]; norm_num)
  have hx_nm : ¬ @Measurable Bool ℝ ⊥ inferInstance x₁ :=
    not_measurable_bot_of_ne (by rw [hx_true, hx_false]; norm_num)
  refine ⟨hP, hYcl, hYconv, hSne, hdiam, hgcont, hgconv, hsel, hMg, hmono,
    hgrowth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfilt_bot, ⟨?_, ?_⟩, fun k ↦ ?_⟩
  · exact measurable_iff_comap_le.mpr (le_rfl.trans (MeasurableSpace.comap_mono le_top))
  · intro _; simp [Y, x₀]
  · rw [hm₀_bot]
    exact ProbabilityTheory.indep_bot_right _
  · intro k
    have hconst : ξ (k + 1) = fun _ : Bool ↦ (0 : ℝ) := rfl
    rw [hconst, comap_const_eq_bot inferInstance (0 : ℝ)]
    exact ProbabilityTheory.indep_bot_left _
  · intro t i
    rw [comap_const_eq_bot inferInstance ()]
    exact ProbabilityTheory.indep_bot_left _
  · intro t i x hx
    rw [hSY, Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num [c]) (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro t x _
    rw [integral_bool_half_count]
    cases t with
    | zero => simp only [Fhat, F, ξ, ↓reduceIte, Bool.false_eq_true]; ring
    | succ _ => simp only [Fhat, F, ξ]; ring
  · intro t x _
    rw [integral_bool_half_count]
    cases t with
    | zero => simp [Fhat, F, ξ, σ]; norm_num
    | succ _ => simp [Fhat, F, ξ, σ]
  · rwa [hm₀_bot]
  · rwa [hm₀_bot]
  · rw [hfilt_bot k]
    exact ⟨hu_nm, hv_nm, hx_nm⟩

end FiltrationDiscrepancy

section InfeasTermDiscrepancy

/-- **Infeasibility-term absolute-value placement (`main.tex` lines 920–924, line 923,
`\eqref{inf_rel}`, `arXiv:2509.12613v3`):**
The paper's infeasibility term `infeasTermPaper` (with the absolute value outside the supremum)
fails to satisfy `modDualGap S F xHat ≤ dualGap S F xTil + infeasTermPaper S F xHat xTil` (both
pointwise and in expectation), whereas `infeasTerm` repairs `\eqref{inf_rel}` while preserving the
Cauchy–Schwarz bound `\eqref{terminfes_error}` (line 945): on `H = EuclideanSpace ℝ (Fin 2)` with
`Y = [-1, 1] × [0, 1]`, `g _ z = -z 0`, `S = [0, 1] × [0, 1]`, `F z = (1 - z 1, z 0 + 1)`, and
`xHat = (-1, 0)`, all standing assumptions hold, `xTil = Π_S[xHat] = 0`, `dualGap S F xTil = 0`,
`infeasTermPaper S F xHat xTil = 0`, and `modDualGap S F xHat = 1`. -/
theorem erratum_infeasTermPaper_refuted :
    let Y : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | z 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1}
    let g : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ -z 0
    let S : Set (EuclideanSpace ℝ (Fin 2)) := feasibleSet Y g
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - z 1, z 0 + 1]
    let xHat : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    let xTil : EuclideanSpace ℝ (Fin 2) := Optimization.metricProj S xHat
    let P : Measure Unit := Measure.dirac ()
    IsClosed Y ∧ Convex ℝ Y ∧ S.Nonempty ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ (5 : ℝ)) ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ 1 * ‖u - v‖ + 0) ∧
      xHat = weightedAvg 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ xHat) ∧
      xTil = projectedWeightedAvg S 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ xHat) ∧
      xTil = 0 ∧
      dualGap S F xTil = 0 ∧
      infeasTermPaper S F xHat xTil = 0 ∧
      modDualGap S F xHat = 1 ∧
      ¬ (modDualGap S F xHat ≤ dualGap S F xTil + infeasTermPaper S F xHat xTil) ∧
      ¬ (∫ _s, modDualGap S F xHat ∂P ≤
        ∫ _s, dualGap S F xTil ∂P + ∫ _s, infeasTermPaper S F xHat xTil ∂P) := by
  intro Y g S F xHat xTil P
  have hYcl : IsClosed Y := by
    have hYeq : Y = ({z : EuclideanSpace ℝ (Fin 2) | -1 ≤ z 0} ∩ {z | z 0 ≤ 1}) ∩
        ({z | 0 ≤ z 1} ∩ {z | z 1 ≤ 1}) := by
      ext z; simp only [Y, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
    rw [hYeq]
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  have hYconv : Convex ℝ Y := by
    intro u hu v hv a b ha hb hab
    simp only [Y, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hu hv ⊢
    constructor <;> constructor <;> nlinarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2,
      hv.1.1, hv.1.2, hv.2.1, hv.2.2]
  have hS_iff : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ S ↔ z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    simp only [S, mem_feasibleSet_iff, Y, g, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hg, ⟨hz0, hz1⟩⟩
      exact ⟨⟨by linarith [hg ()], hz0.2⟩, hz1⟩
    · rintro ⟨hz0, hz1⟩
      exact ⟨fun _ ↦ by linarith [hz0.1], ⟨by linarith [hz0.1], hz0.2⟩, hz1⟩
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := by rw [hS_iff]; simp
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hScl : IsClosed S := isClosed_feasibleSet_of_continuous hYcl
    fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg
  have hSconv : Convex ℝ S := convex_feasibleSet hYconv
    fun _ ↦ ⟨convex_univ, fun u _ v _ c₁ c₂ _ _ _ ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)⟩
  have hxTil_zero : xTil = 0 := by
    dsimp only [xTil]; symm
    rw [Optimization.eq_metricProj_iff hSne hScl hSconv]
    refine ⟨h0S, fun z hz ↦ ?_⟩
    rw [hS_iff] at hz
    rw [sub_zero, sub_zero, eucl2_inner]
    change (-1 : ℝ) * z 0 + 0 * z 1 ≤ 0
    linarith [hz.1.1]
  have hwAvg : xHat = weightedAvg 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ xHat) := by
    rw [weightedAvg_def]; simp
  have hpAvg : xTil = projectedWeightedAvg S 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ xHat) := by
    rw [projectedWeightedAvg_def, weightedAvg_def]; simp [xTil]
  have hdg_til : dualGap S F xTil = 0 := by
    rw [hxTil_zero, dualGap_def]
    have hbdd : ∀ r ∈ {r : ℝ | ∃ z ∈ S, r = ⟪F z, 0 - z⟫_ℝ}, r ≤ 0 := by
      rintro r ⟨z, hz, rfl⟩
      rw [hS_iff] at hz; rw [zero_sub, eucl2_inner]
      change (1 - z 1) * (-z 0) + (z 0 + 1) * (-z 1) ≤ 0
      nlinarith [hz.1.1, hz.2.1]
    exact le_antisymm (csSup_le ⟨0, 0, h0S, by simp⟩ hbdd) (le_csSup ⟨0, hbdd⟩ ⟨0, h0S, by simp⟩)
  have hinf_paper : infeasTermPaper S F xHat xTil = 0 := by
    rw [infeasTermPaper_def, hxTil_zero, sub_zero]
    let z01 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have hz01_S : z01 ∈ S := by rw [hS_iff]; simp [z01]
    have hz01_val : ⟪F z01, xHat⟫_ℝ = 0 := by
      rw [eucl2_inner]; change (1 - 1) * (-1) + (0 + 1) * 0 = 0; norm_num
    have hbdd : ∀ r ∈ {r : ℝ | ∃ z ∈ S, r = ⟪F z, xHat⟫_ℝ}, r ≤ 0 := by
      rintro r ⟨z, hz, rfl⟩
      rw [hS_iff] at hz; rw [eucl2_inner]
      change (1 - z 1) * (-1) + (z 0 + 1) * 0 ≤ 0
      linarith [hz.2.2]
    have hsup0 : sSup {r : ℝ | ∃ z ∈ S, r = ⟪F z, xHat⟫_ℝ} = 0 :=
      le_antisymm (csSup_le ⟨0, z01, hz01_S, hz01_val.symm⟩ hbdd)
        (le_csSup ⟨0, hbdd⟩ ⟨z01, hz01_S, hz01_val.symm⟩)
    rw [hsup0, abs_zero]
  have hmod_hat : modDualGap S F xHat = 1 := by
    rw [modDualGap_def, dualGap_def]
    have hbdd_neg1 : ∀ r ∈ {r : ℝ | ∃ z ∈ S, r = ⟪F z, xHat - z⟫_ℝ}, r ≤ -1 := by
      rintro r ⟨z, hz, rfl⟩
      rw [hS_iff] at hz
      rw [eucl2_inner]
      simp only [PiLp.sub_apply]
      change (1 - z 1) * (-1 - z 0) + (z 0 + 1) * (0 - z 1) ≤ -1
      linarith [hz.1.1]
    have h0_val : ⟪F 0, xHat - 0⟫_ℝ = -1 := by
      rw [sub_zero, eucl2_inner]
      change (1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) * (-1) +
        ((0 : EuclideanSpace ℝ (Fin 2)) 0 + 1) * 0 = -1
      norm_num
    have hsup_neg1 : sSup {r : ℝ | ∃ z ∈ S, r = ⟪F z, xHat - z⟫_ℝ} = -1 := by
      refine le_antisymm ?_ ?_
      · exact csSup_le ⟨-1, 0, h0S, h0_val.symm⟩ hbdd_neg1
      · exact le_csSup ⟨-1, hbdd_neg1⟩ ⟨0, h0S, h0_val.symm⟩
    rw [hsup_neg1]
    norm_num
  refine ⟨hYcl, hYconv, hSne, ?_, fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg,
    fun _ ↦ ⟨convex_univ, fun u _ v _ c₁ c₂ _ _ _ ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)⟩,
    ?_, ?_, hwAvg, hpAvg, hxTil_zero, hdg_til, hinf_paper, hmod_hat, ?_, ?_⟩
  · intro u hu v hv
    rw [eucl2_norm_sq]
    simp only [PiLp.sub_apply]
    have h0 : (u 0 - v 0) ^ 2 ≤ 4 := by
      have : |u 0 - v 0| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hu.1.1, hv.1.2], by linarith [hu.1.2, hv.1.1]⟩
      nlinarith [abs_nonneg (u 0 - v 0), sq_abs (u 0 - v 0)]
    have h1 : (u 1 - v 1) ^ 2 ≤ 1 := by
      have : |u 1 - v 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hu.2.1, hv.2.2], by linarith [hu.2.2, hv.2.1]⟩
      nlinarith [abs_nonneg (u 1 - v 1), sq_abs (u 1 - v 1)]
    linarith
  · rw [GameTheory.isMonotoneOperatorOn_iff]
    intro u _ v _
    rw [eucl2_inner]
    simp only [PiLp.sub_apply]
    change ((1 - u 1) - (1 - v 1)) * (u 0 - v 0) + ((u 0 + 1) - (v 0 + 1)) * (u 1 - v 1) ≥ 0
    exact le_of_eq (by ring)
  · intro u _ v _
    rw [one_mul, add_zero, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), eucl2_norm_sq,
      eucl2_norm_sq]
    simp only [PiLp.sub_apply]
    change ((1 - u 1) - (1 - v 1)) ^ 2 + ((u 0 + 1) - (v 0 + 1)) ^ 2 ≤
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
    exact le_of_eq (by ring)
  · rw [hmod_hat, hdg_til, hinf_paper]
    norm_num
  · simp only [P, integral_dirac, hmod_hat, hdg_til, hinf_paper]
    norm_num

end InfeasTermDiscrepancy

section StepSizeThreshold

private lemma erratum4_log_101_lt_5 : Real.log 101 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (101 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
  have hpow_exp : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
  have h5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

private lemma erratum4_sqrt_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma erratum4_sqrt_three_halves_gt : (6 / 5 : ℝ) < Real.sqrt (3 / 2) := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma erratum4_iter_mem_Icc (αseq : ℕ → ℝ) (hα_nn : ∀ k, 0 ≤ αseq k)
    (hα_le : ∀ k, αseq k ≤ (1 : ℝ) / 10 ^ 6) (k : ℕ) (hk : k ≤ 100) :
    let Y : Set ℝ := Set.Icc (0 : ℝ) 1
    let g : Unit → ℝ → ℝ := fun _ x ↦ x - 1
    let xIt := korpelevichX Y g (fun _ _ ↦ 1) 1 1 (fun _ (_ : ℝ) ↦ (1 : ℝ)) αseq (fun _ ↦ 1)
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ ()) 1
    1 - (k : ℝ) / 10 ^ 6 ≤ xIt k ∧ xIt k ≤ 1 := by
  intro Y g xIt
  induction k with
  | zero => dsimp only [xIt]; rw [korpelevichX_zero]; norm_num
  | succ m ih =>
      obtain ⟨hm_lb, hm_ub⟩ := ih (Nat.le_of_succ_le hk)
      have hm1 : (m : ℝ) + 1 ≤ 100 := by exact_mod_cast hk
      have hstep_mem : xIt m - αseq m ∈ Y := by
        have hlo : (0 : ℝ) ≤ xIt m - αseq m := by
          have : (m : ℝ) / 10 ^ 6 + αseq m ≤ 100 / 10 ^ 6 := by linarith [hα_le m]
          linarith
        exact ⟨hlo, by linarith [hα_nn m]⟩
      have hv_eq : korpelevichV Y g (fun _ _ ↦ 1) 1 1 (fun _ (_ : ℝ) ↦ (1 : ℝ)) αseq
          (fun _ ↦ 1) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ ()) 1 (m + 1) =
          xIt m - αseq m := by
        rw [korpelevichV_succ]
        change Optimization.metricProj Y (xIt m - αseq m • (1 : ℝ)) = xIt m - αseq m
        rw [smul_eq_mul, mul_one, Optimization.metricProj_eq_self hstep_mem]
      have hx_eq : xIt (m + 1) = xIt m - αseq m := by
        dsimp only [xIt]
        rw [korpelevichX_succ, hv_eq, feasIter_succ, feasIter_zero, feasStep_def,
          polyakFeasStep_def]
        have hg_le : g () (xIt m - αseq m) ≤ 0 := by simp only [g]; linarith [hstep_mem.2]
        rw [max_eq_right hg_le, mul_zero, zero_div, zero_smul, sub_zero]
        exact Optimization.metricProj_eq_self hstep_mem
      rw [hx_eq]; push_cast
      exact ⟨by linarith [hα_le m], by linarith [hα_nn m]⟩

private lemma erratum4_modDualGap_gt {y : ℝ} (hy : 99 / 100 < y) :
    (99 / 100 : ℝ) < modDualGap (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) y := by
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = ⟪(1 : ℝ), y - x⟫_ℝ} := by
    refine ⟨|y| + 1, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    linarith [le_abs_self y, hx.1]
  have hle : y ≤ dualGap (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) y := by
    rw [dualGap_def]
    have h0 : ⟪(1 : ℝ), y - 0⟫_ℝ = y := by simp
    calc y = ⟪(1 : ℝ), y - 0⟫_ℝ := h0.symm
      _ ≤ sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = ⟪(1 : ℝ), y - x⟫_ℝ} :=
        le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [modDualGap_def]
  exact hy.trans_le (hle.trans (le_abs_self _))

/-- **Step-size threshold in `thm_Kor1` and `thm_Kor2` (`main.tex` lines 1053–1062, constant step
at line 1060, and lines 1110–1116, `arXiv:2509.12613v3`):**
Omitting the step-size threshold `αbar ≤ √(1 - w₄) / L` (`αbar / √T ≤ √(1 - w₄) / (√2 L)`)
invalidates all three uncapped rate bounds in `thm_Kor1` and `thm_Kor2`. On the concrete instance
below, every hypothesis of `thm_Kor1_decay_of_le`, `thm_Kor1_const_of_le`, and `thm_Kor2_of_le`
other than `hα_le` holds, yet all three uncapped RHS bounds are `< 4 / 5` while all three LHS
expectations are `> 99 / 100`. -/
theorem erratum_thm_Kor1_Kor2_uncapped_refuted :
    let P : Measure Unit := Measure.dirac ()
    let Y : Set ℝ := Set.Icc (0 : ℝ) 1
    let g : Unit → ℝ → ℝ := fun _ x ↦ x - 1
    let subgradSel : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let d₀ : ℝ := 1
    let β : ℝ := 1
    let M_g : ℝ := 1
    let D : ℝ := 1
    let c : ℝ := 10 / 9
    let w₄ : ℝ := 1 - (1 / 10 : ℝ) ^ 16
    let αbar : ℝ := 2 / 5
    let F : ℝ → ℝ := fun _ ↦ 1
    let Fhat : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let L : ℝ := 1 / 100
    let M : ℝ := 0
    let σ : ℝ := 0
    let xref : ℝ := 0
    let h₀ : ℝ := 0
    let T : ℕ := 100
    let Nseq : ℕ → ℕ := fun _ ↦ 1
    let m₀ : MeasurableSpace Unit := ⊤
    let x₀ : Unit → ℝ := fun _ ↦ 1
    let ξ₁ : ℕ → Unit → ℝ := fun _ _ ↦ 0
    let ξ₂ : ℕ → Unit → ℝ := fun _ _ ↦ 0
    let ω : ℕ → ℕ → Unit → Unit := fun _ _ _ ↦ ()
    let αseq : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let αconst : ℕ → ℝ :=
      fun _ ↦ min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let γ_inv : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let K : ℝ := ((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
      6 * M ^ 2 + 13 * σ ^ 2
    let xDim : ℕ → Unit → ℝ := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xConst : ℕ → Unit → ℝ := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let lhsDecay := ∫ s, modDualGap (feasibleSet Y g) F
      (weightedAvg T αseq (fun k ↦ xDim k s)) ∂P
    let rhsDecay := Real.sqrt 2 * D / (αbar * Real.sqrt T) +
      ((αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) / Real.sqrt T +
      ∫ s, infeasTerm (feasibleSet Y g) F
        (weightedAvg T αseq (fun k ↦ xDim k s))
        (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xDim k s)) ∂P
    let lhsConst := ∫ s, modDualGap (feasibleSet Y g) F
      (weightedAvg T αconst (fun k ↦ xConst k s)) ∂P
    let rhsConst := D / (αbar * Real.sqrt T) + αbar * K / Real.sqrt T +
      ∫ s, infeasTerm (feasibleSet Y g) F
        (weightedAvg T αconst (fun k ↦ xConst k s))
        (projectedWeightedAvg (feasibleSet Y g) T αconst (fun k ↦ xConst k s)) ∂P
    let lhsInv := ∫ s, modDualGap (feasibleSet Y g) F
      (weightedAvg T γ_inv (fun k ↦ xDim k s)) ∂P
    let rhsInv := (3 * D / αbar + αbar * K) /
        (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
      ∫ s, infeasTerm (feasibleSet Y g) F
        (weightedAvg T γ_inv (fun k ↦ xDim k s))
        (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun k ↦ xDim k s)) ∂P
    IsProbabilityMeasure P ∧ IsClosed Y ∧ Convex ℝ Y ∧
      0 < β ∧ β < 2 ∧ 0 < w₄ ∧ w₄ < 1 ∧ 0 < αbar ∧
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry subgradSel) ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      (∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
        subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) ∧
      0 < M_g ∧ (∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g) ∧
      (feasibleSet Y g).Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) ∧
      Measurable F ∧ Measurable (Function.uncurry Fhat) ∧ 0 < L ∧ 0 ≤ M ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) ∧
      xref ∈ Y ∧ h₀ ∈ feasibleSet Y g ∧ 2 ≤ T ∧
      (∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k) ∧ m₀ ≤ (inferInstance : MeasurableSpace Unit) ∧
      Measurable[m₀] x₀ ∧ (∀ s, x₀ s ∈ Y) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k)) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i)) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1),
        Indep (MeasurableSpace.comap (ξ₁ k) inferInstance)
          (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1),
        Indep (MeasurableSpace.comap (ξ₂ k) inferInstance)
          (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
        Indep (MeasurableSpace.comap (ω t i) inferInstance)
          (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P) ∧
      0 < c ∧ q < 1 ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
        Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
        Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P) ∧
      (∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      ¬ (αbar ≤ Real.sqrt (1 - w₄) / L) ∧
      ¬ (αbar / Real.sqrt T ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ∧
      ((99 / 100 : ℝ) < lhsDecay ∧ rhsDecay < 4 / 5 ∧ ¬ (lhsDecay ≤ rhsDecay)) ∧
      ((99 / 100 : ℝ) < lhsConst ∧ rhsConst < 4 / 5 ∧ ¬ (lhsConst ≤ rhsConst)) ∧
      ((99 / 100 : ℝ) < lhsInv ∧ rhsInv < 4 / 5 ∧ ¬ (lhsInv ≤ rhsInv)) := by
  intro P Y g subgradSel d₀ β M_g D c w₄ αbar F Fhat L M σ xref h₀ T Nseq m₀ x₀ ξ₁ ξ₂ ω
    αseq αconst γ_inv q K xDim xConst lhsDecay rhsDecay lhsConst rhsConst lhsInv rhsInv
  have hSY : feasibleSet Y g = Y := by
    ext x
    simp only [mem_feasibleSet_iff, Y, g, Set.mem_Icc, and_iff_right_iff_imp]
    intro hx _; linarith [hx.2]
  have hSne : (feasibleSet Y g).Nonempty := ⟨0, by rw [hSY]; simp [Y]⟩
  have hScl : IsClosed (feasibleSet Y g) := by rw [hSY]; exact isClosed_Icc
  have hSconv : Convex ℝ (feasibleSet Y g) := by rw [hSY]; exact convex_Icc 0 1
  have hsqrt100 : Real.sqrt (T : ℝ) = 10 := by
    dsimp only [T]; rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt1w : Real.sqrt (1 - w₄) = (1 : ℝ) / 10 ^ 8 := by
    have heq : 1 - w₄ = ((1 : ℝ) / 10 ^ 8) ^ 2 := by dsimp only [w₄]; norm_num
    rw [heq, Real.sqrt_sq (by positivity)]
  have hcstep_pos : 0 < Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) := by
    rw [hsqrt1w]; positivity
  have hcstep_le : Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) ≤ (1 : ℝ) / 10 ^ 6 := by
    rw [hsqrt1w]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hdiv : (1 : ℝ) / 10 ^ 8 / (Real.sqrt 2 * L) ≤ (1 : ℝ) / 10 ^ 8 / (1 * L) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num [L])
        (mul_le_mul_of_nonneg_right h1 (by norm_num [L]))
    exact hdiv.trans_eq (by norm_num [L])
  have hαseq_pos : ∀ k, 0 < αseq k := fun k ↦ cappedStep_pos (by norm_num [αbar]) hcstep_pos k
  have hαseq_le : ∀ k, αseq k ≤ (1 : ℝ) / 10 ^ 6 := fun k ↦
    (cappedStep_le_cap αbar _ k).trans hcstep_le
  have hαconst_pos : ∀ k, 0 < αconst k := fun _ ↦
    lt_min (by rw [hsqrt100]; norm_num [αbar]) hcstep_pos
  have hαconst_le : ∀ k, αconst k ≤ (1 : ℝ) / 10 ^ 6 := fun _ ↦
    (min_le_right _ _).trans hcstep_le
  have h_infeas_zero : ∀ (γ : ℕ → ℝ) (x : ℕ → Unit → ℝ),
      (∀ k ∈ Finset.Icc 1 T, 0 < γ k) → (∀ k ∈ Finset.Icc 1 T, x k () ∈ feasibleSet Y g) →
      (∀ k ∈ Finset.Icc 1 T, x k () ∈ Y) →
      (∫ s, infeasTerm (feasibleSet Y g) F
        (weightedAvg T γ (fun k ↦ x k s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ x k s)) ∂P) = 0 := by
    intro γ x _ hxS _
    rw [integral_dirac]
    have hproj_eq : projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ x k ()) =
        weightedAvg T γ (fun k ↦ x k ()) := by
      rw [projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by rw [Optimization.metricProj_eq_self (hxS k hk)]
    rw [hproj_eq, infeasTerm_def, sub_self]
    simp only [inner_zero_right, abs_zero]
    obtain ⟨z₀, hz₀⟩ := hSne
    have hset' : {r : ℝ | ∃ z ∈ feasibleSet Y g, r = 0} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨z₀, hz₀, h⟩⟩
    rw [hset', csSup_singleton]
  have hxDim_mem_Icc : ∀ k ∈ Finset.Icc 1 T,
      xDim k () ∈ Set.Icc ((9999 : ℝ) / 10000) 1 := fun k hk ↦ by
    have hkT : k ≤ 100 := (Finset.mem_Icc.mp hk).2
    have hmem := erratum4_iter_mem_Icc αseq (fun j ↦ (hαseq_pos j).le) hαseq_le k hkT
    have hmem' : 1 - (k : ℝ) / 10 ^ 6 ≤ xDim k () ∧ xDim k () ≤ 1 := by
      simpa only [xDim, Y, g, subgradSel, d₀, β, Fhat, Nseq, x₀, ξ₁, ξ₂, ω] using hmem
    have hk_le : (k : ℝ) / 10 ^ 6 ≤ 100 / 10 ^ 6 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkT) (by positivity)
    exact ⟨by linarith [hmem'.1], hmem'.2⟩
  have hxConst_mem_Icc : ∀ k ∈ Finset.Icc 1 T,
      xConst k () ∈ Set.Icc ((9999 : ℝ) / 10000) 1 := fun k hk ↦ by
    have hkT : k ≤ 100 := (Finset.mem_Icc.mp hk).2
    have hmem := erratum4_iter_mem_Icc αconst (fun j ↦ (hαconst_pos j).le) hαconst_le k hkT
    have hmem' : 1 - (k : ℝ) / 10 ^ 6 ≤ xConst k () ∧ xConst k () ≤ 1 := by
      simpa only [xConst, Y, g, subgradSel, d₀, β, Fhat, Nseq, x₀, ξ₁, ξ₂, ω] using hmem
    have hk_le : (k : ℝ) / 10 ^ 6 ≤ 100 / 10 ^ 6 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkT) (by positivity)
    exact ⟨by linarith [hmem'.1], hmem'.2⟩
  have hxDim_mem_S : ∀ k ∈ Finset.Icc 1 T, xDim k () ∈ feasibleSet Y g := fun k hk ↦ by
    rw [hSY]; have h := hxDim_mem_Icc k hk; exact ⟨by linarith [h.1], h.2⟩
  have hxConst_mem_S : ∀ k ∈ Finset.Icc 1 T, xConst k () ∈ feasibleSet Y g := fun k hk ↦ by
    rw [hSY]; have h := hxConst_mem_Icc k hk; exact ⟨by linarith [h.1], h.2⟩
  have hLHS_gt : ∀ (γ : ℕ → ℝ) (x : ℕ → Unit → ℝ),
      (∀ k ∈ Finset.Icc 1 T, 0 < γ k) →
      (∀ k ∈ Finset.Icc 1 T, x k () ∈ Set.Icc ((9999 : ℝ) / 10000) 1) →
      (99 / 100 : ℝ) <
        ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ x k s)) ∂P :=
    fun γ x hγ_pos hxI ↦ by
      rw [integral_dirac, hSY]
      have havg := weightedAvg_mem_of_convex (convex_Icc ((9999 : ℝ) / 10000) 1)
        (fun k hk ↦ (hγ_pos k hk).le)
        (Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) hxI
      exact erratum4_modDualGap_gt (by linarith [havg.1])
  have hK_nn : 0 ≤ K := by
    have hw4_pos : 0 < w₄ := by dsimp only [w₄]; norm_num
    have hq_pos : 0 < q := by dsimp only [q, β, c, M_g]; norm_num
    have h1q : 0 ≤ 1 - q := by dsimp only [q, β, c, M_g]; norm_num
    dsimp only [K]; positivity
  have hK_lt : K < 3 / 2 := by
    have hB_eq : boundedOpConst F L M D xref = 101 / 100 := by
      rw [boundedOpConst_def]; simp [F, L, M, D, xref]; norm_num
    have hw4_gt : (9 / 10 : ℝ) < w₄ := by dsimp only [w₄]; norm_num
    have hinv_w4 : 1 / w₄ < 10 / 9 := by
      rw [div_lt_div_iff₀ (by norm_num [w₄]) (by norm_num)]; norm_num [w₄]
    have hq_eq : (1 - q) / q = 1 / 9 := by dsimp only [q, β, c, M_g]; norm_num
    dsimp only [K]; rw [hB_eq, hq_eq]; norm_num [M, σ]
  have hinfDecay : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xDim k s))
      (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xDim k s)) ∂P = 0 :=
    h_infeas_zero αseq xDim (fun k _ ↦ hαseq_pos k) hxDim_mem_S
      (fun k hk ↦ by rw [← hSY]; exact hxDim_mem_S k hk)
  have hinfConst : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αconst (fun k ↦ xConst k s))
      (projectedWeightedAvg (feasibleSet Y g) T αconst (fun k ↦ xConst k s)) ∂P = 0 :=
    h_infeas_zero αconst xConst (fun k _ ↦ hαconst_pos k) hxConst_mem_S
      (fun k hk ↦ by rw [← hSY]; exact hxConst_mem_S k hk)
  have hinfInv : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ_inv (fun k ↦ xDim k s))
      (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun k ↦ xDim k s)) ∂P = 0 :=
    h_infeas_zero γ_inv xDim (fun k _ ↦ inv_pos.mpr (hαseq_pos k)) hxDim_mem_S
      (fun k hk ↦ by rw [← hSY]; exact hxDim_mem_S k hk)
  have hrhsDecay_lt : rhsDecay < 4 / 5 := by
    dsimp only [rhsDecay]; rw [hinfDecay, add_zero, hsqrt100]
    obtain ⟨hs2_gt, hs2_lt⟩ := erratum4_sqrt_two_bounds
    have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by norm_num [T])
    have hlog_lt : Real.log ((T : ℝ) + 1) < 5 := by
      change Real.log (((100 : ℕ) : ℝ) + 1) < 5; norm_num; exact erratum4_log_101_lt_5
    have h1 : Real.sqrt 2 * D / (αbar * 10) < (3 / 2) * D / (αbar * 10) :=
      div_lt_div_of_pos_right (by nlinarith [show D = 1 by rfl]) (by norm_num [αbar])
    have h2 : (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1) / 10 <
        ((αbar / (7 / 5)) * (3 / 2) * 5) / 10 := by
      have ha1 : αbar / Real.sqrt 2 < αbar / (7 / 5) :=
        div_lt_div_of_pos_left (by norm_num [αbar]) (by norm_num) hs2_gt
      have hm1 : (αbar / Real.sqrt 2) * K < (αbar / (7 / 5)) * (3 / 2) :=
        mul_lt_mul'' ha1 hK_lt (by positivity) hK_nn
      have hm2 : (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1) <
          (αbar / (7 / 5)) * (3 / 2) * 5 := mul_lt_mul'' hm1 hlog_lt (by positivity) hlog_nn
      exact div_lt_div_of_pos_right hm2 (by norm_num)
    have h3 : (3 / 2 : ℝ) * D / (αbar * 10) + ((αbar / (7 / 5)) * (3 / 2) * 5) / 10 < 4 / 5 := by
      norm_num [D, αbar]
    linarith
  have hrhsConst_lt : rhsConst < 4 / 5 := by
    dsimp only [rhsConst]; rw [hinfConst, add_zero, hsqrt100]
    norm_num [D, αbar] at hK_lt ⊢; linarith
  have hrhsInv_lt : rhsInv < 4 / 5 := by
    dsimp only [rhsInv]; rw [hinfInv, add_zero, hsqrt100]
    have hden_gt : (8 / 15 : ℝ) < Real.sqrt (3 / 2) - 2 / 3 := by
      linarith [erratum4_sqrt_three_halves_gt]
    have hnum_lt : 3 * D / αbar + αbar * K < 81 / 10 := by norm_num [D, αbar]; linarith
    have hfrac1 : (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * 10) <
        (81 / 10 : ℝ) / (2 * (8 / 15) * 10) :=
      div_lt_div₀ hnum_lt (by linarith) (by positivity) (by positivity)
    exact hfrac1.trans (by norm_num)
  have hlhsDecay_gt : (99 / 100 : ℝ) < lhsDecay :=
    hLHS_gt αseq xDim (fun k _ ↦ hαseq_pos k) hxDim_mem_Icc
  have hlhsConst_gt : (99 / 100 : ℝ) < lhsConst :=
    hLHS_gt αconst xConst (fun k _ ↦ hαconst_pos k) hxConst_mem_Icc
  have hlhsInv_gt : (99 / 100 : ℝ) < lhsInv :=
    hLHS_gt γ_inv xDim (fun k _ ↦ inv_pos.mpr (hαseq_pos k)) hxDim_mem_Icc
  refine ⟨MeasureTheory.Measure.dirac.isProbabilityMeasure, isClosed_Icc, convex_Icc 0 1,
    by norm_num, by norm_num, by dsimp only [w₄]; norm_num, by dsimp only [w₄]; norm_num,
    by norm_num, measurable_snd.sub measurable_const, measurable_const,
    fun _ ↦ continuous_id.sub continuous_const,
    fun _ ↦ ⟨convex_univ, fun u _ v _ c₁ c₂ _ _ _ ↦ by
      simp only [g, smul_eq_mul]; nlinarith⟩,
    fun _ z hz hpos ↦ by
      exfalso; have hgz : g () z ≤ 0 := by simp only [g]; linarith [hz.2]
      rw [max_eq_right hgz] at hpos; linarith,
    by norm_num, fun _ z _ d hd ↦ by
      have hd1 : d = 1 := hilbertSubdiff_affine_real (m := 1) (b := -1)
        (by convert hd using 2; ext y; simp only [g]; ring)
      subst hd1; norm_num [M_g],
    hSne, fun u hu v hv ↦ by
      have hle : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u - v)],
    measurable_const, measurable_const, by norm_num, by norm_num,
    by rw [GameTheory.isMonotoneOperatorOn_iff]; intro u _ v _; simp [F],
    fun u _ v _ ↦ by simp only [F, sub_self, norm_zero, M, add_zero]; positivity,
    by simp [Y, xref], by rw [hSY]; simp [Y, h₀], by norm_num [T],
    fun _ _ ↦ le_rfl, le_top, measurable_const, fun _ ↦ by simp [Y, x₀],
    fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const, fun _ _ _ _ ↦ measurable_const,
    fun k _ ↦ by
      rw [comap_const_eq_bot inferInstance (0 : ℝ)]; exact ProbabilityTheory.indep_bot_left _,
    fun k _ ↦ by
      rw [comap_const_eq_bot inferInstance (0 : ℝ)]; exact ProbabilityTheory.indep_bot_left _,
    fun t _ i _ ↦ by
      rw [comap_const_eq_bot inferInstance ()]; exact ProbabilityTheory.indep_bot_left _,
    by norm_num, by dsimp only [q, β, c, M_g]; norm_num,
    fun _ _ _ _ x hx ↦ by
      rw [hSY, Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num [c]) (integral_nonneg fun _ ↦ sq_nonneg _),
    fun _ _ _ _ ↦ integrable_const _, fun _ _ _ _ ↦ by simp [Fhat, F, P],
    fun _ _ _ _ ↦ by dsimp only [Fhat, F]; exact integrable_const _,
    fun _ _ _ _ ↦ by simp [Fhat, F, P, σ],
    fun _ _ _ _ ↦ by dsimp only [Fhat, F]; exact integrable_const _,
    fun _ _ _ _ ↦ by simp [Fhat, F, P, σ],
    ?_, ?_,
    ⟨hlhsDecay_gt, hrhsDecay_lt, by linarith⟩,
    ⟨hlhsConst_gt, hrhsConst_lt, by linarith⟩,
    ⟨hlhsInv_gt, hrhsInv_lt, by linarith⟩⟩
  · rw [hsqrt1w]; norm_num [αbar, L]
  · rw [hsqrt100]; intro hle
    linarith [hcstep_le, show (1 : ℝ) / 10 ^ 6 < αbar / 10 by norm_num [αbar]]

end StepSizeThreshold

section PopovVarianceCoeff

private lemma erratum5_mem_Y (a b : ℝ) (h : a ^ 2 + (b - 1 / 2) ^ 2 ≤ (51 / 100) ^ 2) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] ∈
      Metric.closedBall ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, (1 / 2 : ℝ)]) (51 / 100) := by
  rw [Metric.mem_closedBall, ← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 100)]
  apply Real.sqrt_le_sqrt
  rw [eucl2_dist_sq]
  change (a - 0) ^ 2 + (b - 1 / 2) ^ 2 ≤ (51 / 100) ^ 2
  simpa using h

/-- **Variance coefficient in `lem_Popov2` (`main.tex` lines 1297–1329, statement line 1302,
proof lines 1323–1328, `arXiv:2509.12613v3`):**
In `lem_Popov2`, expanding `\label{lem_new_seq}` adds `‖b̄_{k+1}‖^2 * α_k^2` to
`(4 * ‖b̄_{k+1}‖^2 + 4 * ‖b̄_k‖^2) * α_k^2`, yielding sharp coefficient `5` on `‖b̄_{k+1}‖^2`.
On the concrete 2D instance below, every hypothesis of `lem_Popov2` holds (and `h₀ ∈ S`), the
literal inequality with coefficient `4` strictly fails (`RHS - LHS = -2625551 / 1225000000000`),
and the repaired `lem_Popov2` with coefficient `5` holds. -/
theorem erratum_lem_Popov2_coeff_four_refuted :
    let c₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c₀ (51 / 100)
    let g : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -1
    let subgradSel : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let d₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let β : ℝ := 1
    let M_g : ℝ := 1
    let D : ℝ := (51 / 50 : ℝ) ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-z 1, z 0]
    let Fhat : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ n ↦
      match n with
      | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -100]
      | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-10 / 7, 0]
      | _ + 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![5 / 7, 1 / 35]
    let L : ℝ := 1
    let M : ℝ := 0
    let ζ : ℝ := 1000
    let xref : EuclideanSpace ℝ (Fin 2) := 0
    let αseq : ℕ → ℝ := fun _ ↦ 1 / 100
    let Nseq : ℕ → ℕ := fun _ ↦ 1
    let ξ : ℕ → ℕ := id
    let ω : ℕ → ℕ → Unit := fun _ _ ↦ ()
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let k : ℕ := 1
    let B : ℝ := boundedOpConst F L M D xref
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    let lhs := 2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ
    let rhsFour := ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
      (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
      ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
      2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
      ((1 / ζ + 3) * B ^ 2 + 4 * ‖b (k + 1)‖ ^ 2 + 4 * ‖b k‖ ^ 2) * (αseq k) ^ 2
    let rhsFive := ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
      (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
      ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
      2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
      ((1 / ζ + 3) * B ^ 2 + 5 * ‖b (k + 1)‖ ^ 2 + 4 * ‖b k‖ ^ 2) * (αseq k) ^ 2
    IsClosed Y ∧ Convex ℝ Y ∧ 0 < β ∧ β < 2 ∧
      (∀ a, Continuous (g a)) ∧ (∀ a, ConvexOn ℝ Set.univ (g a)) ∧
      (∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
        subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) ∧
      (∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g) ∧
      (feasibleSet Y g).Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) ∧
      0 ≤ L ∧ 0 < ζ ∧ GameTheory.IsMonotoneOperatorOn Y F ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) ∧
      xref ∈ Y ∧ x₀ ∈ Y ∧ h₀ ∈ feasibleSet Y g ∧ x ∈ feasibleSet Y g ∧
      1 ≤ k ∧ 0 < αseq k ∧
      rhsFour - lhs = -2625551 / 1225000000000 ∧
      ¬ (lhs ≤ rhsFour) ∧
      lhs ≤ rhsFive := by
  intro c₀ Y g subgradSel d₀ β M_g D F Fhat L M ζ xref αseq Nseq ξ ω x₀ h₀ x k B
    v u xIt b h lhs rhsFour rhsFive
  have hYcl : IsClosed Y := Metric.isClosed_closedBall
  have hYconv : Convex ℝ Y := convex_closedBall c₀ (51 / 100)
  have hSY : feasibleSet Y g = Y := by
    ext z
    simp only [mem_feasibleSet_iff, g, and_iff_right_iff_imp]
    intro _ _
    norm_num
  have h0_eq :
      (0 : EuclideanSpace ℝ (Fin 2)) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] := by
    ext i; fin_cases i <;> simp
  have h0Y : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y := by
    rw [h0_eq]; exact erratum5_mem_Y 0 0 (by norm_num)
  have hxY : x ∈ Y := erratum5_mem_Y 0 1 (by norm_num)
  have hxS : x ∈ feasibleSet Y g := by rw [hSY]; exact hxY
  have hh0S : h₀ ∈ feasibleSet Y g := by rw [hSY]; exact h0Y
  have hSne : (feasibleSet Y g).Nonempty := ⟨0, hh0S⟩
  have hdiam : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, ‖z₁ - z₂‖ ^ 2 ≤ D := fun z₁ hz₁ z₂ hz₂ ↦ by
    have htri : ‖z₁ - z₂‖ ≤ 51 / 50 := by
      rw [← dist_eq_norm]
      have hd1 : dist z₁ c₀ ≤ 51 / 100 := Metric.mem_closedBall.mp hz₁
      have hd2 : dist z₂ c₀ ≤ 51 / 100 := Metric.mem_closedBall.mp hz₂
      linarith [dist_triangle_right z₁ z₂ c₀]
    dsimp only [D]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hgcont : ∀ a, Continuous (g a) := fun _ ↦ continuous_const
  have hgconv : ∀ a, ConvexOn ℝ Set.univ (g a) := fun _ ↦ convexOn_const (-1) convex_univ
  have hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z :=
    fun _ _ _ hpos ↦ by exfalso; norm_num [g] at hpos
  have hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g :=
    fun _ _ _ d hd ↦ by
      have hd0 : d = 0 := hilbertSubdiff_const_eq_zero (c := -1) (by simpa [g] using hd)
      subst hd0; norm_num [M_g]
  have hmono : GameTheory.IsMonotoneOperatorOn Y F := by
    rw [GameTheory.isMonotoneOperatorOn_iff]
    intro z₁ _ z₂ _
    rw [eucl2_inner]; simp only [PiLp.sub_apply]
    change (-(z₁ 1) - -(z₂ 1)) * (z₁ 0 - z₂ 0) + (z₁ 0 - z₂ 0) * (z₁ 1 - z₂ 1) ≥ 0
    exact le_of_eq (by ring)
  have hgrowth : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖ + M := by
    intro z₁ _ z₂ _
    rw [one_mul, add_zero, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), eucl2_norm_sq,
      eucl2_norm_sq]
    simp only [PiLp.sub_apply]
    change (-(z₁ 1) - -(z₂ 1)) ^ 2 + (z₁ 0 - z₂ 0) ^ 2 ≤ (z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2
    exact le_of_eq (by ring)
  have hu1 : u 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    dsimp only [u]; rw [popovU_succ, popovX_zero, popovU_zero]
    rw [show x₀ - αseq 0 • Fhat x₀ (ξ 0) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] by
      ext i; fin_cases i <;> simp [x₀, αseq, Fhat, ξ]]
    exact Optimization.metricProj_eq_self hxY
  have hv1 : v 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 70, 0] := by
    dsimp only [v]; rw [popovV_succ, popovX_zero]
    change Optimization.metricProj Y (x₀ - αseq 0 • Fhat (u 1) (ξ 1)) = _
    rw [show x₀ - αseq 0 • Fhat (u 1) (ξ 1) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 70, 0] by
      ext i; fin_cases i <;> simp [x₀, αseq, Fhat, ξ]; norm_num]
    exact Optimization.metricProj_eq_self (erratum5_mem_Y (1 / 70) 0 (by norm_num))
  have hv1_mem : v 1 ∈ Y := by rw [hv1]; exact erratum5_mem_Y (1 / 70) 0 (by norm_num)
  have hx1 : xIt 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 70, 0] := by
    dsimp only [xIt]; rw [popovX_succ]
    change feasIter Y g subgradSel d₀ β (v 1) (fun i ↦ ω 1 i) 1 = _
    rw [feasIter_succ, feasIter_zero, feasStep_def, polyakFeasStep_def]
    have hmax : max (g (ω 1 1) (v 1)) 0 = 0 := max_eq_right (by norm_num [g])
    rw [hmax, mul_zero, zero_div, zero_smul, sub_zero, Optimization.metricProj_eq_self hv1_mem]
    exact hv1
  have hu2 : u 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 35, 0] := by
    dsimp only [u]; rw [popovU_succ]
    change Optimization.metricProj Y (xIt 1 - αseq 1 • Fhat (u 1) (ξ 1)) = _
    rw [hx1]
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 70, 0] - αseq 1 • Fhat (u 1) (ξ 1) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 35, 0] by
      ext i; fin_cases i <;> simp [αseq, Fhat, ξ]; norm_num]
    exact Optimization.metricProj_eq_self (erratum5_mem_Y (1 / 35) 0 (by norm_num))
  have hv2 : v 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 140, -1 / 3500] := by
    dsimp only [v]; rw [popovV_succ]
    change Optimization.metricProj Y (xIt 1 - αseq 1 • Fhat (u 2) (ξ 2)) = _
    rw [hx1]
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 70, 0] - αseq 1 • Fhat (u 2) (ξ 2) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 140, -1 / 3500] by
      ext i; fin_cases i <;> simp [αseq, Fhat, ξ] <;> norm_num]
    exact Optimization.metricProj_eq_self (erratum5_mem_Y (1 / 140) (-1 / 3500) (by norm_num))
  have hb1 : b 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 7, 0] := by
    dsimp only [b]; rw [popovErr_apply]
    change F (u 1) - Fhat (u 1) (ξ 1) = _
    rw [hu1]; ext i; fin_cases i <;> simp [F, Fhat, ξ]; norm_num
  have hb2 : b 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-5 / 7, 0] := by
    dsimp only [b]; rw [popovErr_apply]
    change F (u 2) - Fhat (u 2) (ξ 2) = _
    rw [hu2]; ext i; fin_cases i <;> simp [F, Fhat, ξ]; norm_num
  have hh1 : h 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-3 / 700, 0] := by
    dsimp only [h]; rw [projErrSeq_succ, projErrSeq_zero]
    change Optimization.metricProj (feasibleSet Y g) (h₀ - αseq 0 • b 1) = _
    rw [hb1, hSY]
    rw [show h₀ - αseq 0 • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 7, 0] =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-3 / 700, 0] by
      ext i; fin_cases i <;> simp [h₀, αseq]; norm_num]
    exact Optimization.metricProj_eq_self (erratum5_mem_Y (-3 / 700) 0 (by norm_num))
  have hh2 : h 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 350, 0] := by
    dsimp only [h]; rw [projErrSeq_succ]
    change Optimization.metricProj (feasibleSet Y g) (h 1 - αseq 1 • b 2) = _
    rw [hh1, hb2, hSY]
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-3 / 700, 0] -
          αseq 1 • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-5 / 7, 0] =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 350, 0] by
      ext i; fin_cases i <;> simp [αseq]; norm_num]
    exact Optimization.metricProj_eq_self (erratum5_mem_Y (1 / 350) 0 (by norm_num))
  have hB_eq : B = 51 / 50 := by
    dsimp only [B]; rw [boundedOpConst_def]
    have hF0 : F 0 = 0 := by ext i; fin_cases i <;> simp [F]
    rw [show xref = 0 from rfl, hF0, norm_zero, add_zero]
    dsimp only [L, M, D]; rw [one_mul, Real.sqrt_sq (by norm_num)]; norm_num
  have hx1_mem : xIt 1 ∈ feasibleSet Y g := by rw [hSY, hx1, ← hv1]; exact hv1_mem
  have hproj_x1 : Optimization.metricProj (feasibleSet Y g) (xIt 1) = xIt 1 :=
    Optimization.metricProj_eq_self hx1_mem
  have hinf_x1 : Metric.infDist (xIt 1) (feasibleSet Y g) = 0 :=
    Metric.infDist_zero_of_mem hx1_mem
  have hdiff_exact : rhsFour - lhs = -2625551 / 1225000000000 := by
    dsimp only [rhsFour, lhs, k]
    rw [show (1 : ℕ) + 1 = 2 by rfl, hproj_x1, hinf_x1, zero_pow two_ne_zero, mul_zero, add_zero,
      hB_eq]
    have hfeas_zero : ∑ i ∈ Finset.Icc 1 (Nseq 1),
        (max (g (ω 1 i) (feasIter Y g subgradSel d₀ β (v 1) (fun i ↦ ω 1 i) (i - 1))) 0) ^ 2 =
        0 := by dsimp only [Nseq]; simp [g]
    rw [hfeas_zero, mul_zero, sub_zero]
    rw [eucl2_inner, eucl2_inner, eucl2_norm_sq, eucl2_norm_sq, eucl2_norm_sq, eucl2_norm_sq,
      eucl2_norm_sq, eucl2_norm_sq]
    rw [hv1, hv2, hh1, hh2, hu2, hb1, hb2, hx1]
    simp only [PiLp.sub_apply, F, x, αseq, ζ]
    norm_num
  have hlem5 : lhs ≤ rhsFive :=
    lem_Popov2 hYcl hYconv d₀ (by norm_num) (by norm_num) hgcont hgconv hsel hbd hSne hdiam
      Fhat (by norm_num) (by norm_num) hmono hgrowth h0Y αseq Nseq ξ ω h0Y hxS (by norm_num)
      (by norm_num [αseq])
  refine ⟨hYcl, hYconv, by norm_num, by norm_num, hgcont, hgconv, hsel, hbd, hSne, hdiam,
    by norm_num, by norm_num, hmono, hgrowth, h0Y, h0Y, hh0S, hxS, by norm_num,
    by norm_num [αseq], hdiff_exact, by linarith, hlem5⟩

end PopovVarianceCoeff

section LogScheduleConvergence

private lemma one_half_lt_logScheduleParam_iff {q m : ℝ} (hq₁ : q < 1) (hm : 1 < m) :
    1 / 2 < Real.log (1 / (1 - q)) / (2 * Real.log m) ↔ 1 - m ^ (-1 : ℝ) < q := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hlog_m : 0 < Real.log m := Real.log_pos hm
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) hlog_m)]
  have hmul : (1 : ℝ) * (2 * Real.log m) < Real.log (1 / (1 - q)) * 2 ↔
      Real.log m < Real.log (1 / (1 - q)) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul, Real.log_lt_log_iff hm_pos (one_div_pos.mpr h1q_pos), lt_one_div hm_pos h1q_pos,
    one_div, ← Real.rpow_neg_one m]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Logarithmic sample-size schedule, Popov (`main.tex` lines 1381–1393, line 1392,
`arXiv:2509.12613v3`):**
In Section 6's remark on the logarithmic sample-size schedule `N_k = ⌈log_m (k + 1)⌉` (`1 < m`)
with `γ_k = α_k = αbar / √(k + 1)`, whenever `1 / 2 < a < 1` (equivalently
`1 - m ^ (-1 : ℝ) < q < 1 - m ^ (-2 : ℝ)`), the expected infeasibility term converges to `0` at
rate `O(T ^ (1 / 2 - a))`. -/
theorem erratum_log_schedule_infeas_converges_popov {H α Ξ Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M m : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 ≤ L) (hm : 1 < m) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j : ℕ, Measurable (ξ j))
    (hω_meas : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), Measurable (ω t i))
    (hω_indep : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)),
        Indep (mα.comap (ω t i))
          (feasFilt (popovFiltV m₀ ξ ω
            (fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)) (t - 1))
            (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hq_lb : 1 - m ^ (-1 : ℝ) < β * (2 - β) / (c * M_g ^ 2))
    (hq_ub : β * (2 - β) / (c * M_g ^ 2) < 1 - m ^ (-2 : ℝ))
    (hc_reg : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let a : ℝ := Real.log (1 / (1 - q)) / (2 * Real.log m)
    let xDim : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    (1 / 2 < a ∧ a < 1) ∧
      Filter.Tendsto (fun T : ℕ ↦
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun t ↦ xDim t s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P)
        Filter.atTop (nhds 0) := by
  intro Nseq αdim q a xDim
  have ha_gt : 1 / 2 < a := (one_half_lt_logScheduleParam_iff hq_lt hm).mpr hq_lb
  have ha_lt : a < 1 := (logScheduleParam_lt_one_iff hq_lt hm).mpr hq_ub
  refine ⟨⟨ha_gt, ha_lt⟩, ?_⟩
  let B : ℝ := boundedOpConst F L M D xref
  let C : ℝ := B * Real.sqrt D * (2 ^ (1 - a) / (1 - a))
  have hF_bd : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have h_nonneg : ∀ T : ℕ, 0 ≤ ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T αdim (fun t ↦ xDim t s))
      (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P := fun T ↦
    integral_nonneg fun s ↦
      infeasTerm_nonneg hSne F _ _ (infeasTerm_bddAbove_of_bounded hF_bd _ _)
  have h_ub : ∀ᶠ T : ℕ in Filter.atTop,
      ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun t ↦ xDim t s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P ≤
        C * (T : ℝ) ^ (1 / 2 - a) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hlog := popov_log_schedule_infeas (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hαbar hg_meas
      hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL hm hgrowth hxRef hT hm₀
      hx₀_meas hx₀_mem ξ ω (fun j _ ↦ hξ_meas j)
      (fun t ht ↦ hω_meas t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hω_indep t (Finset.mem_Icc.mp ht).1) hc_pos hq_lt
      (fun t ht ↦ hc_reg t (Finset.mem_Icc.mp ht).1)
    exact hlog.2.2.2.1 hq_ub
  have h_tendsto_rpow : Filter.Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ (1 / 2 - a))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(a - 1 / 2))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [show -(a - 1 / 2) = 1 / 2 - a by ring, mul_zero] using hpow.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_rpow
    (Filter.Eventually.of_forall h_nonneg) h_ub

/-- **Logarithmic sample-size schedule, Korpelevich (`main.tex` lines 1381–1393, line 1392,
`arXiv:2509.12613v3`):**
In Section 6's remark *"Similar rates also hold for the modified Korpelevich method"*, under
`N_k = ⌈log_m (k + 1)⌉` (`1 < m`) and `γ_k = α_k = αbar / √(k + 1)`, whenever `1 / 2 < a < 1`
(equivalently `1 - m ^ (-1 : ℝ) < q < 1 - m ^ (-2 : ℝ)`), the expected infeasibility term of
Algorithm 1 also converges to `0` at rate `O(T ^ (1 / 2 - a))`. -/
theorem erratum_log_schedule_infeas_converges_korpelevich {H α Ξ Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M m : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 < L) (hm : 1 < m) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ j : ℕ, Measurable (ξ₁ j)) (hξ₂_meas : ∀ j : ℕ, Measurable (ξ₂ j))
    (hω_meas : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), Measurable (ω t i))
    (hω_indep : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)),
        Indep (mα.comap (ω t i))
          (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω
            (fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)) (t - 1))
            (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hq_lb : 1 - m ^ (-1 : ℝ) < β * (2 - β) / (c * M_g ^ 2))
    (hq_ub : β * (2 - β) / (c * M_g ^ 2) < 1 - m ^ (-2 : ℝ))
    (hc_reg : ∀ t : ℕ, 1 ≤ t →
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let a : ℝ := Real.log (1 / (1 - q)) / (2 * Real.log m)
    let xDim : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    (1 / 2 < a ∧ a < 1) ∧
      Filter.Tendsto (fun T : ℕ ↦
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun t ↦ xDim t s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P)
        Filter.atTop (nhds 0) := by
  intro Nseq αdim q a xDim
  have ha_gt : 1 / 2 < a := (one_half_lt_logScheduleParam_iff hq_lt hm).mpr hq_lb
  have ha_lt : a < 1 := (logScheduleParam_lt_one_iff hq_lt hm).mpr hq_ub
  refine ⟨⟨ha_gt, ha_lt⟩, ?_⟩
  let B : ℝ := boundedOpConst F L M D xref
  let C : ℝ := B * Real.sqrt D * (2 ^ (1 - a) / (1 - a))
  have hF_bd : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL.le hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have h_nonneg : ∀ T : ℕ, 0 ≤ ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T αdim (fun t ↦ xDim t s))
      (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P := fun T ↦
    integral_nonneg fun s ↦
      infeasTerm_nonneg hSne F _ _ (infeasTerm_bddAbove_of_bounded hF_bd _ _)
  have h_ub : ∀ᶠ T : ℕ in Filter.atTop,
      ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun t ↦ xDim t s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P ≤
        C * (T : ℝ) ^ (1 / 2 - a) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hlog := korpelevich_log_schedule_infeas (P := P) hYcl hYconv d₀ hβ₀ hβ₂ (w₄ := 0)
      (by norm_num) hαbar hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas
      hL hm hgrowth hxRef hT hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω (fun j _ ↦ hξ₁_meas j)
      (fun j _ ↦ hξ₂_meas j) (fun t ht ↦ hω_meas t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hω_indep t (Finset.mem_Icc.mp ht).1) hc_pos hq_lt
      (fun t ht ↦ hc_reg t (Finset.mem_Icc.mp ht).1)
    exact hlog.2.2.1 hq_ub
  have h_tendsto_rpow : Filter.Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ (1 / 2 - a))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(a - 1 / 2))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [show -(a - 1 / 2) = 1 / 2 - a by ring, mul_zero] using hpow.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_rpow
    (Filter.Eventually.of_forall h_nonneg) h_ub

end LogScheduleConvergence

end

end Papers.arxiv_2509_12613
