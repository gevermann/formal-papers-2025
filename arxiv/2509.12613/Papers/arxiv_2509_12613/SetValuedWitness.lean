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

public import Papers.arxiv_2509_12613.SetValuedPopov
public import Papers.arxiv_2509_12613.ZeroSumGame

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance

/-!
# Set-Valued Joint Non-Vacuity Witness

Concrete strictly multi-valued joint non-vacuity witness for Section 7
(`\label{sec:multi_valued_F}`, `main.tex` lines 1405–1473) instantiating all standing hypotheses
and conclusions of `thm_Kor1_mv_decay_of_le`, `thm_Kor1_mv_const_of_le`, `thm_Kor2_mv_of_le`, and
all three regimes of `thm_Popov_mv`.

## Main definitions

- `mvBox1`, `mvLinearG`, `mvLinearSubgrad`: closed convex interval `[-1, 1]`, two-constraint linear
  family with feasible set `[-1, 0] ⊂ [-1, 1]`, and exact subgradient selector.
- `mvSubdiffAbs`, `mvAbsSel`, `mvAbsStochOp`: subdifferential `∂|x|` (strictly multi-valued at
  `0 ∈ [-1, 0]` with `{-1, 1} ⊆ ∂|0|`), measurable selection, and Gaussian `𝒩(0, 1 / 4)` oracle.

## Main results

- `setValued_joint_nonvacuity`: unconditional joint non-vacuity witness inhabiting all hypotheses
  and conclusions of `thm_Kor1_mv_decay_of_le`, `thm_Kor1_mv_const_of_le`, `thm_Kor2_mv_of_le`,
  and all three regimes of `thm_Popov_mv` on a strictly multi-valued operator with strict
  infeasibility (`1 ∈ Y \ S`).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), Section 7
(`\label{sec:multi_valued_F}`, lines 1405–1473).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2509_12613

noncomputable section

section SetValuedJointNonVacuity

/-- Closed convex base interval `Y = [-1, 1] ⊆ ℝ` for the multi-valued non-vacuity witness. -/
def mvBox1 : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Two-constraint linear family `g(false, x) = x`, `g(true, x) = 2x` on `ℝ`, yielding
`feasibleSet mvBox1 mvLinearG = [-1, 0] ⊂ [-1, 1]`. -/
def mvLinearG (a : Bool) (x : ℝ) : ℝ := if a then 2 * x else x

/-- Exact subgradient selector for `mvLinearG`. -/
def mvLinearSubgrad (a : Bool) (_x : ℝ) : ℝ := if a then 2 else 1

/-- Subdifferential of `|x|` on `ℝ`: `{1}` for `x > 0`, `{-1}` for `x < 0`, and `[-1, 1]` at
`x = 0` (strictly multi-valued at `0 ∈ [-1, 0]`). -/
def mvSubdiffAbs (x : ℝ) : Set ℝ :=
  if 0 < x then {1} else if x < 0 then {-1} else Set.Icc (-1 : ℝ) 1

/-- Measurable selection of `mvSubdiffAbs` taking value `0` at `x = 0`. -/
def mvAbsSel (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Unbiased stochastic oracle for `mvAbsSel` with Gaussian `𝒩(0, 1 / 4)` noise from coordinate `0`.
-/
def mvAbsStochOp (x : ℝ) (ξ : Fin 4 → ℝ) : ℝ := mvAbsSel x + ξ 0

private lemma mvLinearG_feasibleSet : feasibleSet mvBox1 mvLinearG = Set.Icc (-1 : ℝ) 0 := by
  ext x; rw [mem_feasibleSet_iff]; unfold mvBox1 mvLinearG
  constructor
  · rintro ⟨hg, h1, _⟩
    have h0 := hg false
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩; refine ⟨fun a ↦ by cases a <;> simp <;> linarith, h1, by linarith⟩

private lemma mvLinearG_subgrad_mem (a : Bool) (z : ℝ) (hz : 0 < max (mvLinearG a z) 0) :
    mvLinearSubgrad a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (mvLinearG a y) 0) z := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  have hgz : 0 < mvLinearG a z := (lt_max_iff.mp hz).resolve_right (lt_irrefl 0)
  rw [max_eq_left hgz.le, RCLike.inner_apply, conj_trivial]
  have hdiff : mvLinearG a y - mvLinearG a z = (y - z) * mvLinearSubgrad a z := by
    cases a <;> simp only [mvLinearG, mvLinearSubgrad, Bool.false_eq_true, ↓reduceIte] <;> ring
  linarith [le_max_left (mvLinearG a y) 0]

private lemma mvLinearG_hilbertSubdiff_bd (a : Bool) (z d : ℝ)
    (hd : d ∈ Optimization.hilbertSubdiff (mvLinearG a) z) : ‖d‖ ≤ 2 := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hd
  have h1 := hd (z + 1); have h2 := hd (z - 1)
  cases a
  · simp only [mvLinearG, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left,
      sub_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h1 h2
    rw [show d = 1 by linarith]; norm_num
  · simp only [mvLinearG, ↓reduceIte, add_sub_cancel_left, sub_sub_cancel_left,
      RCLike.inner_apply, conj_trivial] at h1 h2
    rw [show d = 2 by linarith]; norm_num

private lemma mvSubdiffAbs_monotone : IsSetValuedMonotoneOn mvBox1 mvSubdiffAbs := by
  rw [isSetValuedMonotoneOn_iff]
  intro x _ y _ fx hfx fy hfy
  rw [RCLike.inner_apply, conj_trivial]
  unfold mvSubdiffAbs at hfx hfy
  split_ifs at hfx hfy with hx1 hx2 hy1 hy2 hy1' hy2' hy1'' hy2''
  · simp only [mem_singleton_iff] at hfx hfy; subst hfx hfy; simp
  · simp only [mem_singleton_iff] at hfx hfy; subst hfx hfy; nlinarith
  · simp only [mem_singleton_iff] at hfx; subst hfx
    have hy0 : y = 0 := by linarith
    subst hy0; rw [mem_Icc] at hfy; nlinarith
  · simp only [mem_singleton_iff] at hfx hfy; subst hfx hfy; nlinarith
  · simp only [mem_singleton_iff] at hfx hfy; subst hfx hfy; simp
  · simp only [mem_singleton_iff] at hfx; subst hfx
    have hy0 : y = 0 := by linarith
    subst hy0; rw [mem_Icc] at hfy; nlinarith
  · simp only [mem_singleton_iff] at hfy; subst hfy
    have hx0 : x = 0 := by linarith
    subst hx0; rw [mem_Icc] at hfx; nlinarith
  · simp only [mem_singleton_iff] at hfy; subst hfy
    have hx0 : x = 0 := by linarith
    subst hx0; rw [mem_Icc] at hfx; nlinarith
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0; simp

private lemma mvSubdiffAbs_growth : IsSetValuedGrowthOn mvBox1 1 2 mvSubdiffAbs := by
  have hbd : ∀ {x fx : ℝ}, fx ∈ mvSubdiffAbs x → ‖fx‖ ≤ 1 := fun {x fx} hfx ↦ by
    unfold mvSubdiffAbs at hfx; split_ifs at hfx with h1 h2
    · simp only [mem_singleton_iff] at hfx; subst hfx; norm_num
    · simp only [mem_singleton_iff] at hfx; subst hfx; norm_num
    · rw [mem_Icc] at hfx; rw [Real.norm_eq_abs, abs_le]; exact hfx
  rw [isSetValuedGrowthOn_iff]
  intro x _ y _ fx hfx fy hfy
  linarith [norm_sub_le fx fy, hbd hfx, hbd hfy, norm_nonneg (x - y)]

private lemma mvAbsSel_mem (x : ℝ) : mvAbsSel x ∈ mvSubdiffAbs x := by
  unfold mvAbsSel mvSubdiffAbs; split_ifs <;> simp

private lemma measurable_mvAbsSel : Measurable mvAbsSel := by
  unfold mvAbsSel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma measurable_mvAbsStochOp : Measurable (Function.uncurry mvAbsStochOp) := by
  have heq : Function.uncurry mvAbsStochOp = fun p : ℝ × (Fin 4 → ℝ) ↦ mvAbsSel p.1 + p.2 0 := rfl
  rw [heq]; exact (measurable_mvAbsSel.comp measurable_fst).add
    ((measurable_pi_apply (0 : Fin 4)).comp measurable_snd)

private lemma mp_integral_comp_mv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (MeasureTheory.integral_map hf.measurable.aemeasurable hg).symm

private lemma mvSample_stochOp_moments {T : ℕ} {Nseq : ℕ → ℕ} (slot : Fin 2) {k : ℕ}
    (hk : k < T + 2) (x : ℝ) :
    let P := gameMeasure T Bool Nseq
    let ξ := gameXi (T := T) (α := Bool) (Nseq := Nseq) slot k
    Integrable (fun s ↦ mvAbsStochOp x (ξ s)) P ∧ ∫ s, mvAbsStochOp x (ξ s) ∂P = mvAbsSel x ∧
      Integrable (fun s ↦ ‖mvAbsStochOp x (ξ s) - mvAbsSel x‖ ^ 2) P ∧
      ∫ s, ‖mvAbsStochOp x (ξ s) - mvAbsSel x‖ ^ 2 ∂P = (1 / 2 : ℝ) ^ 2 := by
  intro P ξ
  let μg : Measure ℝ := ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)
  let μξ : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ μg)
  have hmp_xi : MeasurePreserving ξ P μξ := measurePreserving_site_xi slot hk
  have hmp0 : MeasurePreserving (fun s ↦ ξ s 0) P μg :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ μg) (0 : Fin 4)).comp hmp_xi
  have hid_int : Integrable (fun t : ℝ ↦ t) μg :=
    memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
  have hid_sq_int : Integrable (fun t : ℝ ↦ t ^ 2) μg :=
    (ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := (1 / 4 : ℝ≥0))).integrable_sq
  have hid_mean : ∫ t : ℝ, t ∂μg = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hid_var : ∫ t : ℝ, t ^ 2 ∂μg = (1 / 2 : ℝ) ^ 2 := by
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0))
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
    have hv' : ∫ t : ℝ, t ^ 2 ∂μg = 1 / 4 := by
      simpa [μg, hid_mean] using hv
    linarith
  have h0_int : Integrable (fun s ↦ ξ s 0) P := hmp0.integrable_comp_of_integrable hid_int
  have h0_mean : ∫ s, ξ s 0 ∂P = 0 :=
    (mp_integral_comp_mv hmp0 (g := fun t : ℝ ↦ t) (by fun_prop)).trans hid_mean
  have hsq_eq : (fun s ↦ ‖mvAbsStochOp x (ξ s) - mvAbsSel x‖ ^ 2) = fun s ↦ (ξ s 0) ^ 2 := by
    ext s; simp [mvAbsStochOp, Real.norm_eq_abs, sq_abs]
  refine ⟨(integrable_const (mvAbsSel x)).add h0_int, ?_, ?_, ?_⟩
  · change ∫ s, (mvAbsSel x + ξ s 0) ∂P = mvAbsSel x
    rw [integral_add (integrable_const _) h0_int, integral_const, h0_mean]; simp
  · rw [hsq_eq]; exact hmp0.integrable_comp_of_integrable hid_sq_int
  · rw [hsq_eq]
    exact (mp_integral_comp_mv hmp0 (g := fun t : ℝ ↦ t ^ 2) (by fun_prop)).trans hid_var

private lemma mvSample_hc_reg {T : ℕ} {Nseq : ℕ → ℕ} {t i : ℕ} (ht : t < T + 1) (hi1 : 1 ≤ i)
    (hiN : i ≤ Nseq t) {x : ℝ} (hx : x ∈ mvBox1) :
    Metric.infDist x (feasibleSet mvBox1 mvLinearG) ^ 2 ≤
      1 * ∫ s, (max (mvLinearG (gameOmega (T := T) (α := Bool) (Nseq := Nseq) t i s) x) 0) ^ 2
        ∂(gameMeasure T Bool Nseq) := by
  have hmp : MeasurePreserving (gameOmega (T := T) (α := Bool) (Nseq := Nseq) t i)
      (gameMeasure T Bool Nseq) ((Fintype.card Bool : ℝ≥0∞)⁻¹ • Measure.count) :=
    measurePreserving_site_omega ht hi1 hiN
  have hint : ∫ s, (max (mvLinearG (gameOmega (T := T) (α := Bool) (Nseq := Nseq) t i s) x) 0) ^ 2
        ∂(gameMeasure T Bool Nseq) =
      ((max (mvLinearG false x) 0) ^ 2 + (max (mvLinearG true x) 0) ^ 2) / 2 := by
    rw [mp_integral_comp_mv hmp (g := fun a : Bool ↦ (max (mvLinearG a x) 0) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable, integral_smul_measure,
      MeasureTheory.integral_count]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  rw [one_mul, hint, mvLinearG_feasibleSet]
  by_cases hx0 : x ≤ 0
  · have hxS : x ∈ Set.Icc (-1 : ℝ) 0 := ⟨(mem_Icc.mp hx).1, hx0⟩
    rw [Metric.infDist_zero_of_mem hxS, zero_pow two_ne_zero]; positivity
  · push Not at hx0
    have h0S : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    have hdist_le : Metric.infDist x (Set.Icc (-1 : ℝ) 0) ≤ x :=
      (Metric.infDist_le_dist_of_mem h0S).trans_eq
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0])
    have hsq : Metric.infDist x (Set.Icc (-1 : ℝ) 0) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    have hval : ((max (mvLinearG false x) 0) ^ 2 + (max (mvLinearG true x) 0) ^ 2) / 2 =
        (5 / 2 : ℝ) * x ^ 2 := by
      simp only [mvLinearG, Bool.false_eq_true, ↓reduceIte]
      rw [max_eq_left hx0.le, max_eq_left (by linarith : 0 ≤ 2 * x)]; ring
    rw [hval]; nlinarith

/-- **Joint Non-Vacuity Theorem (Section 7 Set-Valued Extension):**
On `H = ℝ`, closed convex box `Y = [-1, 1]` (`D = 4`), linear constraint family `mvLinearG` with
feasible set `S = [-1, 0] ⊂ Y` (`M_g = 2`, `c = 1`, `β = 1`, `q = 1 / 4`), strictly multi-valued
monotone subdifferential operator `F(x) = ∂|x|` (`mvSubdiffAbs`, `L = 1`, `M = 2`), measurable
selection `mvAbsSel`, Gaussian stochastic oracle `mvAbsStochOp` (`σ = 1 / 2`), `w₄ = 1 / 2`,
`αbar = 1 / 2`, horizon `T ≥ 2`, and any schedule `Nseq t ≥ 1`:
1. `F` is strictly multi-valued on `S` (`∃ x ∈ S, ∃ f₁ ∈ F x, ∃ f₂ ∈ F x, f₁ ≠ f₂`),
2. infeasibility is nontrivial (`∃ y ∈ Y, y ∉ S`, witnessed by `1 ∈ [-1, 1] \ [-1, 0]`),
3. all Section 7 standing assumptions hold simultaneously, and
4. `thm_Kor1_mv_decay_of_le`, `thm_Kor1_mv_const_of_le`, `thm_Kor2_mv_of_le`, and all three
   regimes of `thm_Popov_mv` hold simultaneously on
   `(GameSampleSpace T Bool Nseq, gameMeasure T Bool Nseq)`. -/
theorem setValued_joint_nonvacuity {T : ℕ} (hT : 2 ≤ T) (Nseq : ℕ → ℕ)
    (hN : ∀ t, 1 ≤ Nseq t) :
    let P := gameMeasure T Bool Nseq
    let S := feasibleSet mvBox1 mvLinearG
    let F := mvSubdiffAbs
    let Fhat := mvAbsStochOp
    let ξ₁ := gameXi (T := T) (α := Bool) (Nseq := Nseq) 0
    let ξ₂ := gameXi (T := T) (α := Bool) (Nseq := Nseq) 1
    let ω := gameOmega (T := T) (α := Bool) (Nseq := Nseq)
    let x₀ : GameSampleSpace T Bool Nseq → ℝ := fun _ ↦ 0
    let c : ℝ := 1
    let M_g : ℝ := 2
    let q : ℝ := (1 : ℝ) * (2 - 1) / (c * M_g ^ 2)
    let w₄ : ℝ := 1 / 2
    let αbar : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let B_mv : ℝ := boundedSetValuedOpConst 1 2 4 (0 : ℝ)
    let αkorDim : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * 1))
    let αkorConst : ℕ → ℝ :=
      fun _ ↦ min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * 1))
    let γkorInv : ℕ → ℝ := fun k ↦ (αkorDim k)⁻¹
    let xKorDim : ℕ → GameSampleSpace T Bool Nseq → ℝ := fun k s ↦
      korpelevichX mvBox1 mvLinearG mvLinearSubgrad 1 1 Fhat αkorDim Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xKorConst : ℕ → GameSampleSpace T Bool Nseq → ℝ := fun k s ↦
      korpelevichX mvBox1 mvLinearG mvLinearSubgrad 1 1 Fhat αkorConst Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let αpopDim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αpopConst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γpopInv : ℕ → ℝ := fun k ↦ (αpopDim k)⁻¹
    let xPopDim : ℕ → GameSampleSpace T Bool Nseq → ℝ := fun k s ↦
      popovX mvBox1 mvLinearG mvLinearSubgrad 1 1 Fhat αpopDim Nseq
        (fun j ↦ ξ₁ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xPopConst : ℕ → GameSampleSpace T Bool Nseq → ℝ := fun k s ↦
      popovX mvBox1 mvLinearG mvLinearSubgrad 1 1 Fhat αpopConst Nseq
        (fun j ↦ ξ₁ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let Kkor : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * (2 : ℝ) ^ 2 + 13 * σ ^ 2
    let Kpop : ℝ := ((1 - q) / q + 3) * B_mv ^ 2 + 8 * σ ^ 2
    (∃ x ∈ S, ∃ f₁ ∈ F x, ∃ f₂ ∈ F x, f₁ ≠ f₂) ∧
    (∃ y ∈ mvBox1, y ∉ S) ∧
    (IsSetValuedMonotoneOn mvBox1 F ∧ IsSetValuedGrowthOn mvBox1 1 2 F) ∧
    (∫ s, modDualGapMV S F (weightedAvg T αkorDim (fun k ↦ xKorDim k s)) ∂P ≤
      Real.sqrt 2 * 4 / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) * Kkor * Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        B_mv * ∫ s, ‖weightedAvg T αkorDim (fun k ↦ xKorDim k s) -
          projectedWeightedAvg S T αkorDim (fun k ↦ xKorDim k s)‖ ∂P) ∧
    (∫ s, modDualGapMV S F (weightedAvg T αkorConst (fun k ↦ xKorConst k s)) ∂P ≤
      4 / (αbar * Real.sqrt T) + αbar * Kkor / Real.sqrt T +
        B_mv * ∫ s, ‖weightedAvg T αkorConst (fun k ↦ xKorConst k s) -
          projectedWeightedAvg S T αkorConst (fun k ↦ xKorConst k s)‖ ∂P) ∧
    (∫ s, modDualGapMV S F (weightedAvg T γkorInv (fun k ↦ xKorDim k s)) ∂P ≤
      (3 * 4 / αbar + αbar * Kkor) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        B_mv * ∫ s, ‖weightedAvg T γkorInv (fun k ↦ xKorDim k s) -
          projectedWeightedAvg S T γkorInv (fun k ↦ xKorDim k s)‖ ∂P) ∧
    (∫ s, modDualGapMV S F (weightedAvg T αpopDim (fun k ↦ xPopDim k s)) ∂P ≤
      (Real.sqrt 2 * 4 / αbar + (αbar / Real.sqrt 2) * Kpop * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        B_mv * ∫ s, ‖weightedAvg T αpopDim (fun k ↦ xPopDim k s) -
          projectedWeightedAvg S T αpopDim (fun k ↦ xPopDim k s)‖ ∂P) ∧
    (∫ s, modDualGapMV S F ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xPopConst k s) ∂P ≤
      (4 / αbar + αbar * Kpop) / Real.sqrt T +
        B_mv * ∫ s, ‖(T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xPopConst k s -
          projectedWeightedAvg S T (fun _ ↦ (1 : ℝ)) (fun k ↦ xPopConst k s)‖ ∂P) ∧
    (∫ s, modDualGapMV S F (weightedAvg T γpopInv (fun k ↦ xPopDim k s)) ∂P ≤
      (3 * 4 / αbar + αbar * Kpop) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        B_mv * ∫ s, ‖weightedAvg T γpopInv (fun k ↦ xPopDim k s) -
          projectedWeightedAvg S T γpopInv (fun k ↦ xPopDim k s)‖ ∂P) := by
  intro P S F Fhat ξ₁ ξ₂ ω x₀ c M_g q w₄ αbar σ B_mv αkorDim αkorConst γkorInv xKorDim
    xKorConst αpopDim αpopConst γpopInv xPopDim xPopConst Kkor Kpop
  have hT1 : 1 ≤ T := by omega
  have hYcl : IsClosed mvBox1 := isClosed_Icc
  have hYconv : Convex ℝ mvBox1 := convex_Icc (-1 : ℝ) 1
  have h0S : (0 : ℝ) ∈ S := by rw [show S = Set.Icc (-1 : ℝ) 0 from mvLinearG_feasibleSet]; norm_num
  have h0Y : (0 : ℝ) ∈ mvBox1 := ⟨by norm_num, by norm_num⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hdiam : ∀ u ∈ mvBox1, ∀ v ∈ mvBox1, ‖u - v‖ ^ 2 ≤ 4 := fun u hu v hv ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    have ⟨h1, h2⟩ := hu; have ⟨h3, h4⟩ := hv; nlinarith
  have hg_cont : ∀ a, Continuous (mvLinearG a) := fun a ↦ by
    change Continuous (fun x : ℝ ↦ if a then 2 * x else x)
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hg_meas : Measurable (Function.uncurry mvLinearG) := by
    change Measurable (fun p : Bool × ℝ ↦ if p.1 then 2 * p.2 else p.2)
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_const.mul measurable_snd) measurable_snd
  have hsel_meas : Measurable (Function.uncurry mvLinearSubgrad) := by
    change Measurable (fun p : Bool × ℝ ↦ if p.1 then (2 : ℝ) else 1)
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      measurable_const measurable_const
  have hg_conv : ∀ a, ConvexOn ℝ Set.univ (mvLinearG a) := fun a ↦ by
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ _ _ _ ↦ ?_⟩
    cases a <;> simp only [mvLinearG, Bool.false_eq_true, ↓reduceIte, smul_eq_mul] <;> linarith
  have hsel : ∀ a, ∀ z ∈ mvBox1, 0 < max (mvLinearG a z) 0 →
      mvLinearSubgrad a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (mvLinearG a y) 0) z :=
    fun a z _ hz ↦ mvLinearG_subgrad_mem a z hz
  have hbd : ∀ a, ∀ z ∈ mvBox1, ∀ d ∈ Optimization.hilbertSubdiff (mvLinearG a) z, ‖d‖ ≤ M_g :=
    fun a z _ d hd ↦ mvLinearG_hilbertSubdiff_bd a z d hd
  have hq_lt : (1 : ℝ) * (2 - 1) / (c * M_g ^ 2) < 1 := by dsimp [c, M_g]; norm_num
  have hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ mvBox1,
      Metric.infDist x S ^ 2 ≤ c * ∫ s, (max (mvLinearG (ω t i s) x) 0) ^ 2 ∂P :=
    fun t ht i hi x hx ↦ mvSample_hc_reg
      (by have := (Finset.mem_Icc.mp ht).2; omega) (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2 hx
  have hkor_ind := game_korFilt_indep (T := T) (α := Bool) (Nseq := Nseq)
  have hpop_ind := game_popovFilt_indep (T := T) (α := Bool) (Nseq := Nseq)
  have hxi_m := fun (slot : Fin 2) k (_ : k ∈ Finset.Icc 1 (T + 1)) ↦
    measurable_gameXi (T := T) (α := Bool) (Nseq := Nseq) slot k
  have hω_m := fun t (_ : t ∈ Finset.Icc 1 T) i (_ : i ∈ Finset.Icc 1 (Nseq t)) ↦
    measurable_gameOmega (T := T) (α := Bool) (Nseq := Nseq) t i
  have hmom := fun (slot : Fin 2) k (hk : k ∈ Finset.Icc 1 (T + 1)) x (_ : x ∈ mvBox1) ↦
    mvSample_stochOp_moments (T := T) (Nseq := Nseq) (k := k) slot
      (by have := (Finset.mem_Icc.mp hk).2; omega) x
  have hα_decay_le : αbar ≤ Real.sqrt (1 - w₄) / 1 := by
    dsimp [αbar, w₄]; rw [div_one]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hα_const_le : αbar / Real.sqrt T ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * 1) := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : αbar / Real.sqrt T ≤ αbar / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by dsimp [αbar]; norm_num) h2
        (Real.sqrt_le_sqrt (by exact_mod_cast hT))
    refine h1.trans ?_; dsimp [αbar, w₄]; rw [mul_one]
    exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num)) h2.le
  have hkor1_d := thm_Kor1_mv_decay_of_le (P := P) hYcl hYconv (1 : ℝ) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < w₄) (by norm_num : w₄ < 1) hg_meas
    hsel_meas hg_cont hg_conv hsel (by norm_num : (0 : ℝ) < M_g) hbd hSne hdiam
    (fun z _ ↦ mvAbsSel_mem z) measurable_mvAbsSel measurable_mvAbsStochOp
    (by norm_num : (0 : ℝ) < 1) mvSubdiffAbs_monotone mvSubdiffAbs_growth h0Y (mvAbsSel_mem 0) h0S
    Nseq (fun k _ ↦ hN k) bot_le measurable_const (fun _ ↦ h0Y) ξ₁ ξ₂ ω (hxi_m 0) (hxi_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 (by norm_num : (0 : ℝ) < c) hq_lt hc_reg
    (fun k hk x hx ↦ (hmom 1 k hk x hx).1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.1)
    (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.2.le)
    (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.2.le)
    (by norm_num : (0 : ℝ) < αbar) hT1 hα_decay_le
  have hkor1_c := thm_Kor1_mv_const_of_le (P := P) hYcl hYconv (1 : ℝ) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < w₄) (by norm_num : w₄ < 1) hg_meas
    hsel_meas hg_cont hg_conv hsel (by norm_num : (0 : ℝ) < M_g) hbd hSne hdiam
    (fun z _ ↦ mvAbsSel_mem z) measurable_mvAbsSel measurable_mvAbsStochOp
    (by norm_num : (0 : ℝ) < 1) mvSubdiffAbs_monotone mvSubdiffAbs_growth h0Y (mvAbsSel_mem 0) h0S
    Nseq (fun k _ ↦ hN k) bot_le measurable_const (fun _ ↦ h0Y) ξ₁ ξ₂ ω (hxi_m 0) (hxi_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 (by norm_num : (0 : ℝ) < c) hq_lt hc_reg
    (fun k hk x hx ↦ (hmom 1 k hk x hx).1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.1)
    (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.2.le)
    (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.2.le)
    (by norm_num : (0 : ℝ) < αbar) hT1 hα_const_le
  have hkor2 := thm_Kor2_mv_of_le (P := P) hYcl hYconv (1 : ℝ) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < w₄) (by norm_num : w₄ < 1) hg_meas
    hsel_meas hg_cont hg_conv hsel (by norm_num : (0 : ℝ) < M_g) hbd hSne hdiam
    (fun z _ ↦ mvAbsSel_mem z) measurable_mvAbsSel measurable_mvAbsStochOp
    (by norm_num : (0 : ℝ) < 1) mvSubdiffAbs_monotone mvSubdiffAbs_growth h0Y (mvAbsSel_mem 0) h0S
    Nseq (fun k _ ↦ hN k) bot_le measurable_const (fun _ ↦ h0Y) ξ₁ ξ₂ ω (hxi_m 0) (hxi_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 (by norm_num : (0 : ℝ) < c) hq_lt hc_reg
    (fun k hk x hx ↦ (hmom 1 k hk x hx).1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.1)
    (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.2.le)
    (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.1) (fun k hk x hx ↦ (hmom 1 k hk x hx).2.2.2.le)
    (by norm_num : (0 : ℝ) < αbar) hT hα_decay_le
  have hpop := thm_Popov_mv (P := P) hYcl hYconv (1 : ℝ) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) hg_meas hsel_meas hg_cont hg_conv hsel (by norm_num : (0 : ℝ) < M_g)
    hbd hSne hdiam (fun z _ ↦ mvAbsSel_mem z) measurable_mvAbsSel measurable_mvAbsStochOp
    (by norm_num : (0 : ℝ) ≤ 1) mvSubdiffAbs_monotone mvSubdiffAbs_growth h0Y (mvAbsSel_mem 0) h0S
    hT1 Nseq (fun k _ ↦ hN k) bot_le measurable_const (fun _ ↦ h0Y) ξ₁ ω
    (fun j _ ↦ measurable_gameXi (T := T) (α := Bool) (Nseq := Nseq) 0 j) hω_m hpop_ind.1
    hpop_ind.2 (by norm_num : (0 : ℝ) < c) hq_lt hc_reg (fun k hk x hx ↦ (hmom 0 k hk x hx).1)
    (fun k hk x hx ↦ (hmom 0 k hk x hx).2.1) (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.1)
    (fun k hk x hx ↦ (hmom 0 k hk x hx).2.2.2.le) (by norm_num : (0 : ℝ) < αbar)
  have hmv_strict : ∃ x ∈ S, ∃ f₁ ∈ F x, ∃ f₂ ∈ F x, f₁ ≠ f₂ := by
    refine ⟨0, h0S, -1, ?_, 1, ?_, by norm_num⟩ <;> simp [F, mvSubdiffAbs]
  have hinfeas_strict : ∃ y ∈ mvBox1, y ∉ S := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [show S = Set.Icc (-1 : ℝ) 0 from mvLinearG_feasibleSet]; norm_num
  have hsel0 : mvAbsSel 0 = 0 := by simp [mvAbsSel]
  rw [hsel0] at hkor1_d hkor1_c hkor2 hpop
  exact ⟨hmv_strict, hinfeas_strict, ⟨mvSubdiffAbs_monotone, mvSubdiffAbs_growth⟩,
    hkor1_d, hkor1_c, hkor2, hpop.1, hpop.2.1, hpop.2.2 hT⟩

end SetValuedJointNonVacuity

end

end Papers.arxiv_2509_12613
