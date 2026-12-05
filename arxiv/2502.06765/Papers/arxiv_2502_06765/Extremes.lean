module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2502_06765.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Low-Complexity and High-Complexity Regimes

Formalization of Section 3 (`sec:extremes`), Appendix A.2 (`sec:proof_thm:high_complexity`), and
Footnote 4 of `main.tex` and `supp.tex`:

- **Low-complexity regime (`sec:extremes`)**: `lintegral_empiricalClassRisk_le`,
  `ermLowerBound`, `dfLowerBound_ermLowerBound`,
  `ae_pos_ermLowerBound_of_posInterpolationCapacity_lt`, and the constant-classifier witness
  showing `N(F, P) = 1 < N_+(F, P) = ∞` (Footnote 4).
- **High-complexity regime (`sec:extremes`, `app:additional_proofs`)**: deterministic and
  randomized sample--resample hardness `prob_gt_empiricalClassRisk_le` and
  `rand_prob_gt_empiricalClassRisk_le`, plus
  `prob_pos_le_of_interpolationCapacity` and `rand_prob_pos_le_of_interpolationCapacity`.

## Main declarations

- `Papers.arxiv_2502_06765.lintegral_empiricalClassRisk_le`
- `Papers.arxiv_2502_06765.ermLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_ermLowerBound`
- `Papers.arxiv_2502_06765.ae_pos_ermLowerBound_of_posInterpolationCapacity_lt`
- `Papers.arxiv_2502_06765.zeroOneLoss`,
  `Papers.arxiv_2502_06765.constClassifierClass`
- `Papers.arxiv_2502_06765.interpolationCapacity_constClassifierClass_eq_one`,
  `Papers.arxiv_2502_06765.posInterpolationCapacity_constClassifierClass_eq_top`,
  `Papers.arxiv_2502_06765.exists_constantClassifier_capacity_gap_witness`
- `Papers.arxiv_2502_06765.prob_gt_empiricalClassRisk_le`
- `Papers.arxiv_2502_06765.rand_prob_gt_empiricalClassRisk_le`
- `Papers.arxiv_2502_06765.prob_pos_le_of_interpolationCapacity`
- `Papers.arxiv_2502_06765.rand_prob_pos_le_of_interpolationCapacity`

## Source correspondence

Formalizes `main.tex` (lines 184, 229, 279–355) and
`supp.tex` (lines 119–129).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06765

/-! ### 1. Low-Complexity Regime
(`thm:low_complexity`, `cor:low_complexity_interpolation_capacity`) -/

section LowComplexity

variable {M Z : Type*} [MeasurableSpace Z]

/-- Expected empirical model class risk under `P^n` is at most the population model class risk
whenever `0 < n` and every model in `F` has measurable loss. -/
theorem lintegral_empiricalClassRisk_le {n : ℕ} (hn : 0 < n) (F : Set M)
    (P : ProbabilityMeasure Z) {loss : M → Z → ℝ} (hloss : ∀ f ∈ F, Measurable (loss f)) :
    ∫⁻ D : Fin n → Z, empiricalClassRisk F loss D
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) ≤
      modelClassRisk F P loss := by
  refine le_modelClassRisk_iff.mpr fun f hf ↦ ?_
  calc
    ∫⁻ D : Fin n → Z, empiricalClassRisk F loss D
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z))
        ≤ ∫⁻ D : Fin n → Z, empiricalRisk loss D f
            ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) :=
          lintegral_mono fun D ↦ empiricalClassRisk_le hf
    _ = modelRisk P loss f := lintegral_empiricalRisk hn P (hloss f hf)

/-- The ERM lower bound `ENNReal.ofReal α * empiricalClassRisk F loss D`. -/
def ermLowerBound {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (D : Fin n → Z) : ℝ≥0∞ :=
  ENNReal.ofReal α * empiricalClassRisk F loss D

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `ermLowerBound`. -/
theorem ermLowerBound_def {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (D : Fin n → Z) :
    ermLowerBound F loss α D = ENNReal.ofReal α * empiricalClassRisk F loss D := rfl

/-- **Low-complexity ERM lower bound**: for any `0 < α`, `1 ≤ n`, model class `F` with
measurable losses, and measurable `empiricalClassRisk F loss`, `ermLowerBound F loss α` is a
valid distribution-free `1 - α` lower bound on `modelClassRisk F P loss`. -/
theorem dfLowerBound_ermLowerBound (F : Set M) (loss : M → Z → ℝ) {α : ℝ} (hα0 : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) (hloss : ∀ f ∈ F, Measurable (loss f))
    (hmeas : Measurable (empiricalClassRisk (n := n) F loss)) :
    DFLowerBound F loss α n (ermLowerBound F loss α) := by
  refine ⟨hmeas.const_mul _, fun P ↦ ?_⟩
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hL_meas : Measurable (ermLowerBound (n := n) F loss α) := hmeas.const_mul _
  have hgt_le : μ {D | modelClassRisk F P loss < ermLowerBound F loss α D} ≤ ENNReal.ofReal α := by
    rcases eq_or_ne (modelClassRisk F P loss) 0 with h0 | hpos
    · have hint0 : ∫⁻ D, empiricalClassRisk F loss D ∂μ = 0 :=
        le_antisymm ((lintegral_empiricalClassRisk_le hn F P hloss).trans h0.le) bot_le
      have hae0 : ∀ᵐ D ∂μ, empiricalClassRisk F loss D = 0 :=
        (lintegral_eq_zero_iff hmeas).mp hint0
      have hae_not : ∀ᵐ D ∂μ, ¬ modelClassRisk F P loss < ermLowerBound F loss α D := by
        filter_upwards [hae0] with D hD
        simp [ermLowerBound_def, hD, h0]
      have hnull : μ {D | modelClassRisk F P loss < ermLowerBound F loss α D} = 0 := by
        simpa [not_not] using ae_iff.mp hae_not
      rw [hnull]
      exact bot_le
    · rcases eq_or_ne (modelClassRisk F P loss) ⊤ with htop | hne_top
      · have hemp : {D : Fin n → Z | modelClassRisk F P loss < ermLowerBound F loss α D} = ∅ := by
          ext D
          simp [htop]
        rw [hemp, measure_empty]
        exact bot_le
      · have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hmeas.aemeasurable
          (modelClassRisk F P loss / ENNReal.ofReal α)
        have hsub : {D : Fin n → Z | modelClassRisk F P loss < ermLowerBound F loss α D} ⊆
            {D : Fin n → Z |
              modelClassRisk F P loss / ENNReal.ofReal α ≤ empiricalClassRisk F loss D} := by
          intro D hD
          simp only [Set.mem_ofPred_eq, ermLowerBound_def] at hD ⊢
          rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hα0).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
          rw [mul_comm]
          exact hD.le
        have hmul_le :
            (modelClassRisk F P loss / ENNReal.ofReal α) *
              μ {D | modelClassRisk F P loss < ermLowerBound F loss α D} ≤
              modelClassRisk F P loss := by
          calc
            (modelClassRisk F P loss / ENNReal.ofReal α) *
                μ {D | modelClassRisk F P loss < ermLowerBound F loss α D}
                ≤ (modelClassRisk F P loss / ENNReal.ofReal α) *
                    μ {D | modelClassRisk F P loss / ENNReal.ofReal α ≤
                      empiricalClassRisk F loss D} := by
                  gcongr
            _ ≤ ∫⁻ D, empiricalClassRisk F loss D ∂μ := hmarkov
            _ ≤ modelClassRisk F P loss := lintegral_empiricalClassRisk_le hn F P hloss
        have hdiv_pos : modelClassRisk F P loss / ENNReal.ofReal α ≠ 0 := by
          rw [ENNReal.div_eq_inv_mul]
          exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hpos
        have hdiv_top : modelClassRisk F P loss / ENNReal.ofReal α ≠ ⊤ :=
          ENNReal.div_ne_top hne_top (ENNReal.ofReal_pos.mpr hα0).ne'
        rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hdiv_pos) (Or.inl hdiv_top)] at hmul_le
        have hsimp : modelClassRisk F P loss / (modelClassRisk F P loss / ENNReal.ofReal α) =
            ENNReal.ofReal α := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv
            (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)) (Or.inr hpos),
            inv_inv, mul_assoc, ENNReal.inv_mul_cancel hpos hne_top, mul_one]
        rwa [hsimp] at hmul_le
  have hcompl : {D : Fin n → Z | ermLowerBound F loss α D ≤ modelClassRisk F P loss} =
      {D : Fin n → Z | modelClassRisk F P loss < ermLowerBound F loss α D}ᶜ := by
    ext D; simp [not_lt]
  have hmeas_lt :
      MeasurableSet {D : Fin n → Z | modelClassRisk F P loss < ermLowerBound F loss α D} :=
    hL_meas measurableSet_Ioi
  rw [hcompl, prob_compl_eq_one_sub hmeas_lt]
  have hsub : 1 - ENNReal.ofReal α ≤
      1 - μ {D | modelClassRisk F P loss < ermLowerBound F loss α D} :=
    tsub_le_tsub_left hgt_le 1
  have h1α : ENNReal.ofReal (1 - α) = 1 - ENNReal.ofReal α := by
    rw [ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]
  exact h1α ▸ hsub

/-- **Low-complexity positive detection**: whenever `0 < α` and
`posInterpolationCapacity F P loss < n`, the ERM lower bound `ermLowerBound F loss α` is strictly
positive `P^n`-almost surely. -/
theorem ae_pos_ermLowerBound_of_posInterpolationCapacity_lt {n : ℕ} {F : Set M}
    {P : ProbabilityMeasure Z} {loss : M → Z → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hlt : posInterpolationCapacity F P loss < n) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)),
      0 < ermLowerBound F loss α D := by
  filter_upwards [not_pos_interpolates_of_posInterpolationCapacity_lt hlt] with D hD
  rw [ermLowerBound_def]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hα0).ne' hD.ne'

end LowComplexity

section ConstantClassifierCapacityGap

/-- Binary zero-one classification loss `ℓ(f, (x, y)) = 1_{f(x) ≠ y}`. -/
def zeroOneLoss {X : Type*} (f : X → Bool) (z : X × Bool) : ℝ :=
  if f z.1 = z.2 then 0 else 1

/-- Definitional unfolding of `zeroOneLoss`. -/
theorem zeroOneLoss_def {X : Type*} (f : X → Bool) (z : X × Bool) :
    zeroOneLoss f z = if f z.1 = z.2 then 0 else 1 := rfl

@[simp]
theorem zeroOneLoss_apply {X : Type*} (f : X → Bool) (x : X) (y : Bool) :
    zeroOneLoss f (x, y) = if f x = y then 0 else 1 := rfl

/-- Model class of all constant binary classifiers `X → Bool`. -/
def constClassifierClass (X : Type*) : Set (X → Bool) :=
  {f | ∃ c : Bool, f = fun _ ↦ c}

/-- Definitional unfolding of `constClassifierClass`. -/
theorem constClassifierClass_def (X : Type*) :
    constClassifierClass X = {f | ∃ c : Bool, f = fun _ ↦ c} := rfl

@[simp]
theorem mem_constClassifierClass_iff {X : Type*} {f : X → Bool} :
    f ∈ constClassifierClass X ↔ ∃ c : Bool, f = fun _ ↦ c := Iff.rfl

/-- Almost-sure interpolation capacity of constant binary classifiers under zero-one loss equals
`1` for every probability distribution `P` on `X × Bool` assigning positive probability to both
labels `true` and `false`. -/
theorem interpolationCapacity_constClassifierClass_eq_one {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × Bool))
    (htrue : 0 < (P : Measure (X × Bool)) {z | z.2 = true})
    (hfalse : 0 < (P : Measure (X × Bool)) {z | z.2 = false}) :
    interpolationCapacity (constClassifierClass X) P zeroOneLoss = 1 := by
  classical
  have hR_one : ∀ᵐ D ∂(Measure.pi fun _ : Fin 1 ↦ (P : Measure (X × Bool))),
      empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0 := by
    refine Filter.Eventually.of_forall fun D ↦ le_antisymm ?_ bot_le
    have hmem : (fun _ : X ↦ (D 0).2) ∈ constClassifierClass X := ⟨(D 0).2, rfl⟩
    refine (empiricalClassRisk_le hmem).trans ?_
    simp [empiricalRisk_def, zeroOneLoss_def]
  have hN_ge : (1 : ℕ∞) ≤ interpolationCapacity (constClassifierClass X) P zeroOneLoss := by
    rw [interpolationCapacity_def]
    exact le_trans (le_iSup (fun _ : ∀ᵐ D ∂(Measure.pi fun _ : Fin 1 ↦ (P : Measure _)),
        empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0 ↦ (1 : ℕ∞)) hR_one)
      (le_iSup (fun k : ℕ ↦
        ⨆ (_ : ∀ᵐ D ∂(Measure.pi fun _ : Fin k ↦ (P : Measure _)),
          empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0), (k : ℕ∞)) 1)
  have hN_lt_two : interpolationCapacity (constClassifierClass X) P zeroOneLoss < 2 := by
    by_contra hge
    rw [not_lt] at hge
    have h2 := ae_interpolates_of_le_interpolationCapacity (by norm_num : 1 ≤ 2) hge
    let μ2 : Measure (Fin 2 → X × Bool) := Measure.pi fun _ : Fin 2 ↦ (P : Measure (X × Bool))
    let A : Set (Fin 2 → X × Bool) := {D | (D 0).2 = true ∧ (D 1).2 = false}
    let B : Fin 2 → Set (X × Bool) :=
      ![{z : X × Bool | z.2 = true}, {z : X × Bool | z.2 = false}]
    have hA_eq : A = Set.univ.pi B := by
      ext D
      simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
        B, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hA_pos : 0 < μ2 A := by
      rw [hA_eq, Measure.pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_pos htrue.ne' hfalse.ne'
    have hA_nonempty :
        (A ∩ {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : A ⊆ {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0}ᶜ := by
        intro D hDA hD0
        have hmem :
            D ∈ A ∩ {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0} :=
          ⟨hDA, hD0⟩
        rw [hempty] at hmem
        exact hmem
      have h0 : μ2 A = 0 := measure_mono_null hsub (ae_iff.mp h2)
      exact hA_pos.ne' h0
    obtain ⟨D, ⟨hD0, hD1⟩, hrisk⟩ := hA_nonempty
    have hlow : (1 / 2 : ℝ≥0∞) ≤ empiricalClassRisk (constClassifierClass X) zeroOneLoss D := by
      refine le_empiricalClassRisk_iff.mpr ?_
      rintro f ⟨c, rfl⟩
      rw [empiricalRisk_def, Fin.sum_univ_two]
      cases c <;> simp [zeroOneLoss_def, hD0, hD1]
    rw [hrisk] at hlow
    norm_num at hlow
  rcases le_iff_lt_or_eq.mp hN_ge with hlt | heq
  · have h2 : (2 : ℕ∞) ≤ interpolationCapacity (constClassifierClass X) P zeroOneLoss := by
      rcases eq_top_or_lt_top (interpolationCapacity (constClassifierClass X) P zeroOneLoss) with
        htop | hlt_top
      · simp [htop]
      · have hk : ∃ k : ℕ, interpolationCapacity (constClassifierClass X) P zeroOneLoss = k :=
          ⟨(interpolationCapacity (constClassifierClass X) P zeroOneLoss).toNat,
            (ENat.natCast_toNat hlt_top.ne).symm⟩
        obtain ⟨k, hk⟩ := hk
        rw [hk] at hlt ⊢
        norm_cast at hlt ⊢
    exact absurd (h2.trans_lt hN_lt_two) (lt_irrefl 2)
  · exact heq.symm

/-- Positive-probability interpolation capacity of constant binary classifiers under zero-one loss
equals `⊤` for every probability distribution `P` on `X × Bool` assigning positive probability to
the label `true`. -/
theorem posInterpolationCapacity_constClassifierClass_eq_top {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × Bool))
    (htrue : 0 < (P : Measure (X × Bool)) {z | z.2 = true}) :
    posInterpolationCapacity (constClassifierClass X) P zeroOneLoss = ⊤ := by
  classical
  rw [posInterpolationCapacity_def, eq_top_iff]
  refine le_of_forall_lt fun r hr ↦ ?_
  have hr_nat : ∃ k : ℕ, r = k := ⟨r.toNat, (ENat.natCast_toNat hr.ne_top).symm⟩
  obtain ⟨k, rfl⟩ := hr_nat
  let B : Set (Fin (k + 1) → X × Bool) := Set.univ.pi fun _ ↦ {z : X × Bool | z.2 = true}
  have hB_sub : B ⊆ {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0} := by
    intro D hD
    refine le_antisymm ?_ bot_le
    have hmem : (fun _ : X ↦ true) ∈ constClassifierClass X := ⟨true, rfl⟩
    refine (empiricalClassRisk_le hmem).trans ?_
    have hsum0 : ∑ i : Fin (k + 1), ENNReal.ofReal (zeroOneLoss (fun _ ↦ true) (D i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (D i).2 = true := hD i (Set.mem_univ i)
      simp [zeroOneLoss_def, hi]
    rw [empiricalRisk_def, hsum0, mul_zero]
  have hB_pos : 0 < (Measure.pi fun _ : Fin (k + 1) ↦ (P : Measure (X × Bool))) B := by
    rw [Measure.pi_pi]
    simp [ENNReal.pow_pos htrue]
  have hpos_k : 0 < (Measure.pi fun _ : Fin (k + 1) ↦ (P : Measure (X × Bool)))
      {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0} :=
    hB_pos.trans_le (measure_mono hB_sub)
  have hle_sup : ((k + 1 : ℕ) : ℕ∞) ≤
      ⨆ (m : ℕ) (_ : 0 < (Measure.pi fun _ : Fin m ↦ (P : Measure (X × Bool)))
        {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0}), (m : ℕ∞) :=
    le_trans (le_iSup (fun _ : 0 <
        (Measure.pi fun _ : Fin (k + 1) ↦ (P : Measure (X × Bool)))
          {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0} ↦
          ((k + 1 : ℕ) : ℕ∞)) hpos_k)
      (le_iSup (fun m : ℕ ↦ ⨆ (_ : 0 <
        (Measure.pi fun _ : Fin m ↦ (P : Measure (X × Bool)))
          {D | empiricalClassRisk (constClassifierClass X) zeroOneLoss D = 0}), (m : ℕ∞)) (k + 1))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hle_sup

/-- Existence of a distribution `P` on `(Fin d → ℝ) × Bool` assigning positive probability to both
labels such that constant binary classifiers under `zeroOneLoss` satisfy
`interpolationCapacity = 1` and `posInterpolationCapacity = ⊤`. -/
theorem exists_constantClassifier_capacity_gap_witness (d : ℕ) :
    ∃ P : ProbabilityMeasure ((Fin d → ℝ) × Bool),
      0 < (P : Measure ((Fin d → ℝ) × Bool)) {z | z.2 = true} ∧
        0 < (P : Measure ((Fin d → ℝ) × Bool)) {z | z.2 = false} ∧
        interpolationCapacity (constClassifierClass (Fin d → ℝ)) P zeroOneLoss = 1 ∧
        posInterpolationCapacity (constClassifierClass (Fin d → ℝ)) P zeroOneLoss = ⊤ := by
  let P_Y : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_Y_prob : IsProbabilityMeasure P_Y := by
    refine ⟨?_⟩
    simp only [P_Y, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  let P_meas : Measure ((Fin d → ℝ) × Bool) := (Measure.dirac 0).prod P_Y
  let P : ProbabilityMeasure ((Fin d → ℝ) × Bool) := ⟨P_meas, inferInstance⟩
  have htrue : 0 < (P : Measure ((Fin d → ℝ) × Bool)) {z | z.2 = true} := by
    have hset : {z : (Fin d → ℝ) × Bool | z.2 = true} =
        (Set.univ : Set (Fin d → ℝ)) ×ˢ ({true} : Set Bool) := by ext z; simp
    rw [hset]
    simp [P, P_meas, Measure.prod_prod, P_Y]
  have hfalse : 0 < (P : Measure ((Fin d → ℝ) × Bool)) {z | z.2 = false} := by
    have hset : {z : (Fin d → ℝ) × Bool | z.2 = false} =
        (Set.univ : Set (Fin d → ℝ)) ×ˢ ({false} : Set Bool) := by ext z; simp
    rw [hset]
    simp [P, P_meas, Measure.prod_prod, P_Y]
  exact ⟨P, htrue, hfalse,
    interpolationCapacity_constClassifierClass_eq_one P htrue hfalse,
    posInterpolationCapacity_constClassifierClass_eq_top P htrue⟩

end ConstantClassifierCapacityGap

/-! ### 2. High-Complexity Regime
(`thm:high_complexity`, `cor:high_complexity_interpolation_capacity`) -/

section HighComplexity

variable {M Z : Type*} [MeasurableSpace Z]

private lemma exists_perm_comp_eq_of_injective {n N : ℕ} (hN : n ≤ N) {k : Fin n → Fin N}
    (hk : Function.Injective k) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin n, σ (Fin.castLE hN i) = k i := by
  classical
  let f : Fin n → Fin N := Fin.castLE hN
  have hf : Function.Injective f := Fin.castLE_injective hN
  let A : Set (Fin N) := Set.range f
  let B : Set (Fin N) := Set.range k
  have hcardA : Fintype.card A = n := by
    simpa [A] using (Fintype.card_congr (Equiv.ofInjective f hf).symm).trans (Fintype.card_fin n)
  have hcardB : Fintype.card B = n := by
    simpa [B] using (Fintype.card_congr (Equiv.ofInjective k hk).symm).trans (Fintype.card_fin n)
  have hcardAc : Fintype.card (Aᶜ : Set (Fin N)) = N - n := by
    have hsum := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ A)
    have hA_sub : Fintype.card {x : Fin N // x ∈ A} = n := hcardA
    have hAc_eq : Fintype.card (Aᶜ : Set (Fin N)) = Fintype.card {x : Fin N // ¬ x ∈ A} := rfl
    rw [hAc_eq, hsum, Fintype.card_fin, hA_sub]
  have hcardBc : Fintype.card (Bᶜ : Set (Fin N)) = N - n := by
    have hsum := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ B)
    have hB_sub : Fintype.card {x : Fin N // x ∈ B} = n := hcardB
    have hBc_eq : Fintype.card (Bᶜ : Set (Fin N)) = Fintype.card {x : Fin N // ¬ x ∈ B} := rfl
    rw [hBc_eq, hsum, Fintype.card_fin, hB_sub]
  let eAB : A ≃ B := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective k hk)
  let eAcBc : (Aᶜ : Set (Fin N)) ≃ (Bᶜ : Set (Fin N)) :=
    Fintype.equivOfCardEq (hcardAc.trans hcardBc.symm)
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.Set.sumCompl A).symm.trans ((eAB.sumCongr eAcBc).trans (Equiv.Set.sumCompl B))
  refine ⟨σ, fun i ↦ ?_⟩
  have hi : f i ∈ A := Set.mem_range_self i
  have hleft : (Equiv.Set.sumCompl A).symm (f i) = Sum.inl ⟨f i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [hleft, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
  simp only [eAB, Equiv.trans_apply]
  have hinv : (Equiv.ofInjective f hf).symm ⟨f i, hi⟩ = i :=
    (Equiv.ofInjective f hf).symm_apply_apply i
  rw [hinv]
  rfl

private lemma modelClassRisk_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (F : Set M)
    (loss : M → Z → ℝ) (hloss : ∀ f ∈ F, Measurable (loss f)) (z : Fin N → Z) :
    modelClassRisk F (TauCeti.Probability.empiricalMeasureOfFintype z) loss =
      empiricalClassRisk F loss z := by
  rw [modelClassRisk_def, empiricalClassRisk_def]
  refine iInf_congr fun f ↦ iInf_congr fun hf ↦ ?_
  rw [modelRisk_def, empiricalRisk_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  have hmeas : Measurable (fun w : Z ↦ ENNReal.ofReal (loss f w)) := (hloss f hf).ennreal_ofReal
  simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac' _ hmeas,
    smul_eq_mul, ← Finset.mul_sum]

private lemma n_choose_two_div_le {n N : ℕ} :
    ((Nat.choose n 2 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
  have hnat : 2 * Nat.choose n 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' h2
    rw [hmul, sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have henn : (2 : ℝ≥0∞) * (Nat.choose n 2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 := by
    exact_mod_cast hnat
  calc
    (Nat.choose n 2 : ℝ≥0∞) / (N : ℝ≥0∞)
        = (2 * (Nat.choose n 2 : ℝ≥0∞)) / (2 * (N : ℝ≥0∞)) := by
          rw [ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by gcongr

private lemma measure_pi_eq_of_perm {N : ℕ} (P : ProbabilityMeasure Z) (σ : Equiv.Perm (Fin N))
    (A : Set (Fin N → Z)) :
    (Measure.pi fun _ : Fin N ↦ (P : Measure Z)) ((fun D ↦ D ∘ σ) ⁻¹' A) =
      (Measure.pi fun _ : Fin N ↦ (P : Measure Z)) A := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ (P : Measure Z)) σ.symm
  have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm)) = fun D ↦ D ∘ σ := by
    ext D i
    change Equiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm D i = D (σ i)
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Z) σ.symm D (σ i)
    simpa using h
  rw [← heq]
  exact hmp.measure_preimage_equiv A

private lemma measurePreserving_pi_castLE {n N : ℕ} (hN : n ≤ N) (P : ProbabilityMeasure Z) :
    MeasurePreserving (fun D : Fin N → Z ↦ fun i : Fin n ↦ D (Fin.castLE hN i))
      (Measure.pi fun _ : Fin N ↦ (P : Measure Z))
      (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) := by
  let p : Fin N → Prop := fun j ↦ j.1 < n
  have hsplit := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N ↦ (P : Measure Z)) p
  let e : Fin n ≃ {j : Fin N // p j} :=
    { toFun := fun i ↦ ⟨Fin.castLE hN i, i.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
  have hcongr := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {j : Fin N // p j} ↦ (P : Measure Z)) e
  have hfst : MeasurePreserving
      (fun q : ((j : {j : Fin N // p j}) → Z) × ((j : {j : Fin N // ¬ p j}) → Z) ↦ q.1)
      ((Measure.pi fun _ : {j : Fin N // p j} ↦ (P : Measure Z)).prod
        (Measure.pi fun _ : {j : Fin N // ¬ p j} ↦ (P : Measure Z)))
      (Measure.pi fun _ : {j : Fin N // p j} ↦ (P : Measure Z)) :=
    MeasureTheory.measurePreserving_fst
  have hcomp := (hcongr.symm.comp hfst).comp hsplit
  have hfun : (fun D : Fin N → Z ↦ fun i : Fin n ↦ D (Fin.castLE hN i)) =
      ((⇑(MeasurableEquiv.piCongrLeft (fun _ : {j : Fin N // p j} ↦ Z) e).symm ∘
        fun q ↦ q.1) ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Z) p)) := by
    ext D i
    change D (Fin.castLE hN i) =
      (Equiv.piCongrLeft (fun _ : {j : Fin N // p j} ↦ Z) e).symm (fun x ↦ D x.1) i
    simp [Equiv.piCongrLeft_symm_apply, e]
  rw [hfun]
  exact hcomp

private lemma uniformOn_finset_eq_inv_mul_sum {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (E : Finset α) (A : Set α)
    [DecidablePred (· ∈ A)] :
    (E.card : ℝ≥0∞)⁻¹ * ∑ k ∈ E, (if k ∈ A then (1 : ℝ≥0∞) else 0) =
      uniformOn (E : Set α) A := by
  classical
  rw [← uniformOn_inter_self (Finset.finite_toSet E)]
  have hsub : ((E : Set α) ∩ A) = ((E.filter fun k ↦ k ∈ A : Finset α) : Set α) := by
    ext k; simp
  rw [hsub, uniformOn_apply_finset (s := E) (t := E.filter fun k ↦ k ∈ A)]
  have hinter : E ∩ E.filter (fun k ↦ k ∈ A) = E.filter (fun k ↦ k ∈ A) := by
    ext k; simp
  have hsum : (∑ k ∈ E, if k ∈ A then (1 : ℝ≥0∞) else 0) =
      ((E.filter fun k ↦ k ∈ A).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hinter, hsum, div_eq_mul_inv, mul_comm]

/-- **High-complexity sample--resample hardness (deterministic)**: for any valid deterministic
lower bound `L`, `α ∈ [0, 1]`, `1 ≤ n ≤ N`, measurable losses, `P^N`-a.e.-measurable empirical
class risk at size `N`, and any distribution `P`,
`P^N { D_N | L(D_n) > R_hat(F, D_N) } ≤ α + n^2 / (2 * N)`. -/
theorem prob_gt_empiricalClassRisk_le {F : Set M} {loss : M → Z → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) {L : (Fin n → Z) → ℝ≥0∞}
    (hL : DFLowerBound F loss α n L) (P : ProbabilityMeasure Z)
    (hloss : ∀ f ∈ F, Measurable (loss f))
    (hmeasN : AEMeasurable (empiricalClassRisk (n := N) F loss)
      (Measure.pi fun _ : Fin N ↦ (P : Measure Z))) :
    (Measure.pi fun _ : Fin N ↦ (P : Measure Z))
        {D | empiricalClassRisk F loss D < L (fun i ↦ D (Fin.castLE hN i))} ≤
      ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
  classical
  have hN_pos : 0 < N := lt_of_lt_of_le hn hN
  have : NeZero N := ⟨hN_pos.ne'⟩
  let μN : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ (P : Measure Z)
  have hprobN : IsProbabilityMeasure μN := inferInstance
  let S : Set (Fin N → Z) :=
    {D | empiricalClassRisk F loss D < L (fun i ↦ D (Fin.castLE hN i))}
  let E : Finset (Fin n → Fin N) := Finset.univ.filter Function.Injective
  have hE_ne : E.Nonempty := ⟨Fin.castLE hN, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.castLE_injective hN⟩⟩
  have hE_card_pos : (0 : ℝ≥0∞) < E.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE_ne)
  have hS_null : NullMeasurableSet S μN := by
    have hL_cast : Measurable (fun D : Fin N → Z ↦ L (fun i ↦ D (Fin.castLE hN i))) :=
      hL.1.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hN i))
    have hpair : AEMeasurable
        (fun D : Fin N → Z ↦
          (empiricalClassRisk F loss D, L (fun i ↦ D (Fin.castLE hN i)))) μN :=
      hmeasN.prodMk hL_cast.aemeasurable
    have hlt_meas : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact hlt_meas.preimage hpair.nullMeasurable
  have hS_eq : ∀ k ∈ E,
      μN {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} = μN S := by
    intro k hk
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_injective hN (Finset.mem_filter.mp hk).2
    have hpre : {D : Fin N → Z | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} =
        (fun D ↦ D ∘ σ) ⁻¹' S := by
      ext D
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, empiricalClassRisk_perm,
        Function.comp_apply, hσ]
    rw [hpre]
    exact measure_pi_eq_of_perm P σ S
  have hS_null_k : ∀ k ∈ E,
      NullMeasurableSet
        {D : Fin N → Z | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} μN := by
    intro k hk
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_injective hN (Finset.mem_filter.mp hk).2
    have hpre : {D : Fin N → Z | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} =
        (fun D ↦ D ∘ σ) ⁻¹' S := by
      ext D
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, empiricalClassRisk_perm,
        Function.comp_apply, hσ]
    rw [hpre]
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ (P : Measure Z)) σ.symm
    have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm)) = fun D ↦ D ∘ σ := by
      ext D i
      change Equiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm D i = D (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Z) σ.symm D (σ i)
    rw [← heq]
    exact hS_null.preimage hmp.quasiMeasurePreserving
  have hsum_eq : μN S =
      (E.card : ℝ≥0∞)⁻¹ *
        ∑ k ∈ E, μN {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} := by
    have hcongr : ∑ k ∈ E, μN {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} =
        ∑ _k ∈ E, μN S := Finset.sum_congr rfl hS_eq
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hE_card_pos.ne' (ENNReal.natCast_ne_top _), one_mul]
  have hint_eq :
      (E.card : ℝ≥0∞)⁻¹ * ∑ k ∈ E, μN {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))} =
        ∫⁻ D : Fin N → Z,
          (E.card : ℝ≥0∞)⁻¹ *
            ∑ k ∈ E, (if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0)
          ∂μN := by
    have hterm : ∀ k ∈ E,
        AEMeasurable (fun D : Fin N → Z ↦
          if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0) μN := by
      intro k hk
      have hfn : (fun D : Fin N → Z ↦
          if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0) =
          {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))}.indicator (fun _ ↦ 1) := by
        ext D; simp [Set.indicator]
      rw [hfn]
      exact (aemeasurable_const).indicator₀ (hS_null_k k hk)
    have hsum_meas : AEMeasurable (fun D : Fin N → Z ↦
        ∑ k ∈ E, (if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0))
        μN := by
      simpa using Finset.aemeasurable_fun_sum E hterm
    rw [lintegral_const_mul'' _ hsum_meas, lintegral_finsetSum' E hterm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfn : (fun D : Fin N → Z ↦
        if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0) =
        {D | empiricalClassRisk F loss D < L (fun i ↦ D (k i))}.indicator (fun _ ↦ 1) := by
      ext D; simp [Set.indicator]
    rw [hfn, lintegral_indicator_const₀ (hS_null_k k hk), one_mul]
  have hpointwise : ∀ D : Fin N → Z,
      (E.card : ℝ≥0∞)⁻¹ *
          ∑ k ∈ E, (if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
    intro D
    let A : Set (Fin n → Fin N) := {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i))}
    have hunif_eq : (E.card : ℝ≥0∞)⁻¹ * ∑ k ∈ E, (if k ∈ A then (1 : ℝ≥0∞) else 0) =
        uniformOn {k : Fin n → Fin N | Function.Injective k} A := by
      have hE_eq : (E : Set (Fin n → Fin N)) = {k : Fin n → Fin N | Function.Injective k} := by
        ext k; simp [E]
      rw [← hE_eq]
      exact uniformOn_finset_eq_inv_mul_sum E A
    have hbound := TauCeti.Probability.uniformOn_injective_le_add_choose_two_div
      (ι := Fin n) (κ := Fin N) A
    rw [Fintype.card_fin, Fintype.card_fin] at hbound
    let Q := TauCeti.Probability.empiricalMeasureOfFintype D
    have hQ_risk : modelClassRisk F Q loss = empiricalClassRisk F loss D :=
      modelClassRisk_empiricalMeasureOfFintype F loss hloss D
    have hQ_bound := hL.measure_gt_le hα0 hα1 Q
    have huniv_eq : uniformOn (Set.univ : Set (Fin n → Fin N)) A ≤ ENNReal.ofReal α := by
      have hmap_eq := TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn
        (ι := Fin n) D
      rw [ProbabilityMeasure.toMeasure_pi] at hmap_eq
      have hmeas_evt : MeasurableSet {D' : Fin n → Z | modelClassRisk F Q loss < L D'} :=
        hL.1 measurableSet_Ioi
      have hpre : (fun k (i : Fin n) ↦ D (k i)) ⁻¹' {D' | modelClassRisk F Q loss < L D'} = A := by
        ext k
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, hQ_risk]
      rw [← hpre, ← Measure.map_apply (measurable_of_countable _) hmeas_evt, ← hmap_eq]
      exact hQ_bound
    calc
      (E.card : ℝ≥0∞)⁻¹ *
          ∑ k ∈ E, (if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0)
          = uniformOn {k : Fin n → Fin N | Function.Injective k} A := hunif_eq
      _ ≤ uniformOn Set.univ A + ((Nat.choose n 2 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := hbound
      _ ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) :=
          add_le_add huniv_eq n_choose_two_div_le
  rw [hsum_eq, hint_eq]
  calc
    ∫⁻ D : Fin N → Z,
        (E.card : ℝ≥0∞)⁻¹ *
          ∑ k ∈ E, (if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) then (1 : ℝ≥0∞) else 0)
        ∂μN
        ≤ ∫⁻ _D : Fin N → Z, (ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞))) ∂μN :=
          lintegral_mono hpointwise
    _ = ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by simp

/-- **High-complexity sample--resample hardness (randomized)**: for any valid randomized lower
bound `L`, `α ∈ [0, 1]`, `1 ≤ n ≤ N`, measurable losses, `P^N`-a.e.-measurable empirical class
risk at size `N`, and any `P`,
`(P^N ⊗ Unif[0, 1]) { (D_N, ξ) | L(D_n, ξ) > R_hat(F, D_N) } ≤ α + n^2 / (2 * N)`. -/
theorem rand_prob_gt_empiricalClassRisk_le {F : Set M} {loss : M → Z → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) {L : (Fin n → Z) → ℝ → ℝ≥0∞}
    (hL : RandDFLowerBound F loss α n L) (P : ProbabilityMeasure Z)
    (hloss : ∀ f ∈ F, Measurable (loss f))
    (hmeasN : AEMeasurable (empiricalClassRisk (n := N) F loss)
      (Measure.pi fun _ : Fin N ↦ (P : Measure Z))) :
    ((Measure.pi fun _ : Fin N ↦ (P : Measure Z)).prod unifUnitInterval)
        {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (Fin.castLE hN i)) p.2} ≤
      ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
  classical
  have hN_pos : 0 < N := lt_of_lt_of_le hn hN
  have : NeZero N := ⟨hN_pos.ne'⟩
  let μN : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ (P : Measure Z)
  let μ : Measure ((Fin N → Z) × ℝ) := μN.prod unifUnitInterval
  have hprobN : IsProbabilityMeasure μN := inferInstance
  have hprob : IsProbabilityMeasure μ := inferInstance
  let S : Set ((Fin N → Z) × ℝ) :=
    {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (Fin.castLE hN i)) p.2}
  let E : Finset (Fin n → Fin N) := Finset.univ.filter Function.Injective
  have hE_ne : E.Nonempty := ⟨Fin.castLE hN, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.castLE_injective hN⟩⟩
  have hE_card_pos : (0 : ℝ≥0∞) < E.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE_ne)
  have hS_null : NullMeasurableSet S μ := by
    have hL_cast : Measurable (fun p : (Fin N → Z) × ℝ ↦
        L (fun i ↦ p.1 (Fin.castLE hN i)) p.2) := by
      have harg : Measurable (fun p : (Fin N → Z) × ℝ ↦
          ((fun i : Fin n ↦ p.1 (Fin.castLE hN i)), p.2)) :=
        (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (Fin.castLE hN i)).comp measurable_fst).prodMk measurable_snd
      exact hL.1.comp harg
    have hfst_mp : MeasurePreserving (Prod.fst : (Fin N → Z) × ℝ → Fin N → Z) μ μN :=
      MeasureTheory.measurePreserving_fst
    have hpair : AEMeasurable
        (fun p : (Fin N → Z) × ℝ ↦
          (empiricalClassRisk F loss p.1, L (fun i ↦ p.1 (Fin.castLE hN i)) p.2)) μ :=
      (hmeasN.comp_quasiMeasurePreserving hfst_mp.quasiMeasurePreserving).prodMk
        hL_cast.aemeasurable
    exact (measurableSet_lt measurable_fst measurable_snd).preimage hpair.nullMeasurable
  have hperm_mp : ∀ σ : Equiv.Perm (Fin N),
      MeasurePreserving (fun p : (Fin N → Z) × ℝ ↦ (p.1 ∘ σ, p.2)) μ μ := by
    intro σ
    have hmp1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin N ↦ (P : Measure Z)) σ.symm
    have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm)) = fun D ↦ D ∘ σ := by
      ext D i
      change Equiv.piCongrLeft (fun _ : Fin N ↦ Z) σ.symm D i = D (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Z) σ.symm D (σ i)
    rw [heq] at hmp1
    exact hmp1.prod (MeasurePreserving.id unifUnitInterval)
  have hS_eq : ∀ k ∈ E,
      μ {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} = μ S := by
    intro k hk
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_injective hN (Finset.mem_filter.mp hk).2
    have hpre : {p : (Fin N → Z) × ℝ |
        empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} =
        (fun p : (Fin N → Z) × ℝ ↦ (p.1 ∘ σ, p.2)) ⁻¹' S := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, empiricalClassRisk_perm,
        Function.comp_apply, hσ]
    rw [hpre]
    exact (hperm_mp σ).measure_preimage hS_null
  have hS_null_k : ∀ k ∈ E,
      NullMeasurableSet
        {p : (Fin N → Z) × ℝ | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} μ := by
    intro k hk
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_injective hN (Finset.mem_filter.mp hk).2
    have hpre : {p : (Fin N → Z) × ℝ |
        empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} =
        (fun p : (Fin N → Z) × ℝ ↦ (p.1 ∘ σ, p.2)) ⁻¹' S := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, empiricalClassRisk_perm,
        Function.comp_apply, hσ]
    rw [hpre]
    exact hS_null.preimage (hperm_mp σ).quasiMeasurePreserving
  have hsum_eq : μ S =
      (E.card : ℝ≥0∞)⁻¹ *
        ∑ k ∈ E, μ {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} := by
    have hcongr : ∑ k ∈ E, μ {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} =
        ∑ _k ∈ E, μ S := Finset.sum_congr rfl hS_eq
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hE_card_pos.ne' (ENNReal.natCast_ne_top _), one_mul]
  let g : (Fin N → Z) × ℝ → ℝ≥0∞ := fun p ↦
    (E.card : ℝ≥0∞)⁻¹ *
      ∑ k ∈ E, (if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
        then (1 : ℝ≥0∞) else 0)
  have hg_meas : AEMeasurable g μ := by
    refine AEMeasurable.const_mul ?_ _
    refine Finset.aemeasurable_fun_sum E fun k hk ↦ ?_
    have hfn : (fun p : (Fin N → Z) × ℝ ↦
        if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
          then (1 : ℝ≥0∞) else 0) =
        {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2}.indicator
          (fun _ ↦ 1) := by
      ext p; simp [Set.indicator]
    rw [hfn]
    exact aemeasurable_const.indicator₀ (hS_null_k k hk)
  have hint_eq :
      (E.card : ℝ≥0∞)⁻¹ *
          ∑ k ∈ E, μ {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2} =
        ∫⁻ p : (Fin N → Z) × ℝ, g p ∂μ := by
    have hterm : ∀ k ∈ E,
        AEMeasurable (fun p : (Fin N → Z) × ℝ ↦
          if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
            then (1 : ℝ≥0∞) else 0) μ := by
      intro k hk
      have hfn : (fun p : (Fin N → Z) × ℝ ↦
          if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
            then (1 : ℝ≥0∞) else 0) =
          {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2}.indicator
            (fun _ ↦ 1) := by
        ext p; simp [Set.indicator]
      rw [hfn]
      exact (aemeasurable_const).indicator₀ (hS_null_k k hk)
    have hsum_meas : AEMeasurable (fun p : (Fin N → Z) × ℝ ↦
        ∑ k ∈ E, if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
          then (1 : ℝ≥0∞) else 0) μ := by
      simpa using Finset.aemeasurable_fun_sum E hterm
    dsimp only [g]
    rw [lintegral_const_mul'' _ hsum_meas, lintegral_finsetSum' E hterm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfn : (fun p : (Fin N → Z) × ℝ ↦
        if empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2
          then (1 : ℝ≥0∞) else 0) =
        {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (k i)) p.2}.indicator
          (fun _ ↦ 1) := by
      ext p; simp [Set.indicator]
    rw [hfn, lintegral_indicator_const₀ (hS_null_k k hk), one_mul]
  have houter : ∫⁻ p, g p ∂μ =
      ∫⁻ D : Fin N → Z, ∫⁻ ξ : ℝ, g (D, ξ) ∂unifUnitInterval ∂μN :=
    MeasureTheory.lintegral_prod g hg_meas
  have hinner : ∀ D : Fin N → Z,
      ∫⁻ ξ : ℝ, g (D, ξ) ∂unifUnitInterval ≤
        ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
    intro D
    let Q := TauCeti.Probability.empiricalMeasureOfFintype D
    have hQ_risk : modelClassRisk F Q loss = empiricalClassRisk F loss D :=
      modelClassRisk_empiricalMeasureOfFintype F loss hloss D
    have hpt : ∀ ξ : ℝ, g (D, ξ) ≤
        uniformOn (Set.univ : Set (Fin n → Fin N))
            {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ} +
          (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
      intro ξ
      let Aξ : Set (Fin n → Fin N) := {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ}
      have hunif_eq : g (D, ξ) = uniformOn {k : Fin n → Fin N | Function.Injective k} Aξ := by
        dsimp only [g]
        have hE_eq : (E : Set (Fin n → Fin N)) = {k : Fin n → Fin N | Function.Injective k} := by
          ext k; simp [E]
        rw [← hE_eq]
        exact uniformOn_finset_eq_inv_mul_sum E Aξ
      have hbound := TauCeti.Probability.uniformOn_injective_le_add_choose_two_div
        (ι := Fin n) (κ := Fin N) Aξ
      rw [Fintype.card_fin, Fintype.card_fin] at hbound
      exact hunif_eq.symm ▸ hbound.trans (add_le_add le_rfl n_choose_two_div_le)
    have huniv_meas : Measurable (fun ξ : ℝ ↦
        uniformOn (Set.univ : Set (Fin n → Fin N))
          {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ}) := by
      have hsum_eq : (fun ξ : ℝ ↦ uniformOn (Set.univ : Set (Fin n → Fin N))
            {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ}) =
          fun ξ : ℝ ↦ (Fintype.card (Fin n → Fin N) : ℝ≥0∞)⁻¹ *
            ∑ k : Fin n → Fin N,
              if empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ then (1 : ℝ≥0∞) else 0 := by
        ext ξ
        rw [← Finset.coe_univ]
        let Aξ' : Set (Fin n → Fin N) := {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ}
        exact (uniformOn_finset_eq_inv_mul_sum (Finset.univ : Finset (Fin n → Fin N)) Aξ').symm
      rw [hsum_eq]
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_) _
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt measurable_const
        (hL.1.comp (measurable_const.prodMk measurable_id))
    have hmap_eq := TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn
      (ι := Fin n) D
    rw [ProbabilityMeasure.toMeasure_pi] at hmap_eq
    let S_Q : Set ((Fin n → Z) × ℝ) := {p | modelClassRisk F Q loss < L p.1 p.2}
    have hS_Q_meas : MeasurableSet S_Q := hL.1 measurableSet_Ioi
    have hQ_bound := hL.measure_gt_le hα0 hα1 Q
    have hprod_eval :
        ∫⁻ ξ : ℝ,
            uniformOn (Set.univ : Set (Fin n → Fin N))
              {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ} ∂unifUnitInterval =
          ((Measure.pi fun _ : Fin n ↦ (Q : Measure Z)).prod unifUnitInterval) S_Q := by
      rw [hmap_eq]
      have hswap := Measure.prod_apply_symm hS_Q_meas
        (μ := (uniformOn (Set.univ : Set (Fin n → Fin N))).map (fun k i ↦ D (k i)))
        (ν := unifUnitInterval)
      rw [hswap]
      refine lintegral_congr fun ξ ↦ ?_
      have hslice_meas : MeasurableSet ((fun x : Fin n → Z ↦ (x, ξ)) ⁻¹' S_Q) :=
        measurable_prodMk_right hS_Q_meas
      rw [Measure.map_apply (measurable_of_countable _) hslice_meas]
      congr 1
      ext k
      simp only [S_Q, Set.mem_preimage, Set.mem_ofPred_eq, hQ_risk]
    calc
      ∫⁻ ξ : ℝ, g (D, ξ) ∂unifUnitInterval
          ≤ ∫⁻ ξ : ℝ,
              (uniformOn (Set.univ : Set (Fin n → Fin N))
                {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ} +
                (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞))) ∂unifUnitInterval :=
            lintegral_mono hpt
      _ = (∫⁻ ξ : ℝ,
              uniformOn (Set.univ : Set (Fin n → Fin N))
                {k | empiricalClassRisk F loss D < L (fun i ↦ D (k i)) ξ} ∂unifUnitInterval) +
            (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
          rw [lintegral_add_right _ measurable_const]
          simp
      _ = ((Measure.pi fun _ : Fin n ↦ (Q : Measure Z)).prod unifUnitInterval) S_Q +
            (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by rw [hprod_eval]
      _ ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) :=
          add_le_add hQ_bound le_rfl
  rw [hsum_eq, hint_eq, houter]
  calc
    ∫⁻ D : Fin N → Z, ∫⁻ ξ : ℝ, g (D, ξ) ∂unifUnitInterval ∂μN
        ≤ ∫⁻ _D : Fin N → Z, (ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞))) ∂μN :=
          lintegral_mono hinner
    _ = ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by simp

/-- **High-complexity interpolation capacity hardness (deterministic)**: for any `α ∈ [0, 1]`,
`1 ≤ n`, and valid deterministic `1 - α` lower bound `L`,
`P^n { D_n | 0 < L(D_n) } ≤ α + n^2 / (2 * N(F, P))`. -/
theorem prob_pos_le_of_interpolationCapacity {F : Set M} {loss : M → Z → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) {L : (Fin n → Z) → ℝ≥0∞}
    (hL : DFLowerBound F loss α n L) (P : ProbabilityMeasure Z)
    (hloss : ∀ f ∈ F, Measurable (loss f)) :
    (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | 0 < L D} ≤
      ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (interpolationCapacity F P loss).toENNReal) := by
  let μn : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  have hprob_n : IsProbabilityMeasure μn := inferInstance
  have hn0 : n ≠ 0 := by omega
  rcases eq_or_ne (interpolationCapacity F P loss) 0 with hcap0 | hcap_ne0
  · have hn2 : (n : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn0)
    rw [hcap0, ENat.toENNReal_zero, mul_zero, ENNReal.div_zero hn2, add_top]
    exact le_top
  · have hpos_bound : ∀ N : ℕ, n ≤ N → (N : ℕ∞) ≤ interpolationCapacity F P loss →
        μn {D | 0 < L D} ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
      intro N hN hN_cap
      have hN_ge1 : 1 ≤ N := hn.trans hN
      have hae0 := ae_interpolates_of_le_interpolationCapacity hN_ge1 hN_cap
      let μN : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ (P : Measure Z)
      have hprobN : IsProbabilityMeasure μN := inferInstance
      have hmeasN : AEMeasurable (empiricalClassRisk (n := N) F loss) μN :=
        (aemeasurable_const (b := (0 : ℝ≥0∞))).congr (hae0.mono fun _ h ↦ h.symm)
      have hmp := measurePreserving_pi_castLE hN P
      have hS_meas : MeasurableSet {D : Fin n → Z | 0 < L D} := hL.1 measurableSet_Ioi
      have hlt_eq : μn {D | 0 < L D} =
          μN {D : Fin N → Z | empiricalClassRisk F loss D < L (fun i ↦ D (Fin.castLE hN i))} := by
        rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
        refine measure_congr ?_
        filter_upwards [hae0] with D hD
        simp [hD]
      rw [hlt_eq]
      exact prob_gt_empiricalClassRisk_le hα0 hα1 hn hN hL P hloss hmeasN
    rcases eq_top_or_lt_top (interpolationCapacity F P loss) with htop | hlt_top
    · rw [htop, ENat.toENNReal_top, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0),
        ENNReal.div_top, add_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := hε
      obtain ⟨N, hNn, hN_eps⟩ : ∃ N : ℕ, n ≤ N ∧
          (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) ≤ (ε : ℝ≥0∞) := by
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((n : ℝ) ^ 2 / (2 * (ε : ℝ)))
        let N := max n N0
        have hN_ge : n ≤ N := le_max_left n N0
        have hN0_le : (N0 : ℝ) ≤ N := by exact_mod_cast le_max_right n N0
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hn.trans hN_ge)
        have hreal : (n : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ (ε : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (n : ℝ) ^ 2 / (2 * (ε : ℝ)) < N := hN0.trans_le hN0_le
          have h2 : (n : ℝ) ^ 2 < N * (2 * (ε : ℝ)) := (div_lt_iff₀ (by positivity)).mp h1
          linarith
        refine ⟨N, hN_ge, ?_⟩
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        exact (ENNReal.ofReal_le_ofReal hreal).trans (by simp)
      have hcapN : (N : ℕ∞) ≤ interpolationCapacity F P loss := by
        rw [htop]; exact le_top
      exact (hpos_bound N hNn hcapN).trans (add_le_add le_rfl hN_eps)
    · have hN_eq : ∃ N : ℕ, interpolationCapacity F P loss = N :=
        ⟨(interpolationCapacity F P loss).toNat, (ENat.natCast_toNat hlt_top.ne).symm⟩
      obtain ⟨N, hN_eq⟩ := hN_eq
      rw [hN_eq, ENat.toENNReal_coe]
      by_cases hNn : n ≤ N
      · exact hpos_bound N hNn (by rw [hN_eq])
      · have hN_lt : N < n := Nat.lt_of_not_ge hNn
        have hN_pos : 0 < N := by
          by_contra h0
          have hz : N = 0 := by omega
          rw [hz, Nat.cast_zero] at hN_eq
          exact hcap_ne0 hN_eq
        have h1_le : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
          have hnat : 2 * N ≤ n ^ 2 := by nlinarith
          have henn : (2 : ℝ≥0∞) * (N : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 := by exact_mod_cast hnat
          rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by norm_num)
            (Nat.cast_ne_zero.mpr hN_pos.ne'))) (Or.inl (ENNReal.mul_ne_top
            ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)))]
          simpa using henn
        calc
          μn {D | 0 < L D} ≤ 1 := prob_le_one
          _ ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) :=
              le_add_of_nonneg_of_le bot_le h1_le

/-- **High-complexity interpolation capacity hardness (randomized)**: for any `α ∈ [0, 1]`,
`1 ≤ n`, and valid randomized `1 - α` lower bound `L`,
`(P^n ⊗ Unif[0, 1]) { (D_n, ξ) | 0 < L(D_n, ξ) } ≤ α + n^2 / (2 * N(F, P))`. -/
theorem rand_prob_pos_le_of_interpolationCapacity {F : Set M} {loss : M → Z → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) {L : (Fin n → Z) → ℝ → ℝ≥0∞}
    (hL : RandDFLowerBound F loss α n L) (P : ProbabilityMeasure Z)
    (hloss : ∀ f ∈ F, Measurable (loss f)) :
    ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
        {p | 0 < L p.1 p.2} ≤
      ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (interpolationCapacity F P loss).toENNReal) := by
  let μn : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  let μ : Measure ((Fin n → Z) × ℝ) := μn.prod unifUnitInterval
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hn0 : n ≠ 0 := by omega
  rcases eq_or_ne (interpolationCapacity F P loss) 0 with hcap0 | hcap_ne0
  · have hn2 : (n : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn0)
    rw [hcap0, ENat.toENNReal_zero, mul_zero, ENNReal.div_zero hn2, add_top]
    exact le_top
  · have hpos_bound : ∀ N : ℕ, n ≤ N → (N : ℕ∞) ≤ interpolationCapacity F P loss →
        μ {p | 0 < L p.1 p.2} ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
      intro N hN hN_cap
      have hN_ge1 : 1 ≤ N := hn.trans hN
      have hae0 := ae_interpolates_of_le_interpolationCapacity hN_ge1 hN_cap
      let μN : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ (P : Measure Z)
      have hprobN : IsProbabilityMeasure μN := inferInstance
      have hmeasN : AEMeasurable (empiricalClassRisk (n := N) F loss) μN :=
        (aemeasurable_const (b := (0 : ℝ≥0∞))).congr (hae0.mono fun _ h ↦ h.symm)
      have hmp1 := measurePreserving_pi_castLE hN P
      have hmp : MeasurePreserving
          (fun p : (Fin N → Z) × ℝ ↦ (fun i : Fin n ↦ p.1 (Fin.castLE hN i), p.2))
          (μN.prod unifUnitInterval) μ :=
        hmp1.prod (MeasurePreserving.id unifUnitInterval)
      have hS_meas : MeasurableSet {p : (Fin n → Z) × ℝ | 0 < L p.1 p.2} :=
        hL.1 measurableSet_Ioi
      have hae_prod : ∀ᵐ p : (Fin N → Z) × ℝ ∂(μN.prod unifUnitInterval),
          empiricalClassRisk F loss p.1 = 0 := by
        rw [ae_iff]
        have hset : {p : (Fin N → Z) × ℝ | empiricalClassRisk F loss p.1 ≠ 0} =
            {D : Fin N → Z | empiricalClassRisk F loss D ≠ 0} ×ˢ Set.univ := by
          ext p; simp
        rw [hset, Measure.prod_prod, ae_iff.mp hae0, zero_mul]
      have hlt_eq : μ {p | 0 < L p.1 p.2} =
          (μN.prod unifUnitInterval)
            {p | empiricalClassRisk F loss p.1 < L (fun i ↦ p.1 (Fin.castLE hN i)) p.2} := by
        rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
        refine measure_congr ?_
        filter_upwards [hae_prod] with p hp
        simp [hp]
      rw [hlt_eq]
      exact rand_prob_gt_empiricalClassRisk_le hα0 hα1 hn hN hL P hloss hmeasN
    rcases eq_top_or_lt_top (interpolationCapacity F P loss) with htop | hlt_top
    · rw [htop, ENat.toENNReal_top, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0),
        ENNReal.div_top, add_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := hε
      obtain ⟨N, hNn, hN_eps⟩ : ∃ N : ℕ, n ≤ N ∧
          (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) ≤ (ε : ℝ≥0∞) := by
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((n : ℝ) ^ 2 / (2 * (ε : ℝ)))
        let N := max n N0
        have hN_ge : n ≤ N := le_max_left n N0
        have hN0_le : (N0 : ℝ) ≤ N := by exact_mod_cast le_max_right n N0
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hn.trans hN_ge)
        have hreal : (n : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ (ε : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (n : ℝ) ^ 2 / (2 * (ε : ℝ)) < N := hN0.trans_le hN0_le
          have h2 : (n : ℝ) ^ 2 < N * (2 * (ε : ℝ)) := (div_lt_iff₀ (by positivity)).mp h1
          linarith
        refine ⟨N, hN_ge, ?_⟩
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        exact (ENNReal.ofReal_le_ofReal hreal).trans (by simp)
      have hcapN : (N : ℕ∞) ≤ interpolationCapacity F P loss := by
        rw [htop]; exact le_top
      exact (hpos_bound N hNn hcapN).trans (add_le_add le_rfl hN_eps)
    · have hN_eq : ∃ N : ℕ, interpolationCapacity F P loss = N :=
        ⟨(interpolationCapacity F P loss).toNat, (ENat.natCast_toNat hlt_top.ne).symm⟩
      obtain ⟨N, hN_eq⟩ := hN_eq
      rw [hN_eq, ENat.toENNReal_coe]
      by_cases hNn : n ≤ N
      · exact hpos_bound N hNn (by rw [hN_eq])
      · have hN_lt : N < n := Nat.lt_of_not_ge hNn
        have hN_pos : 0 < N := by
          by_contra h0
          have hz : N = 0 := by omega
          rw [hz, Nat.cast_zero] at hN_eq
          exact hcap_ne0 hN_eq
        have h1_le : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) := by
          have hnat : 2 * N ≤ n ^ 2 := by nlinarith
          have henn : (2 : ℝ≥0∞) * (N : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 := by exact_mod_cast hnat
          rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by norm_num)
            (Nat.cast_ne_zero.mpr hN_pos.ne'))) (Or.inl (ENNReal.mul_ne_top
            ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)))]
          simpa using henn
        calc
          μ {p | 0 < L p.1 p.2} ≤ 1 := prob_le_one
          _ ≤ ENNReal.ofReal α + (n : ℝ≥0∞) ^ 2 / (2 * (N : ℝ≥0∞)) :=
              le_add_of_nonneg_of_le bot_le h1_le

end HighComplexity

end Papers.arxiv_2502_06765
