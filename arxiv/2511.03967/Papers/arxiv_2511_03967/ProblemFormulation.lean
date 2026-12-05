module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2511_03967.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The min-SCUSUM Diagnosis Procedure and Drift Consistency

This module formalizes the `min-SCUSUM` stopping and fault-identification algorithm and its
pre- and post-change Fisher-divergence drift consistency from Sections IV and V-A of Chen,
Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), building on
`Papers.arxiv_2511_03967.Defs` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03967.measurable_hyvarinenScore`,
  `Papers.arxiv_2511_03967.scoreDiff`, `Papers.arxiv_2511_03967.scusumIncrement`,
  `Papers.arxiv_2511_03967.channelIncrement`, `Papers.arxiv_2511_03967.channelScusum`,
  `Papers.arxiv_2511_03967.channelStoppingTime`,
  `Papers.arxiv_2511_03967.minScusumStoppingTime`.
- `Papers.arxiv_2511_03967.IsMinScusumDiagnosis`,
  `Papers.arxiv_2511_03967.minScusumDiagnosis`,
  `Papers.arxiv_2511_03967.isMinScusumDiagnosis_minScusumDiagnosis`,
  `Papers.arxiv_2511_03967.isSequentialDiagnosis_minScusum`.
- `Papers.arxiv_2511_03967.integral_channelIncrement_inf`,
  `Papers.arxiv_2511_03967.integral_channelIncrement_inf_neg`,
  `Papers.arxiv_2511_03967.integral_channelIncrement_postChange_of_ne`,
  `Papers.arxiv_2511_03967.integral_channelIncrement_postChange_self`,
  `Papers.arxiv_2511_03967.integral_channelIncrement_postChange_self_pos`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

/-! ### The min-SCUSUM stopping and fault-identification algorithm -/

section MinScusum
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}

/-- Borel measurability of `InformationTheory.hyvarinenScore q` for any `q`. -/
theorem measurable_hyvarinenScore (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    Measurable (InformationTheory.hyvarinenScore q) := by
  have hgrad : Measurable (InformationTheory.gradLogDensity q) := by
    have heq : InformationTheory.gradLogDensity q = (MeasurableEquiv.toLp 2 (Fin m → ℝ)) ∘
        fun x (k : Fin m) ↦ fderiv ℝ (fun y ↦ Real.log (q y)) x (InformationTheory.coordVec k) := by
      ext x k; exact InformationTheory.gradLogDensity_apply q x k
    rw [heq]
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦
      measurable_fderiv_apply_const ℝ (fun y ↦ Real.log (q y)) (InformationTheory.coordVec k))
  have hlap : Measurable (InformationTheory.laplacianLogDensity q) := by
    rw [funext (InformationTheory.laplacianLogDensity_def q)]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_fderiv_apply_const ℝ _ (InformationTheory.coordVec k)
  rw [funext (InformationTheory.hyvarinenScore_def q)]
  exact (measurable_const.mul (hgrad.norm.pow_const 2)).add hlap

/-- Pre- minus post-change Hyvärinen score difference `U_i(x) = S_H(x, f_i) - S_H(x, g_i)`. -/
noncomputable def scoreDiff (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  InformationTheory.hyvarinenScore (f i) x - InformationTheory.hyvarinenScore (g i) x
/-- Definitional formula for `scoreDiff`. -/
theorem scoreDiff_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (i : ι) :
    scoreDiff f g i = fun x ↦
      InformationTheory.hyvarinenScore (f i) x - InformationTheory.hyvarinenScore (g i) x := by rfl
/-- Pointwise evaluation of `scoreDiff`. -/
@[simp] theorem scoreDiff_apply (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin m)) : scoreDiff f g i x =
      InformationTheory.hyvarinenScore (f i) x - InformationTheory.hyvarinenScore (g i) x := by rfl

/-- Scale invariance of `scoreDiff` under positive unnormalized rescalings of `f i` and `g i`. -/
theorem scoreDiff_const_mul {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {cf cg : ι → ℝ} {i : ι}
    (hcf : 0 < cf i) (hcg : 0 < cg i) (hf : ∀ y, 0 < f i y) (hg : ∀ y, 0 < g i y)
    (x : EuclideanSpace ℝ (Fin m)) :
    scoreDiff (fun k y ↦ cf k * f k y) (fun k y ↦ cg k * g k y) i x = scoreDiff f g i x := by
  simp [InformationTheory.hyvarinenScore_const_mul hcf hf,
    InformationTheory.hyvarinenScore_const_mul hcg hg]

/-- `scoreDiff f g i` is Borel measurable. -/
theorem measurable_scoreDiff (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (i : ι) :
    Measurable (scoreDiff f g i) :=
  (measurable_hyvarinenScore (f i)).sub (measurable_hyvarinenScore (g i))

/-- Instantaneous SCUSUM score `Y_{λ_i}(x) = λ_i * U_i(x)`. -/
noncomputable def scusumIncrement (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := lam i * scoreDiff f g i x
/-- Definitional formula for `scusumIncrement`. -/
theorem scusumIncrement_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ) (i : ι) :
    scusumIncrement f g lam i = fun x ↦ lam i * scoreDiff f g i x := by rfl
/-- Pointwise evaluation of `scusumIncrement`. -/
@[simp] theorem scusumIncrement_apply (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (i : ι) (x : EuclideanSpace ℝ (Fin m)) :
    scusumIncrement f g lam i x = lam i * scoreDiff f g i x := by rfl
/-- `scusumIncrement f g lam i` is Borel measurable. -/
theorem measurable_scusumIncrement (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (i : ι) : Measurable (scusumIncrement f g lam i) :=
  measurable_const.mul (measurable_scoreDiff f g i)

/-- Sample-path SCUSUM increment `Y_i(X_{i, t}(ω))` for channel `i` at observation step `t`. -/
noncomputable def channelIncrement (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (t : ℕ) (ω : Ω) : ℝ :=
  scusumIncrement f g lam i (X i t ω)
/-- Definitional formula for `channelIncrement`. -/
theorem channelIncrement_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (t : ℕ) :
    channelIncrement f g lam X i t = fun ω ↦ scusumIncrement f g lam i (X i t ω) := by rfl
/-- Pointwise evaluation of `channelIncrement`. -/
@[simp] theorem channelIncrement_apply (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (t : ℕ) (ω : Ω) :
    channelIncrement f g lam X i t ω = scusumIncrement f g lam i (X i t ω) := by rfl
/-- `channelIncrement` is strongly measurable with respect to `obsFiltration X hX (t + 1)`. -/
theorem stronglyMeasurable_channelIncrement (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) (t : ℕ) :
    StronglyMeasurable[obsFiltration X hX (t + 1)] (channelIncrement f g lam X i t) :=
  ((measurable_scusumIncrement f g lam i).comp
    (measurable_obsFiltration_succ X hX i t)).stronglyMeasurable

/-- Channel-wise SCUSUM statistic `Z_i(n)` defined via `ProbabilityTheory.cusumProcess`. -/
noncomputable def channelScusum (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.cusumProcess (channelIncrement f g lam X i) n ω
/-- Definitional bridge from `channelScusum` to `ProbabilityTheory.cusumProcess`. -/
theorem channelScusum_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) :
    channelScusum f g lam X i = ProbabilityTheory.cusumProcess (channelIncrement f g lam X i) := by
  rfl
/-- At horizon `0`, `channelScusum` vanishes identically. -/
@[simp] theorem channelScusum_zero (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (ω : Ω) :
    channelScusum f g lam X i 0 ω = 0 := by rfl
/-- One-step recursion `Z_i(n + 1) = max (Z_i(n) + Y_i(X_{i, n})) 0` for `channelScusum`. -/
@[simp] theorem channelScusum_succ (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    channelScusum f g lam X i (n + 1) ω =
      max (channelScusum f g lam X i n ω + channelIncrement f g lam X i n ω) 0 := by rfl
/-- `channelScusum` is everywhere nonnegative. -/
theorem channelScusum_nonneg (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    0 ≤ channelScusum f g lam X i n ω := ProbabilityTheory.cusumProcess_nonneg _ n ω
/-- `channelScusum` is strongly adapted to `obsFiltration X hX`. -/
theorem stronglyAdapted_channelScusum (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) :
    StronglyAdapted (obsFiltration X hX) (channelScusum f g lam X i) :=
  ProbabilityTheory.stronglyAdapted_cusumProcess
    (stronglyMeasurable_channelIncrement f g lam X hX i)

/-- Repaired non-recursive suffix-sum representation of `channelScusum` for `1 ≤ n`. -/
theorem channelScusum_eq_max_zero_sup'_Ico (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    channelScusum f g lam X i n ω =
      max 0 ((Finset.Ico 0 n).sup' (Finset.nonempty_Ico.mpr hn)
        (fun k ↦ ∑ t ∈ Finset.Ico k n, channelIncrement f g lam X i t ω)) := by
  rw [channelScusum_def, ProbabilityTheory.cusumProcess_eq_sup'_sum_Ico]
  have hne : (Finset.Ico 0 n).Nonempty := Finset.nonempty_Ico.mpr hn
  have hset : Finset.range (n + 1) = insert n (Finset.Ico 0 n) := by
    rw [Finset.range_add_one, Nat.Ico_zero_eq_range]
  simpa only [hset, Finset.Ico_self, Finset.sum_empty] using Finset.sup'_insert hne
    (fun k ↦ ∑ t ∈ Finset.Ico k n, channelIncrement f g lam X i t ω) (b := n)

/-- For `0 < b` and `1 ≤ n`, `b ≤ Z_i(n)` iff the nonempty suffix-sum maximum is at least `b`. -/
theorem le_channelScusum_iff_le_sup'_Ico (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : 0 < b) (ω : Ω) :
    b ≤ channelScusum f g lam X i n ω ↔
      b ≤ (Finset.Ico 0 n).sup' (Finset.nonempty_Ico.mpr hn)
        (fun k ↦ ∑ t ∈ Finset.Ico k n, channelIncrement f g lam X i t ω) := by
  rw [channelScusum_eq_max_zero_sup'_Ico f g lam X i hn ω, le_max_iff]
  exact or_iff_right hb.not_ge

/-- Channel-wise SCUSUM stopping time `T_i(b) = inf {n ≥ 1 : b ≤ Z_i(n)}` in `WithTop ℕ`. -/
noncomputable def channelStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ channelScusum f g lam X i n ω})
/-- Definitional formula for `channelStoppingTime`. -/
theorem channelStoppingTime_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) (ω : Ω) :
    channelStoppingTime f g lam X i b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ channelScusum f g lam X i n ω}) := by
  rfl

private lemma natCast_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_some n]; rfl

/-- `channelStoppingTime` coincides with `hittingAfter (channelScusum ...) (Set.Ici b) 1`. -/
theorem channelStoppingTime_eq_hittingAfter (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) :
    channelStoppingTime f g lam X i b =
      MeasureTheory.hittingAfter (channelScusum f g lam X i) (Set.Ici b) 1 := by
  classical
  ext ω; rw [channelStoppingTime_def, hittingAfter_def]; simp only [mem_Ici]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ b ≤ channelScusum f g lam X i n ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- `channelStoppingTime f g lam X i b ω ≤ n` iff `Z_i(k) ≥ b` for some `1 ≤ k ≤ n`. -/
theorem channelStoppingTime_le_iff {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι} {b : ℝ} {n : ℕ} {ω : Ω} :
    channelStoppingTime f g lam X i b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ channelScusum f g lam X i k ω := by
  rw [channelStoppingTime_eq_hittingAfter, natCast_eq_some, hittingAfter_le_iff]
  simp [and_left_comm, and_assoc]

/-- `channelStoppingTime f g lam X i b ω = ⊤` iff `Z_i(n) < b` for all `n ≥ 1`. -/
theorem channelStoppingTime_eq_top_iff {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι} {b : ℝ} {ω : Ω} :
    channelStoppingTime f g lam X i b ω = ⊤ ↔ ∀ n, 1 ≤ n → channelScusum f g lam X i n ω < b := by
  rw [channelStoppingTime_eq_hittingAfter, hittingAfter_eq_top_iff]; simp

/-- Every `channelStoppingTime` is at least `1`. -/
theorem one_le_channelStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ channelStoppingTime f g lam X i b ω := by
  rw [channelStoppingTime_def]; refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, _⟩, rfl⟩; exact WithTop.coe_le_coe.mpr hn

/-- On `{channelStoppingTime ... ≠ ⊤}`, the stopped `channelScusum` statistic is at least `b`. -/
theorem stoppedValue_channelScusum_ge_of_ne_top {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ι → ℝ} {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι} {b : ℝ} {ω : Ω}
    (hne : channelStoppingTime f g lam X i b ω ≠ ⊤) :
    b ≤ stoppedValue (channelScusum f g lam X i) (channelStoppingTime f g lam X i b) ω := by
  rw [channelStoppingTime_eq_hittingAfter] at hne ⊢
  exact hittingAfter_mem_set_of_ne_top hne

/-- For `0 < b`, `channelStoppingTime` coincides with `ProbabilityTheory.cusumStoppingTime`. -/
theorem channelStoppingTime_eq_cusumStoppingTime_of_pos
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {b : ℝ} (hb : 0 < b) :
    channelStoppingTime f g lam X i b =
      ProbabilityTheory.cusumStoppingTime (channelIncrement f g lam X i) b := by
  ext ω
  rw [channelStoppingTime_def, ProbabilityTheory.cusumStoppingTime_def, ← channelScusum_def]
  congr 2; ext n; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro hle
  rcases eq_or_ne n 0 with rfl | hne
  · simp only [channelScusum_zero] at hle; linarith
  · exact Nat.one_le_iff_ne_zero.mpr hne

/-- `channelStoppingTime` is a stopping time with respect to `obsFiltration X hX`. -/
theorem isStoppingTime_channelStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) (b : ℝ) :
    IsStoppingTime (obsFiltration X hX) (channelStoppingTime f g lam X i b) := by
  rw [channelStoppingTime_eq_hittingAfter]
  exact (stronglyAdapted_channelScusum f g lam X hX i).adapted.isStoppingTime_hittingAfter
    measurableSet_Ici

/-- The `min-SCUSUM` stopping time `T(b) = ⨅ i : ι, T_i(b)`. -/
noncomputable def minScusumStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ i : ι, channelStoppingTime f g lam X i b ω
/-- Definitional formula for `minScusumStoppingTime`. -/
theorem minScusumStoppingTime_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) :
    minScusumStoppingTime f g lam X b ω = ⨅ i : ι, channelStoppingTime f g lam X i b ω := by rfl
/-- `minScusumStoppingTime` is bounded above by every channel's `channelStoppingTime`. -/
theorem minScusumStoppingTime_le_channelStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) (ω : Ω) :
    minScusumStoppingTime f g lam X b ω ≤ channelStoppingTime f g lam X i b ω := iInf_le _ i
/-- Every `minScusumStoppingTime` is at least `1`. -/
theorem one_le_minScusumStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ minScusumStoppingTime f g lam X b ω :=
  le_iInf fun i ↦ one_le_channelStoppingTime f g lam X i b ω

/-- Over `[Finite ι] [Nonempty ι]`, some channel `i` achieves `T_i(b) ω = T(b) ω`. -/
theorem exists_channel_eq_minScusumStoppingTime [Finite ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) :
    ∃ i : ι, channelStoppingTime f g lam X i b ω = minScusumStoppingTime f g lam X b ω :=
  exists_eq_ciInf_of_finite

/-- Over `[Finite ι] [Nonempty ι]`, when `T(b) ω ≠ ⊤`, some channel achieves `T_i(b) = T(b)` with
stopped SCUSUM value `Z_i(T(b)) ≥ b`. -/
theorem exists_channel_achieving_minScusumStoppingTime [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {ω : Ω}
    (hne : minScusumStoppingTime f g lam X b ω ≠ ⊤) :
    ∃ i : ι, channelStoppingTime f g lam X i b ω = minScusumStoppingTime f g lam X b ω ∧
      b ≤ stoppedValue (channelScusum f g lam X i) (minScusumStoppingTime f g lam X b) ω := by
  obtain ⟨i, hi⟩ := exists_channel_eq_minScusumStoppingTime f g lam X b ω
  refine ⟨i, hi, ?_⟩
  have hge := stoppedValue_channelScusum_ge_of_ne_top (hi.symm ▸ hne)
  change b ≤ channelScusum f g lam X i (channelStoppingTime f g lam X i b ω).untopA ω at hge
  change b ≤ channelScusum f g lam X i (minScusumStoppingTime f g lam X b ω).untopA ω
  rwa [← hi]

/-- Over `[Finite ι] [Nonempty ι]`, `T(b) ω ≤ t` iff `T_i(b) ω ≤ t` for some `i`. -/
theorem minScusumStoppingTime_le_iff [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {t : WithTop ℕ} {ω : Ω} :
    minScusumStoppingTime f g lam X b ω ≤ t ↔
      ∃ i : ι, channelStoppingTime f g lam X i b ω ≤ t := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦
    (minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω).trans hi⟩
  obtain ⟨i, hi⟩ := exists_channel_eq_minScusumStoppingTime f g lam X b ω
  exact ⟨i, hi.trans_le h⟩

/-- Over `[Finite ι] [Nonempty ι]`, `t < T(b) ω` iff `t < T_i(b) ω` for every `i`. -/
theorem lt_minScusumStoppingTime_iff [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {t : WithTop ℕ} {ω : Ω} :
    t < minScusumStoppingTime f g lam X b ω ↔
      ∀ i : ι, t < channelStoppingTime f g lam X i b ω := by
  rw [← not_le, minScusumStoppingTime_le_iff, not_exists]; simp only [not_le]

/-- `minScusumStoppingTime` is a stopping time for `obsFiltration X hX` over `[Finite ι]`. -/
theorem isStoppingTime_minScusumStoppingTime [Finite ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (b : ℝ) :
    IsStoppingTime (obsFiltration X hX) (minScusumStoppingTime f g lam X b) := by
  intro n
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have heq : {ω | minScusumStoppingTime f g lam X b ω ≤ WithTop.some n} = ∅ := by
      ext ω; simp [minScusumStoppingTime_def, ← natCast_eq_some]
    rw [heq]; exact @MeasurableSet.empty _ (obsFiltration X hX n)
  · have heq : {ω | minScusumStoppingTime f g lam X b ω ≤ WithTop.some n} =
        ⋃ i : ι, {ω | channelStoppingTime f g lam X i b ω ≤ WithTop.some n} := by
      ext ω; simp [← natCast_eq_some, minScusumStoppingTime_le_iff]
    rw [heq]
    exact @MeasurableSet.iUnion _ _ (obsFiltration X hX n) _ _ fun i ↦
      isStoppingTime_channelStoppingTime f g lam X hX i b n

/-! ### Fault-identification rule, alignment, and canonical tie-breaking construction -/

/-- `D : Ω → ι` is a valid `min-SCUSUM` diagnosis rule (`D ∈ argmax_{k ∈ ι} Z_k(T(b))`) if on
`{T(b) ≠ ⊤}`, `D ω` maximizes the stopped SCUSUM statistic `Z_k(T(b))` over all `k ∈ ι`. -/
def IsMinScusumDiagnosis (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (D : Ω → ι) : Prop :=
  ∀ ω, minScusumStoppingTime f g lam X b ω ≠ ⊤ →
    ∀ k : ι,
      stoppedValue (channelScusum f g lam X k) (minScusumStoppingTime f g lam X b) ω ≤
        stoppedValue (channelScusum f g lam X (D ω)) (minScusumStoppingTime f g lam X b) ω
/-- Definitional unfolding of `IsMinScusumDiagnosis`. -/
theorem isMinScusumDiagnosis_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (D : Ω → ι) :
    IsMinScusumDiagnosis f g lam X b D = (∀ ω, minScusumStoppingTime f g lam X b ω ≠ ⊤ →
      ∀ k : ι, stoppedValue (channelScusum f g lam X k) (minScusumStoppingTime f g lam X b) ω ≤
        stoppedValue (channelScusum f g lam X (D ω)) (minScusumStoppingTime f g lam X b) ω) := by
  rfl
/-- Characterization of `IsMinScusumDiagnosis`. -/
@[simp] theorem isMinScusumDiagnosis_iff (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (D : Ω → ι) :
    IsMinScusumDiagnosis f g lam X b D ↔ ∀ ω, minScusumStoppingTime f g lam X b ω ≠ ⊤ →
      ∀ k : ι, stoppedValue (channelScusum f g lam X k) (minScusumStoppingTime f g lam X b) ω ≤
        stoppedValue (channelScusum f g lam X (D ω)) (minScusumStoppingTime f g lam X b) ω := by
  rfl

/-- On `{T(b) ≠ ⊤}`, any `IsMinScusumDiagnosis` satisfies `b ≤ Z_{D(ω)}(T(b))(ω)`. -/
theorem IsMinScusumDiagnosis.threshold_le_stoppedValue [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) {ω : Ω}
    (hne : minScusumStoppingTime f g lam X b ω ≠ ⊤) :
    b ≤ stoppedValue (channelScusum f g lam X (D ω)) (minScusumStoppingTime f g lam X b) ω := by
  obtain ⟨i, _, hbi⟩ := exists_channel_achieving_minScusumStoppingTime hne
  exact hbi.trans (hD ω hne i)

/-- Detection-identification alignment: on `{T(b) ≠ ⊤}`, `T_{D(ω)}(b)(ω) = T(b)(ω)`. -/
theorem IsMinScusumDiagnosis.channelStoppingTime_eq [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) {ω : Ω}
    (hne : minScusumStoppingTime f g lam X b ω ≠ ⊤) :
    channelStoppingTime f g lam X (D ω) b ω = minScusumStoppingTime f g lam X b ω := by
  refine le_antisymm ?_ (minScusumStoppingTime_le_channelStoppingTime f g lam X (D ω) b ω)
  have hge := hD.threshold_le_stoppedValue hne
  have h1 := one_le_minScusumStoppingTime f g lam X b ω
  lift minScusumStoppingTime f g lam X b ω to ℕ using hne with n hn
  have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ h1)
  have hzn : b ≤ channelScusum f g lam X (D ω) n ω := by
    change b ≤ channelScusum f g lam X (D ω) (minScusumStoppingTime f g lam X b ω).untopA ω at hge
    rwa [← hn] at hge
  exact channelStoppingTime_le_iff.mpr ⟨n, hn1, le_rfl, hzn⟩

/-- On `{T(b) ≠ ⊤}` with `D ω = i`, channel `i` stops no later than any channel `j`. -/
theorem IsMinScusumDiagnosis.channelStoppingTime_le_of_eq [Finite ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) {ω : Ω}
    (hne : minScusumStoppingTime f g lam X b ω ≠ ⊤) {i : ι} (hDi : D ω = i) (j : ι) :
    channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω := by
  rw [← hDi, hD.channelStoppingTime_eq hne]
  exact minScusumStoppingTime_le_channelStoppingTime f g lam X j b ω

private noncomputable def argMaxSet [Fintype ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : Finset ι := by
  classical
  exact Finset.univ.filter fun k : ι ↦ channelScusum f g lam X k n ω =
    Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ channelScusum f g lam X j n ω)

private lemma mem_argMaxSet_iff [Fintype ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) (k : ι) :
    k ∈ argMaxSet f g lam X n ω ↔ channelScusum f g lam X k n ω =
      Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ channelScusum f g lam X j n ω) := by
  classical
  unfold argMaxSet
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))

private lemma argMaxSet_nonempty [Fintype ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    (argMaxSet f g lam X n ω).Nonempty := by
  obtain ⟨k, _, hkm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : ι ↦ channelScusum f g lam X j n ω)
  exact ⟨k, (mem_argMaxSet_iff f g lam X n ω k).mpr hkm.symm⟩

private noncomputable def argMaxChannel [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : ι :=
  (argMaxSet f g lam X n ω).min' (argMaxSet_nonempty f g lam X n ω)

private lemma channelScusum_le_argMaxChannel [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) (k : ι) :
    channelScusum f g lam X k n ω ≤ channelScusum f g lam X (argMaxChannel f g lam X n ω) n ω := by
  have hmem := Finset.min'_mem (argMaxSet f g lam X n ω) (argMaxSet_nonempty f g lam X n ω)
  rw [argMaxChannel, (mem_argMaxSet_iff f g lam X n ω _).mp hmem]
  exact Finset.le_sup' (fun j : ι ↦ channelScusum f g lam X j n ω) (Finset.mem_univ k)

private lemma argMaxChannel_eq_iff [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) (i : ι) :
    argMaxChannel f g lam X n ω = i ↔
      (∀ k : ι, channelScusum f g lam X k n ω ≤ channelScusum f g lam X i n ω) ∧
        (∀ k : ι, k < i → channelScusum f g lam X k n ω < channelScusum f g lam X i n ω) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ channelScusum f g lam X j n ω)
  have hmem0 := Finset.min'_mem (argMaxSet f g lam X n ω) (argMaxSet_nonempty f g lam X n ω)
  have hM0 : channelScusum f g lam X (argMaxChannel f g lam X n ω) n ω = M :=
    (mem_argMaxSet_iff f g lam X n ω _).mp hmem0
  constructor
  · rintro rfl
    refine ⟨fun k ↦ channelScusum_le_argMaxChannel f g lam X n ω k, fun k hlt ↦ ?_⟩
    have hk_le : channelScusum f g lam X k n ω ≤ M :=
      Finset.le_sup' (fun j : ι ↦ channelScusum f g lam X j n ω) (Finset.mem_univ k)
    have hk_ne : channelScusum f g lam X k n ω ≠ M := fun hEq ↦
      not_le_of_gt hlt (Finset.min'_le (argMaxSet f g lam X n ω) k
        ((mem_argMaxSet_iff f g lam X n ω k).mpr hEq))
    exact hM0 ▸ lt_of_le_of_ne hk_le hk_ne
  · rintro ⟨hle_all, hlt_prev⟩
    have hiM : channelScusum f g lam X i n ω = M :=
      le_antisymm (Finset.le_sup' (fun j : ι ↦ channelScusum f g lam X j n ω) (Finset.mem_univ i))
        (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ hle_all k)
    have hiS : i ∈ argMaxSet f g lam X n ω := (mem_argMaxSet_iff f g lam X n ω i).mpr hiM
    refine le_antisymm (Finset.min'_le _ i hiS) ?_
    by_contra hnot
    exact (hlt_prev _ (lt_of_not_ge hnot)).ne (hM0.trans hiM.symm)

/-- Explicit adapted `min-SCUSUM` diagnosis rule breaking ties by the smallest index in `ι`. -/
noncomputable def minScusumDiagnosis [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) : ι :=
  stoppedValue (argMaxChannel f g lam X) (minScusumStoppingTime f g lam X b) ω

/-- Characterization of `minScusumDiagnosis` on `{T(b) = n}` via deterministic tie-breaking. -/
theorem minScusumDiagnosis_eq_iff_of_eq_coe [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {b : ℝ} {n : ℕ} {ω : Ω}
    (hn : minScusumStoppingTime f g lam X b ω = (n : WithTop ℕ)) (i : ι) :
    minScusumDiagnosis f g lam X b ω = i ↔
      (∀ k : ι, channelScusum f g lam X k n ω ≤ channelScusum f g lam X i n ω) ∧
        (∀ k : ι, k < i → channelScusum f g lam X k n ω < channelScusum f g lam X i n ω) := by
  have hval : minScusumDiagnosis f g lam X b ω = argMaxChannel f g lam X n ω := by
    change argMaxChannel f g lam X (minScusumStoppingTime f g lam X b ω).untopA ω = _
    rw [hn]; rfl
  rw [hval, argMaxChannel_eq_iff]

/-- `minScusumDiagnosis` satisfies `IsMinScusumDiagnosis`. -/
theorem isMinScusumDiagnosis_minScusumDiagnosis [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    IsMinScusumDiagnosis f g lam X b (minScusumDiagnosis f g lam X b) := by
  intro ω hne k
  lift minScusumStoppingTime f g lam X b ω to ℕ using hne with n hn
  change channelScusum f g lam X k (minScusumStoppingTime f g lam X b ω).untopA ω ≤
    channelScusum f g lam X (minScusumDiagnosis f g lam X b ω)
      (minScusumStoppingTime f g lam X b ω).untopA ω
  have hD : minScusumDiagnosis f g lam X b ω = argMaxChannel f g lam X n ω := by
    change argMaxChannel f g lam X (minScusumStoppingTime f g lam X b ω).untopA ω = _
    rw [← hn]; rfl
  rw [← hn, hD]
  exact channelScusum_le_argMaxChannel f g lam X n ω k

/-- `(minScusumStoppingTime, minScusumDiagnosis)` satisfies `IsSequentialDiagnosis`. -/
theorem isSequentialDiagnosis_minScusum [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (b : ℝ) :
    IsSequentialDiagnosis X hX (minScusumStoppingTime f g lam X b)
      (minScusumDiagnosis f g lam X b) := by
  have hT := isStoppingTime_minScusumStoppingTime f g lam X hX b
  rw [isSequentialDiagnosis_iff]
  refine ⟨hT, fun n i ↦ ?_⟩
  have heq : {ω | minScusumStoppingTime f g lam X b ω = (n : WithTop ℕ) ∧
      minScusumDiagnosis f g lam X b ω = i} =
      {ω | minScusumStoppingTime f g lam X b ω = (n : WithTop ℕ)} ∩
        ((⋂ k : ι, {ω | channelScusum f g lam X k n ω ≤ channelScusum f g lam X i n ω}) ∩
          ⋂ (k : ι) (_ : k < i),
            {ω | channelScusum f g lam X k n ω < channelScusum f g lam X i n ω}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun hn ↦ minScusumDiagnosis_eq_iff_of_eq_coe hn i
  rw [heq]
  have hmZ : ∀ k : ι, Measurable[obsFiltration X hX n] (channelScusum f g lam X k n) :=
    fun k ↦ (stronglyAdapted_channelScusum f g lam X hX k n).measurable
  exact (hT.measurableSet_eq n).inter
    ((MeasurableSet.iInter fun k ↦ measurableSet_le (hmZ k) (hmZ i)).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hmZ k) (hmZ i)))

end MinScusum

/-! ### Fisher-divergence drift consistency of SCUSUM increments -/

section Consistency

private lemma integrable_and_integral_scoreDiff_of_map {ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin m)}
    {r : EuclideanSpace ℝ (Fin m) → ℝ} {i : ι} (hY : Measurable Y)
    (hmap : P.map Y = densityMeasure r)
    (hrf : InformationTheory.HasHyvarinenRegularity r (f i))
    (hrg : InformationTheory.HasHyvarinenRegularity r (g i)) :
    Integrable (fun ω ↦ scoreDiff f g i (Y ω)) P ∧
      ∫ ω, scoreDiff f g i (Y ω) ∂P =
        InformationTheory.fisherDivergence r (f i) -
          InformationTheory.fisherDivergence r (g i) := by
  have hr_meas : Measurable r := hrf.contDiff_p.continuous.measurable
  have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ (hrf.pos_p x).le
  have hint_mul : Integrable (fun x ↦ scoreDiff f g i x * r x) volume := by
    have heq : (fun x ↦ scoreDiff f g i x * r x) =
        fun x ↦ InformationTheory.hyvarinenScore (f i) x * r x -
          InformationTheory.hyvarinenScore (g i) x * r x := by ext x; simp [sub_mul]
    rw [heq]; exact hrf.integrable_hyvarinenScore_mul.sub hrg.integrable_hyvarinenScore_mul
  have hint_dens : Integrable (scoreDiff f g i) (densityMeasure r) :=
    (integrable_densityMeasure_iff hr_meas hr_nn).mpr hint_mul
  have hint_P : Integrable (fun ω ↦ scoreDiff f g i (Y ω)) P := by
    rw [← hmap] at hint_dens
    exact (integrable_map_measure hint_dens.aestronglyMeasurable hY.aemeasurable).mp hint_dens
  refine ⟨hint_P, ?_⟩
  rw [← integral_map hY.aemeasurable (measurable_scoreDiff f g i).aestronglyMeasurable, hmap,
    integral_densityMeasure hr_meas hr_nn]
  exact InformationTheory.integral_hyvarinenScore_diff hrf hrg

variable {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

/-- Pre-change integrability of `scoreDiff f g i (X i t ·)` under `P_inf`. -/
theorem integrable_scoreDiff_inf (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    Integrable (fun ω ↦ scoreDiff f g i (X i t ω)) P_inf :=
  (integrable_and_integral_scoreDiff_of_map (hM.measurable_obs i t) (hM.map_inf i t) hff hfg).1

/-- Pre-change integrability of `channelIncrement f g lam X i t` under `P_inf`. -/
theorem integrable_channelIncrement_inf (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι} (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    Integrable (channelIncrement f g lam X i t) P_inf :=
  (integrable_scoreDiff_inf hM hff hfg t).const_mul (lam i)

/-- Pre-change negative Fisher-divergence drift `E_∞[U_i(X_{i, t})] = -D_F(f_i ‖ g_i)`. -/
theorem integral_scoreDiff_inf (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    ∫ ω, scoreDiff f g i (X i t ω) ∂P_inf = -InformationTheory.fisherDivergence (f i) (g i) := by
  simpa using (integrable_and_integral_scoreDiff_of_map
    (hM.measurable_obs i t) (hM.map_inf i t) hff hfg).2

/-- Pre-change negative drift `E_∞[Y_i(X_{i, t})] = -λ_i * D_F(f_i ‖ g_i)`. -/
theorem integral_channelIncrement_inf (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι} (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    ∫ ω, channelIncrement f g lam X i t ω ∂P_inf =
      -lam i * InformationTheory.fisherDivergence (f i) (g i) := by
  simp only [channelIncrement_apply, scusumIncrement_apply]
  rw [integral_const_mul, integral_scoreDiff_inf hM hff hfg t]; ring

/-- Strict negativity of the pre-change SCUSUM increment drift when `0 < λ_i` and `0 < D_F`. -/
theorem integral_channelIncrement_inf_neg (hM : IsChangePointFamily f g X P_inf P_cp)
    {lam : ι → ℝ} {i : ι} (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (t : ℕ) :
    ∫ ω, channelIncrement f g lam X i t ω ∂P_inf < 0 := by
  rw [integral_channelIncrement_inf hM lam hff hfg t]; nlinarith

/-- Off-target post-change integrability of `scoreDiff` under `postChangeMeasure P_cp j`. -/
theorem integrable_scoreDiff_postChange_of_ne (hM : IsChangePointFamily f g X P_inf P_cp)
    {i j : ι} (hij : i ≠ j) (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    Integrable (fun ω ↦ scoreDiff f g i (X i t ω)) (postChangeMeasure P_cp j) :=
  (integrable_and_integral_scoreDiff_of_map (hM.measurable_obs i t)
    (hM.map_postChange_of_ne hij t) hff hfg).1

/-- Off-target post-change drift `E_j[U_i(X_{i, t})] = -D_F(f_i ‖ g_i)` for `i ≠ j`. -/
theorem integral_scoreDiff_postChange_of_ne (hM : IsChangePointFamily f g X P_inf P_cp)
    {i j : ι} (hij : i ≠ j) (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    ∫ ω, scoreDiff f g i (X i t ω) ∂(postChangeMeasure P_cp j) =
      -InformationTheory.fisherDivergence (f i) (g i) := by
  simpa using (integrable_and_integral_scoreDiff_of_map
    (hM.measurable_obs i t) (hM.map_postChange_of_ne hij t) hff hfg).2

/-- Off-target post-change drift `E_j[Y_i(X_{i, t})] = -λ_i * D_F(f_i ‖ g_i)` for `i ≠ j`. -/
theorem integral_channelIncrement_postChange_of_ne (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i)) (t : ℕ) :
    ∫ ω, channelIncrement f g lam X i t ω ∂(postChangeMeasure P_cp j) =
      -lam i * InformationTheory.fisherDivergence (f i) (g i) := by
  simp only [channelIncrement_apply, scusumIncrement_apply]
  rw [integral_const_mul, integral_scoreDiff_postChange_of_ne hM hij hff hfg t]; ring

/-- Post-change integrability of `scoreDiff` under `postChangeMeasure P_cp i`. -/
theorem integrable_scoreDiff_postChange_self (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i)) (t : ℕ) :
    Integrable (fun ω ↦ scoreDiff f g i (X i t ω)) (postChangeMeasure P_cp i) :=
  (integrable_and_integral_scoreDiff_of_map (hM.measurable_obs i t)
    (hM.map_postChange_self i t) hgf hgg).1

/-- Post-change integrability of `channelIncrement` under `postChangeMeasure P_cp i`. -/
theorem integrable_channelIncrement_postChange_self (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι} (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i)) (t : ℕ) :
    Integrable (channelIncrement f g lam X i t) (postChangeMeasure P_cp i) :=
  (integrable_scoreDiff_postChange_self hM hgf hgg t).const_mul (lam i)

/-- Post-change positive Fisher-divergence drift `E_i[U_i(X_{i, t})] = D_F(g_i ‖ f_i)`. -/
theorem integral_scoreDiff_postChange_self (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i)) (t : ℕ) :
    ∫ ω, scoreDiff f g i (X i t ω) ∂(postChangeMeasure P_cp i) =
      InformationTheory.fisherDivergence (g i) (f i) := by
  simpa using (integrable_and_integral_scoreDiff_of_map
    (hM.measurable_obs i t) (hM.map_postChange_self i t) hgf hgg).2

/-- Post-change positive drift `E_i[Y_i(X_{i, t})] = λ_i * D_F(g_i ‖ f_i)`. -/
theorem integral_channelIncrement_postChange_self (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι} (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i)) (t : ℕ) :
    ∫ ω, channelIncrement f g lam X i t ω ∂(postChangeMeasure P_cp i) =
      lam i * InformationTheory.fisherDivergence (g i) (f i) := by
  simp only [channelIncrement_apply, scusumIncrement_apply]
  rw [integral_const_mul, integral_scoreDiff_postChange_self hM hgf hgg t]

/-- Strict positivity of the post-change SCUSUM increment drift when `0 < λ_i` and `0 < D_F`. -/
theorem integral_channelIncrement_postChange_self_pos
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ} {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (t : ℕ) :
    0 < ∫ ω, channelIncrement f g lam X i t ω ∂(postChangeMeasure P_cp i) := by
  rw [integral_channelIncrement_postChange_self hM lam hgf hgg t]; exact mul_pos hlam hDF

end Consistency

end Papers.arxiv_2511_03967
