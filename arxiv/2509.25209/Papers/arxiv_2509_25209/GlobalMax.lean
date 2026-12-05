module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.Defs

/-!
# Globally Optimal Recovery of the Function Maximum

This module formalizes Section 3.2 (Theorem 4 and Theorem 5)
of Simon Foucart, *"Learning the Maximum of a Hölder Function from Inexact Data"*
(`arXiv:2509.25209v1`), establishing globally optimal recovery maps for `max[f]` under
inhomogeneous and uniform noise bounds as well as the comparison `Δ^loc(y) ≤ Δ^glo(y)`.

## Main declarations

* `Papers.arxiv_2509_25209.inhomMaxRecovery`, `Papers.arxiv_2509_25209.thmGloMax2`,
  `Papers.arxiv_2509_25209.thmGloMax2_iInf`,
  `egwce_inhomMaxRecovery_le`: globally optimal recovery map `Δ̃(y)` for `max[f]`
  under inhomogeneous noise bounds `ε = (ε_1, ..., ε_M)` (Theorem 5).
* `Papers.arxiv_2509_25209.globalMaxRecovery`, `Papers.arxiv_2509_25209.thmGloMax`,
  `Papers.arxiv_2509_25209.thmGloMax_sInf`, `Papers.arxiv_2509_25209.thmGloMax_iInf`: exact
  global optimality of `Δ^glo(y) = max_m y_m + (1/2) max[U]` under uniform noise `ε_m = ε₀`
  (Theorem 4).
* `Papers.arxiv_2509_25209.localRecoveryPoint_max_le_globalMaxRecovery`: inequality
  `Δ^loc(y) ≤ Δ^glo(y)` (`OR_Max_final.tex`, line 1028, Figure 1(b)).
* `Papers.arxiv_2509_25209.thmGloMax2_witness`, `Papers.arxiv_2509_25209.thmGloMax_witness`:
  non-degenerate joint-hypothesis witnesses.
-/

public section

open Filter Set Metric
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section MaximumQOI

private theorem maxVal_lowerBoundFun_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    BoundedFun.maxVal
      (BoundedFun.ofHolder hα0 (lowerBoundFun_holderWith sites hα1 ε 0)) =
      -(Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) := by
  have : Nonempty X := ⟨sites 0⟩
  let l₀ := BoundedFun.ofHolder hα0 (lowerBoundFun_holderWith sites hα1 ε 0)
  let εMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
  apply le_antisymm
  · refine BoundedFun.maxVal_le l₀ fun x ↦ ?_
    change lowerBoundFun sites α ε 0 x ≤ -εMin
    refine lowerBoundFun_le sites α ε 0 x fun m ↦ ?_
    have hεm : εMin ≤ (ε m : ℝ) := Finset.inf'_le (fun k ↦ (ε k : ℝ)) (Finset.mem_univ m)
    have hdist : 0 ≤ dist x (sites m) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    simp only [Pi.zero_apply]; linarith
  · obtain ⟨m₀, _, hm₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin M ↦ (ε m : ℝ))
    have hle := BoundedFun.le_maxVal l₀ (sites m₀)
    have hpt := le_lowerBoundFun sites α ε 0 (sites m₀) m₀
    rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα0.ne')] at hpt
    simp only [Pi.zero_apply, zero_sub, sub_zero] at hpt
    have hval : l₀ (sites m₀) = lowerBoundFun sites α ε 0 (sites m₀) := rfl
    linarith [show εMin = (ε m₀ : ℝ) from hm₀]

/-- The global maximum recovery map
`\tilde{Δ}(y) = max_m y_m + (1/2) max[u_{0,ε}] - (1/2) max_m ε_m`
for general (inhomogeneous) noise bounds `ε = (ε_1, ..., ε_M)` (Theorem 5). -/
@[expose] noncomputable def inhomMaxRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty y) +
    (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) -
    (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ))

theorem inhomMaxRecovery_pointwise_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ)
    (he : e ∈ noiseBox ε) :
    ‖BoundedFun.maxVal (BoundedFun.ofHolder hα0 hf) -
      inhomMaxRecovery sites α hα0 hα1 ε (evalAt sites f + e)‖ ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
      (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) := by
  have : Nonempty X := ⟨sites 0⟩
  let u₀ := zeroDataUpperBoundedFun sites hα0 hα1 ε
  let εMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
  let y : Fin M → ℝ := evalAt sites f + e
  let yMax : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  let fb := BoundedFun.ofHolder hα0 hf
  have hcons : IsDataConsistent sites ε y f := fun m ↦ by simp [y, he m]
  have hlow : yMax - εMax ≤ BoundedFun.maxVal fb := by
    have hy_le : yMax ≤ BoundedFun.maxVal fb + εMax := by
      refine Finset.sup'_le Finset.univ_nonempty y fun m _ ↦ ?_
      have hem : e m ≤ εMax :=
        (abs_le.mp (he m)).2.trans (Finset.le_sup' (fun k ↦ (ε k : ℝ)) (Finset.mem_univ m))
      have hfbm : f (sites m) ≤ BoundedFun.maxVal fb := BoundedFun.le_maxVal fb (sites m)
      change f (sites m) + e m ≤ BoundedFun.maxVal fb + εMax; linarith
    linarith
  have hhigh : BoundedFun.maxVal fb ≤ yMax + BoundedFun.maxVal u₀ := by
    refine BoundedFun.maxVal_le fb fun x ↦ ?_
    have hx_ub : f x ≤ upperBoundFun sites α ε y x := le_upperBoundFun_of_consistent hf hcons x
    have hub_le : upperBoundFun sites α ε y x ≤ yMax + zeroDataUpperFun sites α ε x := by
      rw [zeroDataUpperFun_def, ← sub_le_iff_le_add']
      refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
      have hym : y m ≤ yMax := Finset.le_sup' y (Finset.mem_univ m)
      linarith [upperBoundFun_le sites α ε y x m]
    have hu₀_le : zeroDataUpperFun sites α ε x ≤ BoundedFun.maxVal u₀ :=
      (zeroDataUpperBoundedFun_apply sites hα0 hα1 ε x).symm.trans_le (BoundedFun.le_maxVal u₀ x)
    change f x ≤ yMax + BoundedFun.maxVal u₀; linarith
  rw [Real.norm_eq_abs, abs_le]
  change -((1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (1 / 2 : ℝ) * εMax) ≤
      BoundedFun.maxVal fb - (yMax + (1 / 2 : ℝ) * BoundedFun.maxVal u₀ -
        (1 / 2 : ℝ) * εMax) ∧
    BoundedFun.maxVal fb - (yMax + (1 / 2 : ℝ) * BoundedFun.maxVal u₀ -
        (1 / 2 : ℝ) * εMax) ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (1 / 2 : ℝ) * εMax
  refine ⟨?_, ?_⟩ <;> linarith

private lemma thmGloMax2_lower_egwce {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Δ : (Fin M → ℝ) → ℝ) :
    ENNReal.ofReal
      ((1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
        (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ))) ≤
      egwce sites α hα0 ε BoundedFun.maxVal Δ := by
  let u₀ := zeroDataUpperBoundedFun sites hα0 hα1 ε
  let l₀ := BoundedFun.ofHolder hα0 (lowerBoundFun_holderWith sites hα1 ε 0)
  let εMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)
  have heu : -evalAt sites (zeroDataUpperFun sites α ε) ∈ noiseBox ε := fun m ↦ by
    simpa using zeroDataUpperFun_consistent sites hα0 ε m
  have h1 : ENNReal.ofReal |BoundedFun.maxVal u₀ - Δ 0| ≤
      egwce sites α hα0 ε BoundedFun.maxVal Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε BoundedFun.maxVal Δ
      (zeroDataUpperFun_holderWith sites hα1 ε) heu
    rwa [add_neg_cancel, Real.norm_eq_abs] at hmem
  have hel : -evalAt sites (lowerBoundFun sites α ε 0) ∈ noiseBox ε := fun m ↦ by
    simpa using lowerBoundFun_consistent (y := 0) hα0
      (HolderWith.zero (C := 1) (r := α)) (fun _ ↦ by simp) m
  have h2 : ENNReal.ofReal |BoundedFun.maxVal l₀ - Δ 0| ≤
      egwce sites α hα0 ε BoundedFun.maxVal Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε BoundedFun.maxVal Δ
      (lowerBoundFun_holderWith sites hα1 ε 0) hel
    rwa [add_neg_cancel, Real.norm_eq_abs] at hmem
  have hlmax : BoundedFun.maxVal l₀ = -εMin := maxVal_lowerBoundFun_zero sites hα0 hα1 ε
  have hdiff : 2 * ((1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (1 / 2 : ℝ) * εMin) ≤
      |BoundedFun.maxVal u₀ - Δ 0| + |BoundedFun.maxVal l₀ - Δ 0| := by
    linarith [le_abs_self (BoundedFun.maxVal u₀ - Δ 0),
      neg_le_abs (BoundedFun.maxVal l₀ - Δ 0)]
  have hed : 2 * ENNReal.ofReal ((1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (1 / 2 : ℝ) * εMin) ≤
      2 * egwce sites α hα0 ε BoundedFun.maxVal Δ := by
    have hofReal := ENNReal.ofReal_le_ofReal hdiff
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hofReal
    calc 2 * ENNReal.ofReal ((1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (1 / 2 : ℝ) * εMin)
        ≤ ENNReal.ofReal |BoundedFun.maxVal u₀ - Δ 0| +
            ENNReal.ofReal |BoundedFun.maxVal l₀ - Δ 0| := hofReal
      _ ≤ egwce sites α hα0 ε BoundedFun.maxVal Δ +
            egwce sites α hα0 ε BoundedFun.maxVal Δ := add_le_add h1 h2
      _ = 2 * egwce sites α hα0 ε BoundedFun.maxVal Δ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp hed

/-- Two-sided global worst-case error bounds for recovering `max[f]` under inhomogeneous
noise bounds `ε` (Theorem 5, `OR_Max_final.tex`, lines 1033–1051). -/
theorem thmGloMax2 {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    (∀ Δ : (Fin M → ℝ) → ℝ, BddAbove (gwceSet sites α hα0 ε BoundedFun.maxVal Δ) →
      (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
      (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) ≤
        gwce sites α hα0 ε BoundedFun.maxVal Δ) ∧
    gwce sites α hα0 ε BoundedFun.maxVal (inhomMaxRecovery sites α hα0 hα1 ε) ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
      (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) := by
  refine ⟨?_, gwce_le_of_forall sites α hα0 ε BoundedFun.maxVal _
    (inhomMaxRecovery_pointwise_le sites hα0 hα1 ε)⟩
  intro Δ hbdd
  have hed := thmGloMax2_lower_egwce sites hα0 hα1 ε Δ
  rw [← ofReal_gwce_eq_egwce hbdd] at hed
  have hnonneg : 0 ≤ gwce sites α hα0 ε BoundedFun.maxVal Δ := by
    obtain ⟨_, ⟨f, hf, e, he, rfl⟩⟩ := gwceSet_nonempty sites α hα0 ε BoundedFun.maxVal Δ
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨f, hf, e, he, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hed

/-- Extended-real lower bound in `thmGloMax2` without `BddAbove` assumptions. -/
theorem bddAbove_gwceSet_inhomMaxRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    BddAbove
      (gwceSet sites α hα0 ε BoundedFun.maxVal (inhomMaxRecovery sites α hα0 hα1 ε)) :=
  ⟨(1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
    (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)),
    fun _ ⟨f, hf, e, he, h⟩ ↦ h ▸ inhomMaxRecovery_pointwise_le sites hα0 hα1 ε f hf e he⟩

theorem egwce_inhomMaxRecovery_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    egwce sites α hα0 ε BoundedFun.maxVal (inhomMaxRecovery sites α hα0 hα1 ε) ≤
      ENNReal.ofReal
        ((1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
          (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ))) :=
  egwce_le_of_forall sites α hα0 ε BoundedFun.maxVal _
    (inhomMaxRecovery_pointwise_le sites hα0 hα1 ε)

theorem thmGloMax2_iInf {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    ENNReal.ofReal
      ((1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
        (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ))) ≤
      ⨅ Δ : (Fin M → ℝ) → ℝ, egwce sites α hα0 ε BoundedFun.maxVal Δ :=
  le_iInf fun Δ ↦ thmGloMax2_lower_egwce sites hα0 hα1 ε Δ

/-- The globally optimal maximum recovery map `Δ^glo(y) = max_m y_m + (1/2) max[U]`
for uniform noise level `ε_m = ε₀` (Theorem 4). -/
@[expose] noncomputable def globalMaxRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (y : Fin M → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty y) +
    (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1)

private theorem maxVal_zeroDataUpperFun_const {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀)) =
      (ε₀ : ℝ) + BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) := by
  have : Nonempty X := ⟨sites 0⟩
  let uε := zeroDataUpperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀)
  let u₀ := fillBoundedFun sites hα0 hα1
  have hpt : ∀ x : X, uε x = (ε₀ : ℝ) + u₀ x := by
    intro x
    rw [zeroDataUpperBoundedFun_apply, fillBoundedFun_apply, fillEnvelope_def,
      zeroDataUpperFun_def]
    apply le_antisymm
    · rw [← sub_le_iff_le_add']
      refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
      have hm := Finset.inf'_le (fun k : Fin M ↦ ((ε₀ : ℝ) + dist x (sites k) ^ (α : ℝ)))
        (Finset.mem_univ m)
      linarith
    · refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
      have hm := Finset.inf'_le (fun k : Fin M ↦ dist x (sites k) ^ (α : ℝ))
        (Finset.mem_univ m)
      linarith
  apply le_antisymm
  · refine BoundedFun.maxVal_le uε fun x ↦ ?_; rw [hpt x]; linarith [BoundedFun.le_maxVal u₀ x]
  · have hle : BoundedFun.maxVal u₀ ≤ BoundedFun.maxVal uε - (ε₀ : ℝ) := by
      refine BoundedFun.maxVal_le u₀ fun x ↦ ?_
      have hx := BoundedFun.le_maxVal uε x; rw [hpt x] at hx; linarith
    linarith

private lemma inhomMaxRecovery_const_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    inhomMaxRecovery sites α hα0 hα1 (fun _ ↦ ε₀) = globalMaxRecovery sites α hα0 hα1 := by
  ext y
  change (Finset.univ.sup' Finset.univ_nonempty y) +
      (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀)) -
      (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin M ↦ (ε₀ : ℝ)) =
    (Finset.univ.sup' Finset.univ_nonempty y) +
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1)
  rw [maxVal_zeroDataUpperFun_const sites hα0 hα1 ε₀,
    Finset.sup'_const Finset.univ_nonempty (ε₀ : ℝ)]
  ring

theorem bddAbove_gwceSet_globalMaxRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    BddAbove
      (gwceSet sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal (globalMaxRecovery sites α hα0 hα1)) := by
  refine ⟨(1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀, ?_⟩
  rintro _ ⟨f, hf, e, he, rfl⟩
  have hpt := inhomMaxRecovery_pointwise_le sites hα0 hα1 (fun _ ↦ ε₀) f hf e he
  rw [inhomMaxRecovery_const_eq, maxVal_zeroDataUpperFun_const,
    Finset.sup'_const Finset.univ_nonempty (ε₀ : ℝ)] at hpt
  linarith

/-- Exact global optimality of `Δ^glo(y) = max_m y_m + (1/2) max[U]` for recovering `max[f]`
under uniform noise bounds `ε_m = ε₀` (Theorem 4, `OR_Max_final.tex`, lines 995–1011). -/
theorem thmGloMax {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    (∀ Δ : (Fin M → ℝ) → ℝ,
      BddAbove (gwceSet sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) →
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ ≤
        gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) ∧
    gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal (globalMaxRecovery sites α hα0 hα1) =
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ := by
  let ε : Fin M → ℝ≥0 := fun _ ↦ ε₀
  obtain ⟨hlo2, hhi2⟩ := thmGloMax2 sites hα0 hα1 ε
  have hmaxu := maxVal_zeroDataUpperFun_const sites hα0 hα1 ε₀
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun m : Fin M ↦ (ε m : ℝ)) = ε₀ :=
    Finset.inf'_const Finset.univ_nonempty (ε₀ : ℝ)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ (ε m : ℝ)) = ε₀ :=
    Finset.sup'_const Finset.univ_nonempty (ε₀ : ℝ)
  have hlo : ∀ Δ : (Fin M → ℝ) → ℝ,
      BddAbove (gwceSet sites α hα0 ε BoundedFun.maxVal Δ) →
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ ≤
        gwce sites α hα0 ε BoundedFun.maxVal Δ := by
    intro Δ hbdd; have h := hlo2 Δ hbdd; rw [hmaxu, hinf] at h; linarith
  have hhi : gwce sites α hα0 ε BoundedFun.maxVal (globalMaxRecovery sites α hα0 hα1) ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ := by
    rw [← inhomMaxRecovery_const_eq sites hα0 hα1 ε₀]; rw [hmaxu, hsup] at hhi2; linarith
  exact ⟨hlo, le_antisymm hhi (hlo _ (bddAbove_gwceSet_globalMaxRecovery sites hα0 hα1 ε₀))⟩

/-- Infimum formulation of `thmGloMax` over bounded-error recovery maps. -/
theorem thmGloMax_sInf {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    sInf { r : ℝ | ∃ Δ : (Fin M → ℝ) → ℝ,
      BddAbove (gwceSet sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) ∧
      gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ = r } =
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ := by
  obtain ⟨hlo, heq⟩ := thmGloMax sites hα0 hα1 ε₀
  have hmem : (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ ∈
      { r : ℝ | ∃ Δ : (Fin M → ℝ) → ℝ,
        BddAbove (gwceSet sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) ∧
        gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ = r } :=
    ⟨globalMaxRecovery sites α hα0 hα1, bddAbove_gwceSet_globalMaxRecovery sites hα0 hα1 ε₀, heq⟩
  exact le_antisymm
    (csInf_le ⟨_, fun _ ⟨Δ, hbdd, h⟩ ↦ h ▸ hlo Δ hbdd⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun _ ⟨Δ, hbdd, h⟩ ↦ h ▸ hlo Δ hbdd)

/-- Unconditional extended-real infimum formulation of `thmGloMax` without `BddAbove`
assumptions. -/
theorem thmGloMax_iInf {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) :
    (⨅ Δ : (Fin M → ℝ) → ℝ,
      egwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) =
      ENNReal.ofReal
        ((1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀) := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le (fun Δ ↦ egwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ)
      (globalMaxRecovery sites α hα0 hα1)).trans_eq ?_
    rw [← ofReal_gwce_eq_egwce (bddAbove_gwceSet_globalMaxRecovery sites hα0 hα1 ε₀),
      (thmGloMax sites hα0 hα1 ε₀).2]
  · have h2 := thmGloMax2_iInf sites hα0 hα1 (fun _ ↦ ε₀)
    have heq : (1 / 2 : ℝ) * BoundedFun.maxVal
        (zeroDataUpperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀)) +
        (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin M ↦ (ε₀ : ℝ)) =
        (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ := by
      rw [maxVal_zeroDataUpperFun_const, Finset.inf'_const Finset.univ_nonempty (ε₀ : ℝ)]; ring
    rwa [heq] at h2

/-- Under uniform noise `ε_m = ε₀`, the globally optimal maximum estimate `Δ^glo(y)` is never
smaller than the locally optimal maximum estimate `Δ^loc(y)` (`OR_Max_final.tex`, line 1028,
Figure 1(b)). -/
theorem localRecoveryPoint_max_le_globalMaxRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) (y : Fin M → ℝ) :
    localRecoveryPoint sites α hα0 hα1 (fun _ ↦ ε₀) BoundedFun.maxVal y ≤
      globalMaxRecovery sites α hα0 hα1 y := by
  have hne : Nonempty X := ⟨sites 0⟩
  let yMax : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hℓ : BoundedFun.maxVal (lowerBoundedFun sites hα0 hα1 (fun _ ↦ ε₀) y) ≤
      yMax - (ε₀ : ℝ) := by
    refine BoundedFun.maxVal_le _ fun x ↦ ?_
    rw [lowerBoundedFun_apply]
    refine lowerBoundFun_le sites α (fun _ ↦ ε₀) y x fun m ↦ ?_
    have hym : y m ≤ yMax := Finset.le_sup' y (Finset.mem_univ m)
    have hdist : 0 ≤ dist x (sites m) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    linarith
  have hu : BoundedFun.maxVal (upperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀) y) ≤
      yMax + (ε₀ : ℝ) + BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) := by
    refine BoundedFun.maxVal_le _ fun x ↦ ?_
    rw [upperBoundedFun_apply]
    have hub : upperBoundFun sites α (fun _ ↦ ε₀) y x ≤
        yMax + (ε₀ : ℝ) + fillEnvelope sites α x := by
      rw [fillEnvelope_def, ← sub_le_iff_le_add']
      refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
      have hym : y m ≤ yMax := Finset.le_sup' y (Finset.mem_univ m)
      have hinf := upperBoundFun_le sites α (fun _ ↦ ε₀) y x m
      linarith
    have hfill : fillEnvelope sites α x ≤ BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) :=
      (fillBoundedFun_apply sites hα0 hα1 x).symm.trans_le
        (BoundedFun.le_maxVal (fillBoundedFun sites hα0 hα1) x)
    linarith
  rw [localRecoveryPoint_def, smul_eq_mul]
  change (1 / 2 : ℝ) * _ ≤ yMax + (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1)
  linarith

end MaximumQOI

section JointNonDegeneracyWitnesses

private noncomputable def witnessSites : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
  ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
    ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]

private noncomputable def witnessAlpha : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma witness_setup
    (P : (α : ℝ≥0) → 0 < α → α ≤ 1 → (Fin 2 → Set.Icc (-1 : ℝ) 1) → Prop)
    (hP : ∀ {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
      (sites : Fin 2 → Set.Icc (-1 : ℝ) 1), P α hα0 hα1 sites) :
    ∃ (hα0 : 0 < witnessAlpha) (hα1 : witnessAlpha ≤ 1),
      witnessSites 0 ≠ witnessSites 1 ∧ P witnessAlpha hα0 hα1 witnessSites := by
  have hα0 : 0 < witnessAlpha := Subtype.mk_lt_mk.mpr (by norm_num)
  have hα1 : witnessAlpha ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num)
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num [witnessSites] at hval
  exact ⟨hα0, hα1, hne, hP hα0 hα1 witnessSites⟩

/-- Non-degenerate joint-hypothesis witness inhabiting `thmGloMax2` on `X = Set.Icc (-1 : ℝ) 1`
with `M = 2` distinct sites `![-1/2, 1/3]`, `α = 1/2`, and inhomogeneous noise `ε = ![1/4, 1/8]`. -/
theorem thmGloMax2_witness :
    let X := Set.Icc (-1 : ℝ) 1
    let sites : Fin 2 → X :=
      ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
        ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ε : Fin 2 → ℝ≥0 := ![⟨1 / 4, by norm_num⟩, ⟨1 / 8, by norm_num⟩]
    ∃ (hα0 : 0 < α) (hα1 : α ≤ 1), sites 0 ≠ sites 1 ∧
      (∀ Δ : (Fin 2 → ℝ) → ℝ, BddAbove (gwceSet sites α hα0 ε BoundedFun.maxVal Δ) →
        (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
        (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) ≤
          gwce sites α hα0 ε BoundedFun.maxVal Δ) ∧
      gwce sites α hα0 ε BoundedFun.maxVal (inhomMaxRecovery sites α hα0 hα1 ε) ≤
        (1 / 2 : ℝ) * BoundedFun.maxVal (zeroDataUpperBoundedFun sites hα0 hα1 ε) +
        (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun m ↦ (ε m : ℝ)) := by
  intro X sites α ε
  exact witness_setup (fun α hα0 hα1 sites ↦ _) fun hα0 hα1 sites ↦
    thmGloMax2 sites hα0 hα1 ε

/-- Non-degenerate joint-hypothesis witness inhabiting `thmGloMax` on `X = Set.Icc (-1 : ℝ) 1`
with `M = 2` distinct sites `![-1/2, 1/3]`, `α = 1/2`, and uniform noise `ε₀ = 1/4`. -/
theorem thmGloMax_witness :
    let X := Set.Icc (-1 : ℝ) 1
    let sites : Fin 2 → X :=
      ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
        ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ε₀ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    ∃ (hα0 : 0 < α) (hα1 : α ≤ 1), sites 0 ≠ sites 1 ∧
      (∀ Δ : (Fin 2 → ℝ) → ℝ,
        BddAbove (gwceSet sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) →
        (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ ≤
          gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ) ∧
      gwce sites α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal (globalMaxRecovery sites α hα0 hα1) =
        (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sites hα0 hα1) + ε₀ := by
  intro X sites α ε₀
  exact witness_setup (fun α hα0 hα1 sites ↦ _) fun hα0 hα1 sites ↦
    thmGloMax sites hα0 hα1 ε₀

end JointNonDegeneracyWitnesses

end Papers.arxiv_2509_25209
