module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Total-Variation Mutual Information, Finite-Weight Measures, and Binary Channels

This module formalizes the Csiszár $f$-mutual information sum formulas, normalized total-variation
mutual information (TVD-MI), finite-weight discrete probability measures, and the balanced
symmetric binary channel from Zachary Robertson and Sanmi Koyejo, *Let's Measure Information
Step-by-Step: AI-Based Evaluation Beyond Vibes* (`arXiv:2508.05469v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Convexity of $f$-divergence generators: `convexOn_abs_sub_one_div_two_Ioi`,
  `strictConvexOn_sq_sub_one`, `convexOn_sq_sub_one_Ioi`.
* Finite-weight discrete measures: `finWeightMeasure`, `finWeightMeasure_def`,
  `finWeightMeasure_singleton`, `finWeightMeasure_real_singleton`,
  `isProbabilityMeasure_finWeightMeasure`, `finWeightMeasure_map_real_singleton`,
  `measurableSingletonClass_pi_fin`.
* $f$-mutual information & TVD-MI: `fMutualInfo_eq_support_sum`, `fMutualInfo_eq_fintype_sum`,
  `shannonMutualInfo_eq_mutualInfo`, `tvdMutualInfo`, `tvdMutualInfo_def`, `tvdMutualInfoRV`,
  `tvdMutualInfoRV_def`, `tvdMutualInfoRV_eq_tvdMutualInfo`,
  `tvdMutualInfo_eq_ofReal_probTvDist_of_ac`, `tvdMutualInfo_eq_ofReal_probTvDist`,
  `tvdMutualInfo_toReal_eq_probTvDist`, `tvdMutualInfo_ne_top`, `tvdMutualInfo_le_one`,
  `tvdMutualInfo_eq_sum_of_fintype`, `tvdMutualInfo_eq_ofReal_half_sum_abs`,
  `fMutualInfo_abs_sub_one_eq_two_mul_tvdMutualInfo`,
  `fMutualInfo_abs_sub_one_eq_ofReal_two_mul_probTvDist`.
* Balanced symmetric binary channel: `balancedSymmChannel`, `balancedSymmChannel_def`,
  `instIsProbabilityMeasureBalancedSymmChannel`, `balancedSymmChannel_real_singleton`,
  `balancedSymmChannel_fst_real`, `balancedSymmChannel_snd_real`,
  `balancedSymmChannel_prod_real_singleton`, `balancedSymmChannel_probTvDist`,
  `balancedSymmChannel_tvdMutualInfo`, `balancedSymmChannel_chiSqMutualInfo`.

## Source correspondence

Formalizes `Lets_Measure.tex` (`arXiv:2508.05469v4`):
- `\label{regMI}`, Eq. `(1)` & line 187: finite-sum $f$-mutual information, Shannon KL mutual
  information (`t * Real.log t`), and normalized total-variation mutual information
  (`|t - 1| / 2`).
- `\label{sec:incentiveQuality}`, `\label{appendix:reliability}`:
  discrete probability measures and the balanced symmetric binary channel (`3 / 8` diagonal,
  `1 / 8` off-diagonal).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Convex generator helper lemmas -/

section ConvexHelpers

private lemma convexOn_abs_sub_one_div_two :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

private lemma convexOn_abs_sub_one_Ioi :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1|) := by
  refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])

/-- Convexity of the normalized total-variation generator `t ↦ |t - 1| / 2` on `(0, ∞)`. -/
theorem convexOn_abs_sub_one_div_two_Ioi :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) :=
  convexOn_abs_sub_one_div_two.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- Strict convexity of the Pearson $\chi^2$ generator `t ↦ (t - 1) ^ 2` on `ℝ`. -/
theorem strictConvexOn_sq_sub_one :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : u * (x - 1) ^ 2 + v * (y - 1) ^ 2 - (u * x + v * y - 1) ^ 2 =
      u * v * (x - y) ^ 2 := by
    have h1 : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by
      calc
        u * x + v * y - 1 = u * x + v * y - (u + v) := by rw [huv]
        _ = u * (x - 1) + v * (y - 1) := by ring
    rw [h1]
    have h2 : u * (1 - u) = u * v := by rw [← huv]; ring
    have h3 : v * (1 - v) = u * v := by rw [← huv]; ring
    calc
      u * (x - 1) ^ 2 + v * (y - 1) ^ 2 - (u * (x - 1) + v * (y - 1)) ^ 2
          = u * (1 - u) * (x - 1) ^ 2 + v * (1 - v) * (y - 1) ^ 2 -
              2 * (u * v) * (x - 1) * (y - 1) := by ring
      _ = u * v * ((x - 1) - (y - 1)) ^ 2 := by rw [h2, h3]; ring
      _ = u * v * (x - y) ^ 2 := by ring
  have hpos : 0 < u * v * (x - y) ^ 2 :=
    mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

private lemma convexOn_sq_sub_one_Ici :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) :=
  strictConvexOn_sq_sub_one.convexOn.subset (Set.subset_univ _) (convex_Ici 0)

/-- Convexity of the Pearson $\chi^2$ generator `t ↦ (t - 1) ^ 2` on `(0, ∞)`. -/
theorem convexOn_sq_sub_one_Ioi :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) :=
  strictConvexOn_sq_sub_one.convexOn.subset (Set.subset_univ _) (convex_Ioi 0)

end ConvexHelpers

/-! ### Finite-weight discrete measures and product singleton measurability -/

section FinWeightMeasure

/-- Discrete measure on a measurable space `γ` assigning weight `ENNReal.ofReal (w x)` to each
point `x : γ`. -/
noncomputable def finWeightMeasure {γ : Type*} [MeasurableSpace γ] (w : γ → ℝ) :
    Measure γ :=
  Measure.sum fun x : γ ↦ ENNReal.ofReal (w x) • Measure.dirac x

/-- Definitional unfolding of `finWeightMeasure`. -/
theorem finWeightMeasure_def {γ : Type*} [MeasurableSpace γ] (w : γ → ℝ) :
    finWeightMeasure w = Measure.sum fun x : γ ↦ ENNReal.ofReal (w x) • Measure.dirac x := by
  rfl

/-- Extended-nonnegative singleton measure of `finWeightMeasure w` on a finite space with
measurable singletons. -/
theorem finWeightMeasure_singleton {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (w : γ → ℝ) (x : γ) :
    finWeightMeasure w {x} = ENNReal.ofReal (w x) := by
  classical
  have := Fintype.ofFinite γ
  rw [finWeightMeasure_def, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  have hdir (y : γ) : (Measure.dirac y : Measure γ) {x} = if y = x then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx]
  simp_rw [smul_apply, smul_eq_mul, hdir]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (by simp)]
  simp

/-- Real singleton mass of `finWeightMeasure w` for nonnegative weights `w`. -/
theorem finWeightMeasure_real_singleton {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x) (x : γ) :
    (finWeightMeasure w).real {x} = w x := by
  rw [measureReal_def, finWeightMeasure_singleton, ENNReal.toReal_ofReal (hw x)]

/-- `finWeightMeasure w` is a probability measure whenever `w` is nonnegative and sums to `1`. -/
theorem isProbabilityMeasure_finWeightMeasure {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : γ, w x = 1) :
    IsProbabilityMeasure (finWeightMeasure w) := by
  constructor
  rw [finWeightMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw x), hsum, ENNReal.ofReal_one]

/-- Pushforward real singleton mass of `finWeightMeasure w` under a map `φ : γ → δ`. -/
theorem finWeightMeasure_map_real_singleton {γ δ : Type*}
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ] [DecidableEq δ]
    {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : γ, w x = 1) (φ : γ → δ) (d : δ) :
    ((finWeightMeasure w).map φ).real {d} = ∑ x : γ, if φ x = d then w x else 0 := by
  have := isProbabilityMeasure_finWeightMeasure hw hsum
  have hφ : Measurable φ := fun _ _ ↦ (Set.to_countable _).measurableSet
  have hpre : φ ⁻¹' {d} = ⋃ x ∈ Finset.univ.filter (fun x ↦ φ x = d), ({x} : Set γ) := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun x ↦ φ x = d)) : Set γ)
      (fun x ↦ ({x} : Set γ)) := fun x _ y _ hxy ↦ by simp [hxy]
  rw [measureReal_def, Measure.map_apply hφ (measurableSet_singleton d), ← measureReal_def,
    hpre, measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · exact finWeightMeasure_real_singleton hw x
  · rfl

/-- Singletons in the product measurable space `Fin N → α` are measurable whenever singletons in
`α` are measurable. -/
theorem measurableSingletonClass_pi_fin {α : Type*} {N : ℕ}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Fin N → α) where
  measurableSet_singleton x := by
    rw [show ({x} : Set (Fin N → α)) = Set.univ.pi fun k ↦ {x k} by ext y; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun k ↦ measurableSet_singleton (x k)

end FinWeightMeasure

/-! ### Csiszár $f$-mutual information, Shannon KL mutual information, and TVD-MI -/

section TvdMutualInfo

/-- Explicit finite-sum formula for $f$-mutual information on countable spaces when the marginals
are supported on finite sets `S : Finset α` and `T : Finset β`. -/
theorem fMutualInfo_eq_support_sum
    {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {S : Finset α} {T : Finset β}
    (hS : ∀ x ∉ S, ρ.fst {x} = 0) (hT : ∀ y ∉ T, ρ.snd {y} = 0) :
    fMutualInfo f ρ = ENNReal.ofReal
      (∑ x ∈ S, ∑ y ∈ T, (ρ.fst.real {x} * ρ.snd.real {y}) *
        f (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}))) :=
  fMutualInfo_eq_sum_of_support hf hf1 hcont0 ρ hS hT

/-- Explicit finite-sum formula for $f$-mutual information on finite spaces with measurable
singletons. -/
theorem fMutualInfo_eq_fintype_sum
    {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ = ENNReal.ofReal
      (∑ x : α, ∑ y : β, (ρ.fst.real {x} * ρ.snd.real {y}) *
        f (ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}))) :=
  fMutualInfo_eq_sum_of_fintype hf hf1 hcont0 ρ

/-- Shannon mutual information equals $f$-mutual information with generator `t ↦ t * Real.log t`
for any joint probability measure. -/
theorem shannonMutualInfo_eq_mutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ t * Real.log t) ρ = mutualInfo ρ :=
  fMutualInfo_mul_log ρ

/-- Normalized total-variation mutual information `I_TVD(ρ)` of a joint measure `ρ` on `α × β`,
defined as the Csiszár $f$-mutual information with generator `t ↦ |t - 1| / 2`. -/
noncomputable def tvdMutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) : ℝ≥0∞ :=
  fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) ρ

/-- Definitional unfolding of `tvdMutualInfo`. -/
theorem tvdMutualInfo_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) :
    tvdMutualInfo ρ = fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) ρ := by
  rfl

/-- Normalized total-variation mutual information of two random variables `X : Ω → α` and
`Y : Ω → β` under a measure `P` on `Ω`. -/
noncomputable def tvdMutualInfoRV {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  fMutualInfoRV (fun t : ℝ ↦ |t - 1| / 2) X Y P

/-- Definitional unfolding of `tvdMutualInfoRV`. -/
theorem tvdMutualInfoRV_def {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    tvdMutualInfoRV X Y P = fMutualInfoRV (fun t : ℝ ↦ |t - 1| / 2) X Y P := by
  rfl

/-- Characterization of `tvdMutualInfoRV` as `tvdMutualInfo` of the joint pushforward law. -/
theorem tvdMutualInfoRV_eq_tvdMutualInfo {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    tvdMutualInfoRV X Y P = tvdMutualInfo (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [tvdMutualInfoRV_def, fMutualInfoRV_def, tvdMutualInfo_def]

/-- Under absolute continuity `ρ ≪ ρ.fst.prod ρ.snd`, `tvdMutualInfo ρ` equals
`ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd))`. -/
theorem tvdMutualInfo_eq_ofReal_probTvDist_of_ac {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ ρ.fst.prod ρ.snd) :
    tvdMutualInfo ρ = ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd)) := by
  rw [tvdMutualInfo_def]
  exact fMutualInfo_abs_sub_one_div_two hρ

/-- On countable discrete spaces, `tvdMutualInfo ρ` equals
`ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd))` for every probability measure `ρ`. -/
theorem tvdMutualInfo_eq_ofReal_probTvDist {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    tvdMutualInfo ρ = ENNReal.ofReal (probTvDist ρ (ρ.fst.prod ρ.snd)) :=
  tvdMutualInfo_eq_ofReal_probTvDist_of_ac (absolutelyContinuous_fst_prod_snd ρ)

/-- On countable discrete spaces, `(tvdMutualInfo ρ).toReal` equals
`probTvDist ρ (ρ.fst.prod ρ.snd)` for every probability measure `ρ`. -/
theorem tvdMutualInfo_toReal_eq_probTvDist {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    (tvdMutualInfo ρ).toReal = probTvDist ρ (ρ.fst.prod ρ.snd) := by
  rw [tvdMutualInfo_eq_ofReal_probTvDist, ENNReal.toReal_ofReal (probTvDist_nonneg _ _)]

/-- On countable discrete spaces, `tvdMutualInfo ρ` is finite for any probability measure `ρ`. -/
theorem tvdMutualInfo_ne_top {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    tvdMutualInfo ρ ≠ ⊤ := by
  rw [tvdMutualInfo_eq_ofReal_probTvDist]
  exact ENNReal.ofReal_ne_top

/-- On countable discrete spaces, `tvdMutualInfo ρ ≤ 1` for every probability measure `ρ`. -/
theorem tvdMutualInfo_le_one {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    tvdMutualInfo ρ ≤ 1 := by
  rw [tvdMutualInfo_eq_ofReal_probTvDist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (probTvDist_le_one _ _)

/-- Finite-sum representation of `tvdMutualInfo` for a probability measure on finite spaces with
measurable singletons. -/
theorem tvdMutualInfo_eq_sum_of_fintype {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    tvdMutualInfo ρ = ENNReal.ofReal
      (∑ x : α, ∑ y : β, (ρ.fst.real {x} * ρ.snd.real {y}) *
        (|ρ.real {(x, y)} / (ρ.fst.real {x} * ρ.snd.real {y}) - 1| / 2)) := by
  have hcont : Continuous (fun t : ℝ ↦ |t - 1| / 2) := by fun_prop
  rw [tvdMutualInfo_def]
  exact fMutualInfo_eq_sum_of_fintype convexOn_abs_sub_one_div_two (by simp)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) ρ

/-- On finite spaces with measurable singletons, `tvdMutualInfo ρ` equals
`ENNReal.ofReal ((1 / 2) * ∑ x, ∑ y, |ρ.real {(x, y)} - ρ.fst.real {x} * ρ.snd.real {y}|)`. -/
theorem tvdMutualInfo_eq_ofReal_half_sum_abs {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    tvdMutualInfo ρ = ENNReal.ofReal
      ((1 / 2 : ℝ) * ∑ x : α, ∑ y : β, |ρ.real {(x, y)} - ρ.fst.real {x} * ρ.snd.real {y}|) := by
  rw [tvdMutualInfo_eq_ofReal_probTvDist, probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]

/-- Unnormalized $f$-mutual information with generator `t ↦ |t - 1|` equals twice `tvdMutualInfo`
for any joint probability measure. -/
theorem fMutualInfo_abs_sub_one_eq_two_mul_tvdMutualInfo {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ |t - 1|) ρ = 2 * tvdMutualInfo ρ := by
  rw [fMutualInfo_def, tvdMutualInfo_def, fMutualInfo_def]
  by_cases hρ : ρ ≪ ρ.fst.prod ρ.snd
  · have hcont1 : Continuous (fun t : ℝ ↦ |t - 1|) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ ↦ |t - 1| / 2) := by fun_prop
    have hm : Measurable
        (fun p : α × β ↦ ENNReal.ofReal (|(ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal - 1| / 2)) :=
      ENNReal.measurable_ofReal.comp
        (hcont2.measurable.comp (ρ.measurable_rnDeriv _).ennreal_toReal)
    rw [fDiv_eq_lintegral_of_nonneg convexOn_abs_sub_one_Ioi (by simp) (fun _ _ ↦ abs_nonneg _)
        ((hcont1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hρ,
      fDiv_eq_lintegral_of_nonneg convexOn_abs_sub_one_div_two_Ioi (by simp)
        (fun _ _ ↦ by positivity)
        ((hcont2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hρ,
      ← lintegral_const_mul (2 : ℝ≥0∞) hm]
    refine lintegral_congr fun p ↦ ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ) * (|(ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal - 1| / 2) =
        |(ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal - 1| by ring]
  · rw [fDiv_of_not_ac _ hρ, fDiv_of_not_ac _ hρ, ENNReal.mul_top (by norm_num)]

/-- On countable discrete spaces, unnormalized $f$-mutual information with generator `t ↦ |t - 1|`
equals `ENNReal.ofReal (2 * probTvDist ρ (ρ.fst.prod ρ.snd))`. -/
theorem fMutualInfo_abs_sub_one_eq_ofReal_two_mul_probTvDist {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo (fun t : ℝ ↦ |t - 1|) ρ =
      ENNReal.ofReal (2 * probTvDist ρ (ρ.fst.prod ρ.snd)) := by
  rw [fMutualInfo_abs_sub_one_eq_two_mul_tvdMutualInfo, tvdMutualInfo_eq_ofReal_probTvDist,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]

end TvdMutualInfo

/-! ### Balanced symmetric binary channel -/

section BalancedSymmChannel

/-- **Balanced symmetric binary channel**: probability measure on `Bool × Bool` assigning mass
`3 / 8` to `(true, true)` and `(false, false)` and `1 / 8` to `(true, false)` and
`(false, true)`. -/
noncomputable def balancedSymmChannel : Measure (Bool × Bool) :=
  finWeightMeasure fun p : Bool × Bool ↦ if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)

/-- Definitional unfolding of `balancedSymmChannel` as a weighted sum of Dirac measures. -/
theorem balancedSymmChannel_def :
    balancedSymmChannel = Measure.sum fun p : Bool × Bool ↦
      ENNReal.ofReal (if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)) • Measure.dirac p := by
  rfl

private lemma balancedSymmChannel_weights_nonneg (p : Bool × Bool) :
    0 ≤ (if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)) := by
  split_ifs <;> norm_num

private lemma balancedSymmChannel_weights_sum :
    ∑ p : Bool × Bool, (if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)) = 1 := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; norm_num

/-- `balancedSymmChannel` is a probability measure. -/
instance instIsProbabilityMeasureBalancedSymmChannel :
    IsProbabilityMeasure balancedSymmChannel :=
  isProbabilityMeasure_finWeightMeasure balancedSymmChannel_weights_nonneg
    balancedSymmChannel_weights_sum

/-- Singleton real probability mass of `balancedSymmChannel`. -/
theorem balancedSymmChannel_real_singleton (a b : Bool) :
    balancedSymmChannel.real {(a, b)} = if a = b then (3 / 8 : ℝ) else (1 / 8 : ℝ) :=
  finWeightMeasure_real_singleton balancedSymmChannel_weights_nonneg (a, b)

/-- Left marginal singleton probability mass of `balancedSymmChannel` (`1 / 2`). -/
theorem balancedSymmChannel_fst_real (a : Bool) :
    balancedSymmChannel.fst.real {a} = 1 / 2 := by
  have hpre : Prod.fst ⁻¹' {a} = ({(a, true)} : Set (Bool × Bool)) ∪ {(a, false)} := by
    ext ⟨x, y⟩; cases y <;> simp
  rw [measureReal_def, Measure.fst_apply (measurableSet_singleton a), hpre,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change balancedSymmChannel.real {(a, true)} + balancedSymmChannel.real {(a, false)} = 1 / 2
  rw [balancedSymmChannel_real_singleton, balancedSymmChannel_real_singleton]
  cases a <;> norm_num

/-- Right marginal singleton probability mass of `balancedSymmChannel` (`1 / 2`). -/
theorem balancedSymmChannel_snd_real (b : Bool) :
    balancedSymmChannel.snd.real {b} = 1 / 2 := by
  have hpre : Prod.snd ⁻¹' {b} = ({(true, b)} : Set (Bool × Bool)) ∪ {(false, b)} := by
    ext ⟨x, y⟩; cases x <;> simp
  rw [measureReal_def, Measure.snd_apply (measurableSet_singleton b), hpre,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change balancedSymmChannel.real {(true, b)} + balancedSymmChannel.real {(false, b)} = 1 / 2
  rw [balancedSymmChannel_real_singleton, balancedSymmChannel_real_singleton]
  cases b <;> norm_num

/-- Product-of-marginals singleton mass of `balancedSymmChannel` (`1 / 4`). -/
theorem balancedSymmChannel_prod_real_singleton (a b : Bool) :
    (balancedSymmChannel.fst.prod balancedSymmChannel.snd).real {(a, b)} = 1 / 4 := by
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod,
    balancedSymmChannel_fst_real, balancedSymmChannel_snd_real]
  norm_num

/-- Normalized total variation distance between `balancedSymmChannel` and its marginal product
(`1 / 4`). -/
theorem balancedSymmChannel_probTvDist :
    probTvDist balancedSymmChannel (balancedSymmChannel.fst.prod balancedSymmChannel.snd) =
      1 / 4 := by
  rw [probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, balancedSymmChannel_real_singleton,
    balancedSymmChannel_prod_real_singleton]
  norm_num

/-- Normalized TVD-MI of `balancedSymmChannel` (`ENNReal.ofReal (1 / 4)`). -/
theorem balancedSymmChannel_tvdMutualInfo :
    tvdMutualInfo balancedSymmChannel = ENNReal.ofReal (1 / 4) := by
  rw [tvdMutualInfo_eq_ofReal_probTvDist, balancedSymmChannel_probTvDist]

/-- Pearson $\chi^2$ mutual information of `balancedSymmChannel` (`ENNReal.ofReal (1 / 4)`). -/
theorem balancedSymmChannel_chiSqMutualInfo :
    fMutualInfo (fun t : ℝ ↦ (t - 1) ^ 2) balancedSymmChannel = ENNReal.ofReal (1 / 4) := by
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  rw [fMutualInfo_eq_sum_of_fintype convexOn_sq_sub_one_Ici (by simp)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) balancedSymmChannel]
  simp only [Fintype.sum_bool, balancedSymmChannel_real_singleton, balancedSymmChannel_fst_real,
    balancedSymmChannel_snd_real]
  norm_num

end BalancedSymmChannel

end Papers.arxiv_2508_05469
