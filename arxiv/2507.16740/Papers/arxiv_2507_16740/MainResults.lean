module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence of
   Birkhoff ergodic averages", arXiv:2507.16740 (v1), https://arxiv.org/abs/2507.16740v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2507_16740.MultiStepSlowdown

/-!
# Theorem 1 ($\mathbb{Z}$-Actions), Automatic Aperiodicity, and Intended-Domain Witnesses

This module proves automatic aperiodicity of ergodic transformations on countably separated atomless
probability spaces, derives the induced essentially free ergodic `Fin 1 → ℤ` action of an ergodic
measurable automorphism `T : X ≃ᵐ X`, establishes **Theorem 1** (lines 77–82, Russian Section 3
lines 150–155 of `e00slow.tex`) for both the paper's 1-indexed
Birkhoff averages (`zBirkhoffAverage`) and Mathlib's 0-indexed `birkhoffAverage`, and provides
concrete intended-domain non-vacuity and sharpness witnesses.

## Main results

- `Papers.arxiv_2507_16740.ergodic_measure_iterate_eq_self_zero`: for any ergodic map `T : X → X`
  on a countably separated atomless probability space `(X, μ)` and `1 ≤ m`,
  `μ {x : X | T^[m] x = x} = 0`.
- `Papers.arxiv_2507_16740.ergodic_isAperiodic_of_isAtomless`: every ergodic transformation on a
  countably separated atomless probability space is aperiodic (`MeasureTheory.IsAperiodic T μ`).
- `Papers.arxiv_2507_16740.exists_slow_convergence_zBirkhoffAverage_indicator` (**Theorem 1**,
  1-indexed indicator form): for any ergodic measurable automorphism `T : X ≃ᵐ X` of a countably
  separated atomless probability space `(X, μ)`, non-negative integrable `f₀` with `∫ f₀ dμ > 0`,
  positive summable sequence `a : ℕ → ℝ`, scale sequence `M : ℕ → ℕ`, and `ρ > 0`, there exist
  strictly increasing scales `N k > M k` and measurable `C ⊆ X` with `μ.real C > 1 - ρ` such that
  `μ.real {x : |zBirkhoffAverage T (N k) (C.indicator f₀) x - ∫ C.indicator f₀ dμ| > a k} → 1`.
- `Papers.arxiv_2507_16740.exists_slow_convergence_zBirkhoffAverage` (**Theorem 1**, 1-indexed
  observable form).
- `Papers.arxiv_2507_16740.exists_slow_convergence_birkhoffAverage_indicator` (**Theorem 1**,
  0-indexed Mathlib `birkhoffAverage` indicator form).
- `Papers.arxiv_2507_16740.exists_slow_convergence_birkhoffAverage` (**Theorem 1**, 0-indexed
  Mathlib `birkhoffAverage` observable form).
- `Papers.arxiv_2507_16740.exists_slow_convergence_irrationalRotation_witness`: concrete
  intended-domain non-vacuity witness for **Theorem 1** on `AddCircle (1 : ℝ)` with Haar
  probability measure and irrational rotation by `√2`.
- `Papers.arxiv_2507_16740.exists_slow_convergence_cubeErgodicAverage_two_witness`: concrete
  intended-domain non-vacuity witness for **Theorem 2** (`n = 2`) on `AddCircle (1 : ℝ)` with Haar
  probability measure and the essentially free ergodic `Fin 2 → ℤ` action via `√2` and `√3`.
- `Papers.arxiv_2507_16740.not_exists_slow_convergence_dirac_unit`: sharpness counterexample on an
  atomic 1-point probability space (`Measure.dirac ()` on `Unit`), showing that atomlessness is
  indispensable.

## Source correspondence

- Lines 30–36, 44, and 65 of `e00slow.tex` (ergodic automorphism of a standard atomless probability
  space and Rokhlin–Halmos towers): `ergodic_measure_iterate_eq_self_zero`,
  `ergodic_isAperiodic_of_isAtomless`.
- Lines 77–82 and 150–155 of `e00slow.tex` (**Theorem 1** for ergodic $\mathbb{Z}$-actions):
  `exists_slow_convergence_zBirkhoffAverage_indicator`,
  `exists_slow_convergence_zBirkhoffAverage`,
  `exists_slow_convergence_birkhoffAverage_indicator`,
  `exists_slow_convergence_birkhoffAverage`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace Papers.arxiv_2507_16740

/-! ### 1. Automatic Aperiodicity of Ergodic Maps on Atomless Probability Spaces -/

section AutomaticAperiodicity

variable {X : Type*} [MeasurableSpace X]

/-- On a countably separated measurable space `X`, the coincidence locus `{x : X | g x = h x}` of
two measurable maps `g h : X → X` is measurable. -/
private theorem measurableSet_eq_of_countablySeparated [MeasurableSpace.CountablySeparated X]
    {g h : X → X} (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {x : X | g x = h x} := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have heq : {x : X | g x = h x} =
      ⋂ n : ℕ, ({x : X | f (g x) n = true} ∩ {x : X | f (h x) n = true}) ∪
        ({x : X | f (g x) n = false} ∩ {x : X | f (h x) n = false}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff]
    constructor
    · intro hgh n
      rw [hgh]
      cases f (h x) n <;> simp
    · intro hall
      apply hf_inj
      ext n
      rcases hall n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ ?_
  have hgn : Measurable fun x ↦ f (g x) n := (measurable_pi_apply n).comp (hf_meas.comp hg)
  have hhn : Measurable fun x ↦ f (h x) n := (measurable_pi_apply n).comp (hf_meas.comp hh)
  exact ((hgn (measurableSet_singleton true)).inter (hhn (measurableSet_singleton true))).union
    ((hgn (measurableSet_singleton false)).inter (hhn (measurableSet_singleton false)))

/-- On a countably separated atomless probability space `(X, μ)`, every ergodic map `T : X → X` has
measure-zero `m`-periodic point set `{x : X | T^[m] x = x}` for each `1 ≤ m`. -/
theorem ergodic_measure_iterate_eq_self_zero [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] {T : X → X} (hT : Ergodic T μ)
    {m : ℕ} (hm : 1 ≤ m) :
    μ {x : X | T^[m] x = x} = 0 := by
  let P : Set X := {x : X | T^[m] x = x}
  have hPm : MeasurableSet P :=
    measurableSet_eq_of_countablySeparated (hT.measurable.iterate m) measurable_id
  by_contra hP_ne
  have hP_pos : 0 < (μ P).toReal :=
    ENNReal.toReal_pos hP_ne (measure_ne_top μ P)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let t : ℝ≥0∞ := ENNReal.ofReal ((μ P).toReal / (2 * (m : ℝ)))
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  have ht_le : t ≤ μ P := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ P)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    exact div_le_self hP_pos.le h2m
  obtain ⟨B, hBm, hBP, hBmeas⟩ := IsAtomless.exists_subset_measure_eq hPm ht_le
  let S : Set X := ⋃ j ∈ Finset.range m, (T^[j]) ⁻¹' B
  have hSm : MeasurableSet S :=
    MeasurableSet.biUnion (Finset.range m).countable_toSet fun j _ ↦
      (hT.measurable.iterate j) hBm
  have hB_sub_S : B ⊆ S := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hm, ?_⟩
    simpa using hx
  have hS_pos : 0 < μ S := ht_pos.trans_le (hBmeas.symm.trans_le (measure_mono hB_sub_S))
  have hS_le : μ S ≤ ENNReal.ofReal (1 / 2) := by
    calc μ S ≤ ∑ j ∈ Finset.range m, μ ((T^[j]) ⁻¹' B) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.range m, t :=
          Finset.sum_congr rfl fun j _ ↦
            ((hT.toMeasurePreserving.iterate j).measure_preimage hBm.nullMeasurableSet).trans hBmeas
      _ = (m : ℝ≥0∞) * t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((μ P).toReal / 2) := by
          dsimp [t]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          congr 1
          field_simp [hm_pos.ne']
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle1 : (μ P).toReal ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ P ≤ 1)
            simpa using this
          linarith
  have hS_inv : S ⊆ T ⁻¹' S := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj_mem, hjB⟩
    have hj_lt : j < m := Finset.mem_range.mp hj_mem
    cases j with
    | zero =>
      have hxB : x ∈ B := hjB
      have hxP : T^[m] x = x := hBP hxB
      refine mem_iUnion₂.mpr ⟨m - 1, Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one), ?_⟩
      change T^[m - 1] (T x) ∈ B
      rw [← Function.iterate_succ_apply T (m - 1) x, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm, hxP]
      exact hxB
    | succ k =>
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_succ_lt hj_lt), ?_⟩
      change T^[k] (T x) ∈ B
      rw [← Function.iterate_succ_apply T k x]
      exact hjB
  rcases hT.ae_empty_or_univ_of_ae_le_preimage hSm.nullMeasurableSet
      (Filter.Eventually.of_forall hS_inv) with h_emp | h_univ
  · have h0 : μ S = 0 := by
      rw [measure_congr h_emp, measure_empty]
    exact hS_pos.ne' h0
  · have h1 : μ S = 1 := by
      rw [measure_congr h_univ, measure_univ]
    have hlt1 : μ S < 1 := by
      refine hS_le.trans_lt ?_
      rw [ ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    exact hlt1.ne h1

/-- Every ergodic transformation on a countably separated atomless probability space is aperiodic.
-/
theorem ergodic_isAperiodic_of_isAtomless [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] {T : X → X} (hT : Ergodic T μ) :
    IsAperiodic T μ := by
  rw [isAperiodic_iff]
  have hsub : {x : X | ∃ m : ℕ, 1 ≤ m ∧ T^[m] x = x} ⊆
      ⋃ m : ℕ, {x : X | T^[m + 1] x = x} := by
    rintro x ⟨m, hm, hmx⟩
    refine mem_iUnion.mpr ⟨m - 1, ?_⟩
    change T^[m - 1 + 1] x = x
    rwa [Nat.sub_add_cancel hm]
  exact measure_mono_null hsub (measure_iUnion_null fun m ↦
    ergodic_measure_iterate_eq_self_zero hT (Nat.succ_pos m))

/-- Induced `AddAction (Fin 1 → ℤ) X` from a permutation `T : X ≃ X` via `equivFinOneVAdd T`. -/
@[instance_reducible]
def equivFinOneAddAction (T : X ≃ X) : AddAction (Fin 1 → ℤ) X where
  vadd := equivFinOneVAdd T
  zero_vadd x := by
    change equivFinOneVAdd T 0 x = x
    rw [equivFinOneVAdd_def]
    change ((T ^ (0 : ℤ) : Equiv.Perm X) : X → X) x = x
    simp
  add_vadd z₁ z₂ x := by
    change equivFinOneVAdd T (z₁ + z₂) x = equivFinOneVAdd T z₁ (equivFinOneVAdd T z₂ x)
    rw [equivFinOneVAdd_def, equivFinOneVAdd_def, equivFinOneVAdd_def]
    change ((T ^ (z₁ 0 + z₂ 0) : Equiv.Perm X) : X → X) x =
      ((T ^ (z₁ 0) : Equiv.Perm X) : X → X) (((T ^ (z₂ 0) : Equiv.Perm X) : X → X) x)
    rw [zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]

/-- If a measurable equivalence `T : X ≃ᵐ X` is measure-preserving, then every integer power
`equivFinOneVAdd T.toEquiv z` is measure-preserving. -/
theorem measurePreserving_equivFinOneVAdd {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (z : Fin 1 → ℤ) :
    MeasurePreserving (equivFinOneVAdd T.toEquiv z) μ μ := by
  have hsymm : MeasurePreserving T.symm μ μ :=
    ⟨T.symm.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply T.symm.measurable hs,
        ← hT.measure_preimage (T.symm.measurable hs).nullMeasurableSet]
      congr 1
      ext x
      simp⟩
  have hfn : equivFinOneVAdd T.toEquiv z = ((T.toEquiv ^ (z 0) : Equiv.Perm X) : X → X) := by
    ext x
    exact equivFinOneVAdd_def T.toEquiv z x
  rw [hfn]
  cases hk : z 0 with
  | ofNat m =>
    have hcoe : ((T.toEquiv ^ (Int.ofNat m) : Equiv.Perm X) : X → X) = (T : X → X)^[m] := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      rfl
    rw [hcoe]
    exact hT.iterate m
  | negSucc m =>
    have hcoe : ((T.toEquiv ^ (Int.negSucc m) : Equiv.Perm X) : X → X) =
        (T.symm : X → X)^[m + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
      rfl
    rw [hcoe]
    exact hsymm.iterate (m + 1)

/-- Essential freeness of `equivFinOneVAdd T.toEquiv` for an ergodic measurable equivalence
`T : X ≃ᵐ X` on a countably separated atomless probability space `(X, μ)`. -/
theorem measure_fixedPts_equivFinOneVAdd_zero [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] {T : X ≃ᵐ X} (hT : Ergodic T μ)
    (z : Fin 1 → ℤ) (hz : z ≠ 0) :
    μ {x : X | equivFinOneVAdd T.toEquiv z x = x} = 0 := by
  have hz0 : z 0 ≠ 0 := fun h ↦ hz (funext fun i ↦ by rw [Subsingleton.elim i 0, h]; rfl)
  let m : ℕ := (z 0).natAbs
  have hm : 1 ≤ m := Int.natAbs_pos.mpr hz0
  refine measure_mono_null (fun x hx ↦ ?_) (ergodic_measure_iterate_eq_self_zero hT hm)
  change equivFinOneVAdd T.toEquiv z x = x at hx
  change (T : X → X)^[m] x = x
  have hpow_m : (T : X → X)^[m] x = ((T.toEquiv ^ (m : ℤ) : Equiv.Perm X) : X → X) x := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    rfl
  rw [hpow_m]
  rw [equivFinOneVAdd_def] at hx
  rcases Int.natAbs_eq (z 0) with hpos | hneg
  · dsimp [m]
    rwa [← hpos]
  · dsimp [m]
    have hx' : ((T.toEquiv ^ (-((z 0).natAbs : ℤ)) : Equiv.Perm X) : X → X) x = x := by
      have h1 : z 0 = -((z 0).natAbs : ℤ) := hneg
      rwa [h1] at hx
    have happ := congrArg ((T.toEquiv ^ ((z 0).natAbs : ℤ) : Equiv.Perm X) : X → X) hx'
    rw [← Function.comp_apply (f := ((T.toEquiv ^ ((z 0).natAbs : ℤ) : Equiv.Perm X) : X → X)),
      ← Equiv.Perm.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
      id_eq] at happ
    exact happ.symm

end AutomaticAperiodicity

/-! ### 2. Theorem 1: Slow Convergence of Birkhoff Ergodic Averages for $\mathbb{Z}$-Actions -/

section Theorem1

variable {X : Type*} [MeasurableSpace X]

/-- **Theorem 1** (1-indexed indicator form, lines 77–82 and 150–155 of `e00slow.tex`): for any
ergodic measurable automorphism `T : X ≃ᵐ X` of a countably separated atomless probability space
`(X, μ)`, any non-negative integrable function `f₀ : X → ℝ` with `0 < ∫ x, f₀ x ∂μ`, any positive
summable sequence `a : ℕ → ℝ`, any scale sequence `M : ℕ → ℕ`, and any measure defect tolerance
`ρ > 0`, there exist a strictly increasing sequence `N : ℕ → ℕ` with `∀ k, M k < N k` and a
measurable set `C ⊆ X` with `1 - ρ < μ.real C` such that for `f = C.indicator f₀`,
`μ.real {x : X | a k < |zBirkhoffAverage T (N k) f x - ∫ y, f y ∂μ|} → 1` as `k → ∞`. -/
theorem exists_slow_convergence_zBirkhoffAverage_indicator
    [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, C.indicator f₀ x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k <
            |zBirkhoffAverage T (N k) (C.indicator f₀) x -
              ∫ y, C.indicator f₀ y ∂μ|})
        atTop (nhds 1) := by
  let instAct : AddAction (Fin 1 → ℤ) X := equivFinOneAddAction T.toEquiv
  have instMV2 : @MeasurableVAdd₂ (Fin 1 → ℤ) X instAct.toVAdd _ _ :=
    ⟨measurable_from_prod_countable_right fun z ↦
      (measurePreserving_equivFinOneVAdd T hT.toMeasurePreserving z).measurable⟩
  have instErg : @ErgodicVAdd (Fin 1 → ℤ) X instAct.toVAdd _ μ :=
    { measure_preimage_vadd := fun z _ hs ↦
        (measurePreserving_equivFinOneVAdd T hT.toMeasurePreserving z).measure_preimage
          hs.nullMeasurableSet
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦ by
        have h1 : (T : X → X) ⁻¹' s =ᵐ[μ] s := by
          have h := hinv (fun _ ↦ 1)
          change (equivFinOneVAdd T.toEquiv (fun _ ↦ 1)) ⁻¹' s =ᵐ[μ] s at h
          have heq : equivFinOneVAdd T.toEquiv (fun _ ↦ 1) = (T : X → X) := by
            ext x
            rw [equivFinOneVAdd_def, zpow_one]
            rfl
          rwa [heq] at h
        exact Filter.eventuallyEmptyOrUniv_iff'.mpr
          (hT.ae_empty_or_univ hs.nullMeasurableSet h1) }
  have hfree : ∀ z : Fin 1 → ℤ, z ≠ 0 →
      μ {x : X | @VAdd.vadd _ _ instAct.toVAdd z x = x} = 0 :=
    measure_fixedPts_equivFinOneVAdd_zero hT
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, hlim⟩ :=
    @exists_slow_convergence_cubeErgodicAverage_indicator 1 X _ instAct _ instMV2 le_rfl
      μ _ _ instErg hfree f₀ hf₀ hf₀_nonneg hI₀ a ha_pos ha_sum M ρ hρ
  refine ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, ?_⟩
  refine hlim.congr fun k ↦ ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  have heq :
      cubeErgodicAverage 1 (fun z y ↦ @HVAdd.hVAdd _ _ _ (@instHVAdd _ _ instAct.toVAdd) z y)
        (N k) (C.indicator f₀) x =
        zBirkhoffAverage T (N k) (C.indicator f₀) x :=
    (zBirkhoffAverage_eq_cubeErgodicAverage_one T.toEquiv (N k) (C.indicator f₀) x).symm
  rw [heq]

/-- **Theorem 1** (1-indexed observable form, lines 77–82 and 150–155 of `e00slow.tex`):
existential form returning `N`, `C`, and `f = C.indicator f₀`. -/
theorem exists_slow_convergence_zBirkhoffAverage
    [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X) (f : X → ℝ),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧ f = C.indicator f₀ ∧ Integrable f μ ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, f x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k < |zBirkhoffAverage T (N k) f x - ∫ y, f y ∂μ|})
        atTop (nhds 1) := by
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, hlim⟩ :=
    exists_slow_convergence_zBirkhoffAverage_indicator hT hf₀ hf₀_nonneg hI₀ ha_pos ha_sum M hρ
  exact ⟨N, C, C.indicator f₀, hMN, hN_mono, hCm, hμC, rfl, hf₀.indicator hCm, hIf, hlim⟩

/-- Measurability of `birkhoffAverage ℝ T g N` for a measure-preserving map `T` and integrable `g`.
-/
private theorem aemeasurable_birkhoffAverage {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ) (N : ℕ) :
    AEStronglyMeasurable (birkhoffAverage ℝ T g N) μ := by
  have hfn : birkhoffAverage ℝ T g N =
      fun x ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (T^[i] x) := by
    ext x
    simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [hfn]
  exact (Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun i _ ↦
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (hT.iterate i).quasiMeasurePreserving).const_mul _

/-- **Theorem 1** (0-indexed Mathlib `birkhoffAverage` indicator form): slow convergence holds
identically for Mathlib's 0-indexed `birkhoffAverage ℝ T (C.indicator f₀) (N k)` along the same
scales `N k > M k` and measurable set `C`. -/
theorem exists_slow_convergence_birkhoffAverage_indicator
    [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, C.indicator f₀ x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k <
            |birkhoffAverage ℝ T (C.indicator f₀) (N k) x -
              ∫ y, C.indicator f₀ y ∂μ|})
        atTop (nhds 1) := by
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, hlim⟩ :=
    exists_slow_convergence_zBirkhoffAverage_indicator hT hf₀ hf₀_nonneg hI₀ ha_pos ha_sum M hρ
  refine ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, ?_⟩
  refine hlim.congr fun k ↦ ?_
  let f : X → ℝ := C.indicator f₀
  let S : Set X :=
    {x : X | a k < |birkhoffAverage ℝ T f (N k) x - ∫ y, f y ∂μ|}
  have hpre : {x : X | a k < |zBirkhoffAverage T (N k) f x - ∫ y, f y ∂μ|} =
      (T : X → X) ⁻¹' S := by
    ext x
    simp only [S, mem_ofPred_eq, mem_preimage, zBirkhoffAverage_eq_birkhoffAverage_apply]
  have hSm : NullMeasurableSet S μ := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ |birkhoffAverage ℝ T f (N k) x - ∫ y, f y ∂μ|) μ :=
      ((aemeasurable_birkhoffAverage hT.toMeasurePreserving (hf₀.indicator hCm) (N k)).sub
        aestronglyMeasurable_const).norm
    exact h1.aemeasurable.nullMeasurable measurableSet_Ioi
  rw [hpre, measureReal_def, measureReal_def,
    hT.toMeasurePreserving.measure_preimage hSm]

/-- **Theorem 1** (0-indexed Mathlib `birkhoffAverage` observable form). -/
theorem exists_slow_convergence_birkhoffAverage
    [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ)
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hI₀ : 0 < ∫ x, f₀ x ∂μ)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    (M : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ → ℕ) (C : Set X) (f : X → ℝ),
      (∀ k, M k < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      1 - ρ < μ.real C ∧ f = C.indicator f₀ ∧ Integrable f μ ∧
      (1 / 2 : ℝ) * ∫ x, f₀ x ∂μ ≤ ∫ x, f x ∂μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : X | a k < |birkhoffAverage ℝ T f (N k) x - ∫ y, f y ∂μ|})
        atTop (nhds 1) := by
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, hIf, hlim⟩ :=
    exists_slow_convergence_birkhoffAverage_indicator hT hf₀ hf₀_nonneg hI₀ ha_pos ha_sum M hρ
  exact ⟨N, C, C.indicator f₀, hMN, hN_mono, hCm, hμC, rfl, hf₀.indicator hCm, hIf, hlim⟩

end Theorem1

/-! ### 3. Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete intended-domain non-vacuity witness for **Theorem 1**: on `AddCircle (1 : ℝ)` equipped
with its normalized Haar probability measure `AddCircle.haarAddCircle` and the irrational rotation
`x ↦ (√2 : AddCircle (1 : ℝ)) + x`, for `f₀ = 1`, any positive summable sequence `a : ℕ → ℝ`, and
`M k = k + 1`, there exist strictly increasing scales `N k > k + 1` and a measurable subset
`C ⊆ AddCircle (1 : ℝ)` with `μ.real C > 9 / 10` such that both the 1-indexed `zBirkhoffAverage`
and 0-indexed `birkhoffAverage` of `C.indicator 1` deviate from `∫ C.indicator 1 dμ` by more than
`a k` on a set of measure converging to `1`. -/
theorem exists_slow_convergence_irrationalRotation_witness
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) :
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
    let T : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := MeasurableEquiv.addLeft α
    ∃ (N : ℕ → ℕ) (C : Set (AddCircle (1 : ℝ))),
      (∀ k, k + 1 < N k) ∧ StrictMono N ∧ MeasurableSet C ∧
      (9 / 10 : ℝ) < μ.real C ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : AddCircle (1 : ℝ) | a k <
            |zBirkhoffAverage T (N k) (C.indicator fun _ ↦ (1 : ℝ)) x -
              ∫ y, C.indicator (fun _ ↦ (1 : ℝ)) y ∂μ|})
        atTop (nhds 1) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have : IsProbabilityMeasure μ := inferInstance
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [μ]
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
  have hord : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff]
    rintro ⟨m, hm, hzero⟩
    have hm_eq : m • α = 0 := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hzero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hm_eq
    rcases AddSubgroup.mem_zmultiples_iff.mp hm_eq with ⟨k, hk⟩
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    exact hirr ⟨(k : ℚ) / (m : ℚ), by
      push_cast
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm']
      linarith⟩
  let T : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := MeasurableEquiv.addLeft α
  have hT_erg : Ergodic T μ := by
    change Ergodic (α + ·) μ
    rw [← hvol_eq]
    exact AddCircle.ergodic_add_left.mpr hord
  have : IsAperiodic T μ := by
    rw [isAperiodic_iff]
    have hemp :
        {x : AddCircle (1 : ℝ) |
          ∃ m : ℕ, 1 ≤ m ∧ (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))^[m] x = x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m hm hmx
      have hit : ∀ k : ℕ, (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))^[k] x = k • α + x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          change α + (k • α + x) = (k + 1) • α + x
          rw [add_nsmul, one_nsmul, add_comm (k • α) α, add_assoc]
      rw [hit m] at hmx
      have hm0 : m • α = 0 := add_right_cancel (hmx.trans (zero_add x).symm)
      exact (addOrderOf_eq_zero_iff.mp hord) ⟨m, hm, by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hm0⟩
    rw [hemp, measure_empty]
  have : IsAtomless μ := IsAperiodic.isAtomless hT_erg.toMeasurePreserving
  have hf₀ : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) μ := integrable_const 1
  have hI₀ : 0 < ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂μ := by
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact zero_lt_one
  obtain ⟨N, C, hMN, hN_mono, hCm, hμC, _, hlim⟩ :=
    exists_slow_convergence_zBirkhoffAverage_indicator hT_erg hf₀ (fun _ ↦ zero_le_one) hI₀
      ha_pos ha_sum (fun k ↦ k + 1) (ρ := 1 / 10) (by norm_num)
  refine ⟨N, C, hMN, hN_mono, hCm, by linarith, hlim⟩

/-- Elementary descent: the only natural solution to `3 * a ^ 2 = 2 * b ^ 2` is `a = b = 0`. -/
private theorem nat_three_sq_eq_two_sq_zero :
    ∀ a b : ℕ, 3 * a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      exact ⟨rfl, by nlinarith⟩
    · have ha_dvd : 2 ∣ a :=
        Nat.prime_two.dvd_of_dvd_pow
          ((Nat.prime_two.dvd_mul.mp ⟨b ^ 2, h⟩).resolve_left (by decide))
      rcases ha_dvd with ⟨a', ha_eq⟩
      have h1 : b ^ 2 = 2 * (3 * a' ^ 2) := by rw [ha_eq] at h; linarith
      have hb_dvd : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow ⟨3 * a' ^ 2, h1⟩
      rcases hb_dvd with ⟨b', hb_eq⟩
      have h2 : 3 * a' ^ 2 = 2 * b' ^ 2 := by rw [hb_eq] at h1; linarith
      have ha'_zero : a' = 0 := (ih a' (by omega) b' h2).1
      omega

/-- Elementary descent: the only natural solution to `3 * a ^ 2 = b ^ 2` is `a = b = 0`. -/
private theorem nat_three_sq_eq_sq_zero :
    ∀ a b : ℕ, 3 * a ^ 2 = b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      exact ⟨rfl, by nlinarith⟩
    · have hp3 : Nat.Prime 3 := by decide
      have hb_dvd : 3 ∣ b := hp3.dvd_of_dvd_pow ⟨a ^ 2, h.symm⟩
      rcases hb_dvd with ⟨b', hb_eq⟩
      have h1 : a ^ 2 = 3 * b' ^ 2 := by rw [hb_eq] at h; linarith
      have ha_dvd : 3 ∣ a := hp3.dvd_of_dvd_pow ⟨b' ^ 2, h1⟩
      rcases ha_dvd with ⟨a', ha_eq⟩
      have h2 : 3 * a' ^ 2 = b' ^ 2 := by rw [ha_eq] at h1; linarith
      have ha'_zero : a' = 0 := (ih a' (by omega) b' h2).1
      omega

/-- Concrete intended-domain non-vacuity witness for **Theorem 2** (`n = 2`): on
`AddCircle (1 : ℝ)` equipped with Haar probability measure and the essentially free ergodic
`Fin 2 → ℤ` action `(z, x) ↦ z 0 • √2 + z 1 • √3 + x`, for any positive summable sequence
`a : ℕ → ℝ` and `M k = k + 1`, there exist strictly increasing scales `N k > k + 1` and an
integrable observable `f : AddCircle (1 : ℝ) → ℝ` whose 2-dimensional cubic ergodic averages
deviate from `∫ f dμ` by more than `a k` on a set of measure converging to `1`. -/
theorem exists_slow_convergence_cubeErgodicAverage_two_witness
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) :
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let α₀ : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
    let α₁ : AddCircle (1 : ℝ) := (Real.sqrt 3 : AddCircle (1 : ℝ))
    let T : (Fin 2 → ℤ) → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
      fun z x ↦ z 0 • α₀ + z 1 • α₁ + x
    ∃ (N : ℕ → ℕ) (f : AddCircle (1 : ℝ) → ℝ),
      (∀ k, k + 1 < N k) ∧ StrictMono N ∧ Integrable f μ ∧
      Tendsto
        (fun k : ℕ ↦
          μ.real {x : AddCircle (1 : ℝ) | a k <
            |cubeErgodicAverage 2 T (N k) f x - ∫ y, f y ∂μ|})
        atTop (nhds 1) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have : IsProbabilityMeasure μ := inferInstance
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [μ]
  let α₀ : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
  let α₁ : AddCircle (1 : ℝ) := (Real.sqrt 3 : AddCircle (1 : ℝ))
  let instAct : AddAction (Fin 2 → ℤ) (AddCircle (1 : ℝ)) :=
    { vadd := fun z x ↦ z 0 • α₀ + z 1 • α₁ + x
      zero_vadd := fun x ↦ by
        change (0 : Fin 2 → ℤ) 0 • α₀ + (0 : Fin 2 → ℤ) 1 • α₁ + x = x
        simp
      add_vadd := fun z₁ z₂ x ↦ by
        change (z₁ + z₂) 0 • α₀ + (z₁ + z₂) 1 • α₁ + x =
          z₁ 0 • α₀ + z₁ 1 • α₁ + (z₂ 0 • α₀ + z₂ 1 • α₁ + x)
        simp only [Pi.add_apply, add_zsmul]
        abel }
  have instMV2 : @MeasurableVAdd₂ (Fin 2 → ℤ) (AddCircle (1 : ℝ)) instAct.toVAdd _ _ :=
    ⟨measurable_from_prod_countable_right fun z ↦
      show Measurable (fun y : AddCircle (1 : ℝ) ↦ z 0 • α₀ + z 1 • α₁ + y) from
        measurable_const_add (z 0 • α₀ + z 1 • α₁)⟩
  have hord₀ : addOrderOf α₀ = 0 := by
    rw [addOrderOf_eq_zero_iff]
    rintro ⟨m, hm, hzero⟩
    have hm_eq : m • α₀ = 0 := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hzero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hm_eq
    rcases AddSubgroup.mem_zmultiples_iff.mp hm_eq with ⟨k, hk⟩
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    exact irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), by
      push_cast
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm']
      linarith⟩
  have hT₀_erg : Ergodic (α₀ + ·) μ := by
    rw [← hvol_eq]
    exact AddCircle.ergodic_add_left.mpr hord₀
  have : IsAtomless μ := by
    have haper : IsAperiodic (α₀ + ·) μ := by
      rw [isAperiodic_iff]
      have hemp :
          {x : AddCircle (1 : ℝ) | ∃ m : ℕ, 1 ≤ m ∧ (α₀ + ·)^[m] x = x} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro m hm hmx
        have hit : ∀ k : ℕ, (α₀ + ·)^[k] x = k • α₀ + x := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, add_nsmul, one_nsmul,
              add_comm (k • α₀) α₀, add_assoc]
        rw [hit m] at hmx
        have hm0 : m • α₀ = 0 := add_right_cancel (hmx.trans (zero_add x).symm)
        exact (addOrderOf_eq_zero_iff.mp hord₀) ⟨m, hm, by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hm0⟩
      rw [hemp, measure_empty]
    exact haper.isAtomless hT₀_erg.toMeasurePreserving
  have instErg : @ErgodicVAdd (Fin 2 → ℤ) (AddCircle (1 : ℝ)) instAct.toVAdd _ μ :=
    { measure_preimage_vadd := fun z _ hs ↦ by
        change μ ((fun x ↦ z 0 • α₀ + z 1 • α₁ + x) ⁻¹' _) = _
        rw [← hvol_eq]
        exact measure_preimage_add volume (z 0 • α₀ + z 1 • α₁) _
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦ by
        have h1 : (α₀ + ·) ⁻¹' s =ᵐ[μ] s := by
          have h := hinv ![1, 0]
          change (fun x ↦ (![1, 0] : Fin 2 → ℤ) 0 • α₀ +
            (![1, 0] : Fin 2 → ℤ) 1 • α₁ + x) ⁻¹' s =ᵐ[μ] s at h
          simpa using h
        exact Filter.eventuallyEmptyOrUniv_iff'.mpr
          (hT₀_erg.ae_empty_or_univ hs.nullMeasurableSet h1) }
  have hfree : ∀ z : Fin 2 → ℤ, z ≠ 0 →
      μ {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ instAct.toVAdd z x = x} = 0 := by
    intro z hz
    have hemp : {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ instAct.toVAdd z x = x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      have h0 : z 0 • α₀ + z 1 • α₁ = 0 := add_right_cancel (hx.trans (zero_add x).symm)
      have hmk :
          (((z 0 : ℝ) * Real.sqrt 2 + (z 1 : ℝ) * Real.sqrt 3 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have h0' :
            ((z 0 • Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) +
              ((z 1 • Real.sqrt 3 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul]
          exact h0
        rw [← QuotientAddGroup.mk_add] at h0'
        simpa [zsmul_eq_mul] using h0'
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      rcases AddSubgroup.mem_zmultiples_iff.mp hmk with ⟨k, hk⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      have hsq :
          3 * (z 1 : ℝ) ^ 2 =
            (k : ℝ) ^ 2 + 2 * (z 0 : ℝ) ^ 2 - 2 * (k : ℝ) * (z 0 : ℝ) * Real.sqrt 2 := by
        have hsub : (z 1 : ℝ) * Real.sqrt 3 = (k : ℝ) - (z 0 : ℝ) * Real.sqrt 2 := by linarith
        have h2 := congrArg (fun t : ℝ ↦ t ^ 2) hsub
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [h2, hs2, hs3]
      by_cases hkz : k = 0 ∨ z 0 = 0
      · rcases hkz with rfl | hz0
        · have hint : 3 * (z 1) ^ 2 = 2 * (z 0) ^ 2 := by
            have hreal : (3 * (z 1) ^ 2 : ℤ) = (2 * (z 0) ^ 2 : ℤ) := by
              exact_mod_cast (show (3 : ℝ) * (z 1 : ℝ) ^ 2 = 2 * (z 0 : ℝ) ^ 2 by
                simp at hsq; linarith)
            exact hreal
          have hnat : 3 * (z 1).natAbs ^ 2 = 2 * (z 0).natAbs ^ 2 := by
            zify
            simpa [sq_abs] using hint
          have hboth := nat_three_sq_eq_two_sq_zero (z 1).natAbs (z 0).natAbs hnat
          apply hz
          ext i
          fin_cases i
          · exact Int.natAbs_eq_zero.mp hboth.2
          · exact Int.natAbs_eq_zero.mp hboth.1
        · have hint : 3 * (z 1) ^ 2 = k ^ 2 := by
            have hreal : (3 * (z 1) ^ 2 : ℤ) = (k ^ 2 : ℤ) := by
              exact_mod_cast (show (3 : ℝ) * (z 1 : ℝ) ^ 2 = (k : ℝ) ^ 2 by
                simp [hz0] at hsq; linarith)
            exact hreal
          have hnat : 3 * (z 1).natAbs ^ 2 = k.natAbs ^ 2 := by
            zify
            simpa [sq_abs] using hint
          have hz1 : z 1 = 0 :=
            Int.natAbs_eq_zero.mp (nat_three_sq_eq_sq_zero (z 1).natAbs k.natAbs hnat).1
          apply hz
          ext i
          fin_cases i
          · exact hz0
          · exact hz1
      · push Not at hkz
        exact False.elim (irrational_sqrt_two
          ⟨((k ^ 2 + 2 * (z 0) ^ 2 - 3 * (z 1) ^ 2 : ℤ) : ℚ) /
            ((2 * k * z 0 : ℤ) : ℚ), by
            push_cast
            have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkz.1
            have hz0' : (z 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkz.2
            have hd : 2 * (k : ℝ) * (z 0 : ℝ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero hk') hz0'
            field_simp [hd]
            linarith⟩)
    rw [hemp, measure_empty]
  exact @exists_slow_convergence_cubeErgodicAverage_l1 2 (AddCircle (1 : ℝ)) _ instAct _ instMV2
    (by decide) μ _ _ instErg hfree a ha_pos ha_sum (fun k ↦ k + 1)

/-- Sharpness witness: on the atomic 1-point probability space `(Unit, Measure.dirac ())`, for any
map `T : Unit → Unit`, any observable `f : Unit → ℝ`, any positive threshold `a > 0`, and any scale
`N ≥ 1`, `{x : Unit | a < |zBirkhoffAverage T N f x - ∫ y, f y ∂(Measure.dirac ())|} = ∅`,
demonstrating that the atomlessness / aperiodicity hypothesis is indispensable for slow convergence.
-/
theorem not_exists_slow_convergence_dirac_unit (T : Unit → Unit) (f : Unit → ℝ) {N : ℕ}
    (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (Measure.dirac ()).real
      {x : Unit | a < |zBirkhoffAverage T N f x - ∫ y, f y ∂(Measure.dirac ())|} = 0 := by
  have hemp :
      {x : Unit | a < |zBirkhoffAverage T N f x - ∫ y, f y ∂(Measure.dirac ())|} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hconst : f = fun _ ↦ f () := by
      ext u
      rfl
    have havg : zBirkhoffAverage T N f x = f () := by
      rw [hconst, zBirkhoffAverage_const T hN (f ())]
    have hint : ∫ y, f y ∂(Measure.dirac ()) = f () := integral_dirac f ()
    rw [havg, hint, sub_self, abs_zero]
    exact ha.le
  rw [hemp, measureReal_empty]

end Witnesses

end Papers.arxiv_2507_16740
