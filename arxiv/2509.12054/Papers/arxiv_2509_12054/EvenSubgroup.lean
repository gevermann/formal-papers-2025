module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Skvortsov,
"Analogues of s-potential and s-energy of mass distribution on Cantor dyadic group and their
relation to Hausdorff dimension", arXiv:2509.12054 (v1), https://arxiv.org/abs/2509.12054.
Original paper copyright (c) 2025 Valentin Skvortsov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.12054/README.md.
-/

public import Papers.arxiv_2509_12054.WalshFourierEnergy

/-!
# Singular Cantor Subgroup `E_even`, Dimension `1/2`, and Non-Vacuity Witnesses

This module constructs the singular closed dyadic subgroup `E_even ⊆ CantorDyadicGroup` of
sequences supported on even coordinates, its additive embedding `evenEmbed`, and its atomless
pushforward Haar probability measure `evenHaar`. We show that `haar evenSubgroupSet = 0`, compute
the exact `s`-energy `rieszEnergy s evenHaar = ENNReal.ofReal ((2 - 2 ^ (2 * s))⁻¹)` for
`0 < s < 1 / 2` and divergence `rieszEnergy s evenHaar = ⊤` for `1 / 2 ≤ s`, establish
`dimH evenSubgroupSet = (2 : ℝ≥0∞)⁻¹`, prove the corresponding summability and divergence results
for the Walsh–Fourier–Stieltjes energy series of `evenHaar`, and record unconditional
joint-hypothesis non-vacuity witnesses for Valentin Skvortsov (`arXiv:2509.12054v1`).

All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.
-/

public section

namespace Papers.arxiv_2509_12054

open CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Even-Coordinate Embedding and Closed Subgroup `E_even` -/

/-- Additive group embedding `CantorDyadicGroup →+ CantorDyadicGroup` placing coordinate `y m` at
even index `2 * m` and `0` at odd index `2 * m + 1`. -/
def evenEmbed : CantorDyadicGroup →+ CantorDyadicGroup where
  toFun y := ofSeq fun i ↦ if i % 2 = 0 then y (i / 2) else 0
  map_zero' := by
    ext i
    change (if i % 2 = 0 then (0 : CantorDyadicGroup) (i / 2) else 0) = 0
    split_ifs <;> rfl
  map_add' x y := by
    ext i
    change (if i % 2 = 0 then (x + y) (i / 2) else 0) =
      (if i % 2 = 0 then x (i / 2) else 0) + (if i % 2 = 0 then y (i / 2) else 0)
    split_ifs <;> simp

/-- Definitional unfolding of `evenEmbed`. -/
theorem evenEmbed_def (y : CantorDyadicGroup) :
    evenEmbed y = ofSeq fun i ↦ if i % 2 = 0 then y (i / 2) else 0 := by
  rfl

/-- Coordinatewise evaluation of `evenEmbed y`. -/
theorem evenEmbed_apply (y : CantorDyadicGroup) (i : ℕ) :
    evenEmbed y i = if i % 2 = 0 then y (i / 2) else 0 := by
  rfl

/-- On even indices `2 * m`, `evenEmbed y (2 * m) = y m`. -/
@[simp, grind =] theorem evenEmbed_apply_two_mul (y : CantorDyadicGroup) (m : ℕ) :
    evenEmbed y (2 * m) = y m := by
  simp [evenEmbed_apply]

/-- On odd indices `2 * m + 1`, `evenEmbed y (2 * m + 1) = 0`. -/
@[simp, grind =] theorem evenEmbed_apply_two_mul_add_one (y : CantorDyadicGroup) (m : ℕ) :
    evenEmbed y (2 * m + 1) = 0 := by
  simp [evenEmbed_apply, Nat.add_mod]

/-- Continuity of `evenEmbed`. -/
@[fun_prop] theorem continuous_evenEmbed : Continuous evenEmbed := by
  have hfun : (evenEmbed : CantorDyadicGroup → CantorDyadicGroup) =
      fun y ↦ ofSeq fun i ↦ if i % 2 = 0 then y (i / 2) else 0 :=
    funext evenEmbed_def
  rw [hfun]
  refine toSeqHomeomorph.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i % 2 = 0
  · simp only [hi, ↓reduceIte]; exact continuous_apply (i / 2)
  · simp only [hi, ↓reduceIte]; exact continuous_const

/-- Injectivity of `evenEmbed`. -/
theorem evenEmbed_injective : Injective evenEmbed := fun x y h ↦
  CantorDyadicGroup.ext fun m ↦ by
    simpa using congrArg (fun z : CantorDyadicGroup ↦ z (2 * m)) h

/-- The singular closed dyadic subgroup `E_even = range evenEmbed` of sequences in
`CantorDyadicGroup` whose odd coordinates vanish. -/
def evenSubgroupSet : Set CantorDyadicGroup := range evenEmbed

/-- Definitional unfolding of `evenSubgroupSet`. -/
theorem evenSubgroupSet_def : evenSubgroupSet = range evenEmbed := by
  rfl

/-- Membership characterization: `x ∈ evenSubgroupSet` iff `x (2 * m + 1) = 0` for all `m`. -/
@[simp, grind =] theorem mem_evenSubgroupSet_iff {x : CantorDyadicGroup} :
    x ∈ evenSubgroupSet ↔ ∀ m : ℕ, x (2 * m + 1) = 0 := by
  rw [evenSubgroupSet_def]
  refine ⟨?_, fun hx ↦ ⟨ofSeq fun m ↦ x (2 * m), CantorDyadicGroup.ext fun i ↦ ?_⟩⟩
  · rintro ⟨y, rfl⟩ m; simp
  · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · simp
    · simp [hx m]

/-- Set-comprehension characterization of `evenSubgroupSet`. -/
theorem evenSubgroupSet_eq :
    evenSubgroupSet = {x : CantorDyadicGroup | ∀ m : ℕ, x (2 * m + 1) = 0} := by
  ext x; simp

/-- `evenSubgroupSet` is closed in `CantorDyadicGroup`. -/
theorem isClosed_evenSubgroupSet : IsClosed evenSubgroupSet := by
  rw [evenSubgroupSet_def]
  exact (isCompact_range continuous_evenEmbed).isClosed

/-! ### 2. Pushforward Haar Measure `evenHaar` and Haar Nullity of `evenSubgroupSet` -/

/-- Pushforward of normalized Haar measure `haar` along `evenEmbed`, supported on
`evenSubgroupSet`. -/
noncomputable def evenHaar : Measure CantorDyadicGroup := Measure.map evenEmbed haar

/-- Definitional unfolding of `evenHaar`. -/
theorem evenHaar_def : evenHaar = Measure.map evenEmbed haar := by
  rfl

/-- `evenHaar` is a probability measure on `CantorDyadicGroup`. -/
instance instIsProbabilityMeasureEvenHaar : IsProbabilityMeasure evenHaar where
  measure_univ := by
    rw [evenHaar_def, Measure.map_apply continuous_evenEmbed.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- `evenHaar` has no atoms (`evenHaar {x} = 0` for all `x`). -/
instance instNullSingletonClassEvenHaar : NullSingletonClass evenHaar where
  measure_singleton x := by
    rw [evenHaar_def,
      Measure.map_apply continuous_evenEmbed.measurable (MeasurableSet.singleton x)]
    rcases em (∃ y, evenEmbed y = x) with ⟨y, rfl⟩ | hx
    · have hpre : evenEmbed ⁻¹' {evenEmbed y} = {y} :=
        ext fun z ↦ by simp [evenEmbed_injective.eq_iff]
      rw [hpre, measure_singleton]
    · have hpre : evenEmbed ⁻¹' {x} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ⟨y, hy⟩
      rw [hpre, measure_empty]

/-- `evenHaar` assigns full measure `1` to `evenSubgroupSet`. -/
theorem evenHaar_evenSubgroupSet : evenHaar evenSubgroupSet = 1 := by
  rw [evenHaar_def,
    Measure.map_apply continuous_evenEmbed.measurable isClosed_evenSubgroupSet.measurableSet,
    evenSubgroupSet_def, preimage_range, measure_univ]

/-- `evenHaar` assigns measure `0` to the complement `evenSubgroupSetᶜ`. -/
theorem evenHaar_compl_evenSubgroupSet : evenHaar evenSubgroupSetᶜ = 0 := by
  rw [evenHaar_def,
    Measure.map_apply continuous_evenEmbed.measurable
      isClosed_evenSubgroupSet.measurableSet.compl,
    evenSubgroupSet_def, preimage_compl, preimage_range, compl_univ, measure_empty]

/-- `evenSubgroupSet` has normalized Haar measure `0` (`haar evenSubgroupSet = 0`). -/
theorem haar_evenSubgroupSet : haar evenSubgroupSet = 0 := by
  have hle : ∀ n : ℕ, haar evenSubgroupSet ≤ (2 : ℝ≥0∞)⁻¹ ^ n := fun n ↦ by
    let shift : (Fin n → ZMod 2) → CantorDyadicGroup := fun v ↦
      ofSeq fun i ↦ if h : i % 2 = 1 ∧ i / 2 < n then v ⟨i / 2, h.2⟩ else 0
    let T : (Fin n → ZMod 2) → Set CantorDyadicGroup :=
      fun v ↦ (fun x ↦ x + shift v) ⁻¹' evenSubgroupSet
    have hT_meas : ∀ v, MeasurableSet (T v) := fun v ↦
      isClosed_evenSubgroupSet.measurableSet.preimage
        (continuous_id.add continuous_const).measurable
    have hT_haar : ∀ v, haar (T v) = haar evenSubgroupSet := fun v ↦
      measure_preimage_add_right haar (shift v) evenSubgroupSet
    have hT_disj : Pairwise (fun v w : Fin n → ZMod 2 ↦ Disjoint (T v) (T w)) := by
      intro v w hvw
      rw [disjoint_left]
      intro x hxv hxw
      apply hvw
      ext m
      have hxv' := mem_evenSubgroupSet_iff.mp hxv m.1
      have hxw' := mem_evenSubgroupSet_iff.mp hxw m.1
      have hmod : (2 * m.1 + 1) % 2 = 1 := by omega
      have hdiv : (2 * m.1 + 1) / 2 = m.1 := by omega
      have hsv : shift v (2 * m.1 + 1) = v m := by
        simp only [shift, ofSeq_apply, hmod, hdiv, m.isLt, and_self, ↓reduceDIte]
      have hsw : shift w (2 * m.1 + 1) = w m := by
        simp only [shift, ofSeq_apply, hmod, hdiv, m.isLt, and_self, ↓reduceDIte]
      rw [CantorDyadicGroup.add_apply, hsv] at hxv'
      rw [CantorDyadicGroup.add_apply, hsw] at hxw'
      exact add_left_cancel (hxv'.trans hxw'.symm)
    have hmul : (2 ^ n : ℝ≥0∞) * haar evenSubgroupSet ≤ 1 := by
      calc
        (2 ^ n : ℝ≥0∞) * haar evenSubgroupSet
            = ∑ _v : Fin n → ZMod 2, haar evenSubgroupSet := by
              simp [Finset.sum_const, ZMod.card, Fintype.card_fin]
        _ = ∑ v : Fin n → ZMod 2, haar (T v) := Finset.sum_congr rfl fun v _ ↦ (hT_haar v).symm
        _ = haar (⋃ v ∈ (Finset.univ : Finset (Fin n → ZMod 2)), T v) :=
          (measure_biUnion_finset (fun v _ w _ hne ↦ hT_disj hne) fun v _ ↦ hT_meas v).symm
        _ ≤ haar Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have h2n0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
    have h2ntop : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    calc
      haar evenSubgroupSet
          = (2 : ℝ≥0∞)⁻¹ ^ n * ((2 ^ n : ℝ≥0∞) * haar evenSubgroupSet) := by
            rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2n0 h2ntop, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n * 1 := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ n := mul_one _
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim hle)

/-! ### 3. Exact `s`-Energy and Critical `s = 1 / 2` Threshold on `evenHaar` -/

private theorem firstNonzero_evenEmbed {y : CantorDyadicGroup} (hy : y ≠ 0) :
    firstNonzero (evenEmbed y) = 2 * firstNonzero y := by
  have hev : evenEmbed y ≠ 0 :=
    fun h ↦ hy (evenEmbed_injective (h.trans evenEmbed.map_zero.symm))
  have h1 : evenEmbed y (2 * firstNonzero y) = 1 := by
    rw [evenEmbed_apply_two_mul, apply_firstNonzero_eq_one hy]
  have h0 : ∀ i < 2 * firstNonzero y, evenEmbed y i = 0 := by
    intro i hi
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [evenEmbed_apply_two_mul]
      exact apply_eq_zero_of_lt_firstNonzero (by omega)
    · exact evenEmbed_apply_two_mul_add_one y m
  by_contra hne
  rcases lt_trichotomy (firstNonzero (evenEmbed y)) (2 * firstNonzero y) with hlt | heq | hgt
  · have hbad := h0 _ hlt
    rw [apply_firstNonzero_eq_one hev] at hbad
    exact (by decide : (1 : ZMod 2) ≠ 0) hbad
  · exact hne heq
  · have hbad := apply_eq_zero_of_lt_firstNonzero hgt
    rw [h1] at hbad
    exact (by decide : (1 : ZMod 2) ≠ 0) hbad

private theorem rieszKernel_evenEmbed (s : ℝ) (y : CantorDyadicGroup) :
    rieszKernel s (evenEmbed y) = rieszKernel (2 * s) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hev : evenEmbed y ≠ 0 :=
      fun h ↦ hy (evenEmbed_injective (h.trans evenEmbed.map_zero.symm))
    rw [rieszKernel_of_ne_zero s hev, rieszKernel_of_ne_zero (2 * s) hy,
      firstNonzero_evenEmbed hy]
    congr 1
    push_cast
    ring

private theorem rieszPotential_evenHaar_evenEmbed (s : ℝ) (x : CantorDyadicGroup) :
    rieszPotential s evenHaar (evenEmbed x) = rieszPotential (2 * s) haar x := by
  rw [rieszPotential_def, evenHaar_def,
    lintegral_map (f := fun y ↦ ENNReal.ofReal (rieszKernel s (evenEmbed x - y)))
      (ENNReal.measurable_ofReal.comp
        ((measurable_rieszKernel s).comp (continuous_sub_left (evenEmbed x)).measurable))
      continuous_evenEmbed.measurable]
  simp_rw [← map_sub evenEmbed, rieszKernel_evenEmbed]
  exact (rieszPotential_def (2 * s) haar x).symm

private theorem rieszEnergy_evenHaar_eq (s : ℝ) :
    rieszEnergy s evenHaar = rieszEnergy (2 * s) haar := by
  have houter := lintegral_map (μ := haar)
    (measurable_rieszPotential s evenHaar) continuous_evenEmbed.measurable
  calc
    rieszEnergy s evenHaar =
        ∫⁻ u, rieszPotential s evenHaar u ∂(Measure.map evenEmbed haar) := by
      rw [rieszEnergy_def]
      exact congrArg (fun ν ↦ ∫⁻ u, rieszPotential s evenHaar u ∂ν) evenHaar_def
    _ = ∫⁻ x, rieszPotential (2 * s) haar x ∂haar := by
      rw [houter]; simp_rw [rieszPotential_evenHaar_evenEmbed]
    _ = rieszEnergy (2 * s) haar := (rieszEnergy_def (2 * s) haar).symm

/-- For `0 < s < 1 / 2`, the dyadic `s`-energy of `evenHaar` equals
`ENNReal.ofReal ((2 - 2 ^ (2 * s))⁻¹)`. -/
theorem rieszEnergy_evenHaar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    rieszEnergy s evenHaar = ENNReal.ofReal ((2 - (2 : ℝ) ^ (2 * s))⁻¹) := by
  rw [rieszEnergy_evenHaar_eq, rieszEnergy_haar (by linarith) (by linarith)]

/-- For `0 < s < 1 / 2`, `rieszEnergy s evenHaar` is finite (`≠ ⊤`). -/
theorem rieszEnergy_evenHaar_ne_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    rieszEnergy s evenHaar ≠ ⊤ := by
  rw [rieszEnergy_evenHaar hs0 hs1]
  exact ENNReal.ofReal_ne_top

/-- At and above the critical exponent `1 / 2 ≤ s`, `rieszEnergy s evenHaar = ⊤`. -/
theorem rieszEnergy_evenHaar_eq_top_of_half_le {s : ℝ} (hs : 1 / 2 ≤ s) :
    rieszEnergy s evenHaar = ⊤ := by
  rw [rieszEnergy_evenHaar_eq]
  exact rieszEnergy_eq_top_of_one_le (by linarith) (by simp)

/-! ### 4. Exact Hausdorff Dimension `1/2` of `evenSubgroupSet` and Non-Vacuity Witness -/

/-- The `(1 / 2)`-dimensional Hausdorff measure of `evenSubgroupSet` is at most `1`. -/
theorem hausdorffMeasure_half_evenSubgroupSet_le_one :
    μH[(1 / 2 : ℝ)] evenSubgroupSet ≤ 1 := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (2 * n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp h2n
  let t : (n : ℕ) → Fin (2 ^ n) → Set CantorDyadicGroup :=
    fun n j ↦ dyadicCoset (2 * n) (evenEmbed (dyadicEnumRep n j))
  have hdiam : ∀ (n : ℕ) (j : Fin (2 ^ n)),
      Metric.ediam (t n j) ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * n) := fun n j ↦ by
    rw [ediam_dyadicCoset]
  have hcov : ∀ n : ℕ, evenSubgroupSet ⊆ ⋃ j : Fin (2 ^ n), t n j := fun n x hx ↦ by
    rw [evenSubgroupSet_def] at hx
    obtain ⟨y, rfl⟩ := hx
    have hy_univ : y ∈ ⋃ j : Fin (2 ^ n), dyadicEnumCoset n j := by
      rw [iUnion_dyadicEnumCoset]
      trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy_univ
    rw [dyadicEnumCoset_eq_dyadicCoset] at hj
    refine mem_iUnion.mpr ⟨j, mem_dyadicCoset_iff.mpr fun i hi ↦ ?_⟩
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · simp only [evenEmbed_apply_two_mul]
      exact mem_dyadicCoset_iff.mp hj m (by omega)
    · simp only [evenEmbed_apply_two_mul_add_one]
  have hle := Measure.hausdorffMeasure_le_liminf_sum (1 / 2 : ℝ) evenSubgroupSet
    (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (2 * n)) hlim t
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  refine hle.trans ?_
  have hsum : (fun n : ℕ ↦ ∑ j : Fin (2 ^ n), Metric.ediam (t n j) ^ (1 / 2 : ℝ)) =
      fun _ ↦ (1 : ℝ≥0∞) := funext fun n ↦ by
    have hterm : ∀ j : Fin (2 ^ n),
        Metric.ediam (t n j) ^ (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ n := fun j ↦ by
      rw [ediam_dyadicCoset, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 * n : ℕ) : ℝ) * (1 / 2 : ℝ) = (n : ℝ) by push_cast; ring,
        ENNReal.rpow_natCast]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← ENNReal.inv_pow]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [hsum, liminf_const]

/-- The Hausdorff dimension of `evenSubgroupSet` equals `(2 : ℝ≥0∞)⁻¹`. -/
theorem dimH_evenSubgroupSet : dimH evenSubgroupSet = (2 : ℝ≥0∞)⁻¹ := by
  have hupper : dimH evenSubgroupSet ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hne_top : μH[((2⁻¹ : ℝ≥0) : ℝ)] evenSubgroupSet ≠ ⊤ := by
      have hhalf_coe : ((2⁻¹ : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf_coe]
      exact ne_of_lt
        (lt_of_le_of_lt hausdorffMeasure_half_evenSubgroupSet_le_one ENNReal.one_lt_top)
    have hle : dimH evenSubgroupSet ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top hne_top
    simpa [ENNReal.coe_inv] using hle
  refine le_antisymm hupper ?_
  have hdim_ne_top : dimH evenSubgroupSet ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hupper (ENNReal.inv_lt_top.mpr (by norm_num)))
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [hhalf, ENNReal.ofReal_le_iff_le_toReal hdim_ne_top]
  by_contra! hlt
  let s : ℝ := max (1 / 4 : ℝ) ((dimH evenSubgroupSet).toReal + 1 / 2) / 2
  have hs0 : 0 < s := by
    have hmax : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) ((dimH evenSubgroupSet).toReal + 1 / 2) :=
      le_max_left _ _
    dsimp [s]
    linarith
  have hs1 : s < 1 / 2 := by
    have hmax : max (1 / 4 : ℝ) ((dimH evenSubgroupSet).toReal + 1 / 2) < 1 :=
      max_lt (by norm_num) (by linarith)
    dsimp [s]
    linarith
  have hdim_le : ENNReal.ofReal s ≤ dimH evenSubgroupSet :=
    ofReal_le_dimH_of_rieszEnergy_ne_top hs0 (by linarith)
      (by simp [evenHaar_evenSubgroupSet]) (rieszEnergy_evenHaar_ne_top hs0 hs1)
  have hs_le : s ≤ (dimH evenSubgroupSet).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hdim_ne_top).mp hdim_le
  have hmax : (dimH evenSubgroupSet).toReal + 1 / 2 ≤
      max (1 / 4 : ℝ) ((dimH evenSubgroupSet).toReal + 1 / 2) := le_max_right _ _
  dsimp [s] at hs_le
  linarith

/-- For `0 < s < 1 / 2`, the Walsh–Fourier–Stieltjes energy series of the singular Cantor measure
`evenHaar` on `evenSubgroupSet` is summable. -/
theorem summable_walshCoeff_evenHaar {s : ℝ} (hs0 : 0 < s) (hs12 : s < 1 / 2) :
    Summable (fun k : ℕ ↦ walshCoeff (rieszKernel s) k * measureWalshCoeff evenHaar k ^ 2) :=
  (rieszEnergy_ne_top_iff_summable_walshCoeff hs0 (by linarith) evenHaar).mp
    (rieszEnergy_evenHaar_ne_top hs0 hs12)

/-- Exact closed-form value `(2 - 2 ^ (2 * s))⁻¹` of the Walsh–Fourier–Stieltjes energy series of
`evenHaar` for `0 < s < 1 / 2`. -/
theorem tsum_walshCoeff_evenHaar {s : ℝ} (hs0 : 0 < s) (hs12 : s < 1 / 2) :
    ∑' k : ℕ, walshCoeff (rieszKernel s) k * measureWalshCoeff evenHaar k ^ 2 =
      (2 - (2 : ℝ) ^ (2 * s))⁻¹ := by
  have h2s_lt : (2 : ℝ) ^ (2 * s) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (by linarith : 2 * s < 1)
  rw [← toReal_rieszEnergy_eq_tsum_walshCoeff hs0 (by linarith)
      (rieszEnergy_evenHaar_ne_top hs0 hs12),
    rieszEnergy_evenHaar hs0 hs12, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))]

/-- For `0 < s < 1 / 2`, the weighted Walsh–Fourier–Stieltjes series
`∑ k, ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff evenHaar (k + 1) ^ 2` is summable. -/
theorem summable_rpow_measureWalshCoeff_evenHaar {s : ℝ} (hs0 : 0 < s) (hs12 : s < 1 / 2) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff evenHaar (k + 1) ^ 2) :=
  (summable_walshCoeff_rieszKernel_iff_rpow hs0 (by linarith) evenHaar).mp
    (summable_walshCoeff_evenHaar hs0 hs12)

/-- Critical threshold sharpness in the Walsh–Fourier domain: for `1 / 2 ≤ s < 1`, the series
`∑ k, walshCoeff (rieszKernel s) k * measureWalshCoeff evenHaar k ^ 2` is not summable. -/
theorem not_summable_walshCoeff_evenHaar_of_half_le {s : ℝ} (hs12 : 1 / 2 ≤ s) (hs1 : s < 1) :
    ¬ Summable (fun k : ℕ ↦ walshCoeff (rieszKernel s) k * measureWalshCoeff evenHaar k ^ 2) :=
  fun hsum ↦ (rieszEnergy_ne_top_iff_summable_walshCoeff (by linarith) hs1 evenHaar).mpr hsum
    (rieszEnergy_evenHaar_eq_top_of_half_le hs12)

/-- Critical threshold sharpness for Remark 1's weighted series on `evenHaar`: for `1 / 2 ≤ s < 1`,
`∑ k, ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff evenHaar (k + 1) ^ 2` is not summable. -/
theorem not_summable_rpow_measureWalshCoeff_evenHaar_of_half_le {s : ℝ} (hs12 : 1 / 2 ≤ s)
    (hs1 : s < 1) :
    ¬ Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff evenHaar (k + 1) ^ 2) :=
  fun hsum ↦ not_summable_walshCoeff_evenHaar_of_half_le hs12 hs1
    ((summable_walshCoeff_rieszKernel_iff_rpow (by linarith) hs1 evenHaar).mpr hsum)

/-- Unconditional joint-hypothesis non-vacuity witness at `s = 1 / 4`, `μ = evenHaar`, and
`E = evenSubgroupSet` (a closed Haar-null subgroup). -/
theorem nonvacuity_theorem1_evenHaar :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧ haar evenSubgroupSet = 0 ∧
      evenHaar evenSubgroupSet ≠ 0 ∧ rieszEnergy (1 / 4) evenHaar ≠ ⊤ ∧
      ENNReal.ofReal (1 / 4) ≤ dimH evenSubgroupSet :=
  ⟨by norm_num, by norm_num, haar_evenSubgroupSet, by simp [evenHaar_evenSubgroupSet],
    rieszEnergy_evenHaar_ne_top (by norm_num) (by norm_num),
    ofReal_le_dimH_of_rieszEnergy_ne_top (by norm_num) (by norm_num)
      (by simp [evenHaar_evenSubgroupSet])
      (rieszEnergy_evenHaar_ne_top (by norm_num) (by norm_num))⟩

/-- Unconditional joint-hypothesis non-vacuity witness instantiating Theorem 2, Theorem 3, and
Remark 1 on the singular closed subgroup `evenSubgroupSet` (`s = 1 / 4`, `μ = evenHaar`). -/
theorem nonvacuity_walshFourier_evenHaar :
    rieszEnergy (1 / 4) evenHaar =
      ∑' k : ℕ, ENNReal.ofReal
        (walshCoeff (rieszKernel (1 / 4)) k * measureWalshCoeff evenHaar k ^ 2) ∧
    Summable (fun k : ℕ ↦
      walshCoeff (rieszKernel (1 / 4)) k * measureWalshCoeff evenHaar k ^ 2) ∧
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ ((1 / 4 : ℝ) - 1) * measureWalshCoeff evenHaar (k + 1) ^ 2) ∧
    ENNReal.ofReal (1 / 4) ≤ dimH evenSubgroupSet :=
  ⟨rieszEnergy_eq_tsum_walshCoeff (by norm_num) (by norm_num) evenHaar,
    summable_walshCoeff_evenHaar (by norm_num) (by norm_num),
    summable_rpow_measureWalshCoeff_evenHaar (by norm_num) (by norm_num),
    ofReal_le_dimH_of_summable_rpow_measureWalshCoeff (by norm_num) (by norm_num)
      (by simp [evenHaar_evenSubgroupSet])
      (summable_rpow_measureWalshCoeff_evenHaar (by norm_num) (by norm_num))⟩

end Papers.arxiv_2509_12054
