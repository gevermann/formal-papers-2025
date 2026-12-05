module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 2D Lattice Counting, Polar Sector Integrals, and Modular Counting

Supporting analytic and discrete counting lemmas for Sections 8.1--8.5 (`PropositionOrbits2D`,
`TheoremProjection2D`, `TheoremPerimeterOrbitsDisk`, and `Theorem_rmodd`) of `arXiv:2509.17838v1`:

* **Euclidean lattice and Gauss circle**: `toEuclid`, `diskLattice`, `mem_diskLattice_iff_norm`,
  `exists_abs_card_diskLattice_sub_pi_mul_sq_le`, `isBigO_card_diskLattice_sub_pi_mul_sq`.
* **Ray-bounded sectors and sums**: `rayDiskSector`, `latticeInSector`,
  `exists_abs_card_latticeInSector_sub_volume_le`, `isBigO_card_latticeInSector_sub_volume`,
  `exists_abs_sum_latticeInSector_sub_integral_le`, `isBigO_sum_latticeInSector_sub_integral`.
* **Polar wedges and trig integrals**: `planarWedge`, `volume_real_planarWedge`,
  `integral_planarWedge_linear`, `rayDiskSector_sdiff_zero_eq_planarWedge`,
  `volume_real_rayDiskSector_proj2D`, `integral_rayDiskSector_S1`, `integral_rayDiskSector_S2`,
  `integral_rayDiskSector_S3`, `arctan_two_sub_arctan_half_pos`, `cos_arctan_two`,
  `sin_arctan_two`, `cos_arctan_half`, `sin_arctan_half`, `arctan_half_add_arctan_two`,
  `integral_sector1_angle`, `integral_sector2_angle`, `integral_sector3_angle`,
  `integral_sector3_angle_shifted`, `sum_sector_angle_integrals`,
  `sum_sector_angle_integrals_shifted`.
* **Modular intervals and power sums**: `countModEqIcc`, `abs_countModEqIcc_sub_le`,
  `abs_countModEqIcc_sub_le_two`, `sum_Icc_real_eq`, `abs_sum_Icc_real_sub_le`,
  `isBigO_sum_Icc_real_sub`, `sum_Icc_sq_real_eq`, `abs_sum_Icc_sq_real_sub_le`,
  `isBigO_sum_Icc_sq_real_sub`.

Source correspondence: lattice disk/sector error estimates and exact angular integrals for
Sections 8.1--8.5 of `arXiv:2509.17838v1`. All results use standard Lean axioms.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2509_17838

open Filter Function MeasureTheory Set
open scoped Real

/-! ### 1. Euclidean Lattice Embedding and Gauss Circle Theorem -/

/-- Canonical embedding of `ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclid (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

theorem toEuclid_def :
    toEuclid = fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by rfl

theorem toEuclid_apply (p : ℤ × ℤ) :
    toEuclid p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by rfl

@[simp] theorem toEuclid_apply_zero (p : ℤ × ℤ) : toEuclid p 0 = (p.1 : ℝ) := by rfl
@[simp] theorem toEuclid_apply_one (p : ℤ × ℤ) : toEuclid p 1 = (p.2 : ℝ) := by rfl

theorem toEuclid_norm_sq (p : ℤ × ℤ) : ‖toEuclid p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, toEuclid_apply_zero, toEuclid_apply_one]

theorem toEuclid_injective : Function.Injective toEuclid := fun _ _ hpq ↦
  Prod.ext (by simpa using congrArg (fun v ↦ v 0) hpq)
    (by simpa using congrArg (fun v ↦ v 1) hpq)

/-- Lattice points `(x, y) ∈ ℤ × ℤ` inside the closed Euclidean disk of radius `R`. -/
noncomputable def diskLattice (R : ℝ) : Finset (ℤ × ℤ) :=
  if 0 ≤ R then (Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2) else ∅

theorem diskLattice_def :
    diskLattice = fun R : ℝ ↦ if 0 ≤ R then (Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ
      Finset.Icc (-⌈R⌉) ⌈R⌉).filter (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)
      else ∅ := by rfl

private lemma abs_fst_snd_le_of_sq_add_sq_le {x y R : ℝ} (hR : 0 ≤ R)
    (h : x ^ 2 + y ^ 2 ≤ R ^ 2) : |x| ≤ R ∧ |y| ≤ R :=
  ⟨(sq_le_sq₀ (abs_nonneg x) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg y]),
   (sq_le_sq₀ (abs_nonneg y) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg x])⟩

private lemma int_mem_Icc_of_abs_le {z K : ℤ} (hz : |(z : ℝ)| ≤ K) : z ∈ Finset.Icc (-K) K :=
  Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hz).1, by exact_mod_cast (abs_le.mp hz).2⟩

@[simp]
theorem mem_diskLattice_iff {R : ℝ} {p : ℤ × ℤ} :
    p ∈ diskLattice R ↔ 0 ≤ R ∧ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by
  by_cases hR : 0 ≤ R
  · simp only [diskLattice, hR, ↓reduceIte, Finset.mem_filter, Finset.mem_product, true_and]
    exact ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨int_mem_Icc_of_abs_le
      ((abs_fst_snd_le_of_sq_add_sq_le hR hp).1.trans (Int.le_ceil R)), int_mem_Icc_of_abs_le
      ((abs_fst_snd_le_of_sq_add_sq_le hR hp).2.trans (Int.le_ceil R))⟩, hp⟩⟩
  · simp [diskLattice, hR]

theorem mem_diskLattice_iff_norm {R : ℝ} (hR : 0 ≤ R) {p : ℤ × ℤ} :
    p ∈ diskLattice R ↔ ‖toEuclid p‖ ≤ R := by
  rw [mem_diskLattice_iff, ← toEuclid_norm_sq, sq_le_sq₀ (norm_nonneg _) hR]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

@[simp]
theorem diskLattice_of_neg {R : ℝ} (hR : R < 0) : diskLattice R = ∅ := by
  simp [diskLattice, not_le.mpr hR]

private def realDisk (R : ℝ) : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2}

private lemma measurableSet_realDisk (R : ℝ) : MeasurableSet (realDisk R) :=
  measurableSet_le (by fun_prop : Continuous fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2).measurable
    measurable_const

private lemma volume_realDisk {R : ℝ} (hR : 0 ≤ R) :
    volume (realDisk R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume := by
    rw [Measure.volume_eq_prod]; exact volume_preserving_finTwoArrow ℝ
  have he : MeasurePreserving e volume volume :=
    h2.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' realDisk R = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    ext v
    simp only [mem_preimage, realDisk, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 = (e v).1 ^ 2 + (e v).2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [← sq_le_sq₀ (norm_nonneg v) hR, hsq]
  rw [← he.measure_preimage (measurableSet_realDisk R).nullMeasurableSet, hpre,
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), mul_comm]

private lemma volume_real_realDisk {R : ℝ} (hR : 0 ≤ R) :
    volume.real (realDisk R) = Real.pi * R ^ 2 := by
  rw [measureReal_def, volume_realDisk hR, ENNReal.toReal_ofReal (by positivity)]

private def unitSquare (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ico (p.2 : ℝ) (p.2 + 1)

private lemma mem_unitSquare_iff (p : ℤ × ℤ) (u : ℝ × ℝ) :
    u ∈ unitSquare p ↔ ⌊u.1⌋ = p.1 ∧ ⌊u.2⌋ = p.2 := by
  simp only [unitSquare, mem_prod, mem_Ico, Int.floor_eq_iff]

private lemma measurableSet_unitSquare (p : ℤ × ℤ) : MeasurableSet (unitSquare p) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma unitSquare_pairwiseDisjoint : Pairwise (Disjoint on unitSquare) := fun p q hpq ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro u hup huq
  rw [mem_unitSquare_iff] at hup huq
  exact hpq (Prod.ext (hup.1.symm.trans huq.1) (hup.2.symm.trans huq.2))

private lemma volume_unitSquare (p : ℤ × ℤ) : volume (unitSquare p) = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  norm_num

private lemma volume_biUnion_unitSquare_ne_top (S : Finset (ℤ × ℤ)) :
    volume (⋃ p ∈ S, unitSquare p) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top S.card) <|
    (measure_biUnion_finset_le S unitSquare).trans_eq (by simp [volume_unitSquare])

private lemma volume_real_biUnion_unitSquare (S : Finset (ℤ × ℤ)) :
    volume.real (⋃ p ∈ S, unitSquare p) = (S.card : ℝ) := by
  rw [measureReal_biUnion_finset (fun p _ q _ h ↦ unitSquare_pairwiseDisjoint h)
    (fun p _ ↦ measurableSet_unitSquare p)
    (fun p _ ↦ by rw [volume_unitSquare]; exact ENNReal.one_ne_top)]
  simp [measureReal_def, volume_unitSquare]

private lemma unitSquare_dist_le {p : ℤ × ℤ} {u : ℝ × ℝ} (hu : u ∈ unitSquare p) :
    |u.1 - p.1| ≤ 1 ∧ |u.2 - p.2| ≤ 1 :=
  ⟨abs_le.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
   abs_le.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩

private lemma sq_add_sq_shift {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r) (hx : |x₂ - x₁| ≤ 1)
    (hy : |y₂ - y₁| ≤ 1) (h : x₁ ^ 2 + y₁ ^ 2 ≤ r ^ 2) : x₂ ^ 2 + y₂ ^ 2 ≤ (r + 2) ^ 2 := by
  have hxy := abs_fst_snd_le_of_sq_add_sq_le hr h
  have hdx : x₂ ^ 2 ≤ x₁ ^ 2 + 2 * r + 1 := by
    nlinarith [abs_le.mp hx, abs_le.mp hxy.1, sq_nonneg (x₂ - x₁)]
  have hdy : y₂ ^ 2 ≤ y₁ ^ 2 + 2 * r + 1 := by
    nlinarith [abs_le.mp hy, abs_le.mp hxy.2, sq_nonneg (y₂ - y₁)]
  linarith [show (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 by ring]

private lemma diskLattice_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : diskLattice R₁ ⊆ diskLattice R₂ :=
  fun _ hp ↦ let ⟨h1, h2⟩ := mem_diskLattice_iff.mp hp
    mem_diskLattice_iff.mpr ⟨h1.trans hR, h2.trans (by nlinarith)⟩

private lemma diskLattice_subset_box {R : ℝ} (hR : 0 ≤ R) {K : ℤ} (hRK : R ≤ K) :
    diskLattice R ⊆ Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K := fun _ hp ↦
  let h := abs_fst_snd_le_of_sq_add_sq_le hR (mem_diskLattice_iff.mp hp).2
  Finset.mem_product.mpr ⟨int_mem_Icc_of_abs_le (h.1.trans hRK),
    int_mem_Icc_of_abs_le (h.2.trans hRK)⟩

private lemma card_sdiff_real_eq {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    ((B \ A).card : ℝ) = (B.card : ℝ) - (A.card : ℝ) := by
  have hc : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h])
  linarith

private lemma card_diskLattice_sdiff_le {R : ℝ} (hR : 1 ≤ R) :
    ((diskLattice (R + 2) \ diskLattice (R - 2)).card : ℝ) ≤ (169 + 16 * Real.pi) * R := by
  by_cases hR4 : 4 ≤ R
  · have hsub : (⋃ p ∈ diskLattice (R + 2) \ diskLattice (R - 2), unitSquare p) ⊆
        realDisk (R + 4) \ realDisk (R - 4) := fun u hu ↦ by
      rcases mem_iUnion₂.mp hu with ⟨p, hp, hup⟩
      rw [Finset.mem_sdiff, mem_diskLattice_iff, mem_diskLattice_iff] at hp
      have hd := unitSquare_dist_le hup
      refine ⟨?_, ?_⟩
      · change u.1 ^ 2 + u.2 ^ 2 ≤ (R + 4) ^ 2
        exact (sq_add_sq_shift (by linarith) hd.1 hd.2 hp.1.2).trans_eq (by ring)
      · change ¬ (u.1 ^ 2 + u.2 ^ 2 ≤ (R - 4) ^ 2); intro hu4; apply hp.2 ⟨by linarith, ?_⟩
        exact (sq_add_sq_shift (r := R - 4) (by linarith) (abs_sub_comm u.1 _ ▸ hd.1)
          (abs_sub_comm u.2 _ ▸ hd.2) hu4).trans_eq (by ring)
    have hdisk_sub : realDisk (R - 4) ⊆ realDisk (R + 4) := fun u hu ↦ by
      change u.1 ^ 2 + u.2 ^ 2 ≤ (R + 4) ^ 2; exact le_trans hu (by nlinarith)
    have hne : volume (realDisk (R + 4)) ≠ ⊤ := by
      rw [volume_realDisk (by linarith)]; exact ENNReal.ofReal_ne_top
    have hvol := measureReal_mono hsub (ne_top_of_le_ne_top hne (measure_mono sdiff_subset))
    rw [volume_real_biUnion_unitSquare,
      measureReal_sdiff hdisk_sub (measurableSet_realDisk _) hne,
      volume_real_realDisk (by linarith), volume_real_realDisk (by linarith)] at hvol
    nlinarith [Real.pi_pos]
  · have hRlt : R < 4 := lt_of_not_ge hR4
    have hsub : diskLattice (R + 2) \ diskLattice (R - 2) ⊆
        Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-6 : ℤ) 6 :=
      Finset.sdiff_subset.trans
        (diskLattice_subset_box (by linarith) (K := 6) (by norm_num; linarith))
    have hcard : ((diskLattice (R + 2) \ diskLattice (R - 2)).card : ℝ) ≤ 169 := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (by rw [Finset.card_product, Int.card_Icc]; norm_num)
    nlinarith [Real.pi_pos]

/-- **Gauss Circle Theorem**: the lattice point count in the closed disk of radius `R` agrees with
its Euclidean area `π * R ^ 2` up to an `O(R)` error. -/
theorem exists_abs_card_diskLattice_sub_pi_mul_sq_le :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → |((diskLattice R).card : ℝ) - Real.pi * R ^ 2| ≤ C * R := by
  refine ⟨169 + 16 * Real.pi, fun R hR ↦ ?_⟩
  have h_in : (⋃ p ∈ diskLattice (R - 2), unitSquare p) ⊆ realDisk R := by
    by_cases h2 : 2 ≤ R
    · intro u hu; rcases mem_iUnion₂.mp hu with ⟨p, hp, hup⟩
      have hd := unitSquare_dist_le hup; change u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2
      exact (sq_add_sq_shift (by linarith) hd.1 hd.2 (mem_diskLattice_iff.mp hp).2).trans_eq
        (by ring)
    · rw [diskLattice_of_neg (by linarith)]; simp
  have h_out : realDisk R ⊆ ⋃ p ∈ diskLattice (R + 2), unitSquare p := fun u hu ↦ by
    have hup : u ∈ unitSquare (⌊u.1⌋, ⌊u.2⌋) := (mem_unitSquare_iff _ _).mpr ⟨rfl, rfl⟩
    have hd := unitSquare_dist_le hup
    exact mem_iUnion₂.mpr ⟨(⌊u.1⌋, ⌊u.2⌋), mem_diskLattice_iff.mpr ⟨by linarith,
      sq_add_sq_shift (by linarith) (abs_sub_comm u.1 _ ▸ hd.1)
        (abs_sub_comm u.2 _ ▸ hd.2) hu⟩, hup⟩
  have hne : volume (realDisk R) ≠ ⊤ := by
    rw [volume_realDisk (by linarith)]; exact ENNReal.ofReal_ne_top
  have h_lb : ((diskLattice (R - 2)).card : ℝ) ≤ Real.pi * R ^ 2 := by
    rw [← volume_real_biUnion_unitSquare, ← volume_real_realDisk (by linarith)]
    exact measureReal_mono h_in hne
  have h_ub : Real.pi * R ^ 2 ≤ ((diskLattice (R + 2)).card : ℝ) := by
    rw [← volume_real_realDisk (by linarith), ← volume_real_biUnion_unitSquare]
    exact measureReal_mono h_out (volume_biUnion_unitSquare_ne_top _)
  have hc1 : ((diskLattice (R - 2)).card : ℝ) ≤ ((diskLattice R).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (diskLattice_mono (by linarith))
  have hc2 : ((diskLattice R).card : ℝ) ≤ ((diskLattice (R + 2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (diskLattice_mono (by linarith))
  have hdiff := card_sdiff_real_eq (diskLattice_mono (show R - 2 ≤ R + 2 by linarith))
  have hbound := card_diskLattice_sdiff_le hR
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `Asymptotics.IsBigO` formulation of the Gauss circle error term. -/
theorem isBigO_card_diskLattice_sub_pi_mul_sq :
    (fun R : ℝ ↦ ((diskLattice R).card : ℝ) - Real.pi * R ^ 2) =O[Filter.atTop] id := by
  obtain ⟨C, hC⟩ := exists_abs_card_diskLattice_sub_pi_mul_sq_le
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (show 0 ≤ R by linarith)]
  exact (hC R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-! ### 2. Ray-Bounded Disk Sectors and Linear Lattice Sums -/

/-- Closed planar sector of radius `R` bounded by two inward half-planes
`0 ≤ c₁.1 * x + c₁.2 * y` and `0 ≤ c₂.1 * x + c₂.2 * y`. -/
def rayDiskSector (R : ℝ) (c₁ c₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2 ∧ 0 ≤ c₁.1 * u.1 + c₁.2 * u.2 ∧
    0 ≤ c₂.1 * u.1 + c₂.2 * u.2}

theorem rayDiskSector_def :
    rayDiskSector = fun R c₁ c₂ ↦ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2 ∧
      0 ≤ c₁.1 * u.1 + c₁.2 * u.2 ∧ 0 ≤ c₂.1 * u.1 + c₂.2 * u.2} := by rfl

@[simp]
theorem mem_rayDiskSector_iff {R : ℝ} {c₁ c₂ u : ℝ × ℝ} :
    u ∈ rayDiskSector R c₁ c₂ ↔ u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2 ∧
      0 ≤ c₁.1 * u.1 + c₁.2 * u.2 ∧ 0 ≤ c₂.1 * u.1 + c₂.2 * u.2 := by rfl

theorem measurableSet_rayDiskSector (R : ℝ) (c₁ c₂ : ℝ × ℝ) :
    MeasurableSet (rayDiskSector R c₁ c₂) := by
  have hc0 : Continuous fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2 := by fun_prop
  have hc1 : Continuous fun u : ℝ × ℝ ↦ c₁.1 * u.1 + c₁.2 * u.2 := by fun_prop
  have hc2 : Continuous fun u : ℝ × ℝ ↦ c₂.1 * u.1 + c₂.2 * u.2 := by fun_prop
  have hset : rayDiskSector R c₁ c₂ = {u | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2} ∩
      ({u | 0 ≤ c₁.1 * u.1 + c₁.2 * u.2} ∩ {u | 0 ≤ c₂.1 * u.1 + c₂.2 * u.2}) := by
    ext u; simp only [mem_rayDiskSector_iff, mem_inter_iff, mem_ofPred_eq]
  rw [hset]
  exact (measurableSet_le hc0.measurable measurable_const).inter
    ((measurableSet_le measurable_const hc1.measurable).inter
      (measurableSet_le measurable_const hc2.measurable))

theorem rayDiskSector_smul_left {R a : ℝ} (ha : 0 < a) (c₁ c₂ : ℝ × ℝ) :
    rayDiskSector R (a • c₁) c₂ = rayDiskSector R c₁ c₂ := by
  ext u; simp only [mem_rayDiskSector_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show a * c₁.1 * u.1 + a * c₁.2 * u.2 = a * (c₁.1 * u.1 + c₁.2 * u.2) by ring,
    mul_nonneg_iff_of_pos_left ha]

theorem rayDiskSector_smul_right {R a : ℝ} (ha : 0 < a) (c₁ c₂ : ℝ × ℝ) :
    rayDiskSector R c₁ (a • c₂) = rayDiskSector R c₁ c₂ := by
  ext u; simp only [mem_rayDiskSector_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show a * c₂.1 * u.1 + a * c₂.2 * u.2 = a * (c₂.1 * u.1 + c₂.2 * u.2) by ring,
    mul_nonneg_iff_of_pos_left ha]

private lemma volume_rayDiskSector_ne_top (R : ℝ) (c₁ c₂ : ℝ × ℝ) :
    volume (rayDiskSector R c₁ c₂) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (fun u hu ↦ by
    change u.1 ^ 2 + u.2 ^ 2 ≤ |R| ^ 2; rw [sq_abs]; exact hu.1 :
      rayDiskSector R c₁ c₂ ⊆ realDisk |R|))
  rw [volume_realDisk (abs_nonneg R)]; exact ENNReal.ofReal_ne_top

/-- Integer lattice points inside `rayDiskSector R c₁ c₂` (empty if `R < 0`). -/
noncomputable def latticeInSector (R : ℝ) (c₁ c₂ : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  (diskLattice R).filter (fun p : ℤ × ℤ ↦
    0 ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ) ∧ 0 ≤ c₂.1 * (p.1 : ℝ) + c₂.2 * (p.2 : ℝ))

theorem latticeInSector_def :
    latticeInSector = fun (R : ℝ) (c₁ c₂ : ℝ × ℝ) ↦ (diskLattice R).filter (fun p : ℤ × ℤ ↦
      0 ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ) ∧
        0 ≤ c₂.1 * (p.1 : ℝ) + c₂.2 * (p.2 : ℝ)) := by rfl

@[simp]
theorem mem_latticeInSector_iff {R : ℝ} {c₁ c₂ : ℝ × ℝ} {p : ℤ × ℤ} :
    p ∈ latticeInSector R c₁ c₂ ↔ 0 ≤ R ∧ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
      0 ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ) ∧
        0 ≤ c₂.1 * (p.1 : ℝ) + c₂.2 * (p.2 : ℝ) := by
  simp [latticeInSector, and_assoc]

private lemma card_lineFilter_le (K : ℤ) (a b M : ℝ) (ha : a ≠ 0) :
    ((Finset.Icc (-K) K).filter (fun x : ℤ ↦ -M ≤ a * x + b ∧ a * x + b ≤ M)).card ≤
      Nat.floor (2 * M / |a|) + 1 := by
  set F := (Finset.Icc (-K) K).filter (fun x : ℤ ↦ -M ≤ a * x + b ∧ a * x + b ≤ M)
  by_cases hne : F.Nonempty
  · set x₀ := F.min' hne
    have hx₀_bd : |a * x₀ + b| ≤ M := abs_le.mpr (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
    have hsub : F ⊆ Finset.Icc x₀ (x₀ + (Nat.floor (2 * M / |a|) : ℤ)) := fun x hx ↦ by
      have hx_le : x₀ ≤ x := Finset.min'_le F x hx
      have hx_bd : |a * x + b| ≤ M := abs_le.mpr (Finset.mem_filter.mp hx).2
      have hmul : |a| * ((x : ℝ) - x₀) ≤ 2 * M := calc
        |a| * ((x : ℝ) - x₀) = |a * ((x : ℝ) - x₀)| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hx_le))]
        _ = |(a * x + b) - (a * x₀ + b)| := by ring_nf
        _ ≤ |a * x + b| + |a * x₀ + b| := abs_sub _ _
        _ ≤ 2 * M := by linarith
      have hnn : 0 ≤ x - x₀ := sub_nonneg.mpr hx_le
      have hnat : ((x - x₀).toNat : ℝ) ≤ 2 * M / |a| := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_sub]
        exact (le_div_iff₀ (abs_pos.mpr ha)).mpr (by linarith)
      have hflZ : x - x₀ ≤ (Nat.floor (2 * M / |a|) : ℤ) := by
        rw [← Int.toNat_of_nonneg hnn]; exact_mod_cast Nat.le_floor hnat
      exact Finset.mem_Icc.mpr ⟨hx_le, by linarith⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc, show x₀ + (Nat.floor (2 * M / |a|) : ℤ) + 1 - x₀ =
      ((Nat.floor (2 * M / |a|) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

private noncomputable def stripWidthBound (c : ℝ × ℝ) : ℕ :=
  if c.1 ≠ 0 then Nat.floor (2 * (|c.1| + |c.2|) / |c.1|) + 1
  else if c.2 ≠ 0 then Nat.floor (2 * (|c.1| + |c.2|) / |c.2|) + 1 else 0

private lemma card_stripFilter_fst_le (K : ℤ) {c₁ c₂ : ℝ} (hc1 : c₁ ≠ 0) :
    ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
      -(|c₁| + |c₂|) ≤ c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ) ∧
        c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ) < |c₁| + |c₂|)).card ≤
      (Finset.Icc (-K) K).card * (Nat.floor (2 * (|c₁| + |c₂|) / |c₁|) + 1) := by
  set M := |c₁| + |c₂|
  set F := (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
    -M ≤ c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ) ∧ c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ) < M)
  let row : ℤ → Finset (ℤ × ℤ) := fun y ↦ ((Finset.Icc (-K) K).filter
    (fun x : ℤ ↦ -M ≤ c₁ * (x : ℝ) + c₂ * (y : ℝ) ∧ c₁ * (x : ℝ) + c₂ * (y : ℝ) ≤ M)).map
    ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hsub : F ⊆ (Finset.Icc (-K) K).biUnion row := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_biUnion.mpr ⟨p.2, hp.1.2,
      Finset.mem_map.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hp.1.1, hp.2.1, hp.2.2.le⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ y ∈ Finset.Icc (-K) K, (row y).card
      ≤ ∑ _y ∈ Finset.Icc (-K) K, (Nat.floor (2 * M / |c₁|) + 1) := Finset.sum_le_sum fun y _ ↦
        by rw [Finset.card_map]; exact card_lineFilter_le K c₁ (c₂ * y) M hc1
    _ = (Finset.Icc (-K) K).card * _ := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_stripFilter_le (K : ℤ) (c : ℝ × ℝ) :
    ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
      -(|c.1| + |c.2|) ≤ c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) ∧
        c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) < |c.1| + |c.2|)).card ≤
      (Finset.Icc (-K) K).card * stripWidthBound c := by
  by_cases hc1 : c.1 ≠ 0
  · rw [stripWidthBound, ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]
    exact card_stripFilter_fst_le K hc1
  · by_cases hc2 : c.2 ≠ 0
    · rw [stripWidthBound, ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
        ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
      have hcard : ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
            -(|c.1| + |c.2|) ≤ c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) ∧
              c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) < |c.1| + |c.2|)).card ≤
          ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun q : ℤ × ℤ ↦
            -(|c.2| + |c.1|) ≤ c.2 * (q.1 : ℝ) + c.1 * (q.2 : ℝ) ∧
              c.2 * (q.1 : ℝ) + c.1 * (q.2 : ℝ) < |c.2| + |c.1|)).card := by
        refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
          (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
          Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      calc ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
            -(|c.1| + |c.2|) ≤ c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) ∧
              c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) < |c.1| + |c.2|)).card
          ≤ ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun q : ℤ × ℤ ↦
              -(|c.2| + |c.1|) ≤ c.2 * (q.1 : ℝ) + c.1 * (q.2 : ℝ) ∧
                c.2 * (q.1 : ℝ) + c.1 * (q.2 : ℝ) < |c.2| + |c.1|)).card := hcard
        _ ≤ (Finset.Icc (-K) K).card * (Nat.floor (2 * (|c.2| + |c.1|) / |c.2|) + 1) :=
            card_stripFilter_fst_le K (c₂ := c.1) hc2
        _ = (Finset.Icc (-K) K).card * (Nat.floor (2 * (|c.1| + |c.2|) / |c.2|) + 1) := by
            rw [add_comm |c.2| |c.1|]
    · push Not at hc1 hc2
      have hemp : (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
          -(|c.1| + |c.2|) ≤ c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) ∧
            c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) < |c.1| + |c.2|) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [Finset.mem_filter] at hp; simp [hc1, hc2] at hp
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _

private noncomputable def sectorInner (R : ℝ) (c₁ c₂ : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  if 2 ≤ R then (diskLattice (R - 2)).filter (fun p : ℤ × ℤ ↦
    |c₁.1| + |c₁.2| ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ) ∧
      |c₂.1| + |c₂.2| ≤ c₂.1 * (p.1 : ℝ) + c₂.2 * (p.2 : ℝ)) else ∅

private noncomputable def sectorOuter (R : ℝ) (c₁ c₂ : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  (diskLattice (R + 2)).filter (fun p : ℤ × ℤ ↦
    -(|c₁.1| + |c₁.2|) ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ) ∧
      -(|c₂.1| + |c₂.2|) ≤ c₂.1 * (p.1 : ℝ) + c₂.2 * (p.2 : ℝ))

private lemma sectorInner_subset_latticeInSector (R : ℝ) (c₁ c₂ : ℝ × ℝ) :
    sectorInner R c₁ c₂ ⊆ latticeInSector R c₁ c₂ := fun p hp ↦ by
  by_cases h2 : 2 ≤ R
  · simp only [sectorInner, h2, ↓reduceIte, Finset.mem_filter, mem_diskLattice_iff] at hp
    exact mem_latticeInSector_iff.mpr ⟨by linarith, hp.1.2.trans (by nlinarith),
      le_trans (by positivity) hp.2.1, le_trans (by positivity) hp.2.2⟩
  · simp [sectorInner, h2] at hp

private lemma latticeInSector_subset_sectorOuter (R : ℝ) (c₁ c₂ : ℝ × ℝ) :
    latticeInSector R c₁ c₂ ⊆ sectorOuter R c₁ c₂ := fun p hp ↦ by
  rw [mem_latticeInSector_iff] at hp
  simp only [sectorOuter, Finset.mem_filter, mem_diskLattice_iff]
  exact ⟨⟨by linarith, hp.2.1.trans (by nlinarith)⟩,
    by linarith [abs_nonneg c₁.1, abs_nonneg c₁.2, hp.2.2.1],
    by linarith [abs_nonneg c₂.1, abs_nonneg c₂.2, hp.2.2.2]⟩

private lemma linear_diff_le_of_mem_unitSquare (c : ℝ × ℝ) {p : ℤ × ℤ} {u : ℝ × ℝ}
    (hu : u ∈ unitSquare p) :
    |(c.1 * u.1 + c.2 * u.2) - (c.1 * p.1 + c.2 * p.2)| ≤ |c.1| + |c.2| := by
  have hd := unitSquare_dist_le hu
  calc |(c.1 * u.1 + c.2 * u.2) - (c.1 * p.1 + c.2 * p.2)|
      = |c.1 * (u.1 - p.1) + c.2 * (u.2 - p.2)| := by ring_nf
    _ ≤ |c.1| * |u.1 - p.1| + |c.2| * |u.2 - p.2| := by
        simpa [abs_mul] using abs_add_le (c.1 * (u.1 - p.1)) (c.2 * (u.2 - p.2))
    _ ≤ |c.1| * 1 + |c.2| * 1 := add_le_add (mul_le_mul_of_nonneg_left hd.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _))
    _ = |c.1| + |c.2| := by ring

private lemma biUnion_sectorInner_subset (R : ℝ) (c₁ c₂ : ℝ × ℝ) :
    (⋃ p ∈ sectorInner R c₁ c₂, unitSquare p) ⊆ rayDiskSector R c₁ c₂ := fun u hu ↦ by
  rcases mem_iUnion₂.mp hu with ⟨p, hp, hup⟩
  by_cases h2 : 2 ≤ R
  · simp only [sectorInner, h2, ↓reduceIte, Finset.mem_filter, mem_diskLattice_iff] at hp
    have hd := unitSquare_dist_le hup
    have hd1 := (abs_le.mp (linear_diff_le_of_mem_unitSquare c₁ hup)).1
    have hd2 := (abs_le.mp (linear_diff_le_of_mem_unitSquare c₂ hup)).1
    exact ⟨(sq_add_sq_shift (by linarith) hd.1 hd.2 hp.1.2).trans_eq (by ring),
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · simp [sectorInner, h2] at hp

private lemma rayDiskSector_subset_biUnion_sectorOuter {R : ℝ} (hR : 0 ≤ R) (c₁ c₂ : ℝ × ℝ) :
    rayDiskSector R c₁ c₂ ⊆ ⋃ p ∈ sectorOuter R c₁ c₂, unitSquare p := fun u hu ↦ by
  have hup : u ∈ unitSquare (⌊u.1⌋, ⌊u.2⌋) := (mem_unitSquare_iff _ _).mpr ⟨rfl, rfl⟩
  have hd := unitSquare_dist_le hup
  have hd1 := (abs_le.mp (linear_diff_le_of_mem_unitSquare c₁ hup)).2
  have hd2 := (abs_le.mp (linear_diff_le_of_mem_unitSquare c₂ hup)).2
  refine mem_iUnion₂.mpr ⟨(⌊u.1⌋, ⌊u.2⌋), Finset.mem_filter.mpr
    ⟨mem_diskLattice_iff.mpr ⟨by linarith, sq_add_sq_shift hR (abs_sub_comm u.1 _ ▸ hd.1)
      (abs_sub_comm u.2 _ ▸ hd.2) hu.1⟩, by linarith [hu.2.1], by linarith [hu.2.2]⟩, hup⟩

private lemma card_Icc_sym_real {K : ℤ} (hK : 0 ≤ K) :
    ((Finset.Icc (-K) K).card : ℝ) = 2 * (K : ℝ) + 1 := by
  rw [Int.card_Icc, show K + 1 - -K = 2 * K + 1 by ring, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by linarith)]
  push_cast; ring

private lemma card_sectorOuter_sdiff_sectorInner_le (c₁ c₂ : ℝ × ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ((sectorOuter R c₁ c₂ \ sectorInner R c₁ c₂).card : ℝ) ≤ C * R := by
  refine ⟨81 + (169 + 16 * Real.pi) + 9 * (stripWidthBound c₁ + stripWidthBound c₂ : ℕ),
    fun R hR ↦ ?_⟩
  by_cases h2 : 2 ≤ R
  · set K : ℤ := ⌈R + 2⌉
    have hK : 0 ≤ K := Int.le_ceil_iff.mpr (by norm_num; linarith)
    let strip (c : ℝ × ℝ) := (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).filter (fun p : ℤ × ℤ ↦
      -(|c.1| + |c.2|) ≤ c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) ∧
        c.1 * (p.1 : ℝ) + c.2 * (p.2 : ℝ) < |c.1| + |c.2|)
    have hsub : sectorOuter R c₁ c₂ \ sectorInner R c₁ c₂ ⊆
        (diskLattice (R + 2) \ diskLattice (R - 2)) ∪ (strip c₁ ∪ strip c₂) := fun p hp ↦ by
      rcases Finset.mem_sdiff.mp hp with ⟨hp_out, hp_nin⟩
      simp only [sectorOuter, Finset.mem_filter] at hp_out
      have hp_box := diskLattice_subset_box (by linarith) (Int.le_ceil (R + 2)) hp_out.1
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hdin : p ∈ diskLattice (R - 2)
      · right; simp only [sectorInner, h2, ↓reduceIte, Finset.mem_filter, hdin, true_and,
          not_and, not_le] at hp_nin
        by_cases hc1 : |c₁.1| + |c₁.2| ≤ c₁.1 * (p.1 : ℝ) + c₁.2 * (p.2 : ℝ)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp_box, hp_out.2.2, hp_nin hc1⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp_box, hp_out.2.1, lt_of_not_ge hc1⟩)
      · exact Or.inl ⟨hp_out.1, hdin⟩
    have hcard_le : ((sectorOuter R c₁ c₂ \ sectorInner R c₁ c₂).card : ℝ) ≤
        ((diskLattice (R + 2) \ diskLattice (R - 2)).card : ℝ) +
          ((strip c₁).card : ℝ) + ((strip c₂).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))).trans_eq (Nat.add_assoc _ _ _).symm
    have hIcc_bd : ((Finset.Icc (-K) K).card : ℝ) ≤ 9 * R := by
      rw [card_Icc_sym_real hK]; linarith [Int.ceil_lt_add_one (R + 2)]
    have hs : ∀ c, ((strip c).card : ℝ) ≤ 9 * R * (stripWidthBound c : ℝ) := fun c ↦
      (Nat.cast_le.mpr (card_stripFilter_le K c)).trans
        (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hIcc_bd (Nat.cast_nonneg _))
    have hd := card_diskLattice_sdiff_le hR
    have h1 := hs c₁; have h2' := hs c₂; push_cast; linarith
  · have hlt : R < 2 := lt_of_not_ge h2
    have hsub : sectorOuter R c₁ c₂ \ sectorInner R c₁ c₂ ⊆
        Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4 :=
      Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans
        (diskLattice_subset_box (by linarith) (K := 4) (by norm_num; linarith)))
    have hcardR : ((sectorOuter R c₁ c₂ \ sectorInner R c₁ c₂).card : ℝ) ≤ 81 := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (by rw [Finset.card_product, Int.card_Icc]; norm_num)
    nlinarith [Real.pi_pos, show (0 : ℝ) ≤ stripWidthBound c₁ + stripWidthBound c₂ by positivity]

/-- Lattice point count in a ray-bounded disk sector agrees with its area up to `O(R)`. -/
theorem exists_abs_card_latticeInSector_sub_volume_le (c₁ c₂ : ℝ × ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      |((latticeInSector R c₁ c₂).card : ℝ) - volume.real (rayDiskSector R c₁ c₂)| ≤ C * R := by
  obtain ⟨C, hC⟩ := card_sectorOuter_sdiff_sectorInner_le c₁ c₂
  refine ⟨C, fun R hR ↦ ?_⟩
  have h_lb : ((sectorInner R c₁ c₂).card : ℝ) ≤ volume.real (rayDiskSector R c₁ c₂) := by
    rw [← volume_real_biUnion_unitSquare]
    exact measureReal_mono (biUnion_sectorInner_subset R c₁ c₂)
      (volume_rayDiskSector_ne_top R c₁ c₂)
  have h_ub : volume.real (rayDiskSector R c₁ c₂) ≤ ((sectorOuter R c₁ c₂).card : ℝ) := by
    rw [← volume_real_biUnion_unitSquare]
    exact measureReal_mono (rayDiskSector_subset_biUnion_sectorOuter (by linarith) c₁ c₂)
      (volume_biUnion_unitSquare_ne_top _)
  have hc1 : ((sectorInner R c₁ c₂).card : ℝ) ≤ ((latticeInSector R c₁ c₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (sectorInner_subset_latticeInSector R c₁ c₂)
  have hc2 : ((latticeInSector R c₁ c₂).card : ℝ) ≤ ((sectorOuter R c₁ c₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (latticeInSector_subset_sectorOuter R c₁ c₂)
  have hdiff := card_sdiff_real_eq ((sectorInner_subset_latticeInSector R c₁ c₂).trans
    (latticeInSector_subset_sectorOuter R c₁ c₂))
  have hbd := hC R hR
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `Asymptotics.IsBigO` formulation of the ray-bounded sector lattice count error. -/
theorem isBigO_card_latticeInSector_sub_volume (c₁ c₂ : ℝ × ℝ) :
    (fun R : ℝ ↦ ((latticeInSector R c₁ c₂).card : ℝ) - volume.real (rayDiskSector R c₁ c₂))
      =O[Filter.atTop] id := by
  obtain ⟨C, hC⟩ := exists_abs_card_latticeInSector_sub_volume_le c₁ c₂
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (show 0 ≤ R by linarith)]
  exact (hC R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

private lemma abs_linear_le (w u : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2) :
    |w.1 * u.1 + w.2 * u.2| ≤ (|w.1| + |w.2|) * R := by
  have h := abs_fst_snd_le_of_sq_add_sq_le hR hu
  calc |w.1 * u.1 + w.2 * u.2| ≤ |w.1| * |u.1| + |w.2| * |u.2| := by
        simpa [abs_mul] using abs_add_le (w.1 * u.1) (w.2 * u.2)
    _ ≤ |w.1| * R + |w.2| * R := add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
    _ = (|w.1| + |w.2|) * R := by ring

private lemma integrableOn_linear_unitSquare (w : ℝ × ℝ) (p : ℤ × ℤ) :
    IntegrableOn (fun u : ℝ × ℝ ↦ w.1 * u.1 + w.2 * u.2) (unitSquare p) :=
  ((by fun_prop : ContinuousOn (fun u : ℝ × ℝ ↦ w.1 * u.1 + w.2 * u.2)
    (Set.Icc (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Icc (p.2 : ℝ) (p.2 + 1))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private lemma integrableOn_linear_rayDiskSector (R : ℝ) (c₁ c₂ w : ℝ × ℝ) :
    IntegrableOn (fun u : ℝ × ℝ ↦ w.1 * u.1 + w.2 * u.2) (rayDiskSector R c₁ c₂) := by
  refine ((by fun_prop : ContinuousOn (fun u : ℝ × ℝ ↦ w.1 * u.1 + w.2 * u.2)
    (Set.Icc (-|R|) |R| ×ˢ Set.Icc (-|R|) |R|)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set fun u hu ↦ ?_
  have h := abs_fst_snd_le_of_sq_add_sq_le (x := u.1) (y := u.2) (abs_nonneg R)
    (by rw [sq_abs]; exact hu.1)
  exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩

private lemma abs_sum_unitSquare_sub_integral_le (Sin : Finset (ℤ × ℤ)) (w : ℝ × ℝ) :
    |∑ p ∈ Sin, (w.1 * p.1 + w.2 * p.2) -
      ∫ u in ⋃ p ∈ Sin, unitSquare p, (w.1 * u.1 + w.2 * u.2)| ≤
        (Sin.card : ℝ) * (|w.1| + |w.2|) := by
  set L : ℝ × ℝ → ℝ := fun u ↦ w.1 * u.1 + w.2 * u.2
  have hint : ∫ u in ⋃ p ∈ Sin, unitSquare p, L u = ∑ p ∈ Sin, ∫ u in unitSquare p, L u :=
    integral_biUnion_finset Sin (fun p _ ↦ measurableSet_unitSquare p)
      (fun p _ q _ h ↦ unitSquare_pairwiseDisjoint h)
      (fun p _ ↦ integrableOn_linear_unitSquare w p)
  rw [hint, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Sin, |L ((p.1 : ℝ), (p.2 : ℝ)) - ∫ u in unitSquare p, L u|
      ≤ ∑ _p ∈ Sin, (|w.1| + |w.2|) := Finset.sum_le_sum fun p _ ↦ by
        have hconst : L ((p.1 : ℝ), (p.2 : ℝ)) = ∫ _u in unitSquare p, L ((p.1 : ℝ), (p.2 : ℝ)) :=
          by rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_unitSquare]; norm_num
        rw [hconst, ← integral_sub
          (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
          (integrableOn_linear_unitSquare w p)]
        have hnorm : ‖∫ u in unitSquare p, (L ((p.1 : ℝ), (p.2 : ℝ)) - L u)‖ ≤
            ∫ _u in unitSquare p, (|w.1| + |w.2|) := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) ?_)
          refine (ae_restrict_iff' (measurableSet_unitSquare p)).mpr (ae_of_all _ fun u hu ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]
          exact linear_diff_le_of_mem_unitSquare w hu
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_unitSquare] at hnorm
        simpa [Real.norm_eq_abs] using hnorm
    _ = (Sin.card : ℝ) * (|w.1| + |w.2|) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Linear lattice sum over `latticeInSector R c₁ c₂` agrees with the sector integral up to
`O(R ^ 2)`. -/
theorem exists_abs_sum_latticeInSector_sub_integral_le (c₁ c₂ w : ℝ × ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      |∑ p ∈ latticeInSector R c₁ c₂, (w.1 * p.1 + w.2 * p.2) -
        ∫ u in rayDiskSector R c₁ c₂, (w.1 * u.1 + w.2 * u.2)| ≤ C * R ^ 2 := by
  obtain ⟨Cbd, hCbd⟩ := card_sectorOuter_sdiff_sectorInner_le c₁ c₂
  set Mw := |w.1| + |w.2|
  have hMw : 0 ≤ Mw := by positivity
  refine ⟨(25 + 2 * max Cbd 0) * Mw, fun R hR ↦ ?_⟩
  let L : ℝ × ℝ → ℝ := fun u ↦ w.1 * u.1 + w.2 * u.2
  set S := latticeInSector R c₁ c₂
  set Sin := sectorInner R c₁ c₂
  set Sout := sectorOuter R c₁ c₂
  set Uin := ⋃ p ∈ Sin, unitSquare p
  have hSin_sub_S := sectorInner_subset_latticeInSector R c₁ c₂
  have hS_sub_Sout := latticeInSector_subset_sectorOuter R c₁ c₂
  have hUin_sub_A := biUnion_sectorInner_subset R c₁ c₂
  have hA_sub_Uout := rayDiskSector_subset_biUnion_sectorOuter (by linarith) c₁ c₂
  have hmeas_Uin : MeasurableSet Uin :=
    Finset.measurableSet_biUnion Sin fun p _ ↦ measurableSet_unitSquare p
  have herr_inner : |∑ p ∈ Sin, L ((p.1 : ℝ), (p.2 : ℝ)) - ∫ u in Uin, L u| ≤
      (Sin.card : ℝ) * Mw := abs_sum_unitSquare_sub_integral_le Sin w
  have hSin_card : (Sin.card : ℝ) ≤ 25 * R ^ 2 := by
    set K : ℤ := ⌈R⌉
    have hK : 0 ≤ K := Int.le_ceil_iff.mpr (by norm_num; linarith)
    have hsub := hSin_sub_S.trans ((Finset.filter_subset _ _).trans
      (diskLattice_subset_box (by linarith) (Int.le_ceil R)))
    have hside : ((Finset.Icc (-K) K).card : ℝ) ≤ 5 * R := by
      rw [card_Icc_sym_real hK]; linarith [Int.ceil_lt_add_one R]
    have hcard_box : ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).card : ℝ) =
        ((Finset.Icc (-K) K).card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul, sq]
    have hle : (Sin.card : ℝ) ≤ ((Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    nlinarith [sq_nonneg (5 * R - ((Finset.Icc (-K) K).card : ℝ))]
  have hbd_card : ((Sout \ Sin).card : ℝ) ≤ max Cbd 0 * R :=
    (hCbd R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have herr_sum_diff : |∑ p ∈ S, L ((p.1 : ℝ), (p.2 : ℝ)) -
      ∑ p ∈ Sin, L ((p.1 : ℝ), (p.2 : ℝ))| ≤ max Cbd 0 * Mw * R ^ 2 := by
    rw [show ∑ p ∈ S, L ((p.1 : ℝ), (p.2 : ℝ)) - ∑ p ∈ Sin, L ((p.1 : ℝ), (p.2 : ℝ)) =
      ∑ p ∈ S \ Sin, L ((p.1 : ℝ), (p.2 : ℝ)) by
        linarith [Finset.sum_sdiff hSin_sub_S (f := fun p ↦ L ((p.1 : ℝ), (p.2 : ℝ)))]]
    have hcard_sdiff : ((S \ Sin).card : ℝ) ≤ max Cbd 0 * R := (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.sdiff_subset_sdiff hS_sub_Sout subset_rfl))).trans hbd_card
    calc |∑ p ∈ S \ Sin, L ((p.1 : ℝ), (p.2 : ℝ))| ≤ ∑ p ∈ S \ Sin, |L ((p.1 : ℝ), (p.2 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S \ Sin, Mw * R := Finset.sum_le_sum fun p hp ↦ abs_linear_le w _ (by linarith)
          (mem_latticeInSector_iff.mp (Finset.sdiff_subset hp)).2.1
      _ = ((S \ Sin).card : ℝ) * (Mw * R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (max Cbd 0 * R) * (Mw * R) := mul_le_mul_of_nonneg_right hcard_sdiff (by positivity)
      _ = max Cbd 0 * Mw * R ^ 2 := by ring
  have herr_int_diff : |(∫ u in rayDiskSector R c₁ c₂, L u) - (∫ u in Uin, L u)| ≤
      max Cbd 0 * Mw * R ^ 2 := by
    have hint_A : IntegrableOn L (rayDiskSector R c₁ c₂) volume :=
      integrableOn_linear_rayDiskSector R c₁ c₂ w
    have hsdiff : (∫ u in rayDiskSector R c₁ c₂, L u) - (∫ u in Uin, L u) =
        ∫ u in rayDiskSector R c₁ c₂ \ Uin, L u :=
      (setIntegral_sdiff hmeas_Uin hint_A hUin_sub_A).symm
    have hdiff_ne : volume (rayDiskSector R c₁ c₂ \ Uin) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_rayDiskSector_ne_top R c₁ c₂) (measure_mono sdiff_subset)
    have hnorm : ‖∫ u in rayDiskSector R c₁ c₂ \ Uin, L u‖ ≤
        ∫ _u in rayDiskSector R c₁ c₂ \ Uin, Mw * R := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrableOn_const hdiff_ne) ?_)
      refine (ae_restrict_iff' ((measurableSet_rayDiskSector R c₁ c₂).diff hmeas_Uin)).mpr
        (ae_of_all _ fun u hu ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs]; exact abs_linear_le w u (by linarith) hu.1.1
    have hvol_diff : volume.real (rayDiskSector R c₁ c₂ \ Uin) ≤ max Cbd 0 * R := by
      have hsub_u : rayDiskSector R c₁ c₂ \ Uin ⊆ ⋃ p ∈ Sout \ Sin, unitSquare p := fun u hu ↦ by
        rcases mem_iUnion₂.mp (hA_sub_Uout hu.1) with ⟨p, hp, hup⟩
        exact mem_iUnion₂.mpr ⟨p, Finset.mem_sdiff.mpr
          ⟨hp, fun hpin ↦ hu.2 (mem_iUnion₂.mpr ⟨p, hpin, hup⟩)⟩, hup⟩
      calc volume.real (rayDiskSector R c₁ c₂ \ Uin)
          ≤ volume.real (⋃ p ∈ Sout \ Sin, unitSquare p) :=
            measureReal_mono hsub_u (volume_biUnion_unitSquare_ne_top _)
        _ = ((Sout \ Sin).card : ℝ) := volume_real_biUnion_unitSquare _
        _ ≤ max Cbd 0 * R := hbd_card
    rw [hsdiff]; rw [setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (calc volume.real (rayDiskSector R c₁ c₂ \ Uin) * (Mw * R)
        ≤ (max Cbd 0 * R) * (Mw * R) := mul_le_mul_of_nonneg_right hvol_diff (by positivity)
      _ = max Cbd 0 * Mw * R ^ 2 := by ring)
  have herr_in_R2 : (Sin.card : ℝ) * Mw ≤ 25 * Mw * R ^ 2 := by nlinarith [hSin_card, hMw]
  have h1 := abs_sub_le (∑ p ∈ S, L ((p.1 : ℝ), (p.2 : ℝ)))
    (∑ p ∈ Sin, L ((p.1 : ℝ), (p.2 : ℝ))) (∫ u in Uin, L u)
  have h2 := abs_sub_le (∑ p ∈ S, L ((p.1 : ℝ), (p.2 : ℝ))) (∫ u in Uin, L u)
    (∫ u in rayDiskSector R c₁ c₂, L u)
  rw [abs_sub_comm (∫ u in Uin, L u) (∫ u in rayDiskSector R c₁ c₂, L u)] at h2
  change |∑ p ∈ S, L ((p.1 : ℝ), (p.2 : ℝ)) - ∫ u in rayDiskSector R c₁ c₂, L u| ≤ _
  linarith

/-- `Asymptotics.IsBigO` formulation of the linear lattice sum error on a sector. -/
theorem isBigO_sum_latticeInSector_sub_integral (c₁ c₂ w : ℝ × ℝ) :
    (fun R : ℝ ↦ ∑ p ∈ latticeInSector R c₁ c₂, (w.1 * p.1 + w.2 * p.2) -
      ∫ u in rayDiskSector R c₁ c₂, (w.1 * u.1 + w.2 * u.2))
      =O[Filter.atTop] (fun R ↦ R ^ 2) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_latticeInSector_sub_integral_le c₁ c₂ w
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  simp only [Real.norm_eq_abs, abs_sq]
  exact (hC R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R))

/-! ### 3. Polar Wedges, Polar Integrals, and Explicit Trigonometric Evaluations -/

/-- Planar polar wedge of outer radius `R` and angular range `[θ₁, θ₂]`, defined via
`polarCoord.symm`. -/
noncomputable def planarWedge (R θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) :=
  polarCoord.symm '' (Set.Ioc 0 R ×ˢ Set.Icc θ₁ θ₂)

theorem planarWedge_def :
    planarWedge = fun R θ₁ θ₂ ↦ polarCoord.symm '' (Set.Ioc 0 R ×ˢ Set.Icc θ₁ θ₂) := by rfl

theorem mem_planarWedge_iff {R θ₁ θ₂ : ℝ} {u : ℝ × ℝ} :
    u ∈ planarWedge R θ₁ θ₂ ↔
      ∃ r ∈ Set.Ioc 0 R, ∃ θ ∈ Set.Icc θ₁ θ₂, (r * Real.cos θ, r * Real.sin θ) = u := by
  simp only [planarWedge, mem_image, mem_prod, Prod.exists, polarCoord_symm_apply]
  exact ⟨fun ⟨r, θ, ⟨hr, hθ⟩, hu⟩ ↦ ⟨r, hr, θ, hθ, hu⟩,
    fun ⟨r, hr, θ, hθ, hu⟩ ↦ ⟨r, θ, ⟨hr, hθ⟩, hu⟩⟩

theorem measurableSet_planarWedge (R θ₁ θ₂ : ℝ) : MeasurableSet (planarWedge R θ₁ θ₂) := by
  by_cases hR : 0 < R
  · have hIoc : Set.Ioc 0 R = ⋃ n : ℕ, Set.Icc (R / (n + 2 : ℝ)) R := by
      ext r; simp only [mem_Ioc, mem_iUnion, mem_Icc]
      refine ⟨fun ⟨hr0, hrR⟩ ↦ ?_, fun ⟨n, hln, hrR⟩ ↦ ⟨lt_of_lt_of_le (by positivity) hln, hrR⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hr0 hR)
      have h1 : R / ((n : ℝ) + 2) < R / ((n : ℝ) + 1) :=
        div_lt_div_of_pos_left hR (by positivity) (by linarith)
      have h2' : R < r * ((n : ℝ) + 1) := by
        have hn' : 1 / ((n : ℝ) + 1) < r / R := by simpa using hn
        have hmul := mul_lt_mul_of_pos_right ((lt_div_iff₀ hR).mp hn')
          (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        field_simp at hmul; linarith
      have hle : R / ((n : ℝ) + 2) ≤ r :=
        (h1.trans ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr h2')).le
      exact ⟨n, hle, hrR⟩
    rw [planarWedge, hIoc, Set.iUnion_prod_const, Set.image_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      ((isCompact_Icc.prod isCompact_Icc).image continuous_polarCoord_symm).measurableSet
  · rw [planarWedge, Set.Ioc_eq_empty hR, empty_prod, image_empty]; exact MeasurableSet.empty

theorem integral_planarWedge_eq_polar (f : ℝ × ℝ → ℝ) {R θ₁ θ₂ : ℝ}
    (h₁ : -Real.pi < θ₁) (h₂ : θ₂ < Real.pi) :
    ∫ u in planarWedge R θ₁ θ₂, f u =
      ∫ p in Set.Ioc 0 R ×ˢ Set.Icc θ₁ θ₂, p.1 * f (polarCoord.symm p) := by
  set S := Set.Ioc 0 R ×ˢ Set.Icc θ₁ θ₂
  have hS_sub : S ⊆ polarCoord.target := fun ⟨_, _⟩ ⟨hr, hθ⟩ ↦
    ⟨hr.1, h₁.trans_le hθ.1, hθ.2.trans_lt h₂⟩
  calc ∫ u in planarWedge R θ₁ θ₂, f u = ∫ u, (planarWedge R θ₁ θ₂).indicator f u :=
        (integral_indicator (measurableSet_planarWedge R θ₁ θ₂)).symm
    _ = ∫ p in polarCoord.target, p.1 • (planarWedge R θ₁ θ₂).indicator f (polarCoord.symm p) :=
        (integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, S.indicator (fun q ↦ q.1 * f (polarCoord.symm q)) p := by
        refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
        by_cases hpS : p ∈ S
        · have himg : polarCoord.symm p ∈ planarWedge R θ₁ θ₂ := mem_image_of_mem _ hpS
          rw [Set.indicator_of_mem himg, Set.indicator_of_mem hpS, smul_eq_mul]
        · have hnimg : polarCoord.symm p ∉ planarWedge R θ₁ θ₂ := by
            rintro ⟨q, hq, hqp⟩; exact hpS ((polarCoord.symm.injOn (hS_sub hq) hp hqp) ▸ hq)
          rw [Set.indicator_of_notMem hnimg, Set.indicator_of_notMem hpS, smul_zero]
    _ = ∫ p in polarCoord.target ∩ S, p.1 * f (polarCoord.symm p) :=
        setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Icc)
    _ = ∫ p in S, p.1 * f (polarCoord.symm p) := by rw [inter_eq_right.mpr hS_sub]

/-- Area of a polar wedge `planarWedge R θ₁ θ₂` for `-π < θ₁ ≤ θ₂ < π` and `0 ≤ R`. -/
theorem volume_real_planarWedge {R θ₁ θ₂ : ℝ} (h₁ : -Real.pi < θ₁) (h₁₂ : θ₁ ≤ θ₂)
    (h₂ : θ₂ < Real.pi) (hR : 0 ≤ R) :
    volume.real (planarWedge R θ₁ θ₂) = (R ^ 2 / 2) * (θ₂ - θ₁) := by
  rw [← setIntegral_one_eq_measureReal, integral_planarWedge_eq_polar (fun _ ↦ 1) h₁ h₂,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ ↦ r) (fun _ : ℝ ↦ (1 : ℝ))
      (Set.Ioc 0 R) (Set.Icc θ₁ θ₂)]
  have hr : ∫ r in Set.Ioc 0 R, r = R ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hR, integral_id]; ring
  have hth : ∫ _θ in Set.Icc θ₁ θ₂, (1 : ℝ) = θ₂ - θ₁ := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le h₁₂,
      integral_one]
  rw [hr, hth]

/-- Polar-coordinate integral of a linear form `w.1 * x + w.2 * y` over `planarWedge R θ₁ θ₂`. -/
theorem integral_planarWedge_linear (w : ℝ × ℝ) {R θ₁ θ₂ : ℝ}
    (h₁ : -Real.pi < θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ < Real.pi) (hR : 0 ≤ R) :
    ∫ u in planarWedge R θ₁ θ₂, (w.1 * u.1 + w.2 * u.2) =
      (R ^ 3 / 3) * ∫ θ in θ₁..θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) := by
  calc ∫ u in planarWedge R θ₁ θ₂, (w.1 * u.1 + w.2 * u.2)
      = ∫ p in Set.Ioc 0 R ×ˢ Set.Icc θ₁ θ₂,
          p.1 ^ 2 * (w.1 * Real.cos p.2 + w.2 * Real.sin p.2) := by
        rw [integral_planarWedge_eq_polar _ h₁ h₂]
        refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc) fun p _ ↦ ?_
        simp only [polarCoord_symm_apply]; ring
    _ = (∫ r in Set.Ioc 0 R, r ^ 2) *
          ∫ θ in Set.Icc θ₁ θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) := by
        rw [Measure.volume_eq_prod]
        exact setIntegral_prod_mul (fun r : ℝ ↦ r ^ 2)
          (fun θ : ℝ ↦ w.1 * Real.cos θ + w.2 * Real.sin θ) (Set.Ioc 0 R) (Set.Icc θ₁ θ₂)
    _ = (R ^ 3 / 3) * ∫ θ in θ₁..θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) := by
        have hr : ∫ r in Set.Ioc 0 R, r ^ 2 = R ^ 3 / 3 := by
          rw [← intervalIntegral.integral_of_le hR, integral_pow]; norm_num
        have hth : ∫ θ in Set.Icc θ₁ θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) =
            ∫ θ in θ₁..θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) := by
          rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le h₁₂]
        rw [hr, hth]

/-- Exact identification between a right-half-plane `rayDiskSector` (minus the origin) and a
`planarWedge`. -/
theorem rayDiskSector_sdiff_zero_eq_planarWedge {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : -(Real.pi / 2) ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi / 2)
    (hdiff : θ₂ - θ₁ < Real.pi) :
    rayDiskSector R (-Real.sin θ₁, Real.cos θ₁) (Real.sin θ₂, -Real.cos θ₂) \ {(0, 0)} =
      planarWedge R θ₁ θ₂ := by
  ext u
  constructor
  · rintro ⟨hu, hne⟩
    have hcos1 := Real.cos_nonneg_of_mem_Icc ⟨h₁, h₁₂.le.trans h₂⟩
    have hcos2 := Real.cos_nonneg_of_mem_Icc ⟨h₁.trans h₁₂.le, h₂⟩
    have hsinpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁₂) hdiff
    have hx_mul : 0 ≤ Real.sin (θ₂ - θ₁) * u.1 := by
      rw [show Real.sin (θ₂ - θ₁) * u.1 =
          Real.cos θ₂ * (-Real.sin θ₁ * u.1 + Real.cos θ₁ * u.2) +
            Real.cos θ₁ * (Real.sin θ₂ * u.1 + -Real.cos θ₂ * u.2) by rw [Real.sin_sub]; ring]
      exact add_nonneg (mul_nonneg hcos2 hu.2.1) (mul_nonneg hcos1 hu.2.2)
    have hux : 0 ≤ u.1 := nonneg_of_mul_nonneg_right hx_mul hsinpos
    have hsrc : u ∈ polarCoord.source := by
      rcases lt_or_eq_of_le hux with hpos | heq
      · exact Or.inl hpos
      · exact Or.inr fun hy ↦ hne (Prod.ext heq.symm hy)
    set p := polarCoord u
    have htar := polarCoord.map_source hsrc
    have hsymm : polarCoord.symm p = u := polarCoord.left_inv hsrc
    have hx : p.1 * Real.cos p.2 = u.1 := congrArg Prod.fst hsymm
    have hy : p.1 * Real.sin p.2 = u.2 := congrArg Prod.snd hsymm
    have hcos_p : 0 ≤ Real.cos p.2 := nonneg_of_mul_nonneg_right (hx ▸ hux) htar.1
    have hp2 : p.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨by_contra fun hn ↦ ?_, by_contra fun hn ↦ ?_⟩
      · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (show Real.pi / 2 < -p.2 by
            linarith [lt_of_not_ge hn]) (by linarith [htar.2.1, Real.pi_pos])
        rw [Real.cos_neg] at hneg; linarith
      · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hn)
          (by linarith [htar.2.2, Real.pi_pos])
        linarith
    have hsin1 : 0 ≤ Real.sin (p.2 - θ₁) := nonneg_of_mul_nonneg_right (by
      rw [show p.1 * Real.sin (p.2 - θ₁) = -Real.sin θ₁ * u.1 + Real.cos θ₁ * u.2 by
        rw [← hx, ← hy, Real.sin_sub]; ring]
      exact hu.2.1) htar.1
    have hsin2 : 0 ≤ Real.sin (θ₂ - p.2) := nonneg_of_mul_nonneg_right (by
      rw [show p.1 * Real.sin (θ₂ - p.2) = Real.sin θ₂ * u.1 + -Real.cos θ₂ * u.2 by
        rw [← hx, ← hy, Real.sin_sub]; ring]
      exact hu.2.2) htar.1
    have hth1 : θ₁ ≤ p.2 := by_contra fun hn ↦ by
      linarith [Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (lt_of_not_ge hn))
        (by linarith [hp2.1, h₁₂, h₂])]
    have hth2 : p.2 ≤ θ₂ := by_contra fun hn ↦ by
      linarith [Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (lt_of_not_ge hn))
        (by linarith [hp2.2, h₁, h₁₂])]
    have hr2 : p.1 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
      rw [← hx, ← hy]; nlinarith [Real.sin_sq_add_cos_sq p.2]
    exact ⟨p, ⟨⟨htar.1, (sq_le_sq₀ htar.1.le hR).mp (hr2 ▸ hu.1)⟩, ⟨hth1, hth2⟩⟩, hsymm⟩
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrR⟩, ⟨ht1, ht2⟩⟩, rfl⟩
    simp only [polarCoord_symm_apply]
    refine ⟨⟨?_, ?_, ?_⟩, fun h0 ↦ ?_⟩
    · rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ]]
      exact pow_le_pow_left₀ hr0.le hrR 2
    · rw [show -Real.sin θ₁ * (r * Real.cos θ) + Real.cos θ₁ * (r * Real.sin θ) =
        r * Real.sin (θ - θ₁) by rw [Real.sin_sub]; ring]
      exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [show Real.sin θ₂ * (r * Real.cos θ) + -Real.cos θ₂ * (r * Real.sin θ) =
        r * Real.sin (θ₂ - θ) by rw [Real.sin_sub]; ring]
      exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · have h1 : r * Real.cos θ = 0 := congrArg Prod.fst h0
      have h2 : r * Real.sin θ = 0 := congrArg Prod.snd h0
      have hr2 : r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) =
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by ring
      rw [h1, h2, Real.sin_sq_add_cos_sq] at hr2; nlinarith [sq_nonneg r]

private lemma rayDiskSector_ae_eq_planarWedge {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : -(Real.pi / 2) ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi / 2)
    (hdiff : θ₂ - θ₁ < Real.pi) :
    rayDiskSector R (-Real.sin θ₁, Real.cos θ₁) (Real.sin θ₂, -Real.cos θ₂) =ᵐ[volume]
      planarWedge R θ₁ θ₂ := by
  have hnull : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
    have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    exact measure_singleton _
  rw [← rayDiskSector_sdiff_zero_eq_planarWedge hR h₁ h₁₂ h₂ hdiff]
  exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull)).symm

theorem volume_real_rayDiskSector_of_angles {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : -(Real.pi / 2) ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi / 2)
    (hdiff : θ₂ - θ₁ < Real.pi) :
    volume.real (rayDiskSector R (-Real.sin θ₁, Real.cos θ₁) (Real.sin θ₂, -Real.cos θ₂)) =
      (R ^ 2 / 2) * (θ₂ - θ₁) := by
  rw [measureReal_congr (rayDiskSector_ae_eq_planarWedge hR h₁ h₁₂ h₂ hdiff)]
  exact volume_real_planarWedge (by linarith [Real.pi_pos]) h₁₂.le (by linarith [Real.pi_pos]) hR

theorem integral_rayDiskSector_linear_of_angles (w : ℝ × ℝ) {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : -(Real.pi / 2) ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi / 2)
    (hdiff : θ₂ - θ₁ < Real.pi) :
    ∫ u in rayDiskSector R (-Real.sin θ₁, Real.cos θ₁) (Real.sin θ₂, -Real.cos θ₂),
        (w.1 * u.1 + w.2 * u.2) =
      (R ^ 3 / 3) * ∫ θ in θ₁..θ₂, (w.1 * Real.cos θ + w.2 * Real.sin θ) := by
  rw [setIntegral_congr_set (rayDiskSector_ae_eq_planarWedge hR h₁ h₁₂ h₂ hdiff)]
  exact integral_planarWedge_linear w (by linarith [Real.pi_pos]) h₁₂.le
    (by linarith [Real.pi_pos]) hR

/-! #### Explicit Trigonometric Constants and Angular Integrals (Sections 8.1 and 8.4) -/

theorem arctan_two_sub_arctan_half_pos : 0 < Real.arctan 2 - Real.arctan (1 / 2) :=
  sub_pos.mpr (Real.arctan_strictMono (by norm_num))

theorem cos_arctan_two : Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 := by
  rw [Real.cos_arctan]; norm_num

theorem sin_arctan_two : Real.sin (Real.arctan 2) = 2 / Real.sqrt 5 := by
  rw [Real.sin_arctan]; norm_num

private lemma sqrt_one_add_quarter : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
  rw [show (1 + (1 / 2 : ℝ) ^ 2) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem cos_arctan_half : Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5 := by
  rw [Real.cos_arctan, sqrt_one_add_quarter]; ring

theorem sin_arctan_half : Real.sin (Real.arctan (1 / 2)) = 1 / Real.sqrt 5 := by
  rw [Real.sin_arctan, sqrt_one_add_quarter]; ring

theorem arctan_half_add_arctan_two : Real.arctan (1 / 2) + Real.arctan 2 = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at h; linarith

theorem integral_sector1_angle :
    ∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ) = 1 / Real.sqrt 5 := by
  rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
      (Real.continuous_sin.intervalIntegrable _ _), integral_cos, integral_sin,
    sin_arctan_two, cos_arctan_two, Real.sin_pi_div_four, Real.cos_pi_div_four]
  ring

theorem integral_sector2_angle :
    ∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ) =
      4 / Real.sqrt 5 - 1 := by
  rw [intervalIntegral.integral_sub (f := fun θ ↦ 2 * Real.sin θ) (g := Real.cos)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sin, integral_cos,
    cos_arctan_two, sin_arctan_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem integral_sector3_angle :
    ∫ θ in (-Real.pi / 2)..(-Real.pi / 4), (Real.cos θ - 2 * Real.sin θ) =
      1 + Real.sqrt 2 / 2 := by
  rw [intervalIntegral.integral_sub (f := Real.cos) (g := fun θ ↦ 2 * Real.sin θ)
      (Real.continuous_cos.intervalIntegrable _ _)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, integral_sin,
    show -Real.pi / 4 = -(Real.pi / 4) by ring, show -Real.pi / 2 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem integral_sector3_angle_shifted :
    ∫ θ in (3 * Real.pi / 2)..(7 * Real.pi / 4), (Real.cos θ - 2 * Real.sin θ) =
      1 + Real.sqrt 2 / 2 := by
  have hc := intervalIntegral.integral_comp_add_right
    (fun θ ↦ Real.cos θ - 2 * Real.sin θ) (2 * Real.pi) (a := -Real.pi / 2) (b := -Real.pi / 4)
  rw [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring,
    show -Real.pi / 4 + 2 * Real.pi = 7 * Real.pi / 4 by ring] at hc
  rw [← hc]; simp_rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact integral_sector3_angle

theorem sum_sector_angle_integrals :
    (∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ)) +
      (∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ)) +
      (∫ θ in (-Real.pi / 2)..(-Real.pi / 4), (Real.cos θ - 2 * Real.sin θ)) =
        Real.sqrt 2 / 2 + Real.sqrt 5 := by
  rw [integral_sector1_angle, integral_sector2_angle, integral_sector3_angle]
  have h5 : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
    have hpos : (0 : ℝ) < Real.sqrt 5 := by positivity
    field_simp; norm_num
  rw [show 1 / Real.sqrt 5 + (4 / Real.sqrt 5 - 1) + (1 + Real.sqrt 2 / 2) =
    Real.sqrt 2 / 2 + 5 / Real.sqrt 5 by ring, h5]

theorem sum_sector_angle_integrals_shifted :
    (∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ)) +
      (∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ)) +
      (∫ θ in (3 * Real.pi / 2)..(7 * Real.pi / 4), (Real.cos θ - 2 * Real.sin θ)) =
        Real.sqrt 2 / 2 + Real.sqrt 5 := by
  rw [integral_sector3_angle_shifted, ← integral_sector3_angle]; exact sum_sector_angle_integrals

theorem volume_real_rayDiskSector_proj2D {R : ℝ} (hR : 0 ≤ R) :
    volume.real (rayDiskSector R (-1, 2) (2, -1)) =
      (R ^ 2 / 2) * (Real.arctan 2 - Real.arctan (1 / 2)) := by
  have hvol := volume_real_rayDiskSector_of_angles hR (θ₁ := Real.arctan (1 / 2))
    (θ₂ := Real.arctan 2) (Real.neg_pi_div_two_lt_arctan _).le
    (Real.arctan_strictMono (by norm_num : (1 / 2 : ℝ) < 2)) (Real.arctan_lt_pi_div_two _).le
    (by linarith [Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2),
      Real.arctan_lt_pi_div_two 2, Real.pi_pos])
  have hc1 : (-Real.sin (Real.arctan (1 / 2)), Real.cos (Real.arctan (1 / 2))) =
      (1 / Real.sqrt 5) • (-1, 2) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_arctan_half,
      cos_arctan_half] <;> ring
  have hc2 : (Real.sin (Real.arctan 2), -Real.cos (Real.arctan 2)) =
      (1 / Real.sqrt 5) • (2, -1) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_arctan_two,
      cos_arctan_two] <;> ring
  rw [hc1, hc2, rayDiskSector_smul_left (by positivity),
    rayDiskSector_smul_right (by positivity)] at hvol
  exact hvol

theorem integral_rayDiskSector_S1 {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in rayDiskSector R (-1, 1) (2, -1), (u.1 + u.2) =
      (R ^ 3 / 3) * ∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ) := by
  have hint := integral_rayDiskSector_linear_of_angles (1, 1) hR (θ₁ := Real.pi / 4)
    (θ₂ := Real.arctan 2) (by linarith [Real.pi_pos])
    (by rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num))
    (Real.arctan_lt_pi_div_two _).le (by linarith [Real.arctan_lt_pi_div_two 2, Real.pi_pos])
  have hc1 : (-Real.sin (Real.pi / 4), Real.cos (Real.pi / 4)) = (Real.sqrt 2 / 2) • (-1, 1) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.sin_pi_div_four,
      Real.cos_pi_div_four] <;> ring
  have hc2 : (Real.sin (Real.arctan 2), -Real.cos (Real.arctan 2)) =
      (1 / Real.sqrt 5) • (2, -1) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_arctan_two,
      cos_arctan_two] <;> ring
  rw [hc1, hc2, rayDiskSector_smul_left (by positivity),
    rayDiskSector_smul_right (by positivity)] at hint
  simpa [one_mul] using hint

theorem integral_rayDiskSector_S2 {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in rayDiskSector R (-2, 1) (1, 0), (2 * u.2 - u.1) =
      (R ^ 3 / 3) * ∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ) := by
  have hint := integral_rayDiskSector_linear_of_angles (-1, 2) hR (θ₁ := Real.arctan 2)
    (θ₂ := Real.pi / 2) (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two 2) le_rfl
    (by linarith [Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 2), Real.pi_pos])
  have hc1 : (-Real.sin (Real.arctan 2), Real.cos (Real.arctan 2)) =
      (1 / Real.sqrt 5) • (-2, 1) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_arctan_two,
      cos_arctan_two] <;> ring
  have hc2 : (Real.sin (Real.pi / 2), -Real.cos (Real.pi / 2)) = (1, 0) := by ext <;> simp
  rw [hc1, hc2, rayDiskSector_smul_left (by positivity)] at hint
  convert hint using 2
  · ext u; ring
  · congr 1; ext θ; ring

theorem integral_rayDiskSector_S3 {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in rayDiskSector R (1, 0) (-1, -1), (u.1 - 2 * u.2) =
      (R ^ 3 / 3) * ∫ θ in (-Real.pi / 2)..(-Real.pi / 4), (Real.cos θ - 2 * Real.sin θ) := by
  have hint := integral_rayDiskSector_linear_of_angles (1, -2) hR (θ₁ := -Real.pi / 2)
    (θ₂ := -Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc1 : (-Real.sin (-Real.pi / 2), Real.cos (-Real.pi / 2)) = (1, 0) := by
    ext <;> simp [show -Real.pi / 2 = -(Real.pi / 2) by ring]
  have hc2 : (Real.sin (-Real.pi / 4), -Real.cos (-Real.pi / 4)) =
      (Real.sqrt 2 / 2) • (-1, -1) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_four, Real.cos_pi_div_four] <;> ring
  rw [hc1, hc2, rayDiskSector_smul_right (by positivity)] at hint
  convert hint using 2
  · ext u; ring
  · congr 1; ext θ; ring

/-! ### 4. Modular Interval Counting and Discrete Power Sums -/

/-- Number of integers `k ∈ [a, b]` congruent to `c` modulo `q` (`0 < q`). -/
def countModEqIcc (a b c : ℤ) (q : ℕ) (_hq : 0 < q) : ℕ :=
  ((Finset.Icc a b).filter (fun k ↦ k ≡ c [ZMOD q])).card

theorem countModEqIcc_def :
    countModEqIcc = fun (a b c : ℤ) (q : ℕ) (_ : 0 < q) ↦
      ((Finset.Icc a b).filter (fun k ↦ k ≡ c [ZMOD q])).card := by rfl

@[simp]
theorem countModEqIcc_apply (a b c : ℤ) (q : ℕ) (hq : 0 < q) :
    countModEqIcc a b c q hq = ((Finset.Icc a b).filter (fun k ↦ k ≡ c [ZMOD q])).card := by rfl

private lemma ediv_lt_iff_lt_mul_pos {x q t : ℤ} (hq : 0 < q) : x / q < t ↔ x < q * t := by
  have hmod := Int.emod_add_mul_ediv x q
  have hnn := Int.emod_nonneg x hq.ne'; have hlt := Int.emod_lt_of_pos x hq
  refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun hn ↦ ?_⟩
  · linarith [Int.mul_le_mul_of_nonneg_left (show x / q + 1 ≤ t from h) hq.le]
  · linarith [Int.mul_le_mul_of_nonneg_left (le_of_not_gt hn) hq.le]

private lemma mul_le_iff_le_ediv_pos {y q t : ℤ} (hq : 0 < q) : q * t ≤ y ↔ t ≤ y / q := by
  have hmod := Int.emod_add_mul_ediv y q
  have hnn := Int.emod_nonneg y hq.ne'; have hlt := Int.emod_lt_of_pos y hq
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun h ↦ ?_⟩
  · linarith [Int.mul_le_mul_of_nonneg_left (show y / q + 1 ≤ t from lt_of_not_ge hn) hq.le]
  · linarith [Int.mul_le_mul_of_nonneg_left h hq.le]

theorem countModEqIcc_eq_toNat {a b c : ℤ} {q : ℕ} (hq : 0 < q) :
    countModEqIcc a b c q hq = ((b - c) / (q : ℤ) - (a - 1 - c) / (q : ℤ)).toNat := by
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hcard : ((Finset.Icc a b).filter (fun k ↦ k ≡ c [ZMOD q])).card =
      (Finset.Ioc ((a - 1 - c) / (q : ℤ)) ((b - c) / (q : ℤ))).card := by
    symm
    refine Finset.card_nbij' (fun t ↦ c + (q : ℤ) * t) (fun k ↦ (k - c) / (q : ℤ)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨by linarith [(ediv_lt_iff_lt_mul_pos hqZ).mp ht.1],
        by linarith [(mul_le_iff_le_ediv_pos hqZ).mpr ht.2]⟩,
        (Int.modEq_iff_add_fac.mpr ⟨t, rfl⟩).symm⟩
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢
      obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hk.2.symm
      rw [show k - c = (q : ℤ) * t by linarith, Int.mul_ediv_cancel_left t hqZ.ne']
      exact ⟨(ediv_lt_iff_lt_mul_pos (t := t) hqZ).mpr (by linarith),
        (mul_le_iff_le_ediv_pos (t := t) hqZ).mp (by linarith)⟩
    · intro t _
      dsimp only; rw [show c + (q : ℤ) * t - c = (q : ℤ) * t by ring,
        Int.mul_ediv_cancel_left t hqZ.ne']
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter] at hk
      obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hk.2.symm
      dsimp only; rw [show k - c = (q : ℤ) * t by linarith, Int.mul_ediv_cancel_left t hqZ.ne']
      linarith
  rw [countModEqIcc_apply, hcard, Int.card_Ioc]

/-- Sharp bound on the number of integers in `[a, b]` in a residue class modulo `q`. -/
theorem abs_countModEqIcc_sub_le {a b c : ℤ} {q : ℕ} (hq : 0 < q) (hab : a ≤ b) :
    |(countModEqIcc a b c q hq : ℝ) - ((b - a : ℝ) / q)| ≤ 1 := by
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set U := (b - c) / (q : ℤ); set L := (a - 1 - c) / (q : ℤ)
  have hLU : L ≤ U := Int.ediv_le_ediv hqZ (by linarith)
  have hcnt : (countModEqIcc a b c q hq : ℝ) = ((U - L : ℤ) : ℝ) := by
    rw [countModEqIcc_eq_toNat hq, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hLU)]
  have hUmod := Int.emod_add_mul_ediv (b - c) (q : ℤ)
  have hLmod := Int.emod_add_mul_ediv (a - 1 - c) (q : ℤ)
  have hU0 := Int.emod_nonneg (b - c) hqZ.ne'; have hU1 := Int.emod_lt_of_pos (b - c) hqZ
  have hL0 := Int.emod_nonneg (a - 1 - c) hqZ.ne'; have hL1 := Int.emod_lt_of_pos (a - 1 - c) hqZ
  have hmul1 : ((b - a : ℝ) - (q : ℝ)) ≤ (q : ℝ) * ((U - L : ℤ) : ℝ) := by
    exact_mod_cast (by linarith : (b - a) - (q : ℤ) ≤ (q : ℤ) * (U - L))
  have hmul2 : (q : ℝ) * ((U - L : ℤ) : ℝ) ≤ (b - a : ℝ) + (q : ℝ) := by
    exact_mod_cast (by linarith : (q : ℤ) * (U - L) ≤ (b - a) + (q : ℤ))
  have h1 : (b - a : ℝ) / q - 1 ≤ ((U - L : ℤ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]; linarith
  have h2 : ((U - L : ℤ) : ℝ) ≤ (b - a : ℝ) / q + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hqR]; linarith
  rw [hcnt, abs_le]; exact ⟨by linarith, by linarith⟩

theorem abs_countModEqIcc_sub_le_two {a b c : ℤ} {q : ℕ} (hq : 0 < q) (hab : a ≤ b) :
    |(countModEqIcc a b c q hq : ℝ) - ((b - a : ℝ) / q)| ≤ 2 :=
  (abs_countModEqIcc_sub_le hq hab).trans (by norm_num)

theorem sum_Icc_real_eq (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring

theorem abs_sum_Icc_real_sub_le (M : ℕ) :
    |∑ m ∈ Finset.Icc 1 M, (m : ℝ) - (M : ℝ) ^ 2 / 2| ≤ (M : ℝ) := by
  rw [sum_Icc_real_eq, show (M : ℝ) * ((M : ℝ) + 1) / 2 - (M : ℝ) ^ 2 / 2 = (M : ℝ) / 2 by ring,
    abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) M]

theorem isBigO_sum_Icc_real_sub :
    (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) - (M : ℝ) ^ 2 / 2) =O[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with M
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), one_mul]
  exact abs_sum_Icc_real_sub_le M

theorem sum_Icc_sq_real_eq (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring

theorem abs_sum_Icc_sq_real_sub_le (M : ℕ) :
    |∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 2 - (M : ℝ) ^ 3 / 3| ≤ (M : ℝ) ^ 2 := by
  rw [sum_Icc_sq_real_eq,
    show (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 - (M : ℝ) ^ 3 / 3 =
      (M : ℝ) ^ 2 / 2 + (M : ℝ) / 6 by ring,
    abs_of_nonneg (by positivity)]
  cases M with
  | zero => simp
  | succ k =>
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    linarith

theorem isBigO_sum_Icc_sq_real_sub :
    (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 2 - (M : ℝ) ^ 3 / 3) =O[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with M
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (M : ℝ)), one_mul]
  exact abs_sum_Icc_sq_real_sub_le M

end Papers.arxiv_2509_17838
