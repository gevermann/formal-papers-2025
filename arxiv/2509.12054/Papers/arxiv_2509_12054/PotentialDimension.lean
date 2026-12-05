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

public import Papers.arxiv_2509_12054.Kernel

/-!
# Dyadic `s`-Energy, Hausdorff Dimension Lower Bound, and Haar Witnesses

This module formalizes in Lean 4 (with standard axioms) Subsection 4.1 (`\label{main}`,
`\label{geq}`, `\label{Knx}`) of Valentin Skvortsov, *Analogues of `s`-potential and `s`-energy of
mass distribution on Cantor dyadic group and their relation to Hausdorff dimension*
(`arXiv:2509.12054v1`), together with sharpness at `1 ≤ s` and Haar measure finite-energy
witnesses on `CantorDyadicGroup`.

All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.

## Main declarations

* `rieszPotential_eq_top_of_limsup_pos`: dyadic annulus divergence criterion for `rieszPotential`.
* `measure_limsup_dyadicCoset_pos_eq_zero`: `μ`-nullity of points with positive coset-mass
  `limsup` when `rieszEnergy s μ ≠ ⊤`.
* `hausdorffMeasure_eq_top_of_rieszEnergy_ne_top`: infinite `s`-dimensional Hausdorff measure of
  sets carrying positive atomless finite mass of finite `s`-energy.
* `ofReal_le_dimH_of_rieszEnergy_ne_top`: Frostman's Hausdorff dimension lower bound
  `ENNReal.ofReal s ≤ dimH E` (Theorem 1, `\label{main}`).
* `rieszEnergy_eq_top_of_one_le`: sharpness at `1 ≤ s`.
* `rieszPotential_haar`, `rieszEnergy_haar`, `rieszEnergy_haar_ne_top`: constant `s`-potential and
  finite `s`-energy of normalized Haar measure for `0 < s < 1`.
-/

public section

namespace Papers.arxiv_2509_12054

open CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Dyadic Annuli, `s`-Energy, and Hausdorff Dimension Lower Bound -/

private theorem ofReal_two_inv_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

private theorem two_inv_pow_pos (n : ℕ) : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n :=
  ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n

private theorem iInter_dyadicCoset (x : CantorDyadicGroup) :
    (⋂ m : ℕ, dyadicCoset m x) = {x} := by
  ext y; simp only [mem_iInter, mem_dyadicCoset_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ext fun i ↦ h (i + 1) i (Nat.lt_succ_self i), fun h _ _ _ ↦ by simp [h]⟩

private theorem tendsto_measure_dyadicCoset_zero {μ : Measure CantorDyadicGroup}
    [IsFiniteMeasure μ] [NullSingletonClass μ] (x : CantorDyadicGroup) :
    Tendsto (fun m : ℕ ↦ μ (dyadicCoset m x)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (fun m ↦ (measurableSet_dyadicCoset m x).nullMeasurableSet)
    (dyadicCoset_antitone x) ⟨0, measure_ne_top μ _⟩
  rwa [iInter_dyadicCoset, measure_singleton] at h

/-- If an atomless finite measure `μ` satisfies
`0 < limsup_{n → ∞} μ (dyadicCoset n x) * 2 ^ (n * s)` at `x` with `0 ≤ s`, then
`rieszPotential s μ x = ⊤`. -/
theorem rieszPotential_eq_top_of_limsup_pos {s : ℝ} (hs : 0 ≤ s) {μ : Measure CantorDyadicGroup}
    [IsFiniteMeasure μ] [NullSingletonClass μ] {x : CantorDyadicGroup}
    (hlim : 0 < limsup (fun n : ℕ ↦ μ (dyadicCoset n x) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)))
      atTop) : rieszPotential s μ x = ⊤ := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ μ (dyadicCoset n x) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s))
  obtain ⟨c, hc0, hclt⟩ := exists_between hlim
  let ε : ℝ≥0∞ := min c 1
  have hε0 : 0 < ε := lt_min hc0 zero_lt_one
  have hε_top : ε ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right c 1) ENNReal.one_lt_top)
  have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε0.ne' ENNReal.ofNat_ne_top
  have hε_lt : ε < limsup u atTop := lt_of_le_of_lt (min_le_left c 1) hclt
  have hfreq : ∀ N : ℕ, ∃ nm : ℕ × ℕ, N ≤ nm.1 ∧ nm.1 < nm.2 ∧
      ε / 2 ≤ μ (dyadicCoset nm.1 x \ dyadicCoset nm.2 x) *
        ENNReal.ofReal ((2 : ℝ) ^ ((nm.1 : ℝ) * s)) := fun N ↦ by
    obtain ⟨n, hnN, hnu⟩ :=
      (frequently_lt_of_lt_limsup isCobounded_le_of_bot hε_lt).forall_exists_of_atTop N
    let wn : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s))
    have htend : Tendsto (fun m : ℕ ↦ μ (dyadicCoset m x) * wn) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (tendsto_measure_dyadicCoset_zero (μ := μ) x)
        (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε2_pos))
    let m := max (n + 1) M
    have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
    have hm_small : μ (dyadicCoset m x) * wn < ε / 2 := hM m (le_max_right _ _)
    have hsub : dyadicCoset m x ⊆ dyadicCoset n x := dyadicCoset_antitone x hnm.le
    have hsplit : μ (dyadicCoset n x) =
        μ (dyadicCoset n x \ dyadicCoset m x) + μ (dyadicCoset m x) := by
      nth_rw 1 [← Set.sdiff_union_of_subset hsub]
      exact measure_union disjoint_sdiff_self_left (measurableSet_dyadicCoset m x)
    have hineq : ε ≤ μ (dyadicCoset n x \ dyadicCoset m x) * wn + ε / 2 := by
      calc
        ε ≤ u n := hnu.le
        _ = μ (dyadicCoset n x \ dyadicCoset m x) * wn + μ (dyadicCoset m x) * wn := by
          dsimp [u, wn]; rw [hsplit, add_mul]
        _ ≤ μ (dyadicCoset n x \ dyadicCoset m x) * wn + ε / 2 := by gcongr
    nth_rw 1 [← ENNReal.add_halves ε] at hineq
    exact ⟨(n, m), hnN, hnm,
      (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hε_top (by norm_num))).mp hineq⟩
  choose nextPair hnext using hfreq
  let pair : ℕ → ℕ × ℕ := fun i ↦ Nat.rec (nextPair 0) (fun _ p ↦ nextPair p.2) i
  have hpair_lt : ∀ i, (pair i).1 < (pair i).2 := fun i ↦ by
    cases i with | zero => exact (hnext 0).2.1 | succ j => exact (hnext (pair j).2).2.1
  have hpair_step : ∀ i, (pair i).2 ≤ (pair (i + 1)).1 := fun i ↦ (hnext (pair i).2).1
  have hpair_mono : ∀ {i j}, i < j → (pair i).2 ≤ (pair j).1 := by
    intro i j hij; have hle : i + 1 ≤ j := Nat.succ_le_of_lt hij; clear hij
    induction j, hle using Nat.le_induction with
    | base => exact hpair_step i
    | succ k _ ih => exact ih.trans ((hpair_lt k).le.trans (hpair_step k))
  let A : ℕ → Set CantorDyadicGroup := fun i ↦ dyadicCoset (pair i).1 x \ dyadicCoset (pair i).2 x
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (measurableSet_dyadicCoset _ x).diff (measurableSet_dyadicCoset _ x)
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    have hlt : ∀ {i j}, i < j → Disjoint (A i) (A j) := fun hij ↦
      disjoint_left.mpr fun _ ⟨_, hnot_i⟩ ⟨hy_j, _⟩ ↦
        hnot_i (dyadicCoset_antitone x (hpair_mono hij) hy_j)
    exact fun i j hij ↦ (lt_trichotomy i j).elim hlt fun h ↦
      h.elim (fun heq ↦ absurd heq hij) fun hgt ↦ (hlt hgt).symm
  have hA_est : ∀ i, ε / 2 ≤ ∫⁻ y in A i, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ := fun i ↦ by
    have hbound : ∀ y ∈ A i, ENNReal.ofReal ((2 : ℝ) ^ (((pair i).1 : ℝ) * s)) ≤
        ENNReal.ofReal (rieszKernel s (x - y)) := fun y ⟨hy1, hy2⟩ ↦ by
      refine ENNReal.ofReal_le_ofReal (two_rpow_le_rieszKernel hs ?_ ?_)
      · rw [dyadicFirstCoset_def, ← neg_sub y x, neg_eq_self]; exact hy1
      · exact sub_ne_zero.mpr fun hxy ↦ hy2 (hxy ▸ self_mem_dyadicCoset _ x)
    have hpair_est : ε / 2 ≤ μ (A i) * ENNReal.ofReal ((2 : ℝ) ^ (((pair i).1 : ℝ) * s)) := by
      cases i with | zero => exact (hnext 0).2.2 | succ j => exact (hnext (pair j).2).2.2
    calc
      ε / 2 ≤ ENNReal.ofReal ((2 : ℝ) ^ (((pair i).1 : ℝ) * s)) * μ (A i) := by rwa [mul_comm]
      _ = ∫⁻ _y in A i, ENNReal.ofReal ((2 : ℝ) ^ (((pair i).1 : ℝ) * s)) ∂μ :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in A i, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ :=
        setLIntegral_mono' (hA_meas i) hbound
  refine top_unique ?_
  calc
    ⊤ = ∑' _i : ℕ, (ε / 2) := (ENNReal.tsum_const_eq_top_of_ne_zero hε2_pos.ne').symm
    _ ≤ ∑' i : ℕ, ∫⁻ y in A i, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ := tsum_le_tsum hA_est
    _ = ∫⁻ y in ⋃ i, A i, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ :=
      (lintegral_iUnion hA_meas hA_disj _).symm
    _ ≤ rieszPotential s μ x := by rw [rieszPotential_def]; exact setLIntegral_le_lintegral _ _

/-- For `0 ≤ s` and an atomless finite measure `μ` with `rieszEnergy s μ ≠ ⊤`, the set of points in
`E` where `limsup_{n → ∞} μ (dyadicCoset n x) * 2 ^ (n * s) > 0` has `μ`-measure zero. -/
theorem measure_limsup_dyadicCoset_pos_eq_zero {s : ℝ} (hs : 0 ≤ s) {μ : Measure CantorDyadicGroup}
    [IsFiniteMeasure μ] [NullSingletonClass μ] (E : Set CantorDyadicGroup)
    (hI : rieszEnergy s μ ≠ ⊤) :
    μ {x ∈ E | 0 < limsup
      (fun n : ℕ ↦ μ (dyadicCoset n x) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s))) atTop} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (ae_iff.mp (ae_lt_top (measurable_rieszPotential s μ) (rieszEnergy_def s μ ▸ hI)))
  simp only [mem_ofPred_eq, not_lt, top_le_iff]; exact rieszPotential_eq_top_of_limsup_pos hs hx.2

private theorem le_hausdorffMeasure_restrict_goodSet {s : ℝ} (hs0 : 0 < s)
    {μ : Measure CantorDyadicGroup} [NullSingletonClass μ] {C : ℝ≥0∞} (hC0 : 0 < C)
    (hCtop : C ≠ ⊤) (k : ℕ) {G : Set CantorDyadicGroup} (hG_meas : MeasurableSet G)
    (hG : ∀ x ∈ G, ∀ n ≥ k, μ (dyadicCoset n x) ≤ C * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ s) :
    (C * (2 : ℝ≥0∞) ^ s)⁻¹ • μ.restrict G ≤ μH[s] := by
  let a : ℝ≥0∞ := (C * (2 : ℝ≥0∞) ^ s)⁻¹
  refine Measure.le_hausdorffMeasure s (a • μ.restrict G) ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))
    (two_inv_pow_pos (k + 1)) fun t ht ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hG_meas]
  by_cases hne : (t ∩ G).Nonempty
  · rcases eq_or_ne (Metric.ediam t) 0 with hd0 | hd0
    · simp [((Metric.ediam_eq_zero_iff.mp hd0).anti inter_subset_left).measure_zero μ]
    · have hlim2 : Tendsto (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ j) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have hex : ∃ j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j ≤ Metric.ediam t := by
        obtain ⟨j, hj⟩ := (hlim2.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hd0))).exists
        exact ⟨j, hj.le⟩
      classical
      let j := Nat.find hex
      have hj_spec : (2 : ℝ≥0∞)⁻¹ ^ j ≤ Metric.ediam t := Nat.find_spec hex
      have hjk : k + 1 ≤ j := by
        by_contra! hlt
        have hbad : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
          rw [ofReal_two_inv_pow, ofReal_two_inv_pow]; exact hj_spec.trans ht
        exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbad)
          (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hlt)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hlt_m : Metric.ediam t < (2 : ℝ≥0∞)⁻¹ ^ m :=
        not_le.mp (Nat.find_min hex (by omega : m < j))
      rw [hm] at hj_spec; obtain ⟨x₀, hx₀t, hx₀G⟩ := hne
      have ht_sub : t ⊆ dyadicCoset m x₀ := fun y hy ↦ by
        have hed := (Metric.edist_le_ediam_of_mem hx₀t hy).trans_lt hlt_m
        rw [edist_dist, ← ofReal_two_inv_pow] at hed
        exact mem_dyadicCoset_of_dist_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed)
      have h2s_id : ((2 : ℝ≥0∞)⁻¹ ^ m) ^ s =
          (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ^ s := by
        rw [pow_succ', ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← mul_assoc,
          ← ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
          ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, ENNReal.one_rpow, one_mul]
      have hc2_0 : C * (2 : ℝ≥0∞) ^ s ≠ 0 := mul_ne_zero hC0.ne' (by positivity)
      have hc2_top : C * (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
        ENNReal.mul_ne_top hCtop (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
      calc
        a * μ (t ∩ G) ≤ a * μ (dyadicCoset m x₀) := by gcongr; exact inter_subset_left.trans ht_sub
        _ ≤ a * (C * ((2 : ℝ≥0∞)⁻¹ ^ m) ^ s) := by gcongr; exact hG x₀ hx₀G m (by omega)
        _ = (a * (C * (2 : ℝ≥0∞) ^ s)) * ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ^ s := by rw [h2s_id]; ring
        _ = ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ^ s := by rw [ENNReal.inv_mul_cancel hc2_0 hc2_top, one_mul]
        _ ≤ Metric.ediam t ^ s := ENNReal.rpow_le_rpow hj_spec hs0.le
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty, mul_zero]; positivity

/-- If `0 < s` and an atomless finite measure `μ` satisfies `μ E ≠ 0` and `rieszEnergy s μ ≠ ⊤`,
then `μH[s] E = ⊤`. -/
theorem hausdorffMeasure_eq_top_of_rieszEnergy_ne_top {s : ℝ} (hs0 : 0 < s)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {E : Set CantorDyadicGroup} (hμE : μ E ≠ 0) (hI : rieszEnergy s μ ≠ ⊤) : μH[s] E = ⊤ := by
  let E₁ : Set CantorDyadicGroup := {x ∈ E | 0 < limsup
    (fun n : ℕ ↦ μ (dyadicCoset n x) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s))) atTop}
  let F : Set CantorDyadicGroup := E \ E₁
  have hμE₁ : μ E₁ = 0 := measure_limsup_dyadicCoset_pos_eq_zero hs0.le E hI
  have hμF_eq : μ F = μ E := le_antisymm (measure_mono sdiff_subset) <|
    (measure_mono fun x hx ↦ (em (x ∈ E₁)).elim Or.inr fun hx1 ↦ Or.inl ⟨hx, hx1⟩).trans
      ((measure_union_le F E₁).trans_eq (by rw [hμE₁, add_zero]))
  have hbound_all : ∀ {C : ℝ≥0∞}, 0 < C → C ≠ ⊤ →
      (C * (2 : ℝ≥0∞) ^ s)⁻¹ * μ E ≤ μH[s] E := fun {C} hC0 hCtop ↦ by
    let G : ℕ → Set CantorDyadicGroup := fun k ↦
      {x | ∀ n ≥ k, μ (dyadicCoset n x) ≤ C * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ s}
    have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦ by
      have heq : G k = ⋂ (n : ℕ) (_ : k ≤ n),
          {x : CantorDyadicGroup | μ (dyadicCoset n x) ≤ C * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ s} := by
        ext x; simp [G]
      refine heq ▸ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ isOpen_iff_mem_nhds.mpr
        (fun x hx ↦ mem_of_superset ((isOpen_dyadicCoset n x).mem_nhds (self_mem_dyadicCoset n x))
          fun y hy ↦ ?_) |>.measurableSet
      simp only [mem_ofPred_eq] at hx ⊢; rwa [← dyadicCoset_eq_iff.mpr hy]
    have hG_mono : Monotone G := fun _ _ hab _ hx n hn ↦ hx n (hab.trans hn)
    have hFG_union : (⋃ k : ℕ, F ∩ G k) = F := by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨_, hxF, _⟩ ↦ hxF, fun hxF ↦ ?_⟩
      obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
        (lt_of_le_of_lt (not_lt.mp fun hpos ↦ hxF.2 ⟨hxF.1, hpos⟩) hC0))
      refine ⟨k, hxF, fun n hn ↦ ?_⟩
      have hlt := (hk n hn).le
      have hw : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)) = ((2 : ℝ≥0∞) ^ n) ^ s := by
        rw [Real.rpow_mul zero_le_two, Real.rpow_natCast,
          ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]
      have hw0 : ((2 : ℝ≥0∞) ^ n) ^ s ≠ 0 := by positivity
      have hwtop : ((2 : ℝ≥0∞) ^ n) ^ s ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hs0.le (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      rw [hw] at hlt
      calc
        μ (dyadicCoset n x) =
            (μ (dyadicCoset n x) * ((2 : ℝ≥0∞) ^ n) ^ s) * (((2 : ℝ≥0∞) ^ n) ^ s)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hw0 hwtop, mul_one]
        _ ≤ C * (((2 : ℝ≥0∞) ^ n) ^ s)⁻¹ := by gcongr
        _ = C * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ s := by rw [← ENNReal.inv_rpow, ENNReal.inv_pow]
    let a : ℝ≥0∞ := (C * (2 : ℝ≥0∞) ^ s)⁻¹
    have hatop : a ≠ ⊤ := ENNReal.inv_ne_top.mpr (mul_ne_zero hC0.ne' (by positivity))
    have hstep : ∀ k : ℕ, a * μ (F ∩ G k) ≤ μH[s] E := fun k ↦ by
      have hle_meas := le_hausdorffMeasure_restrict_goodSet hs0 hC0 hCtop k (hG_meas k)
        fun _ hx ↦ hx
      calc
        a * μ (F ∩ G k) = (a • μ.restrict (G k)) F := by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (hG_meas k)]
        _ ≤ μH[s] F := hle_meas F
        _ ≤ μH[s] E := measure_mono sdiff_subset
    have htend0 : Tendsto (fun k : ℕ ↦ μ (F ∩ G k)) atTop (𝓝 (μ E)) := by
      have ht := tendsto_measure_iUnion_atTop (μ := μ)
        (fun _ _ hij ↦ inter_subset_inter_right F (hG_mono hij))
      rwa [hFG_union, hμF_eq] at ht
    exact le_of_tendsto' (ENNReal.Tendsto.const_mul htend0 (Or.inr hatop)) hstep
  have h2s0 : ((2 : ℝ≥0∞) ^ s) ≠ 0 := by positivity
  have h2stop : ((2 : ℝ≥0∞) ^ s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top
  have hpow_le : ∀ j : ℕ, (2 : ℝ≥0∞) ^ j * μ E ≤ μH[s] E := fun j ↦ by
    let Cj : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ j * ((2 : ℝ≥0∞) ^ s)⁻¹
    have hCj0 : 0 < Cj := ENNReal.mul_pos (two_inv_pow_pos j).ne' (ENNReal.inv_ne_zero.mpr h2stop)
    have hCjtop : Cj ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))) (ENNReal.inv_ne_top.mpr h2s0)
    have hinv : (Cj * (2 : ℝ≥0∞) ^ s)⁻¹ = (2 : ℝ≥0∞) ^ j := by
      dsimp [Cj]
      rw [mul_assoc, ENNReal.inv_mul_cancel h2s0 h2stop, mul_one, ← ENNReal.inv_pow, inv_inv]
    simpa [hinv] using hbound_all hCj0 hCjtop
  by_contra hfin
  have hμE_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hμE (measure_ne_top μ E)
  let j : ℕ := Nat.floor ((μH[s] E).toReal / (μ E).toReal) + 1
  have hj_gt : (μH[s] E).toReal / (μ E).toReal < (2 : ℝ) ^ j := by
    calc
      (μH[s] E).toReal / (μ E).toReal < (j : ℝ) := by
        dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
      _ < ((2 ^ j : ℕ) : ℝ) := Nat.cast_lt.mpr j.lt_two_pow_self
      _ = (2 : ℝ) ^ j := by push_cast; rfl
  have hleR : (2 : ℝ) ^ j * (μ E).toReal ≤ (μH[s] E).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin (hpow_le j)
  exact not_lt_of_ge hleR ((div_lt_iff₀ hμE_pos).mp hj_gt)

/-- If `0 < s < 1` and `E ⊆ CantorDyadicGroup` carries an atomless finite measure `μ` with
`μ E ≠ 0` and `rieszEnergy s μ ≠ ⊤`, then `ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_rieszEnergy_ne_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {E : Set CantorDyadicGroup} (hμE : μ E ≠ 0) (hI : rieszEnergy s μ ≠ ⊤) :
    ENNReal.ofReal s ≤ dimH E := by
  rcases le_or_gt 1 (dimH E) with h1 | _
  · exact (ENNReal.ofReal_le_one.mpr hs1.le).trans h1
  · change (Real.toNNReal s : ℝ≥0∞) ≤ dimH E
    apply le_dimH_of_hausdorffMeasure_eq_top; rw [Real.coe_toNNReal s hs0.le]
    exact hausdorffMeasure_eq_top_of_rieszEnergy_ne_top hs0 hμE hI

/-- Sharpness at `1 ≤ s`: every nonzero atomless finite measure on `CantorDyadicGroup` has
`rieszEnergy s μ = ⊤` whenever `1 ≤ s`. -/
theorem rieszEnergy_eq_top_of_one_le {s : ℝ} (hs : 1 ≤ s) {μ : Measure CantorDyadicGroup}
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ Set.univ ≠ 0) :
    rieszEnergy s μ = ⊤ := by
  by_contra hI
  have htop := hausdorffMeasure_eq_top_of_rieszEnergy_ne_top (lt_of_lt_of_le zero_lt_one hs) hμ hI
  rcases eq_or_lt_of_le hs with rfl | hgt
  · have hle := hausdorffMeasure_one_univ_le_one; rw [htop] at hle; norm_num at hle
  · have hdim : dimH (Set.univ : Set CantorDyadicGroup) < (Real.toNNReal s : ℝ≥0∞) := by
      rw [dimH_univ]; change (1 : ℝ≥0∞) < ENNReal.ofReal s; rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt)).mpr hgt
    have h0 := hausdorffMeasure_of_dimH_lt hdim
    rw [Real.coe_toNNReal s (zero_le_one.trans hs), htop] at h0; exact ENNReal.top_ne_zero h0

/-! ### 2. Haar Measure Potential and Energy Witnesses -/

/-- For `0 < s < 1`, `rieszPotential s haar x = ENNReal.ofReal (2 - 2 ^ s)⁻¹`. -/
theorem rieszPotential_haar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : CantorDyadicGroup) :
    rieszPotential s haar x = ENNReal.ofReal ((2 - (2 : ℝ) ^ s)⁻¹) := by
  have hsymm : (fun y ↦ ENNReal.ofReal (rieszKernel s (x - y))) =
      fun y ↦ ENNReal.ofReal (rieszKernel s (y + -x)) :=
    funext fun y ↦ by rw [rieszKernel_sub_comm, sub_eq_add_neg]
  rw [rieszPotential_def, hsymm,
    lintegral_add_right_eq_self (fun z ↦ ENNReal.ofReal (rieszKernel s z)) (-x),
    lintegral_rieszKernel_haar hs0 hs1]

/-- For `0 < s < 1`, `rieszEnergy s haar = ENNReal.ofReal (2 - 2 ^ s)⁻¹`. -/
theorem rieszEnergy_haar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rieszEnergy s haar = ENNReal.ofReal ((2 - (2 : ℝ) ^ s)⁻¹) := by
  simp_rw [rieszEnergy_def, rieszPotential_haar hs0 hs1]; simp

/-- For `0 < s < 1`, `rieszEnergy s haar` is finite (`≠ ⊤`). -/
theorem rieszEnergy_haar_ne_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rieszEnergy s haar ≠ ⊤ := by rw [rieszEnergy_haar hs0 hs1]; exact ENNReal.ofReal_ne_top

end Papers.arxiv_2509_12054
