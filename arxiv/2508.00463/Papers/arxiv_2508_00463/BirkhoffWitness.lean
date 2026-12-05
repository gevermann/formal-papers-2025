module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2508_00463.SlowConvergence

/-!
# Automatic Essential Freeness in Dimension One, Birkhoff Averages, and Circle Witnesses

This module proves automatic essential freeness of ergodic atomless probability-preserving
$\mathbb{Z}$-actions on countably separated spaces (`essentialFree_of_ergodic_finOne`), deduces
slow convergence almost everywhere for classical one-dimensional Birkhoff averages along
$\mathbb{Z}$-actions without any freeness hypothesis (`exists_slowConvergence_birkhoffAverage`,
`aa25arx.tex:33–36`), instantiates the $\mathbb{Z}^1$-cubic, non-free $\mathbb{Z}^2$-cubic, and
$\mathbb{Z}$-Birkhoff slow-convergence theorems on `AddCircle (1 : ℝ)` under irrational rotation by
$\sqrt{2}$, and refutes the un-repaired $n = 2$ Rokhlin cube tower claim (`Лемма 2`,
`aa25arx.tex:57–58`) without essential freeness.

## Main declarations

- `Papers.«arxiv-2508.00463».essentialFree_of_ergodic_finOne`: automatic essential freeness for
  ergodic atomless probability-preserving `(Fin 1 → ℤ)`-actions on countably separated spaces.
- `Papers.«arxiv-2508.00463».exists_slowConvergence_birkhoffAverage`: slow convergence almost
  everywhere for one-dimensional Birkhoff averages (`aa25arx.tex:33–36`).
- `Papers.«arxiv-2508.00463».exists_slowConvergence_addCircle_witness`: non-vacuity witness on
  `AddCircle (1 : ℝ)` under irrational rotation by $\sqrt{2}$ for `n = 1` cubic averages.
- `Papers.«arxiv-2508.00463».exists_slowConvergence_addCircle_finTwo_witness`: non-free `n = 2`
  ergodic witness on `AddCircle (1 : ℝ)` for `exists_slowConvergence_cubicErgodicAverage`.
- `Papers.«arxiv-2508.00463».not_exists_rokhlin_cube_tower_addCircle_finTwo`: counterexample
  refuting `Лемма 2` (`aa25arx.tex:57–58`) for `n = 2` without essential freeness.
- `Papers.«arxiv-2508.00463».exists_slowConvergence_birkhoff_addCircle_witness`: non-vacuity
  witness on `AddCircle (1 : ℝ)` under irrational rotation by $\sqrt{2}$ for Birkhoff averages.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2508_00463

public section

private lemma vadd_ae_eq_set_of_ae_eq_set {G X : Type*} [AddGroup G] [AddAction G X]
    [MeasurableSpace X] {μ : Measure X} [VAddInvariantMeasure G X μ]
    (g : G) {s t : Set X} (hst : s =ᵐ[μ] t) : (g +ᵥ s : Set X) =ᵐ[μ] (g +ᵥ t : Set X) := by
  rw [ae_eq_set] at hst ⊢
  have h1 : (g +ᵥ s : Set X) \ (g +ᵥ t : Set X) = g +ᵥ (s \ t) := by
    ext x
    simp only [Set.mem_sdiff, mem_vadd_set_iff_neg_vadd_mem]
  have h2 : (g +ᵥ t : Set X) \ (g +ᵥ s : Set X) = g +ᵥ (t \ s) := by
    ext x
    simp only [Set.mem_sdiff, mem_vadd_set_iff_neg_vadd_mem]
  rw [h1, h2, measure_vadd, measure_vadd]
  exact hst

/-- For `n = 1`, any ergodic measure-preserving `(Fin 1 → ℤ)`-action on an atomless,
countably separated probability space is automatically essentially free. -/
theorem essentialFree_of_ergodic_finOne {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin 1 → ℤ) X]
    [MeasurableConstVAdd (Fin 1 → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin 1 → ℤ) X μ] (z : Fin 1 → ℤ) (hz : z ≠ 0) :
    μ {x : X | z +ᵥ x = x} = 0 := by
  let S : Set X := {x : X | z +ᵥ x = x}
  obtain ⟨C, hCc, hCm, hCsep⟩ :=
    MeasurableSpace.CountablySeparated.countably_separated (α := X)
  have hSc_eq : Sᶜ =
      ⋃ s ∈ C, (s ∩ (fun x ↦ z +ᵥ x) ⁻¹' sᶜ) ∪ ((fun x ↦ z +ᵥ x) ⁻¹' s ∩ sᶜ) := by
    ext x
    simp only [S, mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop, mem_union, mem_inter_iff,
      mem_preimage]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      refine hne (hCsep (z +ᵥ x) (mem_univ _) x (mem_univ _) fun s hs ↦ ?_)
      obtain ⟨h1, h2⟩ := hall s hs
      exact ⟨h2, h1⟩
    · rintro ⟨s, _, ⟨hx, hzx⟩ | ⟨hzx, hx⟩⟩ heq
      · rw [← heq] at hx; exact hzx hx
      · rw [heq] at hzx; exact hx hzx
  have hScm : MeasurableSet Sᶜ := by
    rw [hSc_eq]
    refine MeasurableSet.biUnion hCc fun s hs ↦ ?_
    have hsm := hCm s hs
    exact (hsm.inter ((measurable_const_vadd z) hsm.compl)).union
      (((measurable_const_vadd z) hsm).inter hsm.compl)
  have hSm : MeasurableSet S := hScm.of_compl
  have hSinv : ∀ w : Fin 1 → ℤ, (fun x ↦ w +ᵥ x) ⁻¹' S = S := by
    intro w
    ext x
    simp only [S, mem_preimage, mem_ofPred_eq]
    have hcomm : z +ᵥ (w +ᵥ x) = w +ᵥ (z +ᵥ x) := by
      rw [← add_vadd, add_comm z w, add_vadd]
    rw [hcomm]
    exact ⟨fun h ↦ vadd_left_cancel w h, fun h ↦ congrArg (w +ᵥ ·) h⟩
  have hergS : EventuallyEmptyOrUniv S (ae μ) :=
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hSm fun (w : Fin 1 → ℤ) ↦
      Filter.Eventually.of_forall fun x ↦ by
        change (w +ᵥ x) ∈ S ↔ x ∈ S
        rw [← mem_preimage, hSinv w]
  rcases Filter.eventuallyEmptyOrUniv_iff'.mp hergS with hS0 | hSc0
  · exact MeasureTheory.ae_eq_empty.mp hS0
  · exfalso
    have hSc_meas0 : μ Sᶜ = 0 := MeasureTheory.ae_eq_univ.mp hSc0
    have hz0 : z 0 ≠ 0 := fun h ↦ hz (funext fun i ↦ by fin_cases i; exact h)
    let m : ℕ := (z 0).natAbs
    have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr hz0
    let e : Fin 1 → ℤ := fun _ ↦ 1
    have hz_eq : z = (z 0) • e := funext fun i ↦ by fin_cases i; simp [e]
    have hfix_m : ∀ x ∈ S, ((m : ℤ) • e) +ᵥ x = x := by
      intro x hx
      have hzx : ((z 0) • e) +ᵥ x = x := hz_eq ▸ hx
      rcases Int.natAbs_eq (z 0) with hpos | hneg
      · dsimp [m]; rwa [← hpos]
      · have h1 : (((z 0).natAbs : ℤ) • e) +ᵥ ((-(z 0).natAbs : ℤ) • e +ᵥ x) = x := by
          rw [← add_vadd, ← add_smul, add_neg_cancel, zero_smul, zero_vadd]
        have h2 : (-(z 0).natAbs : ℤ) • e +ᵥ x = x := by rwa [← hneg]
        rwa [h2] at h1
    have hε_pos : (0 : ℝ≥0∞) < ((2 * m : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    obtain ⟨A, hAm, _, hApos, hAle⟩ := IsAtomless.exists_subset_measure_pos_le
      (μ := μ) MeasurableSet.univ (by simp) (measure_lt_top μ univ) hε_pos
    let A' : Set X := A ∩ S
    have hA'm : MeasurableSet A' := hAm.inter hSm
    have hA'eq : μ A' = μ A := measure_inter_conull hSc_meas0
    have hA'pos : 0 < μ A' := hA'eq ▸ hApos
    have hA'le : μ A' ≤ ((2 * m : ℕ) : ℝ≥0∞)⁻¹ := hA'eq ▸ hAle
    let B : Set X := ⋃ j ∈ Finset.range m, ((j : ℤ) • e) +ᵥ A'
    have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun j _ ↦
      (measurableEmbedding_const_vadd ((j : ℤ) • e)).measurableSet_image.mpr hA'm
    have heB_sub : (e +ᵥ B : Set X) ⊆ B := by
      rintro y ⟨x, hxB, rfl⟩
      simp only [B, mem_iUnion, Finset.mem_range, exists_prop] at hxB ⊢
      rcases hxB with ⟨j, hjm, a, haA', rfl⟩
      have hshift : e +ᵥ (((j : ℤ) • e) +ᵥ a) = (((j + 1 : ℕ) : ℤ) • e) +ᵥ a := by
        rw [← add_vadd]; congr 1
        ext i; fin_cases i; simp [e]; omega
      rw [hshift]
      rcases Nat.lt_or_eq_of_le (Nat.add_one_le_iff.mpr hjm) with hlt | heq
      · exact ⟨j + 1, hlt, a, haA', rfl⟩
      · refine ⟨0, hm_pos, a, haA', ?_⟩
        dsimp only
        rw [heq, hfix_m a haA'.2, Nat.cast_zero, zero_smul, zero_vadd]
    have heBm : MeasurableSet (e +ᵥ B : Set X) :=
      (measurableEmbedding_const_vadd e).measurableSet_image.mpr hBm
    have heB_ae : (e +ᵥ B : Set X) =ᵐ[μ] B := by
      rw [ae_eq_set]
      refine ⟨by simp [Set.sdiff_eq_empty.mpr heB_sub], ?_⟩
      rw [measure_sdiff heB_sub heBm.nullMeasurableSet (measure_ne_top μ _),
        measure_vadd, tsub_self]
    have hnegeB_ae : ((-e) +ᵥ B : Set X) =ᵐ[μ] B := by
      have h1 := (vadd_ae_eq_set_of_ae_eq_set (-e) heB_ae).symm
      have h2 : (-e) +ᵥ (e +ᵥ B : Set X) = B := by
        ext x; simp
      rwa [h2] at h1
    have hnat_ae : ∀ k : ℕ, ((k : ℤ) • e +ᵥ B : Set X) =ᵐ[μ] B := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (((k + 1 : ℕ) : ℤ) • e +ᵥ B : Set X) = e +ᵥ ((k : ℤ) • e +ᵥ B : Set X) := by
          rw [← add_vadd]; congr 1
          ext i; fin_cases i; simp [e]; omega
        rw [hstep]
        exact (vadd_ae_eq_set_of_ae_eq_set e ih).trans heB_ae
    have hneg_nat_ae : ∀ k : ℕ, (((-(k : ℤ)) • e) +ᵥ B : Set X) =ᵐ[μ] B := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (((-(k + 1 : ℕ) : ℤ) • e) +ᵥ B : Set X) =
            (-e) +ᵥ (((-(k : ℤ)) • e) +ᵥ B : Set X) := by
          rw [← add_vadd]; congr 1
          ext i; fin_cases i; simp [e]
        rw [hstep]
        exact (vadd_ae_eq_set_of_ae_eq_set (-e) ih).trans hnegeB_ae
    have hBinv : ∀ w : Fin 1 → ℤ, (fun x ↦ w +ᵥ x) ⁻¹' B =ᵐ[μ] B := by
      intro w
      have hpre : (fun x ↦ w +ᵥ x) ⁻¹' B = ((-w) +ᵥ B : Set X) := by
        ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
      rw [hpre]
      have hnw : -w = (-w 0) • e := funext fun i ↦ by fin_cases i; simp [e]
      rw [hnw]
      rcases Int.eq_nat_or_neg (-w 0) with ⟨k, hk | hk⟩
      · rw [hk]; exact hnat_ae k
      · rw [hk]; exact hneg_nat_ae k
    have hergB : EventuallyEmptyOrUniv B (ae μ) :=
      ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hBm hBinv
    have hA'subB : A' ⊆ B := by
      intro a ha
      simp only [B, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨0, hm_pos, a, ha, by simp⟩
    have hBpos : 0 < μ B := hA'pos.trans_le (measure_mono hA'subB)
    have hB1 : μ B = 1 := by
      rcases Filter.eventuallyEmptyOrUniv_iff'.mp hergB with hB0 | hBc0
      · exact absurd (MeasureTheory.ae_eq_empty.mp hB0) hBpos.ne'
      · have hBc_meas0 : μ Bᶜ = 0 := MeasureTheory.ae_eq_univ.mp hBc0
        have h1 := measure_sdiff_add_inter (μ := μ) univ hBm
        rw [univ_inter, measure_univ, ← Set.compl_eq_univ_sdiff, hBc_meas0, zero_add] at h1
        exact h1
    have hBle : μ B ≤ (2 : ℝ≥0∞)⁻¹ := by
      calc μ B
        _ ≤ ∑ j ∈ Finset.range m, μ (((j : ℤ) • e) +ᵥ A') := measure_biUnion_finset_le _ _
        _ = ∑ _ ∈ Finset.range m, μ A' :=
            Finset.sum_congr rfl fun j _ ↦ measure_vadd (μ := μ) ((j : ℤ) • e) A'
        _ = (m : ℝ≥0∞) * μ A' := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (m : ℝ≥0∞) * ((2 * m : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_left hA'le (by positivity)
        _ = (2 : ℝ≥0∞)⁻¹ := by
            have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
            rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num))
              (Or.inl (by norm_num)), ← mul_assoc, mul_comm (m : ℝ≥0∞) 2⁻¹, mul_assoc,
              ENNReal.mul_inv_cancel hm_ne0 hm_top, mul_one]
    rw [hB1] at hBle
    exact not_lt_of_ge hBle (ENNReal.inv_lt_one.mpr (by norm_num))

/-- **One-dimensional Birkhoff / Krengel slow convergence theorem (`aa25arx.tex:33–36`)**:
for any ergodic measure-preserving $\mathbb{Z}$-action on a countably separated, atomless
probability space $(X, \mu)$, any summable sequence $a_k > 0$, any nonnegative
$f_0 \in L^1(X, \mu)$, any $\varepsilon > 0$, and any sequence $M_k$, there exist $N_k > M_k$ and
nonnegative $f \in L^1(X, \mu)$ with $\int_X |f_0 - f| \, d\mu < \varepsilon$ such that
$$\mu\left(\left\{x \in X : a_k < \left|\frac{1}{N_k} \sum_{i=1}^{N_k} f(i +ᵥ x) -
\int_X f \, d\mu\right|\right\}\right) \to 1 \quad (k \to \infty),$$
without requiring any freeness assumption. -/
theorem exists_slowConvergence_birkhoffAverage {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction ℤ X] [MeasurableVAdd₂ ℤ X]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd ℤ X μ]
    {f₀ : X → ℝ} (hf₀ : Integrable f₀ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ → ℕ) :
    ∃ (N : ℕ → ℕ) (f : X → ℝ),
      (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x, |f₀ x - f x| ∂μ < ε ∧
      Tendsto (fun k : ℕ ↦
        μ {x : X | a k < |(N k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (N k), f (i +ᵥ x) -
          ∫ y, f y ∂μ|}) atTop (𝓝 1) := by
  let instA : AddAction (Fin 1 → ℤ) X :=
    { vadd := fun z x ↦ (z 0) +ᵥ x
      zero_vadd := fun x ↦ zero_vadd ℤ x
      add_vadd := fun z₁ z₂ x ↦ add_vadd (z₁ 0) (z₂ 0) x }
  have hmap : Measurable (fun p : (Fin 1 → ℤ) × X ↦ (p.1 0, p.2)) :=
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk measurable_snd
  have instMV : @MeasurableVAdd₂ (Fin 1 → ℤ) X instA.toVAdd _ _ :=
    { measurable_vadd := (measurable_vadd (M := ℤ) (α := X)).comp hmap }
  have instErg : @ErgodicVAdd (Fin 1 → ℤ) X instA.toVAdd _ μ :=
    { measure_preimage_vadd := fun z s _ ↦ measure_preimage_vadd (μ := μ) (z 0) s
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦
        ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hs fun k : ℤ ↦
          hinv (fun _ ↦ k) }
  obtain ⟨N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩ :=
    @exists_slowConvergence_cubicErgodicAverage 1 le_rfl X _ _ instA instMV μ _ _ instErg
      f₀ hf₀ hf₀_nonneg a ha_pos ha_sum ε hε M
  simp_rw [cubicErgodicAverage_one_eq] at ht
  exact ⟨N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩

private theorem exists_addCircle_irrational_action_int :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction ℤ (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ ℤ (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd ℤ (AddCircle (1 : ℝ)) μ),
      ∀ (k : ℤ) (x : AddCircle (1 : ℝ)),
        @VAdd.vadd _ _ A.toVAdd k x = k • (Real.sqrt 2 : AddCircle (1 : ℝ)) + x := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [μ]
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  let α : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
  have hord : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff]
    rintro ⟨m, hm, hzero⟩
    have hm_eq : m • α = 0 := by
      simpa [IsPeriodicPt, IsFixedPt] using hzero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hm_eq
    rcases AddSubgroup.mem_zmultiples_iff.mp hm_eq with ⟨k, hk⟩
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    exact hirr ⟨(k : ℚ) / (m : ℚ), by
      push_cast
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm']
      linarith⟩
  let instA : AddAction ℤ (AddCircle (1 : ℝ)) :=
    { vadd := fun k x ↦ k • α + x
      zero_vadd := fun x ↦ by
        change (0 : ℤ) • α + x = x
        rw [zero_zsmul, zero_add]
      add_vadd := fun k₁ k₂ x ↦ by
        change (k₁ + k₂) • α + x = k₁ • α + (k₂ • α + x)
        rw [add_zsmul, add_assoc] }
  have instMV : @MeasurableVAdd₂ ℤ (AddCircle (1 : ℝ)) instA.toVAdd _ _ :=
    { measurable_vadd := by
        intro s hs
        have hpre : Function.uncurry (@VAdd.vadd ℤ (AddCircle (1 : ℝ)) instA.toVAdd) ⁻¹' s =
            ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ ((fun x : AddCircle (1 : ℝ) ↦ k • α + x) ⁻¹' s) := by
          ext ⟨k, x⟩
          simp only [mem_preimage, Function.uncurry, mem_iUnion, mem_prod, mem_singleton_iff]
          exact ⟨fun h ↦ ⟨k, rfl, h⟩, fun ⟨_, hi, h⟩ ↦ hi ▸ h⟩
        exact hpre ▸ MeasurableSet.iUnion fun k : ℤ ↦
          (measurableSet_singleton k).prod ((measurable_const_add (k • α)) hs) }
  have hmp : ∀ k : ℤ,
      MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ @VAdd.vadd _ _ instA.toVAdd k x) μ μ :=
    fun k ↦ measurePreserving_add_left μ (k • α)
  have instErg : @ErgodicVAdd ℤ (AddCircle (1 : ℝ)) instA.toVAdd _ μ :=
    { measure_preimage_vadd := fun k _ hs ↦ (hmp k).measure_preimage hs.nullMeasurableSet
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦ by
        have herg1 : Ergodic (α + ·) μ := by
          rw [← hvol_eq]
          exact AddCircle.ergodic_add_left.mpr hord
        have h1 : (fun x : AddCircle (1 : ℝ) ↦ α + x) ⁻¹' s ≤ᵐ[μ] s :=
          (hinv 1).mono fun x hx ↦ by
            change (1 : ℤ) • α + x ∈ s ↔ x ∈ s at hx
            rw [one_zsmul] at hx
            exact hx.mp
        exact Filter.eventuallyEmptyOrUniv_iff'.mpr
          (herg1.ae_empty_or_univ_of_preimage_ae_le hs.nullMeasurableSet h1) }
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hatom : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr ⟨fun x ↦ by
    by_contra hx0
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hx0)
    have hdisj :
        Pairwise (Disjoint on fun k : ℕ ↦ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ)))) := by
      intro k₁ k₂ hne
      change Disjoint ({(k₁ : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) _
      rw [Set.disjoint_singleton]
      intro heq
      have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) • α = 0 := by
        rw [sub_zsmul]
        exact add_neg_eq_zero.mpr (add_right_cancel heq)
      have hfin : IsOfFinAddOrder α := ⟨((k₁ : ℤ) - (k₂ : ℤ)).natAbs,
        Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Int.ofNat_inj.mp h)), by
          have hzabs : ((k₁ : ℤ) - (k₂ : ℤ)).natAbs • α = 0 := by
            rcases Int.natAbs_eq ((k₁ : ℤ) - (k₂ : ℤ)) with hp | hn'
            · have h1 : (((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α = 0 := by rw [← hp]; exact hsub
              simpa [natCast_zsmul] using h1
            · have h1 : -((((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α) = 0 := by
                rw [← neg_zsmul, ← hn']; exact hsub
              have h2 : (((k₁ : ℤ) - (k₂ : ℤ)).natAbs : ℤ) • α = 0 := neg_eq_zero.mp h1
              simpa [natCast_zsmul] using h2
          simpa [IsPeriodicPt, IsFixedPt] using hzabs⟩
      exact (addOrderOf_eq_zero_iff.mp hord) hfin
    have hsum : (M : ℝ≥0∞) * μ {x} ≤ 1 := by
      calc (M : ℝ≥0∞) * μ {x}
        _ = ∑ k ∈ Finset.range M, μ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) := by
            have heq : ∀ k : ℕ, μ ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ))) = μ {x} :=
              fun k ↦ by
                have h1 := (measurePreserving_add_left μ ((k : ℤ) • α)).measure_preimage
                  (measurableSet_singleton ((k : ℤ) • α + x)).nullMeasurableSet
                have hpre : ((fun y : AddCircle (1 : ℝ) ↦ (k : ℤ) • α + y) ⁻¹'
                    {(k : ℤ) • α + x}) = {x} := by
                  ext y; simp
                rw [hpre] at h1
                exact h1.symm
            simp_rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = μ (⋃ k ∈ Finset.range M, ({(k : ℤ) • α + x} : Set (AddCircle (1 : ℝ)))) :=
            (measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj hne)
              (fun _ _ ↦ measurableSet_singleton _)).symm
        _ ≤ 1 := prob_le_one
    have hgt1 : (1 : ℝ≥0∞) < (M : ℝ≥0∞) * μ {x} := by
      rw [← ENNReal.inv_mul_cancel hx0 (measure_ne_top μ {x})]
      exact ENNReal.mul_lt_mul_left hx0 (measure_ne_top μ {x}) hM
    exact not_lt_of_ge hsum hgt1⟩
  exact ⟨μ, hprob, hatom, instA, instMV, instErg, fun _ _ ↦ rfl⟩

private theorem exists_addCircle_irrational_action_finTwo :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd (Fin 2 → ℤ) (AddCircle (1 : ℝ)) μ),
      ∀ (z : Fin 2 → ℤ) (x : AddCircle (1 : ℝ)),
        @VAdd.vadd _ _ A.toVAdd z x = (z 0 : ℤ) • (Real.sqrt 2 : AddCircle (1 : ℝ)) + x := by
  obtain ⟨μ, hprob, hatom, Aℤ, instMVℤ, instErgℤ, hAℤ⟩ := exists_addCircle_irrational_action_int
  let A : AddAction (Fin 2 → ℤ) (AddCircle (1 : ℝ)) :=
    { vadd := fun z x ↦ @VAdd.vadd _ _ Aℤ.toVAdd (z 0) x
      zero_vadd := fun x ↦ @zero_vadd ℤ _ _ Aℤ x
      add_vadd := fun z₁ z₂ x ↦
        @add_vadd ℤ _ _ Aℤ.toAddSemigroupAction (z₁ 0) (z₂ 0) x }
  have hmap : Measurable (fun p : (Fin 2 → ℤ) × AddCircle (1 : ℝ) ↦ (p.1 0, p.2)) :=
    ((measurable_pi_apply (0 : Fin 2)).comp measurable_fst).prodMk measurable_snd
  have instMV : @MeasurableVAdd₂ (Fin 2 → ℤ) (AddCircle (1 : ℝ)) A.toVAdd _ _ :=
    { measurable_vadd :=
        (@measurable_vadd ℤ (AddCircle (1 : ℝ)) Aℤ.toVAdd _ _ instMVℤ).comp hmap }
  have instErg : @ErgodicVAdd (Fin 2 → ℤ) (AddCircle (1 : ℝ)) A.toVAdd _ μ :=
    { measure_preimage_vadd := fun z _ hs ↦
        instErgℤ.toVAddInvariantMeasure.measure_preimage_vadd (z 0) hs
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦
        @ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq ℤ _ Aℤ.toVAdd _ μ instErgℤ s hs
          fun k : ℤ ↦ hinv (fun i ↦ if i = 0 then k else 0) }
  exact ⟨μ, hprob, hatom, A, instMV, instErg, fun z x ↦ hAℤ (z 0) x⟩

private lemma half_pow_succ_pos (k : ℕ) : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (add_left_injective 1)

/-- Non-vacuity witness for `exists_slowConvergence_cubicErgodicAverage` (`n = 1`) on
`AddCircle (1 : ℝ)` equipped with its normalized Haar probability measure under irrational
rotation by `√2`. -/
theorem exists_slowConvergence_addCircle_witness :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction (Fin 1 → ℤ) (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ (Fin 1 → ℤ) (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)) μ),
      ∃ (f₀ : AddCircle (1 : ℝ) → ℝ) (a : ℕ → ℝ) (ε : ℝ) (M : ℕ → ℕ),
        Integrable f₀ μ ∧ (∀ x, 0 ≤ f₀ x) ∧ (∀ k, 0 < a k) ∧ Summable a ∧ 0 < ε ∧
        ∃ (N : ℕ → ℕ) (f : AddCircle (1 : ℝ) → ℝ),
          (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
          ∫ x, |f₀ x - f x| ∂μ < ε ∧
          Tendsto (fun k : ℕ ↦
            μ {x : AddCircle (1 : ℝ) |
              a k < |@cubicErgodicAverage 1 _ A.toVAdd (N k) f x - ∫ y, f y ∂μ|})
            atTop (𝓝 1) := by
  obtain ⟨μ, hprob, hatom, Aℤ, instMVℤ, instErgℤ, _⟩ := exists_addCircle_irrational_action_int
  let A : AddAction (Fin 1 → ℤ) (AddCircle (1 : ℝ)) :=
    { vadd := fun z x ↦ @VAdd.vadd _ _ Aℤ.toVAdd (z 0) x
      zero_vadd := fun x ↦ @zero_vadd ℤ _ _ Aℤ x
      add_vadd := fun z₁ z₂ x ↦
        @add_vadd ℤ _ _ Aℤ.toAddSemigroupAction (z₁ 0) (z₂ 0) x }
  have hmap : Measurable (fun p : (Fin 1 → ℤ) × AddCircle (1 : ℝ) ↦ (p.1 0, p.2)) :=
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk measurable_snd
  have instMV : @MeasurableVAdd₂ (Fin 1 → ℤ) (AddCircle (1 : ℝ)) A.toVAdd _ _ :=
    { measurable_vadd :=
        (@measurable_vadd ℤ (AddCircle (1 : ℝ)) Aℤ.toVAdd _ _ instMVℤ).comp hmap }
  have instErg : @ErgodicVAdd (Fin 1 → ℤ) (AddCircle (1 : ℝ)) A.toVAdd _ μ :=
    { measure_preimage_vadd := fun z _ hs ↦
        instErgℤ.toVAddInvariantMeasure.measure_preimage_vadd (z 0) hs
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hs hinv ↦
        @ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq ℤ _ Aℤ.toVAdd _ μ instErgℤ s hs
          fun k : ℤ ↦ hinv (fun _ ↦ k) }
  obtain ⟨N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩ :=
    @exists_slowConvergence_cubicErgodicAverage 1 le_rfl (AddCircle (1 : ℝ)) _ _ A instMV μ
      hprob hatom instErg (fun _ ↦ 1) (integrable_const 1) (fun _ ↦ zero_le_one)
      (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) half_pow_succ_pos summable_half_pow_succ
      1 zero_lt_one (fun k ↦ k)
  exact ⟨μ, hprob, hatom, A, instMV, instErg,
    fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ (k + 1), 1, fun k ↦ k,
    integrable_const 1, fun _ ↦ zero_le_one, half_pow_succ_pos, summable_half_pow_succ,
    zero_lt_one, N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩

/-- Non-free `n = 2` witness for `exists_slowConvergence_cubicErgodicAverage` on
`AddCircle (1 : ℝ)` equipped with its normalized Haar probability measure under the ergodic
`(Fin 2 → ℤ)`-action `z +ᵥ x = (z 0) • (√2 : AddCircle 1) + x`. -/
theorem exists_slowConvergence_addCircle_finTwo_witness :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd (Fin 2 → ℤ) (AddCircle (1 : ℝ)) μ),
      (¬ ∀ z : Fin 2 → ℤ, z ≠ 0 →
        μ {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ A.toVAdd z x = x} = 0) ∧
      ∃ (f₀ : AddCircle (1 : ℝ) → ℝ) (a : ℕ → ℝ) (ε : ℝ) (M : ℕ → ℕ),
        Integrable f₀ μ ∧ (∀ x, 0 ≤ f₀ x) ∧ (∀ k, 0 < a k) ∧ Summable a ∧ 0 < ε ∧
        ∃ (N : ℕ → ℕ) (f : AddCircle (1 : ℝ) → ℝ),
          (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
          ∫ x, |f₀ x - f x| ∂μ < ε ∧
          Tendsto (fun k : ℕ ↦
            μ {x : AddCircle (1 : ℝ) |
              a k < |@cubicErgodicAverage 2 _ A.toVAdd (N k) f x - ∫ y, f y ∂μ|})
            atTop (𝓝 1) := by
  obtain ⟨μ, hprob, hatom, A, instMV, instErg, hA⟩ := exists_addCircle_irrational_action_finTwo
  have hnotfree : ¬ ∀ z : Fin 2 → ℤ, z ≠ 0 →
      μ {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ A.toVAdd z x = x} = 0 := by
    intro hfree
    let z : Fin 2 → ℤ := ![0, 1]
    have hz : z ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp [z] at h1
    have hfix : {x : AddCircle (1 : ℝ) | @VAdd.vadd _ _ A.toVAdd z x = x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hA z x]
      change (0 : ℤ) • (Real.sqrt 2 : AddCircle (1 : ℝ)) + x = x
      rw [zero_zsmul, zero_add]
    have hmeas := hfree z hz
    rw [hfix, measure_univ] at hmeas
    exact one_ne_zero hmeas
  obtain ⟨N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩ :=
    @exists_slowConvergence_cubicErgodicAverage 2 (by decide) (AddCircle (1 : ℝ)) _ _ A instMV μ
      hprob hatom instErg (fun _ ↦ 1) (integrable_const 1) (fun _ ↦ zero_le_one)
      (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) half_pow_succ_pos summable_half_pow_succ
      1 zero_lt_one (fun k ↦ k)
  exact ⟨μ, hprob, hatom, A, instMV, instErg, hnotfree,
    fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ (k + 1), 1, fun k ↦ k,
    integrable_const 1, fun _ ↦ zero_le_one, half_pow_succ_pos, summable_half_pow_succ,
    zero_lt_one, N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩

/-- Counterexample refuting un-repaired `Лемма 2` (`aa25arx.tex:57–58`) for `n = 2` without
essential freeness: on `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` with the ergodic atomless
`(Fin 2 → ℤ)`-action `z +ᵥ x = (z 0) • (√2 : AddCircle 1) + x`, no measurable base `B` can
form a pairwise disjoint `cubicSet 2 2`-tower of measure `1 / 2`. -/
theorem not_exists_rokhlin_cube_tower_addCircle_finTwo :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ (Fin 2 → ℤ) (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd (Fin 2 → ℤ) (AddCircle (1 : ℝ)) μ),
      ¬ ∃ B : Set (AddCircle (1 : ℝ)), MeasurableSet B ∧
        Pairwise (Disjoint on fun w : cubicSet 2 2 ↦ @VAdd.vadd _ _ A.toVAdd w.1 '' B) ∧
        μ (⋃ w ∈ cubicSet 2 2, @VAdd.vadd _ _ A.toVAdd w '' B) = ENNReal.ofReal (1 / 2) := by
  obtain ⟨μ, hprob, hatom, A, instMV, instErg, hA⟩ := exists_addCircle_irrational_action_finTwo
  refine ⟨μ, hprob, hatom, A, instMV, instErg, ?_⟩
  rintro ⟨B, _, hdisj, hmeas⟩
  let w₁ : Fin 2 → ℤ := ![1, 1]
  let w₂ : Fin 2 → ℤ := ![1, 2]
  have hw₁ : w₁ ∈ cubicSet 2 2 := (mem_cubicSet_iff 2 2 w₁).mpr fun i ↦ by
    fin_cases i <;> decide
  have hw₂ : w₂ ∈ cubicSet 2 2 := (mem_cubicSet_iff 2 2 w₂).mpr fun i ↦ by
    fin_cases i <;> decide
  have hne : (⟨w₁, hw₁⟩ : cubicSet 2 2) ≠ ⟨w₂, hw₂⟩ := by
    intro h
    have h1 := congrFun (congrArg Subtype.val h) 1
    simp [w₁, w₂] at h1
  have heq_set : (@VAdd.vadd _ _ A.toVAdd w₁ '' B) = (@VAdd.vadd _ _ A.toVAdd w₂ '' B) := by
    ext y
    simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [hA w₁ x, hA w₂ x]; rfl
    · rw [hA w₂ x, hA w₁ x]; rfl
  have hdisj_self : Disjoint (@VAdd.vadd _ _ A.toVAdd w₁ '' B)
      (@VAdd.vadd _ _ A.toVAdd w₁ '' B) := by
    have h := hdisj hne
    change Disjoint (@VAdd.vadd _ _ A.toVAdd w₁ '' B) (@VAdd.vadd _ _ A.toVAdd w₂ '' B) at h
    rwa [← heq_set] at h
  have hB_empty : B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : @VAdd.vadd _ _ A.toVAdd w₁ x ∈ (⊥ : Set (AddCircle (1 : ℝ))) := by
      rw [← disjoint_self.mp hdisj_self]
      exact ⟨x, hx, rfl⟩
    exact hmem
  have hunion_empty : (⋃ w ∈ cubicSet 2 2, @VAdd.vadd _ _ A.toVAdd w '' B) = ∅ := by
    subst hB_empty
    simp only [Set.image_empty, Set.iUnion_empty]
  rw [hunion_empty, measure_empty] at hmeas
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne hmeas

/-- Non-vacuity witness for `exists_slowConvergence_birkhoffAverage` on `AddCircle (1 : ℝ)`
equipped with its normalized Haar probability measure under irrational rotation by `√2`. -/
theorem exists_slowConvergence_birkhoff_addCircle_witness :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (_ : IsProbabilityMeasure μ) (_ : IsAtomless μ)
      (A : AddAction ℤ (AddCircle (1 : ℝ)))
      (_ : MeasurableVAdd₂ ℤ (AddCircle (1 : ℝ)))
      (_ : ErgodicVAdd ℤ (AddCircle (1 : ℝ)) μ),
      ∃ (f₀ : AddCircle (1 : ℝ) → ℝ) (a : ℕ → ℝ) (ε : ℝ) (M : ℕ → ℕ),
        Integrable f₀ μ ∧ (∀ x, 0 ≤ f₀ x) ∧ (∀ k, 0 < a k) ∧ Summable a ∧ 0 < ε ∧
        ∃ (N : ℕ → ℕ) (f : AddCircle (1 : ℝ) → ℝ),
          (∀ k, M k < N k) ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
          ∫ x, |f₀ x - f x| ∂μ < ε ∧
          Tendsto (fun k : ℕ ↦
            μ {x : AddCircle (1 : ℝ) |
              a k < |(N k : ℝ)⁻¹ *
                ∑ i ∈ Finset.Icc (1 : ℤ) (N k),
                  f (@VAdd.vadd _ _ A.toVAdd i x) - ∫ y, f y ∂μ|})
            atTop (𝓝 1) := by
  obtain ⟨μ, hprob, hatom, A, instMV, instErg, _⟩ := exists_addCircle_irrational_action_int
  obtain ⟨N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩ :=
    @exists_slowConvergence_birkhoffAverage (AddCircle (1 : ℝ)) _ _ A instMV μ
      hprob hatom instErg (fun _ ↦ 1) (integrable_const 1) (fun _ ↦ zero_le_one)
      (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) half_pow_succ_pos summable_half_pow_succ
      1 zero_lt_one (fun k ↦ k)
  exact ⟨μ, hprob, hatom, A, instMV, instErg,
    fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ (k + 1), 1, fun k ↦ k,
    integrable_const 1, fun _ ↦ zero_le_one, half_pow_succ_pos, summable_half_pow_succ,
    zero_lt_one, N, f, hN, hf_int, hf_nonneg, hnorm, ht⟩

end

end Papers.arxiv_2508_00463
