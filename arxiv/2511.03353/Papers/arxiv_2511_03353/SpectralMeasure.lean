module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.LatticeSumLargeAlpha
public import Papers.arxiv_2511_03353.MatrixMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Bochner.BochnerTheorem

/-!
# Matrix-Valued Spectral Measure, Spectral Perturbation Size `SM(p)`, and `MainLow`

Formalization of Lemma 2.4 (`lem:spectral_measure`, `GasTFrho`), Lemma 2.5
(`lem:RRORRxIntomegacarre`, `G0Gxrho`), `def:SM`, and Section 3.2 Step 3 (`MainLowMain`) of
`arXiv:2511.03353v1` (`localopt_with_CM_all.tex`):
- Section 2.5: `projDualVoronoi`, `projDualVoronoi_mem`, `sub_projDualVoronoi_mem`,
  `projDualVoronoi_measurable`, `exists_spectralMeasure_of_posSemidef`,
  `integral_norm_sq_relDispMeasure_le_spectralSize`.
- Section 3.1 (`def:SM`): `periodicSpectralMeasure`,
  `autocorrMatrix_eq_signedIntegral_periodicSpectralMeasure`, `spectralSize`,
  `spectralSize_eq_sum_diag`, `spectralSize_nonneg`, `firstShellSize_le_spectralSize`,
  `firstShellSize_eq_zero_of_spectralSize_eq_zero`.
- Section 3.2 Step 3 (`MainLowMain`): `mainLow`, `mainLow_eq_integral_psiDualSum`.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Complex Filter Topology
open scoped InnerProductSpace NNReal ENNReal Matrix ComplexOrder

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev SM2 := MeasureTheory.SignedMeasure R2

/-! ### Part 1: Projection onto `Ω`, Matrix Bochner (Lemma 2.4), `SM(p)`, and Lemma 2.5 -/

section SpectralMeasureAndLemma25

private lemma exists_dualHex_voronoi (ξ : R2) :
    ∃ k : dualHexSubmodule, ξ - (k : R2) ∈ dualVoronoiCell := by
  let S : Set R2 := (dualHexSubmodule : Set R2) ∩ Metric.ball ξ (‖ξ‖ + 1)
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image ((hexSubmodule_inter_ball_finite (2 * ‖ξ‖ + 1)).subset ?_)
      planarRot90.symm.injective.injOn
    rintro _ ⟨k, ⟨hkL, hkB⟩, rfl⟩
    refine ⟨mem_dualHexSubmodule_iff.mp hkL, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, planarRot90.symm.norm_map]
    rw [Metric.mem_ball, dist_eq_norm] at hkB
    linarith [show ‖k‖ ≤ ‖k - ξ‖ + ‖ξ‖ by simpa [sub_add_cancel] using norm_add_le (k - ξ) ξ]
  have h0S : (0 : R2) ∈ S :=
    ⟨dualHexSubmodule.zero_mem, by rw [Metric.mem_ball, dist_zero_left]; linarith⟩
  obtain ⟨k₀, hk₀S, hk₀min⟩ := Set.exists_min_image S (fun k ↦ ‖ξ - k‖) hSfin ⟨0, h0S⟩
  refine ⟨⟨k₀, hk₀S.1⟩, ZLattice.mem_voronoiCell_iff.mpr fun y hy ↦ ?_⟩
  by_cases hB : k₀ + y ∈ Metric.ball ξ (‖ξ‖ + 1)
  · simpa [sub_add_eq_sub_sub] using hk₀min (k₀ + y) ⟨dualHexSubmodule.add_mem hk₀S.1 hy, hB⟩
  · rw [Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev (k₀ + y) ξ] at hB
    have hle0 : ‖ξ - k₀‖ ≤ ‖ξ‖ := by simpa using hk₀min 0 h0S
    change ‖ξ - k₀‖ ≤ ‖ξ - k₀ - y‖; rw [← sub_add_eq_sub_sub]; linarith

private noncomputable def dualHexEnum : ℕ → dualHexSubmodule :=
  Classical.choose (exists_surjective_nat dualHexSubmodule)

private lemma exists_dualHexEnum_voronoi (ξ : R2) :
    ∃ n : ℕ, ξ - (dualHexEnum n : R2) ∈ dualVoronoiCell := by
  obtain ⟨k, hk⟩ := exists_dualHex_voronoi ξ
  obtain ⟨n, rfl⟩ := Classical.choose_spec (exists_surjective_nat dualHexSubmodule) k
  exact ⟨n, hk⟩

private noncomputable def dualHexIdx (ξ : R2) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_dualHexEnum_voronoi ξ)

/-- Borel-measurable projection onto `dualVoronoiCell` modulo `dualHexSubmodule`. -/
noncomputable def projDualVoronoi (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ξ - (dualHexEnum (dualHexIdx ξ) : R2)

theorem projDualVoronoi_mem (ξ : EuclideanSpace ℝ (Fin 2)) :
    projDualVoronoi ξ ∈ dualVoronoiCell :=
  @Nat.find_spec _ (Classical.decPred _) (exists_dualHexEnum_voronoi ξ)

theorem sub_projDualVoronoi_mem (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ - projDualVoronoi ξ ∈ dualHexSubmodule := by
  rw [projDualVoronoi, sub_sub_cancel]; exact (dualHexEnum (dualHexIdx ξ)).2

theorem projDualVoronoi_measurable : Measurable projDualVoronoi := by
  let A : ℕ → Set R2 := fun n ↦ {ξ | ξ - (dualHexEnum n : R2) ∈ dualVoronoiCell}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦
    (ZLattice.isClosed_voronoiCell dualHexSubmodule).measurableSet.preimage
      (measurable_id.sub measurable_const)
  intro U hU
  rw [show projDualVoronoi ⁻¹' U = ⋃ n : ℕ, ((A n \ ⋃ m < n, A m) ∩
      (fun ξ : R2 ↦ ξ - (dualHexEnum n : R2)) ⁻¹' U) by
    ext ξ; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hξ ↦ ⟨dualHexIdx ξ, ⟨projDualVoronoi_mem ξ, by
        simp only [Set.mem_iUnion, not_exists]
        exact fun m hm ↦ @Nat.find_min _ (Classical.decPred _) _ _ hm⟩, hξ⟩, ?_⟩
    rintro ⟨n, ⟨hnA, hnmin⟩, hU'⟩
    have hfind : dualHexIdx ξ = n :=
      le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ _ hnA) (by
        by_contra hlt
        exact hnmin (Set.mem_iUnion₂.mpr ⟨_, not_le.mp hlt, projDualVoronoi_mem ξ⟩))
    simpa [projDualVoronoi, hfind] using hU']
  exact MeasurableSet.iUnion fun n ↦
    ((hA n).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hA m)).inter
      (hU.preimage (measurable_id.sub measurable_const))

private lemma cos_two_pi_inner_projDualVoronoi (x : hexSubmodule) (ξ : R2) :
    Real.cos (2 * Real.pi * ⟪(x : R2), projDualVoronoi ξ⟫_ℝ) =
      Real.cos (2 * Real.pi * ⟪(x : R2), ξ⟫_ℝ) := by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp (sub_projDualVoronoi_mem ξ) (x : R2) x.2
  rw [real_inner_comm, inner_sub_right] at hm
  rw [show ⟪(x : R2), ξ⟫_ℝ = ⟪(x : R2), projDualVoronoi ξ⟫_ℝ + (m : ℝ) by linarith,
    mul_add, show 2 * Real.pi * (m : ℝ) = (m : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma cos_inner_meas_bdd (x : hexSubmodule) :
    Measurable (fun ω : R2 ↦ Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) ∧
      ∃ C, ∀ ω : R2, |Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)| ≤ C :=
  ⟨(Real.continuous_cos.comp
    (continuous_const.mul (continuous_const.inner continuous_id))).measurable,
    1, fun _ ↦ Real.abs_cos_le_one _⟩

private lemma intervalIntegral_finset_sum_real {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun s ↦ ∑ i ∈ I, f i s) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, ∑ i ∈ I, f i s = ∑ i ∈ I, ∫ s in (0 : ℝ)..1, f i s := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t hat ih =>
    have ⟨hint_t, heq_t⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha := hf a (Finset.mem_insert_self a t)
    exact ⟨by simp_rw [Finset.sum_insert hat]; exact ha.add hint_t,
      by simp_rw [Finset.sum_insert hat]; rw [intervalIntegral.integral_add ha hint_t, heq_t]⟩

private lemma intervalIntegral_floor_sub (a b : ℝ) (φ : ℤ → ℝ) :
    ∫ s in (0 : ℝ)..1, φ (⌊a + s⌋ - ⌊b + s⌋) =
      (1 - Int.fract (a - b)) * φ ⌊a - b⌋ + Int.fract (a - b) * φ (⌊a - b⌋ + 1) := by
  let ψ : ℝ → ℝ := fun t ↦ φ ⌊(a - b) + Int.fract t⌋
  have hper : Function.Periodic ψ 1 := fun t ↦ by simp [ψ, Int.fract_add_one]
  rw [show (∫ s in (0 : ℝ)..1, φ (⌊a + s⌋ - ⌊b + s⌋)) = ∫ s in (0 : ℝ)..1, ψ s by
      simp_rw [show ∀ s : ℝ, ⌊a + s⌋ - ⌊b + s⌋ = ⌊(a - b) + Int.fract (b + s)⌋ from fun s ↦ by
        rw [show a + s = ((a - b) + Int.fract (b + s)) + (⌊b + s⌋ : ℝ) by
          linarith [Int.fract_add_floor (b + s)], Int.floor_add_intCast]; ring]
      change (∫ s in (0 : ℝ)..1, ψ (b + s)) = _
      rw [intervalIntegral.integral_comp_add_left ψ b, add_zero]
      simpa using hper.intervalIntegral_add_eq b 0,
    intervalIntegral.integral_congr_ae (show ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        ψ s = φ ⌊(a - b) + s⌋ by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ s ∂volume, s ≠ (1 : ℝ))] with s hs1 hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      simp [ψ, Int.fract_eq_self.mpr ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩])]
  set u := a - b; set c := 1 - Int.fract u
  have hL : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 c → φ ⌊u + s⌋ = φ ⌊u⌋ := by
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ s ∂volume, s ≠ c)] with s hsc hs
    rw [Set.uIoc_of_le (by linarith [Int.fract_lt_one u])] at hs
    rw [show ⌊u + s⌋ = ⌊u⌋ from Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le u, hs.1],
      by linarith [Int.fract_add_floor u, lt_of_le_of_ne hs.2 hsc]⟩]
  have hR : ∀ᵐ s ∂volume, s ∈ Set.uIoc c 1 → φ ⌊u + s⌋ = φ (⌊u⌋ + 1) :=
    Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith [Int.fract_nonneg u])] at hs
      rw [show ⌊u + s⌋ = ⌊u⌋ + 1 from Int.floor_eq_iff.mpr (by
        push_cast; exact ⟨by linarith [Int.fract_add_floor u, hs.1],
          by linarith [Int.lt_floor_add_one u, hs.2]⟩)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hL.mono fun _ h hs ↦ (h hs).symm)))
      (intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hR.mono fun _ h hs ↦ (h hs).symm))),
    intervalIntegral.integral_congr_ae hL, intervalIntegral.integral_congr_ae hR,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  dsimp only [c]; ring

private lemma intervalIntegrable_floor_sub (a b : ℝ) (φ : ℤ → ℝ) :
    IntervalIntegrable (fun s ↦ φ (⌊a + s⌋ - ⌊b + s⌋)) volume 0 1 := by
  have hfl : ∀ c : ℝ, Measurable (fun s : ℝ ↦ ⌊c + s⌋) := fun c ↦
    measurable_to_countable' fun n ↦ by
      rw [show (fun s : ℝ ↦ ⌊c + s⌋) ⁻¹' {n} = Set.Ico ((n : ℝ) - c) ((n : ℝ) + 1 - c) by
        ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
      exact measurableSet_Ico
  let S : Finset ℤ := Finset.Icc (⌊a⌋ - ⌊b⌋ - 2) (⌊a⌋ - ⌊b⌋ + 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound
    ((measurable_of_countable φ).comp ((hfl a).sub (hfl b))).aestronglyMeasurable
    (S.sup' ⟨⌊a⌋ - ⌊b⌋, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ (fun m ↦ |φ m|)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have := Int.floor_le (a + s); have := Int.lt_floor_add_one (a + s)
  have := Int.floor_le (b + s); have := Int.lt_floor_add_one (b + s)
  have := Int.floor_le a; have := Int.lt_floor_add_one a
  have := Int.floor_le b; have := Int.lt_floor_add_one b
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun m ↦ |φ m|) (Finset.mem_Icc.mpr
    ⟨by exact_mod_cast (by linarith [hs.1, hs.2] : (⌊a⌋ - ⌊b⌋ : ℝ) - 2 ≤ (⌊a + s⌋ - ⌊b + s⌋ : ℝ)),
     by exact_mod_cast (by linarith [hs.1, hs.2] : (⌊a + s⌋ - ⌊b + s⌋ : ℝ) ≤ (⌊a⌋ - ⌊b⌋ : ℝ) + 2)⟩)

private noncomputable def tentExtR (g : hexSubmodule → ℝ) (z : R2) : ℝ :=
  let u₀ := hexBasis.repr z 0; let u₁ := hexBasis.repr z 1
  let f₀ := Int.fract u₀; let f₁ := Int.fract u₁
  (1 - f₀) * (1 - f₁) * g (hexPoint ⌊u₀⌋ ⌊u₁⌋) + (1 - f₀) * f₁ * g (hexPoint ⌊u₀⌋ (⌊u₁⌋ + 1)) +
  f₀ * (1 - f₁) * g (hexPoint (⌊u₀⌋ + 1) ⌊u₁⌋) + f₀ * f₁ * g (hexPoint (⌊u₀⌋ + 1) (⌊u₁⌋ + 1))

private noncomputable def tentExt (g : hexSubmodule → ℝ) (z : R2) : ℂ := (tentExtR g z : ℂ)

private lemma tentExt_add (g₁ g₂ : hexSubmodule → ℝ) (z : R2) :
    tentExt (fun x ↦ g₁ x + g₂ x) z = tentExt g₁ z + tentExt g₂ z := by
  simp only [tentExt, tentExtR, ← Complex.ofReal_add]; congr 1; ring

private lemma tentExt_const_mul (r : ℝ) (g : hexSubmodule → ℝ) (z : R2) :
    tentExt (fun x ↦ r * g x) z = (r : ℂ) * tentExt g z := by
  simp only [tentExt, tentExtR, ← Complex.ofReal_mul]; congr 1; ring

private lemma tentExt_apply_hexPoint (g : hexSubmodule → ℝ) (a b : ℤ) :
    tentExt g (hexPoint a b : R2) = (g (hexPoint a b) : ℂ) := by
  have hrepr : ∀ i : Fin 2, hexBasis.repr (hexPoint a b : R2) i =
      if i = 0 then (a : ℝ) else (b : ℝ) := fun i ↦ by
    rw [hexPoint_def]; dsimp only
    rw [map_add, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← hexBasis_zero,
      ← hexBasis_one]
    simp only [Finsupp.coe_add, Pi.add_apply, map_smul, Module.Basis.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp
  simp [tentExt, tentExtR, hrepr 0, hrepr 1]

private lemma isPositiveDefiniteSub_tentExt {g : hexSubmodule → ℝ} (heven : ∀ x, g (-x) = g x)
    (hpd : ∀ (S : Finset hexSubmodule) (c : hexSubmodule → ℝ),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * g (x - y)) :
    TauCeti.IsPositiveDefiniteSub (tentExt g) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]; intro n c v
  let a₀ : Fin n → ℝ := fun i ↦ hexBasis.repr (v i) 0
  let a₁ : Fin n → ℝ := fun i ↦ hexBasis.repr (v i) 1
  let K : Fin n → Fin n → ℝ → ℝ → ℝ := fun i j s₀ s₁ ↦
    g (hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) (⌊a₁ i + s₁⌋ - ⌊a₁ j + s₁⌋))
  have hinner : ∀ (i j : Fin n) (s₀ : ℝ), ∫ s₁ in (0 : ℝ)..1, K i j s₀ s₁ =
      (1 - Int.fract (a₁ i - a₁ j)) * g (hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) ⌊a₁ i - a₁ j⌋) +
      Int.fract (a₁ i - a₁ j) * g (hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) (⌊a₁ i - a₁ j⌋ + 1)) :=
    fun i j s₀ ↦ intervalIntegral_floor_sub (a₁ i) (a₁ j)
      (fun m₁ ↦ g (hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) m₁))
  have hrepr : ∀ i j : Fin n,
      tentExtR g (v i - v j) = ∫ s₀ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..1, K i j s₀ s₁ := fun i j ↦ by
    simp_rw [hinner]
    rw [intervalIntegral_floor_sub (a₀ i) (a₀ j) (fun m₀ ↦
      (1 - Int.fract (a₁ i - a₁ j)) * g (hexPoint m₀ ⌊a₁ i - a₁ j⌋) +
      Int.fract (a₁ i - a₁ j) * g (hexPoint m₀ (⌊a₁ i - a₁ j⌋ + 1)))]
    simp only [tentExtR, map_sub, Finsupp.coe_sub, Pi.sub_apply, a₀, a₁]; ring
  have hsub : ∀ (i j : Fin n) (s₀ s₁ : ℝ),
      hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) (⌊a₁ i + s₁⌋ - ⌊a₁ j + s₁⌋) =
        hexPoint ⌊a₀ i + s₀⌋ ⌊a₁ i + s₁⌋ - hexPoint ⌊a₀ j + s₀⌋ ⌊a₁ j + s₁⌋ := fun i j s₀ s₁ ↦
    Subtype.ext (by
      rw [Submodule.coe_sub, hexPoint_def, hexPoint_def, hexPoint_def]
      dsimp only; rw [sub_zsmul, sub_zsmul]; abel)
  have hsymm : ∀ i j : Fin n, tentExtR g (v j - v i) = tentExtR g (v i - v j) := fun i j ↦ by
    rw [hrepr, hrepr]
    refine intervalIntegral.integral_congr fun s₀ _ ↦ intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    dsimp only [K]; rw [hsub, hsub,
      show hexPoint ⌊a₀ j + s₀⌋ ⌊a₁ j + s₁⌋ - hexPoint ⌊a₀ i + s₀⌋ ⌊a₁ i + s₁⌋ =
        -(hexPoint ⌊a₀ i + s₀⌋ ⌊a₁ i + s₁⌋ - hexPoint ⌊a₀ j + s₀⌋ ⌊a₁ j + s₁⌋) by abel, heven]
  have hpd_real : ∀ d : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, d i * d j * tentExtR g (v i - v j) := fun d ↦ by
    have hint_in : ∀ i j s₀, IntervalIntegrable (fun s₁ ↦ d i * d j * K i j s₀ s₁) volume 0 1 :=
      fun i j s₀ ↦ (intervalIntegrable_floor_sub (a₁ i) (a₁ j)
        (fun m₁ ↦ g (hexPoint (⌊a₀ i + s₀⌋ - ⌊a₀ j + s₀⌋) m₁))).const_mul _
    have hint_out : ∀ i j,
        IntervalIntegrable (fun s₀ ↦ ∫ s₁ in (0 : ℝ)..1, d i * d j * K i j s₀ s₁) volume 0 1 :=
      fun i j ↦ by
        simp_rw [intervalIntegral.integral_const_mul, hinner]
        exact (intervalIntegrable_floor_sub (a₀ i) (a₀ j) (fun m₀ ↦
          (1 - Int.fract (a₁ i - a₁ j)) * g (hexPoint m₀ ⌊a₁ i - a₁ j⌋) +
          Int.fract (a₁ i - a₁ j) * g (hexPoint m₀ (⌊a₁ i - a₁ j⌋ + 1)))).const_mul _
    rw [show ∑ i : Fin n, ∑ j : Fin n, d i * d j * tentExtR g (v i - v j) =
        ∫ s₀ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..1, ∑ i : Fin n, ∑ j : Fin n, d i * d j * K i j s₀ s₁ by
      simp_rw [hrepr, ← intervalIntegral.integral_const_mul,
        fun i ↦ ((intervalIntegral_finset_sum_real Finset.univ
          (fun j s₀ ↦ ∫ s₁ in (0 : ℝ)..1, d i * d j * K i j s₀ s₁)
          fun j _ ↦ hint_out i j).2).symm]
      rw [← (intervalIntegral_finset_sum_real Finset.univ
        (fun i s₀ ↦ ∑ j : Fin n, ∫ s₁ in (0 : ℝ)..1, d i * d j * K i j s₀ s₁)
        (fun i _ ↦ (intervalIntegral_finset_sum_real Finset.univ _ fun j _ ↦ hint_out i j).1)).2]
      refine intervalIntegral.integral_congr fun s₀ _ ↦ ?_
      simp_rw [fun i ↦ ((intervalIntegral_finset_sum_real Finset.univ
        (fun j s₁ ↦ d i * d j * K i j s₀ s₁) fun j _ ↦ hint_in i j s₀).2).symm]
      exact ((intervalIntegral_finset_sum_real Finset.univ
        (fun i s₁ ↦ ∑ j : Fin n, d i * d j * K i j s₀ s₁)
        (fun i _ ↦ (intervalIntegral_finset_sum_real Finset.univ _
          fun j _ ↦ hint_in i j s₀).1)).2).symm]
    refine intervalIntegral.integral_nonneg zero_le_one fun s₀ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun s₁ _ ↦ ?_
    classical
    let u : Fin n → hexSubmodule := fun i ↦ hexPoint ⌊a₀ i + s₀⌋ ⌊a₁ i + s₁⌋
    let S : Finset hexSubmodule := Finset.univ.image u
    let d' : hexSubmodule → ℝ := fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ u i = x), d i
    have hfib : ∀ F : Fin n → ℝ,
        ∑ x ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ u i = x), F i = ∑ i : Fin n, F i := fun F ↦
      Finset.sum_fiberwise_of_maps_to (g := u)
        (fun i _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ i)) F
    have heq : ∑ x ∈ S, ∑ y ∈ S, d' x * d' y * g (x - y) =
        ∑ i : Fin n, ∑ j : Fin n, d i * d j * g (u i - u j) := by
      rw [← hfib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [show ∀ y : hexSubmodule, d' x * d' y * g (x - y) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ u i = x), d i * d' y * g (x - y) from fun _ ↦ by
          simp only [d', Finset.sum_mul]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hfib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [d', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    simpa only [K, hsub, u, ← heq] using hpd S d'
  rw [Complex.le_def]
  simp only [tentExt, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rw [show ∑ i : Fin n, ∑ j : Fin n,
        ((c i).re * (c j).re - (c i).im * -(c j).im) * tentExtR g (v i - v j) =
        (∑ i : Fin n, ∑ j : Fin n, (c i).re * (c j).re * tentExtR g (v i - v j)) +
          (∑ i : Fin n, ∑ j : Fin n, (c i).im * (c j).im * tentExtR g (v i - v j)) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact add_nonneg (hpd_real fun i ↦ (c i).re) (hpd_real fun i ↦ (c i).im)
  · have him : ∑ i : Fin n, ∑ j : Fin n,
        ((c i).re * -(c j).im + (c i).im * (c j).re) * tentExtR g (v i - v j) =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * -(c j).im + (c i).im * (c j).re) * tentExtR g (v i - v j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]; ring
    linarith

private lemma continuous_tentExt {g : hexSubmodule → ℝ} (heven : ∀ x, g (-x) = g x)
    (hpd : ∀ (S : Finset hexSubmodule) (c : hexSubmodule → ℝ),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * g (x - y)) : Continuous (tentExt g) := by
  refine (isPositiveDefiniteSub_tentExt heven hpd).continuous_of_continuousAt_zero ?_
  have hcoord : ∀ i : Fin 2, Continuous (fun z : R2 ↦ hexBasis.repr z i) := fun i ↦
    (continuous_apply i).comp hexBasis.equivFun.toContinuousLinearEquiv.continuous
  let t1 : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
  let row : ℤ → R2 → ℝ := fun m₀ z ↦
    g (hexPoint m₀ (-1)) * t1 (hexBasis.repr z 1 + 1) +
    g (hexPoint m₀ 0) * t1 (hexBasis.repr z 1) + g (hexPoint m₀ 1) * t1 (hexBasis.repr z 1 - 1)
  let F : R2 → ℂ := fun z ↦
    ((row (-1) z * t1 (hexBasis.repr z 0 + 1) + row 0 z * t1 (hexBasis.repr z 0) +
      row 1 z * t1 (hexBasis.repr z 0 - 1) : ℝ) : ℂ)
  have ht1 : Continuous t1 := continuous_const.max (continuous_const.sub continuous_abs)
  have hrow : ∀ m₀, Continuous (row m₀) := fun m₀ ↦ by have := hcoord 1; dsimp only [row]; fun_prop
  have hF : Continuous F := by
    have := hcoord 0; have := hrow (-1); have := hrow 0; have := hrow 1; dsimp only [F]; fun_prop
  have hnhd : ∀ i : Fin 2, ∀ᶠ z in 𝓝 (0 : R2), |hexBasis.repr z i| < 1 := fun i ↦
    ((hcoord i).continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun z hz ↦ by
      simpa [Real.dist_eq] using hz
  have h1D : ∀ (u : ℝ) (φ : ℤ → ℝ), |u| < 1 →
      φ (-1) * t1 (u + 1) + φ 0 * t1 u + φ 1 * t1 (u - 1) =
        (1 - Int.fract u) * φ ⌊u⌋ + Int.fract u * φ (⌊u⌋ + 1) := fun u φ hu ↦ by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hfl : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simpa using hu0, by push_cast; linarith [(abs_lt.mp hu).2]⟩
      simp only [hfl, Int.fract_eq_self.mpr ⟨hu0, (abs_lt.mp hu).2⟩, t1, zero_add]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hu0,
        abs_of_nonpos (by linarith [(abs_lt.mp hu).2]), max_eq_left (by linarith),
        max_eq_right (by linarith [(abs_lt.mp hu).2]), max_eq_right (by linarith)]; ring
    · have hfl : ⌊u⌋ = -1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [(abs_lt.mp hu).1], by simpa using hu0⟩
      have hfr : Int.fract u = u + 1 := by rw [Int.fract, hfl]; push_cast; ring
      simp only [hfl, hfr, t1, neg_add_cancel]
      rw [abs_of_nonneg (by linarith [(abs_lt.mp hu).1]), abs_of_neg hu0,
        abs_of_nonpos (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith [(abs_lt.mp hu).1]), max_eq_left (by linarith)]; ring
  refine hF.continuousAt.congr ?_
  filter_upwards [hnhd 0, hnhd 1] with z hz0 hz1
  dsimp only [F, tentExt, tentExtR]; congr 1
  rw [h1D (hexBasis.repr z 0) (fun m₀ ↦ row m₀ z) hz0]; dsimp only [row]
  rw [h1D (hexBasis.repr z 1) (fun m₁ ↦ g (hexPoint ⌊hexBasis.repr z 0⌋ m₁)) hz1,
    h1D (hexBasis.repr z 1) (fun m₁ ↦ g (hexPoint (⌊hexBasis.repr z 0⌋ + 1) m₁)) hz1]; ring

private lemma integral_cos_map_projDualVoronoi_bochner {g : hexSubmodule → ℝ}
    (heven : ∀ x, g (-x) = g x)
    (hpd : ∀ (S : Finset hexSubmodule) (c : hexSubmodule → ℝ),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * g (x - y))
    (x : hexSubmodule) :
    ∫ ω, Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)
      ∂((TauCeti.bochnerMeasure (tentExt g)).map projDualVoronoi) = g x := by
  rw [integral_map projDualVoronoi_measurable.aemeasurable
    (cos_inner_meas_bdd x).1.aestronglyMeasurable]
  simp_rw [cos_two_pi_inner_projDualVoronoi,
    show ∀ ξ : R2, Real.cos (2 * Real.pi * ⟪(x : R2), ξ⟫_ℝ) =
        Complex.reCLM (TauCeti.fourierAtom (x : R2) ξ) from fun ξ ↦ by
      rw [Complex.reCLM_apply, TauCeti.fourierAtom_apply,
        show -2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((⟪ξ, (x : R2)⟫_ℝ : ℝ) : ℂ) =
          ((-2 * Real.pi * ⟪(x : R2), ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
            rw [real_inner_comm]; push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, neg_mul, Real.cos_neg]]
  rw [Complex.reCLM.integral_comp_comm (TauCeti.integrable_fourierAtom _ (x : R2)),
    Complex.reCLM_apply,
    TauCeti.integral_fourierAtom_bochnerMeasure (continuous_tentExt heven hpd)
      (isPositiveDefiniteSub_tentExt heven hpd)]
  obtain ⟨⟨a, b⟩, rfl⟩ := hexPoint_surjective x
  rw [tentExt_apply_hexPoint, Complex.ofReal_re]

/-- Lemma 2.4 (`lem:spectral_measure`, `GasTFrho`): every symmetric, even, matrix positive
semidefinite function `R : A₂ → M₂(ℝ)` admits a `S₂⁺`-valued spectral measure `Cs` on `Ω`
satisfying `R_x = ∫_Ω cos(2π ⟪x, ω⟫) dCs(ω)`. -/
theorem exists_spectralMeasure_of_posSemidef
    (R : hexSubmodule → Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : ∀ x, (R x).transpose = R x) (heven : ∀ x, R (-x) = R x)
    (hpd : ∀ (S : Finset hexSubmodule) (c : hexSubmodule → Fin 2 → ℝ),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ a : Fin 2, ∑ b : Fin 2, c x a * c y b * R (x - y) a b) :
    ∃ Cs : PosSemidefMatrixMeasure, ∀ (x : hexSubmodule) (a b : Fin 2),
      R x a b = signedIntegral (Cs.entry a b)
        (fun ω ↦ Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ)) := by
  let qR : (Fin 2 → ℝ) → hexSubmodule → ℝ :=
    fun v x ↦ ∑ a : Fin 2, ∑ b : Fin 2, v a * v b * R x a b
  have hqR_even : ∀ v x, qR v (-x) = qR v x := fun v x ↦ by simp [qR, heven]
  have hqR_pd : ∀ v (S : Finset hexSubmodule) (c : hexSubmodule → ℝ),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * qR v (x - y) := fun v S c ↦
    le_of_le_of_eq (hpd S (fun x a ↦ c x * v a))
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [qR, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  let μ : (Fin 2 → ℝ) → Measure R2 :=
    fun v ↦ (TauCeti.bochnerMeasure (tentExt (qR v))).map projDualVoronoi
  have hμ_fin : ∀ v, IsFiniteMeasure (μ v) := fun v ↦
    Measure.isFiniteMeasure_map (TauCeti.bochnerMeasure (tentExt (qR v))) projDualVoronoi
  let e00 := (μ ![1, 0]).toSignedMeasure; let e11 := (μ ![0, 1]).toSignedMeasure
  let e01 := (1 / 4 : ℝ) • ((μ ![1, 1]).toSignedMeasure - (μ ![1, -1]).toSignedMeasure)
  let entry : Fin 2 → Fin 2 → SM2 := fun a b ↦
    match a, b with | 0, 0 => e00 | 1, 1 => e11 | 0, 1 => e01 | 1, 0 => e01
  have hR10 : ∀ x, R x 1 0 = R x 0 1 := fun x ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hsymm x) 0) 1
  have hqR_exp : ∀ v x, qR v x =
      v 0 ^ 2 * R x 0 0 + 2 * v 0 * v 1 * R x 0 1 + v 1 ^ 2 * R x 1 1 := fun v x ↦ by
    simp only [qR, Fin.sum_univ_two, hR10]; ring
  have hCs_psd : ∀ s, MeasurableSet s → Matrix.PosSemidef (fun a b ↦ entry a b s) := by
    intro s hs; change Matrix.PosSemidef (Matrix.of fun a b ↦ entry a b s)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> rfl, fun v ↦ ?_⟩
    rw [show star v ⬝ᵥ (Matrix.of fun a b ↦ entry a b s) *ᵥ v =
        v 0 ^ 2 * (μ ![1, 0]).real s +
          (v 0 * v 1 / 2) * ((μ ![1, 1]).real s - (μ ![1, -1]).real s) +
          v 1 ^ 2 * (μ ![0, 1]).real s by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Pi.star_apply,
        star_trivial, entry, e00, e11, e01, smul_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_sub_apply hs]; ring]
    have hcomb : ∀ (t : ℝ) (w₁ w₂ : Fin 2 → ℝ), 0 ≤ t →
        (∀ x, qR v x + t * qR w₁ x =
          v 0 ^ 2 * qR ![1, 0] x + (t * qR w₂ x + v 1 ^ 2 * qR ![0, 1] x)) →
        0 ≤ v 0 ^ 2 * (μ ![1, 0]).real s + t * ((μ w₂).real s - (μ w₁).real s) +
          v 1 ^ 2 * (μ ![0, 1]).real s := fun t w₁ w₂ ht hid ↦ by
      have hcont : ∀ w, Continuous (tentExt (qR w)) :=
        fun w ↦ continuous_tentExt (hqR_even w) (hqR_pd w)
      have hpd' : ∀ w, TauCeti.IsPositiveDefiniteSub (tentExt (qR w)) :=
        fun w ↦ isPositiveDefiniteSub_tentExt (hqR_even w) (hqR_pd w)
      have hsm : ∀ (r : ℝ), 0 ≤ r → ∀ w, Continuous (fun z ↦ (r : ℂ) * tentExt (qR w) z) ∧
          TauCeti.IsPositiveDefiniteSub (fun z ↦ (r : ℂ) * tentExt (qR w) z) := fun r hr w ↦
        ⟨continuous_const.mul (hcont w),
          (hpd' w).const_mul (Complex.le_def.mpr ⟨by simpa using hr, rfl⟩)⟩
      let g23 : R2 → ℂ := fun z ↦
        (t : ℂ) * tentExt (qR w₂) z + ((v 1 ^ 2 : ℝ) : ℂ) * tentExt (qR ![0, 1]) z
      have hmeq := congrArg (fun F ↦ (TauCeti.bochnerMeasure F) (projDualVoronoi ⁻¹' s))
        (show (fun z ↦ tentExt (qR v) z + (t : ℂ) * tentExt (qR w₁) z) =
            (fun z ↦ ((v 0 ^ 2 : ℝ) : ℂ) * tentExt (qR ![1, 0]) z + g23 z) by
          ext z; simp only [g23, ← tentExt_const_mul, ← tentExt_add]; congr 1; exact funext hid)
      have h1 := hsm (v 0 ^ 2) (sq_nonneg _) ![1, 0]
      have h2 := hsm t ht w₂; have h3 := hsm (v 1 ^ 2) (sq_nonneg _) ![0, 1]
      have h23 : Continuous g23 ∧ TauCeti.IsPositiveDefiniteSub g23 :=
        ⟨h2.1.add h3.1, h2.2.add h3.2⟩
      rw [TauCeti.bochnerMeasure_add (hcont v) (hpd' v) (hsm t ht w₁).1 (hsm t ht w₁).2,
        TauCeti.bochnerMeasure_add h1.1 h1.2 h23.1 h23.2,
        TauCeti.bochnerMeasure_add h2.1 h2.2 h3.1 h3.2, TauCeti.bochnerMeasure_const_mul _ ht,
        TauCeti.bochnerMeasure_const_mul _ (sq_nonneg (v 0)), TauCeti.bochnerMeasure_const_mul _ ht,
        TauCeti.bochnerMeasure_const_mul _ (sq_nonneg (v 1))] at hmeq
      simp only [add_apply, smul_apply, smul_eq_mul] at hmeq
      have hreal := congrArg ENNReal.toReal hmeq
      have hfm : ∀ (r : ℝ) (w : Fin 2 → ℝ),
          ENNReal.ofReal r * TauCeti.bochnerMeasure (tentExt (qR w)) (projDualVoronoi ⁻¹' s) ≠ ⊤ :=
        fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (hfm _ _),
        ENNReal.toReal_add (hfm _ _) (ENNReal.add_ne_top.mpr ⟨hfm _ _, hfm _ _⟩),
        ENNReal.toReal_add (hfm _ _) (hfm _ _)] at hreal
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
        ENNReal.toReal_ofReal (sq_nonneg (v 0)), ENNReal.toReal_ofReal (sq_nonneg (v 1)),
        ← Measure.map_apply projDualVoronoi_measurable hs, ← Measure.real_def] at hreal
      have hnn : 0 ≤ (μ v).real s := ENNReal.toReal_nonneg; linarith
    rcases le_total 0 (v 0 * v 1) with hv | hv
    · exact hcomb (v 0 * v 1 / 2) ![1, -1] ![1, 1] (by positivity) fun x ↦ by
        simp only [hqR_exp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · have := hcomb (-(v 0 * v 1) / 2) ![1, 1] ![1, -1] (by linarith) fun x ↦ by
        simp only [hqR_exp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      linarith
  have hμ_supp : ∀ v s, MeasurableSet s → Disjoint s dualVoronoiCell → μ v s = 0 :=
    fun v s hs hdisj ↦ by
      rw [Measure.map_apply projDualVoronoi_measurable hs,
        Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦
          Set.disjoint_left.mp hdisj (Set.mem_preimage.mp hξ) (projDualVoronoi_mem ξ),
        measure_empty]
  refine ⟨⟨entry, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl, hCs_psd, fun a b s hs hdisj ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [entry, e00, e11, e01, Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_sub_apply hs, Measure.real_def, hμ_supp _ s hs hdisj]⟩,
    fun x a b ↦ ?_⟩
  have h01 : R x 0 1 = signedIntegral e01 (fun ω ↦ Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) := by
    rw [signedIntegral_measure_smul,
      signedIntegral_measure_sub _ _ (cos_inner_meas_bdd x).1 (cos_inner_meas_bdd x).2,
      signedIntegral_toSignedMeasure, signedIntegral_toSignedMeasure,
      integral_cos_map_projDualVoronoi_bochner (hqR_even _) (hqR_pd _),
      integral_cos_map_projDualVoronoi_bochner (hqR_even _) (hqR_pd _)]
    simp only [hqR_exp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  fin_cases a <;> fin_cases b
  · change R x 0 0 = signedIntegral e00 _
    rw [signedIntegral_toSignedMeasure,
      integral_cos_map_projDualVoronoi_bochner (hqR_even _) (hqR_pd _)]; simp [hqR_exp]
  · exact h01
  · exact (hR10 x).trans h01
  · change R x 1 1 = signedIntegral e11 _
    rw [signedIntegral_toSignedMeasure,
      integral_cos_map_projDualVoronoi_bochner (hqR_even _) (hqR_pd _)]; simp [hqR_exp]

private noncomputable def periodicSpecWeight (N : ℕ) (p : hexSubmodule → R2) (k : R2)
    (a b : Fin 2) : ℝ :=
  (perturbationDFT N p k a * starRingEnd ℂ (perturbationDFT N p k b)).re

private lemma periodicSpecWeight_comm (N : ℕ) (p : hexSubmodule → R2) (k : R2) (a b : Fin 2) :
    periodicSpecWeight N p k a b = periodicSpecWeight N p k b a := by
  simp only [periodicSpecWeight, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma periodicSpecWeight_diag_nonneg (N : ℕ) (p : hexSubmodule → R2) (k : R2) (a : Fin 2) :
    0 ≤ periodicSpecWeight N p k a a := by
  simp only [periodicSpecWeight, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (perturbationDFT N p k a).re, sq_nonneg (perturbationDFT N p k a).im]

/-- Explicit finite atomic spectral measure on `dualVoronoiCell` (`Ω`) for an `N A₂`-periodic
perturbation `p`. -/
noncomputable def periodicSpectralMeasure (N : ℕ)
    (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) : PosSemidefMatrixMeasure where
  entry a b := if N = 0 then 0 else ∑ k ∈ dualFreqSet N,
    periodicSpecWeight N p k a b • (Measure.dirac (projDualVoronoi k)).toSignedMeasure
  symm a b := by
    split_ifs with h0
    · rfl
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [periodicSpecWeight_comm]
  posSemidef s hs := by
    have hE : ∀ a b, (if N = 0 then (0 : SM2) else ∑ k ∈ dualFreqSet N,
          periodicSpecWeight N p k a b • (Measure.dirac (projDualVoronoi k)).toSignedMeasure) s =
        if N = 0 then 0 else ∑ k ∈ dualFreqSet N,
          periodicSpecWeight N p k a b * (Measure.dirac (projDualVoronoi k)).real s := fun a b ↦ by
      split_ifs with h0
      · simp
      · rw [finset_sum_signedMeasure_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs]
    change Matrix.PosSemidef (Matrix.of fun a b ↦ (if N = 0 then (0 : SM2) else
      ∑ k ∈ dualFreqSet N,
        periodicSpecWeight N p k a b • (Measure.dirac (projDualVoronoi k)).toSignedMeasure) s)
    simp_rw [hE]; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      split_ifs <;> [rfl; exact Finset.sum_congr rfl fun _ _ ↦ by rw [periodicSpecWeight_comm]],
      fun v ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    split_ifs with h0
    · simp
    · rw [show ∑ a : Fin 2, v a * ∑ b : Fin 2, (∑ k ∈ dualFreqSet N,
            periodicSpecWeight N p k a b * (Measure.dirac (projDualVoronoi k)).real s) * v b =
          ∑ k ∈ dualFreqSet N, (Measure.dirac (projDualVoronoi k)).real s *
            ∑ a : Fin 2, ∑ b : Fin 2, v a * v b * periodicSpecWeight N p k a b by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      rw [show ∑ a : Fin 2, ∑ b : Fin 2, v a * v b * periodicSpecWeight N p k a b =
          ‖(v 0 : ℂ) * perturbationDFT N p k 0 + (v 1 : ℂ) * perturbationDFT N p k 1‖ ^ 2 by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [periodicSpecWeight, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
          zero_mul, sub_zero, add_zero]; ring]; positivity
  support_subset a b s hs hdisj := by
    split_ifs with h0
    · simp
    · rw [finset_sum_signedMeasure_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : projDualVoronoi k ∉ s := fun hmem ↦
        Set.disjoint_left.mp hdisj hmem (projDualVoronoi_mem k)
      simp [smul_apply, Measure.toSignedMeasure_apply_measurable hs, Measure.real_def,
        Measure.dirac_apply' _ hs, Set.indicator_of_notMem hnot]

private lemma signedIntegral_periodicSpectralMeasure {N : ℕ} (hN : 0 < N) (p : hexSubmodule → R2)
    (a b : Fin 2) {f : R2 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    signedIntegral ((periodicSpectralMeasure N p).entry a b) f =
      ∑ k ∈ dualFreqSet N, periodicSpecWeight N p k a b * f (projDualVoronoi k) := by
  change signedIntegral (if N = 0 then 0 else ∑ k ∈ dualFreqSet N,
    periodicSpecWeight N p k a b • (Measure.dirac (projDualVoronoi k)).toSignedMeasure) f = _
  rw [ite_eq_right_iff.mpr (fun h ↦ (hN.ne' h).elim),
    signedIntegral_measure_finset_sum _ _ hf_meas hf_bdd]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [signedIntegral_measure_smul, signedIntegral_toSignedMeasure, integral_dirac]

private lemma latticeDFT_plancherel_re {N : ℕ} (hN : 0 < N) (f₁ f₂ : hexSubmodule → ℝ) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, f₁ x' * f₂ x' =
      ∑ k ∈ dualFreqSet N,
        (latticeDFT N (fun x ↦ (f₁ x : ℂ)) k *
          starRingEnd ℂ (latticeDFT N (fun x ↦ (f₂ x : ℂ)) k)).re := by
  have hL : ∀ g : hexSubmodule → ℝ,
      ∑ x' ∈ periodFundDomain N, ‖((g x' : ℝ) : ℂ)‖ ^ 2 = ∑ x' ∈ periodFundDomain N, g x' ^ 2 :=
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdiff := congrArg₂ (· - ·)
    (hL _ ▸ latticeDFT_plancherel hN (fun x ↦ ((f₁ x + f₂ x : ℝ) : ℂ)))
    (hL _ ▸ latticeDFT_plancherel hN (fun x ↦ ((f₁ x - f₂ x : ℝ) : ℂ)))
  have hpol : ∀ z w : ℂ, ‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * (z * starRingEnd ℂ w).re := fun z w ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [show ∀ k, latticeDFT N (fun x ↦ ((f₁ x + f₂ x : ℝ) : ℂ)) k =
        latticeDFT N (fun x ↦ (f₁ x : ℂ)) k + latticeDFT N (fun x ↦ (f₂ x : ℂ)) k from fun _ ↦ by
      simp only [latticeDFT_def, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add],
    show ∀ k, latticeDFT N (fun x ↦ ((f₁ x - f₂ x : ℝ) : ℂ)) k =
        latticeDFT N (fun x ↦ (f₁ x : ℂ)) k - latticeDFT N (fun x ↦ (f₂ x : ℂ)) k from fun _ ↦ by
      simp only [latticeDFT_def, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub],
    ← Finset.sum_sub_distrib, hpol, ← mul_sub, ← Finset.mul_sum] at hdiff
  rw [show ∑ x' ∈ periodFundDomain N, ((f₁ x' + f₂ x') ^ 2 - (f₁ x' - f₂ x') ^ 2) =
      4 * ∑ x' ∈ periodFundDomain N, f₁ x' * f₂ x' by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hdiff; linarith

/-- Fourier representation (`GasTFrho`) of `autocorrMatrix` via `periodicSpectralMeasure`. -/
theorem autocorrMatrix_eq_signedIntegral_periodicSpectralMeasure {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) (a b : Fin 2) :
    autocorrMatrix N p x a b =
      signedIntegral ((periodicSpectralMeasure N p).entry a b)
        (fun ω ↦ Real.cos (2 * Real.pi * ⟪(x : EuclideanSpace ℝ (Fin 2)), ω⟫_ℝ)) := by
  rw [signedIntegral_periodicSpectralMeasure hN p a b (cos_inner_meas_bdd x).1
    (cos_inner_meas_bdd x).2]
  simp_rw [cos_two_pi_inner_projDualVoronoi]
  rw [show autocorrMatrix N p x a b = (2 : ℝ)⁻¹ *
      (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, p (x' + x) a * p x' b +
        ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, p x' a * p (x' + x) b) by
      rw [autocorrMatrix_apply, ← mul_add, ← Finset.sum_add_distrib, mul_inv]; ring,
    latticeDFT_plancherel_re hN (fun x' ↦ p (x' + x) a) (fun x' ↦ p x' b),
    latticeDFT_plancherel_re hN (fun x' ↦ p x' a) (fun x' ↦ p (x' + x) b),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsh : ∀ c : Fin 2, latticeDFT N (fun x' ↦ (p (x' + x) c : ℂ)) k =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(x : R2), k⟫_ℝ : ℂ)) *
        perturbationDFT N p k c := fun c ↦ by
    rw [perturbationDFT_def]
    exact latticeDFT_shift (g := fun u ↦ (p u c : ℂ)) hN (fun u y ↦ by rw [hp u y]) hk x
  rw [hsh a, hsh b, ← perturbationDFT_def, ← perturbationDFT_def, map_mul, ← Complex.exp_conj]
  set θ : ℝ := 2 * Real.pi * ⟪(x : R2), k⟫_ℝ
  rw [show (2 : ℂ) * Real.pi * Complex.I * (⟪(x : R2), k⟫_ℝ : ℂ) = (θ : ℂ) * Complex.I by
      dsimp only [θ]; push_cast; ring,
    show (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [periodicSpecWeight, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, mul_zero, mul_one, sub_zero, add_zero, neg_zero]; ring

private lemma finset_sum_dirac_props {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (φ : ι → R2) (f : R2 → ℝ) :
    let μ := ∑ i ∈ I, ENNReal.ofReal (w i) • Measure.dirac (φ i)
    (IsFiniteMeasure μ ∧ (∀ s, μ s = ∑ i ∈ I, ENNReal.ofReal (w i) * Measure.dirac (φ i) s)) ∧
    (Integrable f μ ∧ ∫ ω, f ω ∂μ = ∑ i ∈ I, w i * f (φ i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⟨by simp only [Finset.sum_empty]; infer_instance, by simp⟩, ⟨by simp, by simp⟩⟩
  | @insert a t hat ih =>
    rcases ih with ⟨⟨hfin, happ⟩, ⟨hint, hinteq⟩⟩
    simp only [Finset.sum_insert hat]
    refine ⟨⟨⟨by
      rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp), hfin.measure_univ_lt_top⟩⟩,
      fun s ↦ by rw [add_apply, smul_apply, smul_eq_mul, happ s]⟩,
      ⟨Integrable.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        hint, by
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        hint, integral_smul_measure, ENNReal.toReal_ofReal (hw a), integral_dirac, smul_eq_mul,
        hinteq]⟩⟩

private lemma integral_traceMeasure_periodicSpectralMeasure {N : ℕ} (hN : 0 < N)
    (p : hexSubmodule → R2) (f : R2 → ℝ) :
    ∫ ω, f ω ∂(periodicSpectralMeasure N p).traceMeasure =
      ∑ k ∈ dualFreqSet N,
        (periodicSpecWeight N p k 0 0 + periodicSpecWeight N p k 1 1) * f (projDualVoronoi k) := by
  have hdiag : ∀ a : Fin 2, (periodicSpectralMeasure N p).diagMeasure a =
      ∑ k ∈ dualFreqSet N,
        ENNReal.ofReal (periodicSpecWeight N p k a a) • Measure.dirac (projDualVoronoi k) :=
    fun a ↦ by
      have ⟨⟨_, happ⟩, _⟩ := finset_sum_dirac_props (dualFreqSet N)
        (fun k ↦ periodicSpecWeight N p k a a) (periodicSpecWeight_diag_nonneg N p · a)
        projDualVoronoi f
      rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff,
        PosSemidefMatrixMeasure.diagMeasure_toSignedMeasure]
      change (if N = 0 then 0 else ∑ k ∈ dualFreqSet N,
          periodicSpecWeight N p k a a • (Measure.dirac (projDualVoronoi k)).toSignedMeasure) = _
      rw [ite_eq_right_iff.mpr fun h ↦ (hN.ne' h).elim]
      ext s hs
      rw [Measure.toSignedMeasure_apply_measurable hs, finset_sum_signedMeasure_apply,
        Measure.real_def, happ s, ENNReal.toReal_sum fun _ _ ↦
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs, Measure.real_def,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (periodicSpecWeight_diag_nonneg N p k a)]
  have h0 := (finset_sum_dirac_props (dualFreqSet N) (fun k ↦ periodicSpecWeight N p k 0 0)
    (periodicSpecWeight_diag_nonneg N p · 0) projDualVoronoi f).2
  have h1 := (finset_sum_dirac_props (dualFreqSet N) (fun k ↦ periodicSpecWeight N p k 1 1)
    (periodicSpecWeight_diag_nonneg N p · 1) projDualVoronoi f).2
  rw [PosSemidefMatrixMeasure.traceMeasure_def, hdiag 0, hdiag 1,
    integral_add_measure h0.1 h1.1, h0.2, h1.2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spectral perturbation size `SM(p) = ∫_Ω ‖ω‖² dtCs(ω)` (`def:SM`). -/
noncomputable def spectralSize (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ω, ‖ω‖ ^ 2 ∂(periodicSpectralMeasure N p).traceMeasure

theorem spectralSize_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    spectralSize N p = ∫ ω, ‖ω‖ ^ 2 ∂(periodicSpectralMeasure N p).traceMeasure := by rfl

private lemma integrable_norm_sq_of_supp_voronoi {μ : Measure R2} [IsFiniteMeasure μ]
    (hμ : μ dualVoronoiCellᶜ = 0) : Integrable (fun ω : R2 ↦ ‖ω‖ ^ 2) μ := by
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable
    ((rStar / Real.sqrt 3) ^ 2) ?_
  filter_upwards [ae_iff.mpr hμ] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by rw [← planarRot90.symm.norm_map]
        exact norm_le_of_mem_hexVoronoiCell (mem_dualVoronoiCell_iff.mp hω)) 2

/-- `spectralSize N p` equals `Tr(∫_Ω ‖ω‖² dCs(ω)) = ∑_a ∫_Ω ‖ω‖² dCs^{aa}(ω)`. -/
theorem spectralSize_eq_sum_diag (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    spectralSize N p =
      ∑ a : Fin 2, signedIntegral ((periodicSpectralMeasure N p).entry a a) (fun ω ↦ ‖ω‖ ^ 2) := by
  have hsupp : ∀ a : Fin 2, (periodicSpectralMeasure N p).diagMeasure a dualVoronoiCellᶜ = 0 := by
    intro a; have htr := (periodicSpectralMeasure N p).traceMeasure_compl_dualVoronoiCell
    rw [PosSemidefMatrixMeasure.traceMeasure_def, FunLike.coe_add, Pi.add_apply] at htr
    fin_cases a <;> exact le_antisymm (htr ▸ by first | exact le_self_add | exact le_add_self)
      zero_le
  rw [spectralSize_def, PosSemidefMatrixMeasure.traceMeasure_def,
    integral_add_measure (integrable_norm_sq_of_supp_voronoi (hsupp 0))
      (integrable_norm_sq_of_supp_voronoi (hsupp 1)),
    Fin.sum_univ_two, PosSemidefMatrixMeasure.signedIntegral_diag,
    PosSemidefMatrixMeasure.signedIntegral_diag]

/-- `spectralSize N p` is nonnegative. -/
theorem spectralSize_nonneg (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ spectralSize N p := by rw [spectralSize_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Lemma 2.5 (`lem:RRORRxIntomegacarre`, `G0Gxrho`): second-moment bound
`∫ ‖u‖² dQ_x(u) ≤ 8 π² ‖x‖² SM(p)`. -/
theorem integral_norm_sq_relDispMeasure_le_spectralSize {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x) ≤
      8 * Real.pi ^ 2 * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * spectralSize N p := by
  set Cs := periodicSpectralMeasure N p
  have hintc : ∀ μ : Measure R2, [IsFiniteMeasure μ] →
      Integrable (fun ω : R2 ↦ Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) μ := fun _ _ ↦
    integrable_of_measurable_bdd (cos_inner_meas_bdd x).1 (cos_inner_meas_bdd x).2
  have hsub : ∀ μ : Measure R2, [IsFiniteMeasure μ] →
      Integrable (fun ω : R2 ↦ 1 - Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) μ := fun μ _ ↦
    (integrable_const (1 : ℝ)).sub (hintc μ)
  rw [show ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x) =
      2 * ∫ ω, (1 - Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) ∂Cs.traceMeasure by
    rw [← trace_covMatrix_eq_integral, covMatrix_eq_two_sub_autocorr hN hp, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]; congr 1
    simp only [Matrix.trace_fin_two, autocorrMatrix_eq_signedIntegral_periodicSpectralMeasure hN hp,
      PosSemidefMatrixMeasure.signedIntegral_diag, Submodule.coe_zero, inner_zero_left, mul_zero,
      Real.cos_zero]
    rw [PosSemidefMatrixMeasure.traceMeasure_def, integral_add_measure (hsub _) (hsub _),
      integral_sub (integrable_const 1) (hintc _), integral_sub (integrable_const 1) (hintc _)]
    ring, spectralSize_def]
  have hle : ∫ ω, (1 - Real.cos (2 * Real.pi * ⟪(x : R2), ω⟫_ℝ)) ∂Cs.traceMeasure ≤
      ∫ ω, (4 * Real.pi ^ 2 * ‖(x : R2)‖ ^ 2 * ‖ω‖ ^ 2) ∂Cs.traceMeasure := by
    refine integral_mono (hsub _)
      ((integrable_norm_sq_of_supp_voronoi Cs.traceMeasure_compl_dualVoronoiCell).const_mul _)
      fun ω ↦ ?_
    set θ : ℝ := 2 * Real.pi * ⟪(x : R2), ω⟫_ℝ
    have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hin_sq : ⟪(x : R2), ω⟫_ℝ ^ 2 ≤ ‖(x : R2)‖ ^ 2 * ‖ω‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    nlinarith [sq_nonneg Real.pi]
  rw [integral_const_mul] at hle; linarith

/-- Corollary of Lemma 2.5 (`def:SM`, L809): `FS(p) ≤ 48 π² r_*² SM(p)`. -/
theorem firstShellSize_le_spectralSize {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p) :
    firstShellSize N p ≤ 48 * Real.pi ^ 2 * rStar ^ 2 * spectralSize N p := by
  rw [firstShellSize_def]
  have hsum : ∑ s ∈ firstShellSubmodule, ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p s) ≤
      ∑ _s ∈ firstShellSubmodule, (8 * Real.pi ^ 2 * rStar ^ 2 * spectralSize N p) :=
    Finset.sum_le_sum fun s hs ↦ by
      simpa [(mem_firstHexShell_iff.mp (mem_firstShellSubmodule_iff.mp hs)).2] using
        integral_norm_sq_relDispMeasure_le_spectralSize hN hp s
  have hcard : firstShellSubmodule.card = 6 := by
    rw [← card_firstHexShell]
    exact Finset.card_bij (fun s _ ↦ (s : R2)) (fun _ hs ↦ mem_firstShellSubmodule_iff.mp hs)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (mem_firstHexShell_iff.mp hv).1⟩, mem_firstShellSubmodule_iff.mpr hv, rfl⟩)
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum; push_cast at hsum; linarith

/-- If `spectralSize N p = 0`, then `firstShellSize N p = 0` (`def:SM`, L809). -/
theorem firstShellSize_eq_zero_of_spectralSize_eq_zero {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (h0 : spectralSize N p = 0) : firstShellSize N p = 0 := by
  have hle := firstShellSize_le_spectralSize hN hp
  rw [h0, mul_zero] at hle; exact le_antisymm hle (firstShellSize_nonneg N p)

end SpectralMeasureAndLemma25

/-! ### Part 2: Section 3.2 Step 3 — `mainLow` and Poisson Identity (`MainLowMain`) -/

section MainLowPoisson

/-- Low-`α` main quadratic term
`MainLow = (1 / 2) ∑_{x ∈ A₂} ∫ ∇² G_α(x)(u, u) dQ_x(u)` (Section 3.2). -/
noncomputable def mainLow (α : ℝ) (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : hexSubmodule,
    ∫ u, (∑ a : Fin 2, ∑ b : Fin 2,
      hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) * u a * u b)
      ∂(relDispMeasure N p x)

theorem mainLow_def (α : ℝ) (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    mainLow α N p = (1 / 2 : ℝ) * ∑' x : hexSubmodule,
      ∫ u, (∑ a : Fin 2, ∑ b : Fin 2,
        hessGaussianEntry α a b (x : EuclideanSpace ℝ (Fin 2)) * u a * u b)
        ∂(relDispMeasure N p x) := by rfl

/-- Equation (`MainLowMain`, Section 3.2 Step 3): Poisson-summation and spectral-diagonalization
formula for `mainLow α N p`. -/
theorem mainLow_eq_integral_psiDualSum {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p) :
    mainLow α N p = 4 * Real.pi ^ 2 * α⁻¹ *
      ∫ ω, (eigVal1 ((periodicSpectralMeasure N p).traceDeriv ω) *
              (psiDualSum α (eigVec1 ((periodicSpectralMeasure N p).traceDeriv ω)) ω -
                psiDualSum α (eigVec1 ((periodicSpectralMeasure N p).traceDeriv ω)) 0) +
            eigVal2 ((periodicSpectralMeasure N p).traceDeriv ω) *
              (psiDualSum α (eigVec2 ((periodicSpectralMeasure N p).traceDeriv ω)) ω -
                psiDualSum α (eigVec2 ((periodicSpectralMeasure N p).traceDeriv ω)) 0))
        ∂(periodicSpectralMeasure N p).traceMeasure := by
  set Cs := periodicSpectralMeasure N p; set w := periodicSpecWeight N p
  set Φ := projDualVoronoi; set H := hessGaussianEntry α
  let G : dualHexSubmodule → R2 → Fin 2 → Fin 2 → ℝ := fun k ω a b ↦
    gaussianFn α⁻¹ ((k : R2) + ω) * ((k : R2) + ω) a * ((k : R2) + ω) b
  let ψT : dualHexSubmodule → R2 → R2 → ℝ := fun k v ω ↦
    ⟪(k : R2) + ω, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2)
  have hint_x : ∀ x : hexSubmodule,
      ∫ u, (∑ a : Fin 2, ∑ b : Fin 2, H a b (x : R2) * u a * u b) ∂(relDispMeasure N p x) =
      2 * ∑ a : Fin 2, ∑ b : Fin 2, ∑ q ∈ dualFreqSet N, w q a b *
        (H a b (x : R2) - H a b (x : R2) * Real.cos (2 * Real.pi * ⟪(x : R2), Φ q⟫_ℝ)) := fun x ↦ by
    rw [show ∫ u, (∑ a : Fin 2, ∑ b : Fin 2, H a b (x : R2) * u a * u b) ∂(relDispMeasure N p x) =
        ∑ a : Fin 2, ∑ b : Fin 2, H a b (x : R2) * covMatrix N p x a b by
      rw [integral_relDispMeasure, smul_eq_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext x'; rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => arg 2; ext x'; rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [covMatrix_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      covMatrix_eq_two_sub_autocorr hN hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      autocorrMatrix_eq_signedIntegral_periodicSpectralMeasure hN hp]
    rw [signedIntegral_periodicSpectralMeasure hN p a b (cos_inner_meas_bdd 0).1
        (cos_inner_meas_bdd 0).2,
      signedIntegral_periodicSpectralMeasure hN p a b (cos_inner_meas_bdd x).1
        (cos_inner_meas_bdd x).2]
    simp only [Submodule.coe_zero, inner_zero_left, mul_zero, Real.cos_zero, mul_one]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs_term : ∀ (a b : Fin 2) (q : R2), Summable fun x : hexSubmodule ↦ w q a b *
      (H a b (x : R2) - H a b (x : R2) * Real.cos (2 * Real.pi * ⟪(x : R2), Φ q⟫_ℝ)) :=
    fun a b q ↦ ((summable_hessGaussianEntry hα a b).sub
      (summable_hessGaussianEntry_cos hα a b (Φ q))).mul_left _
  have hs_dual : ∀ (a b : Fin 2) (q : R2), Summable fun k : dualHexSubmodule ↦
      w q a b * (G k (Φ q) a b - G k 0 a b) := fun a b q ↦
    ((summable_dual_gaussianFn_mul_coord hα a b (Φ q)).sub
      (summable_dual_gaussianFn_mul_coord hα a b 0)).mul_left _
  have hmain1 : mainLow α N p = 4 * Real.pi ^ 2 * α⁻¹ * ∑' k : dualHexSubmodule,
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ q ∈ dualFreqSet N, w q a b * (G k (Φ q) a b - G k 0 a b) := by
    rw [mainLow_def]
    change (1 / 2 : ℝ) * ∑' x : hexSubmodule,
      ∫ u, (∑ a : Fin 2, ∑ b : Fin 2, H a b (x : R2) * u a * u b) ∂(relDispMeasure N p x) = _
    simp_rw [hint_x, tsum_mul_left]
    rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
      Summable.tsum_finsetSum fun a _ ↦
        summable_sum fun b _ ↦ summable_sum fun q _ ↦ hs_term a b q]
    simp_rw [Summable.tsum_finsetSum fun b _ ↦ summable_sum fun q _ ↦ hs_term _ b q,
      Summable.tsum_finsetSum fun q _ ↦ hs_term _ _ q,
      show ∀ (a b : Fin 2) (q : R2), ∑' x : hexSubmodule, w q a b *
          (H a b (x : R2) - H a b (x : R2) * Real.cos (2 * Real.pi * ⟪(x : R2), Φ q⟫_ℝ)) =
          4 * Real.pi ^ 2 * α⁻¹ * ∑' k : dualHexSubmodule, w q a b * (G k (Φ q) a b - G k 0 a b)
        from fun a b q ↦ by
          rw [tsum_mul_left, Summable.tsum_sub (summable_hessGaussianEntry hα a b)
            (summable_hessGaussianEntry_cos hα a b (Φ q))]
          have h0 := tsum_hessGaussianEntry_cos hα a b 0
          simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one] at h0
          rw [h0, tsum_hessGaussianEntry_cos hα a b (Φ q), tsum_mul_left,
            Summable.tsum_sub (summable_dual_gaussianFn_mul_coord hα a b (Φ q))
              (summable_dual_gaussianFn_mul_coord hα a b 0)]; dsimp only [G]; ring,
      ← Finset.mul_sum]; congr 1
    simp_rw [← Summable.tsum_finsetSum fun q _ ↦ hs_dual _ _ q,
      ← Summable.tsum_finsetSum fun b _ ↦ summable_sum fun q _ ↦ hs_dual _ b q]
    rw [← Summable.tsum_finsetSum fun a _ ↦
      summable_sum fun b _ ↦ summable_sum fun q _ ↦ hs_dual a b q]
  have hgauss_bdd : ∀ k : dualHexSubmodule, ∃ C, ∀ ω : R2,
      ‖Real.sqrt (gaussianFn α⁻¹ ((k : R2) + ω)) • ((k : R2) + ω)‖ ≤ C := fun k ↦
    ⟨Real.sqrt ((Real.pi * α⁻¹)⁻¹), fun ω ↦ Real.le_sqrt_of_sq_le (by
      set y := (k : R2) + ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by rw [gaussianFn_def]; positivity), gaussianFn_def]
      have hpos : 0 < Real.pi * α⁻¹ := mul_pos Real.pi_pos (inv_pos.mpr hα)
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (Real.pi * α⁻¹ * ‖y‖ ^ 2)] :
          Real.pi * α⁻¹ * ‖y‖ ^ 2 ≤ Real.exp (Real.pi * α⁻¹ * ‖y‖ ^ 2))
        (Real.exp_pos (-Real.pi * α⁻¹ * ‖y‖ ^ 2)).le
      rw [show Real.exp (-Real.pi * α⁻¹ * ‖y‖ ^ 2) * Real.exp (Real.pi * α⁻¹ * ‖y‖ ^ 2) = 1 by
        rw [← Real.exp_add]; simp] at hmul
      rw [show (Real.pi * α⁻¹)⁻¹ = 1 / (Real.pi * α⁻¹) by rw [one_div], le_div_iff₀ hpos]
      linarith)⟩
  let D := Cs.traceDeriv
  have hk_step : ∀ k : dualHexSubmodule,
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ q ∈ dualFreqSet N, w q a b * (G k (Φ q) a b - G k 0 a b) =
      ∑ q ∈ dualFreqSet N, (w q 0 0 + w q 1 1) *
        (eigVal1 (D (Φ q)) * (ψT k (eigVec1 (D (Φ q))) (Φ q) - ψT k (eigVec1 (D (Φ q))) 0) +
          eigVal2 (D (Φ q)) * (ψT k (eigVec2 (D (Φ q))) (Φ q) - ψT k (eigVec2 (D (Φ q))) 0)) :=
    fun k ↦ by
      let f₁ : R2 → R2 := fun ω ↦ Real.sqrt (gaussianFn α⁻¹ ((k : R2) + ω)) • ((k : R2) + ω)
      let f₀ : R2 → R2 := fun _ ↦ Real.sqrt (gaussianFn α⁻¹ ((k : R2) + 0)) • ((k : R2) + 0)
      have hf₁ : Measurable f₁ := ((Real.continuous_sqrt.comp (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add continuous_id).norm.pow 2)))).smul
          (continuous_const.add continuous_id)).measurable
      have hprod : ∀ (y : R2) (a b : Fin 2), (Real.sqrt (gaussianFn α⁻¹ y) • y) a *
          (Real.sqrt (gaussianFn α⁻¹ y) • y) b = gaussianFn α⁻¹ y * y a * y b := fun y a b ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination y a * y b *
          Real.mul_self_sqrt (show 0 ≤ gaussianFn α⁻¹ y by rw [gaussianFn_def]; positivity)
      rw [show (∑ a : Fin 2, ∑ b : Fin 2,
            ∑ q ∈ dualFreqSet N, w q a b * (G k (Φ q) a b - G k 0 a b)) =
          (∑ a : Fin 2, ∑ b : Fin 2, signedIntegral (Cs.entry a b) (fun ω ↦ f₁ ω a * f₁ ω b)) -
            (∑ a : Fin 2, ∑ b : Fin 2, signedIntegral (Cs.entry a b) (fun ω ↦ f₀ ω a * f₀ ω b)) by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          have h1 := coord_prod_meas_bdd hf₁ (hgauss_bdd k) a b
          have h0 := coord_prod_meas_bdd measurable_const ⟨‖f₀ 0‖, fun _ ↦ le_rfl⟩ a b
          rw [signedIntegral_periodicSpectralMeasure hN p a b h1.1 h1.2,
            signedIntegral_periodicSpectralMeasure hN p a b h0.1 h0.2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [f₁, f₀, G]; rw [hprod, hprod]; ring,
        sum_signedIntegral_eq_integral_eig Cs f₁ hf₁ (hgauss_bdd k),
        sum_signedIntegral_eq_integral_eig Cs f₀ measurable_const ⟨‖f₀ 0‖, fun _ ↦ le_rfl⟩,
        integral_traceMeasure_periodicSpectralMeasure hN p,
        integral_traceMeasure_periodicSpectralMeasure hN p, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hisq : ∀ y v : R2, ⟪Real.sqrt (gaussianFn α⁻¹ y) • y, v⟫_ℝ ^ 2 =
          ⟪y, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖y‖ ^ 2) := fun y v ↦ by
        rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (by rw [gaussianFn_def]; positivity),
          gaussianFn_def, show -Real.pi * α⁻¹ * ‖y‖ ^ 2 = -(Real.pi / α) * ‖y‖ ^ 2 by ring]; ring
      dsimp only [f₁, f₀, ψT, D]; rw [hisq, hisq, hisq, hisq]; ring
  rw [hmain1, integral_traceMeasure_periodicSpectralMeasure hN p]; congr 1
  simp_rw [hk_step]
  have hs_ev : ∀ (ω v : R2) (c : ℝ), Summable fun k : dualHexSubmodule ↦
      c * (ψT k v ω - ψT k v 0) := fun ω v c ↦
    ((summable_psiDualSum_term hα v ω).sub (summable_psiDualSum_term hα v 0)).mul_left c
  rw [Summable.tsum_finsetSum fun q _ ↦ ((hs_ev (Φ q) _ _).add (hs_ev (Φ q) _ _)).mul_left _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set ω := Φ q; rw [tsum_mul_left]; congr 1
  rw [Summable.tsum_add (hs_ev ω _ _) (hs_ev ω _ _), tsum_mul_left, tsum_mul_left,
    Summable.tsum_sub (summable_psiDualSum_term hα _ ω) (summable_psiDualSum_term hα _ 0),
    Summable.tsum_sub (summable_psiDualSum_term hα _ ω) (summable_psiDualSum_term hα _ 0)]
  simp only [psiDualSum_def]; rfl

end MainLowPoisson

end Papers.arxiv_2511_03353
