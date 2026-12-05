module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.FourierSobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Poly-Harmonic / Fractional Laplacian Operator

This module formalizes the poly-harmonic / fractional Laplacian operator `𝔄 = (-Δ)^σ` on its dense
Fourier domain `D((-Δ)^σ) ⊆ L²(ℝ^d)` (`= H^{2σ}(ℝ^d)` for `σ ≥ 0`), its symmetry and linearity, and
its bridge at `σ = 1` to `-Δ` on Mathlib's `TemperedDistribution` under standard Lean axioms for
`arXiv:2509.24470v1`.

## Main declarations

* `fracLaplacianDom`, `mem_fracLaplacianDom_iff_memSobolevHs`, `dense_fracLaplacianDom`: dense
  domain `D((-Δ)^σ) ⊆ L²(ℝ^d)`.
* `fracLaplacian`, `unitaryFourier_fracLaplacian`, `inner_fracLaplacian`,
  `toTemperedDistribution_fracLaplacian_one`: the fractional Laplacian `(-Δ)^σ` on `D((-Δ)^σ)` and
  its distributional bridge to `-Δ` at `σ = 1`.

## Source correspondence

Formalizes the poly-harmonic operator `𝔄 = (-Δ)^σ` from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Dense domain and operator `𝔄 = (-Δ)^σ`: Section 1, lines 86 and 96; Section 2, line 162.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Filter Module
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology SchwartzMap
open scoped ComplexInnerProductSpace Laplacian

/-- Domain `D((-Δ)^σ) ⊆ L²(ℝ^d)` of the fractional Laplacian `(-Δ)^σ`. -/
def fracLaplacianDom (d : ℕ) (σ : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  carrier := {u | MemLp (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
    (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume}
  add_mem' {u v} hu hv := by
    have hae : (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
        (unitaryFourier d (u + v) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
        (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
          (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z) +
        (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
          (unitaryFourier d v : EuclideanSpace ℝ (Fin d) → ℂ) z) := by
      rw [map_add]
      filter_upwards [Lp.coeFn_add (unitaryFourier d u) (unitaryFourier d v)] with z hz
      simp only [hz, Pi.add_apply, smul_add]
    exact (hu.add hv).ae_eq hae.symm
  zero_mem' := by
    have hae : (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
        (unitaryFourier d 0 : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume] 0 := by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with z hz
      simp only [hz, Pi.zero_apply, smul_zero]
    exact (MemLp.zero).ae_eq hae.symm
  smul_mem' c {u} hu := by
    have hae : (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
        (unitaryFourier d (c • u) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
        c • (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
          (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z) := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (unitaryFourier d u)] with z hz
      rw [hz, Pi.smul_apply, smul_comm]; rfl
    exact (hu.const_smul c).ae_eq hae.symm

/-- Definitional unfolding of `fracLaplacianDom` carrier membership. -/
theorem mem_fracLaplacianDom_iff (d : ℕ) (σ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    u ∈ fracLaplacianDom d σ ↔
      MemLp (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
        (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume := by
  rw [fracLaplacianDom]; rfl

private lemma aestronglyMeasurable_weight_smul_unitaryFourier_op (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) volume := by
  have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ (s / 2) :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
      fun z ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  exact hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)

private lemma aestronglyMeasurable_norm_rpow_smul_unitaryFourier (d : ℕ) (σ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
      (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z) volume :=
  (continuous_norm.measurable.pow_const (2 * σ)).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable _)

/-- Every `u ∈ H^{2σ}(ℝ^d)` (`σ ≥ 0`) belongs to `D((-Δ)^σ)`. -/
theorem mem_fracLaplacianDom_of_memSobolevHs {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hu : MemSobolevHs d (2 * σ) u) :
    u ∈ fracLaplacianDom d σ := by
  rw [mem_fracLaplacianDom_iff]
  refine ((memSobolevHs_iff_memLp d (2 * σ) u).1 hu).of_le
    (aestronglyMeasurable_norm_rpow_smul_unitaryFourier d σ u) (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ (2 * σ) ≤ (1 + ‖z‖ ^ 2) ^ ((2 * σ) / 2) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_mul (norm_nonneg z), Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg ‖z‖) (le_add_of_nonneg_left zero_le_one) hσ
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- For `σ ≥ 0`, `D((-Δ)^σ) = H^{2σ}(ℝ^d)`. -/
theorem mem_fracLaplacianDom_iff_memSobolevHs {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    u ∈ fracLaplacianDom d σ ↔ MemSobolevHs d (2 * σ) u := by
  refine ⟨fun hu ↦ ?_, mem_fracLaplacianDom_of_memSobolevHs hσ⟩
  rw [mem_fracLaplacianDom_iff] at hu
  rw [memSobolevHs_iff_memLp]
  have hcomb : MemLp (fun z ↦ (2 ^ σ : ℝ) •
      ((unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z +
        (‖z‖ ^ (2 * σ) : ℝ) •
          (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z)) 2 volume :=
    ((Lp.memLp (unitaryFourier d u)).add hu).const_smul (2 ^ σ : ℝ)
  refine hcomb.of_le (aestronglyMeasurable_weight_smul_unitaryFourier_op d (2 * σ) u)
    (ae_of_all _ fun z ↦ ?_)
  have hadd : (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z +
      (‖z‖ ^ (2 * σ) : ℝ) • (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z =
      ((1 + ‖z‖ ^ (2 * σ) : ℝ)) •
        (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z := by
    rw [add_smul, one_smul]
  rw [hadd, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
    Real.norm_of_nonneg (by positivity), norm_smul,
    Real.norm_of_nonneg (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
  have hle : (1 + ‖z‖ ^ 2) ^ σ ≤ 2 ^ σ * (1 + ‖z‖ ^ (2 * σ)) := by
    have hpow : (‖z‖ ^ 2) ^ σ = ‖z‖ ^ (2 * σ) := by
      rw [← Real.rpow_two ‖z‖, ← Real.rpow_mul (norm_nonneg z), mul_comm 2 σ]
    rcases le_total (‖z‖ ^ 2) 1 with hz | hz
    · calc (1 + ‖z‖ ^ 2) ^ σ ≤ 2 ^ σ := Real.rpow_le_rpow (by positivity) (by linarith) hσ
        _ = 2 ^ σ * 1 := (mul_one _).symm
        _ ≤ 2 ^ σ * (1 + ‖z‖ ^ (2 * σ)) := by
            gcongr; linarith [Real.rpow_nonneg (norm_nonneg z) (2 * σ)]
    · calc (1 + ‖z‖ ^ 2) ^ σ ≤ (2 * ‖z‖ ^ 2) ^ σ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hσ
        _ = 2 ^ σ * ‖z‖ ^ (2 * σ) := by rw [Real.mul_rpow (by norm_num) (sq_nonneg ‖z‖), hpow]
        _ ≤ 2 ^ σ * (1 + ‖z‖ ^ (2 * σ)) := by gcongr; linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- For `σ ≥ 0`, the domain `D((-Δ)^σ)` is dense in `L²(ℝ^d; ℂ)`. -/
theorem dense_fracLaplacianDom {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    Dense (fracLaplacianDom d σ : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  have hsub : Set.range (fun φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ φ.toLp 2) ⊆
      (fracLaplacianDom d σ : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
    rintro _ ⟨φ, rfl⟩
    exact mem_fracLaplacianDom_of_memSobolevHs hσ (memSobolevHs_toLp_schwartz (2 * σ) φ)
  exact (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top).mono hsub

/-- The fractional Laplacian `𝔄 u = (-Δ)^σ u` on `D((-Δ)^σ) ⊆ L²(ℝ^d; ℂ)`. -/
def fracLaplacian (d : ℕ) (σ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hu : u ∈ fracLaplacianDom d σ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  unitaryFourierInv d ((mem_fracLaplacianDom_iff d σ u |>.1 hu).toLp _)

/-- Definitional expansion of `fracLaplacian`. -/
theorem fracLaplacian_def (d : ℕ) (σ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hu : u ∈ fracLaplacianDom d σ) :
    fracLaplacian d σ u hu =
      unitaryFourierInv d ((mem_fracLaplacianDom_iff d σ u |>.1 hu).toLp _) := by
  rw [fracLaplacian]

/-- Fourier-side characterization: `unitaryFourier d (fracLaplacian d σ u hu)` agrees almost
everywhere with `z ↦ ‖z‖ ^ (2 * σ) • unitaryFourier d u z`. -/
theorem unitaryFourier_fracLaplacian (d : ℕ) (σ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hu : u ∈ fracLaplacianDom d σ) :
    ⇑(unitaryFourier d (fracLaplacian d σ u hu)) =ᵐ[volume]
      fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
        (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z := by
  rw [fracLaplacian, unitaryFourier_unitaryFourierInv]
  exact ((mem_fracLaplacianDom_iff d σ u).1 hu).coeFn_toLp

/-- Uniqueness characterization of `fracLaplacian` on the Fourier side. -/
theorem eq_fracLaplacian_iff {d : ℕ} {σ : ℝ}
    {u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ fracLaplacianDom d σ) :
    v = fracLaplacian d σ u hu ↔
      ⇑(unitaryFourier d v) =ᵐ[volume]
        fun z ↦ (‖z‖ ^ (2 * σ) : ℝ) •
          (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z := by
  refine ⟨fun h ↦ h ▸ unitaryFourier_fracLaplacian d σ u hu, fun h ↦ ?_⟩
  apply (unitaryFourier d).injective; apply Lp.ext
  exact h.trans (unitaryFourier_fracLaplacian d σ u hu).symm

/-- Action of `fracLaplacian` on `0 : L²(ℝ^d; ℂ)`. -/
@[simp]
theorem fracLaplacian_zero (d : ℕ) (σ : ℝ) :
    fracLaplacian d σ 0 (fracLaplacianDom d σ).zero_mem = 0 := by
  rw [eq_comm, eq_fracLaplacian_iff (fracLaplacianDom d σ).zero_mem]
  simp only [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with z hz
  simp only [hz, Pi.zero_apply, smul_zero]

/-- Additivity of `fracLaplacian` on its domain. -/
theorem fracLaplacian_add (d : ℕ) (σ : ℝ)
    {u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ fracLaplacianDom d σ) (hv : v ∈ fracLaplacianDom d σ) :
    fracLaplacian d σ (u + v) ((fracLaplacianDom d σ).add_mem hu hv) =
      fracLaplacian d σ u hu + fracLaplacian d σ v hv := by
  apply (unitaryFourier d).injective; apply Lp.ext; rw [map_add]
  filter_upwards [unitaryFourier_fracLaplacian d σ (u + v) ((fracLaplacianDom d σ).add_mem hu hv),
    Lp.coeFn_add (unitaryFourier d (fracLaplacian d σ u hu))
      (unitaryFourier d (fracLaplacian d σ v hv)),
    unitaryFourier_fracLaplacian d σ u hu, unitaryFourier_fracLaplacian d σ v hv,
    Lp.coeFn_add (unitaryFourier d u) (unitaryFourier d v)] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, smul_add]

/-- Negation compatibility of `fracLaplacian` on its domain. -/
theorem fracLaplacian_neg (d : ℕ) (σ : ℝ)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hu : u ∈ fracLaplacianDom d σ) :
    fracLaplacian d σ (-u) ((fracLaplacianDom d σ).neg_mem hu) = -fracLaplacian d σ u hu := by
  apply (unitaryFourier d).injective; apply Lp.ext; rw [map_neg]
  filter_upwards [unitaryFourier_fracLaplacian d σ (-u) ((fracLaplacianDom d σ).neg_mem hu),
    Lp.coeFn_neg (unitaryFourier d (fracLaplacian d σ u hu)),
    unitaryFourier_fracLaplacian d σ u hu, Lp.coeFn_neg (unitaryFourier d u)] with z h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, map_neg, h4, Pi.neg_apply, smul_neg]

/-- Subtractivity of `fracLaplacian` on its domain. -/
theorem fracLaplacian_sub (d : ℕ) (σ : ℝ)
    {u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ fracLaplacianDom d σ) (hv : v ∈ fracLaplacianDom d σ) :
    fracLaplacian d σ (u - v) ((fracLaplacianDom d σ).sub_mem hu hv) =
      fracLaplacian d σ u hu - fracLaplacian d σ v hv := by
  apply (unitaryFourier d).injective; apply Lp.ext; rw [map_sub]
  filter_upwards [unitaryFourier_fracLaplacian d σ (u - v) ((fracLaplacianDom d σ).sub_mem hu hv),
    Lp.coeFn_sub (unitaryFourier d (fracLaplacian d σ u hu))
      (unitaryFourier d (fracLaplacian d σ v hv)),
    unitaryFourier_fracLaplacian d σ u hu, unitaryFourier_fracLaplacian d σ v hv,
    Lp.coeFn_sub (unitaryFourier d u) (unitaryFourier d v)] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, map_sub, h5, Pi.sub_apply, smul_sub]

/-- Complex scalar homogeneity of `fracLaplacian` on its domain. -/
theorem fracLaplacian_smul (d : ℕ) (σ : ℝ) (c : ℂ)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hu : u ∈ fracLaplacianDom d σ) :
    fracLaplacian d σ (c • u) ((fracLaplacianDom d σ).smul_mem c hu) =
      c • fracLaplacian d σ u hu := by
  apply (unitaryFourier d).injective; apply Lp.ext; rw [map_smul]
  filter_upwards [unitaryFourier_fracLaplacian d σ (c • u) ((fracLaplacianDom d σ).smul_mem c hu),
    Lp.coeFn_smul c (unitaryFourier d (fracLaplacian d σ u hu)),
    unitaryFourier_fracLaplacian d σ u hu, Lp.coeFn_smul c (unitaryFourier d u)] with z h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, map_smul, h4, Pi.smul_apply, smul_comm]

/-- At order `σ = 0`, `fracLaplacian` acts as the identity on `L²(ℝ^d; ℂ)`. -/
theorem fracLaplacian_order_zero (d : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hu : u ∈ fracLaplacianDom d 0) :
    fracLaplacian d 0 u hu = u := by
  rw [eq_comm, eq_fracLaplacian_iff hu]
  filter_upwards with z
  simp only [mul_zero, Real.rpow_zero, one_smul]

/-- Symmetry of `fracLaplacian` on `D((-Δ)^σ)`: `⟪(-Δ)^σ u, v⟫ = ⟪u, (-Δ)^σ v⟫`. -/
theorem inner_fracLaplacian (d : ℕ) (σ : ℝ)
    {u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ fracLaplacianDom d σ) (hv : v ∈ fracLaplacianDom d σ) :
    inner ℂ (fracLaplacian d σ u hu) v = inner ℂ u (fracLaplacian d σ v hv) := by
  rw [← inner_unitaryFourier d (fracLaplacian d σ u hu) v,
    ← inner_unitaryFourier d u (fracLaplacian d σ v hv), L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unitaryFourier_fracLaplacian d σ u hu,
    unitaryFourier_fracLaplacian d σ v hv] with z h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- At order `σ = 1`, `fracLaplacian` agrees as a tempered distribution with `-Δ`. -/
theorem toTemperedDistribution_fracLaplacian_one (d : ℕ)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hu : u ∈ fracLaplacianDom d 1) :
    (fracLaplacian d 1 u hu : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
      -Δ (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  suffices hF :
      𝓕 ((fracLaplacian d 1 u hu : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
        𝓕 (-Δ (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) by
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ hF
  rw [Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourier_neg,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply,
    ← Complex.coe_smul, FourierTransform.fourier_smul,
    FourierTransform.fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq]
  ext φ
  have htemp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth := by fun_prop
  rw [Lp.toTemperedDistribution_apply, neg_apply,
    smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply htemp]
  let Fu := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ u
  let FLu := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
    (fracLaplacian d 1 u hu)
  have hqmp := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) Real.two_pi_pos.ne'
  have hae : (FLu : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • Fu ξ) := by
    filter_upwards [hqmp.ae_eq_comp (coeFn_unitaryFourier d (fracLaplacian d 1 u hu)),
      hqmp.ae_eq_comp (coeFn_unitaryFourier d u),
      hqmp.ae_eq_comp (unitaryFourier_fracLaplacian d 1 u hu)] with ξ h1 h2 h3
    simp only [Function.comp_apply, inv_smul_smul₀ Real.two_pi_pos.ne'] at h1 h2 h3
    have hpow : (‖(2 * Real.pi) • ξ‖ ^ (2 * (1 : ℝ)) : ℝ) = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      rw [mul_one, Real.rpow_two, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
    have h_eq : (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) • FLu ξ =
        (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
          ((2 * Real.pi) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • Fu ξ)) := by
      dsimp only [Fu]
      rw [← h1, h3, h2, hpow, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    simp only [Complex.real_smul] at h_eq
    have hne : ((((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero d (Real.sqrt_pos.2 Real.two_pi_pos).ne'))
    simpa [Complex.real_smul, mul_assoc] using mul_left_cancel₀ hne h_eq
  have hae' : (fun ξ ↦ φ ξ • (𝓕 (fracLaplacian d 1 u hu) : Lp ℂ 2 volume) ξ) =ᵐ[volume]
      fun ξ ↦ -(((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        (φ ξ • (Complex.ofReal (‖ξ‖ ^ 2) • (𝓕 u : Lp ℂ 2 volume) ξ))) := by
    filter_upwards [hae] with ξ hξ
    change φ ξ • FLu ξ = _
    rw [hξ]
    change φ ξ • ((2 * Real.pi) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • (𝓕 u : Lp ℂ 2 volume) ξ)) = _
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, smul_eq_mul]
    ring
  rw [integral_congr_ae hae', integral_neg, integral_const_mul, smul_eq_mul]

end Papers.arxiv_2509_24470

end
