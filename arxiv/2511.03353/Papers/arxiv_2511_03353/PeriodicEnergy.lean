module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Periodic Perturbations, Discrete Fourier Analysis, Density `1`, and Periodic Energy

Discrete torus representatives and dual frequencies for `N A₂`-periodic perturbations of the
covolume-1 hexagonal lattice `A₂`, discrete Fourier transform and Plancherel identity, relative
displacement measures `Q_x`, density `1` (`eq:density`), and periodic energy formulas
(including Lemma 2.2 `eq:Ef_Periodic`). The periodic `2`-design inequality (Proposition 2.6)
and first-shell control `FS(p)` (Claim 3.6) live in `PeriodicDesign.lean`.

## Main declarations

- **Discrete torus & DFT**: `hexPoint`, `periodFundDomain`, `card_periodFundDomain`,
  `existsUnique_mem_periodFundDomain_sub_mem`, `sum_periodFundDomain_add_right`, `dualFreqSet`,
  `card_dualFreqSet`, `dualFreqSet_mem_scale_dual`, `sum_dualFreqSet_cexp_sub`, `latticeDFT`,
  `latticeDFT_shift`, `latticeDFT_plancherel`, `perturbationDFT`, `plancherel_perturbation_diff`,
  `plancherel_perturbation_inner_diff`.
- **Relative displacement measure**: `relDispMeasure`, `isProbabilityMeasure_relDispMeasure`,
  `isFiniteMeasure_relDispMeasure`, `integral_relDispMeasure`, `relDispMeasure_zero`,
  `sum_periodFundDomain_sub_eq_zero`, `relDispMeasure_centered`, `integral_relDispMeasure_neg`,
  `relDispMeasure_support_le`.
- **Density 1 & periodic energy**: `hexSubmodule_inter_ball_finite`, `hexSubmodule_coset_density`,
  `perturbedLattice_density_one`, `summable_integral_relDispMeasure_of_periodic`,
  `tendsto_ballEnergy_of_periodic`, `configEnergy_perturbedLattice_of_periodic`,
  `summable_gaussianPot_hexSubmodule`, `gaussianEnergy_perturbedLattice_of_periodic`,
  `gaussianEnergy_hexSubmodule`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- `eq:density`: `hexSubmodule_coset_density`, `perturbedLattice_density_one`.
- `sec:conventionFourier`, `Fourier_Lattice`, `eq:Plancherel`: `periodFundDomain`, `dualFreqSet`,
  `latticeDFT`, `latticeDFT_plancherel`.
- `def:Px`, `rem:alwayscentered`, `eq:QxProbabilistic`: `relDispMeasure`, `relDispMeasure_centered`.
- Lemma 2.2 (`eq:Ef_Periodic`): `configEnergy_perturbedLattice_of_periodic`,
  `gaussianEnergy_perturbedLattice_of_periodic`, `gaussianEnergy_hexSubmodule`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise

/-! ### Section 1: Discrete torus, DFT, and Plancherel identity -/

section DiscreteFourier

/-- Lattice point `a • σ + b • τ` in `hexSubmodule`. -/
noncomputable def hexPoint (a b : ℤ) : hexSubmodule :=
  ⟨a • hexSigma + b • hexTau, mem_hexSubmodule_iff.mpr ⟨![a, b], rfl⟩⟩

theorem hexPoint_def (a b : ℤ) :
    hexPoint a b = ⟨a • hexSigma + b • hexTau, mem_hexSubmodule_iff.mpr ⟨![a, b], rfl⟩⟩ := by rfl

theorem hexPoint_injective {a₁ b₁ a₂ b₂ : ℤ} (h : hexPoint a₁ b₁ = hexPoint a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hrepr : ∀ (a b : ℤ) (i : Fin 2), hexBasis.repr (a • hexSigma + b • hexTau) i =
      if i = 0 then (a : ℝ) else (b : ℝ) := fun a b i ↦ by
    rw [map_add, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← hexBasis_zero,
      ← hexBasis_one]
    simp only [Finsupp.coe_add, Pi.add_apply, map_smul, Module.Basis.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hcoe := congrArg (fun u : hexSubmodule ↦ hexBasis.repr (u : EuclideanSpace ℝ (Fin 2))) h
  have h0 : hexBasis.repr (a₁ • hexSigma + b₁ • hexTau) 0 =
      hexBasis.repr (a₂ • hexSigma + b₂ • hexTau) 0 := congrFun (congrArg DFunLike.coe hcoe) 0
  have h1 : hexBasis.repr (a₁ • hexSigma + b₁ • hexTau) 1 =
      hexBasis.repr (a₂ • hexSigma + b₂ • hexTau) 1 := congrFun (congrArg DFunLike.coe hcoe) 1
  rw [hrepr, hrepr] at h0 h1
  exact ⟨by simpa using h0, by simpa [show (1 : Fin 2) ≠ 0 by decide] using h1⟩

theorem hexPoint_surjective : Function.Surjective (fun p : ℤ × ℤ ↦ hexPoint p.1 p.2) := by
  intro x; rcases mem_hexSubmodule_iff.mp x.2 with ⟨z, hz⟩; exact ⟨(z 0, z 1), Subtype.ext hz⟩

theorem hexPoint_add (a₁ b₁ a₂ b₂ : ℤ) :
    hexPoint a₁ b₁ + hexPoint a₂ b₂ = hexPoint (a₁ + a₂) (b₁ + b₂) :=
  Subtype.ext (by
    change (a₁ • hexSigma + b₁ • hexTau) + (a₂ • hexSigma + b₂ • hexTau) =
      (a₁ + a₂) • hexSigma + (b₁ + b₂) • hexTau
    rw [add_zsmul, add_zsmul]; abel)

theorem hexPoint_nsmul (N : ℕ) (a b : ℤ) :
    N • hexPoint a b = hexPoint ((N : ℤ) * a) ((N : ℤ) * b) :=
  Subtype.ext (by
    change N • (a • hexSigma + b • hexTau) = ((N : ℤ) * a) • hexSigma + ((N : ℤ) * b) • hexTau
    rw [smul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul])

/-- Canonical representatives `{i • σ + j • τ | 0 ≤ i, j < N}` of the discrete torus
`A₂ / (N A₂)`. -/
noncomputable def periodFundDomain (N : ℕ) : Finset hexSubmodule :=
  ((Finset.range N) ×ˢ (Finset.range N)).image (fun p : ℕ × ℕ ↦ hexPoint (p.1 : ℤ) (p.2 : ℤ))

theorem periodFundDomain_def (N : ℕ) :
    periodFundDomain N = ((Finset.range N) ×ˢ (Finset.range N)).image (fun p : ℕ × ℕ ↦
      ⟨(p.1 : ℤ) • hexSigma + (p.2 : ℤ) • hexTau,
        mem_hexSubmodule_iff.mpr ⟨![(p.1 : ℤ), (p.2 : ℤ)], rfl⟩⟩) := by rfl

private lemma mem_periodFundDomain_iff {N : ℕ} {x : hexSubmodule} :
    x ∈ periodFundDomain N ↔ ∃ i < N, ∃ j < N, x = hexPoint (i : ℤ) (j : ℤ) := by
  simp only [periodFundDomain, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ ↦ ⟨i, hi, j, hj, h.symm⟩,
    fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, ⟨hi, hj⟩, h.symm⟩⟩

/-- The fundamental domain `periodFundDomain N` of `A₂ / (N A₂)` has cardinality `N ^ 2`. -/
@[simp]
theorem card_periodFundDomain (N : ℕ) : (periodFundDomain N).card = N ^ 2 := by
  rw [periodFundDomain, Finset.card_image_of_injective]
  · simp [sq]
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; obtain ⟨hi, hj⟩ := hexPoint_injective h
    exact Prod.ext (Int.ofNat.inj hi) (Int.ofNat.inj hj)

/-- Every lattice vector `x ∈ A₂` has a unique representative `y ∈ periodFundDomain N` modulo
`N A₂`. -/
theorem existsUnique_mem_periodFundDomain_sub_mem (N : ℕ) (hN : 0 < N) (x : hexSubmodule) :
    ∃! y, y ∈ periodFundDomain N ∧ ∃ z : hexSubmodule, x = y + N • z := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hexPoint_surjective x
  have hNZ : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  let r₀ := (a % (N : ℤ)).toNat; let r₁ := (b % (N : ℤ)).toNat
  have hr₀ : (r₀ : ℤ) = a % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hNZ.ne')
  have hr₁ : (r₁ : ℤ) = b % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hNZ.ne')
  refine ⟨hexPoint (r₀ : ℤ) (r₁ : ℤ),
    ⟨mem_periodFundDomain_iff.mpr ⟨r₀, by have := Int.emod_lt_of_pos a hNZ; omega,
      r₁, by have := Int.emod_lt_of_pos b hNZ; omega, rfl⟩,
      ⟨hexPoint (a / (N : ℤ)) (b / (N : ℤ)), by
        rw [hexPoint_nsmul, hexPoint_add, hr₀, hr₁, Int.emod_add_mul_ediv,
          Int.emod_add_mul_ediv]⟩⟩, ?_⟩
  rintro y ⟨hy, z, hxz⟩
  rcases mem_periodFundDomain_iff.mp hy with ⟨i, hi, j, hj, rfl⟩
  obtain ⟨⟨q₀, q₁⟩, rfl⟩ := hexPoint_surjective z
  rw [hexPoint_nsmul, hexPoint_add] at hxz
  obtain ⟨ha, hb⟩ := hexPoint_injective hxz; dsimp only at ha hb
  congr 1 <;> [rw [hr₀, ha]; rw [hr₁, hb]] <;>
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Shift invariance of sums over `periodFundDomain N` for `N A₂`-periodic functions. -/
theorem sum_periodFundDomain_add_right {α : Type*} [AddCommMonoid α] {N : ℕ} (hN : 0 < N)
    {g : hexSubmodule → α} (hg : ∀ x y : hexSubmodule, g (x + N • y) = g x) (s : hexSubmodule) :
    ∑ x' ∈ periodFundDomain N, g (x' + s) = ∑ x' ∈ periodFundDomain N, g x' := by
  have hrep : ∀ x' : hexSubmodule, ∃ y ∈ periodFundDomain N, ∃ z : hexSubmodule,
      x' + s = y + N • z := fun x' ↦ by
    obtain ⟨y, hy, _⟩ := existsUnique_mem_periodFundDomain_sub_mem N hN (x' + s)
    exact ⟨y, hy.1, hy.2⟩
  choose φ hφ_mem hφ_eq using hrep
  refine Finset.sum_bij (fun x' _ ↦ φ x') (fun x' _ ↦ hφ_mem x') ?_ ?_
    (fun x' _ ↦ by obtain ⟨z, hz⟩ := hφ_eq x'; rw [hz, hg])
  · intro x₁ hx₁ x₂ hx₂ hφ; obtain ⟨z₁, hz₁⟩ := hφ_eq x₁; obtain ⟨z₂, hz₂⟩ := hφ_eq x₂
    have h1 : x₁ + s = x₂ + s + N • (z₁ - z₂) := by rw [hz₁, hz₂, hφ, smul_sub]; abel
    exact (existsUnique_mem_periodFundDomain_sub_mem N hN x₁).unique ⟨hx₁, 0, by simp⟩
      ⟨hx₂, z₁ - z₂, add_right_cancel (by simpa [add_assoc, add_comm s] using h1)⟩
  · intro y hy
    obtain ⟨x', ⟨hx', z, hzx⟩, _⟩ := existsUnique_mem_periodFundDomain_sub_mem N hN (y - s)
    refine ⟨x', hx', ?_⟩
    have hxs : x' + s = y + N • (-z) := by
      rw [smul_neg]; have h1 := congrArg (· + s) hzx
      simp only [sub_add_cancel] at h1; rw [h1]; abel
    obtain ⟨z', hz'⟩ := hφ_eq x'
    exact (existsUnique_mem_periodFundDomain_sub_mem N hN (x' + s)).unique
      ⟨hφ_mem x', z', hz'⟩ ⟨hy, -z, hxs⟩

private noncomputable def dualFreqPoint (N : ℕ) (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((i : ℝ) / (N : ℝ)) • planarRot90 hexSigma + ((j : ℝ) / (N : ℝ)) • planarRot90 hexTau

private lemma dualFreqPoint_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (fun p : ℕ × ℕ ↦ dualFreqPoint N p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτ := congrArg (fun v ↦ ⟪v, hexTau⟫_ℝ) h
  have hσ := congrArg (fun v ↦ ⟪v, hexSigma⟫_ℝ) h
  simp only [dualFreqPoint, inner_add_left, real_inner_smul_left,
    inner_planarRot90_hexSigma_hexTau, inner_planarRot90_hexTau_hexSigma, inner_planarRot90_self,
    mul_one, mul_zero, mul_neg, add_zero, zero_add, neg_inj, div_left_inj₀ hNR,
    Nat.cast_inj] at hτ hσ
  exact Prod.ext hτ hσ

/-- Canonical dual frequency grid `((i / N) • R₉₀ σ + (j / N) • R₉₀ τ)` representing
`(1 / N) Â₂ / Â₂`. -/
noncomputable def dualFreqSet (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((Finset.range N) ×ˢ (Finset.range N)).image (fun p : ℕ × ℕ ↦ dualFreqPoint N p.1 p.2)

theorem dualFreqSet_def (N : ℕ) :
    dualFreqSet N = ((Finset.range N) ×ˢ (Finset.range N)).image (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) / (N : ℝ)) • planarRot90 hexSigma +
        ((p.2 : ℝ) / (N : ℝ)) • planarRot90 hexTau) := by rfl

/-- The dual frequency set `dualFreqSet N` has cardinality `N ^ 2` for `N > 0`. -/
@[simp]
theorem card_dualFreqSet {N : ℕ} (hN : 0 < N) : (dualFreqSet N).card = N ^ 2 := by
  rw [dualFreqSet, Finset.card_image_of_injective _ (dualFreqPoint_injective hN)]; simp [sq]

/-- Every frequency `k ∈ dualFreqSet N` satisfies `N • k ∈ dualHexSubmodule`. -/
theorem dualFreqSet_mem_scale_dual {N : ℕ} (hN : 0 < N) {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ dualFreqSet N) : (N : ℝ) • k ∈ dualHexSubmodule := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [dualFreqSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hk
  rcases hk with ⟨i, j, _, rfl⟩
  rw [mem_dualHexSubmodule_iff, dualFreqPoint, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hNR, mul_div_cancel₀ _ hNR, map_add, map_smul, map_smul,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    mem_hexSubmodule_iff]
  exact ⟨![(i : ℤ), (j : ℤ)], by simp [← Int.cast_smul_eq_zsmul ℝ]⟩

private lemma inner_hexPoint_dualFreqPoint (N : ℕ) (a b : ℤ) (i j : ℕ) :
    ⟪(hexPoint a b : EuclideanSpace ℝ (Fin 2)), dualFreqPoint N i j⟫_ℝ =
      (b : ℝ) * ((i : ℝ) / (N : ℝ)) - (a : ℝ) * ((j : ℝ) / (N : ℝ)) := by
  change ⟪a • hexSigma + b • hexTau,
    ((i : ℝ) / (N : ℝ)) • planarRot90 hexSigma + ((j : ℝ) / (N : ℝ)) • planarRot90 hexTau⟫_ℝ = _
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (planarRot90 hexSigma) hexSigma, inner_planarRot90_self,
    real_inner_comm (planarRot90 hexTau) hexTau, inner_planarRot90_self,
    real_inner_comm (planarRot90 hexSigma) hexTau, inner_planarRot90_hexSigma_hexTau,
    real_inner_comm (planarRot90 hexTau) hexSigma, inner_planarRot90_hexTau_hexSigma]; ring

private lemma geom_sum_root_unity {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : -((N : ℤ)) < m) (hm' : m < (N : ℤ)) :
    ∑ i ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * ((i : ℂ) / (N : ℂ)))) =
      if m = 0 then (N : ℂ) else 0 := by
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ)))
    simp_rw [show ∀ i : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * ((i : ℂ) / (N : ℂ)))) = ω ^ i from
      fun i ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hω_ne : ω ≠ 1 := by
      intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (m : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
      have hmulZ : m = k * (N : ℤ) := by exact_mod_cast (div_eq_iff hNC).mp hdiv
      have hk0 : k = 0 := by nlinarith
      exact h0 (by rw [hmulZ, hk0, zero_mul])
    rw [geom_sum_eq hω_ne, show ω ^ N = 1 by
      rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ))) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNC], Complex.exp_int_mul_two_pi_mul_I],
      sub_self, zero_div]

/-- Discrete orthogonality of Fourier characters over `dualFreqSet N`. -/
theorem sum_dualFreqSet_cexp_sub {N : ℕ} (hN : 0 < N) {x y : hexSubmodule}
    (hx : x ∈ periodFundDomain N) (hy : y ∈ periodFundDomain N) :
    ∑ k ∈ dualFreqSet N,
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪(x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) =
      if x = y then ((N : ℂ) ^ 2) else 0 := by
  rcases mem_periodFundDomain_iff.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_periodFundDomain_iff.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rw [dualFreqSet, Finset.sum_image (fun p _ q _ h ↦ dualFreqPoint_injective hN h),
    Finset.sum_product]
  have hsub : (hexPoint (a₁ : ℤ) (b₁ : ℤ) : EuclideanSpace ℝ (Fin 2)) -
      (hexPoint (a₂ : ℤ) (b₂ : ℤ) : EuclideanSpace ℝ (Fin 2)) =
      (hexPoint ((a₁ : ℤ) - (a₂ : ℤ)) ((b₁ : ℤ) - (b₂ : ℤ)) : EuclideanSpace ℝ (Fin 2)) := by
    change ((a₁ : ℤ) • hexSigma + (b₁ : ℤ) • hexTau) - ((a₂ : ℤ) • hexSigma + (b₂ : ℤ) • hexTau) =
      ((a₁ : ℤ) - (a₂ : ℤ)) • hexSigma + ((b₁ : ℤ) - (b₂ : ℤ)) • hexTau
    rw [sub_zsmul, sub_zsmul]; abel
  have hfac : ∀ i j : ℕ, Complex.exp (2 * Real.pi * Complex.I *
      (⟪(hexPoint (a₁ : ℤ) (b₁ : ℤ) : EuclideanSpace ℝ (Fin 2)) -
        (hexPoint (a₂ : ℤ) (b₂ : ℤ) : EuclideanSpace ℝ (Fin 2)),
        dualFreqPoint N i j⟫_ℝ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((b₁ : ℤ) - (b₂ : ℤ) : ℤ) : ℂ) * ((i : ℂ) / (N : ℂ)))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((a₂ : ℤ) - (a₁ : ℤ) : ℤ) : ℂ) * ((j : ℂ) / (N : ℂ)))) := fun i j ↦ by
    rw [hsub, inner_hexPoint_dualFreqPoint, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul,
    geom_sum_root_unity hN (m := (b₁ : ℤ) - (b₂ : ℤ)) (by omega) (by omega),
    geom_sum_root_unity hN (m := (a₂ : ℤ) - (a₁ : ℤ)) (by omega) (by omega)]
  by_cases heq : hexPoint (a₁ : ℤ) (b₁ : ℤ) = hexPoint (a₂ : ℤ) (b₂ : ℤ)
  · obtain ⟨ha, hb⟩ := hexPoint_injective heq; simp [ha, hb, sq]
  · have hne : (b₁ : ℤ) - (b₂ : ℤ) ≠ 0 ∨ (a₂ : ℤ) - (a₁ : ℤ) ≠ 0 := by
      by_contra h; push Not at h
      exact heq (by rw [show (a₁ : ℤ) = (a₂ : ℤ) by omega, show (b₁ : ℤ) = (b₂ : ℤ) by omega])
    rcases hne with hne | hne <;> simp [heq, hne]

/-- Discrete Fourier transform `ĝ(k) = (1 / N²) ∑_{x' ∈ A₂ / N A₂} g(x') e^{-2π i ⟪x', k⟫}` of an
`N A₂`-periodic function `g : A₂ → ℂ`. -/
noncomputable def latticeDFT (N : ℕ) (g : hexSubmodule → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
    g x' * Complex.exp (-2 * Real.pi * Complex.I * (⟪(x' : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ))

theorem latticeDFT_def (N : ℕ) (g : hexSubmodule → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    latticeDFT N g k = ((N : ℂ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
      g x' * Complex.exp (-2 * Real.pi * Complex.I *
        (⟪(x' : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) := by rfl

private lemma cexp_neg_two_pi_I_nsmul_eq_one {N : ℕ} (hN : 0 < N)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ dualFreqSet N) (y : hexSubmodule) :
    Complex.exp (-2 * Real.pi * Complex.I *
      (⟪((N • y : hexSubmodule) : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp (dualFreqSet_mem_scale_dual hN hk)
    (y : EuclideanSpace ℝ (Fin 2)) y.2
  have hinner : ⟪((N • y : hexSubmodule) : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ = (m : ℝ) := by
    rw [show ((N • y : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) =
      (N : ℝ) • (y : EuclideanSpace ℝ (Fin 2)) by simp [Nat.cast_smul_eq_nsmul],
      real_inner_smul_left, ← real_inner_smul_right, real_inner_comm]; exact hm
  rw [hinner, show -2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) =
    ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Shift property of the discrete Fourier transform: translating `g` by `s ∈ A₂` multiplies
`latticeDFT N g k` by `exp (2 π i ⟪s, k⟫)`. -/
theorem latticeDFT_shift {N : ℕ} (hN : 0 < N) {g : hexSubmodule → ℂ}
    (hg : ∀ x y : hexSubmodule, g (x + N • y) = g x)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ dualFreqSet N) (s : hexSubmodule) :
    latticeDFT N (fun x ↦ g (x + s)) k =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(s : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) *
        latticeDFT N g k := by
  rw [latticeDFT_def, latticeDFT_def]
  let h : hexSubmodule → ℂ := fun x ↦
    g x * Complex.exp (-2 * Real.pi * Complex.I * (⟪(x : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ))
  have hper : ∀ x y : hexSubmodule, h (x + N • y) = h x := fun x y ↦ by
    dsimp only [h]
    rw [hg x y, Submodule.coe_add, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add,
      cexp_neg_two_pi_I_nsmul_eq_one hN hk y, mul_one]
  have hfac : ∑ x' ∈ periodFundDomain N, g (x' + s) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪(x' : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(s : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) *
      ∑ x' ∈ periodFundDomain N, h (x' + s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_; dsimp only [h]
    rw [Submodule.coe_add, inner_add_left, Complex.ofReal_add, mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hfac, sum_periodFundDomain_add_right hN hper s]; ring

/-- Plancherel identity (`eq:Plancherel`) on the discrete torus `A₂ / N A₂`. -/
theorem latticeDFT_plancherel {N : ℕ} (hN : 0 < N) (g : hexSubmodule → ℂ) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖g x'‖ ^ 2 =
      ∑ k ∈ dualFreqSet N, ‖latticeDFT N g k‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let c : ℂ := ((N : ℂ) ^ 2)⁻¹
  let e : hexSubmodule → EuclideanSpace ℝ (Fin 2) → ℂ := fun x k ↦
    Complex.exp (-2 * Real.pi * Complex.I * (⟪(x : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ))
  have he_prod : ∀ x y k, e x k * starRingEnd ℂ (e y k) =
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪(y : EuclideanSpace ℝ (Fin 2)) - (x : EuclideanSpace ℝ (Fin 2)), k⟫_ℝ : ℂ)) :=
    fun x y k ↦ by
      dsimp only [e]
      rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
  have hN4 : c * c * ((N : ℂ) ^ 2) = c := by
    have hNC : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
    dsimp only [c]; field_simp [hNC]
  have hC : (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖g x'‖ ^ 2 : ℂ) =
      (∑ k ∈ dualFreqSet N, ‖latticeDFT N g k‖ ^ 2 : ℂ) := by
    calc (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖g x'‖ ^ 2 : ℂ)
        = c * ∑ x' ∈ periodFundDomain N, g x' * starRingEnd ℂ (g x') := by
            push_cast; congr 1
            exact Finset.sum_congr rfl fun x' _ ↦ by simpa using hnorm_sq (g x')
      _ = c * c * ∑ x' ∈ periodFundDomain N, ∑ y' ∈ periodFundDomain N,
            (g x' * starRingEnd ℂ (g y')) * (if x' = y' then ((N : ℂ) ^ 2) else 0) := by
            have hin : ∀ x' ∈ periodFundDomain N, ∑ y' ∈ periodFundDomain N,
                (g x' * starRingEnd ℂ (g y')) * (if x' = y' then ((N : ℂ) ^ 2) else 0) =
                g x' * starRingEnd ℂ (g x') * ((N : ℂ) ^ 2) := fun x' hx' ↦ by simp [mul_ite, hx']
            rw [Finset.sum_congr rfl hin, ← Finset.sum_mul]
            linear_combination (∑ x' ∈ periodFundDomain N, g x' * starRingEnd ℂ (g x')) * hN4.symm
      _ = ∑ k ∈ dualFreqSet N, (c * ∑ x' ∈ periodFundDomain N, g x' * e x' k) *
            starRingEnd ℂ (c * ∑ y' ∈ periodFundDomain N, g y' * e y' k) := by
            have hstep : ∑ x' ∈ periodFundDomain N, ∑ y' ∈ periodFundDomain N,
                (g x' * starRingEnd ℂ (g y')) * (if x' = y' then ((N : ℂ) ^ 2) else 0) =
                ∑ k ∈ dualFreqSet N, ∑ x' ∈ periodFundDomain N, ∑ y' ∈ periodFundDomain N,
                  (g x' * e x' k) * starRingEnd ℂ (g y' * e y' k) := by
              conv_rhs => rw [Finset.sum_comm]; arg 2; ext x'; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x' hx' ↦ Finset.sum_congr rfl fun y' hy' ↦ ?_
              have hdelta : (if x' = y' then ((N : ℂ) ^ 2) else 0) =
                  ∑ k ∈ dualFreqSet N, e x' k * starRingEnd ℂ (e y' k) := by
                simp_rw [he_prod]; rw [sum_dualFreqSet_cexp_sub hN hy' hx']
                by_cases hxy : x' = y' <;> simp [hxy, eq_comm]
              rw [hdelta, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
            rw [hstep, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, show starRingEnd ℂ c = c by simp [c], map_sum, ← Finset.sum_mul_sum]; ring
      _ = (∑ k ∈ dualFreqSet N, ‖latticeDFT N g k‖ ^ 2 : ℂ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              have h := (hnorm_sq (latticeDFT N g k)).symm; rw [Complex.ofReal_pow] at h
              simpa only [latticeDFT_def, c, e] using h
  exact_mod_cast hC

/-- Componentwise discrete Fourier transform `p̂(k) ∈ ℂ²` of a perturbation `p : A₂ → ℝ²`. -/
noncomputable def perturbationDFT (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun a ↦ latticeDFT N (fun x ↦ (p x a : ℂ)) k

theorem perturbationDFT_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    perturbationDFT N p k a = latticeDFT N (fun x ↦ (p x a : ℂ)) k := by rfl

private lemma latticeDFT_sub (N : ℕ) (g₁ g₂ : hexSubmodule → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    latticeDFT N (fun x ↦ g₁ x - g₂ x) k = latticeDFT N g₁ k - latticeDFT N g₂ k := by
  simp only [latticeDFT_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

private lemma latticeDFT_const_mul (N : ℕ) (c : ℂ) (g : hexSubmodule → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    latticeDFT N (fun x ↦ c * g x) k = c * latticeDFT N g k := by
  simp only [latticeDFT_def, mul_assoc, ← Finset.mul_sum]; ring

private lemma latticeDFT_add (N : ℕ) (g₁ g₂ : hexSubmodule → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    latticeDFT N (fun x ↦ g₁ x + g₂ x) k = latticeDFT N g₁ k + latticeDFT N g₂ k := by
  simp only [latticeDFT_def, add_mul, Finset.sum_add_distrib, mul_add]

private lemma norm_cexp_pos_sub_one_sq (s k : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪s, k⟫_ℝ : ℂ)) - 1‖ ^ 2 = shellCosWeight s k := by
  have h := shellCosWeight_eq_norm_cexp_sub_one_sq (-s) k
  rw [shellCosWeight_neg_left, real_inner_comm] at h
  rw [h]; congr 2; simp only [inner_neg_left, Complex.ofReal_neg]; ring_nf

/-- Plancherel identity (`Planche1`) for relative displacements `p(x' + s) - p(x')`. -/
theorem plancherel_perturbation_diff {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (s : hexSubmodule) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖p (x' + s) - p x'‖ ^ 2 =
      ∑ k ∈ dualFreqSet N, shellCosWeight (s : EuclideanSpace ℝ (Fin 2)) k *
        (‖perturbationDFT N p k 0‖ ^ 2 + ‖perturbationDFT N p k 1‖ ^ 2) := by
  have hnorm : ∀ x' : hexSubmodule, ‖p (x' + s) - p x'‖ ^ 2 =
      ‖((p (x' + s) 0 : ℂ) - (p x' 0 : ℂ))‖ ^ 2 + ‖((p (x' + s) 1 : ℂ) - (p x' 1 : ℂ))‖ ^ 2 := by
    intro x'; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real]
  simp_rw [hnorm, Finset.sum_add_distrib, mul_add]
  have hcomp : ∀ a : Fin 2, ((N : ℝ) ^ 2)⁻¹ *
      ∑ x' ∈ periodFundDomain N, ‖(p (x' + s) a : ℂ) - (p x' a : ℂ)‖ ^ 2 = ∑ k ∈ dualFreqSet N,
        shellCosWeight (s : EuclideanSpace ℝ (Fin 2)) k * ‖perturbationDFT N p k a‖ ^ 2 := by
    intro a; let ga : hexSubmodule → ℂ := fun x ↦ (p x a : ℂ)
    have hper : ∀ x y : hexSubmodule, ga (x + N • y) = ga x := fun x y ↦ by dsimp [ga]; rw [hp x y]
    change ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖ga (x' + s) - ga x'‖ ^ 2 = _
    rw [latticeDFT_plancherel hN (fun x ↦ ga (x + s) - ga x)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [latticeDFT_sub, latticeDFT_shift hN hper hk s, ← sub_one_mul, norm_mul, mul_pow,
      norm_cexp_pos_sub_one_sq, perturbationDFT_def]
  rw [hcomp 0, hcomp 1, ← Finset.sum_add_distrib]

/-- Plancherel identity (`Planche2`) for directional relative displacements
`⟪s, p(x' + s) - p(x')⟫`. -/
theorem plancherel_perturbation_inner_diff {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (s : hexSubmodule) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
        ⟪(s : EuclideanSpace ℝ (Fin 2)), p (x' + s) - p x'⟫_ℝ ^ 2 =
      ∑ k ∈ dualFreqSet N, shellCosWeight (s : EuclideanSpace ℝ (Fin 2)) k *
        ‖((s : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) * perturbationDFT N p k 0 +
          ((s : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * perturbationDFT N p k 1‖ ^ 2 := by
  let g : hexSubmodule → ℂ := fun x ↦
    ((s : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) * (p x 0 : ℂ) +
      ((s : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * (p x 1 : ℂ)
  have hper : ∀ x y : hexSubmodule, g (x + N • y) = g x := fun x y ↦ by dsimp [g]; rw [hp x y]
  have hinner : ∀ x' : hexSubmodule,
      ⟪(s : EuclideanSpace ℝ (Fin 2)), p (x' + s) - p x'⟫_ℝ ^ 2 = ‖g (x' + s) - g x'‖ ^ 2 := by
    intro x'
    have h1 : g (x' + s) - g x' =
        ((⟪(s : EuclideanSpace ℝ (Fin 2)), p (x' + s) - p x'⟫_ℝ : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [g, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hinner]; rw [latticeDFT_plancherel hN (fun x ↦ g (x + s) - g x)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [latticeDFT_sub, latticeDFT_shift hN hper hk s, ← sub_one_mul, norm_mul, mul_pow,
    norm_cexp_pos_sub_one_sq]
  congr 2; dsimp only [g]
  rw [latticeDFT_add, latticeDFT_const_mul, latticeDFT_const_mul,
    perturbationDFT_def, perturbationDFT_def]

end DiscreteFourier

/-! ### Section 2: Relative displacement measure `Q_x` -/

section RelDispMeasure

/-- Relative displacement probability measure
`Q_x = (1 / N²) ∑_{x' ∈ A₂ / N A₂} δ_{p(x' + x) - p(x')}` on `ℝ²` (`def:Px`). -/
noncomputable def relDispMeasure (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((N : ℝ≥0∞) ^ 2)⁻¹ • ∑ x' ∈ periodFundDomain N, Measure.dirac (p (x' + x) - p x')

theorem relDispMeasure_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) :
    relDispMeasure N p x =
      ((N : ℝ≥0∞) ^ 2)⁻¹ • ∑ x' ∈ periodFundDomain N, Measure.dirac (p (x' + x) - p x') := by
  rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau, FunLike.coe_add, Pi.add_apply, ih]

/-- For `N > 0`, `relDispMeasure N p x` is a probability measure on `ℝ²`. -/
theorem isProbabilityMeasure_relDispMeasure {N : ℕ} (hN : 0 < N)
    (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (x : hexSubmodule) :
    IsProbabilityMeasure (relDispMeasure N p x) := by
  constructor
  rw [relDispMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, card_periodFundDomain, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_pow]
  exact ENNReal.inv_mul_cancel (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N))

/-- For `N > 0`, `relDispMeasure N p x` is a finite measure on `ℝ²`. -/
theorem isFiniteMeasure_relDispMeasure {N : ℕ} (hN : 0 < N)
    (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (x : hexSubmodule) :
    IsFiniteMeasure (relDispMeasure N p x) := by
  have := isProbabilityMeasure_relDispMeasure hN p x; infer_instance

/-- Bochner integration against `relDispMeasure N p x` is the empirical average over
`periodFundDomain N` (`eq:QxProbabilistic`). -/
theorem integral_relDispMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) (F : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ u, F u ∂(relDispMeasure N p x) =
      ((N : ℝ) ^ 2)⁻¹ • ∑ x' ∈ periodFundDomain N, F (p (x' + x) - p x') := by
  rw [relDispMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  congr 1
  have hint_sum : ∀ t : Finset hexSubmodule,
      Integrable F (∑ x' ∈ t, Measure.dirac (p (x' + x) - p x')) := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b u hbu ihu =>
      rw [Finset.sum_insert hbu]; exact Integrable.add_measure (integrable_dirac (by simp)) ihu
  suffices ∀ s : Finset hexSubmodule,
      ∫ u, F u ∂(∑ x' ∈ s, Measure.dirac (p (x' + x) - p x')) =
        ∑ x' ∈ s, F (p (x' + x) - p x') from this (periodFundDomain N)
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (integrable_dirac (by simp)) (hint_sum t), integral_dirac, ih]

/-- At `x = 0`, `relDispMeasure N p 0` is the point mass `Measure.dirac 0`. -/
@[simp]
theorem relDispMeasure_zero {N : ℕ} (hN : 0 < N) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    relDispMeasure N p 0 = Measure.dirac 0 := by
  rw [relDispMeasure_def]; simp only [add_zero, sub_self, Finset.sum_const, card_periodFundDomain]
  rw [show N ^ 2 • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) =
      ((N : ℝ≥0∞) ^ 2) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) by
      ext s hs; simp [nsmul_eq_mul, Nat.cast_pow], smul_smul,
    ENNReal.inv_mul_cancel (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)), one_smul]

/-- The sum of relative displacements over a period vanishes (`rem:alwayscentered`). -/
theorem sum_periodFundDomain_sub_eq_zero {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    ∑ x' ∈ periodFundDomain N, (p (x' + x) - p x') = 0 := by
  rw [Finset.sum_sub_distrib, sum_periodFundDomain_add_right hN hp x, sub_self]

/-- Remark `rem:alwayscentered`: every relative displacement measure `Q_x` is centered. -/
theorem relDispMeasure_centered {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    ∫ u, u ∂(relDispMeasure N p x) = 0 := by
  rw [integral_relDispMeasure, sum_periodFundDomain_sub_eq_zero hN hp x, smul_zero]

/-- Reversing the shift direction `x ↦ -x` negates the displacement variable inside the
`Q_x`-integral. -/
theorem integral_relDispMeasure_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp : IsLatticePeriodic N p) (x : hexSubmodule) (F : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ u, F u ∂(relDispMeasure N p (-x)) = ∫ u, F (-u) ∂(relDispMeasure N p x) := by
  rw [integral_relDispMeasure, integral_relDispMeasure]; congr 1
  have hper : ∀ y z : hexSubmodule, F (p (y + N • z + (-x)) - p (y + N • z)) =
      F (p (y + (-x)) - p y) := fun y z ↦ by
    rw [show y + N • z + (-x) = (y + (-x)) + N • z by abel, hp, hp]
  rw [← sum_periodFundDomain_add_right hN hper x]
  exact Finset.sum_congr rfl fun x' _ ↦ by rw [show x' + x + (-x) = x' by abel, neg_sub]

/-- If `‖p y‖ ≤ M` for all `y ∈ A₂`, then `‖u‖ ≤ 2 * M` holds `Q_x`-almost everywhere. -/
theorem relDispMeasure_support_le {N : ℕ}
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hp : ∀ y : hexSubmodule, ‖p y‖ ≤ M)
    (x : hexSubmodule) :
    ∀ᵐ u ∂(relDispMeasure N p x), ‖u‖ ≤ 2 * M := by
  rw [ae_iff, relDispMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply]
  have hmeas : MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | ¬ ‖u‖ ≤ 2 * M} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [Finset.sum_eq_zero fun x' _ ↦ by
      rw [Measure.dirac_apply' _ hmeas]
      have hle : ‖p (x' + x) - p x'‖ ≤ 2 * M := by
        linarith [norm_sub_le (p (x' + x)) (p x'), hp (x' + x), hp x']
      simp [hle], smul_zero]

end RelDispMeasure

/-! ### Section 3: Density `1` (`eq:density`) & Periodic Energy Formula (Lemma 2.2) -/

section DensityAndPeriodicEnergy

/-- Every Euclidean ball intersects `hexSubmodule` in finitely many points. -/
theorem hexSubmodule_inter_ball_finite (r : ℝ) :
    ((hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball 0 r).Finite := by
  rw [Set.inter_comm, hexSubmodule_def]; exact ZSpan.setFinite_inter hexBasis Metric.isBounded_ball

private lemma norm_le_two_rStar_of_mem_fundamentalDomain {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ZSpan.fundamentalDomain hexBasis) : ‖v‖ ≤ 2 * rStar := by
  have hrep : ∀ i : Fin 2, hexBasis.repr v i ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [ZSpan.mem_fundamentalDomain] using hv
  have hv_eq : v = hexBasis.repr v 0 • hexSigma + hexBasis.repr v 1 • hexTau := by
    have h := (hexBasis.sum_repr v).symm; rwa [Fin.sum_univ_two, hexBasis_zero, hexBasis_one] at h
  have hb : ∀ i : Fin 2, |hexBasis.repr v i| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (hrep i).1]; exact (hrep i).2.le
  rw [hv_eq]
  calc ‖hexBasis.repr v 0 • hexSigma + hexBasis.repr v 1 • hexTau‖
      ≤ ‖hexBasis.repr v 0 • hexSigma‖ + ‖hexBasis.repr v 1 • hexTau‖ := norm_add_le _ _
    _ = |hexBasis.repr v 0| * rStar + |hexBasis.repr v 1| * rStar := by
        rw [norm_smul, norm_smul, norm_hexSigma, norm_hexTau, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * rStar := by nlinarith [hb 0, hb 1, rStar_pos]

private lemma volume_hexFundamentalDomain : volume (ZSpan.fundamentalDomain hexBasis) = 1 := by
  have hfd : IsAddFundamentalDomain hexSubmodule (ZSpan.fundamentalDomain hexBasis) volume := by
    rw [hexSubmodule_def]; exact ZSpan.isAddFundamentalDomain hexBasis volume
  have hreal : volume.real (ZSpan.fundamentalDomain hexBasis) = 1 := by
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain hexSubmodule volume hfd,
      covolume_hexSubmodule]
  have hlt : volume (ZSpan.fundamentalDomain hexBasis) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded hexBasis).measure_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne, ← Measure.real_def, hreal, ENNReal.ofReal_one]

private lemma tendsto_add_div_sq (c : ℝ) :
    Tendsto (fun r : ℝ ↦ ((r + c) / r) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ (1 + c * r⁻¹) ^ 2) atTop (𝓝 ((1 + c * 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2
  rw [mul_zero, add_zero, one_pow] at h1
  exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp [hr.ne'])

private lemma tendsto_add_const_atTop (c : ℝ) : Tendsto (fun r : ℝ ↦ r + c) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - c, fun r hr ↦ by linarith⟩

private def hexCosetSet (N : ℕ) (x₀ : hexSubmodule) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ z : hexSubmodule, x = (x₀ : EuclideanSpace ℝ (Fin 2)) +
    ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2))}

private lemma hexCosetSet_inter_ball_finite (N : ℕ) (x₀ : hexSubmodule) (r : ℝ) :
    (hexCosetSet N x₀ ∩ Metric.ball 0 r).Finite :=
  (hexSubmodule_inter_ball_finite r).subset
    (Set.inter_subset_inter_left _ fun _ ⟨z, hz⟩ ↦ hz ▸ hexSubmodule.add_mem x₀.2 (N • z).2)

/-- Every coset `x₀ + N A₂` has asymptotic density `1 / N²` in `ℝ²` (`eq:density`). -/
theorem hexSubmodule_coset_density (N : ℕ) (hN : 0 < N) (x₀ : hexSubmodule) :
    Tendsto (fun r : ℝ ↦
        ((({x : EuclideanSpace ℝ (Fin 2) |
            ∃ z : hexSubmodule,
              x = (x₀ : EuclideanSpace ℝ (Fin 2)) +
                ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2))} ∩
          Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)))
      atTop (𝓝 (((N : ℝ) ^ 2)⁻¹)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := hexCosetSet N x₀
  let F : Set (EuclideanSpace ℝ (Fin 2)) := (N : ℝ) • ZSpan.fundamentalDomain hexBasis
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  have hFin : ∀ r : ℝ, (S ∩ Metric.ball 0 r).Finite := hexCosetSet_inter_ball_finite N x₀
  have hFmeas : MeasurableSet F :=
    (ZSpan.fundamentalDomain_measurableSet hexBasis).const_smul₀ (N : ℝ)
  have hFvol : volume F = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [show F = (N : ℝ) • ZSpan.fundamentalDomain hexBasis from rfl,
      Measure.addHaar_smul_of_nonneg volume hNpos.le, volume_hexFundamentalDomain, mul_one,
      finrank_euclideanSpace_fin]
  have hFnorm : ∀ u ∈ F, ‖u‖ ≤ 2 * (N : ℝ) * rStar := fun u ⟨v, hv, hvu⟩ ↦ by
    rw [← hvu, norm_smul, Real.norm_of_nonneg hNpos.le]
    nlinarith [norm_le_two_rStar_of_mem_fundamentalDomain hv]
  have hdisj : Set.PairwiseDisjoint S (fun y ↦ y +ᵥ F) := by
    intro y₁ ⟨z₁, hz₁⟩ y₂ ⟨z₂, hz₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨_, ⟨v₁, hv₁, rfl⟩, h₁⟩ ⟨_, ⟨v₂, hv₂, rfl⟩, h₂⟩
    have hv12 : v₁ - v₂ = ((z₂ - z₁ : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) := by
      refine smul_right_injective (EuclideanSpace ℝ (Fin 2)) hNpos.ne' ?_
      simp only [smul_sub, Submodule.coe_sub, vadd_eq_add, hz₁, hz₂] at h₁ h₂ ⊢
      have hcast : ∀ z : hexSubmodule, ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) =
          (N : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) := fun z ↦ by simp [Nat.cast_smul_eq_nsmul]
      simp only [hcast] at h₁ h₂
      exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr (h₁.trans h₂.symm)]; abel)
    have hz_eq : z₁ = z₂ := by
      apply Subtype.ext; apply hexBasis.repr.injective; ext i
      obtain ⟨m, hm⟩ := mem_hexSubmodule_iff_repr.mp (z₂ - z₁).2 i
      have hsub : hexBasis.repr v₁ i - hexBasis.repr v₂ i = (m : ℝ) := by
        rw [← hm, ← hv12, map_sub]; rfl
      have hmem : ∀ v, v ∈ ZSpan.fundamentalDomain hexBasis →
          hexBasis.repr v i ∈ Set.Ico (0 : ℝ) 1 := fun v hv ↦
        (show ∀ j : Fin 2, hexBasis.repr v j ∈ Set.Ico (0 : ℝ) 1 by
          simpa [ZSpan.mem_fundamentalDomain] using hv) i
      have h1 := hmem v₁ hv₁; have h2 := hmem v₂ hv₂
      have hm0 : m = 0 := by
        have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [h1.1, h2.2] : (-1 : ℝ) < m)
        have hm2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [h1.2, h2.1] : (m : ℝ) < 1)
        omega
      have h0 : hexBasis.repr ((z₂ - z₁ : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) i = 0 := by
        rw [hm, hm0, Int.cast_zero]
      rw [Submodule.coe_sub, map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
      exact h0.symm
    exact hne (by rw [hz₁, hz₂, hz_eq])
  have hcover : ∀ w : EuclideanSpace ℝ (Fin 2), ∃ y ∈ S, w ∈ y +ᵥ F := fun w ↦ by
    let u := (N : ℝ)⁻¹ • (w - (x₀ : EuclideanSpace ℝ (Fin 2)))
    let z : hexSubmodule := ⟨hexBasis.repr.symm (Finsupp.equivFunOnFinite.symm
      (fun i ↦ (⌊hexBasis.repr u i⌋ : ℝ))),
      mem_hexSubmodule_iff_repr.mpr fun i ↦ ⟨⌊hexBasis.repr u i⌋, by simp⟩⟩
    have hfd : u - (z : EuclideanSpace ℝ (Fin 2)) ∈ ZSpan.fundamentalDomain hexBasis := by
      rw [ZSpan.mem_fundamentalDomain]; intro i
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply,
        show hexBasis.repr (z : EuclideanSpace ℝ (Fin 2)) i = (⌊hexBasis.repr u i⌋ : ℝ) by simp [z]]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),
        by linarith [Int.lt_floor_add_one (hexBasis.repr u i)]⟩
    refine ⟨(x₀ : EuclideanSpace ℝ (Fin 2)) + ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2)),
      ⟨z, rfl⟩, (N : ℝ) • (u - (z : EuclideanSpace ℝ (Fin 2))), ⟨u - _, hfd, rfl⟩, ?_⟩
    change (x₀ : EuclideanSpace ℝ (Fin 2)) + ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) +
      (N : ℝ) • (u - (z : EuclideanSpace ℝ (Fin 2))) = w
    rw [show ((N • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) =
      (N : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) by simp [Nat.cast_smul_eq_nsmul],
      smul_sub, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]; abel
  let D : ℝ := 2 * (N : ℝ) * rStar
  have hDpos : 0 < D := by positivity [rStar_pos]
  have hvol_ball : ∀ t : ℝ, 0 ≤ t → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t) =
      ENNReal.ofReal (Real.pi * t ^ 2) := fun t ht ↦ by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow ht,
      ← ENNReal.ofReal_mul (sq_nonneg t), mul_comm]
  have hbounds : ∀ r : ℝ, D < r →
      ((r + -D) / r) ^ 2 * ((N : ℝ) ^ 2)⁻¹ ≤
        (((S ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)) ∧
      (((S ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)) ≤
        ((r + D) / r) ^ 2 * ((N : ℝ) ^ 2)⁻¹ := fun r hr ↦ by
    have hr0 : 0 < r := lt_trans hDpos hr
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := (hFin r).toFinset
    have hUvol : volume (⋃ y ∈ T, y +ᵥ F) = ENNReal.ofReal ((T.card : ℝ) * (N : ℝ) ^ 2) := by
      rw [measure_biUnion_finset (hdisj.subset fun y hy ↦ ((hFin r).mem_toFinset.mp hy).1)
          (fun y _ ↦ hFmeas.const_vadd y),
        Finset.sum_congr rfl fun y _ ↦ by rw [measure_vadd, hFvol], Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hsub_hi : (⋃ y ∈ T, y +ᵥ F) ⊆ Metric.ball 0 (r + D) := by
      intro w hw; simp only [Set.mem_iUnion] at hw; rcases hw with ⟨y, hy, u, hu, rfl⟩
      have hyb : ‖y‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using ((hFin r).mem_toFinset.mp hy).2
      change dist (y + u) 0 < r + D; rw [dist_zero_right]
      exact lt_of_le_of_lt (norm_add_le y u) (by linarith [hFnorm u hu])
    have hsub_lo : Metric.ball 0 (r + -D) ⊆ ⋃ y ∈ T, y +ᵥ F := by
      intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
      obtain ⟨y, hyS, u, hu, hwu⟩ := hcover w
      have hy_ball : y ∈ Metric.ball 0 r := by
        have hy_eq : y = w - u := by rw [← show y + u = w from hwu]; abel
        rw [Metric.mem_ball, dist_zero_right, hy_eq]
        exact lt_of_le_of_lt (norm_sub_le w u) (by linarith [hFnorm u hu])
      exact Set.mem_biUnion ((hFin r).mem_toFinset.mpr ⟨hyS, hy_ball⟩) ⟨u, hu, hwu⟩
    have hle1 := measure_mono (μ := volume) hsub_lo
    have hle2 := measure_mono (μ := volume) hsub_hi
    rw [hUvol, hvol_ball (r + -D) (by linarith)] at hle1
    rw [hUvol, hvol_ball (r + D) (by linarith)] at hle2
    have hle1R : Real.pi * (r + -D) ^ 2 ≤ (T.card : ℝ) * (N : ℝ) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle1
    have hle2R : (T.card : ℝ) * (N : ℝ) ^ 2 ≤ Real.pi * (r + D) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle2
    have hden : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr0)
    rw [Set.ncard_eq_toFinset_card _ (hFin r)]
    refine ⟨?_, ?_⟩
    · rw [div_pow, show (r + -D) ^ 2 / r ^ 2 * ((N : ℝ) ^ 2)⁻¹ =
        (Real.pi * (r + -D) ^ 2 / (N : ℝ) ^ 2) / (Real.pi * r ^ 2) by
          field_simp [Real.pi_ne_zero, hr0.ne', hN2pos.ne']]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hN2pos).mpr hle1R) hden.le
    · rw [div_pow, show (r + D) ^ 2 / r ^ 2 * ((N : ℝ) ^ 2)⁻¹ =
        (Real.pi * (r + D) ^ 2 / (N : ℝ) ^ 2) / (Real.pi * r ^ 2) by
          field_simp [Real.pi_ne_zero, hr0.ne', hN2pos.ne']]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hN2pos).mpr hle2R) hden.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_add_div_sq (-D)).mul_const (((N : ℝ) ^ 2)⁻¹))
    (by simpa using (tendsto_add_div_sq D).mul_const (((N : ℝ) ^ 2)⁻¹))
    (by filter_upwards [eventually_gt_atTop D] with r hr; exact (hbounds r hr).1)
    (by filter_upwards [eventually_gt_atTop D] with r hr; exact (hbounds r hr).2)

private lemma hexSubmodule_density_one :
    Tendsto (fun r : ℝ ↦ ((((hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2))) atTop (𝓝 1) := by
  have hset : hexCosetSet 1 0 = (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [hexCosetSet, Set.mem_ofPred_eq, Submodule.coe_zero, zero_add, one_smul,
      SetLike.mem_coe]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  simpa [hexCosetSet, hset] using hexSubmodule_coset_density 1 one_pos 0

private lemma perturbedLattice_inter_ball_finite
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hp : ∀ x, ‖p x‖ ≤ M) (r : ℝ) :
    (perturbedLattice p ∩ Metric.ball 0 r).Finite := by
  classical
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ if hv : v ∈ hexSubmodule then v + p ⟨v, hv⟩ else v
  refine ((hexSubmodule_inter_ball_finite (r + M)).image ψ).subset ?_
  rintro y ⟨⟨x, rfl⟩, hyb⟩; rw [Metric.mem_ball, dist_zero_right] at hyb
  refine ⟨(x : EuclideanSpace ℝ (Fin 2)), ⟨x.2, ?_⟩, by simp [ψ, x.2]⟩
  rw [Metric.mem_ball, dist_zero_right]
  have htri := norm_sub_le ((x : EuclideanSpace ℝ (Fin 2)) + p x) (p x)
  rw [add_sub_cancel_right] at htri; linarith [hp x]

/-- Every bounded perturbation of `A₂` with displacement bound `M < r_* / 2` has asymptotic
density `1` (`eq:density`). -/
theorem perturbedLattice_density_one {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    Tendsto (fun r : ℝ ↦
        (((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)))
      atTop (𝓝 1) := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg (p 0)).trans (hp 0)
  have hinj : Function.Injective (fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x) :=
    injective_add_of_norm_lt fun x ↦ lt_of_le_of_lt (hp x) hM
  let Lset : Set (EuclideanSpace ℝ (Fin 2)) := (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ if hv : v ∈ hexSubmodule then v + p ⟨v, hv⟩ else v
  have hψ_inj : Set.InjOn ψ Lset := fun u hu v hv huv ↦ by
    have hu' : u ∈ hexSubmodule := hu; have hv' : v ∈ hexSubmodule := hv
    simp only [ψ, hu', hv', ↓reduceDIte] at huv
    exact congrArg Subtype.val (hinj (show ((⟨u, hu'⟩ : hexSubmodule) : _) + p ⟨u, hu'⟩ =
      ((⟨v, hv'⟩ : hexSubmodule) : _) + p ⟨v, hv'⟩ from huv))
  have hlower : ∀ r : ℝ, M < r →
      (((Lset ∩ Metric.ball 0 (r + -M)).ncard : ℝ) / (Real.pi * (r + -M) ^ 2)) *
        ((r + -M) / r) ^ 2 ≤
      (((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)) := fun r hr ↦ by
    have hsub : ψ '' (Lset ∩ Metric.ball 0 (r + -M)) ⊆ perturbedLattice p ∩ Metric.ball 0 r := by
      rintro y ⟨v, ⟨hvL, hvb⟩, rfl⟩; have hvL' : v ∈ hexSubmodule := hvL
      simp only [ψ, hvL', ↓reduceDIte]; rw [Metric.mem_ball, dist_zero_right] at hvb
      refine ⟨⟨⟨v, hvL'⟩, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_add_le v (p ⟨v, hvL'⟩)) (by linarith [hp ⟨v, hvL'⟩])
    have hnc : (Lset ∩ Metric.ball 0 (r + -M)).ncard ≤
        (perturbedLattice p ∩ Metric.ball 0 r).ncard := by
      rw [← Set.InjOn.ncard_image (hψ_inj.mono Set.inter_subset_left)]
      exact Set.ncard_le_ncard hsub (perturbedLattice_inter_ball_finite hp r)
    have hden : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (by linarith))
    have hsimp : (((Lset ∩ Metric.ball 0 (r + -M)).ncard : ℝ) / (Real.pi * (r + -M) ^ 2)) *
        ((r + -M) / r) ^ 2 = ((Lset ∩ Metric.ball 0 (r + -M)).ncard : ℝ) / (Real.pi * r ^ 2) := by
      field_simp [Real.pi_ne_zero, (show r + -M ≠ 0 by linarith), (show r ≠ 0 by linarith)]
    rw [hsimp]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnc) hden.le
  have hupper : ∀ r : ℝ, 0 < r →
      (((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)) ≤
      (((Lset ∩ Metric.ball 0 (r + M)).ncard : ℝ) / (Real.pi * (r + M) ^ 2)) *
        ((r + M) / r) ^ 2 := fun r hr ↦ by
    have hsub : perturbedLattice p ∩ Metric.ball 0 r ⊆ ψ '' (Lset ∩ Metric.ball 0 (r + M)) := by
      rintro y ⟨⟨x, rfl⟩, hyb⟩; rw [Metric.mem_ball, dist_zero_right] at hyb
      refine ⟨(x : EuclideanSpace ℝ (Fin 2)), ⟨x.2, ?_⟩, by simp [ψ, x.2]⟩
      rw [Metric.mem_ball, dist_zero_right]
      have htri := norm_sub_le ((x : EuclideanSpace ℝ (Fin 2)) + p x) (p x)
      rw [add_sub_cancel_right] at htri; linarith [hp x]
    have hnc : (perturbedLattice p ∩ Metric.ball 0 r).ncard ≤
        (Lset ∩ Metric.ball 0 (r + M)).ncard := by
      rw [← Set.InjOn.ncard_image (hψ_inj.mono Set.inter_subset_left)]
      exact Set.ncard_le_ncard hsub ((hexSubmodule_inter_ball_finite (r + M)).image _)
    have hden : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr)
    have hsimp : (((Lset ∩ Metric.ball 0 (r + M)).ncard : ℝ) / (Real.pi * (r + M) ^ 2)) *
        ((r + M) / r) ^ 2 = ((Lset ∩ Metric.ball 0 (r + M)).ncard : ℝ) / (Real.pi * r ^ 2) := by
      field_simp [Real.pi_ne_zero, (show r + M ≠ 0 by linarith), hr.ne']
    rw [hsimp]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnc) hden.le
  have ht_lo := (hexSubmodule_density_one.comp (tendsto_add_const_atTop (-M))).mul
    (tendsto_add_div_sq (-M))
  have ht_hi := (hexSubmodule_density_one.comp (tendsto_add_const_atTop M)).mul
    (tendsto_add_div_sq M)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [one_mul] using ht_lo) (by simpa [one_mul] using ht_hi)
    (by filter_upwards [eventually_gt_atTop M] with r hr; exact hlower r hr)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact hupper r hr)

private lemma norm_add_diff_bounds {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) (a : hexSubmodule)
    {y : hexSubmodule} (hy : y ≠ 0) :
    0 < (1 - 2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ ∧
    (1 - 2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖(y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)‖ := by
  have hy_ge : rStar ≤ ‖(y : EuclideanSpace ℝ (Fin 2))‖ :=
    rStar_le_norm_of_mem_hexSubmodule y.2 (fun h ↦ hy (Subtype.ext h))
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hu : ‖p (a + y) - p a‖ ≤ 2 * M := by
    linarith [norm_sub_le (p (a + y)) (p a), hp (a + y), hp a]
  have htri : ‖(y : EuclideanSpace ℝ (Fin 2))‖ - ‖p (a + y) - p a‖ ≤
      ‖(y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)‖ := by
    have h := norm_sub_le ((y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)) (p (a + y) - p a)
    rw [add_sub_cancel_right] at h; linarith
  have h1 : 2 * M ≤ (2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ rStar_pos]; nlinarith [le_trans (norm_nonneg (p a)) (hp a)]
  exact ⟨mul_pos hc_pos (lt_of_lt_of_le rStar_pos hy_ge), by linarith⟩

/-- Summability of the per-direction `Q_x`-averaged potential `∫ f ‖x + u‖ dQ_x(u)` for any
bounded `N A₂`-periodic perturbation and antitone summable radial potential `f`. -/
theorem summable_integral_relDispMeasure_of_periodic {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) {f : ℝ → ℝ}
    (hf_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_sum : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖)) :
    Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1) := by
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hf_sum
  · rw [integral_relDispMeasure, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hN2pos.le) (Finset.sum_nonneg fun x' _ ↦
      let ⟨h1, h2⟩ := norm_add_diff_bounds hM hp x' x.2; hf_nonneg _ (lt_of_lt_of_le h1 h2))
  · rw [integral_relDispMeasure, smul_eq_mul]
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
            f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _x' ∈ periodFundDomain N,
            f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦
            let ⟨h1, h2⟩ := norm_add_diff_bounds hM hp x' x.2
            hf_anti h1 (lt_of_lt_of_le h1 h2) h2) (inv_nonneg.mpr hN2pos.le)
      _ = f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) := by
          rw [Finset.sum_const, card_periodFundDomain, nsmul_eq_mul, Nat.cast_pow,
            inv_mul_cancel_left₀ hN2pos.ne']

private noncomputable def hexBallFinset (t : ℝ) : Finset hexSubmodule :=
  Finset.map ⟨fun v : {u // u ∈ (hexSubmodule_inter_ball_finite t).toFinset} ↦
      (⟨v.1, ((hexSubmodule_inter_ball_finite t).mem_toFinset.mp v.2).1⟩ : hexSubmodule),
    fun _ _ hEq ↦ Subtype.ext
      (congrArg (fun u : hexSubmodule ↦ (u : EuclideanSpace ℝ (Fin 2))) hEq)⟩
    (hexSubmodule_inter_ball_finite t).toFinset.attach

private lemma mem_hexBallFinset {t : ℝ} {a : hexSubmodule} :
    a ∈ hexBallFinset t ↔ ‖(a : EuclideanSpace ℝ (Fin 2))‖ < t := by
  simp only [hexBallFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, hEq⟩ ↦ by
      have hv' := ((hexSubmodule_inter_ball_finite t).mem_toFinset.mp hv).2
      rw [Metric.mem_ball, dist_zero_right] at hv'
      rwa [show (a : EuclideanSpace ℝ (Fin 2)) = v from (congrArg Subtype.val hEq).symm],
    fun ha ↦ ⟨a.1, (hexSubmodule_inter_ball_finite t).mem_toFinset.mpr
      ⟨a.2, by rwa [Metric.mem_ball, dist_zero_right]⟩, Subtype.ext rfl⟩⟩

private lemma sum_hexBallFinset_coset {N : ℕ} (hN : 0 < N) (w : hexSubmodule → ℝ)
    (hw_per : ∀ x₀ z : hexSubmodule, w (x₀ + N • z) = w x₀) (t : ℝ) :
    ∑ a ∈ hexBallFinset t, w a =
      ∑ x₀ ∈ periodFundDomain N,
        ((hexCosetSet N x₀ ∩ Metric.ball 0 t).ncard : ℝ) * w x₀ := by
  let rep : hexSubmodule → hexSubmodule := fun a ↦
    Classical.choose (existsUnique_mem_periodFundDomain_sub_mem N hN a)
  have hrep_spec : ∀ a, rep a ∈ periodFundDomain N ∧ ∃ z : hexSubmodule, a = rep a + N • z :=
    fun a ↦ (Classical.choose_spec (existsUnique_mem_periodFundDomain_sub_mem N hN a)).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := periodFundDomain N)
    (fun a _ ↦ (hrep_spec a).1)]
  refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
  have hfib_eq : ∀ a ∈ (hexBallFinset t).filter (fun a ↦ rep a = x₀), w a = w x₀ := fun a ha ↦ by
    obtain ⟨z, hz⟩ := (hrep_spec a).2; rw [(Finset.mem_filter.mp ha).2] at hz; rw [hz, hw_per]
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, nsmul_eq_mul]; congr 1
  have hfin_c := hexCosetSet_inter_ball_finite N x₀ t
  rw [Set.ncard_eq_toFinset_card _ hfin_c]; congr 1
  refine Finset.card_bij (fun a _ ↦ (a : EuclideanSpace ℝ (Fin 2))) ?_
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
  · intro a ha; rw [Finset.mem_filter] at ha
    obtain ⟨z, hz⟩ := (hrep_spec a).2; rw [ha.2] at hz
    exact hfin_c.mem_toFinset.mpr ⟨⟨z, by rw [hz]; rfl⟩,
      by rw [Metric.mem_ball, dist_zero_right]; exact mem_hexBallFinset.mp ha.1⟩
  · intro v hv; rcases hfin_c.mem_toFinset.mp hv with ⟨⟨z, rfl⟩, hvb⟩
    let a : hexSubmodule := x₀ + N • z
    refine ⟨a, Finset.mem_filter.mpr ⟨mem_hexBallFinset.mpr (by
      simpa [Metric.mem_ball, dist_zero_right, a] using hvb), ?_⟩, rfl⟩
    exact (existsUnique_mem_periodFundDomain_sub_mem N hN a).unique (hrep_spec a) ⟨hx₀, z, rfl⟩

/-- Finite-ball energy `ballEnergy f (A₂ + p) r` converges as `r → ∞` to the periodic series
`∑'_{x ≠ 0} ∫ f ‖x + u‖ dQ_x(u)` for every bounded `N A₂`-periodic perturbation `p` and antitone
summable radial potential `f`. -/
theorem tendsto_ballEnergy_of_periodic {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    {M : ℝ} (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) {f : ℝ → ℝ}
    (hf_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_sum : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖)) :
    Tendsto (ballEnergy f (perturbedLattice p)) atTop
      (𝓝 (((∑' x : {x : hexSubmodule // x ≠ 0},
          ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
            ∂(relDispMeasure N p x.1) : ℝ) : EReal))) := by
  classical
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (p 0)) (hp 0)
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hinj : Function.Injective (fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x) :=
    injective_add_of_norm_lt fun x ↦ lt_of_le_of_lt (hp x) hM
  let φ : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x
  let g : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1)
  let h : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖)
  have hg_sum : Summable g :=
    summable_integral_relDispMeasure_of_periodic hN hM hp hf_nonneg hf_anti hf_sum
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ hf_nonneg _ (norm_add_diff_bounds hM hp 0 x.2).1
  have hf_term_nn : ∀ (a : hexSubmodule) (y : {x : hexSubmodule // x ≠ 0}),
      0 ≤ f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ := fun a y ↦
    let ⟨h1, h2⟩ := norm_add_diff_bounds hM hp a y.2; hf_nonneg _ (lt_of_lt_of_le h1 h2)
  have hdist_pos : ∀ a b : hexSubmodule, a ≠ b → 0 < dist (φ a) (φ b) := fun a b hab ↦
    dist_pos.mpr fun hEq ↦ hab (hinj hEq)
  have hreal : Tendsto (fun r : ℝ ↦
      let hfin := perturbedLattice_inter_ball_finite hp r
      (hfin.toFinset.card : ℝ)⁻¹ *
        ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset.erase x, f (dist x y)) atTop (𝓝 (∑' x, g x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hex_K : ∃ K : Finset {x : hexSubmodule // x ≠ 0},
        (∑' x, g x) - ∑ x ∈ K, g x < ε / 4 ∧ (∑' x, h x) - ∑ x ∈ K, h x < ε / 4 := by
      rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg_sum.hasSum (ε / 4) (by linarith))
        with ⟨K₁, hK₁⟩
      rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hf_sum.hasSum (ε / 4) (by linarith))
        with ⟨K₂, hK₂⟩
      refine ⟨K₁ ∪ K₂, ?_, ?_⟩
      · have hd := hK₁ (K₁ ∪ K₂) Finset.subset_union_left; rw [Real.dist_eq, abs_lt] at hd; linarith
      · have hd := hK₂ (K₁ ∪ K₂) Finset.subset_union_right
        rw [Real.dist_eq, abs_lt] at hd; linarith
    rcases hex_K with ⟨K, hKg, hKh⟩
    let R : ℝ := ((K.sup (fun x ↦ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ)
    have hR_ge : ∀ y ∈ K, ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ R := fun y hy ↦ by
      exact_mod_cast (Finset.le_sup (f := fun x : {x : hexSubmodule // x ≠ 0} ↦
        ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) hy)
    let w : hexSubmodule → ℝ := fun x₀ ↦
      ∑ y ∈ K, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (x₀ + y.1) - p x₀)‖
    have hw_nn : ∀ x₀, 0 ≤ w x₀ := fun x₀ ↦ Finset.sum_nonneg fun y _ ↦ hf_term_nn x₀ y
    have hw_per : ∀ x₀ z : hexSubmodule, w (x₀ + N • z) = w x₀ := fun x₀ z ↦
      Finset.sum_congr rfl fun y _ ↦ by
        rw [show x₀ + N • z + y.1 = (x₀ + y.1) + N • z by abel, hp_per, hp_per]
    have hw_sum : ((N : ℝ) ^ 2)⁻¹ * ∑ x₀ ∈ periodFundDomain N, w x₀ = ∑ y ∈ K, g y := by
      simp_rw [w, g, integral_relDispMeasure, smul_eq_mul, ← Finset.mul_sum]; congr 1
      exact Finset.sum_comm
    have hcoset_ratio : ∀ (x₀ : hexSubmodule) (c : ℝ),
        Tendsto (fun r : ℝ ↦ ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + c)).ncard : ℝ) /
          ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ)) atTop (𝓝 (((N : ℝ) ^ 2)⁻¹)) := by
      intro x₀ c
      have hnum : Tendsto (fun r : ℝ ↦ ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + c)).ncard : ℝ) /
          (Real.pi * r ^ 2)) atTop (𝓝 (((N : ℝ) ^ 2)⁻¹)) := by
        have hmul := (((hexSubmodule_coset_density N hN x₀).comp
          (tendsto_add_const_atTop c)).mul (tendsto_add_div_sq c))
        rw [mul_one] at hmul
        refine hmul.congr' (by
          filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
          have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
          have hrc : r + c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hr]
          dsimp only [Function.comp_def, hexCosetSet]
          field_simp [Real.pi_ne_zero, hr0.ne', hrc])
      have hdiv := hnum.div (perturbedLattice_density_one hM hp) one_ne_zero; rw [div_one] at hdiv
      refine hdiv.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        change (((hexCosetSet N x₀ ∩ Metric.ball 0 (r + c)).ncard : ℝ) / (Real.pi * r ^ 2)) /
          (((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2)) = _
        rw [div_div_div_cancel_right₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr)).ne'])
    have hsum_tend : ∀ c : ℝ, Tendsto (fun r : ℝ ↦ ∑ x₀ ∈ periodFundDomain N,
        (((hexCosetSet N x₀ ∩ Metric.ball 0 (r + c)).ncard : ℝ) /
          ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ)) * w x₀)
        atTop (𝓝 (∑ y ∈ K, g y)) := fun c ↦ by
      rw [← hw_sum, Finset.mul_sum]
      refine Finset.induction (by simp) (fun a s ha ih ↦ ?_) (periodFundDomain N)
      simpa only [Finset.sum_insert ha] using ((hcoset_ratio a c).mul_const (w a)).add ih
    obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp (hsum_tend (-(R + 3 * M))) (ε / 4) (by linarith)
    obtain ⟨r₂, hr₂⟩ := Metric.tendsto_atTop.mp (hsum_tend M) (ε / 4) (by linarith)
    refine ⟨max (max r₁ r₂) (R + 3 * M + 1), fun r hr ↦ ?_⟩
    have hr_r1 : r₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
    have hr_r2 : r₂ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    have hr_big : R + 3 * M < r := by linarith [le_trans (le_max_right _ _) hr]
    have hR_nn : 0 ≤ R := NNReal.coe_nonneg _
    let hfin := perturbedLattice_inter_ball_finite hp r
    let B : Finset (EuclideanSpace ℝ (Fin 2)) := hfin.toFinset
    have hB_card : (perturbedLattice p ∩ Metric.ball 0 r).ncard = B.card :=
      Set.ncard_eq_toFinset_card _ hfin
    have hB_card_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨φ 0, hfin.mem_toFinset.mpr ⟨⟨0, rfl⟩, by
        simp only [φ, Submodule.coe_zero, zero_add, Metric.mem_ball, dist_zero_right]
        linarith [hp 0]⟩⟩)
    let preB : Finset hexSubmodule := (hexBallFinset (r + M)).filter (fun a ↦ φ a ∈ B)
    have hpreB_mem : ∀ a : hexSubmodule, a ∈ preB ↔ φ a ∈ B := fun a ↦ by
      simp only [preB, Finset.mem_filter, mem_hexBallFinset, and_iff_right_iff_imp]; intro ha
      have ha' := (hfin.mem_toFinset.mp ha).2; rw [Metric.mem_ball, dist_zero_right] at ha'
      have htri := norm_sub_le (φ a) (p a); dsimp only [φ] at htri
      rw [add_sub_cancel_right] at htri; linarith [hp a]
    have hB_eq_image : B = preB.image φ := by
      ext v; rw [Finset.mem_image]
      refine ⟨fun hv ↦ ?_, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (hpreB_mem a).mp ha⟩
      rcases (hfin.mem_toFinset.mp hv).1 with ⟨a, rfl⟩; exact ⟨a, (hpreB_mem a).mpr hv, rfl⟩
    have hsum_preB : ∑ x ∈ B, ∑ y ∈ B.erase x, f (dist x y) =
        ∑ a ∈ preB, ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) := by
      rw [hB_eq_image, Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.image_erase hinj, Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]
    have hinner_lower : ∀ a ∈ hexBallFinset (r + -(R + 3 * M)), a ∈ preB ∧
        w a ≤ ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) := fun a ha ↦ by
      have ha_norm : ‖(a : EuclideanSpace ℝ (Fin 2))‖ < r + -(R + 3 * M) := mem_hexBallFinset.mp ha
      refine ⟨(hpreB_mem a).mpr (hfin.mem_toFinset.mpr ⟨⟨a, rfl⟩, by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (norm_add_le _ _)
          (by linarith [hp a, hR_nn])⟩), ?_⟩
      let emb : {x : hexSubmodule // x ≠ 0} ↪ hexSubmodule :=
        ⟨fun y ↦ a + y.1, fun y₁ y₂ hEq ↦ Subtype.ext (add_left_cancel hEq)⟩
      have hmap_sub : K.map emb ⊆ preB.erase a := by
        intro b hb; rcases Finset.mem_map.mp hb with ⟨y, hyK, rfl⟩
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ y.2 (by
          change a + y.1 = a at hEq; exact add_eq_left.mp hEq),
          (hpreB_mem _).mpr (hfin.mem_toFinset.mpr ⟨⟨a + y.1, rfl⟩, ?_⟩)⟩
        rw [Metric.mem_ball, dist_zero_right]
        change ‖((a + y.1 : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + p (a + y.1)‖ < r
        rw [Submodule.coe_add]
        have h1 : ‖(a : EuclideanSpace ℝ (Fin 2)) + (y.1 : EuclideanSpace ℝ (Fin 2)) +
            p (a + y.1)‖ ≤ ‖(a : EuclideanSpace ℝ (Fin 2))‖ +
            ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ + ‖p (a + y.1)‖ := by
          linarith [norm_add_le ((a : EuclideanSpace ℝ (Fin 2)) +
            (y.1 : EuclideanSpace ℝ (Fin 2))) (p (a + y.1)),
            norm_add_le (a : EuclideanSpace ℝ (Fin 2)) (y.1 : EuclideanSpace ℝ (Fin 2))]
        linarith [hR_ge y hyK, hp (a + y.1)]
      have hmap_sum : ∑ b ∈ K.map emb, f (dist (φ a) (φ b)) = w a := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
        change dist (φ a) (φ (a + y.1)) = _
        dsimp only [φ]; rw [dist_comm, dist_eq_norm, Submodule.coe_add]; congr 1; abel
      rw [← hmap_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun b hb _ ↦
        hf_nonneg _ (hdist_pos a b (Finset.ne_of_mem_erase hb).symm)
    have hinner_upper : ∀ a ∈ preB,
        ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) ≤ w a + ((∑' x, h x) - ∑ x ∈ K, h x) := by
      intro a _
      let T : Finset {x : hexSubmodule // x ≠ 0} := (preB.erase a).attach.map
        ⟨fun b ↦ ⟨b.1 - a, sub_ne_zero.mpr (Finset.ne_of_mem_erase b.2)⟩,
          fun b₁ b₂ hEq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hEq))⟩
      have hrew : ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) =
          ∑ y ∈ T, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ := by
        rw [Finset.sum_map, ← Finset.sum_attach (preB.erase a)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
        change dist (φ a) (φ b.1) =
          ‖((b.1 - a : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + (p (a + (b.1 - a)) - p a)‖
        dsimp only [φ]; rw [dist_comm, dist_eq_norm, Submodule.coe_sub, add_sub_cancel]
        congr 1; abel
      rw [hrew, ← Finset.sum_inter_add_sum_sdiff T K]
      have h1 : ∑ y ∈ T ∩ K, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ ≤ w a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ ↦ hf_term_nn a y
      have h2 : ∑ y ∈ T \ K, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ ≤
          (∑' x, h x) - ∑ x ∈ K, h x := by
        have hle_h : ∑ y ∈ T \ K, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ ≤
            ∑ y ∈ T \ K, h y := Finset.sum_le_sum fun y _ ↦
          let ⟨h1, h2⟩ := norm_add_diff_bounds hM hp a y.2; hf_anti h1 (lt_of_lt_of_le h1 h2) h2
        have hsum_le := hf_sum.sum_le_tsum (K ∪ (T \ K)) (fun x _ ↦ hh_nn x)
        rw [Finset.sum_union Finset.disjoint_sdiff] at hsum_le; linarith
      linarith
    have hlow_sum : ∑ x₀ ∈ periodFundDomain N,
        ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + -(R + 3 * M))).ncard : ℝ) /
          ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) * w x₀ ≤
        (B.card : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B.erase x, f (dist x y) := by
      rw [hB_card, hsum_preB]
      calc ∑ x₀ ∈ periodFundDomain N,
            ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + -(R + 3 * M))).ncard : ℝ) /
              (B.card : ℝ) * w x₀
          = (B.card : ℝ)⁻¹ * ∑ x₀ ∈ periodFundDomain N,
              ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + -(R + 3 * M))).ncard : ℝ) * w x₀ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (B.card : ℝ)⁻¹ * ∑ a ∈ hexBallFinset (r + -(R + 3 * M)), w a := by
            rw [sum_hexBallFinset_coset hN w hw_per]
        _ ≤ (B.card : ℝ)⁻¹ * ∑ a ∈ hexBallFinset (r + -(R + 3 * M)),
              ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ (hinner_lower a ha).2)
              (inv_nonneg.mpr hB_card_pos.le)
        _ ≤ (B.card : ℝ)⁻¹ * ∑ a ∈ preB, ∑ b ∈ preB.erase a, f (dist (φ a) (φ b)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun a ha ↦ (hinner_lower a ha).1) fun a _ _ ↦ Finset.sum_nonneg fun b hb ↦
                hf_nonneg _ (hdist_pos a b (Finset.ne_of_mem_erase hb).symm))
              (inv_nonneg.mpr hB_card_pos.le)
    have hhi_sum : (B.card : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B.erase x, f (dist x y) ≤
        (∑ x₀ ∈ periodFundDomain N, ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + M)).ncard : ℝ) /
          ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) * w x₀) +
        ((∑' x, h x) - ∑ x ∈ K, h x) := by
      rw [hB_card, hsum_preB]
      have hcard_preB : preB.card = B.card := by
        rw [hB_eq_image, Finset.card_image_of_injective _ hinj]
      calc (B.card : ℝ)⁻¹ * ∑ a ∈ preB, ∑ b ∈ preB.erase a, f (dist (φ a) (φ b))
          ≤ (B.card : ℝ)⁻¹ * ∑ a ∈ preB, (w a + ((∑' x, h x) - ∑ x ∈ K, h x)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum hinner_upper) (inv_nonneg.mpr hB_card_pos.le)
        _ = (B.card : ℝ)⁻¹ * (∑ a ∈ preB, w a) + ((∑' x, h x) - ∑ x ∈ K, h x) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_preB, nsmul_eq_mul, mul_add,
              inv_mul_cancel_left₀ hB_card_pos.ne']
        _ ≤ (B.card : ℝ)⁻¹ * (∑ a ∈ hexBallFinset (r + M), w a) + ((∑' x, h x) - ∑ x ∈ K, h x) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ (Finset.mem_filter.mp ha).1)
                fun a _ _ ↦ hw_nn a) (inv_nonneg.mpr hB_card_pos.le)) le_rfl
        _ = (∑ x₀ ∈ periodFundDomain N, ((hexCosetSet N x₀ ∩ Metric.ball 0 (r + M)).ncard : ℝ) /
              (B.card : ℝ) * w x₀) + ((∑' x, h x) - ∑ x ∈ K, h x) := by
            rw [sum_hexBallFinset_coset hN w hw_per, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hd1 := hr₁ r hr_r1; have hd2 := hr₂ r hr_r2
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    have hK_le : ∑ x ∈ K, g x ≤ ∑' x, g x := hg_sum.sum_le_tsum K fun x _ ↦ by
      dsimp only [g]; rw [integral_relDispMeasure, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hN2pos.le) (Finset.sum_nonneg fun x' _ ↦ hf_term_nn x' x)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine (EReal.tendsto_coe.mpr hreal).congr' ?_
  filter_upwards [eventually_gt_atTop M] with r hr
  have hfin := perturbedLattice_inter_ball_finite hp r
  have hne : (perturbedLattice p ∩ Metric.ball 0 r).Nonempty :=
    ⟨φ 0, ⟨0, rfl⟩, by simp only [φ, Submodule.coe_zero, zero_add, Metric.mem_ball,
      dist_zero_right]; exact lt_of_le_of_lt (hp 0) hr⟩
  rw [ballEnergy_def]; split_ifs with h
  · rfl
  · exact (h ⟨hfin, hne⟩).elim

/-- General periodic energy formula (`configEnergy` equals the `Q_x`-averaged lattice series). -/
theorem configEnergy_perturbedLattice_of_periodic {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    {M : ℝ} (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) {f : ℝ → ℝ}
    (hf_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_sum : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      f ((1 - 2 * M / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖)) :
    configEnergy f (perturbedLattice p) =
      (((∑' x : {x : hexSubmodule // x ≠ 0},
          ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
            ∂(relDispMeasure N p x.1) : ℝ) : EReal)) := by
  rw [configEnergy_def]
  exact (tendsto_ballEnergy_of_periodic hN hp_per hM hp hf_nonneg hf_anti hf_sum).liminf_eq

/-- Summability of `gaussianPot α (c * ‖x‖)` over `hexSubmodule` for every `α > 0`, `c > 0`. -/
theorem summable_gaussianPot_hexSubmodule {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    Summable fun x : hexSubmodule ↦ gaussianPot α (c * ‖(x : EuclideanSpace ℝ (Fin 2))‖) := by
  have h := ZLattice.summable_exp_neg_mul_norm_add_sq (L := hexSubmodule)
    (c := Real.pi * α * c ^ 2) (by positivity [Real.pi_pos]) (0 : EuclideanSpace ℝ (Fin 2))
  refine h.congr fun x ↦ ?_; rw [gaussianPot_def, zero_add, mul_pow]; congr 1; ring

/-- Lemma 2.2 (`eq:Ef_Periodic`): Gaussian energy of a bounded `N A₂`-periodic perturbation of
`A₂`. -/
theorem gaussianEnergy_perturbedLattice_of_periodic {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    {M : ℝ} (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    gaussianEnergy α (perturbedLattice p) =
      (((∑' x : {x : hexSubmodule // x ≠ 0},
          ∫ u, gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
            ∂(relDispMeasure N p x.1) : ℝ) : EReal)) := by
  rw [gaussianEnergy_def]
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  refine configEnergy_perturbedLattice_of_periodic hN hp_per hM hp
    (fun r _ ↦ by rw [gaussianPot_def]; positivity) (fun r₁ hr₁ r₂ hr₂ hle ↦ ?_)
    ((summable_gaussianPot_hexSubmodule hα hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0))
  rw [gaussianPot_def, gaussianPot_def]
  exact Real.exp_le_exp.mpr (by
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
      sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
    have hpa : 0 < Real.pi * α := mul_pos Real.pi_pos hα; nlinarith)

/-- Lemma 2.2 (unperturbed specialization): Gaussian energy of the covolume-1 hexagonal lattice
`A₂` equals `∑'_{x ∈ A₂ \ {0}} Φ_α(‖x‖)`. -/
theorem gaussianEnergy_hexSubmodule {α : ℝ} (hα : 0 < α) :
    gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) =
      (((∑' x : {x : hexSubmodule // x ≠ 0},
          gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ : ℝ) : EReal)) := by
  have h := gaussianEnergy_perturbedLattice_of_periodic hα (N := 1) one_pos
    (p := (0 : hexSubmodule → EuclideanSpace ℝ (Fin 2))) (fun _ _ ↦ rfl) (M := 0)
    (by positivity [rStar_pos]) (fun _ ↦ by simp)
  rw [perturbedLattice_zero] at h; rw [h]; congr 1; congr 1; funext x
  rw [integral_relDispMeasure, smul_eq_mul, show periodFundDomain 1 = {0} by
    ext y; rw [mem_periodFundDomain_iff, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi, j, hj, hy⟩ ↦ by
        rw [show i = 0 by omega, show j = 0 by omega] at hy
        exact hy.trans (Subtype.ext (by change (0 : ℤ) • hexSigma + (0 : ℤ) • hexTau = 0; simp)),
      fun hy ↦ ⟨0, one_pos, 0, one_pos, hy.trans (Subtype.ext (by
        change (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℤ) • hexSigma + (0 : ℤ) • hexTau; simp))⟩⟩]
  simp

end DensityAndPeriodicEnergy

end Papers.arxiv_2511_03353
