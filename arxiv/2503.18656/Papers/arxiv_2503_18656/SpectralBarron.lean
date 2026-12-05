module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Whole-Space Spectral Barron Spaces

This module formalizes Definition 1 and Proposition 3.2 (`prop:barron_embed`) of Ye Feng and
Jianfeng Lu, *Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

## Main declarations

* `Papers.arxiv_2503_18656.Euc`: `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2503_18656.barronWeight`: spectral weight `(1 + ‖ξ‖) ^ s`.
* `Papers.arxiv_2503_18656.BarronSpace`: real-valued spectral Barron Banach space `𝓑ˢ(ℝᵈ)`
  modeled via Hermitian-symmetric weighted `L¹` Fourier transforms, together with its canonical
  injective map `BarronSpace.toTemperedDistribution` into `𝓢'(ℝᵈ, ℂ)`.
* `Papers.arxiv_2503_18656.BarronSpace.eval`: pointwise real evaluation for `s ≥ 0`.
* `Papers.arxiv_2503_18656.BarronSpace.prop_barron_embed_linfty` and
  `Papers.arxiv_2503_18656.BarronSpace.embedCLM`: Proposition 3.2 (`prop:barron_embed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators SchwartzMap

/-- Euclidean space `ℝᵈ` with the standard `ℓ²` norm. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Spectral Barron Weight -/

/-- Spectral Barron frequency weight `(1 + ‖ξ‖) ^ s` for `s ∈ ℝ` and `ξ ∈ ℝᵈ`. -/
def barronWeight {d : ℕ} (s : ℝ) (ξ : Euc d) : ℝ := (1 + ‖ξ‖) ^ s

/-- Definitional unfolding of `barronWeight`. -/
theorem barronWeight_def {d : ℕ} (s : ℝ) (ξ : Euc d) :
    barronWeight s ξ = (1 + ‖ξ‖) ^ s := by
  unfold barronWeight; rfl

/-- The spectral Barron weight is strictly positive everywhere. -/
theorem barronWeight_pos {d : ℕ} (s : ℝ) (ξ : Euc d) : 0 < barronWeight s ξ :=
  Real.rpow_pos_of_pos (by positivity) s

/-- The spectral Barron weight is nonnegative everywhere. -/
theorem barronWeight_nonneg {d : ℕ} (s : ℝ) (ξ : Euc d) : 0 ≤ barronWeight s ξ :=
  (barronWeight_pos s ξ).le

/-- The base `1 + ‖ξ‖` is at least `1`. -/
theorem one_le_one_add_norm {d : ℕ} (ξ : Euc d) : (1 : ℝ) ≤ 1 + ‖ξ‖ :=
  le_add_of_nonneg_right (norm_nonneg ξ)

/-- For `s ≥ 0`, the spectral Barron weight is at least `1`. -/
theorem one_le_barronWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (ξ : Euc d) :
    1 ≤ barronWeight s ξ :=
  Real.one_le_rpow (one_le_one_add_norm ξ) hs

/-- The spectral Barron weight is even: `barronWeight s (-ξ) = barronWeight s ξ`. -/
@[simp]
theorem barronWeight_neg {d : ℕ} (s : ℝ) (ξ : Euc d) :
    barronWeight s (-ξ) = barronWeight s ξ := by
  simp [barronWeight]

/-- At `s = 0`, the spectral Barron weight is identically `1`. -/
@[simp]
theorem barronWeight_zero {d : ℕ} (ξ : Euc d) : barronWeight 0 ξ = 1 := by
  simp [barronWeight]

/-- Multiplicative law for spectral Barron weights in the order exponent. -/
theorem barronWeight_add_exp {d : ℕ} (s t : ℝ) (ξ : Euc d) :
    barronWeight (s + t) ξ = barronWeight s ξ * barronWeight t ξ :=
  Real.rpow_add (by positivity) s t

/-- Reciprocal law for spectral Barron weights. -/
theorem barronWeight_neg_exp {d : ℕ} (s : ℝ) (ξ : Euc d) :
    barronWeight (-s) ξ = (barronWeight s ξ)⁻¹ :=
  Real.rpow_neg (by positivity) s

/-- Product of opposite-order spectral Barron weights is `1`. -/
@[simp]
theorem barronWeight_mul_neg_exp {d : ℕ} (s : ℝ) (ξ : Euc d) :
    barronWeight s ξ * barronWeight (-s) ξ = 1 := by
  rw [barronWeight_neg_exp, mul_inv_cancel₀ (barronWeight_pos s ξ).ne']

/-- Monotonicity of `barronWeight` in the order `s`. -/
theorem barronWeight_mono {d : ℕ} {s s' : ℝ} (h : s ≤ s') (ξ : Euc d) :
    barronWeight s ξ ≤ barronWeight s' ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) h

/-- Submultiplicativity of `barronWeight s` for `s ≥ 0`:
`(1 + ‖ξ + η‖)^s ≤ (1 + ‖ξ‖)^s (1 + ‖η‖)^s`. -/
theorem barronWeight_add_le_mul {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (ξ η : Euc d) :
    barronWeight s (ξ + η) ≤ barronWeight s ξ * barronWeight s η := by
  rw [barronWeight, barronWeight, barronWeight, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  have htri : ‖ξ + η‖ ≤ ‖ξ‖ + ‖η‖ := norm_add_le ξ η
  have hprod : 0 ≤ ‖ξ‖ * ‖η‖ := mul_nonneg (norm_nonneg ξ) (norm_nonneg η)
  nlinarith

/-- Continuity of `ξ ↦ barronWeight s ξ`. -/
theorem continuous_barronWeight {d : ℕ} (s : ℝ) : Continuous (barronWeight (d := d) s) :=
  (continuous_const.add continuous_norm).rpow_const fun ξ ↦
    Or.inl (ne_of_gt (by linarith [norm_nonneg ξ] : (0 : ℝ) < 1 + ‖ξ‖))

/-! ### Elementary Resolvent Weight Inequalities (Proposition 3.4) -/

/-- Pointwise bound `(γ + ‖ξ‖²)⁻¹ ≤ γ⁻¹` for `γ > 0`. -/
theorem inv_add_norm_sq_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ξ : Euc d) :
    (γ + ‖ξ‖ ^ 2)⁻¹ ≤ γ⁻¹ :=
  inv_anti₀ hγ (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))

/-- Positivity of `2 * (√(1 + γ) - 1)` for `γ > 0`. -/
theorem two_mul_sqrt_one_add_sub_one_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < 2 * (Real.sqrt (1 + γ) - 1) := by
  have h1 : (1 : ℝ) < Real.sqrt (1 + γ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + γ) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

/-- Sharp pointwise bound `(1 + ‖ξ‖) / (γ + ‖ξ‖²) ≤ (2 (√(1 + γ) - 1))⁻¹` for `γ > 0`. -/
theorem one_add_norm_div_add_norm_sq_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ξ : Euc d) :
    (1 + ‖ξ‖) / (γ + ‖ξ‖ ^ 2) ≤ (2 * (Real.sqrt (1 + γ) - 1))⁻¹ := by
  have hden1 : 0 < γ + ‖ξ‖ ^ 2 := by positivity
  have hden2 : 0 < 2 * (Real.sqrt (1 + γ) - 1) := two_mul_sqrt_one_add_sub_one_pos hγ
  rw [div_le_iff₀ hden1, inv_mul_eq_div, le_div_iff₀ hden2]
  set c : ℝ := Real.sqrt (1 + γ) - 1
  have hsq : (c + 1) ^ 2 = 1 + γ := by
    dsimp only [c]
    rw [sub_add_cancel, Real.sq_sqrt (by linarith)]
  have hγeq : γ = c ^ 2 + 2 * c := by nlinarith
  nlinarith [sq_nonneg (‖ξ‖ - c)]

/-- Sharp pointwise bound `(1 + ‖ξ‖)² / (γ + ‖ξ‖²) ≤ 1 + γ⁻¹` for `γ > 0`. -/
theorem one_add_norm_sq_div_add_norm_sq_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ξ : Euc d) :
    (1 + ‖ξ‖) ^ 2 / (γ + ‖ξ‖ ^ 2) ≤ 1 + γ⁻¹ := by
  have hden : 0 < γ + ‖ξ‖ ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h1 : (1 + γ⁻¹) * (γ + ‖ξ‖ ^ 2) - (1 + ‖ξ‖) ^ 2 = (γ - ‖ξ‖) ^ 2 / γ := by
    field_simp [hγ.ne']
    ring
  have h2 : 0 ≤ (γ - ‖ξ‖) ^ 2 / γ := div_nonneg (sq_nonneg _) hγ.le
  linarith

/-! ### Hermitian Weighted `L¹` Space & Real Spectral Barron Space -/

theorem hermitian_zero (d : ℕ) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      ((0 : Lp ℂ 1 (volume : Measure (Euc d))) : Euc d → ℂ) (-ξ) =
        starRingEnd ℂ (((0 : Lp ℂ 1 (volume : Measure (Euc d))) : Euc d → ℂ) ξ) := by
  have h0 := Lp.coeFn_zero ℂ 1 (volume : Measure (Euc d))
  have h0neg :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae h0
  filter_upwards [h0, h0neg] with ξ h1 h2
  rw [h2, h1, Pi.zero_apply, Pi.zero_apply, map_zero]

theorem hermitian_add {d : ℕ} {f g : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ))
    (hg : ∀ᵐ ξ ∂(volume : Measure (Euc d)), g (-ξ) = starRingEnd ℂ (g ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (f + g) (-ξ) = starRingEnd ℂ ((f + g) ξ) := by
  have hadd := Lp.coeFn_add f g
  have haddneg :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hadd
  filter_upwards [hadd, haddneg, hf, hg] with ξ h1 h2 h3 h4
  rw [h2, h1, Pi.add_apply, Pi.add_apply, map_add, h3, h4]

theorem hermitian_neg {d : ℕ} {f : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (-f) (-ξ) = starRingEnd ℂ ((-f) ξ) := by
  have hneg := Lp.coeFn_neg f
  have hnegneg :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hneg
  filter_upwards [hneg, hnegneg, hf] with ξ h1 h2 h3
  rw [h2, h1, Pi.neg_apply, Pi.neg_apply, map_neg, h3]

theorem hermitian_sub {d : ℕ} {f g : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ))
    (hg : ∀ᵐ ξ ∂(volume : Measure (Euc d)), g (-ξ) = starRingEnd ℂ (g ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (f - g) (-ξ) = starRingEnd ℂ ((f - g) ξ) := by
  have hsub := Lp.coeFn_sub f g
  have hsubneg :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hsub
  filter_upwards [hsub, hsubneg, hf, hg] with ξ h1 h2 h3 h4
  rw [h2, h1, Pi.sub_apply, Pi.sub_apply, map_sub, h3, h4]

theorem hermitian_smul {d : ℕ} (c : ℝ) {f : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (c • f) (-ξ) = starRingEnd ℂ ((c • f) ξ) := by
  have hsm := Lp.coeFn_smul c f
  have hsmneg :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hsm
  filter_upwards [hsm, hsmneg, hf] with ξ h1 h2 h3
  rw [h2, h1, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, h3]

theorem hermitian_nsmul {d : ℕ} (n : ℕ) {f : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (n • f) (-ξ) = starRingEnd ℂ ((n • f) ξ) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n f]
  exact hermitian_smul (n : ℝ) hf

theorem hermitian_zsmul {d : ℕ} (z : ℤ) {f : Lp ℂ 1 (volume : Measure (Euc d))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (Euc d)), f (-ξ) = starRingEnd ℂ (f ξ)) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), (z • f) (-ξ) = starRingEnd ℂ ((z • f) ξ) := by
  rw [← Int.cast_smul_eq_zsmul ℝ z f]
  exact hermitian_smul (z : ℝ) hf

private theorem isClosed_hermitianLpSet (d : ℕ) :
    IsClosed {g : Lp ℂ 1 (volume : Measure (Euc d)) |
      ∀ᵐ ξ ∂(volume : Measure (Euc d)), g (-ξ) = starRingEnd ℂ (g ξ)} := by
  let mp : MeasurePreserving Neg.neg (volume : Measure (Euc d)) volume :=
    Measure.measurePreserving_neg volume
  let negL : Lp ℂ 1 (volume : Measure (Euc d)) →L[ℝ] Lp ℂ 1 (volume : Measure (Euc d)) :=
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg mp).toContinuousLinearMap.restrictScalars ℝ
  let conjL : Lp ℂ 1 (volume : Measure (Euc d)) →L[ℝ] Lp ℂ 1 (volume : Measure (Euc d)) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 1 (volume : Measure (Euc d))
  have heq : {g : Lp ℂ 1 (volume : Measure (Euc d)) |
      ∀ᵐ ξ ∂(volume : Measure (Euc d)), g (-ξ) = starRingEnd ℂ (g ξ)} =
      {g | negL g = conjL g} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hg
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving g mp
      have h2 := Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g
      filter_upwards [h1, h2, hg] with ξ hξ1 hξ2 hξ3
      change Lp.compMeasurePreserving Neg.neg mp g ξ =
        (Complex.conjCLE.toContinuousLinearMap.compLp g) ξ
      rw [hξ1, hξ2]
      exact hξ3
    · intro h
      have h1 := Lp.coeFn_compMeasurePreserving g mp
      have h2 := Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g
      have h3 : (negL g : Euc d → ℂ) =ᵐ[volume] (conjL g : Euc d → ℂ) := by rw [h]
      filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
      have hneg_eq : (negL g : Euc d → ℂ) ξ = g (-ξ) := hξ1
      have hconj_eq : (conjL g : Euc d → ℂ) ξ = starRingEnd ℂ (g ξ) := hξ2
      rw [← hneg_eq, hξ3, hconj_eq]
  rw [heq]
  exact isClosed_eq negL.continuous conjL.continuous

/-- The real-valued spectral Barron space `𝓑ˢ(ℝᵈ)` of order `s ∈ ℝ`, represented via the
Hermitian-symmetric weighted Fourier transform `ξ ↦ (1 + ‖ξ‖)^s * f̂(ξ)` in `L¹(ℝᵈ; ℂ)`. -/
structure BarronSpace (d : ℕ) (s : ℝ) : Type where
  /-- The weighted Fourier transform `ξ ↦ (1 + ‖ξ‖)^s * f̂(ξ)` in `L¹(ℝᵈ; ℂ)`. -/
  weightedHat : Lp ℂ 1 (volume : Measure (Euc d))
  /-- Hermitian symmetry `g(-ξ) = conj (g ξ)` a.e., ensuring real-valuedness. -/
  isHermitian : ∀ᵐ ξ ∂(volume : Measure (Euc d)),
    weightedHat (-ξ) = starRingEnd ℂ (weightedHat ξ)

namespace BarronSpace

variable {d : ℕ} {s : ℝ}

/-- Extensionality for `BarronSpace d s`: two elements are equal iff their weighted Fourier
transforms coincide in `L¹(ℝᵈ; ℂ)`. -/
@[ext]
theorem ext {u v : BarronSpace d s} (h : u.weightedHat = v.weightedHat) : u = v := by
  cases u; cases v; congr

instance instNormedAddCommGroup : NormedAddCommGroup (BarronSpace d s) where
  add u v := ⟨u.weightedHat + v.weightedHat, hermitian_add u.isHermitian v.isHermitian⟩
  zero := ⟨0, hermitian_zero d⟩
  neg u := ⟨-u.weightedHat, hermitian_neg u.isHermitian⟩
  sub u v := ⟨u.weightedHat - v.weightedHat, hermitian_sub u.isHermitian v.isHermitian⟩
  nsmul n u := ⟨n • u.weightedHat, hermitian_nsmul n u.isHermitian⟩
  zsmul z u := ⟨z • u.weightedHat, hermitian_zsmul z u.isHermitian⟩
  add_assoc a b c := ext (add_assoc a.weightedHat b.weightedHat c.weightedHat)
  zero_add a := ext (zero_add a.weightedHat)
  add_zero a := ext (add_zero a.weightedHat)
  nsmul_zero a := ext (zero_nsmul a.weightedHat)
  nsmul_succ n a := ext (succ_nsmul a.weightedHat n)
  zsmul_zero' a := ext (zero_zsmul a.weightedHat)
  zsmul_succ' n a := ext (by
    change (((n + 1 : ℕ) : ℤ) • a.weightedHat) = ((n : ℤ) • a.weightedHat) + a.weightedHat
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change ((-(n + 1 : ℤ)) • a.weightedHat) = -(((n + 1 : ℕ) : ℤ) • a.weightedHat)
    rw [neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := ext (neg_add_cancel a.weightedHat)
  add_comm a b := ext (add_comm a.weightedHat b.weightedHat)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.weightedHat b.weightedHat)
  norm u := ‖u.weightedHat‖
  dist u v := dist u.weightedHat v.weightedHat
  dist_self u := dist_self u.weightedHat
  dist_comm u v := dist_comm u.weightedHat v.weightedHat
  dist_triangle u v w := dist_triangle u.weightedHat v.weightedHat w.weightedHat
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.weightedHat v.weightedHat = ‖-u.weightedHat + v.weightedHat‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]

instance instNormedSpace : NormedSpace ℝ (BarronSpace d s) where
  smul c u := ⟨c • u.weightedHat, hermitian_smul c u.isHermitian⟩
  one_smul u := ext (one_smul ℝ u.weightedHat)
  mul_smul a b u := ext (mul_smul a b u.weightedHat)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.weightedHat v.weightedHat)
  add_smul a b u := ext (add_smul a b u.weightedHat)
  zero_smul u := ext (zero_smul ℝ u.weightedHat)
  norm_smul_le c u := norm_smul_le c u.weightedHat

@[simp]
theorem weightedHat_zero : (0 : BarronSpace d s).weightedHat = 0 := by rfl

@[simp]
theorem weightedHat_add (u v : BarronSpace d s) :
    (u + v).weightedHat = u.weightedHat + v.weightedHat := by rfl

@[simp]
theorem weightedHat_neg (u : BarronSpace d s) : (-u).weightedHat = -u.weightedHat := by rfl

@[simp]
theorem weightedHat_sub (u v : BarronSpace d s) :
    (u - v).weightedHat = u.weightedHat - v.weightedHat := by rfl

@[simp]
theorem weightedHat_smul (c : ℝ) (u : BarronSpace d s) :
    (c • u).weightedHat = c • u.weightedHat := by rfl

/-- The spectral Barron norm equals the `L¹` norm of `u.weightedHat`. -/
theorem norm_def (u : BarronSpace d s) : ‖u‖ = ‖u.weightedHat‖ := by rfl

/-- Canonical real-linear isometry `BarronSpace d s →ₗᵢ[ℝ] L¹(ℝᵈ; ℂ)`. -/
def toWeightedLpₗᵢ (d : ℕ) (s : ℝ) :
    BarronSpace d s →ₗᵢ[ℝ] Lp ℂ 1 (volume : Measure (Euc d)) where
  toFun := BarronSpace.weightedHat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem toWeightedLpₗᵢ_apply (u : BarronSpace d s) :
    toWeightedLpₗᵢ d s u = u.weightedHat := by
  unfold toWeightedLpₗᵢ; rfl

/-- The spectral Barron space `𝓑ˢ(ℝᵈ)` is a real Banach space. -/
instance instCompleteSpace : CompleteSpace (BarronSpace d s) := by
  rw [completeSpace_iff_isComplete_range (toWeightedLpₗᵢ d s).isometry.isUniformInducing]
  have hrange : Set.range (toWeightedLpₗᵢ d s) =
      {g : Lp ℂ 1 (volume : Measure (Euc d)) |
        ∀ᵐ ξ ∂(volume : Measure (Euc d)), g (-ξ) = starRingEnd ℂ (g ξ)} := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩
      exact u.isHermitian
    · intro hg
      exact ⟨⟨g, hg⟩, rfl⟩
  rw [hrange]
  exact (isClosed_hermitianLpSet d).isComplete

/-- The unweighted Fourier transform representative `f̂(ξ) = (1 + ‖ξ‖)^{-s} * weightedHat(ξ)`. -/
def hat (u : BarronSpace d s) (ξ : Euc d) : ℂ :=
  ((barronWeight (-s) ξ : ℝ) : ℂ) * u.weightedHat ξ

/-- Definitional unfolding of `BarronSpace.hat`. -/
theorem hat_def (u : BarronSpace d s) (ξ : Euc d) :
    u.hat ξ = ((barronWeight (-s) ξ : ℝ) : ℂ) * u.weightedHat ξ := by
  unfold hat; rfl

/-- `u.hat` is strongly measurable a.e. -/
theorem aestronglyMeasurable_hat (u : BarronSpace d s) :
    AEStronglyMeasurable u.hat (volume : Measure (Euc d)) :=
  ((Complex.continuous_ofReal.comp (continuous_barronWeight (-s))).aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable u.weightedHat)

/-- Relation between `‖u.hat ξ‖ * (1 + ‖ξ‖)^s` and `‖u.weightedHat ξ‖`. -/
theorem norm_hat_mul_barronWeight (u : BarronSpace d s) (ξ : Euc d) :
    ‖u.hat ξ‖ * barronWeight s ξ = ‖u.weightedHat ξ‖ := by
  rw [hat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg (-s) ξ)]
  calc barronWeight (-s) ξ * ‖u.weightedHat ξ‖ * barronWeight s ξ
      = (barronWeight s ξ * barronWeight (-s) ξ) * ‖u.weightedHat ξ‖ := by ring
    _ = ‖u.weightedHat ξ‖ := by rw [barronWeight_mul_neg_exp, one_mul]

/-- The spectral Barron norm equals `∫ ξ, ‖f̂(ξ)‖ (1 + ‖ξ‖)^s dξ` (Definition 1). -/
theorem norm_eq_integral (u : BarronSpace d s) :
    ‖u‖ = ∫ ξ : Euc d, ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s := by
  rw [norm_def, L1.norm_eq_integral_norm]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  exact (norm_hat_mul_barronWeight u ξ).symm

/-- `ξ ↦ ‖u.hat ξ‖ * (1 + ‖ξ‖)^s` is integrable. -/
theorem integrable_norm_hat_mul_weight (u : BarronSpace d s) :
    Integrable (fun ξ : Euc d ↦ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by
  have h : (fun ξ : Euc d ↦ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) = fun ξ ↦ ‖u.weightedHat ξ‖ :=
    funext fun ξ ↦ norm_hat_mul_barronWeight u ξ
  rw [h]
  exact (L1.integrable_coeFn u.weightedHat).norm

/-- Hermitian symmetry of `u.hat`: `u.hat (-ξ) = conj (u.hat ξ)` a.e. -/
theorem hat_neg_ae (u : BarronSpace d s) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), u.hat (-ξ) = starRingEnd ℂ (u.hat ξ) := by
  filter_upwards [u.isHermitian] with ξ hξ
  simp only [hat, barronWeight_neg, map_mul, Complex.conj_ofReal, hξ]

/-- `u.hat` is integrable whenever `s ≥ 0`. -/
theorem integrable_hat (hs : 0 ≤ s) (u : BarronSpace d s) : Integrable u.hat := by
  refine (integrable_norm_hat_mul_weight u).mono' (aestronglyMeasurable_hat u)
    (.of_forall fun ξ ↦ ?_)
  calc ‖u.hat ξ‖ = ‖u.hat ξ‖ * 1 := (mul_one _).symm
    _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s :=
      mul_le_mul_of_nonneg_left (one_le_barronWeight hs ξ) (norm_nonneg _)

/-- Linearity of `hat` a.e. -/
theorem hat_zero_ae : (0 : BarronSpace d s).hat =ᵐ[volume] 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure (Euc d))] with ξ hξ
  change ((barronWeight (-s) ξ : ℝ) : ℂ) *
      ((0 : Lp ℂ 1 (volume : Measure (Euc d))) : Euc d → ℂ) ξ = 0
  rw [hξ, Pi.zero_apply, mul_zero]

theorem hat_add_ae (u v : BarronSpace d s) :
    (u + v).hat =ᵐ[volume] fun ξ ↦ u.hat ξ + v.hat ξ := by
  filter_upwards [Lp.coeFn_add u.weightedHat v.weightedHat] with ξ hξ
  simp only [hat, weightedHat_add, hξ, Pi.add_apply, mul_add]

theorem hat_neg_func_ae (u : BarronSpace d s) :
    (-u).hat =ᵐ[volume] fun ξ ↦ -u.hat ξ := by
  filter_upwards [Lp.coeFn_neg u.weightedHat] with ξ hξ
  simp only [hat, weightedHat_neg, hξ, Pi.neg_apply, mul_neg]

theorem hat_sub_ae (u v : BarronSpace d s) :
    (u - v).hat =ᵐ[volume] fun ξ ↦ u.hat ξ - v.hat ξ := by
  filter_upwards [Lp.coeFn_sub u.weightedHat v.weightedHat] with ξ hξ
  simp only [hat, weightedHat_sub, hξ, Pi.sub_apply, mul_sub]

theorem hat_smul_ae (c : ℝ) (u : BarronSpace d s) :
    (c • u).hat =ᵐ[volume] fun ξ ↦ (c : ℂ) * u.hat ξ := by
  filter_upwards [Lp.coeFn_smul c u.weightedHat] with ξ hξ
  simp only [hat, weightedHat_smul, hξ, Pi.smul_apply, Complex.real_smul]
  ring

/-- Construct a `BarronSpace d s` element from an unweighted Hermitian-symmetric Fourier transform
`h : ℝᵈ → ℂ` with `(1 + ‖ξ‖)^s * h(ξ) ∈ L¹(ℝᵈ; ℂ)`. -/
def ofHat (h : Euc d → ℂ)
    (hint : Integrable (fun ξ : Euc d ↦ ((barronWeight s ξ : ℝ) : ℂ) * h ξ))
    (hherm : ∀ᵐ ξ ∂(volume : Measure (Euc d)), h (-ξ) = starRingEnd ℂ (h ξ)) :
    BarronSpace d s where
  weightedHat := (memLp_one_iff_integrable.mpr hint).toLp _
  isHermitian := by
    have hcoe := (memLp_one_iff_integrable.mpr hint).coeFn_toLp
    have hcoeneg :=
      (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hcoe
    filter_upwards [hcoe, hcoeneg, hherm] with ξ h1 h2 h3
    rw [h2, h1, barronWeight_neg, map_mul, Complex.conj_ofReal, h3]

/-- The `hat` of `ofHat h hint hherm` agrees a.e. with `h`. -/
theorem hat_ofHat_ae (h : Euc d → ℂ)
    (hint : Integrable (fun ξ : Euc d ↦ ((barronWeight s ξ : ℝ) : ℂ) * h ξ))
    (hherm : ∀ᵐ ξ ∂(volume : Measure (Euc d)), h (-ξ) = starRingEnd ℂ (h ξ)) :
    (ofHat (s := s) h hint hherm).hat =ᵐ[volume] h := by
  filter_upwards [(memLp_one_iff_integrable.mpr hint).coeFn_toLp] with ξ hξ
  simp only [hat, ofHat, hξ]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (barronWeight (-s) ξ),
    barronWeight_mul_neg_exp, Complex.ofReal_one, one_mul]

/-- The norm of `ofHat h hint hherm` equals `∫ ξ, ‖h ξ‖ * (1 + ‖ξ‖)^s`. -/
theorem norm_ofHat (h : Euc d → ℂ)
    (hint : Integrable (fun ξ : Euc d ↦ ((barronWeight s ξ : ℝ) : ℂ) * h ξ))
    (hherm : ∀ᵐ ξ ∂(volume : Measure (Euc d)), h (-ξ) = starRingEnd ℂ (h ξ)) :
    ‖ofHat (s := s) h hint hherm‖ = ∫ ξ : Euc d, ‖h ξ‖ * (1 + ‖ξ‖) ^ s := by
  rw [norm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hat_ofHat_ae h hint hherm] with ξ hξ
  rw [hξ]

/-- Two elements of `BarronSpace d s` with a.e. equal `hat` functions are equal. -/
theorem ext_hat {u v : BarronSpace d s} (h : u.hat =ᵐ[volume] v.hat) : u = v := by
  apply ext
  apply Lp.ext
  filter_upwards [h] with ξ hξ
  have h1 : u.weightedHat ξ = ((barronWeight s ξ : ℝ) : ℂ) * u.hat ξ := by
    simp only [hat, ← mul_assoc, ← Complex.ofReal_mul, barronWeight_mul_neg_exp,
      Complex.ofReal_one, one_mul]
  have h2 : v.weightedHat ξ = ((barronWeight s ξ : ℝ) : ℂ) * v.hat ξ := by
    simp only [hat, ← mul_assoc, ← Complex.ofReal_mul, barronWeight_mul_neg_exp,
      Complex.ofReal_one, one_mul]
  rw [h1, h2, hξ]

/-! ### Canonical Tempered Distribution Realization (Definition 1) -/

/-- Auxiliary continuous linear equivalence `x ↦ c • x` on `ℝᵈ` for `c ≠ 0`. -/
private def scaleCLE (d : ℕ) (c : ℝ) (hc : c ≠ 0) : Euc d ≃L[ℝ] Euc d where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  map_add' x y := smul_add c x y
  map_smul' r x := by simp only [RingHom.id_apply]; rw [smul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Auxiliary continuous linear map `𝓢(ℝᵈ, ℂ) →L[ℂ] 𝓢(ℝᵈ, ℂ)` mapping a Schwartz test function
`φ` to `ξ ↦ ∫ x, φ(x) e^{i ⟨x, ξ⟩} dx = (𝓕⁻ φ)(ξ / (2π))`. -/
private def angularInvFourierSchwartz (d : ℕ) :
    𝓢(Euc d, ℂ) →L[ℂ] 𝓢(Euc d, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleCLE d (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity)))).comp
    (FourierTransform.fourierInvCLM ℂ 𝓢(Euc d, ℂ))

private theorem angularInvFourierSchwartz_apply (φ : 𝓢(Euc d, ℂ)) (ξ : Euc d) :
    angularInvFourierSchwartz d φ ξ =
      ∫ x : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * φ x := by
  unfold angularInvFourierSchwartz
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    scaleCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    FourierTransform.fourierInvCLM_apply, SchwartzMap.fourierInv_coe, Function.comp_apply]
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_smul_right, smul_eq_mul]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : (↑(2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, ξ⟫)) : ℂ) * Complex.I =
      Complex.I * (⟪x, ξ⟫ : ℂ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_comm]
  rw [harg]

/-- Auxiliary polynomial-weight domination of a Schwartz function by `(1 + ‖ξ‖)^s`. -/
private theorem schwartz_norm_le_weight (s : ℝ) (ψ : 𝓢(Euc d, ℂ)) (ξ : Euc d) :
    let k : ℕ := Nat.ceil (max 0 (-s))
    ‖ψ ξ‖ ≤ (2 ^ k * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ)) *
      (1 + ‖ξ‖) ^ s := by
  intro k
  set C := 2 ^ k * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ)
  have hC0 : 0 ≤ C := by positivity
  have h0ξ := SchwartzMap.le_seminorm ℂ 0 0 ψ ξ
  have hkξ := SchwartzMap.le_seminorm ℂ k 0 ψ ξ
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0ξ hkξ
  have hpow : (1 + ‖ξ‖) ^ k ≤ 2 ^ k * (1 + ‖ξ‖ ^ k) := by
    by_cases hle : ‖ξ‖ ≤ 1
    · calc (1 + ‖ξ‖) ^ k ≤ (1 + 1) ^ k := by gcongr
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * (1 + ‖ξ‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg ξ) k]
    · push Not at hle
      calc (1 + ‖ξ‖) ^ k ≤ (‖ξ‖ + ‖ξ‖) ^ k := by gcongr
        _ = 2 ^ k * ‖ξ‖ ^ k := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ k * (1 + ‖ξ‖ ^ k) := by gcongr; linarith
  have hbound : (1 + ‖ξ‖) ^ k * ‖ψ ξ‖ ≤ C := by
    calc (1 + ‖ξ‖) ^ k * ‖ψ ξ‖
        ≤ 2 ^ k * (1 + ‖ξ‖ ^ k) * ‖ψ ξ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ k * (‖ψ ξ‖ + ‖ξ‖ ^ k * ‖ψ ξ‖) := by ring
      _ ≤ C := by dsimp only [C]; gcongr
  have hsk : -s ≤ (k : ℝ) := (le_max_right 0 (-s)).trans (Nat.le_ceil _)
  have hw : (1 + ‖ξ‖) ^ (-s) ≤ (1 + ‖ξ‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) hsk
  have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ k := by positivity
  calc ‖ψ ξ‖ ≤ C / (1 + ‖ξ‖) ^ k := (le_div_iff₀' hpos).mpr hbound
    _ ≤ C / (1 + ‖ξ‖) ^ (-s) :=
        div_le_div_of_nonneg_left hC0 (Real.rpow_pos_of_pos (by positivity) (-s)) hw
    _ = C * (1 + ‖ξ‖) ^ s := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]

private theorem integrable_hat_mul_schwartz (u : BarronSpace d s) (ψ : 𝓢(Euc d, ℂ)) :
    Integrable (fun ξ : Euc d ↦ u.hat ξ * ψ ξ) := by
  let k : ℕ := Nat.ceil (max 0 (-s))
  set C := 2 ^ k * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ)
  refine ((integrable_norm_hat_mul_weight u).const_mul C).mono'
    ((aestronglyMeasurable_hat u).mul ψ.continuous.aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  calc ‖u.hat ξ‖ * ‖ψ ξ‖ ≤ ‖u.hat ξ‖ * (C * (1 + ‖ξ‖) ^ s) :=
        mul_le_mul_of_nonneg_left (schwartz_norm_le_weight s ψ ξ) (norm_nonneg _)
    _ = C * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by ring

/-- Canonical realization of a spectral Barron element `u ∈ 𝓑ˢ(ℝᵈ)` as a tempered distribution
in `𝓢'(ℝᵈ, ℂ)` (Definition 1): `⟨u, φ⟩ = ∫ ξ, f̂(ξ) (∫ x, φ(x) e^{i ⟨x, ξ⟩} dx) dξ`. -/
def toTemperedDistribution (u : BarronSpace d s) : 𝓢'(Euc d, ℂ) :=
  let k : ℕ := Nat.ceil (max 0 (-s))
  let M : 𝓢(Euc d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∫ ξ : Euc d, u.hat ξ * ψ ξ
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [add_apply, mul_add]
        exact integral_add (integrable_hat_mul_schwartz u ψ₁) (integrable_hat_mul_schwartz u ψ₂)
      map_smul' := fun c ψ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun ξ : Euc d ↦ u.hat ξ * (c * ψ ξ)) =
            fun ξ ↦ c * (u.hat ξ * ψ ξ) := by ext ξ; ring
        rw [h, integral_const_mul] }
  have hM : Continuous M := by
    refine WithSeminorms.continuous_normedSpace_rng ℂ (schwartz_withSeminorms ℂ (Euc d) ℂ) M ?_
    refine ⟨{(0, 0), (k, 0)}, ⟨2 ^ (k + 1) * ‖u‖, by positivity⟩, fun ψ ↦ ?_⟩
    change ‖∫ ξ : Euc d, u.hat ξ * ψ ξ‖ ≤
      ((⟨2 ^ (k + 1) * ‖u‖, by positivity⟩ : ℝ≥0) : ℝ) *
        (Finset.sup {(0, 0), (k, 0)} (schwartzSeminormFamily ℂ (Euc d) ℂ)) ψ
    have hsup0 : SchwartzMap.seminorm ℂ 0 0 ψ ≤
        (Finset.sup {(0, 0), (k, 0)} (schwartzSeminormFamily ℂ (Euc d) ℂ)) ψ :=
      Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euc d) ℂ) (b := (0, 0)) (by simp)) ψ
    have hsupk : SchwartzMap.seminorm ℂ k 0 ψ ≤
        (Finset.sup {(0, 0), (k, 0)} (schwartzSeminormFamily ℂ (Euc d) ℂ)) ψ :=
      Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euc d) ℂ) (b := (k, 0)) (by simp)) ψ
    set S := (Finset.sup {(0, 0), (k, 0)} (schwartzSeminormFamily ℂ (Euc d) ℂ)) ψ
    calc ‖∫ ξ : Euc d, u.hat ξ * ψ ξ‖
        ≤ ∫ ξ : Euc d, ‖u.hat ξ * ψ ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Euc d, (2 ^ (k + 1) * S) * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_norm_hat_mul_weight u).const_mul _) (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul]
          have hψ := schwartz_norm_le_weight s ψ ξ
          have hle : 2 ^ k * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ) ≤
              2 ^ (k + 1) * S := by
            rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (add_le_add hsup0 hsupk)
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
          have hψ' : ‖ψ ξ‖ ≤ (2 ^ (k + 1) * S) * (1 + ‖ξ‖) ^ s :=
            hψ.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) s))
          calc ‖u.hat ξ‖ * ‖ψ ξ‖ ≤ ‖u.hat ξ‖ * ((2 ^ (k + 1) * S) * (1 + ‖ξ‖) ^ s) :=
                mul_le_mul_of_nonneg_left hψ' (norm_nonneg _)
            _ = (2 ^ (k + 1) * S) * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s) := by ring
      _ = (2 ^ (k + 1) * S) * ‖u‖ := by rw [integral_const_mul, ← norm_eq_integral]
      _ = (2 ^ (k + 1) * ‖u‖) * S := by ring
  (ContinuousLinearMap.mk M hM).comp (angularInvFourierSchwartz d)

/-- Evaluation formula for `BarronSpace.toTemperedDistribution`. -/
theorem toTemperedDistribution_apply (u : BarronSpace d s) (φ : 𝓢(Euc d, ℂ)) :
    u.toTemperedDistribution φ =
      ∫ ξ : Euc d, u.hat ξ * (∫ x : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * φ x) := by
  change ∫ ξ : Euc d, u.hat ξ * angularInvFourierSchwartz d φ ξ = _
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [angularInvFourierSchwartz_apply]

/-- The realization `BarronSpace.toTemperedDistribution : 𝓑ˢ(ℝᵈ) → 𝓢'(ℝᵈ, ℂ)` is injective. -/
theorem toTemperedDistribution_injective :
    Function.Injective (toTemperedDistribution (d := d) (s := s)) := by
  intro u v huv
  apply ext_hat
  have hzero : ∀ ψ : 𝓢(Euc d, ℂ), ∫ ξ : Euc d, (u.hat ξ - v.hat ξ) * ψ ξ = 0 := by
    intro ψ
    let φ : 𝓢(Euc d, ℂ) :=
      (FourierTransform.fourierCLM ℂ 𝓢(Euc d, ℂ))
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (scaleCLE d (2 * Real.pi) (by positivity))) ψ)
    have hψ : angularInvFourierSchwartz d φ = ψ := by
      ext ξ
      unfold angularInvFourierSchwartz
      simp only [φ, ContinuousLinearMap.comp_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleCLE,
        ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [FourierTransform.fourierInvCLM_apply, FourierTransform.fourierCLM_apply,
        FourierPair.fourierInv_fourier_eq]
      simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, ContinuousLinearEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have hEq := congrArg (fun T : 𝓢'(Euc d, ℂ) ↦ T φ) huv
    change (∫ ξ : Euc d, u.hat ξ * angularInvFourierSchwartz d φ ξ) =
      ∫ ξ : Euc d, v.hat ξ * angularInvFourierSchwartz d φ ξ at hEq
    rw [hψ] at hEq
    have hsub : (fun ξ : Euc d ↦ (u.hat ξ - v.hat ξ) * ψ ξ) =
        fun ξ ↦ u.hat ξ * ψ ξ - v.hat ξ * ψ ξ := by ext ξ; ring
    rw [hsub, integral_sub (integrable_hat_mul_schwartz u ψ) (integrable_hat_mul_schwartz v ψ),
      hEq, sub_self]
  have hloc : LocallyIntegrable (fun ξ : Euc d ↦ u.hat ξ - v.hat ξ) volume := by
    have hloc1 : ∀ w : BarronSpace d s, LocallyIntegrable w.hat volume := fun w x ↦ by
      refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
      have hbdd : ∃ M : ℝ, ∀ ξ ∈ Metric.closedBall x 1, (1 + ‖ξ‖) ^ (-s) ≤ M :=
        ⟨(1 + (‖x‖ + 1)) ^ (max 0 (-s)), fun ξ hξ ↦ by
          have hξn : ‖ξ‖ ≤ ‖x‖ + 1 := by
            have := Metric.mem_closedBall.mp hξ
            rw [dist_eq_norm] at this
            linarith [norm_sub_norm_le ξ x]
          calc (1 + ‖ξ‖) ^ (-s)
              ≤ (1 + ‖ξ‖) ^ (max 0 (-s)) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (le_max_right _ _)
            _ ≤ (1 + (‖x‖ + 1)) ^ (max 0 (-s)) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (le_max_left _ _)⟩
      obtain ⟨M, hM⟩ := hbdd
      refine ((L1.integrable_coeFn w.weightedHat).norm.const_mul (max M 0)).integrableOn.mono'
        (aestronglyMeasurable_hat w).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      rw [hat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg (-s) ξ)]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
    exact (hloc1 u).sub (hloc1 v)
  have hae : ∀ᵐ ξ ∂(volume : Measure (Euc d)), u.hat ξ - v.hat ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro φ hφ_cd hφ_cs
    let ψ : 𝓢(Euc d, ℂ) :=
      (hφ_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_cd)
    have h0 := hzero ψ
    have hcomm : (fun ξ : Euc d ↦ (φ ξ : ℝ) • (u.hat ξ - v.hat ξ)) =
        fun ξ ↦ (u.hat ξ - v.hat ξ) * ψ ξ := by
      ext ξ
      change (φ ξ : ℂ) * (u.hat ξ - v.hat ξ) = (u.hat ξ - v.hat ξ) * (φ ξ : ℂ)
      ring
    rw [hcomm]
    exact h0
  filter_upwards [hae] with ξ hξ
  exact sub_eq_zero.mp hξ

/-! ### Pointwise Evaluation and Embeddings (Proposition 3.2) -/

/-- Pointwise real evaluation `f(x) = Re ∫ f̂(ξ) e^{i ⟨x, ξ⟩} dξ` for `u ∈ 𝓑ˢ(ℝᵈ)`.
For `s ≥ 0`, Hermitian symmetry ensures the integral is purely real. -/
def eval (u : BarronSpace d s) (x : Euc d) : ℝ :=
  (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ).re

/-- Definitional unfolding of `BarronSpace.eval`. -/
theorem eval_def (u : BarronSpace d s) (x : Euc d) :
    u.eval x = (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ).re := by
  unfold eval; rfl

/-- Integrability of the Fourier inversion integrand `ξ ↦ e^{i ⟨x, ξ⟩} u.hat ξ` for `s ≥ 0`. -/
theorem integrable_exp_mul_hat (hs : 0 ≤ s) (u : BarronSpace d s) (x : Euc d) :
    Integrable (fun ξ : Euc d ↦ Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by
  refine (integrable_hat hs u).norm.mono'
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
      (aestronglyMeasurable_hat u)) (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- By Hermitian symmetry, the Fourier inversion integral is purely real. -/
theorem ofReal_eval (hs : 0 ≤ s) (u : BarronSpace d s) (x : Euc d) :
    (u.eval x : ℂ) = ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ := by
  let f : Euc d → ℂ := fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ
  have hf : Integrable f := integrable_exp_mul_hat hs u x
  have hf_conj : Integrable (fun ξ ↦ starRingEnd ℂ (f ξ)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hf_neg : Integrable (fun ξ ↦ f (-ξ)) :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).integrable_comp_of_integrable hf
  have hdiff : starRingEnd ℂ (∫ ξ : Euc d, f ξ) - ∫ ξ : Euc d, f ξ = 0 := by
    rw [← integral_conj, ← integral_neg_eq_self f volume, ← integral_sub hf_conj hf_neg]
    have hae : (fun ξ : Euc d ↦ starRingEnd ℂ (f ξ) - f (-ξ)) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [u.hat_neg_ae] with ξ hξ
      dsimp only [f]
      rw [map_mul, hξ, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_neg_right, Complex.ofReal_neg, neg_mul, mul_neg, sub_self]
    rw [integral_congr_ae hae, integral_zero]
  exact Complex.conj_eq_iff_re.mp (sub_eq_zero.mp hdiff)

/-- **Proposition 3.2 (1)** (`prop:barron_embed`): `𝓑ˢ(ℝᵈ) ↪ L^∞(ℝᵈ)` with
`|f(x)| ≤ ‖f‖_{𝓑ˢ(ℝᵈ)}` for all `s ≥ 0` and `x ∈ ℝᵈ`. -/
theorem prop_barron_embed_linfty (hs : 0 ≤ s) (u : BarronSpace d s) (x : Euc d) :
    |u.eval x| ≤ ‖u‖ := by
  have hre : |u.eval x| = ‖(u.eval x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hre, ofReal_eval hs u x, norm_eq_integral]
  calc ‖∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ‖
      ≤ ∫ ξ : Euc d, ‖Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : Euc d, ‖u.hat ξ‖ := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ ∫ ξ : Euc d, ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s := by
        refine integral_mono (integrable_hat hs u).norm (integrable_norm_hat_mul_weight u)
          fun ξ ↦ ?_
        calc ‖u.hat ξ‖ = ‖u.hat ξ‖ * 1 := (mul_one _).symm
          _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ s :=
            mul_le_mul_of_nonneg_left (one_le_barronWeight hs ξ) (norm_nonneg _)

/-- Evaluation of `0` is `0`. -/
@[simp]
theorem eval_zero (x : Euc d) : (0 : BarronSpace d s).eval x = 0 := by
  rw [eval]
  have h : (fun ξ : Euc d ↦ Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
      (0 : BarronSpace d s).hat ξ) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hat_zero_ae (d := d) (s := s)] with ξ hξ
    simp [hξ]
  rw [integral_congr_ae h, integral_zero, Complex.zero_re]

/-- Additivity of `eval` for `s ≥ 0`. -/
theorem eval_add (hs : 0 ≤ s) (u v : BarronSpace d s) (x : Euc d) :
    (u + v).eval x = u.eval x + v.eval x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ofReal_eval hs, ofReal_eval hs, ofReal_eval hs,
    ← integral_add (integrable_exp_mul_hat hs u x) (integrable_exp_mul_hat hs v x)]
  refine integral_congr_ae ?_
  filter_upwards [hat_add_ae u v] with ξ hξ
  rw [hξ, mul_add]

/-- Negation of `eval` for `s ≥ 0`. -/
theorem eval_neg (hs : 0 ≤ s) (u : BarronSpace d s) (x : Euc d) :
    (-u).eval x = -u.eval x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ofReal_eval hs, ofReal_eval hs, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hat_neg_func_ae u] with ξ hξ
  rw [hξ, mul_neg]

/-- Subtraction of `eval` for `s ≥ 0`. -/
theorem eval_sub (hs : 0 ≤ s) (u v : BarronSpace d s) (x : Euc d) :
    (u - v).eval x = u.eval x - v.eval x := by
  rw [sub_eq_add_neg, eval_add hs, eval_neg hs, sub_eq_add_neg]

/-- Scalar multiplication of `eval` for `s ≥ 0`. -/
theorem eval_smul (hs : 0 ≤ s) (c : ℝ) (u : BarronSpace d s) (x : Euc d) :
    (c • u).eval x = c * u.eval x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_eval hs, ofReal_eval hs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hat_smul_ae c u] with ξ hξ
  rw [hξ]; ring

/-- Auxiliary integrability for `embedCLM`. -/
private theorem integrable_embed_hat {s s' : ℝ} (h : s ≤ s') (u : BarronSpace d s') :
    Integrable (fun ξ : Euc d ↦ ((barronWeight s ξ : ℝ) : ℂ) * u.hat ξ) := by
  refine (integrable_norm_hat_mul_weight u).mono'
    (((Complex.continuous_ofReal.comp (continuous_barronWeight s)).aestronglyMeasurable).mul
      (aestronglyMeasurable_hat u))
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s ξ), mul_comm]
  exact mul_le_mul_of_nonneg_left (barronWeight_mono h ξ) (norm_nonneg _)

/-- **Proposition 3.2 (2)** (`prop:barron_embed`): continuous embedding
`𝓑^{s'}(ℝᵈ) ↪ 𝓑ˢ(ℝᵈ)` for `s ≤ s'` with operator norm `≤ 1`. -/
def embedCLM {s s' : ℝ} (h : s ≤ s') : BarronSpace d s' →L[ℝ] BarronSpace d s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofHat (s := s) u.hat (integrable_embed_hat h u) u.hat_neg_ae
      map_add' := fun u v ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_embed_hat h (u + v)) (u + v).hat_neg_ae,
          hat_ofHat_ae _ (integrable_embed_hat h u) u.hat_neg_ae,
          hat_ofHat_ae _ (integrable_embed_hat h v) v.hat_neg_ae,
          hat_add_ae (ofHat (s := s) u.hat (integrable_embed_hat h u) u.hat_neg_ae)
            (ofHat (s := s) v.hat (integrable_embed_hat h v) v.hat_neg_ae),
          hat_add_ae u v] with ξ h1 h2 h3 h4 h5
        rw [h1, h4, h2, h3, h5]
      map_smul' := fun c u ↦ by
        apply ext_hat
        filter_upwards [hat_ofHat_ae _ (integrable_embed_hat h (c • u)) (c • u).hat_neg_ae,
          hat_ofHat_ae _ (integrable_embed_hat h u) u.hat_neg_ae,
          hat_smul_ae c (ofHat (s := s) u.hat (integrable_embed_hat h u) u.hat_neg_ae),
          hat_smul_ae c u] with ξ h1 h2 h3 h4
        change (ofHat (s := s) (c • u).hat _ _).hat ξ = (c • ofHat (s := s) u.hat _ _).hat ξ
        rw [h1, h3, h2, h4] }
    1
    (fun u ↦ by
      change ‖ofHat (s := s) u.hat (integrable_embed_hat h u) u.hat_neg_ae‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_ofHat, norm_eq_integral]
      refine integral_mono ?_ (integrable_norm_hat_mul_weight u) fun ξ ↦
        mul_le_mul_of_nonneg_left (barronWeight_mono h ξ) (norm_nonneg _)
      convert (integrable_embed_hat h u).norm using 1
      ext ξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s ξ), mul_comm]
      rfl)

/-- `embedCLM` preserves `hat` a.e. -/
theorem hat_embedCLM_ae {s s' : ℝ} (h : s ≤ s') (u : BarronSpace d s') :
    (embedCLM h u).hat =ᵐ[volume] u.hat :=
  hat_ofHat_ae _ (integrable_embed_hat h u) u.hat_neg_ae

/-- **Proposition 3.2 (2)** (`prop:barron_embed`): norm bound `‖embedCLM h u‖ ≤ ‖u‖`. -/
theorem norm_embedCLM_le {s s' : ℝ} (h : s ≤ s') (u : BarronSpace d s') :
    ‖embedCLM h u‖ ≤ ‖u‖ := by
  have hop : ‖embedCLM (d := d) h‖ ≤ 1 := by
    unfold embedCLM
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖embedCLM h u‖ ≤ ‖embedCLM (d := d) h‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- `embedCLM` preserves pointwise evaluation. -/
theorem eval_embedCLM {s s' : ℝ} (hs' : 0 ≤ s') (h : s ≤ s') (u : BarronSpace d s') (x : Euc d) :
    (embedCLM h u).eval x = u.eval x := by
  rw [eval_def]
  have heq : ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * (embedCLM h u).hat ξ =
      ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hat_embedCLM_ae h u] with ξ hξ
    rw [hξ]
  rw [heq, ← ofReal_eval hs' u x, Complex.ofReal_re]

/-- `embedCLM` is injective. -/
theorem embedCLM_injective {s s' : ℝ} (h : s ≤ s') :
    Function.Injective (embedCLM (d := d) h) := by
  intro u v huv
  apply ext_hat
  have h1 := hat_embedCLM_ae h u
  have h2 := hat_embedCLM_ae h v
  rw [huv] at h1
  exact h1.symm.trans h2

/-- Composition of order embeddings. -/
theorem embedCLM_comp {s₁ s₂ s₃ : ℝ} (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃) (u : BarronSpace d s₃) :
    embedCLM h₁₂ (embedCLM h₂₃ u) = embedCLM (h₁₂.trans h₂₃) u := by
  apply ext_hat
  exact (hat_embedCLM_ae h₁₂ _).trans ((hat_embedCLM_ae h₂₃ u).trans (hat_embedCLM_ae _ u).symm)

end BarronSpace

end Papers.arxiv_2503_18656

end
end
