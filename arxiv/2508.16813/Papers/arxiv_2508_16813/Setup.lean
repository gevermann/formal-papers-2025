module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SphericalLevy
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic

import PaperLib.NumberTheory.Modular.TruncatedDomain
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# Setup for Random Weight-$k$ Cusp Forms on $\mathrm{SL}_2(\mathbb{Z})$

Foundational setup for level-one weight-$k$ random cusp forms on the modular surface:
1. Dimension `dimCuspForm k` and asymptotics (`k/26 ≤ N_k ≤ k/12`, `|N_k - k/12| ≤ 7/6`).
2. Petersson geometry (`peterssonNorm`, `IsPeterssonONB`, `peterssonBasis`, unitary ONB change).
3. Fundamental-domain subdomains (`ellipticPoint`, `ellipticNbhd`, `bulkDomain`, `fdTrunc`).
4. Spherical random cusp form `randomCuspForm`, normalized field `normalizedRandomCuspForm`,
   `supNormOn`, `lpNormOn`, `covarKernel`, and ONB-invariance of covariance and induced laws.
5. Gaussian coupling (`gaussianMeasure`, `zetaNorm`, `gaussianNormalizedCuspForm`), exact chi
   expectation `E[ζ_N]`, polar factorization `E[|Z_k|] = E[ζ_N] E[|h_k|]`, and modulus mean.

## Source correspondence

Formalizes the setup of `random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`):
`\label{eq:gk rand cusp form}`, `\label{eq:G_{k}=zeta gk}`, `\label{eq:var to exp}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Complex MeasureTheory Metric Module ProbabilityTheory Set
open UpperHalfPlane hiding I
open TauCeti.Probability
open scoped ComplexOrder Matrix MatrixGroups ModularForm Real

/-! ### 1. Dimension `N_k` and Asymptotics -/

section Dimension

/-- Complex dimension `N_k = \dim_{\mathbb{C}} S_k(\mathrm{SL}_2(\mathbb{Z}))`. -/
def dimCuspForm (k : ℕ) : ℕ := Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ))

/-- Unfolding lemma for `dimCuspForm`. -/
theorem dimCuspForm_def (k : ℕ) :
    dimCuspForm k = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) := rfl

/-- Exact dimension formula for level-one cusp forms of even weight `k`. -/
theorem dimCuspForm_eq {k : ℕ} (hk : Even k) :
    dimCuspForm k = if k ≡ 2 [MOD 12] then k / 12 - 1 else k / 12 :=
  CuspForm.dimension_level_one k hk

/-- For even `k`, `dimCuspForm k ≥ 1` if and only if `12 ≤ k` and `k ≠ 14`. -/
theorem dimCuspForm_pos_iff {k : ℕ} (hk : Even k) : 1 ≤ dimCuspForm k ↔ 12 ≤ k ∧ k ≠ 14 := by
  rw [dimCuspForm_eq hk]; obtain ⟨m, rfl⟩ := hk
  split_ifs with h <;> rw [Nat.ModEq] at h <;> omega

/-- For even `k`, `dimCuspForm k ≤ k / 12`. -/
theorem dimCuspForm_le_div_twelve {k : ℕ} (hk : Even k) :
    (dimCuspForm k : ℝ) ≤ (k : ℝ) / 12 := by
  have hnat : dimCuspForm k ≤ k / 12 := by rw [dimCuspForm_eq hk]; split_ifs <;> omega
  calc
    (dimCuspForm k : ℝ) ≤ ((k / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ (k : ℝ) / 12 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self k 12

/-- For even `k ≥ 12` with `k ≠ 14`, `(k : ℝ) / 26 ≤ dimCuspForm k` (sharp at `k = 26`). -/
theorem div_26_le_dimCuspForm {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14) :
    (k : ℝ) / 26 ≤ dimCuspForm k := by
  have hnat : k ≤ dimCuspForm k * 26 := by
    rw [dimCuspForm_eq hk]; obtain ⟨m, rfl⟩ := hk
    split_ifs with h <;> rw [Nat.ModEq] at h <;> omega
  rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat

/-- For every even `k`, `|(dimCuspForm k : ℝ) - k / 12| ≤ 7 / 6` (sharp at `k ≡ 2 [MOD 12]`). -/
theorem abs_dimCuspForm_sub_div_twelve_le {k : ℕ} (hk : Even k) :
    |(dimCuspForm k : ℝ) - (k : ℝ) / 12| ≤ 7 / 6 := by
  rw [dimCuspForm_eq hk]
  have hdm : (k : ℝ) = 12 * ((k / 12 : ℕ) : ℝ) + ((k % 12 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 12).symm
  have hmod_lt : ((k % 12 : ℕ) : ℝ) < 12 := by exact_mod_cast Nat.mod_lt k (by norm_num)
  have hmod_nn : (0 : ℝ) ≤ ((k % 12 : ℕ) : ℝ) := Nat.cast_nonneg _
  split_ifs with h <;> rw [Nat.ModEq] at h
  · have hm : ((k % 12 : ℕ) : ℝ) = 2 := by exact_mod_cast h
    rcases eq_or_ne (k / 12) 0 with hq | hq
    · have hqn : ((k / 12 : ℕ) : ℝ) = 0 := by exact_mod_cast hq
      rw [hq, Nat.zero_sub, Nat.cast_zero, zero_sub, abs_neg, hdm, hqn, hm]; norm_num
    · have hcast : ((k / 12 - 1 : ℕ) : ℝ) = ((k / 12 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hq), Nat.cast_one]
      rw [hcast, hdm, hm,
        show ((k / 12 : ℕ) : ℝ) - 1 - (12 * ((k / 12 : ℕ) : ℝ) + 2) / 12 = -(7 / 6) by ring,
        abs_neg]
      norm_num
  · rw [hdm, show ((k / 12 : ℕ) : ℝ) - (12 * ((k / 12 : ℕ) : ℝ) + ((k % 12 : ℕ) : ℝ)) / 12 =
        -((k % 12 : ℕ) : ℝ) / 12 by ring,
      abs_div, abs_neg, abs_of_nonneg hmod_nn, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith

end Dimension

/-! ### 2. Petersson Inner Product and Orthonormal Bases -/

section Petersson

/-- Squared Petersson norm `‖f‖₂² = Re ⟨f, f⟩_PS` of a level-one weight-`k` cusp form. -/
def peterssonNormSq {k : ℤ} (f : CuspForm 𝒮ℒ k) : ℝ := (CuspForm.peterssonInnerFd f f).re

/-- Unfolding lemma for `peterssonNormSq`. -/
theorem peterssonNormSq_def {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    peterssonNormSq f = (CuspForm.peterssonInnerFd f f).re := rfl

/-- `peterssonNormSq` is nonnegative. -/
theorem peterssonNormSq_nonneg {k : ℤ} (f : CuspForm 𝒮ℒ k) : 0 ≤ peterssonNormSq f :=
  CuspForm.peterssonInnerFd_self_re_nonneg f

/-- Petersson self-pairing equals the coerced real squared norm. -/
theorem peterssonInnerFd_self_eq_normSq {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    CuspForm.peterssonInnerFd f f = (peterssonNormSq f : ℂ) :=
  Complex.ext rfl (CuspForm.peterssonInnerFd_self_im f)

/-- Petersson `L²` norm `‖f‖₂ = √(Re ⟨f, f⟩_PS)` of a level-one weight-`k` cusp form. -/
def peterssonNorm {k : ℤ} (f : CuspForm 𝒮ℒ k) : ℝ := Real.sqrt (peterssonNormSq f)

/-- Unfolding lemma for `peterssonNorm`. -/
theorem peterssonNorm_def {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    peterssonNorm f = Real.sqrt (peterssonNormSq f) := rfl

/-- `peterssonNorm` is nonnegative. -/
theorem peterssonNorm_nonneg {k : ℤ} (f : CuspForm 𝒮ℒ k) : 0 ≤ peterssonNorm f :=
  Real.sqrt_nonneg _

/-- Squaring `peterssonNorm` recovers `peterssonNormSq`. -/
theorem peterssonNorm_sq {k : ℤ} (f : CuspForm 𝒮ℒ k) : peterssonNorm f ^ 2 = peterssonNormSq f :=
  Real.sq_sqrt (peterssonNormSq_nonneg f)

/-- Petersson norm of zero is zero. -/
@[simp]
theorem peterssonNorm_zero {k : ℤ} : peterssonNorm (0 : CuspForm 𝒮ℒ k) = 0 := by
  simp [peterssonNorm_def, peterssonNormSq_def]

/-- A cusp form has vanishing Petersson norm if and only if it is zero. -/
theorem peterssonNorm_eq_zero_iff {k : ℤ} (f : CuspForm 𝒮ℒ k) : peterssonNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ (CuspForm.peterssonInnerFd_self_eq_zero f).mp ?_, fun h ↦ h ▸ peterssonNorm_zero⟩
  have hsq : peterssonNormSq f = 0 := by simpa [h] using (peterssonNorm_sq f).symm
  rw [peterssonInnerFd_self_eq_normSq, hsq, Complex.ofReal_zero]

/-- Predicate asserting that `B` is a Petersson-orthonormal basis of `CuspForm 𝒮ℒ (k : ℤ)`. -/
def IsPeterssonONB {k : ℕ} (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) : Prop :=
  ∀ i j, CuspForm.peterssonInnerFd (B i) (B j) = if i = j then 1 else 0

/-- Unfolding lemma for `IsPeterssonONB`. -/
theorem isPeterssonONB_def {k : ℕ} (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    IsPeterssonONB B = ∀ i j, CuspForm.peterssonInnerFd (B i) (B j) = if i = j then 1 else 0 :=
  rfl

/-- Characterization of `IsPeterssonONB`. -/
@[simp, grind =]
theorem isPeterssonONB_iff {k : ℕ} (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    IsPeterssonONB B ↔ ∀ i j, CuspForm.peterssonInnerFd (B i) (B j) = if i = j then 1 else 0 :=
  Iff.rfl

section PeterssonInnerSpace

/-- Local normed additive commutative group instance induced by the Petersson inner product. -/
local instance instCuspFormNormedAddCommGroup (k : ℤ) : NormedAddCommGroup (CuspForm 𝒮ℒ k) :=
  CuspForm.peterssonInnerCore.toNormedAddCommGroup

/-- Local complex inner product space instance induced by the Petersson inner product. -/
local instance instCuspFormInnerProductSpace (k : ℤ) : InnerProductSpace ℂ (CuspForm 𝒮ℒ k) :=
  InnerProductSpace.ofCore CuspForm.peterssonInnerCore.toCore

/-- Local finite-dimensionality instance for level-one cusp forms. -/
local instance instCuspFormFiniteDimensional (k : ℤ) : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) :=
  .of_injective _ CuspForm.toModularFormₗ_injective

private theorem inner_eq_peterssonInnerFd {k : ℤ} (f g : CuspForm 𝒮ℒ k) :
    inner ℂ f g = CuspForm.peterssonInnerFd f g := CuspForm.peterssonInnerCore_inner f g

private theorem norm_eq_peterssonNorm {k : ℤ} (f : CuspForm 𝒮ℒ k) : ‖f‖ = peterssonNorm f := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) f, RCLike.re_to_complex, inner_eq_peterssonInnerFd,
    peterssonNorm_def, peterssonNormSq_def]

private def isPeterssonONB_toOrthonormalBasis {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) :
    OrthonormalBasis (Fin (dimCuspForm k)) ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
  let hon : Orthonormal ℂ B := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [inner_eq_peterssonInnerFd] using hB i j
  let hcard : Fintype.card (Fin (dimCuspForm k)) = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
    (Fintype.card_fin _).trans (dimCuspForm_def k)
  (basisOfLinearIndependentOfCardEqFinrank' B hon.linearIndependent hcard).toOrthonormalBasis
    (by rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hon)

private theorem isPeterssonONB_toOrthonormalBasis_coe {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) :
    ⇑(isPeterssonONB_toOrthonormalBasis hB) = B := by
  dsimp [isPeterssonONB_toOrthonormalBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Homogeneity of the Petersson norm under complex scalar multiplication. -/
theorem peterssonNorm_smul {k : ℤ} (c : ℂ) (f : CuspForm 𝒮ℒ k) :
    peterssonNorm (c • f) = ‖c‖ * peterssonNorm f := by
  simpa only [← norm_eq_peterssonNorm] using norm_smul c f

/-- Triangle inequality for the Petersson norm. -/
theorem peterssonNorm_add_le {k : ℤ} (f g : CuspForm 𝒮ℒ k) :
    peterssonNorm (f + g) ≤ peterssonNorm f + peterssonNorm g := by
  simpa only [← norm_eq_peterssonNorm] using norm_add_le f g

/-- Triangle inequality for the Petersson norm of a difference. -/
theorem peterssonNorm_sub_le {k : ℤ} (f g : CuspForm 𝒮ℒ k) :
    peterssonNorm (f - g) ≤ peterssonNorm f + peterssonNorm g := by
  simpa only [← norm_eq_peterssonNorm] using norm_sub_le f g

/-- Canonical Petersson-orthonormal basis of `CuspForm 𝒮ℒ (k : ℤ)`. -/
def peterssonBasis (k : ℕ) : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ) :=
  fun i ↦ stdOrthonormalBasis ℂ (CuspForm 𝒮ℒ (k : ℤ)) (Fin.cast (dimCuspForm_def k) i)

/-- `peterssonBasis k` is a Petersson-orthonormal basis. -/
theorem peterssonBasis_isPeterssonONB (k : ℕ) : IsPeterssonONB (peterssonBasis k) := by
  intro i j
  have horth := orthonormal_iff_ite.mp
    (stdOrthonormalBasis ℂ (CuspForm 𝒮ℒ (k : ℤ))).orthonormal
    (Fin.cast (dimCuspForm_def k) i) (Fin.cast (dimCuspForm_def k) j)
  rw [inner_eq_peterssonInnerFd] at horth
  simpa [peterssonBasis, Fin.cast_inj] using horth

/-- Orthonormal basis expansion of a cusp form with respect to a Petersson ONB. -/
theorem IsPeterssonONB.cuspForm_eq_sum {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    f = ∑ i, CuspForm.peterssonInnerFd (B i) f • B i := by
  let b := isPeterssonONB_toOrthonormalBasis hB
  have hb : ⇑b = B := isPeterssonONB_toOrthonormalBasis_coe hB
  simpa [hb, inner_eq_peterssonInnerFd] using (b.sum_repr' f).symm

/-- Parseval identity for the squared Petersson norm with respect to a Petersson ONB. -/
theorem IsPeterssonONB.peterssonNormSq_eq_sum {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    peterssonNormSq f = ∑ i, ‖CuspForm.peterssonInnerFd (B i) f‖ ^ 2 := by
  let b := isPeterssonONB_toOrthonormalBasis hB
  have hb : ⇑b = B := isPeterssonONB_toOrthonormalBasis_coe hB
  have hnorm : ‖b.repr f‖ ^ 2 = ‖f‖ ^ 2 := by rw [b.repr.norm_map]
  rw [EuclideanSpace.norm_sq_eq, norm_eq_peterssonNorm, peterssonNorm_sq] at hnorm
  rw [← hnorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply f i, hb, inner_eq_peterssonInnerFd]

/-- Any two Petersson-orthonormal bases are related by a unitary equivalence on
`EuclideanSpace ℂ (Fin (dimCuspForm k))` preserving linear combinations. -/
theorem IsPeterssonONB.unitary_change {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) :
    ∃ U : EuclideanSpace ℂ (Fin (dimCuspForm k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (dimCuspForm k)),
      ∀ v : EuclideanSpace ℂ (Fin (dimCuspForm k)), ∑ i, (U v) i • B₂ i = ∑ j, v j • B₁ j := by
  let b₁ := isPeterssonONB_toOrthonormalBasis hB₁
  let b₂ := isPeterssonONB_toOrthonormalBasis hB₂
  have hb₁ : ⇑b₁ = B₁ := isPeterssonONB_toOrthonormalBasis_coe hB₁
  have hb₂ : ⇑b₂ = B₂ := isPeterssonONB_toOrthonormalBasis_coe hB₂
  refine ⟨b₁.repr.symm.trans b₂.repr, fun v ↦ ?_⟩
  calc
    ∑ i, ((b₁.repr.symm.trans b₂.repr) v) i • B₂ i
        = ∑ i, (b₂.repr (b₁.repr.symm v)) i • b₂ i := by simp [hb₂]
    _ = b₁.repr.symm v := b₂.sum_repr _
    _ = ∑ j, v j • b₁ j := (b₁.sum_repr_symm v).symm
    _ = ∑ j, v j • B₁ j := by simp [hb₁]

end PeterssonInnerSpace

end Petersson

/-! ### 3. Subdomains of the Fundamental Domain `𝒟` -/

section Subdomains

/-- The three elliptic points `e^{πi/3}`, `i`, and `e^{2πi/3}` on `ModularGroup.fd`. -/
def ellipticPoint : Fin 3 → ℍ :=
  ![(1 : ℝ) +ᵥ UpperHalfPlane.ρ, UpperHalfPlane.I, UpperHalfPlane.ρ]

/-- Unfolding lemma for `ellipticPoint`. -/
theorem ellipticPoint_def :
    ellipticPoint = ![(1 : ℝ) +ᵥ UpperHalfPlane.ρ, UpperHalfPlane.I, UpperHalfPlane.ρ] := rfl

/-- The first elliptic point is `e^{πi/3}`. -/
theorem ellipticPoint_zero_coe :
    (ellipticPoint 0 : ℂ) = Complex.exp (Real.pi * Complex.I / 3) := by
  simp only [ellipticPoint, Matrix.cons_val_zero, UpperHalfPlane.coe_vadd_one_ρ,
    UpperHalfPlane.ρ_add_one_eq_exp]
  congr 1; push_cast; ring

/-- The second elliptic point is `i`. -/
theorem ellipticPoint_one_coe : (ellipticPoint 1 : ℂ) = Complex.I := rfl

/-- The third elliptic point is `e^{2πi/3}`. -/
theorem ellipticPoint_two_coe :
    (ellipticPoint 2 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  simp only [ellipticPoint, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, UpperHalfPlane.coe_im,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    norm_num [UpperHalfPlane.ρ]

/-- Closed Euclidean neighborhood `\eta_{\delta, j}` of the `j`-th elliptic point in `𝒟`. -/
def ellipticNbhd (δ : ℝ) (j : Fin 3) : Set ℍ :=
  {z ∈ ModularGroup.fd | dist (z : ℂ) (ellipticPoint j : ℂ) ≤ δ}

/-- Unfolding lemma for `ellipticNbhd`. -/
theorem ellipticNbhd_def (δ : ℝ) (j : Fin 3) :
    ellipticNbhd δ j = {z ∈ ModularGroup.fd | dist (z : ℂ) (ellipticPoint j : ℂ) ≤ δ} := rfl

/-- Membership characterization for `ellipticNbhd`. -/
@[simp, grind =]
theorem mem_ellipticNbhd_iff (δ : ℝ) (j : Fin 3) (z : ℍ) :
    z ∈ ellipticNbhd δ j ↔ z ∈ ModularGroup.fd ∧ dist (z : ℂ) (ellipticPoint j : ℂ) ≤ δ :=
  Iff.rfl

/-- `ellipticNbhd δ j` is measurable. -/
theorem measurableSet_ellipticNbhd (δ : ℝ) (j : Fin 3) : MeasurableSet (ellipticNbhd δ j) :=
  ModularGroup.isClosed_fd.measurableSet.inter
    (isClosed_le (UpperHalfPlane.continuous_coe.dist continuous_const)
      continuous_const).measurableSet

/-- Excised bulk subdomain `\mathcal{F}_\delta = \mathcal{D} \setminus \bigcup_j \eta_{\delta, j}`.
-/
def bulkDomain (δ : ℝ) : Set ℍ :=
  ModularGroup.fd \ (ellipticNbhd δ 0 ∪ ellipticNbhd δ 1 ∪ ellipticNbhd δ 2)

/-- Unfolding lemma for `bulkDomain`. -/
theorem bulkDomain_def (δ : ℝ) :
    bulkDomain δ =
      ModularGroup.fd \ (ellipticNbhd δ 0 ∪ ellipticNbhd δ 1 ∪ ellipticNbhd δ 2) := rfl

/-- Membership characterization for `bulkDomain`. -/
@[simp, grind =]
theorem mem_bulkDomain_iff (δ : ℝ) (z : ℍ) :
    z ∈ bulkDomain δ ↔
      z ∈ ModularGroup.fd ∧ ∀ j : Fin 3, δ < dist (z : ℂ) (ellipticPoint j : ℂ) := by
  simp only [bulkDomain, mem_sdiff, mem_union, mem_ellipticNbhd_iff, not_or, not_and, not_le]
  refine ⟨fun ⟨hz, ⟨h0, h1⟩, h2⟩ ↦ ⟨hz, fun j ↦ ?_⟩,
    fun ⟨hz, h⟩ ↦ ⟨hz, ⟨fun _ ↦ h 0, fun _ ↦ h 1⟩, fun _ ↦ h 2⟩⟩
  fin_cases j <;> [exact h0 hz; exact h1 hz; exact h2 hz]

/-- `bulkDomain δ` is a subset of `ModularGroup.fd`. -/
theorem bulkDomain_subset_fd (δ : ℝ) : bulkDomain δ ⊆ ModularGroup.fd := Set.sdiff_subset

/-- `bulkDomain δ` is measurable. -/
theorem measurableSet_bulkDomain (δ : ℝ) : MeasurableSet (bulkDomain δ) :=
  ModularGroup.isClosed_fd.measurableSet.diff
    (((measurableSet_ellipticNbhd δ 0).union (measurableSet_ellipticNbhd δ 1)).union
      (measurableSet_ellipticNbhd δ 2))

/-- Truncated fundamental domain `\mathcal{D}'_Y = \{z \in \mathcal{D} : \mathrm{Im}\, z \le Y\}`.
-/
def fdTrunc (Y : ℝ) : Set ℍ := {z ∈ ModularGroup.fd | z.im ≤ Y}

/-- Unfolding lemma for `fdTrunc`. -/
theorem fdTrunc_def (Y : ℝ) : fdTrunc Y = {z ∈ ModularGroup.fd | z.im ≤ Y} := rfl

/-- `fdTrunc Y` coincides with Mathlib's `ModularGroup.truncatedFundamentalDomain Y`. -/
theorem fdTrunc_eq_truncatedFundamentalDomain (Y : ℝ) :
    fdTrunc Y = ModularGroup.truncatedFundamentalDomain Y := rfl

/-- Membership characterization for `fdTrunc`. -/
@[simp, grind =]
theorem mem_fdTrunc_iff (Y : ℝ) (z : ℍ) :
    z ∈ fdTrunc Y ↔ z ∈ ModularGroup.fd ∧ z.im ≤ Y := Iff.rfl

/-- `fdTrunc Y` is a subset of `ModularGroup.fd`. -/
theorem fdTrunc_subset_fd (Y : ℝ) : fdTrunc Y ⊆ ModularGroup.fd := fun _ h ↦ h.1

/-- `fdTrunc Y` is compact for every `Y : ℝ`. -/
theorem isCompact_fdTrunc (Y : ℝ) : IsCompact (fdTrunc Y) :=
  ModularGroup.isCompact_truncatedFundamentalDomain Y

/-- `fdTrunc Y` is measurable for every `Y : ℝ`. -/
theorem measurableSet_fdTrunc (Y : ℝ) : MeasurableSet (fdTrunc Y) :=
  (isCompact_fdTrunc Y).measurableSet

/-- `fdTrunc Y` has strictly positive hyperbolic volume if and only if `√3 / 2 < Y`. -/
theorem volume_fdTrunc_pos_iff {Y : ℝ} :
    0 < (volume : Measure ℍ) (fdTrunc Y) ↔ Real.sqrt 3 / 2 < Y :=
  ModularGroup.volume_truncatedFundamentalDomain_pos_iff

/-- For `2 ≤ Y`, `fdTrunc Y` has strictly positive hyperbolic volume. -/
theorem volume_fdTrunc_pos {Y : ℝ} (hY : 2 ≤ Y) : 0 < (volume : Measure ℍ) (fdTrunc Y) := by
  rw [volume_fdTrunc_pos_iff]
  have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- `fdTrunc Y` has finite hyperbolic volume. -/
theorem volume_fdTrunc_lt_top (Y : ℝ) : (volume : Measure ℍ) (fdTrunc Y) < ⊤ :=
  lt_of_le_of_lt (measure_mono (fdTrunc_subset_fd Y)) ModularGroup.volume_fd_lt_top

/-- Every compact subset `K ⊆ ModularGroup.fd` is contained in `fdTrunc Y` for some `Y ≥ 2`. -/
theorem subset_fdTrunc_of_isCompact {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) : ∃ Y, 2 ≤ Y ∧ K ⊆ fdTrunc Y := by
  obtain ⟨Y₀, hY₀⟩ := (hK.image UpperHalfPlane.continuous_im).bddAbove
  exact ⟨max 2 Y₀, le_max_left 2 Y₀,
    fun z hz ↦ ⟨hK_fd hz, (hY₀ ⟨z, hz, rfl⟩).trans (le_max_right 2 Y₀)⟩⟩

/-- `SL(2, ℤ)`-invariance of `y^{k/2} |f(z)|` for any level-one weight-`k` cusp form `f`. -/
theorem norm_weighted_sl_smul {k : ℤ} (f : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im ^ ((k : ℝ) / 2) * ‖f (γ • z)‖ = z.im ^ ((k : ℝ) / 2) * ‖f z‖ := by
  have hslash : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩
  have hpet : UpperHalfPlane.petersson k ⇑f ⇑f (γ • z) = UpperHalfPlane.petersson k ⇑f ⇑f z := by
    simpa only [hslash] using (UpperHalfPlane.petersson_slash_SL k ⇑f ⇑f γ z).symm
  have hre : (UpperHalfPlane.petersson k ⇑f ⇑f (γ • z)).re =
      (UpperHalfPlane.petersson k ⇑f ⇑f z).re := congrArg Complex.re hpet
  simp only [UpperHalfPlane.petersson_self_eq_ofReal, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hre
  have hsq (w : ℍ) : (w.im ^ ((k : ℝ) / 2) * ‖f w‖) ^ 2 = ‖f w‖ ^ 2 * w.im ^ k := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul w.im_pos.le,
      show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_intCast, mul_comm]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (γ • z).im ^ ((k : ℝ) / 2) * ‖f (γ • z)‖),
    ← Real.sqrt_sq (by positivity : 0 ≤ z.im ^ ((k : ℝ) / 2) * ‖f z‖), hsq, hsq, hre]

end Subdomains

/-! ### 4. Random Cusp Forms, Normalized Fields, Norms, and Covariance -/

section RandomEnsemble

/-- The real `(2N - 1)`-dimensional unit sphere parameterizing complex unit vectors in `ℂ^N`. -/
abbrev SphereSample (N : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) 1

/-- The uniform probability measure on `SphereSample N` when `1 ≤ N`. -/
noncomputable abbrev sphereProb (N : ℕ) : Measure (SphereSample N) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))

private theorem nontrivial_euclideanSum {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N ⊕ Fin N)) := by
  refine ⟨⟨EuclideanSpace.single (Sum.inl ⟨0, hN⟩) 1, 0, fun h ↦ ?_⟩⟩
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x (Sum.inl ⟨0, hN⟩)) h

/-- For `1 ≤ N`, `sphereProb N` is a probability measure. -/
theorem isProbabilityMeasure_sphereProb {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (sphereProb N) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N ⊕ Fin N)) := nontrivial_euclideanSum hN
  exact inferInstance

/-- Spherical random weight-`k` cusp form `g_k = ∑ j, a_j • B_j`. -/
def randomCuspForm (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (u : SphereSample (dimCuspForm k)) : CuspForm 𝒮ℒ (k : ℤ) :=
  ∑ j, ProbabilityTheory.complexSphereSample u j • B j

/-- Unfolding lemma for `randomCuspForm`. -/
theorem randomCuspForm_def (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (u : SphereSample (dimCuspForm k)) :
    randomCuspForm k B u = ∑ j, ProbabilityTheory.complexSphereSample u j • B j := rfl

/-- Pointwise evaluation formula for `randomCuspForm`. -/
@[simp, grind =]
theorem randomCuspForm_apply (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (u : SphereSample (dimCuspForm k)) (z : ℍ) :
    randomCuspForm k B u z = ∑ j, ProbabilityTheory.complexSphereSample u j * B j z := by
  simp [randomCuspForm]

/-- Petersson-normalized weight-`k` function `z ↦ (Im z)^{k/2} f(z)` on `ℍ`. -/
def normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) : ℍ → ℂ :=
  fun z ↦ ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f z

/-- Unfolding lemma for `normalizedCuspForm`. -/
theorem normalizedCuspForm_def (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    normalizedCuspForm k f = fun z ↦ ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f z := rfl

/-- Pointwise evaluation of `normalizedCuspForm`. -/
@[simp, grind =]
theorem normalizedCuspForm_apply (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    normalizedCuspForm k f z = ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f z := rfl

/-- `normalizedCuspForm` maps zero to zero. -/
@[simp]
theorem normalizedCuspForm_zero (k : ℕ) :
    normalizedCuspForm k (0 : CuspForm 𝒮ℒ (k : ℤ)) = 0 := by ext z; simp

/-- `normalizedCuspForm` preserves addition. -/
theorem normalizedCuspForm_add (k : ℕ) (f g : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    normalizedCuspForm k (f + g) z = normalizedCuspForm k f z + normalizedCuspForm k g z := by
  simp [mul_add]

/-- `normalizedCuspForm` preserves subtraction. -/
theorem normalizedCuspForm_sub (k : ℕ) (f g : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    normalizedCuspForm k (f - g) z = normalizedCuspForm k f z - normalizedCuspForm k g z := by
  simp [mul_sub]

/-- `normalizedCuspForm` preserves complex scalar multiplication. -/
theorem normalizedCuspForm_smul (k : ℕ) (c : ℂ) (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    normalizedCuspForm k (c • f) z = c * normalizedCuspForm k f z := by
  simp [mul_left_comm]

/-- `normalizedCuspForm` preserves finite sums. -/
theorem normalizedCuspForm_sum {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    normalizedCuspForm k (∑ i ∈ s, f i) z = ∑ i ∈ s, normalizedCuspForm k (f i) z := by
  simp [Finset.mul_sum]

/-- Modulus of `normalizedCuspForm`. -/
theorem norm_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    ‖normalizedCuspForm k f z‖ = z.im ^ ((k : ℝ) / 2) * ‖f z‖ := by
  rw [normalizedCuspForm_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _)]

/-- `SL(2, ℤ)`-invariance of `‖normalizedCuspForm k f z‖`. -/
theorem norm_normalizedCuspForm_sl_smul (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ))
    (γ : SL(2, ℤ)) (z : ℍ) :
    ‖normalizedCuspForm k f (γ • z)‖ = ‖normalizedCuspForm k f z‖ := by
  rw [norm_normalizedCuspForm, norm_normalizedCuspForm]; exact norm_weighted_sl_smul f γ z

/-- `normalizedCuspForm k f` is continuous on `ℍ`. -/
theorem continuous_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    Continuous (normalizedCuspForm k f) :=
  (Complex.continuous_ofReal.comp
    (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).mul
    (ModularFormClass.continuous f)

/-- `normalizedCuspForm k f` is measurable on `ℍ`. -/
@[fun_prop]
theorem measurable_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    Measurable (normalizedCuspForm k f) :=
  (continuous_normalizedCuspForm k f).measurable

/-- Every normalized cusp form `y^{k/2} f(z)` is uniformly bounded on `ℍ`. -/
theorem exists_bound_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖normalizedCuspForm k f z‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := CuspFormClass.exists_bound f
  refine ⟨max C₀ 0, le_max_right _ _, fun z ↦ ?_⟩
  rw [norm_normalizedCuspForm]
  have hpow : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos z.im_pos _
  have hz : ‖f z‖ ≤ C₀ / z.im ^ ((k : ℝ) / 2) := by
    simpa [show ((k : ℤ) : ℝ) / 2 = (k : ℝ) / 2 by norm_num] using hC₀ z
  calc
    z.im ^ ((k : ℝ) / 2) * ‖f z‖
        ≤ z.im ^ ((k : ℝ) / 2) * (C₀ / z.im ^ ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hz hpow.le
    _ = C₀ := mul_div_cancel₀ _ hpow.ne'
    _ ≤ max C₀ 0 := le_max_left _ _

/-- Normalized random field `h_k(u, z) = (Im z)^{k/2} g_k(u, z)`. -/
def normalizedRandomCuspForm (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (u : SphereSample (dimCuspForm k)) : ℍ → ℂ :=
  normalizedCuspForm k (randomCuspForm k B u)

/-- Unfolding lemma for `normalizedRandomCuspForm`. -/
theorem normalizedRandomCuspForm_def (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (u : SphereSample (dimCuspForm k)) :
    normalizedRandomCuspForm k B u = normalizedCuspForm k (randomCuspForm k B u) := rfl

/-- Pointwise evaluation formula for `normalizedRandomCuspForm`. -/
@[simp, grind =]
theorem normalizedRandomCuspForm_apply (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (u : SphereSample (dimCuspForm k))
    (z : ℍ) :
    normalizedRandomCuspForm k B u z =
      ∑ j, ProbabilityTheory.complexSphereSample u j * normalizedCuspForm k (B j) z := by
  simp only [normalizedRandomCuspForm, randomCuspForm, normalizedCuspForm_sum,
    normalizedCuspForm_smul]

/-- Joint continuity of `normalizedRandomCuspForm k B` in `(u, z)`. -/
theorem continuous_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    Continuous (fun p : SphereSample (dimCuspForm k) × ℍ ↦
      normalizedRandomCuspForm k B p.1 p.2) := by
  simp_rw [normalizedRandomCuspForm_apply]
  exact continuous_finsetSum _ fun j _ ↦
    (((continuous_apply j).comp continuous_complexSphereSample).comp continuous_fst).mul
      ((continuous_normalizedCuspForm k (B j)).comp continuous_snd)

/-- Joint measurability of `normalizedRandomCuspForm k B` in `(u, z)`. -/
theorem measurable_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    Measurable (fun p : SphereSample (dimCuspForm k) × ℍ ↦
      normalizedRandomCuspForm k B p.1 p.2) :=
  (continuous_normalizedRandomCuspForm k B).measurable

/-- Continuity of `u ↦ normalizedRandomCuspForm k B u z` for fixed `z`. -/
theorem continuous_normalizedRandomCuspForm_fst (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    Continuous (fun u ↦ normalizedRandomCuspForm k B u z) :=
  (continuous_normalizedRandomCuspForm k B).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `z ↦ normalizedRandomCuspForm k B u z` for fixed `u`. -/
theorem continuous_normalizedRandomCuspForm_snd (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (u : SphereSample (dimCuspForm k)) :
    Continuous (normalizedRandomCuspForm k B u) :=
  continuous_normalizedCuspForm k (randomCuspForm k B u)

private lemma norm_complexSphereSample_le_one {N : ℕ} (u : SphereSample N) (j : Fin N) :
    ‖complexSphereSample u j‖ ≤ 1 := by
  have hsq : ‖complexSphereSample u j‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_complexSphereSample u]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖complexSphereSample u m‖))
      (Finset.mem_univ j)
  nlinarith [norm_nonneg (complexSphereSample u j)]

/-- Uniform bound on `‖normalizedRandomCuspForm k B u z‖` across all `(u, z)`. -/
theorem exists_bound_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u z, ‖normalizedRandomCuspForm k B u z‖ ≤ C := by
  choose C hC_nn hC_bd using fun j ↦ exists_bound_normalizedCuspForm k (B j)
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC_nn j, fun u z ↦ ?_⟩
  rw [normalizedRandomCuspForm_apply]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa using mul_le_mul (norm_complexSphereSample_le_one u j) (hC_bd j z)
      (norm_nonneg _) zero_le_one

/-- Supremum norm `‖h‖_{∞, D'} = \sup_{z ∈ D'} |h(z)|` on a subset `D' ⊆ ℍ`. -/
def supNormOn (D' : Set ℍ) (h : ℍ → ℂ) : ℝ := sSup ((fun z : ℍ ↦ ‖h z‖) '' D')

/-- Unfolding lemma for `supNormOn`. -/
theorem supNormOn_def (D' : Set ℍ) (h : ℍ → ℂ) :
    supNormOn D' h = sSup ((fun z : ℍ ↦ ‖h z‖) '' D') := rfl

/-- `supNormOn` is nonnegative. -/
theorem supNormOn_nonneg (D' : Set ℍ) (h : ℍ → ℂ) : 0 ≤ supNormOn D' h :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- `supNormOn` on the empty set is zero. -/
@[simp]
theorem supNormOn_empty (h : ℍ → ℂ) : supNormOn ∅ h = 0 := by simp [supNormOn]

/-- Boundedness of `{‖normalizedCuspForm k f z‖ | z ∈ D'}` for any cusp form `f`. -/
theorem supNormOn_bddAbove_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ))
    (D' : Set ℍ) : BddAbove ((fun z : ℍ ↦ ‖normalizedCuspForm k f z‖) '' D') := by
  obtain ⟨C, -, hC⟩ := exists_bound_normalizedCuspForm k f
  exact ⟨C, by rintro _ ⟨z, _, rfl⟩; exact hC z⟩

/-- Pointwise bound `‖normalizedCuspForm k f z‖ ≤ supNormOn D' (normalizedCuspForm k f)`. -/
theorem norm_normalizedCuspForm_le_supNormOn {k : ℕ} {f : CuspForm 𝒮ℒ (k : ℤ)}
    {D' : Set ℍ} {z : ℍ} (hz : z ∈ D') :
    ‖normalizedCuspForm k f z‖ ≤ supNormOn D' (normalizedCuspForm k f) :=
  le_csSup (supNormOn_bddAbove_normalizedCuspForm k f D') ⟨z, hz, rfl⟩

/-- Upper bound criterion for `supNormOn D' (normalizedCuspForm k f)`. -/
theorem supNormOn_normalizedCuspForm_le {k : ℕ} {f : CuspForm 𝒮ℒ (k : ℤ)}
    {D' : Set ℍ} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ z ∈ D', ‖normalizedCuspForm k f z‖ ≤ C) :
    supNormOn D' (normalizedCuspForm k f) ≤ C := by
  rcases D'.eq_empty_or_nonempty with rfl | hne
  · simpa using hC
  · exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz)

/-- Monotonicity of `supNormOn` for normalized cusp forms with respect to domain inclusion. -/
theorem supNormOn_mono_normalizedCuspForm {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ))
    {D₁ D₂ : Set ℍ} (hsub : D₁ ⊆ D₂) :
    supNormOn D₁ (normalizedCuspForm k f) ≤ supNormOn D₂ (normalizedCuspForm k f) := by
  rcases D₁.eq_empty_or_nonempty with rfl | hne
  · simp [supNormOn_nonneg]
  · exact csSup_le_csSup (supNormOn_bddAbove_normalizedCuspForm k f D₂) (hne.image _)
      (Set.image_mono hsub)

/-- Global `SL(2, ℤ)`-invariance: supremum of `y^{k/2} |f(z)|` over `ModularGroup.fd` equals
its supremum over all of `ℍ`. -/
theorem supNormOn_fd_eq_univ (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    supNormOn ModularGroup.fd (normalizedCuspForm k f) =
      supNormOn Set.univ (normalizedCuspForm k f) := by
  refine le_antisymm (supNormOn_mono_normalizedCuspForm f (Set.subset_univ _)) ?_
  refine supNormOn_normalizedCuspForm_le (supNormOn_nonneg _ _) fun z _ ↦ ?_
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← norm_normalizedCuspForm_sl_smul k f γ z]
  exact norm_normalizedCuspForm_le_supNormOn hγ

private def complexToRealIso (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun z := TauCeti.complexToRealEuclidean ι z.ofLp
  invFun x := WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)
  left_inv z := by ext i; simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' r x := by
    change TauCeti.complexToRealEuclidean ι (r • x.ofLp) = _
    simp [map_smul]
  norm_map' z := by
    have hsq : ‖TauCeti.complexToRealEuclidean ι z.ofLp‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean, dotProduct,
        Complex.re_sum, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]; ring
    dsimp only
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lipschitz continuity of `u ↦ supNormOn D' (normalizedRandomCuspForm k B u)` on
`SphereSample (dimCuspForm k)`. -/
theorem exists_lipschitzWith_supNormOn_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (D' : Set ℍ) :
    ∃ L : NNReal,
      LipschitzWith L (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u)) := by
  choose C hC_nn hC_bd using fun j ↦ exists_bound_normalizedCuspForm k (B j)
  let Lval : ℝ := ∑ j, C j
  have hLval : 0 ≤ Lval := Finset.sum_nonneg fun j _ ↦ hC_nn j
  refine ⟨⟨Lval, hLval⟩, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  have hcoord_le (j : Fin (dimCuspForm k)) :
      ‖complexSphereSample u j - complexSphereSample v j‖ ≤ dist u v := by
    let w : EuclideanSpace ℂ (Fin (dimCuspForm k)) :=
      WithLp.toLp 2 (complexSphereSample u - complexSphereSample v)
    have hmap : complexToRealIso (Fin (dimCuspForm k)) w = u.1 - v.1 := by
      simp [complexToRealIso, w, complexSphereSample_def, ← map_sub]
    calc
      ‖w j‖ ≤ ‖w‖ := PiLp.norm_apply_le w j
      _ = ‖complexToRealIso (Fin (dimCuspForm k)) w‖ := ((complexToRealIso _).norm_map w).symm
      _ = dist u v := by rw [hmap, ← dist_eq_norm, ← Subtype.dist_eq]
  have hpt (z : ℍ) :
      |‖normalizedRandomCuspForm k B u z‖ - ‖normalizedRandomCuspForm k B v z‖| ≤
        Lval * dist u v := by
    calc
      |‖normalizedRandomCuspForm k B u z‖ - ‖normalizedRandomCuspForm k B v z‖|
          ≤ ‖normalizedRandomCuspForm k B u z - normalizedRandomCuspForm k B v z‖ :=
            abs_norm_sub_norm_le _ _
      _ = ‖∑ j, (complexSphereSample u j - complexSphereSample v j) *
            normalizedCuspForm k (B j) z‖ := by
          simp only [normalizedRandomCuspForm_apply, ← Finset.sum_sub_distrib, sub_mul]
      _ ≤ ∑ j, ‖complexSphereSample u j - complexSphereSample v j‖ *
            ‖normalizedCuspForm k (B j) z‖ := by
          simpa only [norm_mul] using norm_sum_le Finset.univ fun j ↦
            (complexSphereSample u j - complexSphereSample v j) * normalizedCuspForm k (B j) z
      _ ≤ ∑ j, dist u v * C j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hcoord_le j) (hC_bd j z) (norm_nonneg _) dist_nonneg
      _ = Lval * dist u v := by rw [← Finset.mul_sum, mul_comm]
  have hbound (a b : SphereSample (dimCuspForm k))
      (hab : ∀ z, ‖normalizedRandomCuspForm k B a z‖ - ‖normalizedRandomCuspForm k B b z‖ ≤
        Lval * dist u v) :
      supNormOn D' (normalizedRandomCuspForm k B a) ≤
        supNormOn D' (normalizedRandomCuspForm k B b) + Lval * dist u v := by
    refine supNormOn_normalizedCuspForm_le
      (add_nonneg (supNormOn_nonneg _ _) (mul_nonneg hLval dist_nonneg)) fun z hz ↦ ?_
    have hz1 := hab z
    have hz2 := norm_normalizedCuspForm_le_supNormOn (f := randomCuspForm k B b) hz
    rw [← normalizedRandomCuspForm_def] at hz2 ⊢; linarith
  have h1 := hbound u v fun z ↦ (abs_le.mp (hpt z)).2
  have h2 := hbound v u fun z ↦ by linarith [(abs_le.mp (hpt z)).1]
  change |supNormOn D' (normalizedRandomCuspForm k B u) -
    supNormOn D' (normalizedRandomCuspForm k B v)| ≤ Lval * dist u v
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h1, sub_le_iff_le_add'.mpr h2⟩

/-- Continuity of `u ↦ supNormOn D' (normalizedRandomCuspForm k B u)`. -/
theorem continuous_supNormOn_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (D' : Set ℍ) :
    Continuous (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u)) :=
  (exists_lipschitzWith_supNormOn_normalizedRandomCuspForm k B D').choose_spec.continuous

/-- Measurability of `u ↦ supNormOn D' (normalizedRandomCuspForm k B u)`. -/
@[fun_prop]
theorem measurable_supNormOn_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (D' : Set ℍ) :
    Measurable (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u)) :=
  (continuous_supNormOn_normalizedRandomCuspForm k B D').measurable

/-- Hyperbolic `L^p` norm `‖h‖_{p, D'} = (\int_{D'} |h(z)|^p \, y^{-2} dx dy)^{1/p}`. -/
def lpNormOn (p : ℝ) (D' : Set ℍ) (h : ℍ → ℂ) : ℝ :=
  (∫ z in D', ‖h z‖ ^ p ∂(volume : Measure ℍ)) ^ (1 / p)

/-- Unfolding lemma for `lpNormOn`. -/
theorem lpNormOn_def (p : ℝ) (D' : Set ℍ) (h : ℍ → ℂ) :
    lpNormOn p D' h = (∫ z in D', ‖h z‖ ^ p ∂(volume : Measure ℍ)) ^ (1 / p) := rfl

/-- `lpNormOn` is nonnegative. -/
theorem lpNormOn_nonneg (p : ℝ) (D' : Set ℍ) (h : ℍ → ℂ) : 0 ≤ lpNormOn p D' h :=
  Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg_of_ae_restrict
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

/-- At `p = 2` on `ModularGroup.fd`, `lpNormOn 2 ModularGroup.fd (normalizedCuspForm k f)` equals
`peterssonNorm f`. -/
theorem lpNormOn_normalizedCuspForm_eq_peterssonNorm_at_two (k : ℕ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    lpNormOn 2 ModularGroup.fd (normalizedCuspForm k f) = peterssonNorm f := by
  rw [lpNormOn_def, peterssonNorm_def, peterssonNormSq_def, CuspForm.peterssonInnerFd_def,
    UpperHalfPlane.peterssonInner_self_eq_ofReal, Complex.ofReal_re, Real.sqrt_eq_rpow]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun z _ ↦ ?_
  rw [norm_normalizedCuspForm, Real.mul_rpow (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _),
    ← Real.rpow_mul z.im_pos.le, show ((k : ℝ) / 2) * 2 = (k : ℝ) by ring,
    Real.rpow_natCast, Complex.normSq_eq_norm_sq, Real.rpow_two, mul_comm]
  norm_cast

/-- Continuity of `u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)` when `0 < p` and
`volume D' < ⊤`. -/
theorem continuous_lpNormOn_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 < p)
    {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    Continuous (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) := by
  have : Fact ((volume : Measure ℍ) D' < ⊤) := ⟨hD'⟩
  obtain ⟨C, _, hC⟩ := exists_bound_normalizedRandomCuspForm k B
  have hcont : Continuous (fun u : SphereSample (dimCuspForm k) ↦
      ∫ z in D', ‖normalizedRandomCuspForm k B u z‖ ^ p ∂(volume : Measure ℍ)) :=
    MeasureTheory.continuous_of_dominated (bound := fun _ : ℍ ↦ C ^ p)
      (fun u ↦ ((continuous_normalizedRandomCuspForm_snd k B u).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hC u z) hp.le)
      (integrableOn_const hD'.ne)
      (ae_of_all _ fun z ↦
        (continuous_normalizedRandomCuspForm_fst k B z).norm.rpow_const fun _ ↦ Or.inr hp.le)
  exact hcont.rpow_const fun _ ↦ Or.inr (by positivity)

/-- Measurability of `u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)`. -/
@[fun_prop]
theorem measurable_lpNormOn_normalizedRandomCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (p : ℝ) (D' : Set ℍ) :
    Measurable (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) := by
  have hsm : StronglyMeasurable
      (fun p' : SphereSample (dimCuspForm k) × ℍ ↦
        ‖normalizedRandomCuspForm k B p'.1 p'.2‖ ^ p) :=
    ((measurable_normalizedRandomCuspForm k B).norm.pow_const p).stronglyMeasurable
  exact hsm.integral_prod_right.measurable.pow_const (1 / p)

private theorem peterssonInnerFd_sum_right {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : CuspForm 𝒮ℒ k) (g : ι → CuspForm 𝒮ℒ k) :
    CuspForm.peterssonInnerFd f (∑ i ∈ s, g i) = ∑ i ∈ s, CuspForm.peterssonInnerFd f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.peterssonInnerFd_add_right, ih]

/-- Every realization `randomCuspForm k B u` on the sphere has unit Petersson norm. -/
theorem peterssonNorm_randomCuspForm_eq_one {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    (u : SphereSample (dimCuspForm k)) :
    peterssonNorm (randomCuspForm k B u) = 1 := by
  rw [peterssonNorm_def, hB.peterssonNormSq_eq_sum]
  have hcoeff (i : Fin (dimCuspForm k)) :
      CuspForm.peterssonInnerFd (B i) (randomCuspForm k B u) = complexSphereSample u i := by
    rw [randomCuspForm_def, peterssonInnerFd_sum_right]
    simp [CuspForm.peterssonInnerFd_smul_right, hB i]
  simp_rw [hcoeff, sum_norm_sq_complexSphereSample, Real.sqrt_one]

/-- Covariance kernel `r_k(z, w) = \mathbb{E}[h_k(z) \overline{h_k(w)}]` of the normalized
random cusp form field. -/
def covarKernel (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z w : ℍ) : ℂ :=
  ∫ u, normalizedRandomCuspForm k B u z * star (normalizedRandomCuspForm k B u w)
    ∂sphereProb (dimCuspForm k)

/-- Unfolding lemma for `covarKernel`. -/
theorem covarKernel_def (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z w : ℍ) :
    covarKernel k B z w =
      ∫ u, normalizedRandomCuspForm k B u z * star (normalizedRandomCuspForm k B u w)
        ∂sphereProb (dimCuspForm k) := rfl

private lemma integrable_norm_sq_sum_complexSphereSample {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℂ) :
    Integrable (fun u : SphereSample N ↦ ‖∑ j, complexSphereSample u j * v j‖ ^ (2 : ℝ))
      (sphereProb N) := by
  have : IsProbabilityMeasure (sphereProb N) := isProbabilityMeasure_sphereProb hN
  refine Integrable.of_bound ?_ ((∑ j, ‖v j‖) ^ 2) (ae_of_all _ fun u ↦ ?_)
  · exact ((continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_complexSphereSample).mul
        continuous_const).norm.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two]
    have hle : ‖∑ j, complexSphereSample u j * v j‖ ≤ ∑ j, ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_complexSphereSample_le_one u j))
    exact sq_le_sq' (by linarith [norm_nonneg (∑ j, complexSphereSample u j * v j)]) hle

private lemma complex_polarization (x y : ℂ) :
    (4 : ℂ) * (x * star y) =
      (((‖x + y‖ ^ (2 : ℝ) - ‖x - y‖ ^ (2 : ℝ) : ℝ) : ℂ) +
        Complex.I * ((‖x + Complex.I * y‖ ^ (2 : ℝ) -
          ‖x - Complex.I * y‖ ^ (2 : ℝ) : ℝ) : ℂ)) := by
  simp only [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

/-- Explicit basis expansion of the covariance kernel (`eq:rkdef`). -/
theorem covarKernel_eq_sum (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (z w : ℍ) :
    covarKernel k B z w =
      ((1 / (dimCuspForm k : ℝ) : ℝ) : ℂ) *
        ∑ j, normalizedCuspForm k (B j) z * star (normalizedCuspForm k (B j) w) := by
  rcases eq_or_ne (dimCuspForm k) 0 with hN0 | hN0
  · have : IsEmpty (Fin (dimCuspForm k)) := by rw [hN0]; infer_instance
    have : IsEmpty (SphereSample (dimCuspForm k)) := ⟨fun u ↦ by
      have h1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have h0 : u.1 = 0 := by ext x; rcases x with x | x <;> exact isEmptyElim x
      rw [h0, norm_zero] at h1; exact zero_ne_one h1⟩
    simp [covarKernel_def, Finset.univ_eq_empty]
  · have hN : 1 ≤ dimCuspForm k := Nat.pos_of_ne_zero hN0
    have : Nonempty (Fin (dimCuspForm k)) := Fin.pos_iff_nonempty.mp hN
    let a : Fin (dimCuspForm k) → ℂ := fun j ↦ normalizedCuspForm k (B j) z
    let b : Fin (dimCuspForm k) → ℂ := fun j ↦ normalizedCuspForm k (B j) w
    let L (v : Fin (dimCuspForm k) → ℂ) (u : SphereSample (dimCuspForm k)) : ℝ :=
      ‖∑ j, complexSphereSample u j * v j‖ ^ (2 : ℝ)
    have hL_int (v : Fin (dimCuspForm k) → ℂ) :
        Integrable (L v) (sphereProb (dimCuspForm k)) :=
      integrable_norm_sq_sum_complexSphereSample hN v
    have hL_val (v : Fin (dimCuspForm k) → ℂ) :
        ∫ u, L v u ∂sphereProb (dimCuspForm k) =
          (∑ j, ‖v j‖ ^ (2 : ℝ)) / (dimCuspForm k : ℝ) := by
      simpa only [L, Fintype.card_fin, Real.rpow_two] using
        ProbabilityTheory.integral_norm_sum_mul_sq_complexSphereSample v
    have hpol (u : SphereSample (dimCuspForm k)) :
        (4 : ℂ) * (normalizedRandomCuspForm k B u z * star (normalizedRandomCuspForm k B u w)) =
          ((L (a + b) u - L (a - b) u : ℝ) : ℂ) +
            Complex.I * ((L (a + Complex.I • b) u - L (a - Complex.I • b) u : ℝ) : ℂ) := by
      have hlin (c : ℂ) :
          normalizedRandomCuspForm k B u z + c * normalizedRandomCuspForm k B u w =
            ∑ j, complexSphereSample u j * (a j + c * b j) := by
        simp only [normalizedRandomCuspForm_apply, a, b, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 : normalizedRandomCuspForm k B u z + normalizedRandomCuspForm k B u w =
          ∑ j, complexSphereSample u j * ((a + b) j) := by
        simpa [Pi.add_apply] using hlin 1
      have h2 : normalizedRandomCuspForm k B u z - normalizedRandomCuspForm k B u w =
          ∑ j, complexSphereSample u j * ((a - b) j) := by
        simpa [sub_eq_add_neg, Pi.sub_apply] using hlin (-1)
      have h3 : normalizedRandomCuspForm k B u z + Complex.I * normalizedRandomCuspForm k B u w =
          ∑ j, complexSphereSample u j * ((a + Complex.I • b) j) := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlin Complex.I
      have h4' : normalizedRandomCuspForm k B u z -
            Complex.I * normalizedRandomCuspForm k B u w =
          ∑ j, complexSphereSample u j * ((a - Complex.I • b) j) := by
        simpa [sub_eq_add_neg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin (-Complex.I)
      have hcp := complex_polarization (normalizedRandomCuspForm k B u z)
        (normalizedRandomCuspForm k B u w)
      dsimp only [L]; rw [h1, h2, h3, h4'] at hcp; exact hcp
    have h4 : (4 : ℂ) * covarKernel k B z w =
        (4 : ℂ) * (((1 / (dimCuspForm k : ℝ) : ℝ) : ℂ) * ∑ j, a j * star (b j)) := by
      rw [covarKernel_def, ← integral_const_mul]
      simp_rw [hpol]
      rw [integral_add ((hL_int _).sub (hL_int _)).ofReal
          (((hL_int _).sub (hL_int _)).ofReal.const_mul _),
        integral_complex_ofReal, integral_sub (hL_int _) (hL_int _),
        integral_const_mul, integral_complex_ofReal, integral_sub (hL_int _) (hL_int _),
        hL_val, hL_val, hL_val, hL_val]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_two,
        ← Finset.sum_sub_distrib, ← sub_div, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast, one_div]
      rw [show (4 : ℂ) * ((dimCuspForm k : ℂ)⁻¹ * ∑ j, a j * star (b j)) =
          ∑ j, (4 : ℂ) * (a j * star (b j)) / (dimCuspForm k : ℂ) by
        rw [← Finset.sum_div, ← Finset.mul_sum]; ring]
      simp_rw [complex_polarization (a _) (b _), Real.rpow_two]
      rw [mul_div_assoc', Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_div]
      refine congrArg (· / (dimCuspForm k : ℂ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Complex.ofReal_sub]
    exact (mul_eq_mul_left_iff.mp h4).resolve_right (by norm_num)

/-- On the diagonal `z = w`, `covarKernel k B z z` equals the coerced real average of
`‖normalizedCuspForm k (B j) z‖ ^ 2`. -/
theorem covarKernel_diag_eq (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (z : ℍ) :
    covarKernel k B z z =
      (((1 / (dimCuspForm k : ℝ)) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 : ℝ) : ℂ) := by
  rw [covarKernel_eq_sum]; push_cast; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Imaginary part of the diagonal covariance vanishes. -/
@[simp]
theorem covarKernel_diag_im (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (z : ℍ) : (covarKernel k B z z).im = 0 := by rw [covarKernel_diag_eq, Complex.ofReal_im]

/-- Real part formula for the diagonal covariance `r_k(z, z)`. -/
theorem covarKernel_diag_re (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (z : ℍ) :
    (covarKernel k B z z).re =
      (1 / (dimCuspForm k : ℝ)) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
  rw [covarKernel_diag_eq, Complex.ofReal_re]

/-- Nonnegativity of the diagonal covariance `r_k(z, z)`. -/
theorem covarKernel_diag_re_nonneg (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (z : ℍ) : 0 ≤ (covarKernel k B z z).re := by
  rw [covarKernel_diag_re]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

private theorem measurePreserving_ONB_change {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) :
    ∃ Φ : SphereSample (dimCuspForm k) → SphereSample (dimCuspForm k),
      Measurable Φ ∧
      MeasurePreserving Φ (sphereProb (dimCuspForm k)) (sphereProb (dimCuspForm k)) ∧
      ∀ u z, normalizedRandomCuspForm k B₂ (Φ u) z = normalizedRandomCuspForm k B₁ u z := by
  obtain ⟨U, hU⟩ := hB₁.unitary_change hB₂
  let iso := complexToRealIso (Fin (dimCuspForm k))
  let U_real : EuclideanSpace ℂ (Fin (dimCuspForm k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℂ (Fin (dimCuspForm k)) :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      norm_map' := U.norm_map }
  let T : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k)) :=
    iso.symm.trans (U_real.trans iso)
  let Φ : SphereSample (dimCuspForm k) → SphereSample (dimCuspForm k) :=
    Subtype.map T fun x hx ↦ by simpa using hx
  refine ⟨Φ, T.continuous.measurable.subtype_map _,
    ⟨T.continuous.measurable.subtype_map _, T.map_uniformSphereMeasure⟩, fun u z ↦ ?_⟩
  have hrandom : randomCuspForm k B₂ (Φ u) = randomCuspForm k B₁ u := by
    let v : EuclideanSpace ℂ (Fin (dimCuspForm k)) := WithLp.toLp 2 (complexSphereSample u)
    have hcoord (i : Fin (dimCuspForm k)) : complexSphereSample (Φ u) i = (U v) i := by
      change (iso.symm (T u.1)).ofLp i = (U v).ofLp i
      have hiso_u : iso.symm u.1 = v := by
        ext i
        change ((TauCeti.complexToRealEuclidean _).symm u.1) i = complexSphereSample u i
        rw [TauCeti.complexToRealEuclidean_symm_apply, complexSphereSample_apply]
      have hT : iso.symm (T u.1) = U v := by
        simp only [T, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
          hiso_u]
        rfl
      rw [hT]
    rw [randomCuspForm_def, randomCuspForm_def]
    simp_rw [hcoord]
    exact hU v
  rw [normalizedRandomCuspForm_def, normalizedRandomCuspForm_def, hrandom]

/-- Basis-independence of `covarKernel` across Petersson ONBs. -/
theorem covarKernel_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (z w : ℍ) :
    covarKernel k B₁ z w = covarKernel k B₂ z w := by
  obtain ⟨Φ, hΦ_meas, hΦ_mp, hΦ_eq⟩ := measurePreserving_ONB_change hB₁ hB₂
  have hcont : Continuous (fun u : SphereSample (dimCuspForm k) ↦
      normalizedRandomCuspForm k B₂ u z * star (normalizedRandomCuspForm k B₂ u w)) :=
    (continuous_normalizedRandomCuspForm_fst k B₂ z).mul
      (Continuous.star (continuous_normalizedRandomCuspForm_fst k B₂ w))
  rw [covarKernel_def]
  conv_rhs =>
    rw [covarKernel_def, ← hΦ_mp.map_eq,
      integral_map hΦ_meas.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [hΦ_eq u z, hΦ_eq u w]

private theorem map_comp_eq_of_ONB {k : ℕ} {α : Type*} [MeasurableSpace α]
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (F : (ℍ → ℂ) → α)
    (hF₂ : Measurable (fun u ↦ F (normalizedRandomCuspForm k B₂ u))) :
    (sphereProb (dimCuspForm k)).map (fun u ↦ F (normalizedRandomCuspForm k B₁ u)) =
      (sphereProb (dimCuspForm k)).map (fun u ↦ F (normalizedRandomCuspForm k B₂ u)) := by
  obtain ⟨Φ, hΦ_meas, hΦ_mp, hΦ_eq⟩ := measurePreserving_ONB_change hB₁ hB₂
  have hcomp : (fun u ↦ F (normalizedRandomCuspForm k B₁ u)) =
      (fun u ↦ F (normalizedRandomCuspForm k B₂ u)) ∘ Φ := by
    ext u; congr 1; ext z; exact (hΦ_eq u z).symm
  rw [hcomp, ← Measure.map_map hF₂ hΦ_meas, hΦ_mp.map_eq]

/-- Basis-independence of the law of `normalizedRandomCuspForm k B` on `ℍ → ℂ`. -/
theorem normalizedRandomCuspForm_law_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) :
    (sphereProb (dimCuspForm k)).map (normalizedRandomCuspForm k B₁) =
      (sphereProb (dimCuspForm k)).map (normalizedRandomCuspForm k B₂) :=
  map_comp_eq_of_ONB hB₁ hB₂ id
    (Measurable.of_eval fun z ↦ (continuous_normalizedRandomCuspForm_fst k B₂ z).measurable)

/-- Basis-independence of the single-point law of `normalizedRandomCuspForm k B · z`. -/
theorem normalizedRandomCuspForm_eval_law_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (z : ℍ) :
    (sphereProb (dimCuspForm k)).map (fun u ↦ normalizedRandomCuspForm k B₁ u z) =
      (sphereProb (dimCuspForm k)).map (fun u ↦ normalizedRandomCuspForm k B₂ u z) :=
  map_comp_eq_of_ONB hB₁ hB₂ (· z) (continuous_normalizedRandomCuspForm_fst k B₂ z).measurable

/-- Basis-independence of the law of `supNormOn D' (normalizedRandomCuspForm k B ·)`. -/
theorem supNormOn_law_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (D' : Set ℍ) :
    (sphereProb (dimCuspForm k)).map (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B₁ u)) =
      (sphereProb (dimCuspForm k)).map
        (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B₂ u)) :=
  map_comp_eq_of_ONB hB₁ hB₂ (supNormOn D')
    (measurable_supNormOn_normalizedRandomCuspForm k B₂ D')

/-- Basis-independence of the law of `lpNormOn p D' (normalizedRandomCuspForm k B ·)`. -/
theorem lpNormOn_law_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (p : ℝ) (D' : Set ℍ) :
    (sphereProb (dimCuspForm k)).map (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B₁ u)) =
      (sphereProb (dimCuspForm k)).map
        (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B₂ u)) :=
  map_comp_eq_of_ONB hB₁ hB₂ (lpNormOn p D')
    (measurable_lpNormOn_normalizedRandomCuspForm k B₂ p D')

end RandomEnsemble

/-! ### 5. Gaussian Connection (`eq:Gk Gauss def`, `eq:G_{k}=zeta gk`, `eq:mean zeta`) -/

section GaussianConnection

/-- Standard real Gaussian measure on `EuclideanSpace ℝ (Fin N ⊕ Fin N)`. -/
noncomputable abbrev gaussianMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N ⊕ Fin N)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin N))

/-- Radial chi-distributed scaling factor `\zeta_N(x) = ‖x‖ / \sqrt{2N}`. -/
def zetaNorm (N : ℕ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ := ‖x‖ / Real.sqrt (2 * N)

/-- Unfolding lemma for `zetaNorm`. -/
theorem zetaNorm_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    zetaNorm N x = ‖x‖ / Real.sqrt (2 * N) := rfl

/-- `zetaNorm` is nonnegative. -/
theorem zetaNorm_nonneg (N : ℕ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : 0 ≤ zetaNorm N x :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Normalized Gaussian random cusp form field `Z_k(x)(z)`. -/
def gaussianNormalizedCuspForm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (x : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℍ → ℂ :=
  fun z ↦ ((1 / Real.sqrt (2 * (dimCuspForm k : ℝ)) : ℝ) : ℂ) *
    ∑ j, ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) *
      normalizedCuspForm k (B j) z

/-- Unfolding lemma for `gaussianNormalizedCuspForm`. -/
theorem gaussianNormalizedCuspForm_def (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (x : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :
    gaussianNormalizedCuspForm k B x =
      fun z ↦ ((1 / Real.sqrt (2 * (dimCuspForm k : ℝ)) : ℝ) : ℂ) *
        ∑ j, ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) *
          normalizedCuspForm k (B j) z := rfl

/-- Pointwise evaluation formula for `gaussianNormalizedCuspForm`. -/
@[simp, grind =]
theorem gaussianNormalizedCuspForm_apply (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ))
    (x : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) (z : ℍ) :
    gaussianNormalizedCuspForm k B x z =
      (Real.sqrt (2 * (dimCuspForm k : ℝ)) : ℂ)⁻¹ *
        ∑ j, ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) *
          normalizedCuspForm k (B j) z := by
  simp [gaussianNormalizedCuspForm]

private theorem finrank_euclideanSum (N : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin N)) = 2 * N := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

private theorem integral_zetaNorm_eq_chi (N : ℕ) :
    ∫ x, zetaNorm N x ∂gaussianMeasure N =
      (Real.sqrt (2 * N))⁻¹ * ∫ r, r ∂chiMeasure (2 * N) 1 := by
  simp_rw [zetaNorm_def, div_eq_inv_mul, integral_const_mul]
  congr 1
  have hmap := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin N ⊕ Fin N))
  rw [finrank_euclideanSum] at hmap
  push_cast at hmap
  have hint := integral_map (μ := gaussianMeasure N) measurable_norm.aemeasurable
    continuous_id.aestronglyMeasurable
  rw [hmap] at hint
  simpa using hint.symm

/-- Exact Gamma-ratio expectation of `\zeta_N` (`eq:mean zeta`). -/
theorem integral_zetaNorm_eq {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, zetaNorm N x ∂gaussianMeasure N =
      (1 / Real.sqrt N) * Real.Gamma ((N : ℝ) + 1 / 2) / Real.Gamma N := by
  rw [integral_zetaNorm_eq_chi,
    TauCeti.Probability.integral_id_chiMeasure (by positivity) zero_lt_one]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [one_mul, show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring,
    show (2 * (N : ℝ) + 1) / 2 = (N : ℝ) + 1 / 2 by ring, Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hNpos).ne']

/-- Upper bound `E[\zeta_N] ≤ 1` for all `N : ℕ`. -/
theorem integral_zetaNorm_le_one (N : ℕ) :
    ∫ x, zetaNorm N x ∂gaussianMeasure N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [zetaNorm]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsqrt_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by positivity)
    rw [integral_zetaNorm_eq_chi]
    have hchi := TauCeti.Probability.integral_id_chiMeasure_le (k := (2 * N : ℝ)) (s := 1)
      zero_le_one
    rw [one_mul] at hchi
    calc
      (Real.sqrt (2 * N))⁻¹ * ∫ r, r ∂chiMeasure (2 * N) 1
          ≤ (Real.sqrt (2 * N))⁻¹ * Real.sqrt (2 * N) :=
            mul_le_mul_of_nonneg_left hchi (inv_nonneg.mpr hsqrt_pos.le)
      _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'

/-- Lower bound `1 - 1 / (2N) ≤ E[\zeta_N]` for `1 ≤ N`. -/
theorem one_sub_inv_two_mul_le_integral_zetaNorm {N : ℕ} (hN : 1 ≤ N) :
    1 - 1 / (2 * (N : ℝ)) ≤ ∫ x, zetaNorm N x ∂gaussianMeasure N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2Npos : 0 < 2 * (N : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr h2Npos
  have hchi := TauCeti.Probability.mul_div_sqrt_add_one_le_integral_id_chiMeasure
    (k := 2 * (N : ℝ)) (s := 1) (by positivity) zero_le_one
  rw [one_mul] at hchi
  have hdiv : Real.sqrt (2 * N) = (Real.sqrt (2 * N))⁻¹ * (2 * (N : ℝ)) :=
    (eq_inv_mul_iff_mul_eq₀ hsqrt_pos.ne').mpr (Real.mul_self_sqrt h2Npos.le)
  have hlow : Real.sqrt (2 * N) / Real.sqrt (2 * N + 1) ≤
      ∫ x, zetaNorm N x ∂gaussianMeasure N := by
    rw [integral_zetaNorm_eq_chi]
    calc
      Real.sqrt (2 * N) / Real.sqrt (2 * N + 1)
          = (Real.sqrt (2 * N))⁻¹ * (2 * (N : ℝ) / Real.sqrt (2 * N + 1)) := by
            conv_lhs => rw [hdiv, mul_div_assoc]
      _ ≤ (Real.sqrt (2 * N))⁻¹ * ∫ r, r ∂chiMeasure (2 * N) 1 :=
            mul_le_mul_of_nonneg_left hchi (inv_nonneg.mpr hsqrt_pos.le)
  refine le_trans ?_ hlow
  have hsq : (1 - 1 / (2 * (N : ℝ))) ^ 2 ≤
      (Real.sqrt (2 * N) / Real.sqrt (2 * N + 1)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h2Npos.le, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    have hpoly : (1 - 1 / (2 * (N : ℝ))) ^ 2 * (2 * (N : ℝ) + 1) =
        2 * (N : ℝ) - (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) / (4 * (N : ℝ) ^ 2) := by
      field_simp [h2Npos.ne']; ring
    rw [hpoly]
    have hnum : 0 ≤ (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) / (4 * (N : ℝ) ^ 2) :=
      div_nonneg (by nlinarith [hN1]) (by positivity)
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-- Polar factorization (`eq:Z= zeta hk(zk)`): `E[|Z_k(z)|] = E[\zeta_N] * E[|h_k(z)|]`. -/
theorem integral_norm_gaussianNormalizedCuspForm_eq_zetaNorm_mul (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    ∫ x, ‖gaussianNormalizedCuspForm k B x z‖ ∂gaussianMeasure (dimCuspForm k) =
      (∫ x, zetaNorm (dimCuspForm k) x ∂gaussianMeasure (dimCuspForm k)) *
        ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k) := by
  let S : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k)) →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦
        ∑ j : Fin (dimCuspForm k),
          ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) *
            normalizedCuspForm k (B j) z
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, Complex.ofReal_add]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_add_distrib
        ring
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Finset.smul_sum, Complex.real_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :=
    (normSeminorm ℝ ℂ).comp S
  have hp_x (x : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :
      ‖gaussianNormalizedCuspForm k B x z‖ = (Real.sqrt (2 * (dimCuspForm k)))⁻¹ * p x := by
    change ‖((1 / Real.sqrt (2 * (dimCuspForm k : ℝ)) : ℝ) : ℂ) * S x‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]; rfl
  have hp_u (u : SphereSample (dimCuspForm k)) : p u.1 = ‖normalizedRandomCuspForm k B u z‖ := by
    change ‖∑ j : Fin (dimCuspForm k),
      ((u.1 (Sum.inl j) : ℂ) + Complex.I * (u.1 (Sum.inr j) : ℂ)) *
        normalizedCuspForm k (B j) z‖ = _
    rw [normalizedRandomCuspForm_apply]
    refine congrArg norm (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [complexSphereSample_apply, mul_comm (u.1 (Sum.inr j) : ℂ) Complex.I]
  have hsem := Seminorm.integral_seminorm_stdGaussian p
  rw [finrank_euclideanSum] at hsem
  push_cast at hsem
  simp_rw [hp_x, integral_const_mul, hp_u] at hsem ⊢
  rw [hsem, integral_zetaNorm_eq_chi, mul_assoc]

/-- Exact Gaussian modulus mean (`eq:var to exp`):
`E[|Z_k(z)|] = (√π / 2) * √(r_k(z, z).re)`. -/
theorem integral_norm_gaussianNormalizedCuspForm_eq_sqrt_pi_div_two_mul_sqrt_covarKernel
    (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    ∫ x, ‖gaussianNormalizedCuspForm k B x z‖ ∂gaussianMeasure (dimCuspForm k) =
      (Real.sqrt Real.pi / 2) * Real.sqrt (covarKernel k B z z).re := by
  let N := dimCuspForm k
  rcases eq_or_ne N 0 with hN0 | hN0
  · have : IsEmpty (Fin N) := by rw [hN0]; infer_instance
    have hZ0 : ∀ x, gaussianNormalizedCuspForm k B x z = 0 := fun x ↦ by
      simp [gaussianNormalizedCuspForm_apply, N, hN0]
    have hr0 : (covarKernel k B z z).re = 0 := by simp [covarKernel_diag_re, N, hN0]
    simp_rw [hZ0, norm_zero, integral_zero, hr0, Real.sqrt_zero, mul_zero]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let v : Fin N → ℂ := fun j ↦ normalizedCuspForm k (B j) z
    let L : Matrix Unit (Fin N) ℂ :=
      Matrix.of fun _ j ↦ ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) * v j
    let C₂ : Matrix (Fin N) (Fin N) ℂ := (2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have hcov_real : TauCeti.Probability.complexGaussianRealCovariance C₂ =
        (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;>
        by_cases hij : i = j <;> simp [C₂, Matrix.one_apply, hij]
    have hC₂_psd : C₂.PosSemidef := by
      rw [← TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff, hcov_real]
      exact Matrix.PosSemidef.one
    have hmap_cplx : (gaussianMeasure N).map (TauCeti.complexToRealEuclidean (Fin N)).symm =
        TauCeti.Probability.properComplexGaussianMeasure 0 C₂ := by
      have h1 := TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure
        (0 : Fin N → ℂ) C₂
      rw [hcov_real, map_zero, ProbabilityTheory.multivariateGaussian_zero_one] at h1
      have h2 := congrArg (Measure.map (TauCeti.complexToRealEuclidean (Fin N)).symm) h1.symm
      rw [Measure.map_map (by fun_prop) (by fun_prop)] at h2
      simpa [Function.comp_def] using h2
    have hZ_eq : (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
        (fun _ : Unit ↦ gaussianNormalizedCuspForm k B x z)) =
        (fun y : Fin N → ℂ ↦ L *ᵥ y + 0) ∘ (TauCeti.complexToRealEuclidean (Fin N)).symm := by
      ext x _
      dsimp only [Function.comp_apply, Pi.add_apply, Pi.zero_apply, L, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      rw [add_zero, gaussianNormalizedCuspForm_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.complexToRealEuclidean_symm_apply, mul_comm (x (Sum.inr j) : ℂ) Complex.I]
      have hcoeff : ((Real.sqrt (2 * (dimCuspForm k : ℝ)) : ℝ) : ℂ)⁻¹ =
          ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) := by
        rw [one_div, Complex.ofReal_inv]
      rw [hcoeff]; ring
    have hmap_Z : (gaussianMeasure N).map (fun x _ ↦ gaussianNormalizedCuspForm k B x z) =
        TauCeti.Probability.properComplexGaussianMeasure 0 (L * C₂ * Lᴴ) := by
      rw [hZ_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_cplx,
        TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC₂_psd L 0]
      simp
    let C : Matrix Unit Unit ℂ := L * C₂ * Lᴴ
    have hC_psd : C.PosSemidef := hC₂_psd.mul_mul_conjTranspose_same L
    have hC_entry : C () () = ((covarKernel k B z z).re : ℂ) := by
      have hL_sq : ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) *
          star ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) = ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
          Real.mul_self_sqrt (by positivity)]
      calc
        C () () = ∑ j, (2 : ℂ) * (L () j * star (L () j)) := by
          simp only [C, C₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, (2 : ℂ) * (((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) *
              star ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ)) * (v j * star (v j)) :=
            Finset.sum_congr rfl fun j _ ↦ by simp only [L, Matrix.of_apply, star_mul']; ring
        _ = ∑ j, ((1 / (N : ℝ) : ℝ) : ℂ) * ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hL_sq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; field_simp [hNpos.ne']
        _ = ((covarKernel k B z z).re : ℂ) := by
            rw [← Finset.mul_sum, covarKernel_diag_re]; push_cast; rfl
    have hZ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
        (fun _ : Unit ↦ gaussianNormalizedCuspForm k B x z)) := by
      rw [hZ_eq]
      exact (continuous_pi fun _ ↦ (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j)).add continuous_const).comp
        (TauCeti.complexToRealEuclidean (Fin N)).symm.continuous
    have hint_Z : ∫ x, ‖gaussianNormalizedCuspForm k B x z‖ ∂gaussianMeasure N =
        ∫ w : Unit → ℂ, ‖w () - (0 : Unit → ℂ) ()‖
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 C := by
      have hm := integral_map (μ := gaussianMeasure N) hZ_cont.measurable.aemeasurable
        (by fun_prop :
          Continuous (fun w : Unit → ℂ ↦ ‖w () - (0 : Unit → ℂ) ()‖)).aestronglyMeasurable
      rw [hmap_Z] at hm; simpa using hm.symm
    rw [hint_Z]
    have hCre : (C () ()).re = (covarKernel k B z z).re := by rw [hC_entry, Complex.ofReal_re]
    by_cases hpos : 0 < (C () ()).re
    · have hmap_norm := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
        (0 : Unit → ℂ) hC_psd () hpos
      have hm := integral_map (μ := TauCeti.Probability.properComplexGaussianMeasure 0 C)
        (by fun_prop : Measurable fun w : Unit → ℂ ↦ ‖w () - (0 : Unit → ℂ) ()‖).aemeasurable
        continuous_id.aestronglyMeasurable
      rw [hmap_norm] at hm
      dsimp only [id_eq] at hm
      rw [← hm, TauCeti.Probability.integral_id_chiMeasure (by norm_num) (Real.sqrt_pos.mpr
        (by positivity))]
      have hG3 : Real.Gamma ((2 + 1 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
        rw [show ((2 + 1 : ℝ) / 2) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      have hG2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
      rw [hG3, hG2, div_one, hCre,
        ← Real.sqrt_mul (div_nonneg (covarKernel_diag_re_nonneg k B z) zero_le_two),
        div_mul_cancel₀ _ two_ne_zero]
      ring
    · have hzero_re : (C () ()).re = 0 :=
        le_antisymm (not_lt.mp hpos) (hCre.symm ▸ covarKernel_diag_re_nonneg k B z)
      have hC0 : C = 0 := by
        ext a b
        have ha : a = () := Subsingleton.elim a ()
        have hb : b = () := Subsingleton.elim b ()
        subst ha hb
        simp [hC_entry, hCre.symm.trans hzero_re]
      rw [hC0, TauCeti.Probability.properComplexGaussianMeasure_zero, integral_dirac]
      simp [hCre.symm.trans hzero_re]

/-- Pointwise lower bound `(\sqrt{\pi} / 2) \sqrt{r_k(z, z)} ≤ \mathbb{E}[|h_k(z)|]`. -/
theorem sqrt_pi_div_two_mul_sqrt_covarKernel_le_integral_norm (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    (Real.sqrt Real.pi / 2) * Real.sqrt (covarKernel k B z z).re ≤
      ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k) := by
  rw [← integral_norm_gaussianNormalizedCuspForm_eq_sqrt_pi_div_two_mul_sqrt_covarKernel,
    integral_norm_gaussianNormalizedCuspForm_eq_zetaNorm_mul]
  have hint_nn : 0 ≤ ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k) :=
    integral_nonneg fun u ↦ norm_nonneg _
  calc
    (∫ x, zetaNorm (dimCuspForm k) x ∂gaussianMeasure (dimCuspForm k)) *
        ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k)
        ≤ 1 * ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k) :=
          mul_le_mul_of_nonneg_right (integral_zetaNorm_le_one _) hint_nn
    _ = ∫ u, ‖normalizedRandomCuspForm k B u z‖ ∂sphereProb (dimCuspForm k) := one_mul _

end GaussianConnection

end Papers.arxiv_2508_16813
