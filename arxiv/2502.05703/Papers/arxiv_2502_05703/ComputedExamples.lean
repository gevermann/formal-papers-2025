module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_05703.SmoothnessPrior
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Computed Examples: Tomography, Nonlinear EIT with pCN, and Hierarchical MEG

This module formalizes the mathematical models, operator factorizations, MCMC invariance, and
conjugate conditional updates from Section 4 ("Computed examples", lines 703–1011) of Daniela
Calvetti and Erkki Somersalo, *Subspace Splitting Fast Sampling from Gaussian Posterior
Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`, 2025):

1. **Fanbeam tomography**: continuous ray attenuation integral (`\label{xray}`), first-order
   mesh finite-difference incidence matrices with boundary anchoring, exact edge-jump quadratic
   form, full column rank from boundary connectivity, and preconditioned pseudoinverse identity
   `A * (α • L).pinv = (((α • L)ᵀ * (α • L))⁻¹ * Aᵀ)ᵀ * (α • L)ᵀ`.
2. **Cross-borehole tomography**: anisotropic Whittle–Matérn Kronecker precision factor
   `L_kron = (L_nz + lenZ⁻¹ ^ 2 • 1) ⊗ₖ (L_ny + lenY⁻¹ ^ 2 • 1)`, invertibility, positive
   definiteness, and Gaussian prior covariance `γ² • (L_kronᵀ * L_kron)⁻¹`.
3. **Electrical Impedance Tomography (EIT) & pCN MCMC**: conductivity reparametrization,
   linearization error `M(γ) = F(γ) - F(0) - DF(0) γ` (`M(γ) = o(‖γ‖)`), nonlinear potential
   `Φ(γ) = 1/2 ‖M(γ)‖² + ⟪M(γ), A γ - r⟫`, exact posterior factorization, preconditioned
   Crank–Nicolson (pCN) Gaussian proposal invariance and reversibility under `N(γ̄, C)`, and
   unit acceptance (`min 1 α = 1`) when `M = 0`.
4. **MEG dictionary learning**: parcel-grouped forward operator, joint negative log-posterior,
   unique global minimizer `θ_ℓ* = (‖x^ℓ‖²/2 + ϑ_ℓ) / κ_ℓ` of the IAS `θ`-subproblem, and
   exact Inverse-Gamma conjugate conditional density `InverseGamma(β + n_ℓ/2, ϑ_ℓ + ‖x^ℓ‖²/2)`.

## Main declarations

* `Papers.«arxiv-2502.05703».{rayIntegral, rayIntegral_add, rayIntegral_smul, rayIntegral_nonneg,
  IsFanbeamIncidence, norm_sq_mulVec_of_isFanbeamIncidence, rank_eq_of_isFanbeamIncidence,
  fanbeam_preconditioned_operator}`
* `Papers.«arxiv-2502.05703».{whittleMaternKronecker, isHermitian_whittleMaternKronecker,
  isUnit_and_inv_whittleMaternKronecker, posDef_whittleMaternKronecker,
  hasLaw_whittleMatern_prior}`
* `Papers.«arxiv-2502.05703».{eitConductivityPerturb, eitConductivity_pos, eitLinearizationError,
  isLittleO_eitLinearizationError, eitPotential, eit_nonlinear_logPosterior_eq,
  exp_eit_nonlinear_logPosterior_eq, pcnProposal, hasLaw_pcnProposal, pcnAcceptRatio,
  pcnAcceptRatio_eq_one_of_zero_error}`
* `Papers.«arxiv-2502.05703».{megForward, megJointNegLogPost, megThetaObjective,
  isUniqueMin_megThetaObjective, megCondThetaDensityFactor,
  megCondThetaDensityFactor_eq_inverseGammaPDFReal}`

## Source correspondence

Corresponds to Section 4 (`FastGaussianSampler.tex`, lines 703–1011) of `arXiv:2502.05703v1`:
* Fanbeam tomography (`\label{xray}`, lines 710–770): `rayIntegral`, `IsFanbeamIncidence`,
  `norm_sq_mulVec_of_isFanbeamIncidence`, `rank_eq_of_isFanbeamIncidence`,
  `fanbeam_preconditioned_operator`.
* Cross-borehole tomography (lines 772–800): `whittleMaternKronecker`,
  `isUnit_and_inv_whittleMaternKronecker`, `posDef_whittleMaternKronecker`,
  `hasLaw_whittleMatern_prior`.
* EIT & pCN (lines 803–920): `eitConductivityPerturb`, `eitLinearizationError`,
  `isLittleO_eitLinearizationError`, `eitPotential`, `eit_nonlinear_logPosterior_eq`,
  `exp_eit_nonlinear_logPosterior_eq`, `pcnProposal`, `hasLaw_pcnProposal`, `pcnAcceptRatio`,
  `pcnAcceptRatio_eq_one_of_zero_error`.
* MEG hierarchical model (lines 921–1011): `megForward`, `megJointNegLogPost`,
  `megThetaObjective`, `isUniqueMin_megThetaObjective`, `megCondThetaDensityFactor`,
  `megCondThetaDensityFactor_eq_inverseGammaPDFReal`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix intervalIntegral
open scoped RealInnerProductSpace Real Kronecker Asymptotics Topology

namespace Papers.arxiv_2502_05703

/-! ### 1. Fanbeam tomography: ray integrals and boundary-anchored finite differences -/

section FanbeamTomography

/-- Noiseless ray attenuation integral `∫_0^ℓ ρ(γ(t)) dt` along a ray parametrization `γ` of
arclength `ℓ`. -/
def rayIntegral (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ℓ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ℓ, ρ (γ t)

/-- Definitional formula for `rayIntegral`. -/
theorem rayIntegral_def (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ℓ : ℝ) : rayIntegral ρ γ ℓ = ∫ t in (0 : ℝ)..ℓ, ρ (γ t) := rfl

/-- Linearity of `rayIntegral` with respect to addition of densities. -/
theorem rayIntegral_add {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ℓ : ℝ}
    (h₁ : IntervalIntegrable (fun t ↦ ρ₁ (γ t)) volume 0 ℓ)
    (h₂ : IntervalIntegrable (fun t ↦ ρ₂ (γ t)) volume 0 ℓ) :
    rayIntegral (fun x ↦ ρ₁ x + ρ₂ x) γ ℓ = rayIntegral ρ₁ γ ℓ + rayIntegral ρ₂ γ ℓ := by
  simp only [rayIntegral_def]
  exact integral_add h₁ h₂

/-- Homogeneity of `rayIntegral` under scalar multiplication of the density. -/
theorem rayIntegral_smul (c : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    rayIntegral (fun x ↦ c * ρ x) γ ℓ = c * rayIntegral ρ γ ℓ := by
  simp only [rayIntegral_def, intervalIntegral.integral_const_mul]

/-- Nonnegativity of `rayIntegral` for nonnegative density distributions (`0 ≤ ℓ`). -/
theorem rayIntegral_nonneg {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hρ : ∀ x, 0 ≤ ρ x) :
    0 ≤ rayIntegral ρ γ ℓ :=
  integral_nonneg hℓ fun t _ ↦ hρ (γ t)

/-- First-order mesh finite-difference incidence structure on `n` interior nodes and `p` edges:
each edge `ℓ` is either an interior edge `(j, k)` with row `e_j - e_k` or a boundary-anchored
edge `(j, s)` with `s ∈ {-1, 1}` and row `s • e_j`. -/
def IsFanbeamIncidence {p n : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (edge : Fin p → (Fin n × Fin n) ⊕ (Fin n × ℝ)) : Prop :=
  ∀ ℓ : Fin p, match edge ℓ with
    | Sum.inl (j, k) => j ≠ k ∧ ∀ i : Fin n,
        L ℓ i = (if i = j then 1 else 0) - (if i = k then 1 else 0)
    | Sum.inr (j, s) => s ^ 2 = 1 ∧ ∀ i : Fin n,
        L ℓ i = if i = j then s else 0

/-- **Edge-jump quadratic form identity**: for a first-order finite-difference incidence matrix
`L`, `∑ ℓ, (L *ᵥ x) ℓ ^ 2` equals the sum of squared differences `(x j - x k) ^ 2` over interior
edges plus squared boundary-adjacent values `x j ^ 2`. -/
theorem norm_sq_mulVec_of_isFanbeamIncidence {p n : ℕ} {L : Matrix (Fin p) (Fin n) ℝ}
    {edge : Fin p → (Fin n × Fin n) ⊕ (Fin n × ℝ)}
    (hL : IsFanbeamIncidence L edge) (x : Fin n → ℝ) :
    ∑ ℓ : Fin p, (L *ᵥ x) ℓ ^ 2 =
      ∑ ℓ : Fin p, match edge ℓ with
        | Sum.inl (j, k) => (x j - x k) ^ 2
        | Sum.inr (j, _) => x j ^ 2 := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hℓ := hL ℓ
  cases h : edge ℓ with
  | inl jk =>
    rcases jk with ⟨j, k⟩
    rw [h] at hℓ
    obtain ⟨hjk, hrow⟩ := hℓ
    have hmul : (L *ᵥ x) ℓ = x j - x k := by
      simp only [Matrix.mulVec, dotProduct, hrow, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hmul]
  | inr js =>
    rcases js with ⟨j, s⟩
    rw [h] at hℓ
    obtain ⟨hs, hrow⟩ := hℓ
    have hmul : (L *ᵥ x) ℓ = s * x j := by
      simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hmul, mul_pow, hs, one_mul]

/-- **Full column rank from boundary connectivity**: if every interior node has a finite-difference
path to a boundary-anchored edge, then `L.rank = n`. -/
theorem rank_eq_of_isFanbeamIncidence {p n : ℕ} {L : Matrix (Fin p) (Fin n) ℝ}
    {edge : Fin p → (Fin n × Fin n) ⊕ (Fin n × ℝ)}
    (hL : IsFanbeamIncidence L edge)
    (hconn : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∃ ℓ : Fin p, match edge ℓ with
        | Sum.inl (j, k) => (j ∈ S ∧ k ∉ S) ∨ (k ∈ S ∧ j ∉ S)
        | Sum.inr (j, _) => j ∈ S) :
    L.rank = n := by
  refine (Matrix.rank_eq_card_iff_mulVec_injective L).mpr ?_ |>.trans (Fintype.card_fin n)
  refine (injective_iff_map_eq_zero L.mulVecLin).mpr fun x hx ↦ ?_
  rw [Matrix.mulVecLin_apply] at hx
  have hsum : ∑ ℓ : Fin p, (L *ᵥ x) ℓ ^ 2 = 0 := by simp [hx]
  rw [norm_sq_mulVec_of_isFanbeamIncidence hL x] at hsum
  have hterm : ∀ ℓ : Fin p, (match edge ℓ with
      | Sum.inl (j, k) => (x j - x k) ^ 2
      | Sum.inr (j, _) => x j ^ 2) = 0 := by
    intro ℓ
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ ↦ by
      cases edge ℓ' <;> exact sq_nonneg _).mp hsum ℓ (Finset.mem_univ ℓ)
  by_contra hx0
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨ℓ, hℓ⟩ := hconn S hS
  have ht := hterm ℓ
  cases h : edge ℓ with
  | inl jk =>
    rcases jk with ⟨j, k⟩
    rw [h] at hℓ ht
    have hjk_eq : x j = x k := sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
    rcases hℓ with ⟨hj, hk⟩ | ⟨hk, hj⟩
    · exact (Finset.mem_filter.mp hj).2 (hjk_eq ▸ by
        by_contra hxk; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))
    · exact (Finset.mem_filter.mp hk).2 (hjk_eq.symm ▸ by
        by_contra hxj; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  | inr js =>
    rcases js with ⟨j, s⟩
    rw [h] at hℓ ht
    exact (Finset.mem_filter.mp hℓ).2 (sq_eq_zero_iff.mp ht)

/-- **Scaled fanbeam preconditioned forward operator**: for `L.rank = n` and `α ≠ 0`,
`L_α = α • L` has full column rank `n` and satisfies
`A * L_α.pinv = ((L_αᵀ * L_α)⁻¹ * Aᵀ)ᵀ * L_αᵀ`. -/
theorem fanbeam_preconditioned_operator {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) {α : ℝ} (hα : α ≠ 0) :
    (α • L).rank = n ∧
      A * (α • L).pinv = (((α • L)ᵀ * (α • L))⁻¹ * Aᵀ)ᵀ * (α • L)ᵀ := by
  have hαL : (α • L).rank = n := by
    refine (Matrix.rank_eq_card_iff_mulVec_injective (α • L)).mpr ?_ |>.trans (Fintype.card_fin n)
    intro x y hxy
    have hmul : α • (L *ᵥ x) = α • (L *ᵥ y) := by
      simpa only [Matrix.smul_mulVec] using hxy
    exact mulVec_injective_of_rank_eq hL (smul_right_injective _ hα hmul)
  exact ⟨hαL, mul_pinv_eq_transpose_inv_mul_transpose A hαL⟩

end FanbeamTomography

/-! ### 2. Cross-borehole tomography: Whittle–Matérn Kronecker precision -/

section CrossBoreholeTomography

/-- Anisotropic Whittle–Matérn Kronecker precision factor
`L = (L_nz + lenZ⁻² • 1) ⊗ₖ (L_ny + lenY⁻² • 1)` on `Fin nz × Fin ny`. -/
def whittleMaternKronecker {nz ny : ℕ} (L_nz : Matrix (Fin nz) (Fin nz) ℝ)
    (L_ny : Matrix (Fin ny) (Fin ny) ℝ) (lenZ lenY : ℝ) :
    Matrix (Fin nz × Fin ny) (Fin nz × Fin ny) ℝ :=
  (L_nz + (lenZ⁻¹ ^ 2) • (1 : Matrix (Fin nz) (Fin nz) ℝ)) ⊗ₖ
    (L_ny + (lenY⁻¹ ^ 2) • (1 : Matrix (Fin ny) (Fin ny) ℝ))

/-- Symmetry (`IsHermitian`) of `whittleMaternKronecker` when `L_nz` and `L_ny` are Hermitian. -/
theorem isHermitian_whittleMaternKronecker {nz ny : ℕ} {L_nz : Matrix (Fin nz) (Fin nz) ℝ}
    {L_ny : Matrix (Fin ny) (Fin ny) ℝ} (hz : L_nz.IsHermitian) (hy : L_ny.IsHermitian)
    (lenZ lenY : ℝ) :
    (whittleMaternKronecker L_nz L_ny lenZ lenY).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [whittleMaternKronecker, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, star_trivial, smul_eq_mul]
  have h1 : L_nz j₁ i₁ = L_nz i₁ j₁ := by simpa using congrFun (congrFun hz.eq i₁) j₁
  have h2 : L_ny j₂ i₂ = L_ny i₂ j₂ := by simpa using congrFun (congrFun hy.eq i₂) j₂
  rw [h1, h2]
  simp [eq_comm]

/-- Invertibility and explicit Kronecker inverse of `whittleMaternKronecker` for positive-definite
1D finite-difference matrices `L_nz`, `L_ny` and positive correlation lengths `lenZ`, `lenY`. -/
theorem isUnit_and_inv_whittleMaternKronecker {nz ny : ℕ} {L_nz : Matrix (Fin nz) (Fin nz) ℝ}
    {L_ny : Matrix (Fin ny) (Fin ny) ℝ} (hz : L_nz.PosDef) (hy : L_ny.PosDef)
    {lenZ lenY : ℝ} (hlenZ : 0 < lenZ) (hlenY : 0 < lenY) :
    IsUnit (whittleMaternKronecker L_nz L_ny lenZ lenY) ∧
      (whittleMaternKronecker L_nz L_ny lenZ lenY)⁻¹ =
        (L_nz + (lenZ⁻¹ ^ 2) • 1)⁻¹ ⊗ₖ (L_ny + (lenY⁻¹ ^ 2) • 1)⁻¹ := by
  have _ := hlenZ; have _ := hlenY
  let Lz := L_nz + (lenZ⁻¹ ^ 2) • (1 : Matrix (Fin nz) (Fin nz) ℝ)
  let Ly := L_ny + (lenY⁻¹ ^ 2) • (1 : Matrix (Fin ny) (Fin ny) ℝ)
  have hLz : Lz.PosDef := hz.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg _))
  have hLy : Ly.PosDef := hy.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg _))
  have hdetz : IsUnit Lz.det := (Matrix.isUnit_iff_isUnit_det Lz).mp hLz.isUnit
  have hdety : IsUnit Ly.det := (Matrix.isUnit_iff_isUnit_det Ly).mp hLy.isUnit
  have hmul : (Lz ⊗ₖ Ly) * (Lz⁻¹ ⊗ₖ Ly⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv Lz hdetz,
      Matrix.mul_nonsing_inv Ly hdety, Matrix.one_kronecker_one]
  refine ⟨IsUnit.of_mul_eq_one _ hmul, Matrix.inv_eq_right_inv hmul⟩

private lemma exists_sqrt_factor_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) : ∃ R : Matrix (Fin k) (Fin k) ℝ, R * Rᴴ = M := by
  let U : Matrix (Fin k) (Fin k) ℝ := hM.isHermitian.eigenvectorUnitary
  let ev := hM.isHermitian.eigenvalues
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (ev i)
  refine ⟨U * D, ?_⟩
  have hD_conj : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs with hij1 hij2 hij3 <;> subst_vars <;> simp_all
  have hD_sq : D * D = Matrix.diagonal ev := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
  calc
    (U * D) * (U * D)ᴴ = U * (D * D) * Uᴴ := by
        rw [Matrix.conjTranspose_mul, hD_conj]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal ev * star U := by rw [hD_sq]; rfl
    _ = M := hM.isHermitian.spectral_theorem.symm

/-- Positive definiteness of the anisotropic Whittle–Matérn Kronecker precision factor
`whittleMaternKronecker L_nz L_ny lenZ lenY` when `L_nz.PosDef`, `L_ny.PosDef`, `0 < lenZ`,
`0 < lenY`. -/
theorem posDef_whittleMaternKronecker {nz ny : ℕ} {L_nz : Matrix (Fin nz) (Fin nz) ℝ}
    {L_ny : Matrix (Fin ny) (Fin ny) ℝ} (hz : L_nz.PosDef) (hy : L_ny.PosDef)
    {lenZ lenY : ℝ} (hlenZ : 0 < lenZ) (hlenY : 0 < lenY) :
    (whittleMaternKronecker L_nz L_ny lenZ lenY).PosDef := by
  let Lz := L_nz + (lenZ⁻¹ ^ 2) • (1 : Matrix (Fin nz) (Fin nz) ℝ)
  let Ly := L_ny + (lenY⁻¹ ^ 2) • (1 : Matrix (Fin ny) (Fin ny) ℝ)
  have hLz : Lz.PosDef := hz.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg _))
  have hLy : Ly.PosDef := hy.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg _))
  obtain ⟨Rz, hRz⟩ := exists_sqrt_factor_of_posDef hLz
  obtain ⟨Ry, hRy⟩ := exists_sqrt_factor_of_posDef hLy
  have hfac : (Rz ⊗ₖ Ry) * (Rz ⊗ₖ Ry)ᴴ = whittleMaternKronecker L_nz L_ny lenZ lenY := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRz, hRy]
    rfl
  have hpsd : (whittleMaternKronecker L_nz L_ny lenZ lenY).PosSemidef := by
    rw [← hfac]; exact Matrix.posSemidef_self_mul_conjTranspose (Rz ⊗ₖ Ry)
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_and_inv_whittleMaternKronecker hz hy hlenZ hlenY).1

/-- **Gaussian prior covariance for `L_kron X = W ~ N(0, γ² I)`**: when `L_nz.PosDef`,
`L_ny.PosDef`, `0 < lenZ`, `0 < lenY`, and `0 < γ`, setting `X = γ • L_kron⁻¹ W` gives
`X ~ N(0, (γ ^ 2) • (L_kronᵀ * L_kron)⁻¹)`. -/
theorem hasLaw_whittleMatern_prior {nz ny : ℕ} {L_nz : Matrix (Fin nz) (Fin nz) ℝ}
    {L_ny : Matrix (Fin ny) (Fin ny) ℝ} (hz : L_nz.PosDef) (hy : L_ny.PosDef)
    {lenZ lenY γ : ℝ} (hlenZ : 0 < lenZ) (hlenY : 0 < lenY)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin nz × Fin ny)}
    (hW : HasLaw W (multivariateGaussian 0 1) P) :
    let L := whittleMaternKronecker L_nz L_ny lenZ lenY
    HasLaw (fun ω ↦ (γ • L⁻¹).toEuclideanLin (W ω))
      (multivariateGaussian 0 ((γ ^ 2) • (Lᵀ * L)⁻¹)) P := by
  intro L
  have hLpos : L.PosDef := posDef_whittleMaternKronecker hz hy hlenZ hlenY
  have hLsym : Lᵀ = L := hLpos.isHermitian.eq
  have hLinv_sym : (L⁻¹)ᵀ = L⁻¹ := hLpos.inv.isHermitian.eq
  have hcov : (γ • L⁻¹) * (1 : Matrix (Fin nz × Fin ny) (Fin nz × Fin ny) ℝ) * (γ • L⁻¹)ᵀ =
      (γ ^ 2) • (Lᵀ * L)⁻¹ := by
    rw [Matrix.mul_one, Matrix.transpose_smul, hLinv_sym, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, hLsym, Matrix.mul_inv_rev]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin nz × Fin ny)) Matrix.PosSemidef.one (γ • L⁻¹) 0
  rw [map_zero, zero_add] at hmap
  exact (⟨by fun_prop, by simpa only [add_zero, hcov] using hmap⟩ :
    HasLaw (fun u ↦ (γ • L⁻¹).toEuclideanLin u)
      (multivariateGaussian 0 ((γ ^ 2) • (Lᵀ * L)⁻¹))
      (multivariateGaussian 0 1)).fun_comp hW

end CrossBoreholeTomography

/-! ### 3. Electrical Impedance Tomography (EIT) and pCN MCMC invariance -/

section EITAndPCN

/-- Dimensionless conductivity perturbation `ξ_ν = σ₀ (exp(γ_ν) - 1)` around background `σ₀`. -/
def eitConductivityPerturb (σ₀ γ : ℝ) : ℝ := σ₀ * (Real.exp γ - 1)

/-- Strict positivity of `σ₀ + eitConductivityPerturb σ₀ γ = σ₀ * exp(γ)` for `σ₀ > 0`. -/
theorem eitConductivity_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (γ : ℝ) :
    0 < σ₀ + eitConductivityPerturb σ₀ γ := by
  have heq : σ₀ + eitConductivityPerturb σ₀ γ = σ₀ * Real.exp γ := by
    simp only [eitConductivityPerturb]; ring
  rw [heq]
  exact mul_pos hσ₀ (Real.exp_pos γ)

/-- Nonlinear linearization error `M(γ) = F(γ) - F(0) - DF(0) γ`. -/
def eitLinearizationError {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (DF0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  F γ - F 0 - DF0 γ

/-- Definitional formula for `eitLinearizationError`. -/
theorem eitLinearizationError_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (DF0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : EuclideanSpace ℝ (Fin n)) :
    eitLinearizationError F DF0 γ = F γ - F 0 - DF0 γ := rfl

/-- When `F` is Fréchet-differentiable at `0` with derivative `DF0`, the linearization error
satisfies `eitLinearizationError F DF0.toLinearMap γ = o(γ)` as `γ → 0`. -/
theorem isLittleO_eitLinearizationError {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {DF0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hF : HasFDerivAt F DF0 0) :
    (fun γ ↦ eitLinearizationError F DF0.toLinearMap γ) =o[𝓝 0] fun γ ↦ γ := by
  simpa [eitLinearizationError_def, sub_zero, sub_sub] using hF.isLittleO

/-- Nonlinear potential `Φ(γ) = (1 / 2) * ‖M(γ)‖² + ⟪M(γ), A γ - r⟫` connecting the full
nonlinear EIT posterior to the linearized Gaussian posterior. -/
def eitPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖M γ‖ ^ 2 + ⟪M γ, A.toEuclideanLin γ - r⟫

/-- **Exact nonlinear-to-Gaussian log-posterior identity**:
`-(1/2) ‖A γ - r + M(γ)‖² - (1/2) ‖L γ‖² = -(1/2) ‖A γ - r‖² - (1/2) ‖L γ‖² - Φ(γ)`. -/
theorem eit_nonlinear_logPosterior_eq {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : EuclideanSpace ℝ (Fin n)) :
    -(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r + M γ‖ ^ 2 - (1 / 2 : ℝ) * ‖L.toEuclideanLin γ‖ ^ 2 =
      (-(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r‖ ^ 2 - (1 / 2 : ℝ) * ‖L.toEuclideanLin γ‖ ^ 2) -
        eitPotential A r M γ := by
  have hnorm : ‖A.toEuclideanLin γ - r + M γ‖ ^ 2 =
      ‖A.toEuclideanLin γ - r‖ ^ 2 + 2 * ⟪M γ, A.toEuclideanLin γ - r⟫ + ‖M γ‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
  rw [hnorm, eitPotential]
  ring

/-- **Exponential factorization of the nonlinear EIT posterior density**:
`exp(-(1/2) ‖A γ - r + M(γ)‖² - (1/2) ‖L γ‖²) =`
`exp(-(1/2) ‖A γ - r‖² - (1/2) ‖L γ‖²) * exp(-Φ(γ))`. -/
theorem exp_eit_nonlinear_logPosterior_eq {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r + M γ‖ ^ 2 -
        (1 / 2 : ℝ) * ‖L.toEuclideanLin γ‖ ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r‖ ^ 2 -
          (1 / 2 : ℝ) * ‖L.toEuclideanLin γ‖ ^ 2) *
        Real.exp (-eitPotential A r M γ) := by
  rw [eit_nonlinear_logPosterior_eq, sub_eq_add_neg, Real.exp_add]

/-- Preconditioned Crank–Nicolson (pCN) proposal
`γ* = γ̄ + √(1 - h²) (γ - γ̄) + h w*` with stepsize `0 < h < 1`. -/
def pcnProposal {n : ℕ} (γbar : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (γ w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  γbar + Real.sqrt (1 - h ^ 2) • (γ - γbar) + h • w

/-- **pCN Gaussian proposal invariance**: if `γ ~ N(γ̄, C)` and `w ~ N(0, C)` are independent
with `C.PosSemidef` and `0 < h < 1`, then `pcnProposal γbar h γ w ~ N(γbar, C)`. -/
theorem hasLaw_pcnProposal {n : ℕ} (γbar : EuclideanSpace ℝ (Fin n)) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ w : Ω → EuclideanSpace ℝ (Fin n)} (hγw : IndepFun γ w P)
    (hγ : HasLaw γ (multivariateGaussian γbar C) P)
    (hw : HasLaw w (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ pcnProposal γbar h (γ ω) (w ω)) (multivariateGaussian γbar C) P := by
  let _ : IsProbabilityMeasure P := hγ.isProbabilityMeasure
  let ρ := Real.sqrt (1 - h ^ 2)
  have h1h : 0 ≤ 1 - h ^ 2 := by nlinarith
  have hρsq : ρ ^ 2 + h ^ 2 = 1 := by
    dsimp only [ρ]; rw [Real.sq_sqrt h1h]; ring
  have hcent_map := TauCeti.Probability.map_affine_multivariateGaussian
    γbar hC (1 : Matrix (Fin n) (Fin n) ℝ) (-γbar)
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.toLpLin_one,
    LinearMap.id_apply, add_neg_cancel] at hcent_map
  have hγ_cent : HasLaw (fun ω ↦ γ ω - γbar) (multivariateGaussian 0 C) P := by
    have h1 : HasLaw (fun u ↦ u + -γbar) (multivariateGaussian 0 C)
        (multivariateGaussian γbar C) := ⟨by fun_prop, hcent_map⟩
    simpa [sub_eq_add_neg] using h1.fun_comp hγ
  have hscale (c : ℝ) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
      (hξ : HasLaw ξ (multivariateGaussian 0 C) P) :
      HasLaw (fun ω ↦ c • ξ ω) (multivariateGaussian 0 ((c ^ 2) • C)) P := by
    have hm := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hC (c • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
    have hcov : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * C *
        (c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = (c ^ 2) • C := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]
    have hlin : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin =
        fun u : EuclideanSpace ℝ (Fin n) ↦ c • u := by
      ext u i; simp
    rw [map_zero, zero_add] at hm
    have h1 : HasLaw (fun u ↦ c • u) (multivariateGaussian 0 ((c ^ 2) • C))
        (multivariateGaussian 0 C) := by
      have hm' : Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x)
          (multivariateGaussian 0 C) = multivariateGaussian 0 ((c ^ 2) • C) := by
        simpa only [add_zero, hcov, hlin] using hm
      exact ⟨by fun_prop, hm'⟩
    exact h1.fun_comp hξ
  have hind' : IndepFun (fun ω ↦ ρ • (γ ω - γbar)) (fun ω ↦ h • w ω) P :=
    (hγw.comp (measurable_id.sub_const γbar) measurable_id).comp
      (measurable_const_smul ρ) (measurable_const_smul h)
  have hsum := hind'.hasLaw_add (hscale ρ hγ_cent) (hscale h hw)
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
    (hC.smul (sq_nonneg ρ)) (hC.smul (sq_nonneg h)), zero_add, ← add_smul, hρsq, one_smul] at hsum
  have hshift := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) hC (1 : Matrix (Fin n) (Fin n) ℝ) γbar
  simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.toLpLin_one, LinearMap.id_apply] at hshift
  have hback : HasLaw (fun u ↦ γbar + u) (multivariateGaussian γbar C) (multivariateGaussian 0 C) :=
    ⟨by fun_prop, by simpa only [add_comm _ γbar] using hshift⟩
  have heq : (fun ω ↦ pcnProposal γbar h (γ ω) (w ω)) =
      fun ω ↦ γbar + (ρ • (γ ω - γbar) + h • w ω) := by
    funext ω; simp [pcnProposal, ρ, add_assoc]
  rw [heq]
  exact hback.fun_comp hsum

/-- pCN Metropolis–Hastings acceptance ratio `α = exp(-Φ(γ*) + Φ(γ))`. -/
def pcnAcceptRatio {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ_curr γ_prop : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-Φ γ_prop + Φ γ_curr)

/-- **Exact acceptance for linear models (`M = 0`)**: when the linearization error vanishes
(`M = 0`), `Φ = 0`, `pcnAcceptRatio = 1`, and every pCN proposal is accepted with probability
`min 1 α = 1`. -/
theorem pcnAcceptRatio_eq_one_of_zero_error {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (γ_curr γ_prop : EuclideanSpace ℝ (Fin n)) :
    pcnAcceptRatio (eitPotential A r (fun _ ↦ 0)) γ_curr γ_prop = 1 ∧
      min (1 : ℝ) (pcnAcceptRatio (eitPotential A r (fun _ ↦ 0)) γ_curr γ_prop) = 1 := by
  have hΦ : ∀ γ, eitPotential A r (fun _ ↦ 0) γ = 0 := fun γ ↦ by simp [eitPotential]
  simp [pcnAcceptRatio, hΦ]

end EITAndPCN

/-! ### 4. Dictionary learning in MEG: IAS optimality and Inverse-Gamma conjugacy -/

section HierarchicalMEG

/-- Parcel-grouped MEG forward operator `∑ ℓ : Fin L, L^ℓ x^ℓ`. -/
def megForward {m L : ℕ} {n_block : Fin L → ℕ}
    (L_block : ∀ ℓ : Fin L, Matrix (Fin m) (Fin (n_block ℓ)) ℝ)
    (x : ∀ ℓ : Fin L, EuclideanSpace ℝ (Fin (n_block ℓ))) : EuclideanSpace ℝ (Fin m) :=
  ∑ ℓ : Fin L, (L_block ℓ).toEuclideanLin (x ℓ)

/-- Joint negative log-posterior objective for the hierarchical Inverse-Gamma–Gaussian MEG
model (`FastGaussianSampler.tex`, line 944). -/
def megJointNegLogPost {m L : ℕ} {n_block : Fin L → ℕ}
    (L_block : ∀ ℓ : Fin L, Matrix (Fin m) (Fin (n_block ℓ)) ℝ)
    (σ_noise β : ℝ) (ϑ : Fin L → ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ∀ ℓ : Fin L, EuclideanSpace ℝ (Fin (n_block ℓ))) (θ : Fin L → ℝ) : ℝ :=
  (1 / (2 * σ_noise ^ 2)) * ‖b - megForward L_block x‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ ℓ : Fin L, ‖x ℓ‖ ^ 2 / θ ℓ +
    ∑ ℓ : Fin L, ϑ ℓ / θ ℓ +
    ∑ ℓ : Fin L, (β + 1 + (n_block ℓ : ℝ) / 2) * Real.log (θ ℓ)

/-- Single-parcel IAS `θ_ℓ` objective `c_ℓ / θ + κ_ℓ * log θ` where
`c_ℓ = ‖x^ℓ‖² / 2 + ϑ_ℓ` and `κ_ℓ = β + 1 + n_ℓ / 2`. -/
def megThetaObjective (c κ θ : ℝ) : ℝ := c / θ + κ * Real.log θ

/-- **Unique global minimizer of the IAS `θ_ℓ` update**: for `c > 0` and `κ > 0`,
`θ* = c / κ > 0` uniquely minimizes `θ ↦ c / θ + κ * Real.log θ` on `(0, ∞)`. -/
theorem isUniqueMin_megThetaObjective {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    let θ_star := c / κ
    0 < θ_star ∧
      ∀ θ : ℝ, 0 < θ →
        megThetaObjective c κ θ_star ≤ megThetaObjective c κ θ ∧
          (megThetaObjective c κ θ = megThetaObjective c κ θ_star → θ = θ_star) := by
  intro θ_star
  have hθs : 0 < θ_star := div_pos hc hκ
  refine ⟨hθs, fun θ hθ ↦ ?_⟩
  let t := θ_star / θ
  have ht : 0 < t := div_pos hθs hθ
  have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  have hlog_eq : Real.log t = t - 1 ↔ t = 1 :=
    ⟨fun h ↦ by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos ht hne).ne h,
     fun h ↦ by simp [h]⟩
  have hdiff : megThetaObjective c κ θ - megThetaObjective c κ θ_star =
      κ * ((t - 1) - Real.log t) := by
    have hc_eq : c = κ * θ_star := by dsimp [θ_star]; field_simp [hκ.ne']
    have hlog_div : Real.log t = Real.log θ_star - Real.log θ := Real.log_div hθs.ne' hθ.ne'
    simp only [megThetaObjective, t, hc_eq, hlog_div]
    field_simp [hθ.ne', hθs.ne']
    ring
  have hle : megThetaObjective c κ θ_star ≤ megThetaObjective c κ θ := by
    have hnonneg : 0 ≤ κ * ((t - 1) - Real.log t) :=
      mul_nonneg hκ.le (sub_nonneg.mpr hlog)
    linarith
  refine ⟨hle, fun heq ↦ ?_⟩
  have hzero : κ * ((t - 1) - Real.log t) = 0 := by linarith
  have ht1 : t = 1 := hlog_eq.mp (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hκ.ne')).symm
  exact ((div_eq_one_iff_eq hθ.ne').mp ht1).symm

/-- Unnormalized conditional density factor in `θ_ℓ` for the block-Gibbs step:
`θ_ℓ ^ (-(β + n_ℓ / 2) - 1) * exp(-(ϑ_ℓ + ‖x^ℓ‖² / 2) / θ_ℓ)`. -/
def megCondThetaDensityFactor (β ϑ normXSq : ℝ) (n_l : ℕ) (θ : ℝ) : ℝ :=
  θ ^ (-(β + (n_l : ℝ) / 2) - 1) * Real.exp (-(ϑ + normXSq / 2) / θ)

/-- **Conjugate Inverse-Gamma conditional posterior for MEG block-Gibbs**: for `0 < a` where
`a = β + n_ℓ / 2`, `0 < r` where `r = ϑ_ℓ + ‖x^ℓ‖² / 2`, and `0 < θ`,
`megCondThetaDensityFactor` is proportional to `inverseGammaPDFReal a r θ` (shape `a`, scale `r`).
-/
theorem megCondThetaDensityFactor_eq_inverseGammaPDFReal {β ϑ normXSq θ : ℝ} {n_l : ℕ}
    (ha : 0 < β + (n_l : ℝ) / 2) (hr : 0 < ϑ + normXSq / 2) (hθ : 0 < θ) :
    let a := β + (n_l : ℝ) / 2
    let r := ϑ + normXSq / 2
    TauCeti.Probability.inverseGammaPDFReal a r θ =
      (r ^ a / Real.Gamma a) * megCondThetaDensityFactor β ϑ normXSq n_l θ := by
  intro a r
  rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hθ, megCondThetaDensityFactor]
  ring

end HierarchicalMEG

end Papers.arxiv_2502_05703

end
