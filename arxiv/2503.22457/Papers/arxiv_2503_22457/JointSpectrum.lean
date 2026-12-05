module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Group Representations and Joint Spectral Points for Symmetric Gain Frameworks

For a discrete additive abelian symmetry group $\Gamma$ and a finite-dimensional complex Hilbert
space $X$, an affine isometric action $\tau : \Gamma \to \mathrm{Isom}(X)$ induces a point-group
unitary representation $d\tau : \Gamma \to U(X)$, a diagonal unitary representation
$\tilde{\tau} : \Gamma \to U(X^S)$ on finite direct sums, isometric twist operators $T_\sigma$ on
bounded sequence spaces $\ell^\infty(\Gamma, Z)$, and shift and twisted-shift representations
$\pi_Z$ and $\pi_{Z,\sigma}$ together with their intertwining operators. On the spectral side,
pairwise commuting bounded operators $T = (T_1, \dots, T_n)$ on $X$ have a nonempty finite joint
spectrum $\sigma(T) \subseteq \mathbb{C}^n$ satisfying the polynomial spectral mapping theorem and
Gelfand evaluation over the generated commutative unital operator subalgebra $\mathcal{A}$. When
$d\tau(\gamma_1), \dots, d\tau(\gamma_n)$ generate the point group $d\tau(\Gamma)$, the conjugated
characters $\bar{\chi}_\lambda = \overline{\psi_\lambda \circ d\tau} \in \widehat{\Gamma}$ form a
canonical tuple-independent subset $\Omega_{js}(\tau) \subseteq \widehat{\Gamma}$ of joint spectral
points, accompanied under standard Lean axioms by an orthonormal joint eigenbasis of $X$.

## Main declarations

- `Papers.arxiv_2503_22457.linearPartHom`, `Papers.arxiv_2503_22457.dτ`,
  `Papers.arxiv_2503_22457.dτCLM`, `Papers.arxiv_2503_22457.dτCLM_mem_unitary`
- `Papers.arxiv_2503_22457.tildeTau`, `Papers.arxiv_2503_22457.twistIso`,
  `Papers.arxiv_2503_22457.shiftRep`, `Papers.arxiv_2503_22457.twistedShiftRep`,
  `Papers.arxiv_2503_22457.IsIntertwiner`
- `Papers.arxiv_2503_22457.IsJointEigenvector`, `Papers.arxiv_2503_22457.jointSpectrum`,
  `Papers.arxiv_2503_22457.polyEvalTuple`, `Papers.arxiv_2503_22457.polyMap`,
  `Papers.arxiv_2503_22457.jointSpectrum_nonempty`,
  `Papers.arxiv_2503_22457.jointSpectrum_subset_pi_spectrum`,
  `Papers.arxiv_2503_22457.jointSpectrum_polyEvalTuple`
- `Papers.arxiv_2503_22457.operatorSubalgebra`,
  `Papers.arxiv_2503_22457.isClosed_operatorSubalgebra`,
  `Papers.arxiv_2503_22457.maximalIdealSpace`,
  `Papers.arxiv_2503_22457.jointSpectrum_eq_range_eval`,
  `Papers.arxiv_2503_22457.psiOfJointEigenvalue`
- `Papers.arxiv_2503_22457.IsPointGroupGeneratingTuple`,
  `Papers.arxiv_2503_22457.jointChar`, `Papers.arxiv_2503_22457.jointSpectralChar`,
  `Papers.arxiv_2503_22457.jointSpectralPointsTuple`,
  `Papers.arxiv_2503_22457.jointSpectralPointsTuple_eq`,
  `Papers.arxiv_2503_22457.jointSpectralPoints`,
  `Papers.arxiv_2503_22457.exists_orthonormalBasis_dτCLM_isJointEigenvector`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 2.1, Lemma 2.1, lines 238–276:
  `linearPartHom`, `affineIsometryEquiv_apply_eq`, `dτ`, `dτ_apply_eq_sub`, `dτ_ofAdd_add`,
  `commute_dτ`, `dτCLM`, `dτCLM_def`, `norm_dτCLM_apply`, `inner_dτCLM_apply`, `dτCLM_mem_unitary`,
  `tildeTau`, `twistIso`, `shiftRep`, `twistedShiftRep`, `IsIntertwiner`,
  `isIntertwiner_twistedShiftRep_shiftRep_iff`.
- Section 2.2, Lemma 2.3, lines 280–310:
  `IsJointEigenvector`, `jointSpectrum`, `jointSpectrum_single`, `operatorSubalgebra`,
  `isClosed_operatorSubalgebra`, `polyEvalAlgHom`, `polyEvalTuple`, `polyMap`,
  `jointSpectrum_nonempty`, `jointSpectrum_subset_pi_spectrum`, `jointSpectrum_finite`,
  `jointSpectrum_polyEvalTuple`, `maximalIdealSpace`, `jointSpectrum_eq_range_eval`,
  `psiOfJointEigenvalue`, `psiOfJointEigenvalue_unique`.
- Section 2.2, Lemma 2.4 and Lemma 2.5, lines 312–352, together with
  Theorem 2.17 (`\label{t:transpace}`, lines 653–658): `IsPointGroupGeneratingTuple`,
  `exists_isPointGroupGeneratingTuple`, `dτCLM_mem_operatorSubalgebra`, `jointChar`,
  `jointSpectralChar`, `jointSpectralPointsTuple`, `ncard_jointSpectralPointsTuple_eq`,
  `jointSpectralPointsTuple_eq`, `jointSpectralPoints`, `jointSpectralPoints_eq_tuple`,
  `exists_orthonormalBasis_dτCLM_isJointEigenvector`, `exists_orthonormalBasis_jointSpectralPoints`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction ComplexConjugate Function Set Topology
open scoped InnerProductSpace IsMulCommutative

namespace Papers.arxiv_2503_22457

/-! ### Section 2.1: Group representations, twists, shifts, and intertwiners -/

section LinearPartAndPointGroup

variable {Γ : Type*} [AddCommGroup Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Group homomorphism $\mathrm{Isom}(X) \to U(X)$ sending each affine isometric equivalence of a
complex Hilbert space $X$ to its linear isometric part. -/
def linearPartHom : (X ≃ᵃⁱ[ℂ] X) →* (X ≃ₗᵢ[ℂ] X) where
  toFun e := e.linearIsometryEquiv
  map_one' := by ext x; simpa using (1 : X ≃ᵃⁱ[ℂ] X).map_vsub x 0
  map_mul' e₁ e₂ := by
    ext x
    have h12 := (e₁ * e₂).map_vsub x 0
    have h2 := e₂.map_vsub x 0
    have h1 := e₁.map_vsub (e₂ x) (e₂ 0)
    simp only [vsub_eq_sub, sub_zero, AffineIsometryEquiv.coe_mul, comp_apply,
      LinearIsometryEquiv.coe_mul] at h12 h2 h1 ⊢
    rw [h12, ← h1, h2]

theorem linearPartHom_def (e : X ≃ᵃⁱ[ℂ] X) : linearPartHom e = e.linearIsometryEquiv := by rfl

@[simp, grind =]
theorem linearPartHom_apply (e : X ≃ᵃⁱ[ℂ] X) : linearPartHom e = e.linearIsometryEquiv := by rfl

/-- Decomposition $e(x) = de(x) + e(0)$ of an affine isometric equivalence. -/
theorem affineIsometryEquiv_apply_eq (e : X ≃ᵃⁱ[ℂ] X) (x : X) : e x = linearPartHom e x + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd 0 x

theorem linearPartHom_mul (e₁ e₂ : X ≃ᵃⁱ[ℂ] X) :
    linearPartHom (e₁ * e₂) = linearPartHom e₁ * linearPartHom e₂ :=
  map_mul linearPartHom e₁ e₂

/-- The unitary point-group representation $d\tau : \Gamma \to U(X)$ induced by $\tau$. -/
def dτ (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X) :=
  linearPartHom.comp τ

theorem dτ_def (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) : dτ τ = linearPartHom.comp τ := by rfl

@[simp, grind =]
theorem dτ_apply_linearIsometryEquiv (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (g : Multiplicative Γ) : (τ g).linearIsometryEquiv = dτ τ g := by rfl

theorem tau_apply_eq_dτ_add (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (g : Multiplicative Γ) (x : X) : τ g x = dτ τ g x + τ g 0 :=
  affineIsometryEquiv_apply_eq (τ g) x

theorem dτ_apply_eq_sub (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (g : Multiplicative Γ) (x : X) :
    dτ τ g x = τ g x - τ g 0 := by rw [tau_apply_eq_dτ_add, add_sub_cancel_right]

theorem dτ_ofAdd_add (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ₁ γ₂ : Γ) :
    dτ τ (Multiplicative.ofAdd (γ₁ + γ₂)) =
      dτ τ (Multiplicative.ofAdd γ₁) * dτ τ (Multiplicative.ofAdd γ₂) := by
  rw [ofAdd_add, map_mul]

theorem commute_dτ (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (g₁ g₂ : Multiplicative Γ) :
    Commute (dτ τ g₁) (dτ τ g₂) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Continuous linear endomorphism $d\tau(\gamma) \in B(X)$ attached to $\gamma \in \Gamma$. -/
def dτCLM (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) : X →L[ℂ] X :=
  (dτ τ (Multiplicative.ofAdd γ)).toContinuousLinearEquiv.toContinuousLinearMap

theorem dτCLM_def (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) :
    dτCLM τ γ = (dτ τ (Multiplicative.ofAdd γ)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem dτCLM_apply (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) (x : X) :
    dτCLM τ γ x = dτ τ (Multiplicative.ofAdd γ) x := by rfl

@[simp, grind =]
theorem dτCLM_zero (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    dτCLM τ 0 = ContinuousLinearMap.id ℂ X := by ext x; simp

theorem dτCLM_add (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ₁ γ₂ : Γ) :
    dτCLM τ (γ₁ + γ₂) = (dτCLM τ γ₁).comp (dτCLM τ γ₂) := by ext x; simp

@[simp, grind =]
theorem dτCLM_neg_comp_self (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) :
    (dτCLM τ (-γ)).comp (dτCLM τ γ) = ContinuousLinearMap.id ℂ X := by
  rw [← dτCLM_add, neg_add_cancel, dτCLM_zero]

@[simp, grind =]
theorem dτCLM_comp_neg_self (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) :
    (dτCLM τ γ).comp (dτCLM τ (-γ)) = ContinuousLinearMap.id ℂ X := by
  rw [← dτCLM_add, add_neg_cancel, dτCLM_zero]

theorem dτCLM_neg (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) :
    dτCLM τ (-γ) =
      (dτ τ (Multiplicative.ofAdd γ)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x; simp [ofAdd_neg]

theorem commute_dτCLM (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ₁ γ₂ : Γ) :
    Commute (dτCLM τ γ₁) (dτCLM τ γ₂) := by
  change dτCLM τ γ₁ * dτCLM τ γ₂ = dτCLM τ γ₂ * dτCLM τ γ₁
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← dτCLM_add, ← dτCLM_add,
    add_comm]

theorem norm_dτCLM_apply (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) (x : X) :
    ‖dτCLM τ γ x‖ = ‖x‖ := by simp

theorem inner_dτCLM_apply (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) (x y : X) :
    ⟪dτCLM τ γ x, dτCLM τ γ y⟫_ℂ = ⟪x, y⟫_ℂ := by simp [LinearIsometryEquiv.inner_map_map]

/-- The Hilbert-space adjoint of `dτCLM τ γ` is `dτCLM τ (-γ)`. -/
theorem adjoint_dτCLM [FiniteDimensional ℂ X] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) (γ : Γ) :
    have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
    ContinuousLinearMap.adjoint (dτCLM τ γ) = dτCLM τ (-γ) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc
    ⟪x, dτCLM τ γ y⟫_ℂ = ⟪dτCLM τ (-γ) x, dτCLM τ (-γ) (dτCLM τ γ y)⟫_ℂ :=
      (inner_dτCLM_apply τ (-γ) x (dτCLM τ γ y)).symm
    _ = ⟪dτCLM τ (-γ) x, y⟫_ℂ := by
      have h : dτCLM τ (-γ) (dτCLM τ γ y) = y := by
        have hcomp := DFunLike.congr_fun (dτCLM_neg_comp_self τ γ) y
        exact hcomp
      rw [h]

/-- Each point-group operator `dτCLM τ γ` belongs to the unitary group of $B(X)$. -/
theorem dτCLM_mem_unitary [FiniteDimensional ℂ X] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (γ : Γ) :
    have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
    dτCLM τ γ ∈ unitary (X →L[ℂ] X) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_dτCLM]
  exact ⟨dτCLM_neg_comp_self τ γ, dτCLM_comp_neg_self τ γ⟩

/-- Diagonal unitary representation $\tilde{\tau} : \Gamma \to U(X^S)$ on the $\ell^2$ direct sum
$X^S$ over a finite index type $S$. -/
def tildeTau (S : Type*) [Fintype S] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    Multiplicative Γ →* (PiLp 2 (fun _ : S ↦ X) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : S ↦ X)) where
  toFun g :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun s ↦ dτ τ g (x s))
      invFun := fun x ↦ WithLp.toLp 2 (fun s ↦ (dτ τ g).symm (x s))
      map_add' := fun x y ↦ by ext s; simp
      map_smul' := fun c x ↦ by ext s; simp
      left_inv := fun x ↦ by ext s; simp
      right_inv := fun x ↦ by ext s; simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp }
  map_one' := by ext x s; simp
  map_mul' g₁ g₂ := by ext x s; simp

theorem tildeTau_def (S : Type*) [Fintype S] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (g : Multiplicative Γ) (x : PiLp 2 (fun _ : S ↦ X)) :
    tildeTau S τ g x = WithLp.toLp 2 (fun s ↦ dτ τ g (x s)) := by rfl

@[simp, grind =]
theorem tildeTau_apply (S : Type*) [Fintype S] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (g : Multiplicative Γ) (x : PiLp 2 (fun _ : S ↦ X)) (s : S) :
    tildeTau S τ g x s = dτ τ g (x s) := by rfl

@[simp, grind =]
theorem tildeTau_symm_apply (S : Type*) [Fintype S] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    (g : Multiplicative Γ) (x : PiLp 2 (fun _ : S ↦ X)) (s : S) :
    (tildeTau S τ g).symm x s = (dτ τ g).symm (x s) := by rfl

end LinearPartAndPointGroup

section TwistShiftIntertwiner

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private def twistFun (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) (f : Γ →ᵇ Z) : Γ →ᵇ Z :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun γ ↦ σ (Multiplicative.ofAdd γ) (f γ)) ‖f‖
    (fun γ ↦ by simpa using f.norm_coe_le_norm γ)

/-- Isometric linear isomorphism $T_\sigma$ on $\ell^\infty(\Gamma, Z)$ associated to a
linear-isometry representation $\sigma : \Gamma \to U(Z)$. -/
def twistIso (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) : (Γ →ᵇ Z) ≃ₗᵢ[ℂ] (Γ →ᵇ Z) where
  toFun := twistFun σ
  invFun := twistFun (σ.comp (MulEquiv.inv (Multiplicative Γ)).toMonoidHom)
  map_add' f₁ f₂ := by ext γ; simp [twistFun]
  map_smul' c f := by ext γ; simp [twistFun]
  left_inv f := by ext γ; simp [twistFun]
  right_inv f := by ext γ; simp [twistFun]
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro γ; simpa [twistFun] using f.norm_coe_le_norm γ
    · refine BoundedContinuousFunction.norm_le ?_ |>.mpr fun γ ↦ ?_
      · exact norm_nonneg _
      · have h : ‖twistFun σ f γ‖ ≤ ‖twistFun σ f‖ := (twistFun σ f).norm_coe_le_norm γ
        change ‖f γ‖ ≤ ‖twistFun σ f‖
        have h' : ‖twistFun σ f γ‖ = ‖f γ‖ := by simp [twistFun]
        exact h'.symm ▸ h

theorem twistIso_def (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) (f : Γ →ᵇ Z) :
    (twistIso σ f : Γ → Z) = fun γ ↦ σ (Multiplicative.ofAdd γ) (f γ) := by rfl

@[simp, grind =]
theorem twistIso_apply (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) (f : Γ →ᵇ Z) (γ : Γ) :
    twistIso σ f γ = σ (Multiplicative.ofAdd γ) (f γ) := by rfl

@[simp, grind =]
theorem twistIso_symm_apply (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) (f : Γ →ᵇ Z) (γ : Γ) :
    (twistIso σ).symm f γ = σ (Multiplicative.ofAdd (-γ)) (f γ) := by
  change twistFun (σ.comp (MulEquiv.inv (Multiplicative Γ)).toMonoidHom) f γ =
    σ (Multiplicative.ofAdd (-γ)) (f γ)
  simp [twistFun, ofAdd_neg]

private def shiftCLM (γ : Γ) : (Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ Z) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun γ' ↦ f (γ' - γ)) ‖f‖
          (fun γ' ↦ f.norm_coe_le_norm (γ' - γ))
      map_add' := fun f₁ f₂ ↦ by ext γ'; simp
      map_smul' := fun c f ↦ by ext γ'; simp }
    1
    (fun f ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro γ'; exact f.norm_coe_le_norm (γ' - γ))

variable (Γ Z) in
/-- Right-shift representation $\pi_Z : \Gamma \to B(\ell^\infty(\Gamma, Z))$. -/
def shiftRep : Multiplicative Γ →* ((Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ Z)) where
  toFun g := shiftCLM (Multiplicative.toAdd g)
  map_one' := by ext f γ'; simp [shiftCLM]
  map_mul' g₁ g₂ := by ext f γ'; simp [shiftCLM, toAdd_mul, sub_sub]

theorem shiftRep_def (γ : Γ) (f : Γ →ᵇ Z) :
    (shiftRep Γ Z (Multiplicative.ofAdd γ) f : Γ → Z) = fun γ' ↦ f (γ' - γ) := by rfl

@[simp, grind =]
theorem shiftRep_apply (g : Multiplicative Γ) (f : Γ →ᵇ Z) (γ' : Γ) :
    shiftRep Γ Z g f γ' = f (γ' - Multiplicative.toAdd g) := by rfl

theorem shiftRep_ofAdd_add (γ₁ γ₂ : Γ) :
    shiftRep Γ Z (Multiplicative.ofAdd (γ₁ + γ₂)) =
      (shiftRep Γ Z (Multiplicative.ofAdd γ₁)).comp (shiftRep Γ Z (Multiplicative.ofAdd γ₂)) := by
  rw [ofAdd_add, map_mul, ContinuousLinearMap.mul_def]

@[simp, grind =]
theorem norm_shiftRep_apply (g : Multiplicative Γ) (f : Γ →ᵇ Z) : ‖shiftRep Γ Z g f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
    intro γ'; simpa using f.norm_coe_le_norm (γ' - Multiplicative.toAdd g)
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (shiftRep Γ Z g f))]
    intro γ'; simpa using (shiftRep Γ Z g f).norm_coe_le_norm (γ' + Multiplicative.toAdd g)

/-- Twisted shift representation $\pi_{Z,\sigma}(\gamma) = T_\sigma \circ \pi_Z(\gamma) \circ
T_\sigma^{-1}$ on $\ell^\infty(\Gamma, Z)$. -/
def twistedShiftRep (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) :
    Multiplicative Γ →* ((Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ Z)) where
  toFun g :=
    (twistIso σ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((shiftRep Γ Z g).comp
        (twistIso σ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  map_one' := by ext f γ'; simp
  map_mul' g₁ g₂ := by ext f γ'; simp [ContinuousLinearMap.mul_def, sub_sub]

theorem twistedShiftRep_def (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z)) (g : Multiplicative Γ) :
    twistedShiftRep σ g =
      (twistIso σ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((shiftRep Γ Z g).comp
          (twistIso σ).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem twistedShiftRep_apply (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z))
    (g : Multiplicative Γ) (f : Γ →ᵇ Z) (γ' : Γ) :
    twistedShiftRep σ g f γ' = σ g (f (γ' - Multiplicative.toAdd g)) := by
  have hγ : Multiplicative.ofAdd γ' *
      (Multiplicative.ofAdd (γ' - Multiplicative.toAdd g))⁻¹ = g := by
    rw [← ofAdd_neg, ← ofAdd_add, neg_sub, add_sub_cancel, ofAdd_toAdd]
  simp only [twistedShiftRep, MonoidHom.coe_mk, OneHom.coe_mk, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    twistIso_apply, shiftRep_apply, twistIso_symm_apply, ofAdd_neg, map_inv]
  have hσ : σ (Multiplicative.ofAdd γ') *
      (σ (Multiplicative.ofAdd (γ' - Multiplicative.toAdd g)))⁻¹ = σ g := by
    calc
      σ (Multiplicative.ofAdd γ') *
          (σ (Multiplicative.ofAdd (γ' - Multiplicative.toAdd g)))⁻¹ =
          σ (Multiplicative.ofAdd γ') *
            σ (Multiplicative.ofAdd (γ' - Multiplicative.toAdd g))⁻¹ := by
        rw [MonoidHom.map_inv]
      _ = σ (Multiplicative.ofAdd γ' *
            (Multiplicative.ofAdd (γ' - Multiplicative.toAdd g))⁻¹) :=
        (σ.map_mul _ _).symm
      _ = σ g := by rw [hγ]
  have hσ' := congrArg (fun E : Z ≃ₗᵢ[ℂ] Z ↦ E (f (γ' - Multiplicative.toAdd g))) hσ
  simpa [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv] using hσ'

@[simp, grind =]
theorem norm_twistedShiftRep_apply (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z))
    (g : Multiplicative Γ) (f : Γ →ᵇ Z) :
    ‖twistedShiftRep σ g f‖ = ‖f‖ := by simp [twistedShiftRep_def]

/-- Intertwining predicate $C \circ \pi_1(g) = \pi_2(g) \circ C$ for all $g \in G$. -/
def IsIntertwiner {G E₁ E₂ : Type*} [Monoid G]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (π₁ : G →* (E₁ →L[ℂ] E₁)) (π₂ : G →* (E₂ →L[ℂ] E₂)) (C : E₁ →L[ℂ] E₂) : Prop :=
  ∀ g : G, C.comp (π₁ g) = (π₂ g).comp C

theorem isIntertwiner_def {G E₁ E₂ : Type*} [Monoid G]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (π₁ : G →* (E₁ →L[ℂ] E₁)) (π₂ : G →* (E₂ →L[ℂ] E₂)) (C : E₁ →L[ℂ] E₂) :
    IsIntertwiner π₁ π₂ C = ∀ g : G, C.comp (π₁ g) = (π₂ g).comp C := by rfl

@[simp, grind =]
theorem isIntertwiner_iff {G E₁ E₂ : Type*} [Monoid G]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {π₁ : G →* (E₁ →L[ℂ] E₁)} {π₂ : G →* (E₂ →L[ℂ] E₂)} {C : E₁ →L[ℂ] E₂} :
    IsIntertwiner π₁ π₂ C ↔ ∀ g : G, C.comp (π₁ g) = (π₂ g).comp C := Iff.rfl

/-- $C$ intertwines $\pi_{Z,\sigma}$ with $\pi_2$ iff $C \circ T_\sigma$ intertwines $\pi_Z$
with $\pi_2$. -/
theorem isIntertwiner_twistedShiftRep_iff {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z))
    (π₂ : Multiplicative Γ →* (E₂ →L[ℂ] E₂))
    (C : (Γ →ᵇ Z) →L[ℂ] E₂) :
    IsIntertwiner (twistedShiftRep σ) π₂ C ↔
      IsIntertwiner (shiftRep Γ Z) π₂
        (C.comp (twistIso σ).toContinuousLinearEquiv.toContinuousLinearMap) := by
  let T : (Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ Z) := (twistIso σ).toContinuousLinearEquiv.toContinuousLinearMap
  let Tinv : (Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ Z) :=
    (twistIso σ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hTTinv : T.comp Tinv = ContinuousLinearMap.id ℂ (Γ →ᵇ Z) := by ext f γ; simp [T, Tinv]
  have hTinvT : Tinv.comp T = ContinuousLinearMap.id ℂ (Γ →ᵇ Z) := by ext f γ; simp [T, Tinv]
  constructor
  · intro hC g
    have hg := congrArg (fun L ↦ L.comp T) (hC g)
    change (C.comp (T.comp ((shiftRep Γ Z g).comp Tinv))).comp T = ((π₂ g).comp C).comp T at hg
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hTinvT, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc C T, ContinuousLinearMap.comp_assoc (π₂ g) C T] at hg
    exact hg
  · intro hCT g
    ext f
    have hg := DFunLike.congr_fun (hCT g) (Tinv f)
    have hTinv_f : T (Tinv f) = f := by
      have := DFunLike.congr_fun hTTinv f
      simpa using this
    change C (T (shiftRep Γ Z g (Tinv f))) = π₂ g (C (T (Tinv f))) at hg
    rw [hTinv_f] at hg
    exact hg

theorem isIntertwiner_twistedShiftRep_shiftRep_iff {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (σ : Multiplicative Γ →* (Z ≃ₗᵢ[ℂ] Z))
    (C : (Γ →ᵇ Z) →L[ℂ] (Γ →ᵇ W)) :
    IsIntertwiner (twistedShiftRep σ) (shiftRep Γ W) C ↔
      IsIntertwiner (shiftRep Γ Z) (shiftRep Γ W)
        (C.comp (twistIso σ).toContinuousLinearEquiv.toContinuousLinearMap) :=
  isIntertwiner_twistedShiftRep_iff σ (shiftRep Γ W) C

end TwistShiftIntertwiner

/-! ### Section 2.2: Joint spectrum, polynomial spectral mapping, and maximal ideal space -/

section JointSpectrumGeneral

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- $a \in X$ is a joint eigenvector of $T \in B(X)^n$ for $\mu \in \mathbb{C}^n$. -/
def IsJointEigenvector {n : ℕ} (T : Fin n → (X →L[ℂ] X)) (μ : Fin n → ℂ) (a : X) : Prop :=
  a ≠ 0 ∧ ∀ j : Fin n, T j a = μ j • a

theorem isJointEigenvector_def {n : ℕ} (T : Fin n → (X →L[ℂ] X)) (μ : Fin n → ℂ) (a : X) :
    IsJointEigenvector T μ a = (a ≠ 0 ∧ ∀ j : Fin n, T j a = μ j • a) := by rfl

@[simp, grind =]
theorem isJointEigenvector_iff {n : ℕ} {T : Fin n → (X →L[ℂ] X)} {μ : Fin n → ℂ} {a : X} :
    IsJointEigenvector T μ a ↔ a ≠ 0 ∧ ∀ j : Fin n, T j a = μ j • a := Iff.rfl

/-- The joint spectrum $\sigma(T) \subseteq \mathbb{C}^n$ of $T \in B(X)^n$. -/
def jointSpectrum {n : ℕ} (T : Fin n → (X →L[ℂ] X)) : Set (Fin n → ℂ) :=
  {μ | ∃ a : X, IsJointEigenvector T μ a}

theorem jointSpectrum_def {n : ℕ} (T : Fin n → (X →L[ℂ] X)) :
    jointSpectrum T = {μ | ∃ a : X, IsJointEigenvector T μ a} := by rfl

@[simp, grind =]
theorem mem_jointSpectrum_iff {n : ℕ} {T : Fin n → (X →L[ℂ] X)} {μ : Fin n → ℂ} :
    μ ∈ jointSpectrum T ↔ ∃ a : X, IsJointEigenvector T μ a := Iff.rfl

theorem jointSpectrum_subset_pi_spectrum {n : ℕ} (T : Fin n → (X →L[ℂ] X)) :
    jointSpectrum T ⊆ Set.univ.pi (fun j ↦ spectrum ℂ (T j)) := by
  intro μ ⟨a, ha_ne, ha_eig⟩ j _
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hzero : (algebraMap ℂ (X →L[ℂ] X) (μ j) - T j) a = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, ha_eig j]
  refine ha_ne ?_
  calc
    a = (↑u⁻¹ * ↑u : X →L[ℂ] X) a := by rw [Units.inv_mul]; rfl
    _ = (↑u⁻¹ : X →L[ℂ] X) ((algebraMap ℂ (X →L[ℂ] X) (μ j) - T j) a) := by rw [hu]; rfl
    _ = 0 := by rw [hzero, map_zero]

theorem jointSpectrum_single [FiniteDimensional ℂ X] (T : Fin 1 → (X →L[ℂ] X)) :
    (fun μ : Fin 1 → ℂ ↦ μ 0) '' jointSpectrum T = spectrum ℂ (T 0) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  ext z
  constructor
  · rintro ⟨μ, hμ, rfl⟩; exact jointSpectrum_subset_pi_spectrum T hμ 0 (Set.mem_univ 0)
  · intro hz
    rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
    obtain ⟨a, ha_mem, ha_ne⟩ := hz.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at ha_mem
    refine ⟨fun _ ↦ z, ⟨a, ha_ne, fun j ↦ ?_⟩, rfl⟩
    fin_cases j; exact ha_mem

/-- The unital subalgebra $\mathcal{A} \subseteq B(X)$ generated over $\mathbb{C}$ by $T$. -/
def operatorSubalgebra {n : ℕ} (T : Fin n → (X →L[ℂ] X)) : Subalgebra ℂ (X →L[ℂ] X) :=
  Algebra.adjoin ℂ (Set.range T)

theorem operatorSubalgebra_def {n : ℕ} (T : Fin n → (X →L[ℂ] X)) :
    operatorSubalgebra T = Algebra.adjoin ℂ (Set.range T) := by rfl

@[simp, grind =]
theorem mem_operatorSubalgebra_iff {n : ℕ} {T : Fin n → (X →L[ℂ] X)} {S : X →L[ℂ] X} :
    S ∈ operatorSubalgebra T ↔ S ∈ Algebra.adjoin ℂ (Set.range T) := Iff.rfl

theorem generator_mem_operatorSubalgebra {n : ℕ} (T : Fin n → (X →L[ℂ] X)) (j : Fin n) :
    T j ∈ operatorSubalgebra T := Algebra.subset_adjoin ⟨j, rfl⟩

theorem isMulCommutative_operatorSubalgebra {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) : IsMulCommutative (operatorSubalgebra T) :=
  Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)

/-- Multivariate polynomial functional calculus $\mathbb{C}[z_1, \dots, z_n] \to B(X)$. -/
def polyEvalAlgHom {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (X →L[ℂ] X) :=
  have : IsMulCommutative (operatorSubalgebra T) := isMulCommutative_operatorSubalgebra hcomm
  (operatorSubalgebra T).val.comp
    (MvPolynomial.aeval (R := ℂ) (S₁ := operatorSubalgebra T)
      (fun j ↦ ⟨T j, generator_mem_operatorSubalgebra T j⟩))

@[simp, grind =]
theorem polyEvalAlgHom_X {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (j : Fin n) :
    polyEvalAlgHom hcomm (MvPolynomial.X j) = T j := by
  have : IsMulCommutative (operatorSubalgebra T) := isMulCommutative_operatorSubalgebra hcomm
  change ((operatorSubalgebra T).val
    (MvPolynomial.aeval (R := ℂ) (S₁ := operatorSubalgebra T)
      (fun i ↦ ⟨T i, generator_mem_operatorSubalgebra T i⟩) (MvPolynomial.X j))) = T j
  rw [MvPolynomial.aeval_X]; rfl

@[grind =]
theorem polyEvalAlgHom_C {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (c : ℂ) :
    polyEvalAlgHom hcomm (MvPolynomial.C c) = c • (1 : X →L[ℂ] X) := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, map_one]

theorem polyEvalAlgHom_mem_operatorSubalgebra {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (q : MvPolynomial (Fin n) ℂ) :
    polyEvalAlgHom hcomm q ∈ operatorSubalgebra T := by
  have : IsMulCommutative (operatorSubalgebra T) := isMulCommutative_operatorSubalgebra hcomm
  exact (MvPolynomial.aeval (R := ℂ) (S₁ := operatorSubalgebra T)
    (fun j ↦ ⟨T j, generator_mem_operatorSubalgebra T j⟩) q).2

/-- Evaluation of a polynomial mapping $p : \mathbb{C}^n \to \mathbb{C}^m$ on $T$. -/
def polyEvalTuple {n m : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j))
    (p : Fin m → MvPolynomial (Fin n) ℂ) : Fin m → (X →L[ℂ] X) :=
  fun k ↦ polyEvalAlgHom hcomm (p k)

theorem polyEvalTuple_def {n m : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (p : Fin m → MvPolynomial (Fin n) ℂ) :
    polyEvalTuple hcomm p = fun k ↦ polyEvalAlgHom hcomm (p k) := by rfl

@[simp, grind =]
theorem polyEvalTuple_apply {n m : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (p : Fin m → MvPolynomial (Fin n) ℂ) (k : Fin m) :
    polyEvalTuple hcomm p k = polyEvalAlgHom hcomm (p k) := by rfl

/-- Scalar polynomial tuple map $p : \mathbb{C}^n \to \mathbb{C}^m$. -/
def polyMap {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ) (μ : Fin n → ℂ) : Fin m → ℂ :=
  fun k ↦ MvPolynomial.eval μ (p k)

theorem polyMap_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ) (μ : Fin n → ℂ) :
    polyMap p μ = fun k ↦ MvPolynomial.eval μ (p k) := by rfl

@[simp, grind =]
theorem polyMap_apply {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ) (μ : Fin n → ℂ)
    (k : Fin m) : polyMap p μ k = MvPolynomial.eval μ (p k) := by rfl

theorem polyEvalAlgHom_apply_of_isJointEigenvector {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) {μ : Fin n → ℂ} {a : X}
    (ha : IsJointEigenvector T μ a) (q : MvPolynomial (Fin n) ℂ) :
    polyEvalAlgHom hcomm q a = MvPolynomial.eval μ q • a := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q₁ q₂ hq₁ hq₂ => rw [map_add, add_apply, hq₁, hq₂, map_add, add_smul]
  | mul_X q j hq =>
    have hmul : polyEvalAlgHom hcomm (q * MvPolynomial.X j) a =
        polyEvalAlgHom hcomm q (T j a) := by
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, polyEvalAlgHom_X]
    rw [hmul, ha.2 j, map_smul, hq, smul_smul, map_mul, MvPolynomial.eval_X, mul_comm]

end JointSpectrumGeneral

section JointSpectrumFiniteDimensional

private theorem exists_jointEigenvector_end
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] :
    ∀ {n : ℕ} (L : Fin n → Module.End ℂ V), (∀ i j, Commute (L i) (L j)) →
      ∃ (μ : Fin n → ℂ) (v : V), v ≠ 0 ∧ ∀ j, L j v = μ j • v
  | 0, _, _ => let ⟨v, hv⟩ := exists_ne (0 : V); ⟨Fin.elim0, v, hv, fun j ↦ Fin.elim0 j⟩
  | n + 1, L, hcomm => by
    obtain ⟨μ₀, v₀, hv₀_ne, hv₀_eig⟩ :=
      exists_jointEigenvector_end (fun i : Fin n ↦ L i.castSucc)
        (fun i j ↦ hcomm i.castSucc j.castSucc)
    let Y : Submodule ℂ V := ⨅ i : Fin n, Module.End.eigenspace (L i.castSucc) (μ₀ i)
    have hv₀_mem : v₀ ∈ Y := by
      rw [Submodule.mem_iInf]
      exact fun i ↦ Module.End.mem_eigenspace_iff.mpr (hv₀_eig i)
    have : Nontrivial Y := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
    have hmaps : Set.MapsTo (L (Fin.last n)) Y Y := fun x hx ↦ by
      rw [SetLike.mem_coe, Submodule.mem_iInf] at hx ⊢
      exact fun i ↦
        Module.End.mapsTo_genEigenspace_of_comm (hcomm i.castSucc (Fin.last n)) (μ₀ i) 1 (hx i)
    obtain ⟨μ_last, hμ_last⟩ := Module.End.exists_eigenvalue ((L (Fin.last n)).restrict hmaps)
    obtain ⟨⟨w, hw_mem⟩, hw_eig, hw_ne⟩ := hμ_last.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hw_eig
    have hw_ne_V : w ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
    have hw_last : L (Fin.last n) w = μ_last • w := congrArg Subtype.val hw_eig
    rw [Submodule.mem_iInf] at hw_mem
    refine ⟨Fin.snoc μ₀ μ_last, w, hw_ne_V, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
    · simpa using hw_last
    · simpa using Module.End.mem_eigenspace_iff.mp (hw_mem i)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

theorem jointSpectrum_nonempty [Nontrivial X] {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) : (jointSpectrum T).Nonempty := by
  have hcomm_end : ∀ i j, Commute (T i : Module.End ℂ X) (T j : Module.End ℂ X) := fun i j ↦
    congrArg ContinuousLinearMap.toLinearMap (hcomm i j).eq
  obtain ⟨μ, a, ha_ne, ha_eig⟩ := exists_jointEigenvector_end (fun j ↦ (T j : Module.End ℂ X))
    hcomm_end
  exact ⟨μ, a, ha_ne, ha_eig⟩

theorem jointSpectrum_finite {n : ℕ} (T : Fin n → (X →L[ℂ] X)) : (jointSpectrum T).Finite := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  refine (Set.Finite.pi fun j ↦ ?_).subset (jointSpectrum_subset_pi_spectrum T)
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum (T j : Module.End ℂ X)

/-- **Polynomial spectral mapping theorem for the joint spectrum**:
$\sigma(p(T)) = p(\sigma(T))$. -/
theorem jointSpectrum_polyEvalTuple {n m : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j))
    (p : Fin m → MvPolynomial (Fin n) ℂ) :
    jointSpectrum (polyEvalTuple hcomm p) = polyMap p '' jointSpectrum T := by
  ext ν
  constructor
  · rintro ⟨v₀, hv₀_ne, hv₀_eig⟩
    let W : Submodule ℂ X :=
      ⨅ k : Fin m, Module.End.eigenspace (polyEvalTuple hcomm p k : Module.End ℂ X) (ν k)
    have hv₀_W : v₀ ∈ W := by
      rw [Submodule.mem_iInf]
      exact fun k ↦ Module.End.mem_eigenspace_iff.mpr (hv₀_eig k)
    have : Nontrivial W := ⟨⟨⟨v₀, hv₀_W⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
    have : IsMulCommutative (operatorSubalgebra T) := isMulCommutative_operatorSubalgebra hcomm
    have hcomm_pT : ∀ i k, Commute (polyEvalTuple hcomm p k : Module.End ℂ X)
        (T i : Module.End ℂ X) := fun i k ↦
      congrArg ContinuousLinearMap.toLinearMap
        (setLike_mul_comm (polyEvalAlgHom_mem_operatorSubalgebra hcomm (p k))
          (generator_mem_operatorSubalgebra T i))
    have hmaps : ∀ i : Fin n, Set.MapsTo (T i : Module.End ℂ X) W W := fun i x hx ↦ by
      rw [SetLike.mem_coe, Submodule.mem_iInf] at hx ⊢
      exact fun k ↦ Module.End.mapsTo_genEigenspace_of_comm (hcomm_pT i k) (ν k) 1 (hx k)
    let L : Fin n → Module.End ℂ W := fun i ↦ (T i : Module.End ℂ X).restrict (hmaps i)
    have hcomm_L : ∀ i j, Commute (L i) (L j) := fun i j ↦ by
      ext ⟨x, _⟩; exact DFunLike.congr_fun (hcomm i j).eq x
    obtain ⟨μ, ⟨a, ha_W⟩, ha_ne, ha_eig⟩ := exists_jointEigenvector_end L hcomm_L
    have ha_ne_X : a ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
    have ha_joint : IsJointEigenvector T μ a :=
      ⟨ha_ne_X, fun j ↦ congrArg Subtype.val (ha_eig j)⟩
    refine ⟨μ, ⟨a, ha_joint⟩, ?_⟩
    ext k
    rw [Submodule.mem_iInf] at ha_W
    have hk₁ : polyEvalTuple hcomm p k a = ν k • a := Module.End.mem_eigenspace_iff.mp (ha_W k)
    have hk₂ : polyEvalTuple hcomm p k a = polyMap p μ k • a :=
      polyEvalAlgHom_apply_of_isJointEigenvector hcomm ha_joint (p k)
    exact smul_left_injective ℂ ha_ne_X (hk₂.symm.trans hk₁)
  · rintro ⟨μ, ⟨a, ha⟩, rfl⟩
    exact ⟨a, ha.1, fun k ↦ polyEvalAlgHom_apply_of_isJointEigenvector hcomm ha (p k)⟩

theorem isClosed_operatorSubalgebra {n : ℕ} (T : Fin n → (X →L[ℂ] X)) :
    IsClosed (operatorSubalgebra T : Set (X →L[ℂ] X)) :=
  (operatorSubalgebra T).toSubmodule.isClosed_of_finiteDimensional

instance instCompleteSpaceOperatorSubalgebra {n : ℕ} (T : Fin n → (X →L[ℂ] X)) :
    CompleteSpace (operatorSubalgebra T) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  exact (isClosed_operatorSubalgebra T).completeSpace_coe

/-- Maximal ideal space $\mathcal{M}_{\mathcal{A}}$ of `operatorSubalgebra T`. -/
abbrev maximalIdealSpace {n : ℕ} (T : Fin n → (X →L[ℂ] X)) : Type _ :=
  WeakDual.characterSpace ℂ (operatorSubalgebra T)

omit [FiniteDimensional ℂ X] in
private theorem exists_smul_of_mem_operatorSubalgebra {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} {a : X} (ha : IsJointEigenvector T μ a)
    (S : operatorSubalgebra T) : ∃ c : ℂ, S.1 a = c • a := by
  obtain ⟨S_val, hS⟩ := S
  induction hS using Algebra.adjoin_induction with
  | mem R hR => rcases hR with ⟨j, rfl⟩; exact ⟨μ j, ha.2 j⟩
  | algebraMap c => exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add R₁ R₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [add_apply, hc₁, hc₂, add_smul]⟩
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, by
      change R₁ (R₂ a) = (c₁ * c₂) • a
      rw [hc₂, map_smul, hc₁, smul_smul, mul_comm]⟩

private theorem unit_inv_mem_adjoin_singleton (u : (X →L[ℂ] X)ˣ) :
    (↑u⁻¹ : X →L[ℂ] X) ∈ Algebra.adjoin ℂ ({(u : X →L[ℂ] X)} : Set (X →L[ℂ] X)) := by
  let f : X →L[ℂ] X := u
  have hf_adjoin : ∀ r : Polynomial ℂ,
      Polynomial.aeval f r ∈ Algebra.adjoin ℂ ({f} : Set (X →L[ℂ] X)) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ => rw [map_add]; exact add_mem hr₁ hr₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin rfl) k) c
  let flin : Module.End ℂ X := (f : Module.End ℂ X)
  have hinj : Function.Injective flin := fun x y hxy ↦ by
    have h1 : ((↑u⁻¹ : X →L[ℂ] X) * f) x = ((↑u⁻¹ : X →L[ℂ] X) * f) y :=
      congrArg (fun z ↦ (↑u⁻¹ : X →L[ℂ] X) z) hxy
    simpa [f] using h1
  let p : Polynomial ℂ := minpoly ℂ flin
  have hc0 : p.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective hinj
  obtain ⟨q, hq⟩ : Polynomial.X ∣ p - Polynomial.C (p.coeff 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  have hp_lin : (Polynomial.aeval flin p : Module.End ℂ X) = 0 := minpoly.aeval ℂ flin
  have hp_clm : Polynomial.aeval f p = 0 := by
    have hmap : ∀ r : Polynomial ℂ, (Polynomial.aeval f r : Module.End ℂ X) =
        Polynomial.aeval flin r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ => simp [hr₁, hr₂]
      | monomial k c =>
        have hpow : ∀ m : ℕ, ((f ^ m : X →L[ℂ] X) : Module.End ℂ X) = flin ^ m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', pow_succ']
            ext y
            change f ((f ^ m) y) = flin ((flin ^ m) y)
            rw [← ih]
            rfl
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        ext y
        change (c • f ^ k) y = (c • flin ^ k) y
        rw [smul_apply, LinearMap.smul_apply, ← hpow k]
        rfl
    ext x
    have hx := LinearMap.congr_fun hp_lin x
    change (Polynomial.aeval f p : Module.End ℂ X) x = 0
    rw [hmap p]
    exact hx
  have hrel : f * Polynomial.aeval f q = -p.coeff 0 • (1 : X →L[ℂ] X) := by
    have h0 : Polynomial.aeval f (Polynomial.X * q + Polynomial.C (p.coeff 0)) = 0 :=
      (eq_add_of_sub_eq hq) ▸ hp_clm
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, add_eq_zero_iff_eq_neg, ← neg_smul] at h0
    exact h0
  have hinv_eq : (↑u⁻¹ : X →L[ℂ] X) = (-(p.coeff 0)⁻¹) • Polynomial.aeval f q := by
    calc
      (↑u⁻¹ : X →L[ℂ] X) = (↑u⁻¹ : X →L[ℂ] X) * (-(p.coeff 0)⁻¹ • (-p.coeff 0 • 1)) := by
        rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hc0, one_smul, mul_one]
      _ = (-(p.coeff 0)⁻¹) • ((↑u⁻¹ * f) * Polynomial.aeval f q) := by
        rw [← hrel, mul_smul_comm, mul_assoc]
      _ = (-(p.coeff 0)⁻¹) • Polynomial.aeval f q := by simp [f]
  rw [hinv_eq]
  exact Subalgebra.smul_mem _ (hf_adjoin q) _

private def psiAlgHomOfEigenvector {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} {a : X} (ha : IsJointEigenvector T μ a) :
    operatorSubalgebra T →ₐ[ℂ] ℂ where
  toFun S := ⟪a, S.1 a⟫_ℂ / ⟪a, a⟫_ℂ
  map_one' := div_self (inner_self_ne_zero.mpr ha.1)
  map_mul' S₁ S₂ := by
    have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha.1
    obtain ⟨c₁, hc₁⟩ := exists_smul_of_mem_operatorSubalgebra ha S₁
    obtain ⟨c₂, hc₂⟩ := exists_smul_of_mem_operatorSubalgebra ha S₂
    have hmul : (S₁ * S₂).1 a = (c₁ * c₂) • a := by
      change S₁.1 (S₂.1 a) = (c₁ * c₂) • a
      rw [hc₂, map_smul, hc₁, smul_smul, mul_comm]
    rw [hmul, hc₁, hc₂, inner_smul_right, inner_smul_right, inner_smul_right,
      mul_div_cancel_right₀ _ haa, mul_div_cancel_right₀ _ haa, mul_div_cancel_right₀ _ haa]
  map_zero' := by simp
  map_add' S₁ S₂ := by simp [inner_add_right, add_div]
  commutes' c := by
    have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha.1
    change ⟪a, (algebraMap ℂ (operatorSubalgebra T) c).1 a⟫_ℂ / ⟪a, a⟫_ℂ = c
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      inner_smul_right, mul_div_cancel_right₀ _ haa]

/-- Unique multiplicative functional $\psi_\mu \in \mathcal{M}_{\mathcal{A}}$ for
$\mu \in \sigma(T)$. -/
def psiOfJointEigenvalue {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum T) : maximalIdealSpace T :=
  WeakDual.CharacterSpace.equivAlgHom.symm (psiAlgHomOfEigenvector hμ.choose_spec)

theorem psiOfJointEigenvalue_apply_gen {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum T) (j : Fin n) :
    psiOfJointEigenvalue hμ ⟨T j, generator_mem_operatorSubalgebra T j⟩ = μ j := by
  let a := hμ.choose
  have ha : IsJointEigenvector T μ a := hμ.choose_spec
  have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha.1
  change ⟪a, T j a⟫_ℂ / ⟪a, a⟫_ℂ = μ j
  rw [ha.2 j, inner_smul_right, mul_div_cancel_right₀ _ haa]

theorem psiOfJointEigenvalue_unique {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum T) (ψ : maximalIdealSpace T)
    (hψ : ∀ j : Fin n, ψ ⟨T j, generator_mem_operatorSubalgebra T j⟩ = μ j) :
    ψ = psiOfJointEigenvalue hμ := by
  refine DFunLike.coe_injective ?_
  funext ⟨S₀, hS₀⟩
  change ψ ⟨S₀, hS₀⟩ = psiOfJointEigenvalue hμ ⟨S₀, hS₀⟩
  induction hS₀ using Algebra.adjoin_induction with
  | mem R hR => rcases hR with ⟨j, rfl⟩; rw [hψ j, psiOfJointEigenvalue_apply_gen]
  | algebraMap c =>
    change ψ (algebraMap ℂ (operatorSubalgebra T) c) =
      psiOfJointEigenvalue hμ (algebraMap ℂ (operatorSubalgebra T) c)
    rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | add R₁ R₂ hR₁ hR₂ ih₁ ih₂ =>
    exact (map_add ψ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩).trans
      ((congrArg₂ (· + ·) ih₁ ih₂).trans
        (map_add (psiOfJointEigenvalue hμ) ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩).symm)
  | mul R₁ R₂ hR₁ hR₂ ih₁ ih₂ =>
    exact (map_mul ψ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩).trans
      ((congrArg₂ (· * ·) ih₁ ih₂).trans
        (map_mul (psiOfJointEigenvalue hμ) ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩).symm)

theorem op_apply_eq_psi_smul {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum T) {a : X}
    (ha : IsJointEigenvector T μ a) (S : operatorSubalgebra T) :
    S.1 a = psiOfJointEigenvalue hμ S • a := by
  let ψ_a : maximalIdealSpace T :=
    WeakDual.CharacterSpace.equivAlgHom.symm (psiAlgHomOfEigenvector ha)
  have hψ_a_eq : ψ_a = psiOfJointEigenvalue hμ := by
    refine psiOfJointEigenvalue_unique hμ ψ_a fun j ↦ ?_
    have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha.1
    change ⟪a, T j a⟫_ℂ / ⟪a, a⟫_ℂ = μ j
    rw [ha.2 j, inner_smul_right, mul_div_cancel_right₀ _ haa]
  obtain ⟨c, hc⟩ := exists_smul_of_mem_operatorSubalgebra ha S
  have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha.1
  have hc_val : ψ_a S = c := by
    change ⟪a, S.1 a⟫_ℂ / ⟪a, a⟫_ℂ = c
    rw [hc, inner_smul_right, mul_div_cancel_right₀ _ haa]
  rw [← hψ_a_eq, hc_val, hc]

/-- **Gelfand description of the joint spectrum**:
$\sigma(T) = \{(\psi(T_1), \dots, \psi(T_n)) : \psi \in \mathcal{M}_{\mathcal{A}}\}$. -/
theorem jointSpectrum_eq_range_eval {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    jointSpectrum T =
      Set.range (fun ψ : maximalIdealSpace T ↦
        fun j : Fin n ↦ ψ ⟨T j, generator_mem_operatorSubalgebra T j⟩) := by
  classical
  ext μ
  constructor
  · intro hμ; exact ⟨psiOfJointEigenvalue hμ, funext (psiOfJointEigenvalue_apply_gen hμ)⟩
  · rintro ⟨ψ, rfl⟩
    set ν : Fin n → ℂ := fun j ↦ ψ ⟨T j, generator_mem_operatorSubalgebra T j⟩
    change ν ∈ jointSpectrum T
    have hX : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have : Subsingleton (operatorSubalgebra T) := inferInstance
      exact IsEmpty.false ψ
    by_contra hν_not
    obtain ⟨lam₀, hlam₀⟩ := jointSpectrum_nonempty hcomm
    have hn_pos : 0 < n := by
      by_contra hn0
      exact hν_not ((funext fun j ↦ Fin.elim0 (Nat.eq_zero_of_not_pos hn0 ▸ j) : ν = lam₀) ▸
        hlam₀)
    have hdiff : ∀ lam ∈ jointSpectrum T, ∃ j : Fin n, ν j ≠ lam j := by
      intro lam hlam; by_contra hall; push Not at hall; exact hν_not (funext hall ▸ hlam)
    let F : Finset (Fin n → ℂ) := (jointSpectrum_finite T).toFinset
    let jOf : (Fin n → ℂ) → Fin n := fun lam ↦
      if h : lam ∈ jointSpectrum T then (hdiff lam h).choose else ⟨0, hn_pos⟩
    let q : MvPolynomial (Fin n) ℂ :=
      ∏ lam ∈ F, (MvPolynomial.X (jOf lam) - MvPolynomial.C (lam (jOf lam)))
    let R : X →L[ℂ] X := polyEvalAlgHom hcomm q
    let R_sub : operatorSubalgebra T := ⟨R, polyEvalAlgHom_mem_operatorSubalgebra hcomm q⟩
    have hψ_eval : ∀ r : MvPolynomial (Fin n) ℂ,
        ψ ⟨polyEvalAlgHom hcomm r, polyEvalAlgHom_mem_operatorSubalgebra hcomm r⟩ =
          MvPolynomial.eval ν r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have hc : (⟨polyEvalAlgHom hcomm (MvPolynomial.C c),
            polyEvalAlgHom_mem_operatorSubalgebra hcomm (MvPolynomial.C c)⟩ :
            operatorSubalgebra T) = algebraMap ℂ (operatorSubalgebra T) c := by
          ext x; simp [Algebra.algebraMap_eq_smul_one]
        rw [hc, AlgHomClass.commutes, MvPolynomial.eval_C, Algebra.algebraMap_self,
          RingHom.id_apply]
      | add r₁ r₂ hr₁ hr₂ =>
        have hadd : (⟨polyEvalAlgHom hcomm (r₁ + r₂),
            polyEvalAlgHom_mem_operatorSubalgebra hcomm (r₁ + r₂)⟩ : operatorSubalgebra T) =
          ⟨polyEvalAlgHom hcomm r₁, polyEvalAlgHom_mem_operatorSubalgebra hcomm r₁⟩ +
            ⟨polyEvalAlgHom hcomm r₂, polyEvalAlgHom_mem_operatorSubalgebra hcomm r₂⟩ := by
          ext x; simp
        rw [hadd, map_add, hr₁, hr₂, map_add]
      | mul_X r j hr =>
        have hmul : (⟨polyEvalAlgHom hcomm (r * MvPolynomial.X j),
            polyEvalAlgHom_mem_operatorSubalgebra hcomm (r * MvPolynomial.X j)⟩ :
            operatorSubalgebra T) =
          ⟨polyEvalAlgHom hcomm r, polyEvalAlgHom_mem_operatorSubalgebra hcomm r⟩ *
            ⟨T j, generator_mem_operatorSubalgebra T j⟩ := by
          ext x; simp
        rw [hmul, map_mul, hr, map_mul, MvPolynomial.eval_X]
    have hψR_ne : ψ R_sub ≠ 0 := by
      rw [hψ_eval q, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun lam hlamF ↦ ?_
      have hlam : lam ∈ jointSpectrum T := (jointSpectrum_finite T).mem_toFinset.mp hlamF
      have hj : ν (jOf lam) ≠ lam (jOf lam) := by
        dsimp only [jOf]; split_ifs; exact (hdiff lam hlam).choose_spec
      simp [sub_ne_zero, hj]
    have hspecR : spectrum ℂ R = {0} := by
      rw [← jointSpectrum_single (fun _ : Fin 1 ↦ R),
        show (fun _ : Fin 1 ↦ R) = polyEvalTuple hcomm (fun _ : Fin 1 ↦ q) from rfl,
        jointSpectrum_polyEvalTuple hcomm (fun _ : Fin 1 ↦ q), Set.image_image]
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨lam₀, hlam₀, ?_⟩, ?_⟩
      · simp only [polyMap_apply, q, map_prod]
        exact Finset.prod_eq_zero ((jointSpectrum_finite T).mem_toFinset.mpr hlam₀) (by simp)
      · rintro z ⟨lam, hlam, rfl⟩
        simp only [polyMap_apply, q, map_prod]
        exact Finset.prod_eq_zero ((jointSpectrum_finite T).mem_toFinset.mpr hlam) (by simp)
    have hψR_not_spec : ψ R_sub ∉ spectrum ℂ R := by
      rw [hspecR, Set.mem_singleton_iff]; exact hψR_ne
    obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hψR_not_spec
    have hu_mem : (u : X →L[ℂ] X) ∈ operatorSubalgebra T := by
      rw [hu]; exact sub_mem ((operatorSubalgebra T).algebraMap_mem _) R_sub.2
    have hinv_mem : (↑u⁻¹ : X →L[ℂ] X) ∈ operatorSubalgebra T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu_mem) (unit_inv_mem_adjoin_singleton u)
    let u_sub : operatorSubalgebra T := ⟨(u : X →L[ℂ] X), hu_mem⟩
    let uinv_sub : operatorSubalgebra T := ⟨(↑u⁻¹ : X →L[ℂ] X), hinv_mem⟩
    have humul : u_sub * uinv_sub = 1 := by ext x; exact DFunLike.congr_fun u.mul_inv x
    have hψu : ψ u_sub = 0 := by
      have heq : u_sub = algebraMap ℂ (operatorSubalgebra T) (ψ R_sub) - R_sub := by
        ext x; exact DFunLike.congr_fun hu x
      rw [heq, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have h10 : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = ψ 1 := (map_one ψ).symm
        _ = ψ (u_sub * uinv_sub) := by rw [humul]
        _ = ψ u_sub * ψ uinv_sub := map_mul ψ _ _
        _ = 0 := by rw [hψu, zero_mul]
    exact one_ne_zero h10

end JointSpectrumFiniteDimensional

/-! ### Section 2.2: Point-group generating tuples, characters, and joint spectral points -/

section PointGroupGeneration

variable {Γ : Type*} [AddCommGroup Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Predicate expressing that $d\tau(\gamma_1), \dots, d\tau(\gamma_n)$ generate $d\tau(\Gamma)$. -/
def IsPointGroupGeneratingTuple (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) : Prop :=
  Subgroup.closure (Set.range fun j ↦ dτ τ (Multiplicative.ofAdd (γs j))) = (dτ τ).range

theorem isPointGroupGeneratingTuple_def (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) :
    IsPointGroupGeneratingTuple τ γs =
      (Subgroup.closure (Set.range fun j ↦ dτ τ (Multiplicative.ofAdd (γs j))) =
        (dτ τ).range) := by rfl

@[simp, grind =]
theorem isPointGroupGeneratingTuple_iff {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} :
    IsPointGroupGeneratingTuple τ γs ↔
      Subgroup.closure (Set.range fun j ↦ dτ τ (Multiplicative.ofAdd (γs j))) = (dτ τ).range :=
  Iff.rfl

theorem exists_isPointGroupGeneratingTuple [AddGroup.FG Γ]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    ∃ (n : ℕ) (γs : Fin n → Γ), IsPointGroupGeneratingTuple τ γs := by
  have hfg : Group.FG (Multiplicative Γ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  obtain ⟨n, S, hcard, hS_cl⟩ := Group.fg_iff'.mp hfg
  let e : S ≃ Fin n := S.equivFinOfCardEq hcard
  let γs : Fin n → Γ := fun j ↦ Multiplicative.toAdd (e.symm j : Multiplicative Γ)
  refine ⟨n, γs, ?_⟩
  rw [isPointGroupGeneratingTuple_iff]
  have hrange : (Set.range fun j ↦ Multiplicative.ofAdd (γs j)) = (S : Set (Multiplicative Γ)) := by
    ext g; constructor
    · rintro ⟨j, rfl⟩; simp [γs]
    · intro hg; exact ⟨e ⟨g, hg⟩, by simp [γs]⟩
  have himg : (Set.range fun j ↦ dτ τ (Multiplicative.ofAdd (γs j))) =
      dτ τ '' (S : Set (Multiplicative Γ)) := by
    rw [← hrange]
    change Set.range (dτ τ ∘ fun j ↦ Multiplicative.ofAdd (γs j)) = _
    rw [Set.range_comp]
  rw [himg, ← MonoidHom.map_closure, hS_cl, ← MonoidHom.range_eq_map]

/-- Canonical tuple-independent set $\Omega_{js}(\tau) \subseteq \widehat{\Gamma}$ of joint spectral
points for $\tau$. -/
def jointSpectralPoints [TopologicalSpace Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    Set (PontryaginDual (Multiplicative Γ)) :=
  {χ | ∃ a : X, a ≠ 0 ∧ ∀ γ : Γ,
    dτ τ (Multiplicative.ofAdd γ) a = star (χ (Multiplicative.ofAdd γ) : ℂ) • a}

theorem jointSpectralPoints_def [TopologicalSpace Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    jointSpectralPoints τ =
      {χ | ∃ a : X, a ≠ 0 ∧ ∀ γ : Γ,
        dτ τ (Multiplicative.ofAdd γ) a = star (χ (Multiplicative.ofAdd γ) : ℂ) • a} := by rfl

@[simp, grind =]
theorem mem_jointSpectralPoints_iff [TopologicalSpace Γ] {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)}
    {χ : PontryaginDual (Multiplicative Γ)} :
    χ ∈ jointSpectralPoints τ ↔
      ∃ a : X, a ≠ 0 ∧ ∀ γ : Γ,
        dτ τ (Multiplicative.ofAdd γ) a = star (χ (Multiplicative.ofAdd γ) : ℂ) • a :=
  Iff.rfl

theorem mem_jointSpectralPoints_iff_smul_eq [TopologicalSpace Γ]
    {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {χ : PontryaginDual (Multiplicative Γ)} :
    χ ∈ jointSpectralPoints τ ↔
      ∃ a : X, a ≠ 0 ∧ ∀ γ : Γ,
        (χ (Multiplicative.ofAdd γ) : ℂ) • dτ τ (Multiplicative.ofAdd γ) a = a := by
  rw [mem_jointSpectralPoints_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ forall_congr' fun γ ↦ ?_
  let z : Circle := χ (Multiplicative.ofAdd γ)
  have hunit : (z : ℂ) * star (z : ℂ) = 1 := by
    have hconj : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
    have hmul : (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    exact hconj ▸ hmul
  constructor
  · intro h; rw [h, smul_smul, hunit, one_smul]
  · intro h
    calc
      dτ τ (Multiplicative.ofAdd γ) a =
          (star (z : ℂ) * (z : ℂ)) • dτ τ (Multiplicative.ofAdd γ) a := by
        rw [mul_comm, hunit, one_smul]
      _ = star (z : ℂ) • ((z : ℂ) • dτ τ (Multiplicative.ofAdd γ) a) := by rw [smul_smul]
      _ = star (z : ℂ) • a := by rw [h]

end PointGroupGeneration

section JointSpectralPoints

variable {Γ : Type*} [AddCommGroup Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

theorem inv_mem_adjoin_singleton_clm (U : X ≃ₗᵢ[ℂ] X) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈
      Algebra.adjoin ℂ ({U.toContinuousLinearEquiv.toContinuousLinearMap} : Set (X →L[ℂ] X)) := by
  let u : (X →L[ℂ] X)ˣ :=
    { val := U.toContinuousLinearEquiv.toContinuousLinearMap
      inv := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      val_inv := by ext x; simp
      inv_val := by ext x; simp }
  exact unit_inv_mem_adjoin_singleton u

theorem dτCLM_mem_operatorSubalgebra {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs) (γ : Γ) :
    dτCLM τ γ ∈ operatorSubalgebra (fun j ↦ dτCLM τ (γs j)) := by
  suffices ∀ U : X ≃ₗᵢ[ℂ] X,
      U ∈ Subgroup.closure (Set.range fun j ↦ dτ τ (Multiplicative.ofAdd (γs j))) →
      U.toContinuousLinearEquiv.toContinuousLinearMap ∈
        operatorSubalgebra (fun j ↦ dτCLM τ (γs j)) by
    refine this (dτ τ (Multiplicative.ofAdd γ)) ?_
    rw [hgen]; exact ⟨Multiplicative.ofAdd γ, rfl⟩
  intro U hU
  induction hU using Subgroup.closure_induction with
  | mem V hV => rcases hV with ⟨j, rfl⟩; exact generator_mem_operatorSubalgebra _ j
  | one => exact one_mem _
  | mul V₁ V₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  | inv V _ hV =>
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hV) (inv_mem_adjoin_singleton_clm V)

private theorem norm_psiOfJointEigenvalue_dτCLM
    {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) (γ : Γ) :
    ‖psiOfJointEigenvalue hμ ⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩‖ = 1 := by
  obtain ⟨a, ha⟩ := hμ
  have hact := op_apply_eq_psi_smul ⟨a, ha⟩ ha
    ⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩
  have hnorm : ‖dτCLM τ γ a‖ =
      ‖psiOfJointEigenvalue ⟨a, ha⟩ ⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩‖ * ‖a‖ := by
    change ‖(⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩ : operatorSubalgebra _).1 a‖ = _
    rw [hact, norm_smul]
  rw [norm_dτCLM_apply] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr ha.1) (hnorm.symm.trans (one_mul ‖a‖).symm)

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The character $\chi_\mu = \psi_\mu \circ d\tau \in \widehat{\Gamma}$ attached to a generating
tuple and joint eigenvalue $\mu$. -/
def jointChar {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) :
    PontryaginDual (Multiplicative Γ) where
  toFun g :=
    ⟨psiOfJointEigenvalue hμ
      ⟨dτCLM τ (Multiplicative.toAdd g),
        dτCLM_mem_operatorSubalgebra hgen (Multiplicative.toAdd g)⟩,
      mem_sphere_zero_iff_norm.mpr
        (norm_psiOfJointEigenvalue_dτCLM hgen hμ (Multiplicative.toAdd g))⟩
  map_one' := by
    ext
    change psiOfJointEigenvalue hμ ⟨dτCLM τ 0, dτCLM_mem_operatorSubalgebra hgen 0⟩ = 1
    have h1 : (⟨dτCLM τ 0, dτCLM_mem_operatorSubalgebra hgen 0⟩ : operatorSubalgebra _) = 1 := by
      ext x; simp
    rw [h1, map_one]
  map_mul' g₁ g₂ := by
    ext
    change psiOfJointEigenvalue hμ
        ⟨dτCLM τ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂), _⟩ =
      psiOfJointEigenvalue hμ ⟨dτCLM τ (Multiplicative.toAdd g₁), _⟩ *
        psiOfJointEigenvalue hμ ⟨dτCLM τ (Multiplicative.toAdd g₂), _⟩
    have hmul : (⟨dτCLM τ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂),
        dτCLM_mem_operatorSubalgebra hgen _⟩ : operatorSubalgebra _) =
      ⟨dτCLM τ (Multiplicative.toAdd g₁), dτCLM_mem_operatorSubalgebra hgen _⟩ *
        ⟨dτCLM τ (Multiplicative.toAdd g₂), dτCLM_mem_operatorSubalgebra hgen _⟩ := by
      ext x; simp [dτCLM_add]
    rw [hmul, map_mul]
  continuous_toFun := continuous_of_discreteTopology

theorem jointChar_def {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) (γ : Γ) :
    (jointChar hgen hμ (Multiplicative.ofAdd γ) : ℂ) =
      psiOfJointEigenvalue hμ ⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩ := by rfl

theorem jointChar_coe_ofAdd_gen {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) (j : Fin n) :
    (jointChar hgen hμ (Multiplicative.ofAdd (γs j)) : ℂ) = μ j := by
  rw [jointChar_def]; exact psiOfJointEigenvalue_apply_gen hμ j

theorem dτ_apply_of_isJointEigenvector {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)))
    {a : X} (ha : IsJointEigenvector (fun j ↦ dτCLM τ (γs j)) μ a) (γ : Γ) :
    dτ τ (Multiplicative.ofAdd γ) a = (jointChar hgen hμ (Multiplicative.ofAdd γ) : ℂ) • a :=
  op_apply_eq_psi_smul hμ ha ⟨dτCLM τ γ, dτCLM_mem_operatorSubalgebra hgen γ⟩

theorem dτCLM_apply_of_isJointEigenvector {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)))
    {a : X} (ha : IsJointEigenvector (fun j ↦ dτCLM τ (γs j)) μ a) (γ : Γ) :
    dτCLM τ γ a = (jointChar hgen hμ (Multiplicative.ofAdd γ) : ℂ) • a :=
  dτ_apply_of_isJointEigenvector hgen hμ ha γ

/-- Conjugate joint spectral character $\bar{\chi}_\mu = \chi_\mu^{-1} \in \widehat{\Gamma}$. -/
def jointSpectralChar {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) :
    PontryaginDual (Multiplicative Γ) :=
  (jointChar hgen hμ)⁻¹

theorem jointSpectralChar_def {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) :
    jointSpectralChar hgen hμ = (jointChar hgen hμ)⁻¹ := by rfl

@[simp, grind =]
theorem jointSpectralChar_apply {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)))
    (g : Multiplicative Γ) : jointSpectralChar hgen hμ g = (jointChar hgen hμ g)⁻¹ := by rfl

theorem jointSpectralChar_coe_apply {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)))
    (g : Multiplicative Γ) :
    (jointSpectralChar hgen hμ g : ℂ) = star (jointChar hgen hμ g : ℂ) := by
  rw [jointSpectralChar_apply, Circle.coe_inv_eq_conj]; rfl

theorem jointSpectralChar_coe_ofAdd_gen {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))) (j : Fin n) :
    (jointSpectralChar hgen hμ (Multiplicative.ofAdd (γs j)) : ℂ) = star (μ j) := by
  rw [jointSpectralChar_coe_apply, jointChar_coe_ofAdd_gen]

theorem jointSpectralChar_smul_dτ_of_isJointEigenvector
    {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)))
    {a : X} (ha : IsJointEigenvector (fun j ↦ dτCLM τ (γs j)) μ a) (γ : Γ) :
    (jointSpectralChar hgen hμ (Multiplicative.ofAdd γ) : ℂ) •
      dτ τ (Multiplicative.ofAdd γ) a = a := by
  rw [dτ_apply_of_isJointEigenvector hgen hμ ha γ, smul_smul, jointSpectralChar_apply,
    ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]

theorem jointSpectralChar_injective {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs) :
    Function.Injective
      (fun μ : jointSpectrum (fun j ↦ dτCLM τ (γs j)) ↦ jointSpectralChar hgen μ.2) := by
  intro μ₁ μ₂ h
  have hinv : jointChar hgen μ₁.2 = jointChar hgen μ₂.2 := inv_injective h
  ext j
  have hj := congrArg (fun χ : PontryaginDual (Multiplicative Γ) ↦
    (χ (Multiplicative.ofAdd (γs j)) : ℂ)) hinv
  simpa [jointChar_coe_ofAdd_gen] using hj

/-- The set $\Omega_{js}(\tau, T) = \{\bar{\chi}_\mu \in \widehat{\Gamma} : \mu \in \sigma(T)\}$. -/
def jointSpectralPointsTuple (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    Set (PontryaginDual (Multiplicative Γ)) :=
  Set.range (fun μ : jointSpectrum (fun j ↦ dτCLM τ (γs j)) ↦ jointSpectralChar hgen μ.2)

theorem jointSpectralPointsTuple_def (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    jointSpectralPointsTuple τ γs hgen =
      Set.range (fun μ : jointSpectrum (fun j ↦ dτCLM τ (γs j)) ↦ jointSpectralChar hgen μ.2) := by
  rfl

@[simp, grind =]
theorem mem_jointSpectralPointsTuple_iff {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} {hgen : IsPointGroupGeneratingTuple τ γs}
    {χ : PontryaginDual (Multiplicative Γ)} :
    χ ∈ jointSpectralPointsTuple τ γs hgen ↔
      ∃ (μ : Fin n → ℂ) (hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j))),
        jointSpectralChar hgen hμ = χ := by simp [jointSpectralPointsTuple]

theorem encard_jointSpectralPointsTuple_eq (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    (jointSpectralPointsTuple τ γs hgen).encard =
      (jointSpectrum (fun j ↦ dτCLM τ (γs j))).encard :=
  Set.encard_congr (Equiv.ofInjective _ (jointSpectralChar_injective hgen)).symm

theorem ncard_jointSpectralPointsTuple_eq (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    (jointSpectralPointsTuple τ γs hgen).ncard =
      (jointSpectrum (fun j ↦ dτCLM τ (γs j))).ncard :=
  Set.ncard_congr' (Equiv.ofInjective _ (jointSpectralChar_injective hgen)).symm

theorem jointSpectralPointsTuple_nonempty [Nontrivial X] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X))
    {n : ℕ} (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    (jointSpectralPointsTuple τ γs hgen).Nonempty := by
  obtain ⟨μ, hμ⟩ := jointSpectrum_nonempty (fun i j ↦ commute_dτCLM τ (γs i) (γs j))
  exact ⟨jointSpectralChar hgen hμ, ⟨⟨μ, hμ⟩, rfl⟩⟩

theorem jointSpectralPointsTuple_finite (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ}
    (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple τ γs) :
    (jointSpectralPointsTuple τ γs hgen).Finite := by
  have : Finite (jointSpectrum (fun j ↦ dτCLM τ (γs j))) :=
    (jointSpectrum_finite (fun j ↦ dτCLM τ (γs j))).to_subtype
  exact Set.finite_range _

theorem jointSpectralPoints_eq_tuple {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs) :
    jointSpectralPoints τ = jointSpectralPointsTuple τ γs hgen := by
  ext χ
  constructor
  · rintro ⟨a, ha_ne, ha_eig⟩
    let μ : Fin n → ℂ := fun j ↦ star (χ (Multiplicative.ofAdd (γs j)) : ℂ)
    have ha_joint : IsJointEigenvector (fun j ↦ dτCLM τ (γs j)) μ a :=
      ⟨ha_ne, fun j ↦ ha_eig (γs j)⟩
    have hμ : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)) := ⟨a, ha_joint⟩
    refine mem_jointSpectralPointsTuple_iff.mpr ⟨μ, hμ, ?_⟩
    ext g
    let γ : Γ := Multiplicative.toAdd g
    have hg : g = Multiplicative.ofAdd γ := (ofAdd_toAdd g).symm
    rw [hg, jointSpectralChar_coe_apply]
    have h1 := dτ_apply_of_isJointEigenvector hgen hμ ha_joint γ
    have h2 := ha_eig γ
    have heq : (jointChar hgen hμ (Multiplicative.ofAdd γ) : ℂ) =
        star (χ (Multiplicative.ofAdd γ) : ℂ) :=
      smul_left_injective ℂ ha_ne (h1.symm.trans h2)
    rw [heq, star_star]
  · rintro ⟨⟨μ, hμ⟩, rfl⟩
    have hμ' : μ ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)) := hμ
    obtain ⟨a, ha⟩ := hμ
    refine ⟨a, ha.1, fun γ ↦ ?_⟩
    rw [jointSpectralChar_coe_apply hgen hμ', star_star]
    exact dτ_apply_of_isJointEigenvector hgen hμ' ha γ

/-- **Tuple-independence of joint spectral points**:
$\Omega_{js}(\tau, T) = \Omega_{js}(\tau, T')$. -/
theorem jointSpectralPointsTuple_eq {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n m : ℕ}
    {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple τ γs)
    {γs' : Fin m → Γ} (hgen' : IsPointGroupGeneratingTuple τ γs') :
    jointSpectralPointsTuple τ γs hgen = jointSpectralPointsTuple τ γs' hgen' :=
  (jointSpectralPoints_eq_tuple hgen).symm.trans (jointSpectralPoints_eq_tuple hgen')

theorem jointSpectralPoints_nonempty [AddGroup.FG Γ] [Nontrivial X]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    (jointSpectralPoints τ).Nonempty := by
  obtain ⟨n, γs, hgen⟩ := exists_isPointGroupGeneratingTuple τ
  rw [jointSpectralPoints_eq_tuple hgen]
  exact jointSpectralPointsTuple_nonempty τ γs hgen

theorem jointSpectralPoints_finite [AddGroup.FG Γ]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) :
    (jointSpectralPoints τ).Finite := by
  obtain ⟨n, γs, hgen⟩ := exists_isPointGroupGeneratingTuple τ
  rw [jointSpectralPoints_eq_tuple hgen]
  exact jointSpectralPointsTuple_finite τ γs hgen

end JointSpectralPoints

/-! ### Orthonormal joint eigenbasis of commuting unitaries -/

section OrthonormalJointEigenbasis

private theorem exists_orthonormalBasis_of_finrank_eq :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      {n : ℕ} (V : Fin n → (E ≃ₗᵢ[ℂ] E)),
      (∀ i j, Commute (V i) (V j)) → Module.finrank ℂ E = d →
      ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
        (μ : Fin (Module.finrank ℂ E) → Fin n → ℂ),
        ∀ k, IsJointEigenvector
          (fun j ↦ (V j).toContinuousLinearEquiv.toContinuousLinearMap) (μ k) (b k)
  | 0, E, _, _, _, _, _, _, hd =>
    ⟨stdOrthonormalBasis ℂ E, fun _ _ ↦ 0,
      fun k ↦ False.elim (Nat.not_lt_zero k.1 (hd ▸ k.2))⟩
  | d + 1, F, _, _, _, n, V, hcommV, hd => by
    have : Nontrivial F := Module.finrank_pos_iff.mp (by rw [hd]; exact Nat.succ_pos d)
    let TV : Fin n → (F →L[ℂ] F) := fun j ↦ (V j).toContinuousLinearEquiv.toContinuousLinearMap
    have hcommTV : ∀ i j, Commute (TV i) (TV j) := fun i j ↦ by
      ext x; exact DFunLike.congr_fun (hcommV i j).eq x
    obtain ⟨μ₀, v, hv_ne, hv_eig⟩ := jointSpectrum_nonempty hcommTV
    have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    let e₀ : F := ((‖v‖ : ℂ)⁻¹) • v
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hv_norm_ne]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he₀_norm
      exact zero_ne_one he₀_norm
    have he₀_eig : ∀ j : Fin n, V j e₀ = μ₀ j • e₀ := fun j ↦ by
      change TV j (((‖v‖ : ℂ)⁻¹) • v) = μ₀ j • (((‖v‖ : ℂ)⁻¹) • v)
      rw [map_smul, hv_eig j, smul_comm]
    have hμ₀_ne : ∀ j : Fin n, μ₀ j ≠ 0 := by
      intro j hj0
      have h1 : ‖V j e₀‖ = ‖μ₀ j • e₀‖ := congrArg norm (he₀_eig j)
      rw [LinearIsometryEquiv.norm_map, he₀_norm, hj0, zero_smul, norm_zero] at h1
      exact one_ne_zero h1
    have he₀_symm_eig : ∀ j : Fin n, (V j).symm e₀ = (μ₀ j)⁻¹ • e₀ := fun j ↦ by
      apply (V j).injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, he₀_eig j, smul_smul,
        inv_mul_cancel₀ (hμ₀_ne j), one_smul]
    let S₀ : Submodule ℂ F := ℂ ∙ e₀
    let W : Submodule ℂ F := S₀ᗮ
    have hW_fwd : ∀ (j : Fin n) {x : F}, x ∈ W → V j x ∈ W := by
      intro j x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      calc
        ⟪e₀, V j x⟫_ℂ = ⟪(V j).symm e₀, (V j).symm (V j x)⟫_ℂ :=
          ((V j).symm.inner_map_map e₀ (V j x)).symm
        _ = ⟪(μ₀ j)⁻¹ • e₀, x⟫_ℂ := by rw [he₀_symm_eig j, LinearIsometryEquiv.symm_apply_apply]
        _ = 0 := by rw [inner_smul_left, hx, mul_zero]
    have hW_bwd : ∀ (j : Fin n) {x : F}, x ∈ W → (V j).symm x ∈ W := by
      intro j x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      calc
        ⟪e₀, (V j).symm x⟫_ℂ = ⟪V j e₀, V j ((V j).symm x)⟫_ℂ :=
          ((V j).inner_map_map e₀ ((V j).symm x)).symm
        _ = ⟪μ₀ j • e₀, x⟫_ℂ := by rw [he₀_eig j, LinearIsometryEquiv.apply_symm_apply]
        _ = 0 := by rw [inner_smul_left, hx, mul_zero]
    let VW : Fin n → (W ≃ₗᵢ[ℂ] W) := fun j ↦
      { toFun := fun x ↦ ⟨V j x.1, hW_fwd j x.2⟩
        invFun := fun x ↦ ⟨(V j).symm x.1, hW_bwd j x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (V j) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (V j) c x.1)
        left_inv := fun x ↦ Subtype.ext ((V j).symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext ((V j).apply_symm_apply x.1)
        norm_map' := fun x ↦ (V j).norm_map x.1 }
    have hcommVW : ∀ i j, Commute (VW i) (VW j) := fun i j ↦ by
      ext x; exact DFunLike.congr_fun (hcommV i j).eq x.1
    have hdW : Module.finrank ℂ W = d := by
      have hsum : Module.finrank ℂ S₀ + Module.finrank ℂ W = Module.finrank ℂ F :=
        S₀.finrank_add_finrank_orthogonal
      have hS₀ : Module.finrank ℂ S₀ = 1 := finrank_span_singleton he₀_ne
      omega
    obtain ⟨bW₀, μW₀, hbW₀⟩ := exists_orthonormalBasis_of_finrank_eq d VW hcommVW hdW
    let bW : OrthonormalBasis (Fin d) ℂ W := bW₀.reindex (finCongr hdW)
    let μW : Fin d → Fin n → ℂ := fun i ↦ μW₀ ((finCongr hdW).symm i)
    have hbW_eig : ∀ (i : Fin d) (j : Fin n), V j (bW i : F) = μW i j • (bW i : F) := fun i j ↦ by
      have hij := congrArg Subtype.val ((hbW₀ ((finCongr hdW).symm i)).2 j)
      change V j (bW₀ ((finCongr hdW).symm i) : F) =
        μW₀ ((finCongr hdW).symm i) j • (bW₀ ((finCongr hdW).symm i) : F) at hij
      simpa [bW, μW, OrthonormalBasis.reindex_apply, Equiv.symm_symm] using hij
    have hbW_ne : ∀ i : Fin d, (bW i : F) ≠ 0 := fun i h0 ↦
      (hbW₀ ((finCongr hdW).symm i)).1 (Subtype.ext (by simpa [bW] using h0))
    let vec : Fin (d + 1) → F := Fin.cons e₀ (fun i ↦ (bW i : F))
    let μ_all : Fin (d + 1) → Fin n → ℂ := Fin.cons μ₀ μW
    have hon : Orthonormal ℂ vec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [vec, inner_self_eq_norm_sq_to_K, he₀_norm]
        · have hj_orth : ⟪e₀, (bW j' : F)⟫_ℂ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW j').2
          simp [vec, hj_orth, (Fin.succ_ne_zero j').symm]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · have hi_orth : ⟪e₀, (bW i' : F)⟫_ℂ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i').2
          have hsymm : ⟪(bW i' : F), e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hi_orth, map_zero]
          simp [vec, hsymm, Fin.succ_ne_zero i']
        · have hsub : ⟪(bW i' : F), (bW j' : F)⟫_ℂ = ⟪bW i', bW j'⟫_ℂ := rfl
          simp [vec, hsub, bW.inner_eq_ite]
    let bas : Module.Basis (Fin (d + 1)) ℂ F :=
      basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp [hd])
    have hbas_coe : (bas : Fin (d + 1) → F) = vec := by simp [bas]
    let obas : OrthonormalBasis (Fin (d + 1)) ℂ F := bas.toOrthonormalBasis (hbas_coe ▸ hon)
    let obasF : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F := obas.reindex (finCongr hd.symm)
    let μF : Fin (Module.finrank ℂ F) → Fin n → ℂ := fun k ↦ μ_all (finCongr hd k)
    refine ⟨obasF, μF, fun k ↦ ?_⟩
    have hobasF_k : obasF k = vec (finCongr hd k) := by simp [obasF, obas, hbas_coe]
    rw [hobasF_k]
    dsimp only [μF]
    generalize finCongr hd k = m
    exact Fin.cases ⟨he₀_ne, he₀_eig⟩ (fun i ↦ ⟨hbW_ne i, hbW_eig i⟩) m

theorem exists_orthonormalBasis_isJointEigenvector_of_commute
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (U : Fin n → (E ≃ₗᵢ[ℂ] E)) (hcomm : ∀ i j, Commute (U i) (U j)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (μ : Fin (Module.finrank ℂ E) → Fin n → ℂ),
      ∀ k, IsJointEigenvector
        (fun j ↦ (U j).toContinuousLinearEquiv.toContinuousLinearMap) (μ k) (b k) :=
  exists_orthonormalBasis_of_finrank_eq (Module.finrank ℂ E) U hcomm rfl

/-- **Orthonormal joint eigenbasis for the point-group generators.** -/
theorem exists_orthonormalBasis_dτCLM_isJointEigenvector
    {Γ : Type*} [AddCommGroup Γ]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ} (γs : Fin n → Γ) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ X)) ℂ X)
      (μ : Fin (Module.finrank ℂ X) → Fin n → ℂ),
      ∀ k, IsJointEigenvector (fun j ↦ dτCLM τ (γs j)) (μ k) (b k) :=
  exists_orthonormalBasis_isJointEigenvector_of_commute
    (fun j ↦ dτ τ (Multiplicative.ofAdd (γs j)))
    (fun _ _ ↦ commute_dτ τ _ _)

/-- **Orthonormal eigenbasis of joint spectral vectors.** -/
theorem exists_orthonormalBasis_jointSpectralPoints
    {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)} {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple τ γs) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ X)) ℂ X)
      (χ : Fin (Module.finrank ℂ X) → PontryaginDual (Multiplicative Γ)),
      (∀ k, χ k ∈ jointSpectralPoints τ) ∧
        ∀ k (γ : Γ), dτ τ (Multiplicative.ofAdd γ) (b k) =
          star (χ k (Multiplicative.ofAdd γ) : ℂ) • b k := by
  obtain ⟨b, μ, hb⟩ := exists_orthonormalBasis_dτCLM_isJointEigenvector τ γs
  have hμ : ∀ k, μ k ∈ jointSpectrum (fun j ↦ dτCLM τ (γs j)) := fun k ↦ ⟨b k, hb k⟩
  let χ : Fin (Module.finrank ℂ X) → PontryaginDual (Multiplicative Γ) :=
    fun k ↦ jointSpectralChar hgen (hμ k)
  refine ⟨b, χ, ?_, ?_⟩
  · intro k
    rw [jointSpectralPoints_eq_tuple hgen]
    exact ⟨⟨μ k, hμ k⟩, rfl⟩
  · intro k γ
    dsimp only [χ]
    rw [jointSpectralChar_coe_apply hgen (hμ k), star_star]
    exact dτ_apply_of_isJointEigenvector hgen (hμ k) (hb k) γ

end OrthonormalJointEigenbasis

end Papers.arxiv_2503_22457
