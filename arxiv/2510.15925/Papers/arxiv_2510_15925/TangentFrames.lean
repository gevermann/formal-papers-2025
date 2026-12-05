module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.AlgebraManifolds
public import Papers.arxiv_2510_15925.PartialDerivatives
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TauCeti.Geometry.Manifold.VectorField.Derivation

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tangent Spaces, Reference Frames, Lie Derivative, and Commutators (Chapter 5, §§5.2–5.4)

Formalization of Chapter 5, Sections 5.2–5.4 of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`):

* §5.2 Tangent Space & Non-Commutative Leibniz Obstruction: coordinate basis vectors
  (`coordBasisVec`, `coordBasis_repr`, `coordBasis_unique`), the smooth derivation equivalence on a
  `DiffAlgebraManifold` (`tangentSpaceDerivationEquiv`), left-right Leibniz expansion
  (`partialFDeriv_leftRightMul_alg_mul`), and a `2 × 2` matrix witness
  (`noncomm_leibniz_obstruction`) showing why derivations fail to stay closed under non-commutative
  algebra scaling.
* §5.2 Reference Frames & Repaired Anholonomity Theorem (Erratum 6 repair): `C¹` reference frames
  (`ReferenceFrame`), coordinate frames (`IsCoordinateFrame`), the frame anholonomity tensor
  (`anholonomity`, `anholonomityComp`), and the repaired dual-coframe anholonomity
  (`coframeAnholonomity`). Proves `coframeAnholonomity_eq_lieBracket`, necessity
  (`coframeAnholonomity_eq_zero_of_isCoordinateFrame`), and Poincaré + IFT sufficiency
  (`isCoordinateFrame_of_coframeAnholonomity_zero`, `isCoordinateFrame_of_lieBracket_zero`).
* §5.3 Vector Fields & Lie Derivative: infinitesimal shift (`infinitesimalShift`,
  `hasFDerivAt_infinitesimalShift`), directional limit to `VectorField.lieBracket`
  (`lieDerivative_tendsto`), and coordinate partial-derivative expansion (`lieBracket_apply_coord`).
* §5.4 Commutator of Vector Fields: `derivOpCommutator_eq_lieBracket`, Kleyn's left-multiplied
  differential operator `mulVecOp`, commutator identity (`mulVecOp_commutator_eq`), reduction when
  components commute (`mulVecOp_commutator_of_commute`), and a `2 × 2` matrix witness with nonzero
  second-order obstruction (`mulVecOp_commutator_noncomm_example`).
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Function Metric Set ContinuousLinearMap
open scoped Topology ContDiff Manifold

/-! ### Section 5.2.1: Coordinate Basis and Smooth Derivation Equivalence -/

section TangentSpace

/-- Coordinate basis vector `∂/∂xⁱ` on `Fin n → B` (`Kleyn §5.2, tangent space`). -/
def coordBasisVec (B : Type*) [Zero B] [One B] (n : ℕ) (i : Fin n) :
    Fin n → B :=
  Pi.single i 1

theorem coordBasisVec_def (B : Type*) [Zero B] [One B] (n : ℕ) (i : Fin n) :
    coordBasisVec B n i = Pi.single i 1 := rfl

@[simp, grind =]
theorem coordBasisVec_apply (B : Type*) [Zero B] [One B] (n : ℕ) (i j : Fin n) :
    coordBasisVec B n i j = if j = i then 1 else 0 := by
  simp [coordBasisVec, Pi.single_apply]

/-- Decomposition of any tangent vector `v : Fin n → B` in the coordinate basis, both via
`sandwichOpCLM` (`vⁱ ⊗ 1`) and via left `B`-module scalar multiplication. -/
theorem coordBasis_repr {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ} (v : Fin n → B) :
    (v = ∑ i : Fin n, (fun j ↦ sandwichOpCLM ℝ B (v i) 1 (coordBasisVec B n i j))) ∧
      (v = ∑ i : Fin n, v i • coordBasisVec B n i) := by
  constructor
  · ext j
    simp only [Finset.sum_apply, sandwichOpCLM_apply, coordBasisVec_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordBasisVec_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinate coefficients of a vector in `coordBasisVec` are unique. -/
theorem coordBasis_coeffs_eq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ}
    {c v : Fin n → B} (h : (∑ i : Fin n, c i • coordBasisVec B n i) = v) : c = v :=
  ((coordBasis_repr c).2.trans h)

/-- Uniqueness of coordinate expansions in the coordinate basis `coordBasisVec`. -/
theorem coordBasis_unique {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ}
    {c d : Fin n → B}
    (h : (∑ i : Fin n, c i • coordBasisVec B n i) = ∑ i : Fin n, d i • coordBasisVec B n i) :
    c = d :=
  (coordBasis_repr c).2.trans (h.trans (coordBasis_repr d).2.symm)

section DerivationEquiv

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Smooth derivation equivalence on a `C^∞` differential `B`-manifold
(`Kleyn §5.2, how to define tangent space`): derivations of `C^∞(M, ℝ)` correspond
`C^∞(M, ℝ)`-linearly to smooth vector fields via `TauCeti.derivationEquivSmoothVectorField`. -/
noncomputable def tangentSpaceDerivationEquiv (dm : DiffAlgebraManifold B n ∞ M) :
    let _ := dm.toChartedSpace
    let _ := dm.isManifold
    Derivation ℝ C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯ C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯ ≃ₗ[
      C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯]
      Cₛ^∞⟮𝓘(ℝ, Fin n → B); Fin n → B,
        (TangentSpace 𝓘(ℝ, Fin n → B) : M → Type _)⟯ :=
  let _ := dm.toChartedSpace
  let _ := dm.isManifold
  TauCeti.derivationEquivSmoothVectorField

/-- A derivation differentiates every smooth function along its image vector field under
`tangentSpaceDerivationEquiv`. -/
theorem tangentSpaceDerivationEquiv_apply (dm : DiffAlgebraManifold B n ∞ M) :
    let _ := dm.toChartedSpace
    let _ := dm.isManifold
    ∀ (δ : Derivation ℝ C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯ C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯)
      (f : C^∞⟮𝓘(ℝ, Fin n → B), M; ℝ⟯) (x : M),
      mvfderiv 𝓘(ℝ, Fin n → B) f x (tangentSpaceDerivationEquiv dm δ x) = δ f x := by
  intro _ _ δ f x
  change mvfderiv 𝓘(ℝ, Fin n → B) f x (TauCeti.derivationEquivSmoothVectorField δ x) = δ f x
  rw [Derivation.derivationEquivSmoothVectorField_apply_apply, Derivation.mvfderiv_vectorField]

end DerivationEquiv

/-- Left-right scaling of the partial derivative of a product in a non-commutative Banach algebra
(`Kleyn §5.2, diff a ox b not`). -/
theorem partialFDeriv_leftRightMul_alg_mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {n : ℕ} {f g : (Fin n → B) → B} {x : Fin n → B}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin n) (u a b : B) :
    a * partialFDeriv ℝ (fun y ↦ f y * g y) x i u * b =
      a * (f x * partialFDeriv ℝ g x i u) * b + a * (partialFDeriv ℝ f x i u * g x) * b := by
  have hfs : DifferentiableAt ℝ (fun yj ↦ f (Function.update x i yj)) (x i) :=
    (hasFDerivAt_partialFDeriv hf.hasFDerivAt i).differentiableAt
  have hgs : DifferentiableAt ℝ (fun yj ↦ g (Function.update x i yj)) (x i) :=
    (hasFDerivAt_partialFDeriv hg.hasFDerivAt i).differentiableAt
  have hprod : partialFDeriv ℝ (fun y ↦ f y * g y) x i u =
      f x * partialFDeriv ℝ g x i u + partialFDeriv ℝ f x i u * g x := by
    rw [partialFDeriv_def]
    simpa [partialFDeriv_def] using fderiv_alg_mul_apply hfs hgs u
  rw [hprod, mul_add, add_mul]

/-- Concrete `2 × 2` matrix witness (`Kleyn §5.2, vector and differentiation`, `diff a ox b not 1`)
showing that `a * (f' * g + f * g') ≠ a * f' * g + f * a * g'` in general. -/
theorem noncomm_leibniz_obstruction :
    ∃ a f g f' g' : Matrix (Fin 2) (Fin 2) ℝ,
      a * (f' * g + f * g') ≠ a * f' * g + f * a * g' := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], 1, 0, !![0, 0; 1, 0], fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end TangentSpace

/-! ### Section 5.2.2: Reference Frames and Repaired Anholonomity Theorem -/

section ReferenceFrames

/-- A `C¹` reference frame on an open coordinate domain `U ⊆ Fin n → B`
(`Kleyn §5.2, reference frame of manifold`). -/
structure ReferenceFrame (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (U : Set (Fin n → B)) where
  /-- Open domain of definition of the reference frame. -/
  open_domain : IsOpen U
  /-- Pointwise continuous linear equivalence identifying coordinate tangents with frame vectors. -/
  frame : (Fin n → B) → ((Fin n → B) ≃L[ℝ] (Fin n → B))
  /-- `C¹` regularity of the frame map on `U`. -/
  contDiffOn_frame : ContDiffOn ℝ 1 (fun x ↦ (frame x : (Fin n → B) →L[ℝ] (Fin n → B))) U
  /-- `C¹` regularity of the inverse coframe map on `U`. -/
  contDiffOn_coframe : ContDiffOn ℝ 1 (fun x ↦ ((frame x).symm : (Fin n → B) →L[ℝ] (Fin n → B))) U

namespace ReferenceFrame

section Basic

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {U : Set (Fin n → B)}
  (F : ReferenceFrame B n U)

/-- Matrix entry `e^i_k(x) : B →L[ℝ] B` of the reference frame `F` at `x`. -/
noncomputable def entry (x : Fin n → B) (i k : Fin n) : B →L[ℝ] B :=
  piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (F.frame x : (Fin n → B) →L[ℝ] (Fin n → B)) i k

theorem entry_def (x : Fin n → B) (i k : Fin n) :
    F.entry x i k =
      piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (F.frame x : (Fin n → B) →L[ℝ] (Fin n → B)) i k := rfl

@[simp, grind =]
theorem entry_apply (x : Fin n → B) (i k : Fin n) (hk : B) :
    F.entry x i k hk = F.frame x (Pi.single k hk) i := rfl

/-- Matrix entry `(e⁻¹)^i_k(x) : B →L[ℝ] B` of the dual coframe `F.frame.symm` at `x`. -/
noncomputable def coframeEntry (x : Fin n → B) (i k : Fin n) : B →L[ℝ] B :=
  piCLMEquivMatrix ℝ (Fin n) (Fin n) B B ((F.frame x).symm : (Fin n → B) →L[ℝ] (Fin n → B)) i k

theorem coframeEntry_def (x : Fin n → B) (i k : Fin n) :
    F.coframeEntry x i k =
      piCLMEquivMatrix ℝ (Fin n) (Fin n) B B
        ((F.frame x).symm : (Fin n → B) →L[ℝ] (Fin n → B)) i k := rfl

@[simp, grind =]
theorem coframeEntry_apply (x : Fin n → B) (i k : Fin n) (hk : B) :
    F.coframeEntry x i k hk = (F.frame x).symm (Pi.single k hk) i := rfl

theorem frame_apply_eq_sum_entry (x : Fin n → B) (v : Fin n → B) (i : Fin n) :
    F.frame x v i = ∑ k : Fin n, F.entry x i k (v k) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [Finset.sum_apply, entry_apply]

theorem coframe_apply_eq_sum_coframeEntry (x : Fin n → B) (v : Fin n → B) (i : Fin n) :
    (F.frame x).symm v i = ∑ k : Fin n, F.coframeEntry x i k (v k) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [Finset.sum_apply, coframeEntry_apply]

theorem differentiableAt_frame {x : Fin n → B} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x :=
  (F.contDiffOn_frame.contDiffAt (F.open_domain.mem_nhds hx)).differentiableAt one_ne_zero

theorem differentiableAt_coframe {x : Fin n → B} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x :=
  (F.contDiffOn_coframe.contDiffAt (F.open_domain.mem_nhds hx)).differentiableAt one_ne_zero

/-- Frame anholonomity tensor (`Kleyn §5.2, anholonomity object`):
`F.anholonomity x u v = D(F.frame)(x)(v)(u) - D(F.frame)(x)(u)(v)`. -/
noncomputable def anholonomity (x u v : Fin n → B) : Fin n → B :=
  fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x v u -
    fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x u v

theorem anholonomity_def (x u v : Fin n → B) :
    F.anholonomity x u v =
      fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x v u -
        fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x u v := rfl

/-- Componentwise anholonomity object `ωⁱ_{kl}(hl, hk) = ∂eⁱ_k/∂xˡ(hl)(hk) - ∂eⁱ_l/∂xᵏ(hk)(hl)`
(`Kleyn §5.2, anholonomity object`). -/
noncomputable def anholonomityComp (x : Fin n → B) (i k l : Fin n) (hl hk : B) : B :=
  partialFDeriv ℝ (fun z ↦ F.entry z i k) x l hl hk -
    partialFDeriv ℝ (fun z ↦ F.entry z i l) x k hk hl

theorem anholonomityComp_def (x : Fin n → B) (i k l : Fin n) (hl hk : B) :
    F.anholonomityComp x i k l hl hk =
      partialFDeriv ℝ (fun z ↦ F.entry z i k) x l hl hk -
        partialFDeriv ℝ (fun z ↦ F.entry z i l) x k hk hl := rfl

private noncomputable def entryEvalCLM (i k : Fin n) :
    ((Fin n → B) →L[ℝ] (Fin n → B)) →L[ℝ] (B →L[ℝ] B) :=
  (compL ℝ B (Fin n → B) B (proj i)).comp
    ((compL ℝ B (Fin n → B) (Fin n → B)).flip (single ℝ (fun _ ↦ B) k))

private theorem partialFDeriv_entry_eq {x : Fin n → B} (hx : x ∈ U) (i k l : Fin n) (hl hk : B) :
    partialFDeriv ℝ (fun z ↦ F.entry z i k) x l hl hk =
      (fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x
        (Pi.single l hl) (Pi.single k hk)) i := by
  have hd_entry : DifferentiableAt ℝ (fun z ↦ F.entry z i k) x := by
    have heq : (fun z ↦ F.entry z i k) =
        fun z ↦ entryEvalCLM (B := B) i k (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B)) := by
      ext z v; rfl
    rw [heq]
    exact (entryEvalCLM (B := B) i k).differentiableAt.comp x (F.differentiableAt_frame hx)
  rw [partialFDeriv_eq_fderiv_comp_single hd_entry l, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ← (fderiv_clm_apply hd_entry hk).2 (Pi.single l hl)]
  let L : ((Fin n → B) →L[ℝ] (Fin n → B)) →L[ℝ] B :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ B) i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → B) (Pi.single k hk))
  have hL : (fun z ↦ F.entry z i k hk) =
      L ∘ fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B)) := rfl
  rw [hL, (L.hasFDerivAt.comp x (F.differentiableAt_frame hx).hasFDerivAt).fderiv]
  rfl

theorem anholonomity_single_eq {x : Fin n → B} (hx : x ∈ U) (i k l : Fin n) (hl hk : B) :
    F.anholonomity x (Pi.single k hk) (Pi.single l hl) i = F.anholonomityComp x i k l hl hk := by
  rw [anholonomity, anholonomityComp, partialFDeriv_entry_eq F hx i k l hl hk,
    partialFDeriv_entry_eq F hx i l k hk hl]
  rfl

theorem anholonomity_eq_sum_comp {x : Fin n → B} (hx : x ∈ U) (u v : Fin n → B) (i : Fin n) :
    F.anholonomity x u v i = ∑ k : Fin n, ∑ l : Fin n, F.anholonomityComp x i k l (v l) (u k) := by
  let T : (Fin n → B) →L[ℝ] ((Fin n → B) →L[ℝ] (Fin n → B)) :=
    fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x
  have h1 : T v u i = ∑ l : Fin n, ∑ k : Fin n, T (Pi.single l (v l)) (Pi.single k (u k)) i := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    simp only [sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    simp only [Finset.sum_apply]
  have h2 : T u v i = ∑ k : Fin n, ∑ l : Fin n, T (Pi.single k (u k)) (Pi.single l (v l)) i := by
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    simp only [sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    simp only [Finset.sum_apply]
  change T v u i - T u v i = _
  rw [h1, h2, Finset.sum_comm (f := fun l k ↦ T (Pi.single l (v l)) (Pi.single k (u k)) i)]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← F.anholonomity_single_eq hx i k l (v l) (u k)]
  rfl

/-- Dual-coframe anholonomity tensor (repaired Erratum 6 object):
`F.coframeAnholonomity x u v = D(F.frame⁻¹)(x)(u)(v) - D(F.frame⁻¹)(x)(v)(u)`. -/
noncomputable def coframeAnholonomity (x u v : Fin n → B) : Fin n → B :=
  fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x u v -
    fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x v u

theorem coframeAnholonomity_def (x u v : Fin n → B) :
    F.coframeAnholonomity x u v =
      fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x u v -
        fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x v u := rfl

private theorem fderiv_coframe_frame_apply {x : Fin n → B} (hx : x ∈ U) (a w : Fin n → B) :
    fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x w (F.frame x a) =
      -((F.frame x).symm
        (fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x w a)) := by
  have hΨ := F.differentiableAt_coframe hx
  have hΦ := F.differentiableAt_frame hx
  have hv : DifferentiableAt ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B)) a) x :=
    (ContinuousLinearMap.apply ℝ (Fin n → B) a).differentiableAt.comp x hΦ
  have hbil := fderiv_bilinear_comp_apply
    (ContinuousLinearMap.id ℝ ((Fin n → B) →L[ℝ] (Fin n → B))) hΨ hv w
  have hconst : (fun z ↦ (F.frame z).symm (F.frame z a)) = fun _ ↦ a := by
    ext z i; simp
  have h0 : fderiv ℝ (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))
      ((F.frame z : (Fin n → B) →L[ℝ] (Fin n → B)) a)) x w = 0 := by
    change fderiv ℝ (fun z ↦ (F.frame z).symm (F.frame z a)) x w = 0
    rw [hconst]
    simp
  simp only [ContinuousLinearMap.id_apply] at hbil
  rw [h0] at hbil
  have hfa : fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B)) a) x w =
      fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x w a :=
    (fderiv_clm_apply hΦ a).2 w
  rw [hfa] at hbil
  exact eq_neg_of_add_eq_zero_right hbil.symm

/-- Cartan-type identity relating `coframeAnholonomity` to the Lie bracket of frame vector
fields:
`F.coframeAnholonomity x (F.frame x a) (F.frame x b) =`
`-(F.frame x).symm [F.frame · a, F.frame · b](x)`. -/
theorem coframeAnholonomity_eq_lieBracket {x : Fin n → B} (hx : x ∈ U) (a b : Fin n → B) :
    F.coframeAnholonomity x (F.frame x a) (F.frame x b) =
      -((F.frame x).symm
        (VectorField.lieBracket ℝ (fun z ↦ F.frame z a) (fun z ↦ F.frame z b) x)) := by
  have hΦ := F.differentiableAt_frame hx
  rw [coframeAnholonomity_def, fderiv_coframe_frame_apply F hx b (F.frame x a),
    fderiv_coframe_frame_apply F hx a (F.frame x b)]
  rw [VectorField.lieBracket_eq]
  have hfa : fderiv ℝ (fun z ↦ F.frame z a) x (F.frame x b) =
      fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x (F.frame x b) a :=
    (fderiv_clm_apply hΦ a).2 (F.frame x b)
  have hfb : fderiv ℝ (fun z ↦ F.frame z b) x (F.frame x a) =
      fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x (F.frame x a) b :=
    (fderiv_clm_apply hΦ b).2 (F.frame x a)
  change -((F.frame x).symm
      (fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x (F.frame x a) b)) -
    -((F.frame x).symm
      (fderiv ℝ (fun z ↦ (F.frame z : (Fin n → B) →L[ℝ] (Fin n → B))) x (F.frame x b) a)) =
    -((F.frame x).symm
      (fderiv ℝ (fun z ↦ F.frame z b) x (F.frame x a) -
        fderiv ℝ (fun z ↦ F.frame z a) x (F.frame x b)))
  rw [hfa, hfb, map_sub]
  abel

end Basic

end ReferenceFrame

/-- A reference frame `F` on `U` is a coordinate frame on `V ⊆ U` if there exists a `C²` map
`y : (Fin n → B) → (Fin n → B)` with `fderiv ℝ y x = (F.frame x).symm` for all `x ∈ V`
(`Kleyn §5.2, coordinate reference frame of manifold`). -/
def IsCoordinateFrame {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    {U : Set (Fin n → B)} (F : ReferenceFrame B n U)
    (V : Set (Fin n → B)) (y : (Fin n → B) → (Fin n → B)) : Prop :=
  IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 2 y V ∧
    ∀ x ∈ V, fderiv ℝ y x = ((F.frame x).symm : (Fin n → B) →L[ℝ] (Fin n → B))

theorem isCoordinateFrame_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    {U : Set (Fin n → B)} (F : ReferenceFrame B n U)
    (V : Set (Fin n → B)) (y : (Fin n → B) → (Fin n → B)) :
    IsCoordinateFrame F V y ↔
      IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 2 y V ∧
        ∀ x ∈ V, fderiv ℝ y x = ((F.frame x).symm : (Fin n → B) →L[ℝ] (Fin n → B)) := Iff.rfl

/-- Necessity direction of the repaired integrability theorem: any coordinate frame has
vanishing dual-coframe anholonomity `coframeAnholonomity` on `V`. -/
theorem coframeAnholonomity_eq_zero_of_isCoordinateFrame {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {U V : Set (Fin n → B)}
    {F : ReferenceFrame B n U} {y : (Fin n → B) → (Fin n → B)}
    (hy : IsCoordinateFrame F V y) {x : Fin n → B} (hx : x ∈ V) (u v : Fin n → B) :
    F.coframeAnholonomity x u v = 0 := by
  rcases hy with ⟨hV_open, _, hy_c2, hy_fd⟩
  have hev : (fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))) =ᶠ[𝓝 x]
      fderiv ℝ y :=
    eventuallyEq_of_mem (hV_open.mem_nhds hx) fun z hz ↦ (hy_fd z hz).symm
  have hcx : ContDiffAt ℝ 2 y x := hy_c2.contDiffAt (hV_open.mem_nhds hx)
  have hsymm := (hcx.isSymmSndFDerivAt (by simp)).eq u v
  rw [ReferenceFrame.coframeAnholonomity_def, hev.fderiv_eq, hsymm, sub_self]

private theorem exists_isCoordinateFrame_of_coframeAnholonomity_zero {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {n : ℕ}
    {U V : Set (Fin n → B)} (F : ReferenceFrame B n U)
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V) (hVU : V ⊆ U)
    (hclosed : ∀ x ∈ V, ∀ u v, F.coframeAnholonomity x u v = 0) :
    ∃ y : (Fin n → B) → (Fin n → B), IsCoordinateFrame F V y := by
  let coframe : (Fin n → B) → ((Fin n → B) →L[ℝ] (Fin n → B)) :=
    fun z ↦ ((F.frame z).symm : (Fin n → B) →L[ℝ] (Fin n → B))
  have hco_diff : DifferentiableOn ℝ coframe V :=
    (F.contDiffOn_coframe.mono hVU).differentiableOn one_ne_zero
  have hco_symm : ∀ a ∈ V, ∀ u v, fderiv ℝ coframe a u v = fderiv ℝ coframe a v u :=
    fun a ha u v ↦ sub_eq_zero.mp (hclosed a ha u v)
  obtain ⟨y, hy⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    hV_conv hV_open hco_diff hco_symm
  have hy_fd : ∀ x ∈ V, fderiv ℝ y x = coframe x := fun x hx ↦ (hy x hx).fderiv
  have hy_diffOn : DifferentiableOn ℝ y V :=
    fun x hx ↦ (hy x hx).differentiableAt.differentiableWithinAt
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ y) V :=
    (F.contDiffOn_coframe.mono hVU).congr hy_fd
  have hy_c2 : ContDiffOn ℝ 2 y V :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hV_open).2 ⟨hy_diffOn, by simp, hfderiv_c1⟩
  exact ⟨y, hV_open, hVU, hy_c2, hy_fd⟩

/-- Repaired Erratum 6 sufficiency theorem (Poincaré lemma + inverse function theorem): on an open
convex subset `V ⊆ U` of a Banach space `Fin n → B`, if `F.coframeAnholonomity` vanishes on `V`,
then `F` is a `C²` coordinate frame on `V` realizing an `IsAlgebraDiffeomorphism 2` around `x₀`. -/
theorem isCoordinateFrame_of_coframeAnholonomity_zero {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {n : ℕ}
    {U V : Set (Fin n → B)} (F : ReferenceFrame B n U) {x₀ : Fin n → B}
    (hx₀ : x₀ ∈ V) (hV_open : IsOpen V) (hV_conv : Convex ℝ V) (hVU : V ⊆ U)
    (hclosed : ∀ x ∈ V, ∀ u v, F.coframeAnholonomity x u v = 0) :
    ∃ y : (Fin n → B) → (Fin n → B), IsCoordinateFrame F V y ∧
      ∃ (W' W : Set (Fin n → B)) (inv : (Fin n → B) → (Fin n → B)),
        x₀ ∈ W' ∧ W' ⊆ V ∧ IsAlgebraDiffeomorphism 2 W' W y inv := by
  obtain ⟨y, hy_coord⟩ :=
    exists_isCoordinateFrame_of_coframeAnholonomity_zero F hV_open hV_conv hVU hclosed
  rcases hy_coord with ⟨_, _, hy_c2, hy_fd⟩
  have hy_c2_at : ContDiffAt ℝ 2 y x₀ := hy_c2.contDiffAt (hV_open.mem_nhds hx₀)
  have hy_hasFD : HasFDerivAt y (((F.frame x₀).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x₀ := by
    rw [← hy_fd x₀ hx₀]
    exact (hy_c2_at.differentiableAt (by norm_num)).hasFDerivAt
  have hstrict : HasStrictFDerivAt y
      (((F.frame x₀).symm : (Fin n → B) →L[ℝ] (Fin n → B))) x₀ :=
    hy_c2_at.hasStrictFDerivAt hy_hasFD (by norm_num)
  let e := hstrict.toOpenPartialHomeomorph y
  have hinv_c2_at : ContDiffAt ℝ 2 e.symm (y x₀) := by
    simpa [e, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse] using
      hy_c2_at.to_localInverse hy_hasFD (by norm_num)
  have hinv_ev : ∀ᶠ z in 𝓝 (y x₀), ContDiffAt ℝ 2 e.symm z :=
    hinv_c2_at.eventually (by norm_num)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hyx₀_W₀⟩ := _root_.mem_nhds_iff.1 hinv_ev
  have hW₀_c2 : ContDiffOn ℝ 2 e.symm W₀ :=
    fun z hz ↦ (hW₀_sub hz).contDiffWithinAt
  let W' : Set (Fin n → B) := (e.source ∩ y ⁻¹' W₀) ∩ V
  have hW'_open : IsOpen W' :=
    ((e.continuousOn.congr (fun z _ ↦ rfl)).isOpen_inter_preimage
      e.open_source hW₀_open).inter hV_open
  have hx₀_W' : x₀ ∈ W' :=
    ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, hyx₀_W₀⟩, hx₀⟩
  have hW'_sub_V : W' ⊆ V := inter_subset_right
  let W : Set (Fin n → B) := e.target ∩ e.symm ⁻¹' W'
  have hW_open : IsOpen W :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW'_open
  have hW_sub_W₀ : W ⊆ W₀ := fun z hz ↦ by
    have hzW' : e.symm z ∈ W' := hz.2
    have hye : y (e.symm z) ∈ W₀ := hzW'.1.2
    have hcoe : (e : (Fin n → B) → (Fin n → B)) = y := hstrict.toOpenPartialHomeomorph_coe
    rwa [← hcoe, e.right_inv hz.1] at hye
  have he_coe : ∀ z, e z = y z := fun z ↦
    congrFun hstrict.toOpenPartialHomeomorph_coe z
  refine ⟨y, ⟨hV_open, hVU, hy_c2, hy_fd⟩, W', W, e.symm, hx₀_W', hW'_sub_V,
    ⟨hW'_open, hW_open, hy_c2.mono hW'_sub_V, hW₀_c2.mono hW_sub_W₀, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hx_src : x ∈ e.source := hx.1.1
    refine ⟨?_, ?_⟩
    · simpa [he_coe x] using e.map_source hx_src
    · rw [← he_coe x, Set.mem_preimage, e.left_inv hx_src]; exact hx
  · exact fun z hz ↦ hz.2
  · intro x hx
    simpa [he_coe x] using e.left_inv hx.1.1
  · intro z hz
    simpa [he_coe (e.symm z)] using e.right_inv hz.1

/-- Lie-bracket formulation of the repaired integrability theorem: if the frame vector fields
`z ↦ F.frame z a` commute pairwise on an open convex set `V ⊆ U`, then `F` is a `C²` coordinate
frame on `V`. -/
theorem isCoordinateFrame_of_lieBracket_zero {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {n : ℕ}
    {U V : Set (Fin n → B)} (F : ReferenceFrame B n U)
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V) (hVU : V ⊆ U)
    (hcomm : ∀ x ∈ V, ∀ a b : Fin n → B,
      VectorField.lieBracket ℝ (fun z ↦ F.frame z a) (fun z ↦ F.frame z b) x = 0) :
    ∃ y : (Fin n → B) → (Fin n → B), IsCoordinateFrame F V y := by
  refine exists_isCoordinateFrame_of_coframeAnholonomity_zero F hV_open hV_conv hVU ?_
  intro x hx u v
  have h := F.coframeAnholonomity_eq_lieBracket (hVU hx)
    ((F.frame x).symm u) ((F.frame x).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    hcomm x hx _ _, map_zero, neg_zero] at h
  exact h

end ReferenceFrames

/-! ### Section 5.3: Vector Fields and Lie Derivative -/

section LieDerivative

/-- Infinitesimal displacement `x' = x + ε • v x` generated by a vector field `v`
(`Kleyn §5.3, Lie Derivative 2a`). -/
def infinitesimalShift {E : Type*} [Add E] [SMul ℝ E] (v : E → E) (ε : ℝ) (x : E) : E :=
  x + ε • v x

theorem infinitesimalShift_def {E : Type*} [Add E] [SMul ℝ E] (v : E → E) (ε : ℝ) :
    infinitesimalShift v ε = fun x ↦ x + ε • v x := rfl

@[simp, grind =]
theorem infinitesimalShift_apply {E : Type*} [Add E] [SMul ℝ E] (v : E → E) (ε : ℝ) (x : E) :
    infinitesimalShift v ε x = x + ε • v x := rfl

/-- Fréchet derivative of the infinitesimal shift `x ↦ x + ε • v x`
(`Kleyn §5.3, Lie Derivative 3`): `id + ε • Df(v)(x)`. -/
theorem hasFDerivAt_infinitesimalShift {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} {v : (Fin n → B) → (Fin n → B)} {x : Fin n → B}
    (hv : DifferentiableAt ℝ v x) (ε : ℝ) :
    HasFDerivAt (infinitesimalShift v ε)
      (ContinuousLinearMap.id ℝ (Fin n → B) + ε • fderiv ℝ v x) x :=
  (hasFDerivAt_id x).add (hv.hasFDerivAt.const_smul ε)

/-- First-order infinitesimal characterization of the Lie derivative
(`Kleyn §5.3, Lie Derivative 4-6`):
`ε⁻¹ • (w(x + ε v(x)) - (id + ε Dv(x))(w(x))) → [v, w](x)` as `ε → 0`, `ε ≠ 0`. -/
theorem lieDerivative_tendsto {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} {v w : (Fin n → B) → (Fin n → B)} {x : Fin n → B}
    (_hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • (w (infinitesimalShift v ε x) -
          (ContinuousLinearMap.id ℝ (Fin n → B) + ε • fderiv ℝ v x) (w x)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (VectorField.lieBracket ℝ v w x)) := by
  have hdir : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (w (x + ε • v x) - w x))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (fderiv ℝ w x (v x))) :=
    tendsto_directional_of_hasFDerivAt hw.hasFDerivAt (v x)
  have hlim : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (w (x + ε • v x) - w x) - fderiv ℝ v x (w x))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (fderiv ℝ w x (v x) - fderiv ℝ v x (w x))) :=
    hdir.sub tendsto_const_nhds
  rw [VectorField.lieBracket_eq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := by simpa using hε
  simp only [infinitesimalShift_apply, add_apply, id_apply, smul_apply, smul_sub, smul_add,
    smul_smul, inv_mul_cancel₀ hε0, one_smul]
  abel

/-- Coordinate formula for the Lie bracket (`Kleyn §5.3, Lie Derivative 6`):
`[v, w]ᵏ(x) = ∑ l, (∂wᵏ/∂xˡ(vˡ(x)) - ∂vᵏ/∂xˡ(wˡ(x)))`. -/
theorem lieBracket_apply_coord {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} {v w : (Fin n → B) → (Fin n → B)} {x : Fin n → B}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (k : Fin n) :
    VectorField.lieBracket ℝ v w x k =
      ∑ l : Fin n, (partialFDerivComp ℝ w x k l (v x l) - partialFDerivComp ℝ v x k l (w x l)) := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [Pi.sub_apply, fderiv_eq_sum_partialFDerivComp hw (v x) k,
    fderiv_eq_sum_partialFDerivComp hv (w x) k, Finset.sum_sub_distrib]

end LieDerivative

/-! ### Section 5.4: Commutator of Vector Fields -/

section Commutator

/-- Standard differential-operator commutator formula (`VectorField.fderiv_apply_lieBracket`):
for `C²` map `f` and differentiable fields `v, w`,
`D(df(w))(x)(v x) - D(df(v))(x)(w x) = df_x([v, w] x)`. -/
theorem derivOpCommutator_eq_lieBracket {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {v w : E → E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (w y)) x (v x) -
        fderiv ℝ (fun y ↦ fderiv ℝ f y (v y)) x (w x) =
      fderiv ℝ f x (VectorField.lieBracket ℝ v w x) :=
  (VectorField.fderiv_apply_lieBracket hf (by rw [minSmoothness_of_isRCLikeNormedField]) hv hw).symm

/-- Kleyn's left-multiplied first-order differential operator (`Kleyn §5.4, vector fields 1`):
`(v · ∂)f(x) = ∑ j, vʲ(x) * ∂f/∂xʲ(1)`. -/
noncomputable def mulVecOp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ}
    (v : (Fin n → B) → (Fin n → B)) (f : (Fin n → B) → B) (x : Fin n → B) : B :=
  ∑ j : Fin n, v x j * partialFDeriv ℝ f x j 1

theorem mulVecOp_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ}
    (v : (Fin n → B) → (Fin n → B)) (f : (Fin n → B) → B) :
    mulVecOp v f = fun x ↦ ∑ j : Fin n, v x j * partialFDeriv ℝ f x j 1 := rfl

@[simp, grind =]
theorem mulVecOp_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ}
    (v : (Fin n → B) → (Fin n → B)) (f : (Fin n → B) → B) (x : Fin n → B) :
    mulVecOp v f x = ∑ j : Fin n, v x j * partialFDeriv ℝ f x j 1 := rfl

private theorem differentiableAt_partialFDeriv_one {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ} {f : (Fin n → B) → B} {x : Fin n → B}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ partialFDeriv ℝ f y i 1) x := by
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hev : (fun y ↦ partialFDeriv ℝ f y i 1) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (Pi.single i (1 : B)) :=
    hf_ev.mono fun y hy ↦ by
      dsimp only
      rw [partialFDeriv_eq_fderiv_comp_single hy i, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.hasFDerivAt_fderiv (by norm_num)).differentiableAt
  have hd_rhs : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Pi.single i (1 : B))) x :=
    (hasFDerivAt_clm_apply hdf.hasFDerivAt (Pi.single i (1 : B))).differentiableAt
  exact hd_rhs.congr_of_eventuallyEq hev

private theorem fderiv_partialFDeriv_one_single {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] {n : ℕ} {f : (Fin n → B) → B} {x : Fin n → B}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    fderiv ℝ (fun y ↦ partialFDeriv ℝ f y i 1) x (Pi.single j 1) =
      secondPartialFDeriv ℝ f x j i 1 1 := by
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hev : (fun y ↦ partialFDeriv ℝ f y i 1) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (Pi.single i (1 : B)) :=
    hf_ev.mono fun y hy ↦ by
      dsimp only
      rw [partialFDeriv_eq_fderiv_comp_single hy i, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.hasFDerivAt_fderiv (by norm_num)).differentiableAt
  rw [hev.fderiv_eq, (fderiv_clm_apply hdf (Pi.single i (1 : B))).2 (Pi.single j 1),
    secondPartialFDeriv_eq_fderiv_fderiv hdf j i 1 1]

private theorem mulVecOp_mulVecOp_eq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {n : ℕ} {v w : (Fin n → B) → (Fin n → B)} {f : (Fin n → B) → B} {x : Fin n → B}
    (hf : ContDiffAt ℝ 2 f x) (hw : DifferentiableAt ℝ w x) :
    mulVecOp v (mulVecOp w f) x =
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * partialFDeriv ℝ (fun y ↦ w y i) x j 1) * partialFDeriv ℝ f x i 1 +
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * w x i) * secondPartialFDeriv ℝ f x j i 1 1 := by
  have hwi : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ w y i) x :=
    fun i ↦ (hasFDerivAt_pi'.1 hw.hasFDerivAt i).differentiableAt
  have hterm : ∀ i : Fin n,
      DifferentiableAt ℝ (fun y ↦ w y i * partialFDeriv ℝ f y i 1) x :=
    fun i ↦ (hwi i).mul (differentiableAt_partialFDeriv_one hf i)
  have hsum_step : ∀ j : Fin n,
      partialFDeriv ℝ (mulVecOp w f) x j 1 =
        ∑ i : Fin n,
          (w x i * secondPartialFDeriv ℝ f x j i 1 1 +
            partialFDeriv ℝ (fun y ↦ w y i) x j 1 * partialFDeriv ℝ f x i 1) := by
    intro j
    have hdiff_sum : DifferentiableAt ℝ (mulVecOp w f) x :=
      DifferentiableAt.fun_sum fun i _ ↦ hterm i
    rw [partialFDeriv_eq_fderiv_comp_single hdiff_sum j, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.single_apply]
    have hfd_sum : fderiv ℝ (fun y ↦ ∑ i : Fin n, w y i * partialFDeriv ℝ f y i 1) x =
        ∑ i : Fin n, fderiv ℝ (fun y ↦ w y i * partialFDeriv ℝ f y i 1) x :=
      fderiv_fun_sum fun i _ ↦ hterm i
    change fderiv ℝ (fun y ↦ ∑ i : Fin n, w y i * partialFDeriv ℝ f y i 1) x (Pi.single j 1) = _
    rw [hfd_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_alg_mul_apply (hwi i) (differentiableAt_partialFDeriv_one hf i) (Pi.single j 1),
      fderiv_partialFDeriv_one_single hf i j,
      partialFDeriv_eq_fderiv_comp_single (hwi i) j, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.single_apply]
  simp only [mulVecOp_apply, hsum_step, Finset.mul_sum, mul_add, mul_assoc, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦
    v x j * (partialFDeriv ℝ (fun y ↦ w y i) x j 1 * partialFDeriv ℝ f x i 1)),
    Finset.sum_comm (f := fun j i ↦
    v x j * (w x i * secondPartialFDeriv ℝ f x j i 1 1))]
  simp only [add_comm]

/-- Non-commutative commutator expansion for Kleyn's `mulVecOp`
(`Kleyn §5.4, vector fields 2a, 6a`): the commutator `[v · ∂, w · ∂]f` equals the first-order
bracket term plus the second-order obstruction `(vʲ wⁱ - wⁱ vʲ) ∂²f/(∂xʲ∂xⁱ)`. -/
theorem mulVecOp_commutator_eq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {n : ℕ} {v w : (Fin n → B) → (Fin n → B)} {f : (Fin n → B) → B} {x : Fin n → B}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    mulVecOp v (mulVecOp w f) x - mulVecOp w (mulVecOp v f) x =
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * partialFDeriv ℝ (fun y ↦ w y i) x j 1 -
          w x j * partialFDeriv ℝ (fun y ↦ v y i) x j 1) * partialFDeriv ℝ f x i 1 +
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * w x i - w x i * v x j) * secondPartialFDeriv ℝ f x j i 1 1 := by
  rw [mulVecOp_mulVecOp_eq hf hw, mulVecOp_mulVecOp_eq hf hv]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n,
          (v x j * partialFDeriv ℝ (fun y ↦ w y i) x j 1) * partialFDeriv ℝ f x i 1) -
        (∑ i : Fin n, ∑ j : Fin n,
          (w x j * partialFDeriv ℝ (fun y ↦ v y i) x j 1) * partialFDeriv ℝ f x i 1) =
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * partialFDeriv ℝ (fun y ↦ w y i) x j 1 -
          w x j * partialFDeriv ℝ (fun y ↦ v y i) x j 1) * partialFDeriv ℝ f x i 1 := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n, (v x j * w x i) * secondPartialFDeriv ℝ f x j i 1 1) -
        (∑ i : Fin n, ∑ j : Fin n, (w x j * v x i) * secondPartialFDeriv ℝ f x j i 1 1) =
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * w x i - w x i * v x j) * secondPartialFDeriv ℝ f x j i 1 1 := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, (w x j * v x i) * secondPartialFDeriv ℝ f x j i 1 1) =
          ∑ i : Fin n, ∑ j : Fin n, (w x i * v x j) * secondPartialFDeriv ℝ f x j i 1 1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [secondPartialFDeriv_comm_of_contDiffAt hf (by rw [minSmoothness_of_isRCLikeNormedField])]
    rw [hswap]
    simp only [← Finset.sum_sub_distrib, sub_mul]
  rw [add_sub_add_comm, h1, h2]

/-- When all component values `v x j` and `w x i` commute (`Kleyn §5.4, vector fields 7a, 8a, 10`),
the second-order term in `mulVecOp_commutator_eq` vanishes and the commutator reduces to a
first-order operator. -/
theorem mulVecOp_commutator_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {n : ℕ} {v w : (Fin n → B) → (Fin n → B)} {f : (Fin n → B) → B} {x : Fin n → B}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (hcomm : ∀ i j : Fin n, Commute (v x j) (w x i)) :
    mulVecOp v (mulVecOp w f) x - mulVecOp w (mulVecOp v f) x =
      ∑ i : Fin n, ∑ j : Fin n,
        (v x j * partialFDeriv ℝ (fun y ↦ w y i) x j 1 -
          w x j * partialFDeriv ℝ (fun y ↦ v y i) x j 1) * partialFDeriv ℝ f x i 1 := by
  rw [mulVecOp_commutator_eq hf hv hw]
  have h0 :
      (∑ i : Fin n, ∑ j : Fin n,
        (v x j * w x i - w x i * v x j) * secondPartialFDeriv ℝ f x j i 1 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [(hcomm i j).eq, sub_self, zero_mul]
  rw [h0, add_zero]

section NoncommExample

open scoped Matrix.Norms.Operator

private theorem mulVecOp_sq_commutator {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (a b : B) :
    let v : (Fin 1 → B) → (Fin 1 → B) := fun _ _ ↦ a
    let w : (Fin 1 → B) → (Fin 1 → B) := fun _ _ ↦ b
    let f : (Fin 1 → B) → B := fun y ↦ y 0 * y 0
    ContDiffAt ℝ 2 f 0 ∧ DifferentiableAt ℝ v 0 ∧ DifferentiableAt ℝ w 0 ∧
      mulVecOp v (mulVecOp w f) 0 - mulVecOp w (mulVecOp v f) 0 =
        (a * b + a * b) - (b * a + b * a) ∧
      ∀ u : (Fin 1 → B) → (Fin 1 → B), mulVecOp u f 0 = 0 := by
  intro v w f
  have hproj : ContDiff ℝ 2 (fun y : Fin 1 → B ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ B) 0).contDiff
  refine ⟨(hproj.mul hproj).contDiffAt, differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
  · have hpf : ∀ y : Fin 1 → B, partialFDeriv ℝ f y 0 1 = y 0 + y 0 := fun y ↦ by
      rw [partialFDeriv_def]
      have heq : (fun z : B ↦ f (Function.update y 0 z)) = fun z : B ↦ z * z := by
        ext z; simp [f]
      rw [heq, fderiv_sq_noncomm_apply (𝕜 := ℝ) (y 0) 1, mul_one, one_mul]
    have hvw : mulVecOp w f = fun y ↦ b * (y 0 + y 0) := by
      ext y
      rw [mulVecOp_apply, Fin.sum_univ_one]
      simp [w, hpf]
    have hwv : mulVecOp v f = fun y ↦ a * (y 0 + y 0) := by
      ext y
      rw [mulVecOp_apply, Fin.sum_univ_one]
      simp [v, hpf]
    have hderiv_mul : ∀ c : B,
        partialFDeriv ℝ (fun y : Fin 1 → B ↦ c * (y 0 + y 0)) 0 0 1 = c * (1 + 1) := fun c ↦ by
      rw [partialFDeriv_def]
      let L : B →L[ℝ] B := (ContinuousLinearMap.mul ℝ B c).comp
        (ContinuousLinearMap.id ℝ B + ContinuousLinearMap.id ℝ B)
      have heq : (fun z : B ↦ c * (Function.update (0 : Fin 1 → B) 0 z 0 +
          Function.update (0 : Fin 1 → B) 0 z 0)) = L := by
        ext z; simp [L, mul_add]
      rw [heq, L.hasFDerivAt.fderiv]
      simp [L, mul_add]
    rw [mulVecOp_apply, mulVecOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, hvw, hwv,
      hderiv_mul b, hderiv_mul a]
    simp only [v, w, mul_add, mul_one]
  · intro u
    have hpf0 : partialFDeriv ℝ f 0 0 1 = 0 := by
      rw [partialFDeriv_def]
      have heq : (fun z : B ↦ f (Function.update (0 : Fin 1 → B) 0 z)) = fun z : B ↦ z * z := by
        ext z; simp [f]
      rw [heq, fderiv_sq_noncomm_apply (𝕜 := ℝ) _ 1]
      simp
    rw [mulVecOp_apply, Fin.sum_univ_one, hpf0, mul_zero]

/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` example (`Kleyn §5.4, vector fields 6a`): for constant
matrix-valued fields `v`, `w` and `f(y) = y₀²`, the commutator `[v·∂, w·∂]f(0)` is nonzero even
though every first-order operator `mulVecOp u f 0` vanishes. -/
theorem mulVecOp_commutator_noncomm_example :
    ∃ (v w : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ))
      (f : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (x : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
      ContDiffAt ℝ 2 f x ∧ DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ w x ∧
        mulVecOp v (mulVecOp w f) x - mulVecOp w (mulVecOp v f) x ≠ 0 ∧
        ∀ u : (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) → (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
          mulVecOp v (mulVecOp w f) x - mulVecOp w (mulVecOp v f) x ≠ mulVecOp u f x := by
  let E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  obtain ⟨hf, hv, hw, heq, hm_zero⟩ := mulVecOp_sq_commutator E01 E10
  have hne : (E01 * E10 + E01 * E10) - (E10 * E01 + E10 * E01) ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [E01, E10, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨_, _, _, 0, hf, hv, hw, heq.symm ▸ hne,
    fun u hu ↦ hne (heq.symm.trans (hu.trans (hm_zero u)))⟩

end NoncommExample

end Commutator

end Papers.arxiv_2510_15925
