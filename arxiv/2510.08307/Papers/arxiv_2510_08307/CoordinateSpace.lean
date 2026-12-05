module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.Defs

/-!
# Coordinate Functions and Coordinate Vector Fields on `ℝ^d`

Smooth coordinate functions `xᵢ` and coordinate partial-derivative vector fields `∂/∂xᵢ` on the
standard finite-dimensional model space `Fin d → ℝ` (`𝓘(ℝ, Fin d → ℝ)`), providing shared concrete
infrastructure for the explicit constructions, examples, and counterexamples in Sections 2–4 of
C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
(`arXiv:2510.08307v1`).

## Main declarations

- `Papers.«arxiv-2510.08307».smoothLieBracket`: bundled smooth Lie bracket `[X, Y]` on a general
  smooth manifold, characterized on smooth functions by the commutator of `vectorFieldDerivation`.
- `Papers.«arxiv-2510.08307».coordFun`: smooth `i`-th coordinate function `x ↦ x i` on `Fin d → ℝ`.
- `Papers.«arxiv-2510.08307».coordVec`: smooth `i`-th coordinate vector field `∂/∂xᵢ` on
  `Fin d → ℝ`.
- `Papers.«arxiv-2510.08307».vectorFieldDerivation_coordVec_coordFun`,
  `Papers.«arxiv-2510.08307».smoothVec_ext_coordFun`,
  `Papers.«arxiv-2510.08307».mlieBracket_eq_iff_forall_coordFun`,
  `Papers.«arxiv-2510.08307».mlieBracket_coordVec`,
  `Papers.«arxiv-2510.08307».linearIndependent_coordVec`,
  `Papers.«arxiv-2510.08307».wedgeVectorFields_coordVec_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Remark 3.2 `main.tex:515-555`
  and Section 4 `main.tex:695-1052`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

section GeneralSmoothLieBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Bundled smooth Lie bracket `[X, Y]` of two smooth vector fields on `M`. -/
noncomputable def smoothLieBracket
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨VectorField.mlieBracket I X Y, contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩

@[simp]
theorem smoothLieBracket_apply
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    smoothLieBracket X Y x = VectorField.mlieBracket I X Y x := by
  rfl

variable [T2Space M] [BoundarylessManifold I M]

/-- The bundled Lie bracket acts on smooth scalar functions as the commutator of derivations
`[X, Y](f) = X(Y(f)) - Y(X(f))`. -/
@[simp]
theorem vectorFieldDerivation_smoothLieBracket
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (smoothLieBracket X Y) f =
      vectorFieldDerivation X (vectorFieldDerivation Y f) -
        vectorFieldDerivation Y (vectorFieldDerivation X f) := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, smoothLieBracket_apply]
  have hlie := Derivation.vectorField_lie (I := I) (vectorFieldDerivation X)
    (vectorFieldDerivation Y) x
  have hX : (vectorFieldDerivation X).vectorField = ⇑X :=
    funext X.vectorField_vectorFieldDerivation
  have hY : (vectorFieldDerivation Y).vectorField = ⇑Y :=
    funext Y.vectorField_vectorFieldDerivation
  rw [hX, hY] at hlie
  rw [← hlie, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply]

/-- Two smooth vector fields have equal Lie bracket `[X, Y] = Z` if and only if
`X(Y(f)) - Y(X(f)) = Z(f)` for every smooth scalar function `f`. -/
theorem mlieBracket_eq_iff_forall_derivation
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    VectorField.mlieBracket I X Y = ⇑Z ↔
      ∀ f : C^∞⟮I, M; ℝ⟯,
        vectorFieldDerivation X (vectorFieldDerivation Y f) -
            vectorFieldDerivation Y (vectorFieldDerivation X f) =
          vectorFieldDerivation Z f := by
  constructor
  · intro h f
    have hZ : smoothLieBracket X Y = Z := by
      ext x
      exact congrFun h x
    rw [← hZ, vectorFieldDerivation_smoothLieBracket]
  · intro h
    have hder : vectorFieldDerivation (smoothLieBracket X Y) = vectorFieldDerivation Z := by
      ext f x
      rw [vectorFieldDerivation_smoothLieBracket, h f]
    have hinj : smoothLieBracket X Y = Z := by
      apply (derivationEquivSmoothVectorField (I := I) (E := E) (M := M)).symm.injective
      rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
        ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]
      exact hder
    funext x
    exact congrArg (fun W ↦ W x) hinj

end GeneralSmoothLieBracket

section CoordinateSpace

/-- Smooth `i`-th coordinate function `x ↦ x i` on `Fin d → ℝ`. -/
noncomputable def coordFun (d : ℕ) (i : Fin d) : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ :=
  (Pi.basisFun ℝ (Fin d)).smoothCoord i

@[simp]
theorem coordFun_apply (d : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    coordFun d i x = x i := by
  rw [coordFun, Module.Basis.smoothCoord_apply, Module.Basis.coord_apply, Pi.basisFun_repr]

/-- Smooth `i`-th coordinate partial-derivative vector field `∂/∂xᵢ` on `Fin d → ℝ`. -/
noncomputable def coordVec (d : ℕ) (i : Fin d) :
    Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯ :=
  derivationEquivSmoothVectorField (TauCeti.lineDerivation ℝ (Pi.basisFun ℝ (Fin d) i))

theorem vectorFieldDerivation_coordVec (d : ℕ) (i : Fin d) :
    vectorFieldDerivation (coordVec d i) =
      TauCeti.lineDerivation ℝ (Pi.basisFun ℝ (Fin d) i) := by
  rw [← ContMDiffSection.derivationEquivSmoothVectorField_symm_apply, coordVec,
    LinearEquiv.symm_apply_apply]

/-- Directional derivative along `∂/∂xᵢ` of a smooth function `f` on `Fin d → ℝ` is
`fderiv ℝ f x (Pi.single i 1)`. -/
theorem vectorFieldDerivation_coordVec_apply {d : ℕ} (i : Fin d)
    (f : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯) (x : Fin d → ℝ) :
    vectorFieldDerivation (coordVec d i) f x = fderiv ℝ f x (Pi.single i 1) := by
  rw [vectorFieldDerivation_coordVec, TauCeti.lineDerivation_apply_apply, Pi.basisFun_apply]

/-- Directional derivative along `∂/∂xᵢ` of `xⱼ` is the Kronecker delta `δᵢⱼ`. -/
@[simp]
theorem vectorFieldDerivation_coordVec_coordFun (d : ℕ) (i j : Fin d) :
    vectorFieldDerivation (coordVec d i) (coordFun d j) =
      if j = i then 1 else 0 := by
  rw [vectorFieldDerivation_coordVec, coordFun, Module.Basis.lineDerivation_smoothCoord]

/-- Evaluating any smooth vector field `X` on the `i`-th coordinate function `xᵢ` extracts the
`i`-th component of `NormedSpace.fromTangentSpace x (X x)`. -/
theorem vectorFieldDerivation_coordFun_apply {d : ℕ}
    (X : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯)
    (i : Fin d) (x : Fin d → ℝ) :
    vectorFieldDerivation X (coordFun d i) x =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (X x) i := by
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  have hfun : (coordFun d i : (Fin d → ℝ) → ℝ) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) := by
    ext y; exact coordFun_apply d i y
  rw [hfun, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.fderiv]
  rfl

/-- Every smooth vector field `X` on `Fin d → ℝ` expands in the coordinate frame `∂/∂xᵢ` with
coefficients `X(xᵢ)`. -/
theorem eq_sum_coordFun_smul_coordVec {d : ℕ}
    (X : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯) :
    X = ∑ i : Fin d, vectorFieldDerivation X (coordFun d i) • coordVec d i := by
  ext x
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  ext j
  rw [← vectorFieldDerivation_coordFun_apply, ← vectorFieldDerivation_coordFun_apply]
  have hsum : ∀ s : Finset (Fin d),
      vectorFieldDerivation
          (∑ i ∈ s, vectorFieldDerivation X (coordFun d i) • coordVec d i)
          (coordFun d j) x =
        ∑ i ∈ s, vectorFieldDerivation X (coordFun d i) x *
          vectorFieldDerivation (coordVec d i) (coordFun d j) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, add_apply,
        ContMDiffMap.coe_add, Pi.add_apply, ih]
      congr 1
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
        map_smul, smul_eq_mul, ← ContMDiffSection.vectorFieldDerivation_apply_apply]
  rw [hsum Finset.univ]
  have hterm : ∀ i : Fin d,
      vectorFieldDerivation X (coordFun d i) x *
          vectorFieldDerivation (coordVec d i) (coordFun d j) x =
        if j = i then vectorFieldDerivation X (coordFun d i) x else 0 := by
    intro i
    rw [vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Two smooth vector fields on `Fin d → ℝ` are equal if and only if they agree on every coordinate
function `coordFun d i`. -/
theorem smoothVec_ext_coordFun {d : ℕ}
    {X Y : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯}
    (h : ∀ i : Fin d, vectorFieldDerivation X (coordFun d i) =
      vectorFieldDerivation Y (coordFun d i)) :
    X = Y := by
  rw [eq_sum_coordFun_smul_coordVec X, eq_sum_coordFun_smul_coordVec Y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h i]

/-- On `Fin d → ℝ`, `[X, Y] = Z` holds if and only if `[X, Y](xⱼ) = Z(xⱼ)` for every coordinate
index `j : Fin d`. -/
theorem mlieBracket_eq_iff_forall_coordFun {d : ℕ}
    (X Y Z : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯) :
    VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) X Y = ⇑Z ↔
      ∀ j : Fin d,
        vectorFieldDerivation X (vectorFieldDerivation Y (coordFun d j)) -
            vectorFieldDerivation Y (vectorFieldDerivation X (coordFun d j)) =
          vectorFieldDerivation Z (coordFun d j) := by
  constructor
  · intro h j
    exact (mlieBracket_eq_iff_forall_derivation X Y Z).mp h (coordFun d j)
  · intro h
    have hSZ : smoothLieBracket X Y = Z := by
      refine smoothVec_ext_coordFun fun j ↦ ?_
      rw [vectorFieldDerivation_smoothLieBracket, h j]
    funext x
    exact congrArg (fun W ↦ W x) hSZ

/-- On `Fin d → ℝ`, `[X, Y] = 0` holds if and only if `X(Y(xⱼ)) = Y(X(xⱼ))` for all `j : Fin d`. -/
theorem mlieBracket_eq_zero_iff_forall_coordFun {d : ℕ}
    (X Y : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯) :
    VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) X Y = 0 ↔
      ∀ j : Fin d,
        vectorFieldDerivation X (vectorFieldDerivation Y (coordFun d j)) =
          vectorFieldDerivation Y (vectorFieldDerivation X (coordFun d j)) := by
  let Z0 : Cₛ^∞⟮𝓘(ℝ, Fin d → ℝ); Fin d → ℝ,
      (TangentSpace 𝓘(ℝ, Fin d → ℝ) : (Fin d → ℝ) → Type _)⟯ := 0
  have h := mlieBracket_eq_iff_forall_coordFun X Y Z0
  change (VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) X Y = ⇑Z0) ↔ _
  rw [h]
  simp only [Z0, map_zero, zero_apply, sub_eq_zero]

/-- Coordinate vector fields `∂/∂xᵢ` and `∂/∂xⱼ` commute: `[∂/∂xᵢ, ∂/∂xⱼ] = 0`. -/
@[simp]
theorem mlieBracket_coordVec (d : ℕ) (i j : Fin d) :
    VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) (coordVec d i) (coordVec d j) = 0 := by
  rw [mlieBracket_eq_zero_iff_forall_coordFun]
  intro k
  rw [vectorFieldDerivation_coordVec_coordFun, vectorFieldDerivation_coordVec_coordFun]
  split_ifs <;> simp

/-- At every point `x : Fin d → ℝ`, the coordinate vector fields `∂/∂x₀, …, ∂/∂x_{d-1}` are
`ℝ`-linearly independent. -/
theorem linearIndependent_coordVec (d : ℕ) (x : Fin d → ℝ) :
    LinearIndependent ℝ (fun i : Fin d ↦ coordVec d i x) := by
  rw [linearIndependent_iff']
  intro s g hg i his
  have heval : covectorOfFunction (coordFun d i) x
      (∑ j ∈ s, g j • coordVec d j x) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at heval
  have hterm : ∀ j ∈ s, covectorOfFunction (coordFun d i) x (g j • coordVec d j x) =
      if i = j then g j else 0 := by
    intro j _
    rw [map_smul, smul_eq_mul, covectorOfFunction_apply,
      ← ContMDiffSection.vectorFieldDerivation_apply_apply,
      vectorFieldDerivation_coordVec_coordFun]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g] at heval
  simpa [his] using heval

/-- For any injective index selection `e : Fin m → Fin d`, the wedge product of `∂/∂x_{e 0}, …,
∂/∂x_{e (m-1)}` is nonvanishing at every point `x : Fin d → ℝ`. -/
theorem wedgeVectorFields_coordVec_comp_ne_zero {d m : ℕ} {e : Fin m → Fin d}
    (he : Function.Injective e) (x : Fin d → ℝ) :
    (SmoothMultivector.wedgeVectorFields (fun r : Fin m ↦ coordVec d (e r))) x ≠ 0 := by
  intro hzero
  have heval :
      (SmoothMultivector.wedgeVectorFields (fun r : Fin m ↦ coordVec d (e r))).bracket
        (fun s : Fin m ↦ coordFun d (e s)) x = 0 := by
    rw [SmoothMultivector.bracket_apply, hzero, multivectorEval_zero]
  rw [SmoothMultivector.bracket_wedgeVectorFields_apply] at heval
  have hmat :
      (Matrix.of fun i j : Fin m ↦
        vectorFieldDerivation (coordVec d (e j)) (coordFun d (e i)) x) = 1 := by
    ext i j
    rw [Matrix.of_apply, vectorFieldDerivation_coordVec_coordFun]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : e i ≠ e j := fun h ↦ hij (he h)
      simp [hne, hij]
  rw [hmat, Matrix.det_one] at heval
  exact one_ne_zero heval

/-- The top-degree coordinate volume multivector `∂/∂x₀ ∧ … ∧ ∂/∂x_{d-1}` is nonvanishing at every
point `x : Fin d → ℝ`. -/
theorem wedgeVectorFields_coordVec_ne_zero (d : ℕ) (x : Fin d → ℝ) :
    (SmoothMultivector.wedgeVectorFields (coordVec d)) x ≠ 0 :=
  wedgeVectorFields_coordVec_comp_ne_zero Function.injective_id x

end CoordinateSpace

end Papers.arxiv_2510_08307
