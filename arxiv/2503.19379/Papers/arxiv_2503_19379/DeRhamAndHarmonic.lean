module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2503_19379.StencilsAndOps

import Mathlib.Tactic

/-!
# Discrete de Rham Complex, Derived Operators, Harmonic Space, and Dielectric Matrix

Formalization of Sections 4.1.1–4.1.2, 4.2.1–4.4, and Remark 4.6 (`α = 0`) of Jin, Xia, and Xu
(`arXiv:2503.19379v1`), proved under standard Lean axioms: staggered Yee DoFs and MFD projections,
2nd-order shifted finite-difference actions and line 568 curl-averaging erratum, discrete de Rham
and derived operators, vector/scalar Laplacians, harmonic dimension `dim H = 3` at `α = 0`, and
positive-definite inverse-permittivity matrix `M₀` with the Section 4.4 inverse-exponent erratum.
-/

public section
namespace Papers.arxiv_2503_19379

open MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Staggered Yee Grid DoFs and MFD Projections (Section 4.1.1, lines 509–551) -/
section GridDoFs
variable {N : ℕ} (h : ℝ) (a b c : Fin N)
/-- Physical coordinates `(c * h, b * h, a * h)` of node `(a, b, c) : Grid3D N` on `[0, l]³`. -/
noncomputable def nodePoint (p : Grid3D N) : Euclid3 :=
  WithLp.toLp 2 ![(p.2.2.val : ℝ) * h, (p.2.1.val : ℝ) * h, (p.1.val : ℝ) * h]
theorem nodePoint_def (p : Grid3D N) : nodePoint h p =
    WithLp.toLp 2 ![(p.2.2.val : ℝ) * h, (p.2.1.val : ℝ) * h, (p.1.val : ℝ) * h] := by rfl
@[simp, grind =] theorem nodePoint_zero : nodePoint h (a, b, c) 0 = (c.val : ℝ) * h := by rfl
@[simp, grind =] theorem nodePoint_one : nodePoint h (a, b, c) 1 = (b.val : ℝ) * h := by rfl
@[simp, grind =] theorem nodePoint_two : nodePoint h (a, b, c) 2 = (a.val : ℝ) * h := by rfl
/-- Physical center coordinates `((c + 1/2) h, (b + 1/2) h, (a + 1/2) h)` of cell `p`. -/
noncomputable def cellPoint (p : Grid3D N) : Euclid3 := WithLp.toLp 2
  ![((p.2.2.val : ℝ) + 1 / 2) * h, ((p.2.1.val : ℝ) + 1 / 2) * h, ((p.1.val : ℝ) + 1 / 2) * h]
theorem cellPoint_def (p : Grid3D N) : cellPoint h p = WithLp.toLp 2
    ![((p.2.2.val : ℝ) + 1 / 2) * h, ((p.2.1.val : ℝ) + 1 / 2) * h,
      ((p.1.val : ℝ) + 1 / 2) * h] := by rfl
@[simp, grind =] theorem cellPoint_zero : cellPoint h (a, b, c) 0 = (c.val + 1 / 2) * h := by rfl
@[simp, grind =] theorem cellPoint_one : cellPoint h (a, b, c) 1 = (b.val + 1 / 2) * h := by rfl
@[simp, grind =] theorem cellPoint_two : cellPoint h (a, b, c) 2 = (a.val + 1 / 2) * h := by rfl
/-- Physical midpoint coordinates of edge DoF `s : VecGrid3D N`. -/
noncomputable def edgePoint (s : VecGrid3D N) : Euclid3 :=
  nodePoint h s.2 + (h / 2) • EuclideanSpace.single s.1 1
theorem edgePoint_def (s : VecGrid3D N) :
    edgePoint h s = nodePoint h s.2 + (h / 2) • EuclideanSpace.single s.1 1 := by rfl
@[simp, grind =] theorem edgePoint_zero : edgePoint h (0, (a, b, c)) =
    WithLp.toLp 2 ![((c.val : ℝ) + 1 / 2) * h, (b.val : ℝ) * h, (a.val : ℝ) * h] := by
  ext i; fin_cases i <;> simp [edgePoint_def, EuclideanSpace.single]; ring
@[simp, grind =] theorem edgePoint_one : edgePoint h (1, (a, b, c)) =
    WithLp.toLp 2 ![(c.val : ℝ) * h, ((b.val : ℝ) + 1 / 2) * h, (a.val : ℝ) * h] := by
  ext i; fin_cases i <;> simp [edgePoint_def, EuclideanSpace.single]; ring
@[simp, grind =] theorem edgePoint_two : edgePoint h (2, (a, b, c)) =
    WithLp.toLp 2 ![(c.val : ℝ) * h, (b.val : ℝ) * h, ((a.val : ℝ) + 1 / 2) * h] := by
  ext i; fin_cases i <;> simp [edgePoint_def, EuclideanSpace.single]; ring
/-- Physical center coordinates of face DoF `s : VecGrid3D N`. -/
noncomputable def facePoint (s : VecGrid3D N) : Euclid3 :=
  cellPoint h s.2 - (h / 2) • EuclideanSpace.single s.1 1
theorem facePoint_def (s : VecGrid3D N) :
    facePoint h s = cellPoint h s.2 - (h / 2) • EuclideanSpace.single s.1 1 := by rfl
@[simp, grind =] theorem facePoint_zero : facePoint h (0, (a, b, c)) =
    WithLp.toLp 2 ![(c.val : ℝ) * h, ((b.val : ℝ) + 1 / 2) * h, ((a.val : ℝ) + 1 / 2) * h] := by
  ext i; fin_cases i <;> simp [facePoint_def, EuclideanSpace.single]; ring
@[simp, grind =] theorem facePoint_one : facePoint h (1, (a, b, c)) =
    WithLp.toLp 2 ![((c.val : ℝ) + 1 / 2) * h, (b.val : ℝ) * h, ((a.val : ℝ) + 1 / 2) * h] := by
  ext i; fin_cases i <;> simp [facePoint_def, EuclideanSpace.single]; ring
@[simp, grind =] theorem facePoint_two : facePoint h (2, (a, b, c)) =
    WithLp.toLp 2 ![((c.val : ℝ) + 1 / 2) * h, ((b.val : ℝ) + 1 / 2) * h, (a.val : ℝ) * h] := by
  ext i; fin_cases i <;> simp [facePoint_def, EuclideanSpace.single]; ring
end GridDoFs

section GridProjections
variable (N : ℕ) (h : ℝ)
/-- Node MFD projection operator `π_h^{\mathcal N}` evaluating scalar fields at grid nodes. -/
noncomputable def projNode : (Euclid3 → ℂ) →ₗ[ℂ] (Grid3D N → ℂ) :=
  { toFun φ p := φ (nodePoint h p), map_add' _ _ := rfl, map_smul' _ _ := rfl }
theorem projNode_def (φ) : projNode N h φ = fun p ↦ φ (nodePoint h p) := by rfl
@[simp, grind =] theorem projNode_apply (φ p) : projNode N h φ p = φ (nodePoint h p) := by rfl
/-- Edge MFD projection operator `π_h^{\mathcal E}` sampling tangential components at edges. -/
noncomputable def projEdge : (Euclid3 → Vec3C) →ₗ[ℂ] (VecGrid3D N → ℂ) :=
  { toFun u s := u (edgePoint h s) s.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
theorem projEdge_def (u) : projEdge N h u = fun s ↦ u (edgePoint h s) s.1 := by rfl
@[simp, grind =] theorem projEdge_apply (u : Euclid3 → Vec3C) (s : VecGrid3D N) :
    projEdge N h u s = u (edgePoint h s) s.1 := by rfl
/-- Face MFD projection operator `π_h^{\mathcal F}` sampling normal components at faces. -/
noncomputable def projFace : (Euclid3 → Vec3C) →ₗ[ℂ] (VecGrid3D N → ℂ) :=
  { toFun v s := v (facePoint h s) s.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
theorem projFace_def (v) : projFace N h v = fun s ↦ v (facePoint h s) s.1 := by rfl
@[simp, grind =] theorem projFace_apply (v : Euclid3 → Vec3C) (s : VecGrid3D N) :
    projFace N h v s = v (facePoint h s) s.1 := by rfl
/-- Cell MFD projection operator `π_h^{\mathcal C}` evaluating scalar fields at cell centers. -/
noncomputable def projCell : (Euclid3 → ℂ) →ₗ[ℂ] (Grid3D N → ℂ) :=
  { toFun ψ p := ψ (cellPoint h p), map_add' _ _ := rfl, map_smul' _ _ := rfl }
theorem projCell_def (ψ) : projCell N h ψ = fun p ↦ ψ (cellPoint h p) := by rfl
@[simp, grind =] theorem projCell_apply (ψ p) : projCell N h ψ p = ψ (cellPoint h p) := by rfl
/-- Scalar grid spaces `\mathcal N_h, \mathcal C_h` have complex dimension `N ^ 3`. -/
theorem finrank_grid3D_eq : Module.finrank ℂ (EuclideanSpace ℂ (Grid3D N)) = N ^ 3 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
/-- Vector grid spaces `\mathcal E_h, \mathcal F_h` have complex dimension `3 * N ^ 3`. -/
theorem finrank_vecGrid3D_eq : Module.finrank ℂ (EuclideanSpace ℂ (VecGrid3D N)) = 3 * N ^ 3 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]; ring
end GridProjections

/-! ### 2. Discrete de Rham Complex and Explicit 2nd-Order Stencil Action (Secs. 4.1.2 & 4.2) -/

section DeRhamOps
variable {ι : Type*}
section
variable (D : Fin 3 → Matrix ι ι ℂ)
/-- Block gradient matrix `\mathcal{GRAD}_{\mathrm{k}}`. -/
def discreteGrad : Matrix (Fin 3 × ι) ι ℂ := Matrix.of fun (c, x) y ↦ D c x y
theorem discreteGrad_def : discreteGrad D = Matrix.of fun (c, x) y ↦ D c x y := by rfl
@[simp, grind =] theorem discreteGrad_apply (c x y) : discreteGrad D (c, x) y = D c x y := by rfl
/-- Block curl matrix `\mathcal{CURL}_{\mathrm{k}}`. -/
def discreteCurl : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  Matrix.of fun (c₁, x) (c₂, y) ↦ match c₁.val, c₂.val with
    | 0, 1 => -D 2 x y | 0, 2 => D 1 x y | 1, 0 => D 2 x y
    | 1, 2 => -D 0 x y | 2, 0 => -D 1 x y | 2, 1 => D 0 x y | _, _ => 0
theorem discreteCurl_def : discreteCurl D = Matrix.of fun (c₁, x) (c₂, y) ↦
    match c₁.val, c₂.val with
    | 0, 1 => -D 2 x y | 0, 2 => D 1 x y | 1, 0 => D 2 x y
    | 1, 2 => -D 0 x y | 2, 0 => -D 1 x y | 2, 1 => D 0 x y | _, _ => 0 := by rfl
@[simp, grind =] theorem discreteCurl_apply (c₁ c₂ : Fin 3) (x y : ι) :
    discreteCurl D (c₁, x) (c₂, y) = match c₁.val, c₂.val with
      | 0, 1 => -D 2 x y | 0, 2 => D 1 x y | 1, 0 => D 2 x y
      | 1, 2 => -D 0 x y | 2, 0 => -D 1 x y | 2, 1 => D 0 x y | _, _ => 0 := by rfl
/-- Block divergence matrix `\mathcal{DIV}_{\mathrm{k}}`. -/
def discreteDiv : Matrix ι (Fin 3 × ι) ℂ := Matrix.of fun x (c, y) ↦ D c x y
theorem discreteDiv_def : discreteDiv D = Matrix.of fun x (c, y) ↦ D c x y := by rfl
@[simp, grind =] theorem discreteDiv_apply (x c y) : discreteDiv D x (c, y) = D c x y := by rfl
end
theorem discreteGrad_mulVec [Fintype ι] (D : Fin 3 → Matrix ι ι ℂ) (φ : ι → ℂ) (c : Fin 3)
    (x : ι) : (discreteGrad D *ᵥ φ) (c, x) = (D c *ᵥ φ) x := by rfl
theorem discreteCurl_mulVec_zero [Fintype ι] (D : Fin 3 → Matrix ι ι ℂ) (u : Fin 3 × ι → ℂ)
    (x : ι) : (discreteCurl D *ᵥ u) (0, x) =
      (D 1 *ᵥ fun y ↦ u (2, y)) x - (D 2 *ᵥ fun y ↦ u (1, y)) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    discreteCurl_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, neg_mul,
    Finset.sum_const_zero, Finset.sum_neg_distrib, zero_add]; ring
theorem discreteDiv_mulVec [Fintype ι] (D : Fin 3 → Matrix ι ι ℂ) (v : Fin 3 × ι → ℂ) (x : ι) :
    (discreteDiv D *ᵥ v) x = ∑ c : Fin 3, (D c *ᵥ fun y ↦ v (c, y)) x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
private lemma sum_mul_comm [Fintype ι] {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * D j = D j * D i) (i j : Fin 3) (x z : ι) :
    (∑ y : ι, D i x y * D j y z) = ∑ y : ι, D j x y * D i y z := by
  simpa only [Matrix.mul_apply] using congrFun (congrFun (hcomm i j) x) z
/-- Discrete de Rham identity: `curl * grad = 0`. -/
theorem discreteCurl_mul_discreteGrad_eq_zero [Fintype ι] {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * D j = D j * D i) : discreteCurl D * discreteGrad D = 0 := by
  ext ⟨c, x⟩ z; fin_cases c <;> simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, discreteCurl_apply, discreteGrad_apply, Matrix.zero_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, zero_mul, neg_mul, Finset.sum_const_zero, Finset.sum_neg_distrib,
    zero_add, add_zero] <;> first | (rw [sum_mul_comm hcomm 1 2 x z]; ring) |
      (rw [sum_mul_comm hcomm 2 0 x z]; ring) | (rw [sum_mul_comm hcomm 0 1 x z]; ring)
/-- Discrete de Rham identity: `div * curl = 0`. -/
theorem discreteDiv_mul_discreteCurl_eq_zero [Fintype ι] {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * D j = D j * D i) : discreteDiv D * discreteCurl D = 0 := by
  ext x ⟨c, z⟩; fin_cases c <;> simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, discreteDiv_apply, discreteCurl_apply, Matrix.zero_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, mul_zero, mul_neg, Finset.sum_const_zero, Finset.sum_neg_distrib,
    zero_add, add_zero] <;> first | (rw [sum_mul_comm hcomm 1 2 x z]; ring) |
      (rw [sum_mul_comm hcomm 2 0 x z]; ring) | (rw [sum_mul_comm hcomm 0 1 x z]; ring)
end DeRhamOps

section CirculantDeRham
variable {N : ℕ} (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
theorem discreteCurl_dOp_mul_discreteGrad_eq_zero :
    discreteCurl (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α) *
      discreteGrad (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α) = 0 :=
  discreteCurl_mul_discreteGrad_eq_zero (dOp_rowCirculant_mul_comm v₁ v₀ h α)
theorem discreteDiv_dOp_mul_discreteCurl_eq_zero :
    discreteDiv (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α) *
      discreteCurl (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α) = 0 :=
  discreteDiv_mul_discreteCurl_eq_zero (dOp_rowCirculant_mul_comm v₁ v₀ h α)
theorem discreteCurl_dHatOp_mul_discreteGrad_eq_zero (Bmat : Matrix (Fin 3) (Fin 3) ℝ) :
    discreteCurl (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat) *
      discreteGrad (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat) = 0 :=
  discreteCurl_mul_discreteGrad_eq_zero (dHatOp_rowCirculant_mul_comm v₁ v₀ h α Bmat)
theorem discreteDiv_dHatOp_mul_discreteCurl_eq_zero (Bmat : Matrix (Fin 3) (Fin 3) ℝ) :
    discreteDiv (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat) *
      discreteCurl (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat) = 0 :=
  discreteDiv_mul_discreteCurl_eq_zero (dHatOp_rowCirculant_mul_comm v₁ v₀ h α Bmat)
end CirculantDeRham

private lemma map_ofReal_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (u : n → ℂ) (i : m) :
    (M.map Complex.ofReal *ᵥ u) i =
      ((M *ᵥ fun j ↦ (u j).re) i : ℂ) + Complex.I * ((M *ᵥ fun j ↦ (u j).im) i : ℂ) := by
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
private lemma one_kron_mulVec {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix n n ℂ) (φ : m × n → ℂ) (a : m) (b : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ M) *ᵥ φ) (a, b) = (M *ᵥ fun y ↦ φ (a, y)) b := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
private lemma kron_one_mulVec {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (φ : m × n → ℂ) (a : m) (b : n) :
    ((M ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ φ) (a, b) = (M *ᵥ fun x ↦ φ (x, b)) a := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]
private lemma diagKron3_map_ofReal_mulVec {N : ℕ} (F : Fin 3 → Matrix (Fin N) (Fin N) ℝ)
    (u : Grid3D N → ℂ) (a b c : Fin N) :
    ((diagKron3 F 0).map Complex.ofReal *ᵥ u) (a, b, c) =
      ((F 0).map Complex.ofReal *ᵥ fun k ↦ u (a, b, k)) c ∧
    ((diagKron3 F 1).map Complex.ofReal *ᵥ u) (a, b, c) =
      ((F 1).map Complex.ofReal *ᵥ fun k ↦ u (a, k, c)) b ∧
    ((diagKron3 F 2).map Complex.ofReal *ᵥ u) (a, b, c) =
      ((F 2).map Complex.ofReal *ᵥ fun k ↦ u (k, b, c)) a :=
  ⟨by rw [map_ofReal_diagKron3, diagKron3_zero, one_kron_mulVec, one_kron_mulVec],
   by rw [map_ofReal_diagKron3, diagKron3_one, one_kron_mulVec, kron_one_mulVec],
   by rw [map_ofReal_diagKron3, diagKron3_two, Matrix.one_kronecker_one, kron_one_mulVec]⟩

/-- Entrywise action of the 2nd-order shifted gradient `\mathcal{GRAD}_{\mathrm{k}}`. -/
theorem discreteGrad_dOp_diffMat1D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ)
    (φ : Grid3D N → ℂ) (a b c : Fin N) :
    let D := dOp (diffMat1D N) (avgMat1D N) h α
    (discreteGrad D *ᵥ φ) (0, (a, b, c)) = (h⁻¹ : ℂ) * (φ (a, b, c + 1) - φ (a, b, c)) +
      Complex.I * (α 0 : ℂ) * ((φ (a, b, c) + φ (a, b, c + 1)) / 2) ∧
    (discreteGrad D *ᵥ φ) (1, (a, b, c)) = (h⁻¹ : ℂ) * (φ (a, b + 1, c) - φ (a, b, c)) +
      Complex.I * (α 1 : ℂ) * ((φ (a, b, c) + φ (a, b + 1, c)) / 2) ∧
    (discreteGrad D *ᵥ φ) (2, (a, b, c)) = (h⁻¹ : ℂ) * (φ (a + 1, b, c) - φ (a, b, c)) +
      Complex.I * (α 2 : ℂ) * ((φ (a, b, c) + φ (a + 1, b, c)) / 2) := by
  have hd : ∀ (v : Fin N → ℂ) i, ((diffMat1D N).map Complex.ofReal *ᵥ v) i = v (i + 1) - v i :=
    fun v i ↦ by rw [map_ofReal_mulVec, diffMat1D_mulVec, diffMat1D_mulVec]; apply Complex.ext <;>
      simp
  have ha : ∀ (v : Fin N → ℂ) i, ((avgMat1D N).map Complex.ofReal *ᵥ v) i =
      (v i + v (i + 1)) / 2 := fun v i ↦ by
    rw [map_ofReal_mulVec, avgMat1D_mulVec, avgMat1D_mulVec]; apply Complex.ext <;> simp
  obtain ⟨k0, k1, k2⟩ := diagKron3_map_ofReal_mulVec (fun _ ↦ h⁻¹ • diffMat1D N) φ a b c
  obtain ⟨l0, l1, l2⟩ := diagKron3_map_ofReal_mulVec (fun m ↦ α m • avgMat1D N) φ a b c
  simp only [discreteGrad_mulVec, dOp_def, kOp_eq_diagKron3, lOp_eq_diagKron3, Matrix.add_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k0, k1, k2, l0, l1, l2,
    map_ofReal_smul_mat, Complex.ofReal_inv, hd, ha]; exact ⟨by ring, by ring, by ring⟩
/-- Component `0` action of 2nd-order `\mathcal{CURL}_{\mathrm{k}}` (y-avg `u₂`, z-avg `u₁`). -/
theorem discreteCurl_dOp_diffMat1D_mulVec_zero (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ)
    (u : VecGrid3D N → ℂ) (a b c : Fin N) :
    (discreteCurl (dOp (diffMat1D N) (avgMat1D N) h α) *ᵥ u) (0, (a, b, c)) =
      (h⁻¹ : ℂ) * (u (2, (a, b + 1, c)) - u (2, (a, b, c))) -
        (h⁻¹ : ℂ) * (u (1, (a + 1, b, c)) - u (1, (a, b, c))) +
      Complex.I * ((α 1 : ℂ) * ((u (2, (a, b, c)) + u (2, (a, b + 1, c))) / 2) -
        (α 2 : ℂ) * ((u (1, (a, b, c)) + u (1, (a + 1, b, c))) / 2)) := by
  rw [discreteCurl_mulVec_zero, ← discreteGrad_mulVec, ← discreteGrad_mulVec,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (2, q)) a b c).2.1,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (1, q)) a b c).2.2]; ring
/-- Component `1` action of 2nd-order `\mathcal{CURL}_{\mathrm{k}}`. -/
theorem discreteCurl_dOp_diffMat1D_mulVec_one (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ)
    (u : VecGrid3D N → ℂ) (a b c : Fin N) :
    (discreteCurl (dOp (diffMat1D N) (avgMat1D N) h α) *ᵥ u) (1, (a, b, c)) =
      (h⁻¹ : ℂ) * (u (0, (a + 1, b, c)) - u (0, (a, b, c))) -
        (h⁻¹ : ℂ) * (u (2, (a, b, c + 1)) - u (2, (a, b, c))) +
      Complex.I * ((α 2 : ℂ) * ((u (0, (a, b, c)) + u (0, (a + 1, b, c))) / 2) -
        (α 0 : ℂ) * ((u (2, (a, b, c)) + u (2, (a, b, c + 1))) / 2)) := by
  have h1 : ∀ (D : Fin 3 → Matrix (Grid3D N) (Grid3D N) ℂ),
      (discreteCurl D *ᵥ u) (1, (a, b, c)) =
      (D 2 *ᵥ fun y ↦ u (0, y)) (a, b, c) - (D 0 *ᵥ fun y ↦ u (2, y)) (a, b, c) := fun D ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      discreteCurl_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, neg_mul,
      Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero]; ring
  rw [h1, ← discreteGrad_mulVec, ← discreteGrad_mulVec,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (0, q)) a b c).2.2,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (2, q)) a b c).1]; ring
/-- Component `2` action of 2nd-order `\mathcal{CURL}_{\mathrm{k}}`. -/
theorem discreteCurl_dOp_diffMat1D_mulVec_two (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ)
    (u : VecGrid3D N → ℂ) (a b c : Fin N) :
    (discreteCurl (dOp (diffMat1D N) (avgMat1D N) h α) *ᵥ u) (2, (a, b, c)) =
      (h⁻¹ : ℂ) * (u (1, (a, b, c + 1)) - u (1, (a, b, c))) -
        (h⁻¹ : ℂ) * (u (0, (a, b + 1, c)) - u (0, (a, b, c))) +
      Complex.I * ((α 0 : ℂ) * ((u (1, (a, b, c)) + u (1, (a, b, c + 1))) / 2) -
        (α 1 : ℂ) * ((u (0, (a, b, c)) + u (0, (a, b + 1, c))) / 2)) := by
  have h2 : ∀ (D : Fin 3 → Matrix (Grid3D N) (Grid3D N) ℂ),
      (discreteCurl D *ᵥ u) (2, (a, b, c)) =
      (D 0 *ᵥ fun y ↦ u (1, y)) (a, b, c) - (D 1 *ᵥ fun y ↦ u (0, y)) (a, b, c) := fun D ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      discreteCurl_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, neg_mul,
      Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero]; ring
  rw [h2, ← discreteGrad_mulVec, ← discreteGrad_mulVec,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (1, q)) a b c).1,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ u (0, q)) a b c).2.1]; ring
/-- Entrywise action of the 2nd-order shifted divergence `\mathcal{DIV}_{\mathrm{k}}`. -/
theorem discreteDiv_dOp_diffMat1D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ)
    (v : VecGrid3D N → ℂ) (a b c : Fin N) :
    (discreteDiv (dOp (diffMat1D N) (avgMat1D N) h α) *ᵥ v) (a, b, c) =
      (h⁻¹ : ℂ) * (v (0, (a, b, c + 1)) - v (0, (a, b, c))) +
      (h⁻¹ : ℂ) * (v (1, (a, b + 1, c)) - v (1, (a, b, c))) +
      (h⁻¹ : ℂ) * (v (2, (a + 1, b, c)) - v (2, (a, b, c))) +
      Complex.I * ((α 0 : ℂ) * ((v (0, (a, b, c)) + v (0, (a, b, c + 1))) / 2) +
        (α 1 : ℂ) * ((v (1, (a, b, c)) + v (1, (a, b + 1, c))) / 2) +
        (α 2 : ℂ) * ((v (2, (a, b, c)) + v (2, (a + 1, b, c))) / 2)) := by
  rw [discreteDiv_mulVec, Fin.sum_univ_three, ← discreteGrad_mulVec, ← discreteGrad_mulVec,
    ← discreteGrad_mulVec, (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ v (0, q)) a b c).1,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ v (1, q)) a b c).2.1,
    (discreteGrad_dOp_diffMat1D_mulVec N h α (fun q ↦ v (2, q)) a b c).2.2]; ring
/-- Replacing the `(0, 1)` z-averaging block of `discreteCurl` by y-averaging on `N = 3` breaks
`discreteDiv D * curlPaper = 0` whenever `h ≠ 0` and `α 2 ≠ 0`. -/
theorem erratum_sec412_interp_curl_typo {h : ℝ} (hh : h ≠ 0) {α : Fin 3 → ℝ} (hα : α 2 ≠ 0) :
    let D := dOp (diffMat1D 3) (avgMat1D 3) h α
    let Ly : Matrix (Grid3D 3) (Grid3D 3) ℂ := ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
      ((α 2 • avgMat1D 3) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))).map Complex.ofReal
    let D01Paper : Matrix (Grid3D 3) (Grid3D 3) ℂ :=
      -((kOp (diffMat1D 3) h 2).map Complex.ofReal + Complex.I • Ly)
    let curlPaper : Matrix (VecGrid3D 3) (VecGrid3D 3) ℂ := Matrix.of fun (c₁, x) (c₂, y) ↦
      if c₁ = 0 ∧ c₂ = 1 then D01Paper x y else discreteCurl D (c₁, x) (c₂, y)
    discreteDiv D * curlPaper ≠ 0 := by
  intro D Ly D01Paper curlPaper h0
  let E : Matrix (VecGrid3D 3) (VecGrid3D 3) ℂ := Matrix.of fun (c₁, x) (c₂, y) ↦
    if c₁ = 0 ∧ c₂ = 1 then Complex.I * ((lOp (avgMat1D 3) α 2 x y : ℂ) - Ly x y) else 0
  have hdecomp : curlPaper = discreteCurl D + E := by
    ext ⟨c₁, x⟩ ⟨c₂, y⟩; by_cases hc : c₁ = 0 ∧ c₂ = 1
    · rcases hc with ⟨rfl, rfl⟩
      simp only [curlPaper, D01Paper, E, D, Matrix.of_apply, Matrix.add_apply, and_self,
        ↓reduceIte, discreteCurl_apply, Fin.val_zero, Fin.val_one, dOp_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring
    · simp [curlPaper, E, hc]
  have hD_div := discreteDiv_dOp_mul_discreteCurl_eq_zero (diffVec1D 3) (avgVec1D 3) h α
  rw [← diffMat1D_def, ← avgMat1D_def] at hD_div
  have hent := congrFun (congrFun h0 (2, 0, 2)) (1, (0, 0, 0))
  rw [hdecomp, Matrix.mul_add, hD_div, zero_add, Matrix.mul_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three] at hent
  simp only [E, discreteDiv_apply, Matrix.of_apply, Fin.reduceEq, and_true, ↓reduceIte,
    mul_zero, Finset.sum_const_zero, add_zero] at hent
  rw [Finset.sum_eq_single (2, 0, 0) (fun ⟨a, b, c⟩ _ hz ↦ by
    by_cases hab : a = 2 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp [Ly, lOp_two, show c ≠ 0 from fun hc ↦ hz (by subst hc; rfl)]
    · rw [show D 0 (2, 0, 2) (a, b, c) = 0 by
        simp only [D, dOp_apply, kOp_zero, lOp_zero, Matrix.smul_apply, Matrix.kronecker_apply,
          Matrix.one_apply]; split_ifs <;> simp_all, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at hent
  have hval : D 0 (2, 0, 2) (2, 0, 0) * (Complex.I *
      ((lOp (avgMat1D 3) α 2 (2, 0, 0) (0, 0, 0) : ℂ) - Ly (2, 0, 0) (0, 0, 0))) =
      Complex.I * ((α 2 : ℂ) / 2) * ((h⁻¹ : ℂ) + Complex.I * (α 0 : ℂ) / 2) := by
    simp only [D, Ly, dOp_apply, kOp_zero, lOp_zero, lOp_two, Matrix.map_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.reduceEq,
      ↓reduceIte, diffMat1D_apply, avgMat1D_apply, show (0 - 2 : Fin 3) = 1 by decide,
      diffVec1D_apply, avgVec1D_apply, Fin.val_one]; norm_num; ring
  rw [hval] at hent
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hα) two_ne_zero))
    (fun hc ↦ inv_ne_zero hh (by simpa [← Complex.ofReal_inv] using congrArg Complex.re hc)) hent

/-! ### 3. Derived Operators, Adjoint Commutativity, Laplacians, and Remark 4.6 (`α = 0`) -/

section DerivedAndLaplacian
variable {ι : Type*}
section
variable (D : Fin 3 → Matrix ι ι ℂ)
/-- Derived gradient `\widetilde{\mathcal{GRAD}} = -\mathcal{DIV}'`. -/
def derivedGrad : Matrix (Fin 3 × ι) ι ℂ := -(discreteDiv D)ᴴ
theorem derivedGrad_def : derivedGrad D = -(discreteDiv D)ᴴ := by rfl
@[simp, grind =] theorem derivedGrad_apply (c : Fin 3) (x y : ι) :
    derivedGrad D (c, x) y = -(D c)ᴴ x y := by rfl
/-- Derived curl `\widetilde{\mathcal{CURL}} = \mathcal{CURL}'`. -/
def derivedCurl : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ := (discreteCurl D)ᴴ
theorem derivedCurl_def : derivedCurl D = (discreteCurl D)ᴴ := by rfl
@[simp, grind =] theorem derivedCurl_apply (c₁ c₂ : Fin 3) (x y : ι) :
    derivedCurl D (c₁, x) (c₂, y) = (discreteCurl D)ᴴ (c₁, x) (c₂, y) := by rfl
/-- Derived divergence `\widetilde{\mathcal{DIV}} = -\mathcal{GRAD}'`. -/
def derivedDiv : Matrix ι (Fin 3 × ι) ℂ := -(discreteGrad D)ᴴ
theorem derivedDiv_def : derivedDiv D = -(discreteGrad D)ᴴ := by rfl
@[simp, grind =] theorem derivedDiv_apply (x c y) : derivedDiv D x (c, y) = -(D c)ᴴ x y := by rfl
end
section
variable [Fintype ι]
theorem derivedCurl_mul_derivedGrad_eq_zero {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * D j = D j * D i) : derivedCurl D * derivedGrad D = 0 := by
  rw [derivedCurl_def, derivedGrad_def, Matrix.mul_neg, ← Matrix.conjTranspose_mul,
    discreteDiv_mul_discreteCurl_eq_zero hcomm, Matrix.conjTranspose_zero, neg_zero]
theorem derivedDiv_mul_derivedCurl_eq_zero {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * D j = D j * D i) : derivedDiv D * derivedCurl D = 0 := by
  rw [derivedDiv_def, derivedCurl_def, Matrix.neg_mul, ← Matrix.conjTranspose_mul,
    discreteCurl_mul_discreteGrad_eq_zero hcomm, Matrix.conjTranspose_zero, neg_zero]
section
variable [DecidableEq ι] (D : Fin 3 → Matrix ι ι ℂ)
/-- Adjoint inner-product relations for `discreteGrad`/`Curl`/`Div` on `EuclideanSpace`. -/
theorem inner_toEuclideanLin_discreteGrad (x : EuclideanSpace ℂ ι)
    (y : EuclideanSpace ℂ (Fin 3 × ι)) : inner ℂ ((discreteGrad D).toEuclideanLin x) y =
      -inner ℂ x ((derivedDiv D).toEuclideanLin y) := by
  rw [derivedDiv_def, map_neg, LinearMap.neg_apply, inner_neg_right,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, neg_neg]
theorem inner_toEuclideanLin_discreteCurl (x y : EuclideanSpace ℂ (Fin 3 × ι)) :
    inner ℂ ((discreteCurl D).toEuclideanLin x) y =
      inner ℂ x ((derivedCurl D).toEuclideanLin y) := by
  rw [derivedCurl_def, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
theorem inner_toEuclideanLin_discreteDiv (x : EuclideanSpace ℂ (Fin 3 × ι))
    (y : EuclideanSpace ℂ ι) : inner ℂ ((discreteDiv D).toEuclideanLin x) y =
      -inner ℂ x ((derivedGrad D).toEuclideanLin y) := by
  rw [derivedGrad_def, map_neg, LinearMap.neg_apply, inner_neg_right,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, neg_neg]
end
section
variable (D : Fin 3 → Matrix ι ι ℂ)
/-- Discrete vector Laplacian `\vec L_{\mathrm{k}}`. -/
def vecLaplacian : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  discreteCurl D * derivedCurl D - derivedGrad D * discreteDiv D
theorem vecLaplacian_def :
    vecLaplacian D = discreteCurl D * derivedCurl D - derivedGrad D * discreteDiv D := by rfl
@[simp, grind =] theorem vecLaplacian_apply (p q : Fin 3 × ι) : vecLaplacian D p q =
    (discreteCurl D * derivedCurl D) p q - (derivedGrad D * discreteDiv D) p q := by rfl
theorem vecLaplacian_eq :
    vecLaplacian D = discreteCurl D * (discreteCurl D)ᴴ + (discreteDiv D)ᴴ * discreteDiv D := by
  rw [vecLaplacian_def, derivedCurl_def, derivedGrad_def, Matrix.neg_mul, sub_neg_eq_add]
/-- Discrete scalar Laplacian `L_{\mathrm{k}}`. -/
def scalarLaplacian : Matrix ι ι ℂ := -(discreteDiv D * derivedGrad D)
theorem scalarLaplacian_def : scalarLaplacian D = -(discreteDiv D * derivedGrad D) := by rfl
@[simp, grind =] theorem scalarLaplacian_apply (x y : ι) :
    scalarLaplacian D x y = -(discreteDiv D * derivedGrad D) x y := by rfl
theorem scalarLaplacian_eq : scalarLaplacian D = discreteDiv D * (discreteDiv D)ᴴ := by
  rw [scalarLaplacian_def, derivedGrad_def, Matrix.mul_neg, neg_neg]
theorem scalarLaplacian_eq_sum : scalarLaplacian D = ∑ c : Fin 3, D c * (D c)ᴴ := by
  rw [scalarLaplacian_eq]; ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
end
/-- Block-entrywise formula for `discreteCurl D * (discreteCurl D)ᴴ`. -/
theorem curl_mul_curl_conjTranspose_apply (D : Fin 3 → Matrix ι ι ℂ) (c₁ c₂ : Fin 3) (x y : ι) :
    (discreteCurl D * (discreteCurl D)ᴴ) (c₁, x) (c₂, y) = match c₁.val, c₂.val with
      | 0, 0 => (D 1 * (D 1)ᴴ + D 2 * (D 2)ᴴ) x y
      | 1, 1 => (D 0 * (D 0)ᴴ + D 2 * (D 2)ᴴ) x y
      | 2, 2 => (D 0 * (D 0)ᴴ + D 1 * (D 1)ᴴ) x y | _, _ => -(D c₂ * (D c₁)ᴴ) x y := by
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, add_comm]
/-- Block-entrywise formula for `(discreteDiv D)ᴴ * discreteDiv D`. -/
theorem div_conjTranspose_mul_div_apply (D : Fin 3 → Matrix ι ι ℂ) (c₁ c₂ : Fin 3) (x y : ι) :
    ((discreteDiv D)ᴴ * discreteDiv D) (c₁, x) (c₂, y) = ((D c₁)ᴴ * D c₂) x y := by
  simp [Matrix.mul_apply]
/-- Factorization `vecLaplacian D = 1 ⊗ₖ scalarLaplacian D`. -/
theorem vecLaplacian_eq_one_kronecker_scalarLaplacian {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i) :
    vecLaplacian D = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ scalarLaplacian D := by
  rw [vecLaplacian_eq]; ext ⟨c₁, x⟩ ⟨c₂, y⟩
  rw [Matrix.add_apply, curl_mul_curl_conjTranspose_apply, div_conjTranspose_mul_div_apply,
    Matrix.kronecker_apply, Matrix.one_apply, scalarLaplacian_eq_sum, Matrix.sum_apply,
    Fin.sum_univ_three]
  fin_cases c₁ <;> fin_cases c₂ <;> dsimp only <;> simp [hcomm _ _] <;> abel
theorem vecLaplacian_apply_of_commute {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i) (c₁ c₂ : Fin 3) (x y : ι) :
    vecLaplacian D (c₁, x) (c₂, y) = if c₁ = c₂ then scalarLaplacian D x y else 0 := by
  rw [vecLaplacian_eq_one_kronecker_scalarLaplacian hcomm, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
private lemma re_star_dotProduct_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private lemma sum_norm_sq_eq_zero_iff {α : Type*} [Fintype α] (v : α → ℂ) :
    ∑ i : α, ‖v i‖ ^ 2 = 0 ↔ v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]; simp
private lemma dot_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) :
    star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
private lemma dot_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
private lemma mem_ker_iff_mulVec [DecidableEq ι] {ι' : Type*} (M : Matrix ι' ι ℂ)
    (x : EuclideanSpace ℂ ι) : x ∈ LinearMap.ker M.toEuclideanLin ↔ M *ᵥ x.ofLp = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩
private lemma ker_mul_conjTranspose_self_eq [DecidableEq ι] {ι' : Type*} [Fintype ι']
    (M : Matrix ι ι' ℂ) :
    LinearMap.ker (M * Mᴴ).toEuclideanLin = LinearMap.ker Mᴴ.toEuclideanLin := by
  ext x; rw [mem_ker_iff_mulVec, mem_ker_iff_mulVec]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdot : (star x.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ x.ofLp)).re = 0 := by simp [h]
    rwa [dot_mul_conjTranspose_self, re_star_dotProduct_self, sum_norm_sq_eq_zero_iff] at hdot
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
/-- The kernel of `vecLaplacian D` is the discrete harmonic space `ker (curlᴴ) ∩ ker (div)`. -/
theorem ker_vecLaplacian_eq_inf [DecidableEq ι] (D : Fin 3 → Matrix ι ι ℂ) :
    LinearMap.ker (vecLaplacian D).toEuclideanLin =
      LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv D).toEuclideanLin := by
  ext x; rw [Submodule.mem_inf, mem_ker_iff_mulVec, mem_ker_iff_mulVec, mem_ker_iff_mulVec,
    vecLaplacian_eq]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hdot : (star x.ofLp ⬝ᵥ ((discreteCurl D * (discreteCurl D)ᴴ +
        (discreteDiv D)ᴴ * discreteDiv D) *ᵥ x.ofLp)).re = 0 := by simp [h]
    rw [Matrix.add_mulVec, dotProduct_add, dot_mul_conjTranspose_self, dot_conjTranspose_mul_self,
      Complex.add_re, re_star_dotProduct_self, re_star_dotProduct_self] at hdot
    have hs1 : 0 ≤ ∑ i, ‖((discreteCurl D)ᴴ *ᵥ x.ofLp) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ i, ‖(discreteDiv D *ᵥ x.ofLp) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨(sum_norm_sq_eq_zero_iff _).mp (by linarith),
      (sum_norm_sq_eq_zero_iff _).mp (by linarith)⟩
  · rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
/-- Dimension identity `dim H = 3 * dim ker (divᴴ)` when `D i` commutes with `(D j)ᴴ`. -/
theorem finrank_ker_harmonic_eq_three_mul_finrank_ker_div_adjoint [DecidableEq ι]
    {D : Fin 3 → Matrix ι ι ℂ} (hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i) :
    Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv D).toEuclideanLin) =
      3 * Module.finrank ℂ ↥(LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin) := by
  rw [← ker_vecLaplacian_eq_inf D, vecLaplacian_eq_one_kronecker_scalarLaplacian hcomm,
    scalarLaplacian_eq]; set M := discreteDiv D * (discreteDiv D)ᴴ
  have hker_block : ∀ x : EuclideanSpace ℂ (Fin 3 × ι),
      x ∈ LinearMap.ker ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ M).toEuclideanLin ↔
        ∀ c : Fin 3, WithLp.toLp 2 (fun i ↦ x (c, i)) ∈ LinearMap.ker M.toEuclideanLin := by
    intro x; simp only [mem_ker_iff_mulVec, funext_iff, Prod.forall, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Pi.zero_apply]
    have hsum : ∀ c i, (∑ c', ∑ j, if c = c' then M i j * x.ofLp (c', j) else 0) =
        ∑ j, M i j * x.ofLp (c, j) := fun c i ↦ by
      rw [Finset.sum_eq_single c (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
        (fun hc ↦ absurd (Finset.mem_univ _) hc)]; simp
    exact ⟨fun h c i ↦ hsum c i ▸ h c i, fun h c i ↦ (hsum c i).symm ▸ h c i⟩
  let e : ↥(LinearMap.ker ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ M).toEuclideanLin) ≃ₗ[ℂ]
      (Fin 3 → ↥(LinearMap.ker M.toEuclideanLin)) :=
    { toFun := fun x c ↦ ⟨WithLp.toLp 2 (fun i ↦ x.1 (c, i)), (hker_block x.1).mp x.2 c⟩
      invFun := fun f ↦
        ⟨WithLp.toLp 2 (fun p : Fin 3 × ι ↦ (f p.1).1 p.2), (hker_block _).mpr fun c ↦ (f c).2⟩
      map_add' := fun _ _ ↦ by ext _ _; rfl, map_smul' := fun _ _ ↦ by ext _ _; rfl
      left_inv := fun _ ↦ by ext ⟨_, _⟩; rfl, right_inv := fun _ ↦ by ext _ _; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ker_mul_conjTranspose_self_eq (discreteDiv D)]
end
end DerivedAndLaplacian

/-- Row-circulant transpose commutativity. -/
theorem rowCirculant_mul_transpose_comm {R : Type*} [CommSemiring R] {N : ℕ} (a b : Fin N → R) :
    Matrix.rowCirculant a * (Matrix.rowCirculant b)ᵀ =
      (Matrix.rowCirculant b)ᵀ * Matrix.rowCirculant a := by
  cases N with | zero => ext i; exact Fin.elim0 i | succ _ =>
    rw [show (Matrix.rowCirculant b)ᵀ = Matrix.rowCirculant (fun k ↦ b (-k)) by
      ext i j; simp [Matrix.rowCirculant_apply]]; exact Matrix.rowCirculant_mul_comm a _
theorem rowCirculant_mul_conjTranspose_comm {R : Type*} [CommSemiring R] [StarRing R] {N : ℕ}
    (a b : Fin N → R) : Matrix.rowCirculant a * (Matrix.rowCirculant b)ᴴ =
      (Matrix.rowCirculant b)ᴴ * Matrix.rowCirculant a := by
  cases N with | zero => ext i; exact Fin.elim0 i | succ _ =>
    rw [show (Matrix.rowCirculant b)ᴴ = Matrix.rowCirculant (fun k ↦ star (b (-k))) by
      ext i j; simp [Matrix.rowCirculant_apply]]; exact Matrix.rowCirculant_mul_comm a _
private lemma smul_mul_transpose_smul_comm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : A * Bᵀ = Bᵀ * A) (a b : ℝ) : (a • A) * (b • B)ᵀ = (b • B)ᵀ * (a • A) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    h, smul_comm]
private lemma map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by ext _ _; simp

section TransposeAndHarmonicZero
variable {N : ℕ}
theorem kOp_mul_transpose_comm {D₁ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₁ * D₁ᵀ = D₁ᵀ * D₁)
    (h : ℝ) (i j : Fin 3) : kOp D₁ h i * (kOp D₁ h j)ᵀ = (kOp D₁ h j)ᵀ * kOp D₁ h i := by
  rw [kOp_eq_diagKron3, kOp_eq_diagKron3, diagKron3_transpose]
  exact diagKron3_comm _ _ (fun _ _ ↦ smul_mul_transpose_smul_comm hcomm h⁻¹ h⁻¹) i j
theorem lOp_mul_transpose_comm {D₀ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₀ * D₀ᵀ = D₀ᵀ * D₀)
    (α : Fin 3 → ℝ) (i j : Fin 3) : lOp D₀ α i * (lOp D₀ α j)ᵀ = (lOp D₀ α j)ᵀ * lOp D₀ α i := by
  rw [lOp_eq_diagKron3, lOp_eq_diagKron3, diagKron3_transpose]
  exact diagKron3_comm _ _ (fun a b ↦ smul_mul_transpose_smul_comm hcomm (α a) (α b)) i j
theorem kOp_mul_lOp_transpose_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ}
    (hcomm : D₁ * D₀ᵀ = D₀ᵀ * D₁) (h : ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    kOp D₁ h i * (lOp D₀ α j)ᵀ = (lOp D₀ α j)ᵀ * kOp D₁ h i := by
  rw [kOp_eq_diagKron3, lOp_eq_diagKron3, diagKron3_transpose]
  exact diagKron3_comm _ _ (fun _ b ↦ smul_mul_transpose_smul_comm hcomm h⁻¹ (α b)) i j
/-- General-lattice `dHatOp` conjugate-transpose commutativity. -/
theorem dHatOp_mul_conjTranspose_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : D₁ * D₁ᵀ = D₁ᵀ * D₁) (h₀ : D₀ * D₀ᵀ = D₀ᵀ * D₀) (h₁₀ : D₁ * D₀ᵀ = D₀ᵀ * D₁)
    (h : ℝ) (α : Fin 3 → ℝ) (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dHatOp D₁ D₀ h α Bmat i * (dHatOp D₁ D₀ h α Bmat j)ᴴ =
      (dHatOp D₁ D₀ h α Bmat j)ᴴ * dHatOp D₁ D₀ h α Bmat i := by
  have hK : kHatOp D₁ h Bmat i * (kHatOp D₁ h Bmat j)ᵀ =
      (kHatOp D₁ h Bmat j)ᵀ * kHatOp D₁ h Bmat i := by
    simp only [kHatOp_def, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [kOp_mul_transpose_comm h₁ h s r, smul_comm]
  have hKL : kHatOp D₁ h Bmat i * (lOp D₀ α j)ᵀ = (lOp D₀ α j)ᵀ * kHatOp D₁ h Bmat i := by
    simp only [kHatOp_def, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [kOp_mul_lOp_transpose_comm h₁₀ h α r j]
  have hLK : lOp D₀ α i * (kHatOp D₁ h Bmat j)ᵀ = (kHatOp D₁ h Bmat j)ᵀ * lOp D₀ α i := by
    simp only [kHatOp_def, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (Bmat r j • ·) ?_
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose
      (kOp_mul_lOp_transpose_comm h₁₀ h α r i)
  simp only [dHatOp_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, map_ofReal_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, ← map_ofReal_mul, hK, lOp_mul_transpose_comm h₀ α i j, hKL, hLK, smul_add,
    smul_smul, mul_comm]; abel
/-- Simple-lattice `dOp` blocks commute with conjugate-transposes. -/
theorem dOp_mul_conjTranspose_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ} (h₁ : D₁ * D₁ᵀ = D₁ᵀ * D₁)
    (h₀ : D₀ * D₀ᵀ = D₀ᵀ * D₀) (h₁₀ : D₁ * D₀ᵀ = D₀ᵀ * D₁) (h : ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    dOp D₁ D₀ h α i * (dOp D₁ D₀ h α j)ᴴ = (dOp D₁ D₀ h α j)ᴴ * dOp D₁ D₀ h α i := by
  simpa only [dHatOp_one] using dHatOp_mul_conjTranspose_comm h₁ h₀ h₁₀ h α 1 i j
theorem dHatOp_rowCirculant_mul_conjTranspose_comm (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat i *
        (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat j)ᴴ =
      (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat j)ᴴ *
        dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat i :=
  dHatOp_mul_conjTranspose_comm (rowCirculant_mul_transpose_comm v₁ v₁)
    (rowCirculant_mul_transpose_comm v₀ v₀) (rowCirculant_mul_transpose_comm v₁ v₀) h α Bmat i j
theorem dOp_rowCirculant_mul_conjTranspose_comm (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (i j : Fin 3) :
    dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α i *
        (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α j)ᴴ =
      (dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α j)ᴴ *
        dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α i := by
  simpa only [dHatOp_one] using dHatOp_rowCirculant_mul_conjTranspose_comm v₁ v₀ h α 1 i j
private lemma eq_const_of_forall_sub_one_eq [NeZero N] {R : Type*} {f : Fin N → R}
    (hstep : ∀ i : Fin N, f (i - 1) = f i) (i j : Fin N) : f i = f j := by
  have hnat : ∀ n : ℕ, ∀ k : Fin N, f (k - n • (1 : Fin N)) = f k := fun n ↦ by
    induction n with
    | zero => simp | succ n ih => intro k; rw [succ_nsmul, sub_add_eq_sub_sub, hstep, ih]
  have hval : ∀ (a : ℕ) (ha : a < N), a • (1 : Fin N) = ⟨a, ha⟩ := fun a ha ↦ by
    induction a with | zero => ext; simp | succ a ih =>
      rw [succ_nsmul, ih (Nat.lt_of_succ_lt ha)]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt ha]
  have hj : i - ((i - j).val • (1 : Fin N)) = j := by rw [hval (i - j).val (Fin.isLt _)]; simp
  rw [← hj, hnat]
private lemma kOp_diffMat1D_conjTranspose_mulVec (N : ℕ) [NeZero N] (h : ℝ) (φ : Grid3D N → ℂ)
    (a b c : Fin N) :
    (((kOp (diffMat1D N) h 0).map Complex.ofReal)ᴴ *ᵥ φ) (a, b, c) =
      (h⁻¹ : ℂ) * (φ (a, b, c - 1) - φ (a, b, c)) ∧
    (((kOp (diffMat1D N) h 1).map Complex.ofReal)ᴴ *ᵥ φ) (a, b, c) =
      (h⁻¹ : ℂ) * (φ (a, b - 1, c) - φ (a, b, c)) ∧
    (((kOp (diffMat1D N) h 2).map Complex.ofReal)ᴴ *ᵥ φ) (a, b, c) =
      (h⁻¹ : ℂ) * (φ (a - 1, b, c) - φ (a, b, c)) := by
  have hdt : ∀ (v : Fin N → ℂ) i, (((diffMat1D N)ᵀ).map Complex.ofReal *ᵥ v) i =
      v (i - 1) - v i := fun v i ↦ by
    rw [map_ofReal_mulVec, diffMat1D_transpose_mulVec, diffMat1D_transpose_mulVec]
    apply Complex.ext <;> simp
  obtain ⟨k0, k1, k2⟩ := diagKron3_map_ofReal_mulVec (fun _ ↦ h⁻¹ • (diffMat1D N)ᵀ) φ a b c
  simp only [map_ofReal_conjTranspose, kOp_eq_diagKron3, diagKron3_transpose,
    Matrix.transpose_smul, k0, k1, k2, map_ofReal_smul_mat, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_inv, hdt, and_self]
/-- At `α = 0` on a general lattice (`[NeZero N]`, `h ≠ 0`, `IsUnit Bmat`), `ker (divᴴ)` is the
1-dimensional subspace of constant grid functions. -/
theorem ker_discreteDiv_conjTranspose_dHatOp_zero (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    {Bmat : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit Bmat) :
    LinearMap.ker (discreteDiv (dHatOp (diffMat1D N) (avgMat1D N) h 0 Bmat))ᴴ.toEuclideanLin =
      Submodule.span ℂ {WithLp.toLp 2 (fun _ : Grid3D N ↦ (1 : ℂ))} := by
  set D := dHatOp (diffMat1D N) (avgMat1D N) h 0 Bmat
  have hconst_vec : ∀ c : Fin 3,
      ((kOp (diffMat1D N) h c).map Complex.ofReal)ᴴ *ᵥ (fun _ : Grid3D N ↦ (1 : ℂ)) = 0 :=
    fun c ↦ by
      ext ⟨a, b, d⟩; obtain ⟨h0, h1, h2⟩ := kOp_diffMat1D_conjTranspose_mulVec N h
        (fun _ ↦ (1 : ℂ)) a b d
      fin_cases c <;> simp_all
  have hD_eq : ∀ c : Fin 3,
      D c = ∑ j : Fin 3, (Bmat j c : ℂ) • (kOp (diffMat1D N) h j).map Complex.ofReal := fun c ↦ by
    have hl0 : lOp (avgMat1D N) 0 c = 0 := by fin_cases c <;> simp
    dsimp only [D]; rw [dHatOp_def, hl0, Matrix.map_zero Complex.ofReal Complex.ofReal_zero,
      smul_zero, add_zero, kHatOp_def]; ext x y; simp [Matrix.sum_apply]
  ext φ; rw [mem_ker_iff_mulVec, Submodule.mem_span_singleton]; constructor
  · intro hφ
    obtain ⟨Binv, hBinv⟩ := hB.exists_right_inv
    have hDc : ∀ c : Fin 3, (D c)ᴴ *ᵥ φ.ofLp = 0 := fun c ↦ by
      ext x; simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, discreteDiv_apply,
        Pi.zero_apply] using congrFun hφ (c, x)
    have hKc : ∀ j : Fin 3, ((kOp (diffMat1D N) h j).map Complex.ofReal)ᴴ *ᵥ φ.ofLp = 0 :=
      fun j ↦ by
        ext x
        have hsum_id : ∀ r, (∑ c : Fin 3, (Binv c j : ℂ) * (Bmat r c : ℂ)) =
            if r = j then 1 else 0 := fun r ↦ by
          have hr : (∑ c : Fin 3, Binv c j * Bmat r c : ℝ) = if r = j then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
              congrFun (congrFun hBinv r) j
          simpa [Complex.ofReal_sum, apply_ite Complex.ofReal] using congrArg Complex.ofReal hr
        have hDc' : ∀ c, ((D c)ᴴ *ᵥ φ.ofLp) x =
            ∑ r, (Bmat r c : ℂ) * (((kOp (diffMat1D N) h r).map Complex.ofReal)ᴴ *ᵥ φ.ofLp) x :=
          fun c ↦ by
            rw [hD_eq c, Matrix.conjTranspose_sum, Matrix.sum_mulVec, Finset.sum_apply]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        rw [← show ∑ c, (Binv c j : ℂ) * ((D c)ᴴ *ᵥ φ.ofLp) x =
            (((kOp (diffMat1D N) h j).map Complex.ofReal)ᴴ *ᵥ φ.ofLp) x by
          simp_rw [hDc', Finset.mul_sum]; rw [Finset.sum_comm]
          simp_rw [← mul_assoc, ← Finset.sum_mul, hsum_id]; simp]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hDc c, Pi.zero_apply, mul_zero]
    have hinv : (h⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hh)
    have hstep : ∀ a b c : Fin N, φ (a, b, c - 1) = φ (a, b, c) ∧
        φ (a, b - 1, c) = φ (a, b, c) ∧ φ (a - 1, b, c) = φ (a, b, c) := fun a b c ↦ by
      obtain ⟨e0, e1, e2⟩ := kOp_diffMat1D_conjTranspose_mulVec N h φ.ofLp a b c
      rw [congrFun (hKc 0) (a, b, c)] at e0; rw [congrFun (hKc 1) (a, b, c)] at e1
      rw [congrFun (hKc 2) (a, b, c)] at e2
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e0.symm).resolve_left hinv),
        sub_eq_zero.mp ((mul_eq_zero.mp e1.symm).resolve_left hinv),
        sub_eq_zero.mp ((mul_eq_zero.mp e2.symm).resolve_left hinv)⟩
    refine ⟨φ (0, 0, 0), ?_⟩; ext ⟨a, b, c⟩; simp only [PiLp.smul_apply, smul_eq_mul, mul_one]
    exact ((eq_const_of_forall_sub_one_eq (f := fun c' ↦ φ (0, 0, c'))
      (fun c' ↦ (hstep 0 0 c').1) 0 c).trans
      (eq_const_of_forall_sub_one_eq (f := fun b' ↦ φ (0, b', c))
        (fun b' ↦ (hstep 0 b' c).2.1) 0 b)).trans
      (eq_const_of_forall_sub_one_eq (f := fun a' ↦ φ (a', b, c))
        (fun a' ↦ (hstep a' b c).2.2) 0 a)
  · rintro ⟨a, rfl⟩; ext ⟨c, x⟩
    have hx : (D c)ᴴ *ᵥ (a • (fun _ : Grid3D N ↦ (1 : ℂ))) = 0 := by
      rw [Matrix.mulVec_smul, hD_eq c, Matrix.conjTranspose_sum, Matrix.sum_mulVec,
        Finset.sum_eq_zero fun r _ ↦ by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec, hconst_vec r, smul_zero], smul_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hx x
/-- At `α = 0` on a general lattice (`[NeZero N]`, `h ≠ 0`, `IsUnit Bmat`), `dim H = 3`. -/
theorem finrank_harmonic_dHatOp_zero_eq_three (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    {Bmat : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit Bmat) :
    let D := dHatOp (diffMat1D N) (avgMat1D N) h 0 Bmat
    Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
      LinearMap.ker (discreteDiv D).toEuclideanLin) = 3 := by
  intro D
  have hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i := by
    simpa only [D, diffMat1D_def, avgMat1D_def] using
      dHatOp_rowCirculant_mul_conjTranspose_comm (diffVec1D N) (avgVec1D N) h 0 Bmat
  rw [finrank_ker_harmonic_eq_three_mul_finrank_ker_div_adjoint hcomm,
    ker_discreteDiv_conjTranspose_dHatOp_zero N hh hB,
    finrank_span_singleton fun h0 ↦ by
      have h1 := congrFun (congrArg WithLp.ofLp h0) (0, 0, 0); simp at h1]
/-- At `α = 0` on a simple cubic lattice (`[NeZero N]`, `h ≠ 0`), `dim H = 3`. -/
theorem finrank_harmonic_dOp_zero_eq_three (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    let D := dOp (diffMat1D N) (avgMat1D N) h 0
    LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin =
        Submodule.span ℂ {WithLp.toLp 2 (fun _ : Grid3D N ↦ (1 : ℂ))} ∧
      Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv D).toEuclideanLin) = 3 := by
  intro D; have hD : D = dHatOp (diffMat1D N) (avgMat1D N) h 0 1 :=
    funext fun i ↦ (dHatOp_one _ _ _ _ i).symm
  rw [hD]; exact ⟨ker_discreteDiv_conjTranspose_dHatOp_zero N hh isUnit_one,
    finrank_harmonic_dHatOp_zero_eq_three N hh isUnit_one⟩
end TransposeAndHarmonicZero

/-! ### 4. Dielectric Inverse-Permittivity Matrix `M₀` (Section 4.4, lines 802–818) -/

/-- Four-cell harmonic average `4 / (e₁ + e₂ + e₃ + e₄)` of inverse permittivity `ε⁻¹`. -/
noncomputable def harmonicAvgFour (e₁ e₂ e₃ e₄ : ℝ) : ℝ := 4 / (e₁ + e₂ + e₃ + e₄)
theorem harmonicAvgFour_def :
    harmonicAvgFour = fun e₁ e₂ e₃ e₄ ↦ 4 / (e₁ + e₂ + e₃ + e₄) := by rfl
@[simp, grind =] theorem harmonicAvgFour_apply (e₁ e₂ e₃ e₄ : ℝ) :
    harmonicAvgFour e₁ e₂ e₃ e₄ = 4 / (e₁ + e₂ + e₃ + e₄) := by rfl
theorem harmonicAvgFour_const {e : ℝ} (he : e ≠ 0) : harmonicAvgFour e e e e = e⁻¹ := by
  rw [harmonicAvgFour_apply]; field_simp [he]; ring
theorem harmonicAvgFour_pos {e₁ e₂ e₃ e₄ : ℝ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
    (h₄ : 0 < e₄) : 0 < harmonicAvgFour e₁ e₂ e₃ e₄ := by rw [harmonicAvgFour_apply]; positivity
/-- Bounds `harmonicAvgFour ∈ [ε₁⁻¹, ε₀⁻¹]` when each cell permittivity lies in `[ε₀, ε₁]`. -/
theorem harmonicAvgFour_mem_Icc {ε₀ ε₁ e₁ e₂ e₃ e₄ : ℝ} (hε₀ : 0 < ε₀)
    (h₁ : ε₀ ≤ e₁ ∧ e₁ ≤ ε₁) (h₂ : ε₀ ≤ e₂ ∧ e₂ ≤ ε₁)
    (h₃ : ε₀ ≤ e₃ ∧ e₃ ≤ ε₁) (h₄ : ε₀ ≤ e₄ ∧ e₄ ≤ ε₁) :
    ε₁⁻¹ ≤ harmonicAvgFour e₁ e₂ e₃ e₄ ∧ harmonicAvgFour e₁ e₂ e₃ e₄ ≤ ε₀⁻¹ := by
  have hε₁ : 0 < ε₁ := lt_of_lt_of_le hε₀ (h₁.1.trans h₁.2)
  have hsum_pos : 0 < e₁ + e₂ + e₃ + e₄ := by linarith
  rw [harmonicAvgFour_apply]
  exact ⟨by rw [inv_eq_one_div, div_le_div_iff₀ hε₁ hsum_pos]; linarith,
    by rw [inv_eq_one_div, div_le_div_iff₀ hsum_pos hε₀]; linarith⟩

section DielectricGrid
variable {N : ℕ} [NeZero N]
/-- Diagonal entries `β_{ss}` of `M₀` on edge DoFs `s : VecGrid3D N`. -/
noncomputable def edgePermInvDiag (ε : Grid3D N → ℝ) : VecGrid3D N → ℝ
  | (0, (a, b, c)) =>
    harmonicAvgFour (ε (a - 1, b - 1, c)) (ε (a - 1, b, c)) (ε (a, b - 1, c)) (ε (a, b, c))
  | (1, (a, b, c)) =>
    harmonicAvgFour (ε (a - 1, b, c - 1)) (ε (a - 1, b, c)) (ε (a, b, c - 1)) (ε (a, b, c))
  | (2, (a, b, c)) =>
    harmonicAvgFour (ε (a, b - 1, c - 1)) (ε (a, b - 1, c)) (ε (a, b, c - 1)) (ε (a, b, c))
theorem edgePermInvDiag_def (ε : Grid3D N → ℝ) (s : VecGrid3D N) :
    edgePermInvDiag ε s = match s with
      | (0, (a, b, c)) =>
        harmonicAvgFour (ε (a - 1, b - 1, c)) (ε (a - 1, b, c)) (ε (a, b - 1, c)) (ε (a, b, c))
      | (1, (a, b, c)) =>
        harmonicAvgFour (ε (a - 1, b, c - 1)) (ε (a - 1, b, c)) (ε (a, b, c - 1)) (ε (a, b, c))
      | (2, (a, b, c)) =>
        harmonicAvgFour (ε (a, b - 1, c - 1)) (ε (a, b - 1, c)) (ε (a, b, c - 1)) (ε (a, b, c)) :=
  by rcases s with ⟨m, a, b, c⟩; fin_cases m <;> rfl
@[simp, grind =] theorem edgePermInvDiag_zero (ε : Grid3D N → ℝ) (a b c : Fin N) :
    edgePermInvDiag ε (0, (a, b, c)) = harmonicAvgFour (ε (a - 1, b - 1, c)) (ε (a - 1, b, c))
      (ε (a, b - 1, c)) (ε (a, b, c)) := by rfl
@[simp, grind =] theorem edgePermInvDiag_one (ε : Grid3D N → ℝ) (a b c : Fin N) :
    edgePermInvDiag ε (1, (a, b, c)) = harmonicAvgFour (ε (a - 1, b, c - 1)) (ε (a - 1, b, c))
      (ε (a, b, c - 1)) (ε (a, b, c)) := by rfl
@[simp, grind =] theorem edgePermInvDiag_two (ε : Grid3D N → ℝ) (a b c : Fin N) :
    edgePermInvDiag ε (2, (a, b, c)) = harmonicAvgFour (ε (a, b - 1, c - 1)) (ε (a, b - 1, c))
      (ε (a, b, c - 1)) (ε (a, b, c)) := by rfl
theorem edgePermInvDiag_const {e : ℝ} (he : e ≠ 0) (s : VecGrid3D N) :
    edgePermInvDiag (fun _ : Grid3D N ↦ e) s = e⁻¹ := by
  rcases s with ⟨m, a, b, c⟩; fin_cases m <;> exact harmonicAvgFour_const he
/-- Every diagonal entry `edgePermInvDiag εCell s` lies in `[ε₁⁻¹, ε₀⁻¹]`. -/
theorem edgePermInvDiag_mem_Icc {εCell : Grid3D N → ℝ} {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀)
    (hε : ∀ p, ε₀ ≤ εCell p ∧ εCell p ≤ ε₁) (s : VecGrid3D N) :
    ε₁⁻¹ ≤ edgePermInvDiag εCell s ∧ edgePermInvDiag εCell s ≤ ε₀⁻¹ := by
  rcases s with ⟨m, a, b, c⟩; fin_cases m <;>
    exact harmonicAvgFour_mem_Icc hε₀ (hε _) (hε _) (hε _) (hε _)
/-- Diagonal inverse-permittivity matrix `M₀` on edge DoFs. -/
noncomputable def edgePermInvMat (εCell : Grid3D N → ℝ) : Matrix (VecGrid3D N) (VecGrid3D N) ℂ :=
  Matrix.diagonal fun s ↦ (edgePermInvDiag εCell s : ℂ)
theorem edgePermInvMat_def (εCell : Grid3D N → ℝ) :
    edgePermInvMat εCell = Matrix.diagonal fun s ↦ (edgePermInvDiag εCell s : ℂ) := by rfl
@[simp, grind =] theorem edgePermInvMat_apply (εCell : Grid3D N → ℝ) (s t : VecGrid3D N) :
    edgePermInvMat εCell s t = if s = t then (edgePermInvDiag εCell s : ℂ) else 0 := by
  rw [edgePermInvMat_def, Matrix.diagonal_apply]
theorem isHermitian_edgePermInvMat (εCell : Grid3D N → ℝ) :
    (edgePermInvMat εCell).IsHermitian := by
  rw [edgePermInvMat_def, Matrix.isHermitian_diagonal_iff]; intro s; simp [IsSelfAdjoint]
/-- `edgePermInvMat εCell` (`M₀`) is positive definite whenever `∀ p, ε₀ ≤ εCell p` (`0 < ε₀`). -/
theorem posDef_edgePermInvMat {εCell : Grid3D N → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε : ∀ p, ε₀ ≤ εCell p) : (edgePermInvMat εCell).PosDef := by
  rw [edgePermInvMat_def, Matrix.posDef_diagonal_iff]; intro ⟨m, a, b, c⟩
  have hp : ∀ p, 0 < εCell p := fun p ↦ lt_of_lt_of_le hε₀ (hε p)
  exact RCLike.ofReal_pos.mpr (by
    fin_cases m <;> exact harmonicAvgFour_pos (hp _) (hp _) (hp _) (hp _))
end DielectricGrid

/-- For a uniform positive medium `ε₀ ≠ 1`, `edgePermInvDiag` equals `ε₀⁻¹` rather than `ε₀`. -/
theorem erratum_sec44_beta_inverse_typo (N : ℕ) [NeZero N] {ε₀ : ℝ} (hpos : 0 < ε₀)
    (hne : ε₀ ≠ 1) (s : VecGrid3D N) :
    edgePermInvDiag (fun _ : Grid3D N ↦ ε₀) s = ε₀⁻¹ ∧
      edgePermInvDiag (fun _ : Grid3D N ↦ ε₀) s ≠ ε₀ := by
  refine ⟨edgePermInvDiag_const hpos.ne' s, fun heq ↦ hne ?_⟩
  rw [edgePermInvDiag_const hpos.ne' s] at heq
  have := mul_inv_cancel₀ hpos.ne'; nlinarith

end Papers.arxiv_2503_19379
