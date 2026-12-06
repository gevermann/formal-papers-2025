module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican, Martin
   Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
   low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02433.ConstrainedZonotope
public import PaperLib.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Algebra.Order.Star.Real

/-!
# Critical Regions, Second-Order KKT Optimality, and Affine Feedback Laws for CZ-MPC

Formalization of Section 4.1 (Proposition 4.1, Corollary 4.2, Equations (28)–(50)) of
Stefan S. Mihai, Florin Stoican, Martin Mönnigmann, and Bogdan D. Ciubotaru, *Explicit MPC for
the constrained zonotope case with low-rank matrix updates* (`arXiv:2511.02433v2`), strictly
inside `namespace Papers.arxiv_2511_02433`, under standard Lean axioms.

## Main declarations

- **KKT matrices, affine laws, and critical regions (Equations (28)–(45))**:
  `activeRows`, `inactiveRows`, `czMatrixT`, `czMatrixK`, `czKappa1`, `czKappa2`, `czMatrixS`,
  `czVecs`, `czVecsPrintedScalar`, `czMatrixS2`, `czVecs2`, `czOptGenLaw`, `czOptInputLaw`,
  `czDualLaw`, `czCriticalRegionMat`, `czCriticalRegionOffset`, `czCriticalRegionBound`,
  `czCriticalRegionRHS`, `czCriticalRegion`, `czCriticalRegionStrict`, `czMatrixKReduced`,
  `czKappa1Reduced`, `czKappa2Reduced`, `czMatrixSReduced`, `czVecsReduced`,
  `czOptGenLawReduced`, `czOptInputLawReduced`, `czCriticalRegionReduced`,
  `czCriticalRegionStrictReduced`.
- **Second-order KKT condition and pseudoinverse**:
  `secondOrderCond_iff_ker_inter_eq_bot`, `posDef_reducedHessian_iff`,
  `pinv_mul_self_of_mulVec_injective`, `mulVec_pinv_mulVec_eq_of_transpose_mulVec_eq_zero`,
  `exists_mulVec_eq_of_transpose_mulVec_eq_zero`.
- **Proposition 4.1 optimality and uniqueness**:
  `eq_czOptGenLaw_and_czDualLaw_of_strictKKT`, `isStrictKKT_iff_mem_czCriticalRegionStrict`,
  `czLiftedQuadObj_le_of_kkt`, `czLiftedQuadObj_lt_of_secondOrder`, `isMinOn_czLiftedObj_of_kkt`,
  `isMinOn_mpqpObj_of_kkt`, `isMinOn_mpqpObj_of_mem_czCriticalRegion`,
  `eq_czOptGenLaw_of_mem_czCriticalRegionStrict`.
- **Corollary 4.2 and dual-offset discrepancy**:
  `pinv_czMatrixT_eq_transpose_of_inv`, `czFullKKTEq_iff_reduced`,
  `isMinOn_mpqpObj_of_mem_czCriticalRegionReduced`,
  `eq_czOptGenLawReduced_of_mem_czCriticalRegionStrictReduced`,
  `czVecsPrintedScalar_erratum_counterexample`.

## Formalization Notes

- In `arXiv:2511.02433v2` (`main.tex`, Equation (44), line 741), the dual offset vector is
  printed as $s_{(\mathbb{A})} = -T_{(\mathbb{A})}^+
  G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}} K_{(\mathbb{A})}^{-1} \kappa_{1,(\mathbb{A})}
  c_{\mathcal{D}}$, with $c_{\mathcal{D}}$ multiplied on the right of $\kappa_{1,(\mathbb{A})}$
  instead of added inside $\tilde{Q} (G_{\mathcal{D}} K_{(\mathbb{A})}^{-1} \kappa_{1,(\mathbb{A})}
  + c_{\mathcal{D}})$ as required by Equation (46a) (`main.tex:753`). `czVecs`
  implements the repaired offset vector, while `czVecsPrintedScalar` preserves the printed
  scalar formula and `czVecsPrintedScalar_erratum_counterexample` refutes it.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix Convex

/-! ### Row submatrices and KKT matrices (Equations (35)–(45)) -/

section KKTDefinitions

/-- Submatrix $V_{\mathbb{A}}$ formed from the rows of $V$ indexed by `Aset`. -/
def activeRows {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι) : Matrix Aset col ℝ :=
  V.submatrix Subtype.val id
theorem activeRows_def {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι) :
    activeRows V Aset = V.submatrix Subtype.val id := by rfl
@[simp, grind =] theorem activeRows_apply {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι)
    (i : Aset) (j : col) : activeRows V Aset i j = V i.1 j := by rfl

/-- Submatrix $V_{\mathbb{I}}$ formed from the rows of $V$ indexed by the complement `Asetᶜ`. -/
def inactiveRows {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι) :
    Matrix (Asetᶜ : Set ι) col ℝ := V.submatrix Subtype.val id
theorem inactiveRows_def {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι) :
    inactiveRows V Aset = V.submatrix Subtype.val id := by rfl
@[simp, grind =] theorem inactiveRows_apply {ι col : Type*} (V : Matrix ι col ℝ) (Aset : Set ι)
    (i : (Asetᶜ : Set ι)) (j : col) : inactiveRows V Aset i j = V i.1 j := by rfl

/-- Active constraint transpose matrix $T_{(\mathbb{A})} = [F_{\mathcal{D}}^\top \;
Y_{\mathbb{A}}^\top]$. -/
def czMatrixT {D nc A : Type*} (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) : Matrix D (nc ⊕ A) ℝ :=
  fromCols FDᵀ YAᵀ
theorem czMatrixT_def {D nc A : Type*} (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) :
    czMatrixT FD YA = fromCols FDᵀ YAᵀ := by rfl

/-- Reduced KKT matrix $K_{(\mathbb{A})}$. -/
def czMatrixK {D U nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) :
    Matrix (d ⊕ (nc ⊕ A)) D ℝ := fromRows (ZAᵀ * GDᵀ * Qtilde * GD) (fromRows FD YA)
theorem czMatrixK_def {D U nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) :
    czMatrixK GD Qtilde FD YA ZA = fromRows (ZAᵀ * GDᵀ * Qtilde * GD) (fromRows FD YA) := by rfl

/-- Constant right-hand side vector $\kappa_{1,(\mathbb{A})}$. -/
def czKappa1 {D U nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Qtilde : Matrix U U ℝ) (cD : U → ℝ) (θ1D : nc → ℝ) (ZA : Matrix D d ℝ) :
    d ⊕ (nc ⊕ A) → ℝ := Sum.elim (-(ZAᵀ * GDᵀ * Qtilde) *ᵥ cD) (Sum.elim θ1D 1)
theorem czKappa1_def {D U nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Qtilde : Matrix U U ℝ) (cD : U → ℝ) (θ1D : nc → ℝ) (ZA : Matrix D d ℝ) :
    czKappa1 (A := A) GD Qtilde cD θ1D ZA =
      Sum.elim (-(ZAᵀ * GDᵀ * Qtilde) *ᵥ cD) (Sum.elim θ1D 1) := by rfl

/-- State-multiplier matrix $\kappa_{2,(\mathbb{A})}$. -/
def czKappa2 {D U n nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Htilde : Matrix n U ℝ) (θ2D : Matrix nc n ℝ) (ZA : Matrix D d ℝ) : Matrix (d ⊕ (nc ⊕ A)) n ℝ :=
  fromRows (-(ZAᵀ * GDᵀ * Htildeᵀ)) (fromRows θ2D (0 : Matrix A n ℝ))
theorem czKappa2_def {D U n nc A d : Type*} [Fintype D] [Fintype U] (GD : Matrix U D ℝ)
    (Htilde : Matrix n U ℝ) (θ2D : Matrix nc n ℝ) (ZA : Matrix D d ℝ) :
    czKappa2 (A := A) GD Htilde θ2D ZA =
      fromRows (-(ZAᵀ * GDᵀ * Htildeᵀ)) (fromRows θ2D (0 : Matrix A n ℝ)) := by rfl

/-- Dual multiplier sensitivity matrix $S_{(\mathbb{A})}$. -/
noncomputable def czMatrixS {D U n nc A d : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] [Fintype d] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) : Matrix (nc ⊕ A) n ℝ :=
  -Tpinv * GDᵀ * (Qtilde * GD * Kinv * κ2 + Htildeᵀ)
theorem czMatrixS_def {D U n nc A d : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] [Fintype d] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) :
    czMatrixS GD Qtilde Htilde Tpinv Kinv κ2 =
      -Tpinv * GDᵀ * (Qtilde * GD * Kinv * κ2 + Htildeᵀ) := by rfl

/-- Repaired dual multiplier offset vector $s_{(\mathbb{A})}$. -/
noncomputable def czVecs {D U nc A d : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] [Fintype d] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (cD : U → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) : nc ⊕ A → ℝ := (-Tpinv * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ κ1) + cD)
theorem czVecs_def {D U nc A d : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] [Fintype d] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (cD : U → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ) :
    czVecs GD Qtilde cD Tpinv Kinv κ1 = (-Tpinv * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ κ1) + cD) := by
      rfl

/-- Printed scalar-input dual offset $s_{(\mathbb{A})}^{\mathrm{printed}}$
(Equation (44), `main.tex:741`). -/
noncomputable def czVecsPrintedScalar {D nc A d : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [Fintype d] (GD : Matrix (Fin 1) D ℝ) (Qtilde : Matrix (Fin 1) (Fin 1) ℝ) (cD : Fin 1 → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) : nc ⊕ A → ℝ := cD 0 • ((-Tpinv * GDᵀ * Qtilde * GD * Kinv) *ᵥ κ1)
theorem czVecsPrintedScalar_def {D nc A d : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [Fintype d] (GD : Matrix (Fin 1) D ℝ) (Qtilde : Matrix (Fin 1) (Fin 1) ℝ) (cD : Fin 1 → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ) :
    czVecsPrintedScalar GD Qtilde cD Tpinv Kinv κ1 =
      cD 0 • ((-Tpinv * GDᵀ * Qtilde * GD * Kinv) *ᵥ κ1) := by rfl

/-- Submatrix $S_{\mathbb{A}, 2}$ gathering the last $n_{\mathbb{A}}$ rows of $S_{(\mathbb{A})}$. -/
def czMatrixS2 {n nc A : Type*} (SA : Matrix (nc ⊕ A) n ℝ) : Matrix A n ℝ := SA.submatrix Sum.inr id
theorem czMatrixS2_def {n nc A : Type*} (SA : Matrix (nc ⊕ A) n ℝ) :
    czMatrixS2 SA = SA.submatrix Sum.inr id := by rfl

/-- Subvector $s_{\mathbb{A}, 2}$ of active inequality multipliers. -/
def czVecs2 {nc A : Type*} (sA : nc ⊕ A → ℝ) : A → ℝ := sA ∘ Sum.inr
theorem czVecs2_def {nc A : Type*} (sA : nc ⊕ A → ℝ) : czVecs2 sA = sA ∘ Sum.inr := by rfl

/-- Optimal affine generator law $\xi_{(\mathbb{A})}^\star(x_0)$. -/
def czOptGenLaw {D n nc A d : Type*} [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) : D → ℝ := Kinv *ᵥ (κ2 *ᵥ x₀ + κ1)
theorem czOptGenLaw_def {D n nc A d : Type*} [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) :
    czOptGenLaw Kinv κ1 κ2 x₀ = Kinv *ᵥ (κ2 *ᵥ x₀ + κ1) := by rfl

/-- Optimal affine control law $\mathbf{u}_{(\mathbb{A})}^\star(x_0)$. -/
def czOptInputLaw {D U n nc A d : Type*} [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    [Fintype d] (cD : U → ℝ) (GD : Matrix U D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) : U → ℝ :=
  (GD * Kinv * κ2) *ᵥ x₀ + (cD + GD *ᵥ (Kinv *ᵥ κ1))
theorem czOptInputLaw_def {D U n nc A d : Type*} [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    [Fintype d] (cD : U → ℝ) (GD : Matrix U D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) :
    czOptInputLaw cD GD Kinv κ1 κ2 x₀ = (GD * Kinv * κ2) *ᵥ x₀ + (cD + GD *ᵥ (Kinv *ᵥ κ1)) := by rfl

/-- Optimal affine dual multiplier law. -/
def czDualLaw {n nc A : Type*} [Fintype n] (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ)
    (x₀ : n → ℝ) : nc ⊕ A → ℝ := SA *ᵥ x₀ + sA
theorem czDualLaw_def {n nc A : Type*} [Fintype n] (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ)
    (x₀ : n → ℝ) : czDualLaw SA sA x₀ = SA *ᵥ x₀ + sA := by rfl

/-- Critical region half-space left-hand side matrix $L_{(\mathbb{A})}$. -/
def czCriticalRegionMat {D n nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ)
    (SA : Matrix (nc ⊕ A) n ℝ) : Matrix (I ⊕ A) n ℝ := fromRows (YI * Kinv * κ2) (-czMatrixS2 SA)
theorem czCriticalRegionMat_def {D n nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) :
    czCriticalRegionMat YI Kinv κ2 SA = fromRows (YI * Kinv * κ2) (-czMatrixS2 SA) := by rfl

/-- Critical region constant offset vector. -/
def czCriticalRegionOffset {D nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (sA : nc ⊕ A → ℝ) : I ⊕ A → ℝ := Sum.elim ((YI * Kinv) *ᵥ κ1) (-czVecs2 sA)
theorem czCriticalRegionOffset_def {D nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (sA : nc ⊕ A → ℝ) :
    czCriticalRegionOffset YI Kinv κ1 sA = Sum.elim ((YI * Kinv) *ᵥ κ1) (-czVecs2 sA) := by rfl

/-- Critical region upper-bound vector. -/
def czCriticalRegionBound (I A : Type*) : I ⊕ A → ℝ := Sum.elim (1 : I → ℝ) (0 : A → ℝ)
theorem czCriticalRegionBound_def (I A : Type*) :
    czCriticalRegionBound I A = Sum.elim (1 : I → ℝ) (0 : A → ℝ) := by rfl

/-- Shifted critical region right-hand side vector $\ell_{(\mathbb{A})}$. -/
def czCriticalRegionRHS {D nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (sA : nc ⊕ A → ℝ) : I ⊕ A → ℝ :=
  czCriticalRegionBound I A - czCriticalRegionOffset YI Kinv κ1 sA
theorem czCriticalRegionRHS_def {D nc A I d : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (sA : nc ⊕ A → ℝ) : czCriticalRegionRHS YI Kinv κ1 sA =
      czCriticalRegionBound I A - czCriticalRegionOffset YI Kinv κ1 sA := by rfl

/-- Polyhedral critical region $\mathrm{CR}_{(\mathbb{A})}$. -/
def czCriticalRegion {D n nc A I d : Type*} [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) : Set (n → ℝ) :=
  {x₀ | czCriticalRegionMat YI Kinv κ2 SA *ᵥ x₀ + czCriticalRegionOffset YI Kinv κ1 sA ≤
    czCriticalRegionBound I A}
theorem czCriticalRegion_def {D n nc A I d : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ)
    (sA : nc ⊕ A → ℝ) : czCriticalRegion YI Kinv κ1 κ2 SA sA =
      {x₀ | czCriticalRegionMat YI Kinv κ2 SA *ᵥ x₀ + czCriticalRegionOffset YI Kinv κ1 sA ≤
        czCriticalRegionBound I A} := by rfl

/-- Strict-complementarity critical region requiring $\mu_{\mathbb{A}}^\star(x_0) > 0$. -/
def czCriticalRegionStrict {D n nc A I d : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ)
    (sA : nc ⊕ A → ℝ) : Set (n → ℝ) :=
  {x₀ | (∀ i : I, ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i ≤ 1) ∧
    (∀ a : A, 0 < (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) a)}
theorem czCriticalRegionStrict_def {D n nc A I d : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] [Fintype d] (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ)
    (sA : nc ⊕ A → ℝ) : czCriticalRegionStrict YI Kinv κ1 κ2 SA sA =
      {x₀ | (∀ i : I, ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i ≤ 1) ∧
        (∀ a : A, 0 < (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) a)} := by rfl

/-- Reduced KKT matrix $[F_{\mathcal{D}}^\top \; Y_{\mathbb{A}}^\top]^\top$ (Corollary 4.2). -/
def czMatrixKReduced {D nc A : Type*} (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) :
    Matrix (nc ⊕ A) D ℝ := fromRows FD YA
theorem czMatrixKReduced_def {D nc A : Type*} (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) :
    czMatrixKReduced FD YA = fromRows FD YA := by rfl

/-- Reduced constant right-hand side vector (Corollary 4.2). -/
def czKappa1Reduced {nc A : Type*} (θ1D : nc → ℝ) : nc ⊕ A → ℝ := Sum.elim θ1D 1
theorem czKappa1Reduced_def {nc A : Type*} (θ1D : nc → ℝ) :
    czKappa1Reduced (A := A) θ1D = Sum.elim θ1D 1 := by rfl

/-- Reduced state-multiplier right-hand side matrix (Corollary 4.2). -/
def czKappa2Reduced {n nc A : Type*} (θ2D : Matrix nc n ℝ) : Matrix (nc ⊕ A) n ℝ :=
  fromRows θ2D (0 : Matrix A n ℝ)
theorem czKappa2Reduced_def {n nc A : Type*} (θ2D : Matrix nc n ℝ) :
    czKappa2Reduced (A := A) θ2D = fromRows θ2D (0 : Matrix A n ℝ) := by rfl

/-- Reduced dual multiplier sensitivity matrix $S_{(\mathbb{A})}$ (Corollary 4.2). -/
noncomputable def czMatrixSReduced {D U n nc A : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) : Matrix (nc ⊕ A) n ℝ :=
  -Kinvᵀ * GDᵀ * (Qtilde * GD * Kinv * κ2 + Htildeᵀ)
theorem czMatrixSReduced_def {D U n nc A : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) :
    czMatrixSReduced GD Qtilde Htilde Kinv κ2 =
      -Kinvᵀ * GDᵀ * (Qtilde * GD * Kinv * κ2 + Htildeᵀ) := by rfl

/-- Reduced dual multiplier offset vector $s_{(\mathbb{A})}$ (Corollary 4.2). -/
noncomputable def czVecsReduced {D U nc A : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (cD : U → ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ) : nc ⊕ A → ℝ :=
  (-Kinvᵀ * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ κ1) + cD)
theorem czVecsReduced_def {D U nc A : Type*} [Fintype D] [Fintype U] [Fintype nc]
    [Fintype A] (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (cD : U → ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ) :
    czVecsReduced GD Qtilde cD Kinv κ1 =
      (-Kinvᵀ * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ κ1) + cD) := by rfl

/-- Reduced optimal affine generator law $\xi_{(\mathbb{A})}^\star(x_0)$ (Corollary 4.2). -/
def czOptGenLawReduced {D n nc A : Type*} [Fintype n] [Fintype nc] [Fintype A]
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ)
    (x₀ : n → ℝ) : D → ℝ := Kinv *ᵥ (κ2 *ᵥ x₀ + κ1)
theorem czOptGenLawReduced_def {D n nc A : Type*} [Fintype n] [Fintype nc] [Fintype A]
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) (x₀ : n → ℝ) :
    czOptGenLawReduced Kinv κ1 κ2 x₀ = Kinv *ᵥ (κ2 *ᵥ x₀ + κ1) := by rfl

/-- Reduced optimal affine control law $\mathbf{u}_{(\mathbb{A})}^\star(x_0)$ (Corollary 4.2). -/
def czOptInputLawReduced {D U n nc A : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] (cD : U → ℝ) (GD : Matrix U D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ)
    (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) (x₀ : n → ℝ) : U → ℝ :=
  (GD * Kinv * κ2) *ᵥ x₀ + (cD + GD *ᵥ (Kinv *ᵥ κ1))
theorem czOptInputLawReduced_def {D U n nc A : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] (cD : U → ℝ) (GD : Matrix U D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ)
    (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) (x₀ : n → ℝ) :
    czOptInputLawReduced cD GD Kinv κ1 κ2 x₀ =
      (GD * Kinv * κ2) *ᵥ x₀ + (cD + GD *ᵥ (Kinv *ᵥ κ1)) := by rfl

/-- Reduced polyhedral critical region $\mathrm{CR}_{(\mathbb{A})}$ (Corollary 4.2). -/
def czCriticalRegionReduced {D n nc A I : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) : Set (n → ℝ) :=
  {x₀ | fromRows (YI * Kinv * κ2) (-czMatrixS2 SA) *ᵥ x₀ +
    Sum.elim ((YI * Kinv) *ᵥ κ1) (-czVecs2 sA) ≤ czCriticalRegionBound I A}
theorem czCriticalRegionReduced_def {D n nc A I : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    czCriticalRegionReduced YI Kinv κ1 κ2 SA sA =
      {x₀ | fromRows (YI * Kinv * κ2) (-czMatrixS2 SA) *ᵥ x₀ +
        Sum.elim ((YI * Kinv) *ᵥ κ1) (-czVecs2 sA) ≤ czCriticalRegionBound I A} := by rfl

/-- Reduced strict-complementarity critical region requiring $\mu_{\mathbb{A}}^\star(x_0) > 0$
(Corollary 4.2). -/
def czCriticalRegionStrictReduced {D n nc A I : Type*} [Fintype D] [Fintype n] [Fintype nc]
    [Fintype A] (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) : Set (n → ℝ) :=
  {x₀ | (∀ i : I, ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i ≤ 1) ∧
    (∀ a : A, 0 < (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) a)}
theorem czCriticalRegionStrictReduced_def {D n nc A I : Type*} [Fintype D] [Fintype n]
    [Fintype nc] [Fintype A] (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ)
    (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ)
    (sA : nc ⊕ A → ℝ) :
    czCriticalRegionStrictReduced YI Kinv κ1 κ2 SA sA =
      {x₀ | (∀ i : I, ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i ≤ 1) ∧
        (∀ a : A, 0 < (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) a)} := by rfl

attribute [nolint defsWithUnderscore]
  activeRows inactiveRows czMatrixT czMatrixK czKappa1 czKappa2 czMatrixS czVecs
  czVecsPrintedScalar czMatrixS2 czVecs2 czOptGenLaw czOptInputLaw czDualLaw
  czCriticalRegionMat czCriticalRegionOffset czCriticalRegionBound czCriticalRegionRHS
  czCriticalRegion czCriticalRegionStrict czMatrixKReduced czKappa1Reduced czKappa2Reduced
  czMatrixSReduced czVecsReduced czOptGenLawReduced czOptInputLawReduced
  czCriticalRegionReduced czCriticalRegionStrictReduced

end KKTDefinitions

/-! ### Row submatrix action, transpose structure, and critical region geometry -/

section KKTProperties

@[simp, grind =] theorem activeRows_mulVec_apply {ι col : Type*} [Fintype col]
    (V : Matrix ι col ℝ) (Aset : Set ι) (ξ : col → ℝ) (a : Aset) :
    (activeRows V Aset *ᵥ ξ) a = (V *ᵥ ξ) a.1 := by rfl

@[simp, grind =] theorem inactiveRows_mulVec_apply {ι col : Type*} [Fintype col]
    (V : Matrix ι col ℝ) (Aset : Set ι) (ξ : col → ℝ) (i : (Asetᶜ : Set ι)) :
    (inactiveRows V Aset *ᵥ ξ) i = (V *ᵥ ξ) i.1 := by rfl

/-- A vector `V *ᵥ ξ - 1` is nonpositive iff its active and inactive row restrictions are. -/
theorem mulVec_sub_one_le_zero_iff_activeRows_and_inactiveRows {ι col : Type*} [Fintype col]
    (V : Matrix ι col ℝ) (Aset : Set ι) (ξ : col → ℝ) :
    V *ᵥ ξ - 1 ≤ 0 ↔ activeRows V Aset *ᵥ ξ - 1 ≤ 0 ∧ inactiveRows V Aset *ᵥ ξ - 1 ≤ 0 := by
  refine ⟨fun h ↦ ⟨fun a ↦ h a.1, fun i ↦ h i.1⟩, fun ⟨hA, hI⟩ k ↦ ?_⟩
  by_cases hk : k ∈ Aset <;> [exact hA ⟨k, hk⟩; exact hI ⟨k, hk⟩]

@[simp, grind =] theorem czMatrixT_transpose_eq_fromRows {D nc A : Type*} (FD : Matrix nc D ℝ)
    (YA : Matrix A D ℝ) : (czMatrixT FD YA)ᵀ = fromRows FD YA := by
  rw [czMatrixT_def, transpose_fromCols, transpose_transpose, transpose_transpose]

/-- A vector $z$ lies in $\ker T_{(\mathbb{A})}^\top$ iff $F_{\mathcal{D}} z = 0$ and
$Y_{\mathbb{A}} z = 0$. -/
theorem czMatrixT_transpose_mulVec_eq_zero_iff {D nc A : Type*} [Fintype D]
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (z : D → ℝ) :
    (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ FD *ᵥ z = 0 ∧ YA *ᵥ z = 0 := by
  rw [czMatrixT_transpose_eq_fromRows, fromRows_mulVec]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i),
    funext fun a ↦ congr_fun h (Sum.inr a)⟩, fun ⟨hF, hY⟩ ↦ ?_⟩
  ext (i | a) <;> [exact congr_fun hF i; exact congr_fun hY a]

@[simp, grind =] theorem czMatrixT_mulVec_sumElim {D nc A : Type*} [Fintype nc] [Fintype A]
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (lam : nc → ℝ) (muA : A → ℝ) :
    czMatrixT FD YA *ᵥ Sum.elim lam muA = FDᵀ *ᵥ lam + YAᵀ *ᵥ muA := by
  rw [czMatrixT_def, fromCols_mulVec_sumElim]

/-- Left-multiplying Equation (46a) by $Z_{(\mathbb{A})}^\top$ eliminates $\lambda$ and
$\mu_{\mathbb{A}}$ when $F_{\mathcal{D}} Z_{(\mathbb{A})} = 0$ and
$Y_{\mathbb{A}} Z_{(\mathbb{A})} = 0$, yielding Equation (49a). -/
theorem czKKTReducedStationarity_of_stationarity {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [Fintype A]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (x₀ : n → ℝ) (ξ : D → ℝ)
    (lam : nc → ℝ) (muA : A → ℝ) (hF : FD * ZA = 0) (hY : YA * ZA = 0)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0) :
    ZAᵀ *ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) = 0 := by
  have hmul := congrArg (ZAᵀ *ᵥ ·) hstat
  have hFl : ZAᵀ *ᵥ (FDᵀ *ᵥ lam) = 0 := by
    rw [mulVec_mulVec, ← transpose_mul, hF, transpose_zero, zero_mulVec]
  have hYm : ZAᵀ *ᵥ (YAᵀ *ᵥ muA) = 0 := by
    rw [mulVec_mulVec, ← transpose_mul, hY, transpose_zero, zero_mulVec]
  rwa [mulVec_add, mulVec_add, hFl, hYm, add_zero, add_zero, mulVec_zero] at hmul

/-- Equivalence between $K_{(\mathbb{A})} \xi = \kappa_{2,(\mathbb{A})} x_0 +
\kappa_{1,(\mathbb{A})}$ and Equations (49a)–(49c). -/
theorem czMatrixK_mulVec_eq_iff {D U n nc A d : Type*} [Fintype D] [Fintype U] [Fintype n]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ) (YA : Matrix A D ℝ)
    (ZA : Matrix D d ℝ) (x₀ : n → ℝ) (ξ : D → ℝ) :
    czMatrixK GD Qtilde FD YA ZA *ᵥ ξ =
        czKappa2 GD Htilde θ2D ZA *ᵥ x₀ + czKappa1 GD Qtilde cD θ1D ZA ↔
      ZAᵀ *ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) = 0 ∧
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧ YA *ᵥ ξ - 1 = 0 := by
  have htop : (ZAᵀ * GDᵀ * Qtilde * GD) *ᵥ ξ =
      -(ZAᵀ * GDᵀ * Htildeᵀ) *ᵥ x₀ + -(ZAᵀ * GDᵀ * Qtilde) *ᵥ cD ↔
      ZAᵀ *ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) = 0 := by
    simp only [neg_mulVec, Matrix.mul_assoc, mulVec_mulVec, mulVec_add]
    constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢ <;> linarith
  rw [czMatrixK_def, czKappa2_def, czKappa1_def, fromRows_mulVec, fromRows_mulVec,
    fromRows_mulVec, fromRows_mulVec, zero_mulVec, ← htop]; constructor
  · intro h
    have h_inl : (ZAᵀ * GDᵀ * Qtilde * GD) *ᵥ ξ =
        -(ZAᵀ * GDᵀ * Htildeᵀ) *ᵥ x₀ + -(ZAᵀ * GDᵀ * Qtilde) *ᵥ cD :=
      funext fun i ↦ congr_fun h (Sum.inl i)
    have h_mid : FD *ᵥ ξ = θ2D *ᵥ x₀ + θ1D := funext fun i ↦ congr_fun h (Sum.inr (Sum.inl i))
    have h_bot : YA *ᵥ ξ = 1 := funext fun a ↦ by simpa using congr_fun h (Sum.inr (Sum.inr a))
    refine ⟨h_inl, ?_, by rw [h_bot, sub_self]⟩
    ext i; have hi := congr_fun h_mid i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  · rintro ⟨h_inl, h_mid, h_bot⟩; ext (i | (i | a))
    · exact congr_fun h_inl i
    · have hi := congr_fun h_mid i
      simp only [Pi.sub_apply, Pi.zero_apply, Sum.elim_inr, Sum.elim_inl, Pi.add_apply] at hi ⊢
      linarith
    · have ha := congr_fun h_bot a
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, Sum.elim_inr, Pi.add_apply] at ha ⊢
      linarith

/-- When $K_{(\mathbb{A})}$ has two-sided inverse $K_{\mathrm{inv}}$, $K_{(\mathbb{A})} \xi =
\kappa_{2,(\mathbb{A})} x_0 + \kappa_{1,(\mathbb{A})}$ iff $\xi = \mathrm{czOptGenLaw}\;
K_{\mathrm{inv}}\; \kappa_1\; \kappa_2\; x_0$. -/
theorem czOptGenLaw_eq_iff_of_inv {D n nc A d : Type*} [Fintype D] [DecidableEq D] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    {K : Matrix (d ⊕ (nc ⊕ A)) D ℝ} {Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ}
    (hK1 : K * Kinv = 1) (hK2 : Kinv * K = 1)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) (ξ : D → ℝ) :
    K *ᵥ ξ = κ2 *ᵥ x₀ + κ1 ↔ ξ = czOptGenLaw Kinv κ1 κ2 x₀ := by
  rw [czOptGenLaw_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_mulVec, hK1, one_mulVec]⟩
  have hmul := congrArg (Kinv *ᵥ ·) h; rwa [mulVec_mulVec, hK2, one_mulVec] at hmul

/-- Substituting `czOptGenLaw` into $\mathbf{u} = c_{\mathcal{D}} + G_{\mathcal{D}} \xi$ yields
`czOptInputLaw`. -/
theorem czOptInputLaw_eq_add_mulVec_czOptGenLaw {D U n nc A d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (cD : U → ℝ) (GD : Matrix U D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) :
    cD + GD *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ = czOptInputLaw cD GD Kinv κ1 κ2 x₀ := by
  rw [czOptGenLaw_def, czOptInputLaw_def, mulVec_add, mulVec_add, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]; abel

/-- Substituting `czOptGenLawReduced` into $\mathbf{u} = c_{\mathcal{D}} + G_{\mathcal{D}} \xi$
gives `czOptInputLawReduced` (Corollary 4.2). -/
theorem czOptInputLawReduced_eq_add_mulVec_czOptGenLawReduced {D U n nc A : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] (cD : U → ℝ) (GD : Matrix U D ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ) (κ2 : Matrix (nc ⊕ A) n ℝ) (x₀ : n → ℝ) :
    cD + GD *ᵥ czOptGenLawReduced Kinv κ1 κ2 x₀ = czOptInputLawReduced cD GD Kinv κ1 κ2 x₀ := by
  rw [czOptGenLawReduced_def, czOptInputLawReduced_def, mulVec_add, mulVec_add, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]; abel

private lemma mulVec_neg_grad_czOptGenLaw_eq_czDualLaw {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) :
    Tpinv *ᵥ (-((GDᵀ * Qtilde * GD) *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ +
        (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀)) =
      czDualLaw (czMatrixS GD Qtilde Htilde Tpinv Kinv κ2)
        (czVecs GD Qtilde cD Tpinv Kinv κ1) x₀ := by
  rw [mulVec_neg, czOptGenLaw_def, czDualLaw_def, czMatrixS_def, czVecs_def]
  simp only [Matrix.neg_mul, neg_mulVec, mulVec_add, Matrix.mul_add, add_mulVec, Matrix.mul_assoc,
    mulVec_mulVec]
  abel

/-- Recovering the affine dual multiplier law from Equation (46a) when
$T_{\mathrm{pinv}} T_{(\mathbb{A})} = I$. -/
theorem czDualLaw_eq_of_stationarity {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    [Fintype A] [DecidableEq A] [Fintype d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) {Tpinv : Matrix (nc ⊕ A) D ℝ}
    (hTpinv : Tpinv * czMatrixT FD YA = 1) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ)
    (lam : nc → ℝ) (muA : A → ℝ)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ + (GDᵀ * Qtilde) *ᵥ cD +
      (GDᵀ * Htildeᵀ) *ᵥ x₀ + FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0) :
    Sum.elim lam muA =
      czDualLaw (czMatrixS GD Qtilde Htilde Tpinv Kinv κ2)
        (czVecs GD Qtilde cD Tpinv Kinv κ1) x₀ := by
  rw [add_assoc _ (FDᵀ *ᵥ lam) (YAᵀ *ᵥ muA), ← czMatrixT_mulVec_sumElim FD YA lam muA] at hstat
  have hmul := congrArg (Tpinv *ᵥ ·) (eq_neg_of_add_eq_zero_right hstat)
  rw [mulVec_mulVec, hTpinv, one_mulVec] at hmul
  rw [hmul]
  exact mulVec_neg_grad_czOptGenLaw_eq_czDualLaw GD Qtilde Htilde cD Tpinv Kinv κ1 κ2 x₀

/-- `czCriticalRegion` coincides with `halfspacePolyhedron` $P(L_{(\mathbb{A})},
\ell_{(\mathbb{A})})$. -/
theorem czCriticalRegion_eq_halfspacePolyhedron {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    czCriticalRegion YI Kinv κ1 κ2 SA sA =
      (czCriticalRegionMat YI Kinv κ2 SA).halfspacePolyhedron
        (czCriticalRegionRHS YI Kinv κ1 sA) := by
  ext x₀; rw [czCriticalRegion_def, czCriticalRegionRHS_def, mem_halfspacePolyhedron_iff]
  simp only [Set.mem_ofPred_eq, Pi.le_def, Pi.add_apply, Pi.sub_apply]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every critical region `czCriticalRegion` is a convex set in $\mathbb{R}^n$. -/
theorem convex_czCriticalRegion {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    Convex ℝ (czCriticalRegion YI Kinv κ1 κ2 SA sA) := by
  rw [czCriticalRegion_eq_halfspacePolyhedron]
  exact (czCriticalRegionMat YI Kinv κ2 SA).convex_halfspacePolyhedron _

/-- Every critical region `czCriticalRegion` is closed in $\mathbb{R}^n$. -/
theorem isClosed_czCriticalRegion {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    IsClosed (czCriticalRegion YI Kinv κ1 κ2 SA sA) := by
  rw [czCriticalRegion_eq_halfspacePolyhedron]
  exact (czCriticalRegionMat YI Kinv κ2 SA).isClosed_halfspacePolyhedron _

/-- Membership in `czCriticalRegion` holds iff $Y_{\mathbb{I}} \xi^\star(x_0) - \mathbf{1} \le
0$ and $S_{\mathbb{A}, 2} x_0 + s_{\mathbb{A}, 2} \ge 0$. -/
theorem mem_czCriticalRegion_iff {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) (x₀ : n → ℝ) :
    x₀ ∈ czCriticalRegion YI Kinv κ1 κ2 SA sA ↔
      YI *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ - 1 ≤ 0 ∧ 0 ≤ czMatrixS2 SA *ᵥ x₀ + czVecs2 sA := by
  rw [czCriticalRegion_def, czCriticalRegionMat_def, czCriticalRegionOffset_def,
    czCriticalRegionBound_def, czOptGenLaw_def]
  simp only [Set.mem_ofPred_eq, fromRows_mulVec, Pi.le_def, Sum.forall, Pi.add_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, neg_mulVec,
    Pi.neg_apply, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  refine and_congr (forall_congr' fun i ↦ by constructor <;> intro h <;> linarith)
    (forall_congr' fun a ↦ by constructor <;> intro h <;> linarith)

private lemma mulVec_add_mulVec_sub_one_le_zero_iff {D n q I : Type*}
    [Fintype D] [Fintype n] [Fintype q]
    (YI : Matrix I D ℝ) (Kinv : Matrix D q ℝ) (κ1 : q → ℝ) (κ2 : Matrix q n ℝ) (x₀ : n → ℝ) :
    YI *ᵥ (Kinv *ᵥ (κ2 *ᵥ x₀ + κ1)) - 1 ≤ 0 ↔
      ∀ i : I, ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i ≤ 1 := by
  simp only [Pi.le_def, mulVec_add, mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply, Pi.add_apply,
    Pi.one_apply, Pi.zero_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `czCriticalRegionStrict` is contained in `czCriticalRegion`. -/
theorem czCriticalRegionStrict_subset_czCriticalRegion {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    czCriticalRegionStrict YI Kinv κ1 κ2 SA sA ⊆ czCriticalRegion YI Kinv κ1 κ2 SA sA := by
  intro x₀ hx₀; rw [mem_czCriticalRegion_iff, czOptGenLaw_def]
  exact ⟨(mulVec_add_mulVec_sub_one_le_zero_iff YI Kinv κ1 κ2 x₀).mpr hx₀.1,
    fun a ↦ (hx₀.2 a).le⟩

/-- `czCriticalRegionReduced` coincides with `halfspacePolyhedron` (Corollary 4.2). -/
theorem czCriticalRegionReduced_eq_halfspacePolyhedron {D n nc A I : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    czCriticalRegionReduced YI Kinv κ1 κ2 SA sA =
      (fromRows (YI * Kinv * κ2) (-czMatrixS2 SA)).halfspacePolyhedron
        (czCriticalRegionBound I A - Sum.elim ((YI * Kinv) *ᵥ κ1) (-czVecs2 sA)) := by
  ext x₀; rw [czCriticalRegionReduced_def, mem_halfspacePolyhedron_iff]
  simp only [Set.mem_ofPred_eq, Pi.le_def, Pi.add_apply, Pi.sub_apply]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every reduced critical region `czCriticalRegionReduced` is a convex set in $\mathbb{R}^n$. -/
theorem convex_czCriticalRegionReduced {D n nc A I : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    Convex ℝ (czCriticalRegionReduced YI Kinv κ1 κ2 SA sA) := by
  rw [czCriticalRegionReduced_eq_halfspacePolyhedron]
  exact (fromRows (YI * Kinv * κ2) (-czMatrixS2 SA)).convex_halfspacePolyhedron _

/-- Every reduced critical region `czCriticalRegionReduced` is closed in $\mathbb{R}^n$. -/
theorem isClosed_czCriticalRegionReduced {D n nc A I : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    IsClosed (czCriticalRegionReduced YI Kinv κ1 κ2 SA sA) := by
  rw [czCriticalRegionReduced_eq_halfspacePolyhedron]
  exact (fromRows (YI * Kinv * κ2) (-czMatrixS2 SA)).isClosed_halfspacePolyhedron _

/-- Membership in `czCriticalRegionReduced` holds iff
$Y_{\mathbb{I}} \xi^\star(x_0) - \mathbf{1} \le 0$ and
$S_{\mathbb{A}, 2} x_0 + s_{\mathbb{A}, 2} \ge 0$ (Corollary 4.2). -/
theorem mem_czCriticalRegionReduced_iff {D n nc A I : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) (x₀ : n → ℝ) :
    x₀ ∈ czCriticalRegionReduced YI Kinv κ1 κ2 SA sA ↔
      YI *ᵥ czOptGenLawReduced Kinv κ1 κ2 x₀ - 1 ≤ 0 ∧ 0 ≤ czMatrixS2 SA *ᵥ x₀ + czVecs2 sA := by
  rw [czCriticalRegionReduced_def, czCriticalRegionBound_def, czOptGenLawReduced_def]
  simp only [Set.mem_ofPred_eq, fromRows_mulVec, Pi.le_def, Sum.forall, Pi.add_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, neg_mulVec,
    Pi.neg_apply, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  refine and_congr (forall_congr' fun i ↦ by constructor <;> intro h <;> linarith)
    (forall_congr' fun a ↦ by constructor <;> intro h <;> linarith)

/-- `czCriticalRegionStrictReduced` is contained in `czCriticalRegionReduced`. -/
theorem czCriticalRegionStrictReduced_subset_czCriticalRegionReduced {D n nc A I : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (nc ⊕ A) ℝ) (κ1 : nc ⊕ A → ℝ)
    (κ2 : Matrix (nc ⊕ A) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    czCriticalRegionStrictReduced YI Kinv κ1 κ2 SA sA ⊆
      czCriticalRegionReduced YI Kinv κ1 κ2 SA sA := by
  intro x₀ hx₀; rw [mem_czCriticalRegionReduced_iff, czOptGenLawReduced_def]
  exact ⟨(mulVec_add_mulVec_sub_one_le_zero_iff YI Kinv κ1 κ2 x₀).mpr hx₀.1,
    fun a ↦ (hx₀.2 a).le⟩

end KKTProperties

/-! ### Second-order KKT condition, null-space range, and pseudoinverse -/

section SecondOrderAndPseudoinverse

/-- Quadratic form identity $z^\top (G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}}) z =
(G_{\mathcal{D}} z)^\top \tilde{Q} (G_{\mathcal{D}} z)$. -/
theorem dotProduct_transpose_mul_mul_mulVec {D U : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (z : D → ℝ) :
    z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z) = (GD *ᵥ z) ⬝ᵥ (Qtilde *ᵥ (GD *ᵥ z)) := by
  calc z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z)
      = z ⬝ᵥ (GDᵀ *ᵥ ((Qtilde * GD) *ᵥ z)) := by rw [Matrix.mul_assoc, mulVec_mulVec]
    _ = (GD *ᵥ z) ⬝ᵥ ((Qtilde * GD) *ᵥ z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    _ = (GD *ᵥ z) ⬝ᵥ (Qtilde *ᵥ (GD *ᵥ z)) := by rw [mulVec_mulVec]

private lemma isSymm_transpose_mul_mul {D U : Type*} [Fintype U]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.IsSymm) :
    (GDᵀ * Qtilde * GD).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- If $\tilde{Q} \succeq 0$, then $G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}} \succeq 0$. -/
theorem posSemidef_transpose_mul_mul {D U : Type*} [Fintype U]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosSemidef) :
    (GDᵀ * Qtilde * GD).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hQ.conjTranspose_mul_mul_same GD

/-- When $\tilde{Q} \succ 0$, $z^\top G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}} z > 0$ iff
$G_{\mathcal{D}} z \ne 0$. -/
theorem dotProduct_transpose_mul_mul_pos_iff {D U : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef) (z : D → ℝ) :
    0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z) ↔ GD *ᵥ z ≠ 0 := by
  rw [dotProduct_transpose_mul_mul_mulVec]
  refine ⟨fun hpos hzero ↦ ?_, fun hne ↦ by simpa using hQ.dotProduct_mulVec_pos hne⟩
  rw [hzero, mulVec_zero, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Equivalence between the second-order KKT condition Equation (47) and
Equation (48) when $\tilde{Q} \succ 0$. -/
theorem secondOrderCond_iff_ker_inter_eq_bot {D U nc A : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef) (FD : Matrix nc D ℝ)
    (YA : Matrix A D ℝ) :
    (∀ z ≠ 0, FD *ᵥ z = 0 → YA *ᵥ z = 0 → 0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z)) ↔
      (∀ z, FD *ᵥ z = 0 → YA *ᵥ z = 0 → GD *ᵥ z = 0 → z = 0) := by
  simp_rw [dotProduct_transpose_mul_mul_pos_iff GD hQ]
  exact ⟨fun h z hF hY hG ↦ by_contra fun hz ↦ h z hz hF hY hG,
    fun h z hz hF hY hG ↦ hz (h z hF hY hG)⟩

/-- When the columns of $Z_{(\mathbb{A})}$ form a basis of $\ker T_{(\mathbb{A})}^\top$ and
$\tilde{Q} \succ 0$, the reduced Hessian is positive definite iff Equation (47) holds. -/
theorem posDef_reducedHessian_iff {D U nc A d : Type*} [Fintype D] [Fintype U] [Fintype d]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef) (FD : Matrix nc D ℝ)
    (YA : Matrix A D ℝ) {ZA : Matrix D d ℝ} (hZ_inj : Function.Injective ZA.mulVec)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z) :
    (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef ↔
      (∀ z ≠ 0, FD *ᵥ z = 0 → YA *ᵥ z = 0 → 0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z)) := by
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hRed_eq : ZAᵀ * GDᵀ * Qtilde * GD * ZA = (GD * ZA)ᵀ * Qtilde * (GD * ZA) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hHerm : (ZAᵀ * GDᵀ * Qtilde * GD * ZA).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hRed_eq]
    exact isSymm_transpose_mul_mul (GD * ZA) hQsymm
  have hquad (v : d → ℝ) : v ⬝ᵥ ((ZAᵀ * GDᵀ * Qtilde * GD * ZA) *ᵥ v) =
      (ZA *ᵥ v) ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ (ZA *ᵥ v)) := by
    rw [hRed_eq, dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec,
      ← mulVec_mulVec]
  rw [posDef_iff_dotProduct_mulVec]; simp only [hHerm, true_and, star_trivial]; constructor
  · intro hpos z hz hF hY
    obtain ⟨v, rfl⟩ := (hZ_ker z).mp ((czMatrixT_transpose_mulVec_eq_zero_iff FD YA z).mpr ⟨hF, hY⟩)
    rw [← hquad v]; exact hpos fun hv0 ↦ hz (by rw [hv0, mulVec_zero])
  · intro hSO v hv
    have hZv_ne : ZA *ᵥ v ≠ 0 := fun h0 ↦ hv (hZ_inj (by rw [h0, mulVec_zero]))
    obtain ⟨hF, hY⟩ :=
      (czMatrixT_transpose_mulVec_eq_zero_iff FD YA (ZA *ᵥ v)).mp ((hZ_ker _).mpr ⟨v, rfl⟩)
    rw [hquad v]; exact hSO (ZA *ᵥ v) hZv_ne hF hY

/-- When $T$ has full column rank (`Function.Injective T.mulVec`), its Moore–Penrose
pseudoinverse is a left inverse: $T^+ T = I$. -/
theorem pinv_mul_self_of_mulVec_injective {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {T : Matrix m k ℝ} (hT : Function.Injective T.mulVec) : T.pinv * T = 1 := by
  have hunit : IsUnit (Tᴴ * T) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective T).mpr hT
  rw [Matrix.pinv_eq_of_mulVec_injective hT, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Tᴴ * T) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Orthogonal-complement projection lemma: if $\ker T^\top = \mathrm{range}\, Z_{(\mathbb{A})}$,
every vector $w$ with $Z_{(\mathbb{A})}^\top w = 0$ satisfies $T (T^+ w) = w$. -/
theorem mulVec_pinv_mulVec_eq_of_transpose_mulVec_eq_zero {D p d : Type*} [Fintype D] [Fintype p]
    [Fintype d] (T : Matrix D p ℝ) (ZA : Matrix D d ℝ)
    (hZ_ker : ∀ z : D → ℝ, Tᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    {w : D → ℝ} (hw : ZAᵀ *ᵥ w = 0) : T *ᵥ (T.pinv *ᵥ w) = w := by
  classical
  let u : D → ℝ := w - T *ᵥ (T.pinv *ᵥ w)
  have hTpT : Tᵀ * T * T.pinv = Tᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv T
  have hTu : Tᵀ *ᵥ u = 0 := by
    dsimp only [u]; rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hTpT, sub_self]
  obtain ⟨v, hv⟩ := (hZ_ker u).mp hTu
  have hTZ : Tᵀ * ZA = 0 := by
    ext i j
    have hcol : (Tᵀ * ZA) *ᵥ (Pi.single j 1) = 0 := by
      rw [← mulVec_mulVec]; exact (hZ_ker (ZA *ᵥ Pi.single j 1)).mpr ⟨Pi.single j 1, rfl⟩
    simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun hcol i
  have hZT : ZAᵀ * T = 0 := by
    rw [← transpose_transpose T, ← transpose_mul, hTZ, transpose_zero]
  have hZTu : ZAᵀ *ᵥ u = 0 := by
    dsimp only [u]
    rw [mulVec_sub, hw, mulVec_mulVec, mulVec_mulVec, hZT, Matrix.zero_mul, zero_mulVec, sub_zero]
  have hu_dot : u ⬝ᵥ u = 0 := by
    calc u ⬝ᵥ u = u ⬝ᵥ (ZA *ᵥ v) := by rw [hv]
      _ = (ZAᵀ *ᵥ u) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = 0 := by rw [hZTu, zero_dotProduct]
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hu_dot)).symm

/-- Orthogonal-complement range lemma: if $\ker T^\top = \mathrm{range}\, Z_{(\mathbb{A})}$,
every vector $w$ with $Z_{(\mathbb{A})}^\top w = 0$ lies in $\mathrm{range}\, T$. -/
theorem exists_mulVec_eq_of_transpose_mulVec_eq_zero {D p d : Type*} [Fintype D] [Fintype p]
    [Fintype d] (T : Matrix D p ℝ) (ZA : Matrix D d ℝ)
    (hZ_ker : ∀ z : D → ℝ, Tᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    {w : D → ℝ} (hw : ZAᵀ *ᵥ w = 0) : ∃ y : p → ℝ, T *ᵥ y = w :=
  ⟨T.pinv *ᵥ w, mulVec_pinv_mulVec_eq_of_transpose_mulVec_eq_zero T ZA hZ_ker hw⟩

end SecondOrderAndPseudoinverse

/-! ### Proposition 4.1 optimality, uniqueness on `czCriticalRegionStrict`, and Corollary 4.2 -/

section Proposition6AndCorollary7

private lemma czLiftedQuadObj_sub_eq_of_stationarity {D U n nc A : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [Fintype A]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQsymm : Qtilde.IsSymm)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix A D ℝ) (x₀ : n → ℝ) (ξStar ξ : D → ℝ) (lam : nc → ℝ) (muA : A → ℝ)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0)
    (hFDStar : FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0) (hFD : FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0) :
    ((1 / 2 : ℝ) * (ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξ)) -
      ((1 / 2 : ℝ) * (ξStar ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξStar)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξStar) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξStar)) =
      -(muA ⬝ᵥ (YA *ᵥ (ξ - ξStar))) +
        (1 / 2 : ℝ) * ((ξ - ξStar) ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ (ξ - ξStar))) := by
  let H := GDᵀ * Qtilde * GD; let g := (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀
  have hlin (v : D → ℝ) : cD ⬝ᵥ ((Qtilde * GD) *ᵥ v) + x₀ ⬝ᵥ ((Htilde * GD) *ᵥ v) = g ⬝ᵥ v := by
    have h1 : ((GDᵀ * Qtilde) *ᵥ cD) ⬝ᵥ v = cD ⬝ᵥ ((Qtilde * GD) *ᵥ v) := by
      have hQt : (Qtilde * GD)ᵀ = GDᵀ * Qtilde := by rw [transpose_mul, hQsymm.eq]
      rw [← hQt, mulVec_transpose, ← dotProduct_mulVec]
    have h2 : ((GDᵀ * Htildeᵀ) *ᵥ x₀) ⬝ᵥ v = x₀ ⬝ᵥ ((Htilde * GD) *ᵥ v) := by
      rw [← transpose_mul Htilde GD, mulVec_transpose, ← dotProduct_mulVec]
    dsimp only [g]; rw [add_dotProduct, h1, h2]
  have hobj (v : D → ℝ) : (1 / 2 : ℝ) * (v ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ v)) +
      cD ⬝ᵥ ((Qtilde * GD) *ᵥ v) + x₀ ⬝ᵥ ((Htilde * GD) *ᵥ v) = Optimization.qpObj H g v := by
    rw [add_assoc, hlin v, Optimization.qpObj_def, add_comm]
  rw [hobj ξ, hobj ξStar, Optimization.qpObj_sub_eq (isSymm_transpose_mul_mul GD hQsymm) g ξStar ξ]
  have hgH : g + H *ᵥ ξStar = -(FDᵀ *ᵥ lam + YAᵀ *ᵥ muA) := by
    apply eq_neg_of_add_eq_zero_left; dsimp only [g, H]; rw [← hstat]; abel
  have hFDz : FD *ᵥ (ξ - ξStar) = 0 := by
    ext i; have h1 := congr_fun hFD i; have h2 := congr_fun hFDStar i
    rw [mulVec_sub]; simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hFdot : (FDᵀ *ᵥ lam) ⬝ᵥ (ξ - ξStar) = 0 := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hFDz, dotProduct_zero]
  rw [hgH, neg_dotProduct, add_dotProduct, hFdot, zero_add, mulVec_transpose, ← dotProduct_mulVec]

/-- **Proposition 4.1 global lifted QP optimality**: when $\tilde{Q} \succeq 0$
and $(\xi^\star, \lambda^\star, \mu_{\mathbb{A}}^\star)$ satisfies Equation (46a),
and $\mu_{\mathbb{A}}^\star \ge 0$,
$\xi^\star$ globally minimizes the lifted quadratic objective over all feasible $\xi$. -/
theorem czLiftedQuadObj_le_of_kkt {D U n nc : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosSemidef)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (Aset : Set (D ⊕ D)) [DecidablePred (· ∈ Aset)] (x₀ : n → ℝ) (ξStar ξ : D → ℝ) (lam : nc → ℝ)
    (muA : Aset → ℝ)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + (activeRows (hypercubeMatrix D) Aset)ᵀ *ᵥ muA = 0)
    (hFDStar : FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0)
    (hYAStar : activeRows (hypercubeMatrix D) Aset *ᵥ ξStar - 1 = 0) (hmu : 0 ≤ muA)
    (hFD : FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0) (hY : hypercubeMatrix D *ᵥ ξ - 1 ≤ 0) :
    (1 / 2 : ℝ) * (ξStar ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξStar)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξStar) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξStar) ≤
      (1 / 2 : ℝ) * (ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξ) := by
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hdiff := czLiftedQuadObj_sub_eq_of_stationarity GD hQsymm Htilde cD FD θ1D θ2D
    (activeRows (hypercubeMatrix D) Aset) x₀ ξStar ξ lam muA hstat hFDStar hFD
  have hYAz_nonpos (a : Aset) : (activeRows (hypercubeMatrix D) Aset *ᵥ (ξ - ξStar)) a ≤ 0 := by
    have ha1 := hY a.1; have ha2 := congr_fun hYAStar a; rw [mulVec_sub]
    simp only [Pi.sub_apply, activeRows_mulVec_apply, Pi.one_apply, Pi.zero_apply] at ha1 ha2 ⊢
    linarith
  have hmu_term : 0 ≤ -(muA ⬝ᵥ (activeRows (hypercubeMatrix D) Aset *ᵥ (ξ - ξStar))) := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun a _ ↦ by
      rw [← mul_neg]; exact mul_nonneg (hmu a) (neg_nonneg.mpr (hYAz_nonpos a))
  have hquad : 0 ≤ (ξ - ξStar) ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ (ξ - ξStar)) := by
    simpa using (posSemidef_transpose_mul_mul GD hQ).dotProduct_mulVec_nonneg (ξ - ξStar)
  linarith

/-- **Proposition 4.1 strict global lifted QP optimality**: when $\tilde{Q} \succ 0$,
$\mu_{\mathbb{A}}^\star > 0$, and
Equation (47) holds, $\xi^\star$ is the unique strict global minimizer. -/
theorem czLiftedQuadObj_lt_of_secondOrder {D U n nc : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (Aset : Set (D ⊕ D)) [DecidablePred (· ∈ Aset)] (x₀ : n → ℝ) (ξStar ξ : D → ℝ) (lam : nc → ℝ)
    (muA : Aset → ℝ)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + (activeRows (hypercubeMatrix D) Aset)ᵀ *ᵥ muA = 0)
    (hFDStar : FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0)
    (hYAStar : activeRows (hypercubeMatrix D) Aset *ᵥ ξStar - 1 = 0)
    (hmu_pos : ∀ a : Aset, 0 < muA a)
    (hSO : ∀ z ≠ 0, FD *ᵥ z = 0 → activeRows (hypercubeMatrix D) Aset *ᵥ z = 0 →
      0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z))
    (hFD : FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0) (hY : hypercubeMatrix D *ᵥ ξ - 1 ≤ 0) (hne : ξ ≠ ξStar) :
    (1 / 2 : ℝ) * (ξStar ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξStar)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξStar) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξStar) <
      (1 / 2 : ℝ) * (ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξ) := by
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hdiff := czLiftedQuadObj_sub_eq_of_stationarity GD hQsymm Htilde cD FD θ1D θ2D
    (activeRows (hypercubeMatrix D) Aset) x₀ ξStar ξ lam muA hstat hFDStar hFD
  let z := ξ - ξStar; have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
  have hFDz : FD *ᵥ z = 0 := by
    ext i; have h1 := congr_fun hFD i; have h2 := congr_fun hFDStar i; dsimp only [z]
    rw [mulVec_sub]; simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hYAz_nonpos (a : Aset) : (activeRows (hypercubeMatrix D) Aset *ᵥ z) a ≤ 0 := by
    have ha1 := hY a.1; have ha2 := congr_fun hYAStar a; dsimp only [z]; rw [mulVec_sub]
    simp only [Pi.sub_apply, activeRows_mulVec_apply, Pi.one_apply, Pi.zero_apply] at ha1 ha2 ⊢
    linarith
  have hquad_nn : 0 ≤ z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z) := by
    simpa using (posSemidef_transpose_mul_mul GD hQ.posSemidef).dotProduct_mulVec_nonneg z
  by_cases hYAz : activeRows (hypercubeMatrix D) Aset *ᵥ z = 0
  · have hquad_pos : 0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z) := hSO z hz_ne hFDz hYAz
    have hmu_zero : -(muA ⬝ᵥ (activeRows (hypercubeMatrix D) Aset *ᵥ z)) = 0 := by
      rw [hYAz, dotProduct_zero, neg_zero]
    dsimp only [z] at hquad_pos hmu_zero; linarith
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hYAz
    have ha₀_neg : (activeRows (hypercubeMatrix D) Aset *ᵥ z) a₀ < 0 :=
      lt_of_le_of_ne (hYAz_nonpos a₀) ha₀
    have hterm_pos : 0 < muA a₀ * (-(activeRows (hypercubeMatrix D) Aset *ᵥ z) a₀) :=
      mul_pos (hmu_pos a₀) (neg_pos.mpr ha₀_neg)
    have hmu_pos_sum : 0 < -(muA ⬝ᵥ (activeRows (hypercubeMatrix D) Aset *ᵥ z)) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      have hle := Finset.single_le_sum
        (f := fun a : Aset ↦ -(muA a * (activeRows (hypercubeMatrix D) Aset *ᵥ z) a))
        (fun a _ ↦ by
          rw [← mul_neg]; exact mul_nonneg (hmu_pos a).le (neg_nonneg.mpr (hYAz_nonpos a)))
        (Finset.mem_univ a₀)
      linarith
    dsimp only [z] at hmu_pos_sum hquad_nn; linarith

/-- Global optimality of a KKT generator point $\xi^\star$ for `czLiftedObj`. -/
theorem isMinOn_czLiftedObj_of_kkt {n m gU gX gT cT : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT] [Fintype cT]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosSemidef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT)) [DecidablePred (· ∈ Aset)]
    {x₀ : n → ℝ} {ξStar : czGenIdx N gU gX gT → ℝ} {lam : czEqIdx N n cT → ℝ} {muA : Aset → ℝ}
    (hstat : ((czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU) *ᵥ ξStar +
      ((czGenD N gX gT GU)ᵀ * Qtilde) *ᵥ czCenterD N cU + ((czGenD N gX gT GU)ᵀ * Htildeᵀ) *ᵥ x₀ +
      (czConMatD N Ad Bd GU GX GT FT)ᵀ *ᵥ lam +
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)ᵀ *ᵥ muA = 0)
    (hFDStar : czConMatD N Ad Bd GU GX GT FT *ᵥ ξStar -
      czTheta1D N Ad Bd cU cX cTvec θT - czTheta2D N Ad cT *ᵥ x₀ = 0)
    (hYAStar : activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ ξStar - 1 = 0)
    (hmu : 0 ≤ muA) :
    IsMinOn (czLiftedObj N Qtilde Htilde cU GU x₀)
      (czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) ξStar := by
  intro ξ hξ
  obtain ⟨hFD, hY⟩ := mem_czLiftedFeasibleSet_iff.mp hξ
  change czLiftedObj N Qtilde Htilde cU GU x₀ ξStar ≤ czLiftedObj N Qtilde Htilde cU GU x₀ ξ
  rw [czLiftedObj_def, czLiftedObj_def]
  have hle := czLiftedQuadObj_le_of_kkt (czGenD N gX gT GU) hQ Htilde (czCenterD N cU)
    (czConMatD N Ad Bd GU GX GT FT) (czTheta1D N Ad Bd cU cX cTvec θT) (czTheta2D N Ad cT)
    Aset x₀ ξStar ξ lam muA hstat hFDStar hYAStar hmu hFD hY
  linarith

/-- Global optimality of $\mathbf{u}^\star = c_{\mathcal{D}} + G_{\mathcal{D}} \xi^\star$ for
`mpqpObj` over `czMpcFeasibleSet` whenever $\xi^\star$ satisfies the lifted KKT conditions. -/
theorem isMinOn_mpqpObj_of_kkt {n m gU gX gT cT : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT] [Fintype cT]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosSemidef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT)) [DecidablePred (· ∈ Aset)]
    {x₀ : n → ℝ} {ξStar : czGenIdx N gU gX gT → ℝ} {lam : czEqIdx N n cT → ℝ} {muA : Aset → ℝ}
    (hstat : ((czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU) *ᵥ ξStar +
      ((czGenD N gX gT GU)ᵀ * Qtilde) *ᵥ czCenterD N cU + ((czGenD N gX gT GU)ᵀ * Htildeᵀ) *ᵥ x₀ +
      (czConMatD N Ad Bd GU GX GT FT)ᵀ *ᵥ lam +
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)ᵀ *ᵥ muA = 0)
    (hFDStar : czConMatD N Ad Bd GU GX GT FT *ᵥ ξStar -
      czTheta1D N Ad Bd cU cX cTvec θT - czTheta2D N Ad cT *ᵥ x₀ = 0)
    (hYAStar : activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ ξStar - 1 = 0)
    (hYIStar : inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ ξStar - 1 ≤ 0)
    (hmu : 0 ≤ muA) :
    czCenterD N cU + czGenD N gX gT GU *ᵥ ξStar ∈
        czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
      IsMinOn (mpqpObj Qtilde Htilde x₀) (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
        (czCenterD N cU + czGenD N gX gT GU *ᵥ ξStar) := by
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hYStar : hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξStar - 1 ≤ 0 :=
    (mulVec_sub_one_le_zero_iff_activeRows_and_inactiveRows _ Aset ξStar).mpr
      ⟨by rw [hYAStar], hYIStar⟩
  rw [isMinOn_mpqpObj_iff_exists_czGenerator hQsymm]
  exact ⟨ξStar, mem_czLiftedFeasibleSet_iff.mpr ⟨hFDStar, hYStar⟩,
    isMinOn_czLiftedObj_of_kkt hQ Aset hstat hFDStar hYAStar hmu, rfl⟩

private lemma mul_eq_zero_of_czMatrixT_ker {D nc A d : Type*} [Fintype D] [Fintype d]
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z) :
    FD * ZA = 0 ∧ YA * ZA = 0 := by
  classical
  have hcol (j : d) : FD *ᵥ (ZA *ᵥ Pi.single j 1) = 0 ∧ YA *ᵥ (ZA *ᵥ Pi.single j 1) = 0 :=
    (czMatrixT_transpose_mulVec_eq_zero_iff FD YA (ZA *ᵥ Pi.single j 1)).mp
      ((hZ_ker (ZA *ᵥ Pi.single j 1)).mpr ⟨Pi.single j 1, rfl⟩)
  refine ⟨?_, ?_⟩
  · ext i j
    have hi := congr_fun (hcol j).1 i
    rw [mulVec_mulVec] at hi
    simpa [mulVec, dotProduct, Pi.single_apply] using hi
  · ext a j
    have ha := congr_fun (hcol j).2 a
    rw [mulVec_mulVec] at ha
    simpa [mulVec, dotProduct, Pi.single_apply] using ha

private lemma exists_kkt_of_czMatrixK_eq {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    (hK1 : czMatrixK GD Qtilde FD YA ZA * Kinv = 1) (x₀ : n → ℝ) :
    let Tpinv := (czMatrixT FD YA).pinv
    let κ1 := czKappa1 (A := A) GD Qtilde cD θ1D ZA
    let κ2 := czKappa2 (A := A) GD Htilde θ2D ZA
    let SA := czMatrixS GD Qtilde Htilde Tpinv Kinv κ2
    let sA := czVecs GD Qtilde cD Tpinv Kinv κ1; let ξStar := czOptGenLaw Kinv κ1 κ2 x₀
    ∃ (lam : nc → ℝ) (muA : A → ℝ),
      (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
        FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0 ∧
      FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0 ∧ YA *ᵥ ξStar - 1 = 0 ∧
      muA = czMatrixS2 SA *ᵥ x₀ + czVecs2 sA := by
  intro Tpinv κ1 κ2 SA sA ξStar
  have hKξ : czMatrixK GD Qtilde FD YA ZA *ᵥ ξStar = κ2 *ᵥ x₀ + κ1 := by
    dsimp only [ξStar]; rw [czOptGenLaw_def, mulVec_mulVec, hK1, one_mulVec]
  obtain ⟨hstat_red, hFDStar, hYAStar⟩ :=
    (czMatrixK_mulVec_eq_iff GD Qtilde Htilde cD FD θ1D θ2D YA ZA x₀ ξStar).mp hKξ
  let w := -((GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀)
  have hw : ZAᵀ *ᵥ w = 0 := by dsimp only [w]; rw [mulVec_neg, hstat_red, neg_zero]
  let y := Tpinv *ᵥ w
  have hy : czMatrixT FD YA *ᵥ y = w :=
    mulVec_pinv_mulVec_eq_of_transpose_mulVec_eq_zero (czMatrixT FD YA) ZA hZ_ker hw
  have hy_eq : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext (i | a) <;> rfl
  have hdual : y = czDualLaw SA sA x₀ :=
    mulVec_neg_grad_czOptGenLaw_eq_czDualLaw GD Qtilde Htilde cD Tpinv Kinv κ1 κ2 x₀
  refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_, hFDStar, hYAStar, ?_⟩
  · rw [add_assoc _ (FDᵀ *ᵥ _) (YAᵀ *ᵥ _), ← czMatrixT_mulVec_sumElim, hy_eq, hy]
    dsimp only [w]; exact add_neg_cancel _
  · ext a; have ha := congr_fun hdual (Sum.inr a); rw [czDualLaw_def, Pi.add_apply] at ha
    dsimp only [Function.comp_apply]; rw [ha, Pi.add_apply, czMatrixS2_def, czVecs2_def]; rfl

/-- **End-to-end Proposition 4.1 optimality on $\mathrm{CR}_{(\mathbb{A})}$**:
when $\tilde{Q} \succeq 0$, $\ker T_{(\mathbb{A})}^\top = \mathrm{range}\, Z_{(\mathbb{A})}$, and
$K_{(\mathbb{A})}$ is right-invertible, $\mathbf{u}_{(\mathbb{A})}^\star(x_0)$ is feasible and
globally minimizes `mpqpObj` on `czMpcFeasibleSet`. -/
theorem isMinOn_mpqpObj_of_mem_czCriticalRegion {n m gU gX gT cT d : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT]
    [Fintype cT] [DecidableEq cT] [Fintype d] [DecidableEq d]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosSemidef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
    [DecidablePred (· ∈ Aset)] [DecidableEq Aset]
    (ZA : Matrix (czGenIdx N gU gX gT) d ℝ)
    (Kinv : Matrix (czGenIdx N gU gX gT) (d ⊕ (czEqIdx N n cT ⊕ Aset)) ℝ)
    (hZ_ker : ∀ z : czGenIdx N gU gX gT → ℝ,
      (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
        (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset))ᵀ *ᵥ z = 0 ↔
        ∃ v : d → ℝ, ZA *ᵥ v = z)
    (hK1 : czMatrixK (czGenD N gX gT GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) ZA * Kinv = 1)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegion
      (inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) Kinv
      (czKappa1 (czGenD N gX gT GU) Qtilde (czCenterD N cU)
        (czTheta1D N Ad Bd cU cX cTvec θT) ZA)
      (czKappa2 (czGenD N gX gT GU) Htilde (czTheta2D N Ad cT) ZA)
      (czMatrixS (czGenD N gX gT GU) Qtilde Htilde
        (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
          (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)).pinv
        Kinv (czKappa2 (czGenD N gX gT GU) Htilde (czTheta2D N Ad cT) ZA))
      (czVecs (czGenD N gX gT GU) Qtilde (czCenterD N cU)
        (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
          (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)).pinv
        Kinv (czKappa1 (czGenD N gX gT GU) Qtilde (czCenterD N cU)
          (czTheta1D N Ad Bd cU cX cTvec θT) ZA))) :
    let cD := czCenterD N cU; let GD := czGenD N gX gT GU
    let κ1 := czKappa1 GD Qtilde cD (czTheta1D N Ad Bd cU cX cTvec θT) ZA
    let κ2 := czKappa2 GD Htilde (czTheta2D N Ad cT) ZA
    czOptInputLaw cD GD Kinv κ1 κ2 x₀ ∈
        czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
      IsMinOn (mpqpObj Qtilde Htilde x₀)
        (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
        (czOptInputLaw cD GD Kinv κ1 κ2 x₀) := by
  intro cD GD κ1 κ2
  obtain ⟨hYIStar, hmu_nonneg⟩ := (mem_czCriticalRegion_iff _ _ _ _ _ _ x₀).mp hx₀
  obtain ⟨lam, muA, hstat, hFDStar, hYAStar, hmu_eq⟩ := exists_kkt_of_czMatrixK_eq GD Qtilde
    Htilde cD (czConMatD N Ad Bd GU GX GT FT) (czTheta1D N Ad Bd cU cX cTvec θT)
    (czTheta2D N Ad cT) (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)
    ZA Kinv hZ_ker hK1 x₀
  rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw]
  exact isMinOn_mpqpObj_of_kkt hQ Aset hstat hFDStar hYAStar hYIStar
    (by rw [hmu_eq]; exact hmu_nonneg)

/-- **End-to-end Proposition 4.1 strict uniqueness on $\mathrm{CR}_{(\mathbb{A})}^{\circ}$**:
under $\tilde{Q} \succ 0$, second-order KKT,
and $x_0 \in \mathrm{czCriticalRegionStrict}$, `czOptGenLaw` uniquely minimizes `czLiftedObj`. -/
theorem eq_czOptGenLaw_of_mem_czCriticalRegionStrict {n m gU gX gT cT d : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT]
    [Fintype cT] [DecidableEq cT] [Fintype d] [DecidableEq d]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosDef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
    [DecidablePred (· ∈ Aset)] [DecidableEq Aset]
    (ZA : Matrix (czGenIdx N gU gX gT) d ℝ)
    (Kinv : Matrix (czGenIdx N gU gX gT) (d ⊕ (czEqIdx N n cT ⊕ Aset)) ℝ)
    (hZ_ker : ∀ z : czGenIdx N gU gX gT → ℝ,
      (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
        (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset))ᵀ *ᵥ z = 0 ↔
        ∃ v : d → ℝ, ZA *ᵥ v = z)
    (hK1 : czMatrixK (czGenD N gX gT GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) ZA * Kinv = 1)
    (hSO : ∀ z ≠ 0, czConMatD N Ad Bd GU GX GT FT *ᵥ z = 0 →
      activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ z = 0 →
      0 < z ⬝ᵥ (((czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU) *ᵥ z))
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegionStrict
      (inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) Kinv
      (czKappa1 (czGenD N gX gT GU) Qtilde (czCenterD N cU)
        (czTheta1D N Ad Bd cU cX cTvec θT) ZA)
      (czKappa2 (czGenD N gX gT GU) Htilde (czTheta2D N Ad cT) ZA)
      (czMatrixS (czGenD N gX gT GU) Qtilde Htilde
        (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
          (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)).pinv
        Kinv (czKappa2 (czGenD N gX gT GU) Htilde (czTheta2D N Ad cT) ZA))
      (czVecs (czGenD N gX gT GU) Qtilde (czCenterD N cU)
        (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
          (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)).pinv
        Kinv (czKappa1 (czGenD N gX gT GU) Qtilde (czCenterD N cU)
          (czTheta1D N Ad Bd cU cX cTvec θT) ZA)))
    {ξ : czGenIdx N gU gX gT → ℝ}
    (hξ : ξ ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
    (hmin : IsMinOn (czLiftedObj N Qtilde Htilde cU GU x₀)
      (czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) ξ) :
    ξ = czOptGenLaw Kinv
      (czKappa1 (czGenD N gX gT GU) Qtilde (czCenterD N cU)
        (czTheta1D N Ad Bd cU cX cTvec θT) ZA)
      (czKappa2 (czGenD N gX gT GU) Htilde (czTheta2D N Ad cT) ZA) x₀ := by
  let cD := czCenterD N cU; let GD := czGenD N gX gT GU
  let κ1 := czKappa1 (A := Aset) GD Qtilde cD (czTheta1D N Ad Bd cU cX cTvec θT) ZA
  let κ2 := czKappa2 (A := Aset) GD Htilde (czTheta2D N Ad cT) ZA
  let ξStar := czOptGenLaw Kinv κ1 κ2 x₀
  obtain ⟨hFD, hY⟩ := mem_czLiftedFeasibleSet_iff.mp hξ
  obtain ⟨lam, muA, hstat, hFDStar, hYAStar, hmu_eq⟩ := exists_kkt_of_czMatrixK_eq GD Qtilde
    Htilde cD (czConMatD N Ad Bd GU GX GT FT) (czTheta1D N Ad Bd cU cX cTvec θT)
    (czTheta2D N Ad cT) (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset)
    ZA Kinv hZ_ker hK1 x₀
  have hYIStar : inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ ξStar - 1 ≤ 0 := by
    dsimp only [ξStar]; rw [czOptGenLaw_def]
    exact (mulVec_add_mulVec_sub_one_le_zero_iff _ Kinv κ1 κ2 x₀).mpr hx₀.1
  have hYStar : hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξStar - 1 ≤ 0 :=
    (mulVec_sub_one_le_zero_iff_activeRows_and_inactiveRows _ Aset ξStar).mpr
      ⟨by rw [hYAStar], hYIStar⟩
  by_contra hne
  have hlt := czLiftedQuadObj_lt_of_secondOrder GD hQ Htilde cD
    (czConMatD N Ad Bd GU GX GT FT) (czTheta1D N Ad Bd cU cX cTvec θT) (czTheta2D N Ad cT)
    Aset x₀ ξStar ξ lam muA hstat hFDStar hYAStar (fun a ↦ by rw [hmu_eq]; exact hx₀.2 a)
    hSO hFD hY hne
  have hle : czLiftedObj N Qtilde Htilde cU GU x₀ ξ ≤
      czLiftedObj N Qtilde Htilde cU GU x₀ ξStar :=
    hmin (mem_czLiftedFeasibleSet_iff.mpr ⟨hFDStar, hYStar⟩)
  rw [czLiftedObj_def, czLiftedObj_def] at hle; linarith

/-- Recovering both `czOptGenLaw` and `czDualLaw` from any solution
$(\xi^\star, \lambda^\star, \mu_{\mathbb{A}}^\star)$ of the KKT equations
(Equations (46a)–(46b), active (46e)). -/
theorem eq_czOptGenLaw_and_czDualLaw_of_strictKKT {D U n nc A d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    (hT_inj : Function.Injective (czMatrixT FD YA).mulVec)
    (hK1 : czMatrixK GD Qtilde FD YA ZA * Kinv = 1)
    (hK2 : Kinv * czMatrixK GD Qtilde FD YA ZA = 1)
    (x₀ : n → ℝ) (ξStar : D → ℝ) (lam : nc → ℝ) (muA : A → ℝ)
    (hstat : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0)
    (hFD : FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0) (hYA : YA *ᵥ ξStar - 1 = 0) :
    let κ1 := czKappa1 (A := A) GD Qtilde cD θ1D ZA
    let κ2 := czKappa2 (A := A) GD Htilde θ2D ZA
    let Tpinv := (czMatrixT FD YA).pinv
    let SA := czMatrixS GD Qtilde Htilde Tpinv Kinv κ2
    let sA := czVecs GD Qtilde cD Tpinv Kinv κ1
    ξStar = czOptGenLaw Kinv κ1 κ2 x₀ ∧ Sum.elim lam muA = czDualLaw SA sA x₀ := by
  intro κ1 κ2 Tpinv SA sA
  obtain ⟨hFZ, hYZ⟩ := mul_eq_zero_of_czMatrixT_ker FD YA ZA hZ_ker
  have hKξ : czMatrixK GD Qtilde FD YA ZA *ᵥ ξStar = κ2 *ᵥ x₀ + κ1 :=
    (czMatrixK_mulVec_eq_iff GD Qtilde Htilde cD FD θ1D θ2D YA ZA x₀ ξStar).mpr
      ⟨czKKTReducedStationarity_of_stationarity GD Qtilde Htilde cD FD YA ZA x₀
        ξStar lam muA hFZ hYZ hstat, hFD, hYA⟩
  have hξ : ξStar = czOptGenLaw Kinv κ1 κ2 x₀ :=
    (czOptGenLaw_eq_iff_of_inv hK1 hK2 κ1 κ2 x₀ ξStar).mp hKξ
  have hstat' : (GDᵀ * Qtilde * GD) *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ + (GDᵀ * Qtilde) *ᵥ cD +
      (GDᵀ * Htildeᵀ) *ᵥ x₀ + FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0 := by rwa [← hξ]
  exact ⟨hξ, czDualLaw_eq_of_stationarity GD Qtilde Htilde cD FD YA
    (pinv_mul_self_of_mulVec_injective hT_inj) Kinv κ1 κ2 x₀ lam muA hstat'⟩

/-- **Proposition 4.1 strict KKT equivalence** (Equations (46a)–(46e)):
under $\ker T_{(\mathbb{A})}^\top = \mathrm{range}\, Z_{(\mathbb{A})}$, full column rank of
$T_{(\mathbb{A})}$, and two-sided inverse $K_{\mathrm{inv}}$, KKT solutions exist iff
$x_0 \in \mathrm{CR}_{(\mathbb{A})}^{\circ}$. -/
theorem isStrictKKT_iff_mem_czCriticalRegionStrict {D U n nc A I d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix A D ℝ) (YI : Matrix I D ℝ) (ZA : Matrix D d ℝ)
    (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    (hT_inj : Function.Injective (czMatrixT FD YA).mulVec)
    (hK1 : czMatrixK GD Qtilde FD YA ZA * Kinv = 1)
    (hK2 : Kinv * czMatrixK GD Qtilde FD YA ZA = 1) (x₀ : n → ℝ) :
    let κ1 := czKappa1 (A := A) GD Qtilde cD θ1D ZA
    let κ2 := czKappa2 (A := A) GD Htilde θ2D ZA
    let Tpinv := (czMatrixT FD YA).pinv
    let SA := czMatrixS GD Qtilde Htilde Tpinv Kinv κ2
    let sA := czVecs GD Qtilde cD Tpinv Kinv κ1
    (∃ (ξStar : D → ℝ) (lam : nc → ℝ) (muA : A → ℝ),
      (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
        FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0 ∧
      FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0 ∧ YA *ᵥ ξStar - 1 = 0 ∧
      YI *ᵥ ξStar - 1 ≤ 0 ∧ ∀ a : A, 0 < muA a) ↔
      x₀ ∈ czCriticalRegionStrict YI Kinv κ1 κ2 SA sA := by
  intro κ1 κ2 Tpinv SA sA; constructor
  · rintro ⟨ξStar, lam, muA, hstat, hFD, hYA, hYI, hmu⟩
    obtain ⟨hξ, hdual⟩ := eq_czOptGenLaw_and_czDualLaw_of_strictKKT GD Qtilde Htilde cD FD θ1D θ2D
      YA ZA Kinv hZ_ker hT_inj hK1 hK2 x₀ ξStar lam muA hstat hFD hYA
    rw [czCriticalRegionStrict_def]
    refine ⟨(mulVec_add_mulVec_sub_one_le_zero_iff YI Kinv κ1 κ2 x₀).mp
      (by rw [← czOptGenLaw_def, ← hξ]; exact hYI), fun a ↦ ?_⟩
    have ha := congr_fun hdual (Sum.inr a)
    rw [Sum.elim_inr, czDualLaw_def, Pi.add_apply] at ha
    exact lt_of_lt_of_eq (hmu a) (by rw [ha, Pi.add_apply, czMatrixS2_def, czVecs2_def]; rfl)
  · intro hx₀
    obtain ⟨lam, muA, hstat, hFD, hYA, hmu_eq⟩ := exists_kkt_of_czMatrixK_eq GD Qtilde Htilde cD
      FD θ1D θ2D YA ZA Kinv hZ_ker hK1 x₀
    rw [czCriticalRegionStrict_def] at hx₀
    refine ⟨czOptGenLaw Kinv κ1 κ2 x₀, lam, muA, hstat, hFD, hYA, ?_,
      fun a ↦ by rw [hmu_eq]; exact hx₀.2 a⟩
    rw [czOptGenLaw_def]
    exact (mulVec_add_mulVec_sub_one_le_zero_iff YI Kinv κ1 κ2 x₀).mpr hx₀.1

private lemma czMatrixT_inv_of_czMatrixKReduced_inv {D nc A : Type*}
    [Fintype D] [DecidableEq D] [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A]
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) {Kinv : Matrix D (nc ⊕ A) ℝ}
    (hK1 : czMatrixKReduced FD YA * Kinv = 1) (hK2 : Kinv * czMatrixKReduced FD YA = 1) :
    Kinvᵀ * czMatrixT FD YA = 1 ∧ czMatrixT FD YA * Kinvᵀ = 1 := by
  have ht1 := congrArg transpose hK1; have ht2 := congrArg transpose hK2
  rw [transpose_mul, czMatrixKReduced_def, ← czMatrixT_transpose_eq_fromRows,
    transpose_transpose, transpose_one] at ht1 ht2
  exact ⟨ht1, ht2⟩

/-- When `czMatrixKReduced FD YA` admits two-sided inverse `Kinv`, `Kinvᵀ` is a two-sided inverse
of `czMatrixT FD YA` and coincides with `(czMatrixT FD YA).pinv` (Corollary 4.2). -/
theorem pinv_czMatrixT_eq_transpose_of_inv {D nc A : Type*}
    [Fintype D] [DecidableEq D] [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A]
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) {Kinv : Matrix D (nc ⊕ A) ℝ}
    (hK1 : czMatrixKReduced FD YA * Kinv = 1) (hK2 : Kinv * czMatrixKReduced FD YA = 1) :
    (czMatrixT FD YA).pinv = Kinvᵀ := by
  obtain ⟨hT1, hT2⟩ := czMatrixT_inv_of_czMatrixKReduced_inv FD YA hK1 hK2
  have hMP := (Matrix.isMinNormInverse_of_mul_eq_one hT1).mul_mul_isLeastSquaresInverse
    (Matrix.isLeastSquaresInverse_of_mul_eq_one hT2)
  rw [Matrix.mul_assoc, hT2, Matrix.mul_one] at hMP
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP

/-- **Corollary 4.2** (`main.tex:792–816`): when $\bar{D} = \bar{n}_c + n_{\mathbb{A}}$ and
$K_{\mathrm{red}} = \mathrm{czMatrixKReduced}\; F_{\mathcal{D}}\; Y_{\mathbb{A}}$ has two-sided
inverse $K_{\mathrm{inv}}$, $(\xi, \lambda, \mu_{\mathbb{A}})$ solves the full KKT linear system
iff $\xi$ and $\mathrm{Sum.elim}\; \lambda\; \mu_{\mathbb{A}}$ satisfy the reduced laws. -/
theorem czFullKKTEq_iff_reduced {D U n nc A : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ) (YA : Matrix A D ℝ)
    {Kinv : Matrix D (nc ⊕ A) ℝ} (hK1 : czMatrixKReduced FD YA * Kinv = 1)
    (hK2 : Kinv * czMatrixKReduced FD YA = 1) (x₀ : n → ℝ) (ξ : D → ℝ) (lam : nc → ℝ)
    (muA : A → ℝ) :
    ((GDᵀ * Qtilde * GD) *ᵥ ξ + FDᵀ *ᵥ lam + YAᵀ *ᵥ muA +
        (GDᵀ * Htildeᵀ) *ᵥ x₀ + (GDᵀ * Qtilde) *ᵥ cD = 0 ∧
      FD *ᵥ ξ - θ2D *ᵥ x₀ - θ1D = 0 ∧ YA *ᵥ ξ - 1 = 0) ↔
      (ξ = Kinv *ᵥ (czKappa2Reduced (A := A) θ2D *ᵥ x₀ + czKappa1Reduced (A := A) θ1D) ∧
        Sum.elim lam muA =
          (-Kinvᵀ * GDᵀ * (Qtilde * GD * Kinv * czKappa2Reduced (A := A) θ2D + Htildeᵀ)) *ᵥ x₀ +
            (-Kinvᵀ * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ czKappa1Reduced (A := A) θ1D) + cD)) := by
  have hKred_iff : (FD *ᵥ ξ - θ2D *ᵥ x₀ - θ1D = 0 ∧ YA *ᵥ ξ - 1 = 0) ↔
      ξ = Kinv *ᵥ (czKappa2Reduced (A := A) θ2D *ᵥ x₀ + czKappa1Reduced (A := A) θ1D) := by
    have hsys : (FD *ᵥ ξ - θ2D *ᵥ x₀ - θ1D = 0 ∧ YA *ᵥ ξ - 1 = 0) ↔
        czMatrixKReduced FD YA *ᵥ ξ =
          czKappa2Reduced (A := A) θ2D *ᵥ x₀ + czKappa1Reduced (A := A) θ1D := by
      rw [czMatrixKReduced_def, czKappa2Reduced_def, czKappa1Reduced_def, fromRows_mulVec,
        fromRows_mulVec, zero_mulVec]; constructor
      · rintro ⟨hF, hY⟩; ext (i | a)
        · have hi := congr_fun hF i
          simp only [Pi.sub_apply, Pi.zero_apply, Sum.elim_inl, Pi.add_apply] at hi ⊢; linarith
        · have ha := congr_fun hY a
          simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, Sum.elim_inr, Pi.add_apply] at ha ⊢
          linarith
      · intro h; refine ⟨?_, ?_⟩
        · ext i; have hi := congr_fun h (Sum.inl i)
          simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
        · ext a; have ha := congr_fun h (Sum.inr a)
          simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, Pi.one_apply, Pi.sub_apply] at ha ⊢
          linarith
    rw [hsys]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_mulVec, hK1, one_mulVec]⟩
    have hmul := congrArg (Kinv *ᵥ ·) h; rwa [mulVec_mulVec, hK2, one_mulVec] at hmul
  obtain ⟨hT1, hT2⟩ := czMatrixT_inv_of_czMatrixKReduced_inv FD YA hK1 hK2
  constructor
  · rintro ⟨hstat, hF, hY⟩; have hξ := hKred_iff.mp ⟨hF, hY⟩; refine ⟨hξ, ?_⟩
    have hT : czMatrixT FD YA *ᵥ Sum.elim lam muA =
        -((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) := by
      rw [czMatrixT_mulVec_sumElim]; apply eq_neg_of_add_eq_zero_left; rw [← hstat]; abel
    have hmul := congrArg (Kinvᵀ *ᵥ ·) hT
    rw [mulVec_mulVec, hT1, one_mulVec, mulVec_neg, hξ] at hmul; rw [hmul]
    simp only [Matrix.neg_mul, neg_mulVec, mulVec_add, Matrix.mul_add, add_mulVec,
      Matrix.mul_assoc, mulVec_mulVec]; abel
  · rintro ⟨hξ, hdual⟩; obtain ⟨hF, hY⟩ := hKred_iff.mpr hξ; refine ⟨?_, hF, hY⟩
    have hmul := congrArg (czMatrixT FD YA *ᵥ ·) hdual
    have hT_rhs : czMatrixT FD YA *ᵥ
        ((-Kinvᵀ * GDᵀ * (Qtilde * GD * Kinv * czKappa2Reduced (A := A) θ2D + Htildeᵀ)) *ᵥ x₀ +
          (-Kinvᵀ * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ czKappa1Reduced (A := A) θ1D) + cD)) =
        -((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) := by
      rw [hξ, mulVec_add, mulVec_mulVec, mulVec_mulVec]
      simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc (czMatrixT FD YA) Kinvᵀ, hT2,
        Matrix.one_mul, neg_mulVec, mulVec_add, Matrix.mul_add, add_mulVec, Matrix.mul_assoc,
        mulVec_mulVec]; abel
    rw [czMatrixT_mulVec_sumElim, hT_rhs] at hmul
    have hsum : (GDᵀ * Qtilde * GD) *ᵥ ξ + FDᵀ *ᵥ lam + YAᵀ *ᵥ muA +
        (GDᵀ * Htildeᵀ) *ᵥ x₀ + (GDᵀ * Qtilde) *ᵥ cD = (FDᵀ *ᵥ lam + YAᵀ *ᵥ muA) +
          ((GDᵀ * Qtilde * GD) *ᵥ ξ + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀) := by abel
    rw [hsum, hmul, neg_add_cancel]

private lemma exists_kkt_of_czMatrixKReduced_eq {D U n nc A : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n]
    [Fintype nc] [DecidableEq nc] [Fintype A] [DecidableEq A]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ) (YA : Matrix A D ℝ)
    (Kinv : Matrix D (nc ⊕ A) ℝ)
    (hK1 : czMatrixKReduced FD YA * Kinv = 1) (hK2 : Kinv * czMatrixKReduced FD YA = 1)
    (x₀ : n → ℝ) :
    let κ1 := czKappa1Reduced (A := A) θ1D; let κ2 := czKappa2Reduced (A := A) θ2D
    let SA := czMatrixSReduced GD Qtilde Htilde Kinv κ2
    let sA := czVecsReduced GD Qtilde cD Kinv κ1; let ξStar := czOptGenLawReduced Kinv κ1 κ2 x₀
    ∃ (lam : nc → ℝ) (muA : A → ℝ),
      (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
        FDᵀ *ᵥ lam + YAᵀ *ᵥ muA = 0 ∧
      FD *ᵥ ξStar - θ1D - θ2D *ᵥ x₀ = 0 ∧ YA *ᵥ ξStar - 1 = 0 ∧
      muA = czMatrixS2 SA *ᵥ x₀ + czVecs2 sA := by
  intro κ1 κ2 SA sA ξStar
  let dual := SA *ᵥ x₀ + sA; let lam := dual ∘ Sum.inl; let muA := dual ∘ Sum.inr
  have hdual : Sum.elim lam muA =
      (-Kinvᵀ * GDᵀ * (Qtilde * GD * Kinv * κ2 + Htildeᵀ)) *ᵥ x₀ +
        (-Kinvᵀ * GDᵀ * Qtilde) *ᵥ (GD *ᵥ (Kinv *ᵥ κ1) + cD) := by
    dsimp only [lam, muA, dual, SA, sA]; rw [czMatrixSReduced_def, czVecsReduced_def]
    ext (i | a) <;> rfl
  obtain ⟨hstat0, hFD0, hYAStar⟩ := (czFullKKTEq_iff_reduced GD Qtilde Htilde cD FD θ1D θ2D YA
    hK1 hK2 x₀ ξStar lam muA).mpr ⟨czOptGenLawReduced_def _ _ _ _, hdual⟩
  refine ⟨lam, muA, by rw [← hstat0]; abel, by rw [← hFD0]; abel, hYAStar, ?_⟩
  ext a; dsimp only [muA, dual, Function.comp_apply]; rw [Pi.add_apply, czMatrixS2_def, czVecs2_def]
  rfl

/-- **Corollary 4.2 optimality on reduced critical regions** (`main.tex` lines 792–816): when
$\tilde{Q} \succeq 0$ and `czMatrixKReduced FD YA` has two-sided inverse `Kinv`, for every
$x_0 \in \mathrm{czCriticalRegionReduced}$, `czOptInputLawReduced` minimizes `mpqpObj`. -/
theorem isMinOn_mpqpObj_of_mem_czCriticalRegionReduced {n m gU gX gT cT : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT] [Fintype cT] [DecidableEq cT]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosSemidef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
    [DecidablePred (· ∈ Aset)] [DecidableEq Aset]
    (Kinv : Matrix (czGenIdx N gU gX gT) (czEqIdx N n cT ⊕ Aset) ℝ)
    (hK1 : czMatrixKReduced (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) * Kinv = 1)
    (hK2 : Kinv * czMatrixKReduced (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) = 1)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegionReduced
      (inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) Kinv
      (czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT))
      (czKappa2Reduced (A := Aset) (czTheta2D N Ad cT))
      (czMatrixSReduced (czGenD N gX gT GU) Qtilde Htilde Kinv
        (czKappa2Reduced (A := Aset) (czTheta2D N Ad cT)))
      (czVecsReduced (czGenD N gX gT GU) Qtilde (czCenterD N cU) Kinv
        (czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT)))) :
    let cD := czCenterD N cU; let GD := czGenD N gX gT GU
    let κ1 := czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT)
    let κ2 := czKappa2Reduced (A := Aset) (czTheta2D N Ad cT)
    czOptInputLawReduced cD GD Kinv κ1 κ2 x₀ ∈
        czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
      IsMinOn (mpqpObj Qtilde Htilde x₀)
        (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
        (czOptInputLawReduced cD GD Kinv κ1 κ2 x₀) := by
  intro cD GD κ1 κ2
  obtain ⟨hYIStar, hmu_nonneg⟩ := (mem_czCriticalRegionReduced_iff _ _ _ _ _ _ x₀).mp hx₀
  obtain ⟨lam, muA, hstat, hFDStar, hYAStar, hmu_eq⟩ := exists_kkt_of_czMatrixKReduced_eq GD
    Qtilde Htilde cD (czConMatD N Ad Bd GU GX GT FT) (czTheta1D N Ad Bd cU cX cTvec θT)
    (czTheta2D N Ad cT) (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) Kinv hK1 hK2 x₀
  rw [← czOptInputLawReduced_eq_add_mulVec_czOptGenLawReduced]
  exact isMinOn_mpqpObj_of_kkt hQ Aset hstat hFDStar hYAStar hYIStar
    (by rw [hmu_eq]; exact hmu_nonneg)

/-- **Corollary 4.2 strict uniqueness on $\mathrm{CR}_{(\mathbb{A})}^{\circ}$** (`main.tex`
lines 792–816): when $\tilde{Q} \succ 0$ and `czMatrixKReduced FD YA` has two-sided inverse
`Kinv`, the second-order condition holds trivially and `czOptGenLawReduced` is unique. -/
theorem eq_czOptGenLawReduced_of_mem_czCriticalRegionStrictReduced {n m gU gX gT cT : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype gU] [DecidableEq gU]
    [Fintype gX] [DecidableEq gX] [Fintype gT] [DecidableEq gT] [Fintype cT] [DecidableEq cT]
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.PosDef)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ}
    {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    (Aset : Set (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
    [DecidablePred (· ∈ Aset)] [DecidableEq Aset]
    (Kinv : Matrix (czGenIdx N gU gX gT) (czEqIdx N n cT ⊕ Aset) ℝ)
    (hK1 : czMatrixKReduced (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) * Kinv = 1)
    (hK2 : Kinv * czMatrixKReduced (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) = 1)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegionStrictReduced
      (inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset) Kinv
      (czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT))
      (czKappa2Reduced (A := Aset) (czTheta2D N Ad cT))
      (czMatrixSReduced (czGenD N gX gT GU) Qtilde Htilde Kinv
        (czKappa2Reduced (A := Aset) (czTheta2D N Ad cT)))
      (czVecsReduced (czGenD N gX gT GU) Qtilde (czCenterD N cU) Kinv
        (czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT))))
    {ξ : czGenIdx N gU gX gT → ℝ}
    (hξ : ξ ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
    (hmin : IsMinOn (czLiftedObj N Qtilde Htilde cU GU x₀)
      (czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) ξ) :
    ξ = czOptGenLawReduced Kinv
      (czKappa1Reduced (A := Aset) (czTheta1D N Ad Bd cU cX cTvec θT))
      (czKappa2Reduced (A := Aset) (czTheta2D N Ad cT)) x₀ := by
  let cD := czCenterD N cU; let GD := czGenD N gX gT GU
  let FD := czConMatD N Ad Bd GU GX GT FT
  let θ1D := czTheta1D N Ad Bd cU cX cTvec θT; let θ2D := czTheta2D N Ad cT
  let YA := activeRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset
  let κ1 := czKappa1Reduced (A := Aset) θ1D; let κ2 := czKappa2Reduced (A := Aset) θ2D
  let ξStar := czOptGenLawReduced Kinv κ1 κ2 x₀
  obtain ⟨hFD, hY⟩ := mem_czLiftedFeasibleSet_iff.mp hξ
  obtain ⟨lam, muA, hstat, hFDStar, hYAStar, hmu_eq⟩ := exists_kkt_of_czMatrixKReduced_eq GD
    Qtilde Htilde cD FD θ1D θ2D YA Kinv hK1 hK2 x₀
  have hYIStar : inactiveRows (hypercubeMatrix (czGenIdx N gU gX gT)) Aset *ᵥ ξStar - 1 ≤ 0 := by
    dsimp only [ξStar]; rw [czOptGenLawReduced_def]
    exact (mulVec_add_mulVec_sub_one_le_zero_iff _ Kinv κ1 κ2 x₀).mpr hx₀.1
  have hYStar : hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξStar - 1 ≤ 0 :=
    (mulVec_sub_one_le_zero_iff_activeRows_and_inactiveRows _ Aset ξStar).mpr
      ⟨by rw [hYAStar], hYIStar⟩
  have hSO : ∀ z ≠ 0, FD *ᵥ z = 0 → YA *ᵥ z = 0 → 0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z) := by
    intro z hz hFz hYz; exfalso; apply hz
    have hKz : czMatrixKReduced FD YA *ᵥ z = 0 := by
      rw [czMatrixKReduced_def, fromRows_mulVec]
      ext (i | a) <;> [exact congr_fun hFz i; exact congr_fun hYz a]
    have hmul := congrArg (Kinv *ᵥ ·) hKz
    rwa [mulVec_mulVec, hK2, one_mulVec, mulVec_zero] at hmul
  by_contra hne
  have hlt := czLiftedQuadObj_lt_of_secondOrder GD hQ Htilde cD FD θ1D θ2D
    Aset x₀ ξStar ξ lam muA hstat hFDStar hYAStar (fun a ↦ by rw [hmu_eq]; exact hx₀.2 a)
    hSO hFD hY hne
  have hle : czLiftedObj N Qtilde Htilde cU GU x₀ ξ ≤
      czLiftedObj N Qtilde Htilde cU GU x₀ ξStar :=
    hmin (mem_czLiftedFeasibleSet_iff.mpr ⟨hFDStar, hYStar⟩)
  rw [czLiftedObj_def, czLiftedObj_def] at hle; linarith

/-- **Dual-offset discrepancy counterexample**: refutes the printed multiplicative dual offset
formula $s_{(\mathbb{A})}^{\mathrm{printed}}$ (Equation (44), `main.tex:741`). -/
theorem czVecsPrintedScalar_erratum_counterexample :
    ∃ (GD Qtilde Htilde FD θ2D : Matrix (Fin 1) (Fin 1) ℝ) (cD θ1D x₀ : Fin 1 → ℝ)
      (YA : Matrix Empty (Fin 1) ℝ) (ZA : Matrix (Fin 1) Empty ℝ)
      (Tpinv : Matrix (Fin 1 ⊕ Empty) (Fin 1) ℝ)
      (Kinv : Matrix (Fin 1) (Empty ⊕ (Fin 1 ⊕ Empty)) ℝ),
      Qtilde.PosDef ∧ Tpinv * czMatrixT FD YA = 1 ∧
      czMatrixK GD Qtilde FD YA ZA * Kinv = 1 ∧ Kinv * czMatrixK GD Qtilde FD YA ZA = 1 ∧
      (let κ1 := czKappa1 (A := Empty) GD Qtilde cD θ1D ZA
       let κ2 := czKappa2 (A := Empty) GD Htilde θ2D ZA
       let ξStar := czOptGenLaw Kinv κ1 κ2 x₀
       let sRep := czVecs GD Qtilde cD Tpinv Kinv κ1
       let sPr := czVecsPrintedScalar GD Qtilde cD Tpinv Kinv κ1
       (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
         czMatrixT FD YA *ᵥ sRep = 0 ∧
       (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
         czMatrixT FD YA *ᵥ sPr ≠ 0) := by
  let GD : Matrix (Fin 1) (Fin 1) ℝ := 1; let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Htilde : Matrix (Fin 1) (Fin 1) ℝ := 0; let cD : Fin 1 → ℝ := fun _ ↦ 2
  let FD : Matrix (Fin 1) (Fin 1) ℝ := 1; let θ1D : Fin 1 → ℝ := fun _ ↦ 1
  let θ2D : Matrix (Fin 1) (Fin 1) ℝ := 0; let YA : Matrix Empty (Fin 1) ℝ := 0
  let ZA : Matrix (Fin 1) Empty ℝ := 0; let x₀ : Fin 1 → ℝ := 0
  let Tpinv : Matrix (Fin 1 ⊕ Empty) (Fin 1) ℝ := fromRows 1 0
  let Kinv : Matrix (Fin 1) (Empty ⊕ (Fin 1 ⊕ Empty)) ℝ := fromCols 0 (fromCols 1 0)
  refine ⟨GD, Qtilde, Htilde, FD, θ2D, cD, θ1D, x₀, YA, ZA, Tpinv, Kinv,
    PosDef.one, ?_, ?_, ?_, ?_⟩
  · ext (i | a) (j | b) <;> try exact Empty.elim a
    · fin_cases i; fin_cases j; simp [Tpinv, czMatrixT_def, FD]
    · exact Empty.elim b
  · ext (a | (i | a)) (b | (j | b)) <;> try exact Empty.elim a
    · exact Empty.elim b
    · fin_cases i; fin_cases j; simp [Kinv, czMatrixK_def, FD]
    · exact Empty.elim b
  · ext i j; fin_cases i; fin_cases j
    simp [Kinv, czMatrixK_def, FD, Matrix.mul_apply, Fintype.sum_sum_type]
  · dsimp only; refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      simp [GD, Qtilde, Htilde, cD, FD, θ1D, θ2D, YA, ZA, Tpinv, Kinv, x₀,
        czOptGenLaw_def, czVecs_def, czKappa1_def, czKappa2_def, czMatrixT_def, mulVec, dotProduct]
    · have h0 : ((GDᵀ * Qtilde * GD) *ᵥ
          czOptGenLaw Kinv (czKappa1 (A := Empty) GD Qtilde cD θ1D ZA)
            (czKappa2 (A := Empty) GD Htilde θ2D ZA) x₀ +
          (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
          czMatrixT FD YA *ᵥ czVecsPrintedScalar GD Qtilde cD Tpinv Kinv
            (czKappa1 (A := Empty) GD Qtilde cD θ1D ZA)) 0 = 1 := by
        simp [GD, Qtilde, Htilde, cD, FD, θ1D, θ2D, YA, ZA, Tpinv, Kinv, x₀,
          czOptGenLaw_def, czVecsPrintedScalar_def, czKappa1_def, czKappa2_def, czMatrixT_def,
          mulVec, dotProduct]
      intro hbad; have h1 := congr_fun hbad 0; rw [h0] at h1; exact one_ne_zero h1

end Proposition6AndCorollary7

end Papers.arxiv_2511_02433
