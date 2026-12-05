module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Core Definitions for `arXiv:2510.20845v1`

Shared mathematical objects for Michael Arnold Bruna, *"Schur-Convex Curvature on Dihedral
Exponential Families and the Golden-Ratio Stationary Point"* (`arXiv:2510.20845v1`).
-/

public section

namespace Papers.arxiv_2510_20845

open Matrix
open scoped InnerProductSpace MatrixOrder Real

/-! ### Folded Exponential Family and Golden-Ratio Parameters -/

/-- The `k`-th folded exponential sum `S_k(q) = ∑_{s=1}^N s^k q^s`. -/
@[expose]
noncomputable def foldedSum (N k : ℕ) (q : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ k * q ^ s

/-- The `r`-th folded exponential family weight `x_r(q) = q^r / S_0(q)` for `r ∈ {1, ..., N}`. -/
@[expose]
noncomputable def foldedWeight (N : ℕ) (q : ℝ) (r : ℕ) : ℝ :=
  q ^ r / foldedSum N 0 q

/-- The `k`-th folded moment `I_k(q) = S_k(q) / S_0(q)`. -/
@[expose]
noncomputable def foldedMoment (N k : ℕ) (q : ℝ) : ℝ :=
  foldedSum N k q / foldedSum N 0 q

/-- The folded variance `Var(q) = I_2(q) - I_1(q)^2`. -/
@[expose]
noncomputable def foldedVariance (N : ℕ) (q : ℝ) : ℝ :=
  foldedMoment N 2 q - (foldedMoment N 1 q) ^ 2

lemma foldedSum_def (N k : ℕ) (q : ℝ) :
    foldedSum N k q = ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ k * q ^ s := rfl

lemma foldedWeight_def (N : ℕ) (q : ℝ) (r : ℕ) :
    foldedWeight N q r = q ^ r / foldedSum N 0 q := rfl

lemma foldedMoment_def (N k : ℕ) (q : ℝ) :
    foldedMoment N k q = foldedSum N k q / foldedSum N 0 q := rfl

lemma foldedVariance_def (N : ℕ) (q : ℝ) :
    foldedVariance N q = foldedMoment N 2 q - (foldedMoment N 1 q) ^ 2 := rfl

/-- The golden-ratio lock-in parameter `q_⋆ = φ^(-2)`. -/
@[expose]
noncomputable def goldenLockIn : ℝ := Real.goldenRatio ^ (-2 : ℤ)

lemma goldenLockIn_def : goldenLockIn = Real.goldenRatio ^ (-2 : ℤ) := rfl

/-- The logarithmic lock-in parameter `θ_⋆ = ln q_⋆`. -/
@[expose]
noncomputable def thetaStar : ℝ := Real.log goldenLockIn

lemma thetaStar_def : thetaStar = Real.log goldenLockIn := rfl

/-- Linear coefficient `a_m = F_{2m}` in `q_⋆^m = a_m q_⋆ + b_m`. -/
@[expose]
def fibEvenCoeff (m : ℕ) : ℤ := (Nat.fib (2 * m) : ℤ)

lemma fibEvenCoeff_def (m : ℕ) : fibEvenCoeff m = (Nat.fib (2 * m) : ℤ) := rfl

/-- Constant coefficient `b_m = -F_{2m-2}` (with `b_0 = 1`) in `q_⋆^m = a_m q_⋆ + b_m`. -/
@[expose]
def fibShiftCoeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else -((Nat.fib (2 * m - 2) : ℤ))

lemma fibShiftCoeff_def (m : ℕ) :
    fibShiftCoeff m = if m = 0 then 1 else -((Nat.fib (2 * m - 2) : ℤ)) := rfl

/-- The three-cycle moment-derivative proportionality ratio
`Λ(N) = I_2'(θ_⋆) / I_1'(θ_⋆)` at `θ_⋆ = ln(φ^(-2))`. -/
@[expose]
noncomputable def threeCycleLambda (N : ℕ) : ℝ :=
  deriv (fun θ ↦ foldedMoment N 2 (Real.exp θ)) thetaStar /
    deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar

lemma threeCycleLambda_def (N : ℕ) :
    threeCycleLambda N =
      deriv (fun θ ↦ foldedMoment N 2 (Real.exp θ)) thetaStar /
        deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar := rfl

/-! ### Dihedral Action, Equivariance, and Band/Collective Decomposition -/

/-- Standard action of `DihedralGroup N` on `ZMod N → ℝ` by rotations `r i` and reflections
`sr i`. -/
@[expose]
def dihedralVecAction (N : ℕ) : DihedralGroup N → (ZMod N → ℝ) → (ZMod N → ℝ)
  | .r i, v => fun k ↦ v (k + i)
  | .sr i, v => fun k ↦ v (i - k)

@[simp]
lemma dihedralVecAction_r (N : ℕ) (i : ZMod N) (v : ZMod N → ℝ) (k : ZMod N) :
    dihedralVecAction N (.r i) v k = v (k + i) := rfl

@[simp]
lemma dihedralVecAction_sr (N : ℕ) (i : ZMod N) (v : ZMod N → ℝ) (k : ZMod N) :
    dihedralVecAction N (.sr i) v k = v (i - k) := rfl

/-- `MulAction` structure induced by `dihedralVecAction N`. -/
@[instance_reducible, expose]
def mulActionDihedralVec (N : ℕ) : MulAction (DihedralGroup N) (ZMod N → ℝ) where
  smul := dihedralVecAction N
  one_smul v := by ext k; change v (k + 0) = v k; rw [add_zero]
  mul_smul g h v := by
    cases g with
    | r i =>
      cases h with
      | r j => ext k; change v (k + (i + j)) = v ((k + i) + j); rw [add_assoc]
      | sr j => ext k; change v ((j - i) - k) = v (j - (k + i)); congr 1; abel
    | sr i =>
      cases h with
      | r j => ext k; change v ((i + j) - k) = v ((i - k) + j); congr 1; abel
      | sr j => ext k; change v (k + (j - i)) = v (j - (i - k)); congr 1; abel

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` is `D_N`-equivariant if it commutes with
`dihedralVecAction N g` for every `g : DihedralGroup N`. -/
@[expose]
def IsDihedralEquivariantMatrix (N : ℕ) [NeZero N] (M : Matrix (ZMod N) (ZMod N) ℝ) : Prop :=
  ∀ (g : DihedralGroup N) (v : ZMod N → ℝ),
    M *ᵥ dihedralVecAction N g v = dihedralVecAction N g (M *ᵥ v)

lemma isDihedralEquivariantMatrix_iff (N : ℕ) [NeZero N] (M : Matrix (ZMod N) (ZMod N) ℝ) :
    IsDihedralEquivariantMatrix N M ↔
      ∀ (g : DihedralGroup N) (v : ZMod N → ℝ),
        M *ᵥ dihedralVecAction N g v = dihedralVecAction N g (M *ᵥ v) := Iff.rfl

/-- The all-ones vector `1` in `EuclideanSpace ℝ (ZMod N)`. -/
@[expose]
noncomputable def allOnesVec (N : ℕ) : EuclideanSpace ℝ (ZMod N) :=
  (EuclideanSpace.equiv (ZMod N) ℝ).symm (fun _ ↦ 1)

lemma allOnesVec_def (N : ℕ) :
    allOnesVec N = (EuclideanSpace.equiv (ZMod N) ℝ).symm (fun _ ↦ 1) := rfl

@[simp]
lemma allOnesVec_apply (N : ℕ) (k : ZMod N) :
    allOnesVec N k = 1 := rfl

/-- The collective (longitudinal) mode `O = span {1}` in `EuclideanSpace ℝ (ZMod N)`. -/
@[expose]
noncomputable def collectiveSubspace (N : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (ZMod N)) :=
  Submodule.span ℝ {allOnesVec N}

lemma collectiveSubspace_def (N : ℕ) :
    collectiveSubspace N = Submodule.span ℝ {allOnesVec N} := rfl

/-- The band subspace `B = 1⊥ = {v ∈ ℝ^N | ∑_r v_r = 0}` in `EuclideanSpace ℝ (ZMod N)`. -/
@[expose]
noncomputable def bandSubspace (N : ℕ) [NeZero N] :
    Submodule ℝ (EuclideanSpace ℝ (ZMod N)) :=
  (collectiveSubspace N)ᗮ

lemma bandSubspace_def (N : ℕ) [NeZero N] :
    bandSubspace N = (collectiveSubspace N)ᗮ := rfl

/-- Orthogonal projector `P_O = (1 / N) 1 1ᵀ` onto `O = span {1}`. -/
@[expose]
noncomputable def collectiveProjector (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / (N : ℝ)

lemma collectiveProjector_def (N : ℕ) :
    collectiveProjector N = Matrix.of fun _ _ ↦ (1 : ℝ) / (N : ℝ) := rfl

@[simp]
lemma collectiveProjector_apply (N : ℕ) (i j : ZMod N) :
    collectiveProjector N i j = (1 : ℝ) / (N : ℝ) := rfl

/-- Orthogonal projector `P_B = I - (1 / N) 1 1ᵀ` onto `B = 1⊥`. -/
@[expose]
noncomputable def bandProjector (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (1 : Matrix (ZMod N) (ZMod N) ℝ) - collectiveProjector N

lemma bandProjector_def (N : ℕ) :
    bandProjector N = (1 : Matrix (ZMod N) (ZMod N) ℝ) - collectiveProjector N := rfl

@[simp]
lemma bandProjector_apply (N : ℕ) (i j : ZMod N) :
    bandProjector N i j = (1 : Matrix (ZMod N) (ZMod N) ℝ) i j - (1 : ℝ) / (N : ℝ) := rfl

/-- Band-band block `H_{BB}` of `H : Matrix (ZMod N) (ZMod N) ℝ`. -/
@[expose]
noncomputable def dihedralBlockBB (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    Matrix (Fin (Module.finrank ℝ (bandSubspace N)))
      (Fin (Module.finrank ℝ (bandSubspace N))) ℝ :=
  let b := stdOrthonormalBasis ℝ (bandSubspace N)
  Matrix.of fun i j ↦ ⟪(b i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (b j)⟫_ℝ

lemma dihedralBlockBB_def (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBB N H =
      let b := stdOrthonormalBasis ℝ (bandSubspace N)
      Matrix.of fun i j ↦ ⟪(b i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (b j)⟫_ℝ :=
  rfl

@[simp]
lemma dihedralBlockBB_apply (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ)
    (i j : Fin (Module.finrank ℝ (bandSubspace N))) :
    dihedralBlockBB N H i j =
      ⟪((stdOrthonormalBasis ℝ (bandSubspace N) i : bandSubspace N) : EuclideanSpace ℝ (ZMod N)),
        Matrix.toEuclideanLin H (stdOrthonormalBasis ℝ (bandSubspace N) j)⟫_ℝ := rfl

/-- Band-collective block `H_{BO}` of `H : Matrix (ZMod N) (ZMod N) ℝ`. -/
@[expose]
noncomputable def dihedralBlockBO (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    Matrix (Fin (Module.finrank ℝ (bandSubspace N)))
      (Fin (Module.finrank ℝ (collectiveSubspace N))) ℝ :=
  let b := stdOrthonormalBasis ℝ (bandSubspace N)
  let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
  Matrix.of fun i j ↦ ⟪(b i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (c j)⟫_ℝ

lemma dihedralBlockBO_def (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBO N H =
      let b := stdOrthonormalBasis ℝ (bandSubspace N)
      let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
      Matrix.of fun i j ↦ ⟪(b i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (c j)⟫_ℝ :=
  rfl

@[simp]
lemma dihedralBlockBO_apply (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ)
    (i : Fin (Module.finrank ℝ (bandSubspace N)))
    (j : Fin (Module.finrank ℝ (collectiveSubspace N))) :
    dihedralBlockBO N H i j =
      ⟪((stdOrthonormalBasis ℝ (bandSubspace N) i : bandSubspace N) : EuclideanSpace ℝ (ZMod N)),
        Matrix.toEuclideanLin H (stdOrthonormalBasis ℝ (collectiveSubspace N) j)⟫_ℝ := rfl

/-- Collective-band block `H_{OB}` of `H : Matrix (ZMod N) (ZMod N) ℝ`. -/
@[expose]
noncomputable def dihedralBlockOB (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    Matrix (Fin (Module.finrank ℝ (collectiveSubspace N)))
      (Fin (Module.finrank ℝ (bandSubspace N))) ℝ :=
  let b := stdOrthonormalBasis ℝ (bandSubspace N)
  let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
  Matrix.of fun i j ↦ ⟪(c i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (b j)⟫_ℝ

lemma dihedralBlockOB_def (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockOB N H =
      let b := stdOrthonormalBasis ℝ (bandSubspace N)
      let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
      Matrix.of fun i j ↦ ⟪(c i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (b j)⟫_ℝ :=
  rfl

@[simp]
lemma dihedralBlockOB_apply (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ)
    (i : Fin (Module.finrank ℝ (collectiveSubspace N)))
    (j : Fin (Module.finrank ℝ (bandSubspace N))) :
    dihedralBlockOB N H i j =
      ⟪((stdOrthonormalBasis ℝ (collectiveSubspace N) i : collectiveSubspace N) :
          EuclideanSpace ℝ (ZMod N)),
        Matrix.toEuclideanLin H (stdOrthonormalBasis ℝ (bandSubspace N) j)⟫_ℝ := rfl

/-- Collective-collective block `H_{OO}` of `H : Matrix (ZMod N) (ZMod N) ℝ`. -/
@[expose]
noncomputable def dihedralBlockOO (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    Matrix (Fin (Module.finrank ℝ (collectiveSubspace N)))
      (Fin (Module.finrank ℝ (collectiveSubspace N))) ℝ :=
  let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
  Matrix.of fun i j ↦ ⟪(c i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (c j)⟫_ℝ

lemma dihedralBlockOO_def (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockOO N H =
      let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
      Matrix.of fun i j ↦ ⟪(c i : EuclideanSpace ℝ (ZMod N)), Matrix.toEuclideanLin H (c j)⟫_ℝ :=
  rfl

@[simp]
lemma dihedralBlockOO_apply (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ)
    (i j : Fin (Module.finrank ℝ (collectiveSubspace N))) :
    dihedralBlockOO N H i j =
      ⟪((stdOrthonormalBasis ℝ (collectiveSubspace N) i : collectiveSubspace N) :
          EuclideanSpace ℝ (ZMod N)),
        Matrix.toEuclideanLin H (stdOrthonormalBasis ℝ (collectiveSubspace N) j)⟫_ℝ := rfl

/-! ### Schur Complement, Curvature, and Variational Carriers -/

/-- The Schur complement `H_{BB} - H_{BO} H_{OO}⁻¹ H_{OB}` eliminating the collective block.
When `H_{OB} = H_{BO}ᵀ`, this coincides with `PaperLib`'s `Matrix.schurComplement`. -/
@[expose]
noncomputable def schurComplementBlock {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) : Matrix m m ℝ :=
  H_BB - H_BO * H_OO⁻¹ * H_OB

lemma schurComplementBlock_def {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) :
    schurComplementBlock H_BB H_BO H_OB H_OO = H_BB - H_BO * H_OO⁻¹ * H_OB := rfl

@[simp]
lemma schurComplementBlock_eq_schurComplement {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) (H_OO : Matrix n n ℝ) :
    schurComplementBlock H_BB H_BO H_BOᵀ H_OO = Matrix.schurComplement H_BB H_BO H_OO := by
  simp [schurComplementBlock, Matrix.schurComplement_eq_sub_transpose]

/-- The band-normalized Schur curvature
`κ_Schur = (1 / dim B) Tr(H_{BB} - H_{BO} H_{OO}⁻¹ H_{OB})`. -/
@[expose]
noncomputable def schurCurvature {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) : ℝ :=
  (schurComplementBlock H_BB H_BO H_OB H_OO).trace / (Fintype.card m : ℝ)

lemma schurCurvature_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) :
    schurCurvature H_BB H_BO H_OB H_OO =
      (schurComplementBlock H_BB H_BO H_OB H_OO).trace / (Fintype.card m : ℝ) := rfl

/-- Band-normalized Schur curvature of `H : Matrix (ZMod N) (ZMod N) ℝ` with respect to the
canonical orthogonal decomposition `B ⊕ O = 1⊥ ⊕ span {1}`. -/
@[expose]
noncomputable def dihedralSchurCurvature (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) : ℝ :=
  schurCurvature (dihedralBlockBB N H) (dihedralBlockBO N H)
    (dihedralBlockOB N H) (dihedralBlockOO N H)

lemma dihedralSchurCurvature_def (N : ℕ) [NeZero N] (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralSchurCurvature N H =
      schurCurvature (dihedralBlockBB N H) (dihedralBlockBO N H)
        (dihedralBlockOB N H) (dihedralBlockOO N H) := rfl

/-- The variational matrix quadratic form `H_{BB} + H_{BO} Y + Yᵀ H_{OB} + Yᵀ H_{OO} Y`. -/
@[expose]
def schurQuadraticForm {m n : Type*} [Fintype n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) (Y : Matrix n m ℝ) : Matrix m m ℝ :=
  H_BB + H_BO * Y + Yᵀ * H_OB + Yᵀ * H_OO * Y

lemma schurQuadraticForm_def {m n : Type*} [Fintype n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) (Y : Matrix n m ℝ) :
    schurQuadraticForm H_BB H_BO H_OB H_OO Y =
      H_BB + H_BO * Y + Yᵀ * H_OB + Yᵀ * H_OO * Y := rfl

/-- The unique variational minimizer `Y_⋆ = -H_{OO}⁻¹ H_{OB}`. -/
@[expose]
noncomputable def schurMinimizer {m n : Type*} [Fintype n] [DecidableEq n]
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) : Matrix n m ℝ :=
  -(H_OO⁻¹ * H_OB)

lemma schurMinimizer_def {m n : Type*} [Fintype n] [DecidableEq n]
    (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ) :
    schurMinimizer H_OB H_OO = -(H_OO⁻¹ * H_OB) := rfl

/-- The rectangular factor `W(Y) = [I_B; Y]` of size `(dim B + dim O) × dim B`. -/
@[expose]
def psdWeightFactor {m n : Type*} [DecidableEq m] (Y : Matrix n m ℝ) : Matrix (m ⊕ n) m ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl a => (1 : Matrix m m ℝ) a j
    | Sum.inr b => Y b j

lemma psdWeightFactor_def {m n : Type*} [DecidableEq m] (Y : Matrix n m ℝ) :
    psdWeightFactor Y = Matrix.of fun i j ↦ match i with
      | Sum.inl a => (1 : Matrix m m ℝ) a j
      | Sum.inr b => Y b j := rfl

@[simp]
lemma psdWeightFactor_apply_inl {m n : Type*} [DecidableEq m] (Y : Matrix n m ℝ) (a j : m) :
    psdWeightFactor Y (Sum.inl a) j = (1 : Matrix m m ℝ) a j := rfl

@[simp]
lemma psdWeightFactor_apply_inr {m n : Type*} [DecidableEq m] (Y : Matrix n m ℝ) (b : n) (j : m) :
    psdWeightFactor Y (Sum.inr b) j = Y b j := rfl

/-- The positive-semidefinite weight matrix `M(Y) = W(Y) W(Y)ᵀ = [I_B, Yᵀ; Y, Y Yᵀ]`. -/
@[expose]
def psdWeightMatrix {m n : Type*} [Fintype m] [DecidableEq m] (Y : Matrix n m ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  psdWeightFactor Y * (psdWeightFactor Y)ᵀ

lemma psdWeightMatrix_def {m n : Type*} [Fintype m] [DecidableEq m] (Y : Matrix n m ℝ) :
    psdWeightMatrix Y = psdWeightFactor Y * (psdWeightFactor Y)ᵀ := rfl

/-- Positive-semidefinite exponential-sum matrix family
`H(θ) = C_0 + ∑_{s ∈ S} e^{s θ} C_s`. -/
@[expose]
noncomputable def psdExpSum {ι : Type*}
    (C₀ : Matrix ι ι ℝ) (S : Finset ℤ) (C : ℤ → Matrix ι ι ℝ) (θ : ℝ) : Matrix ι ι ℝ :=
  C₀ + ∑ s ∈ S, Real.exp ((s : ℝ) * θ) • C s

lemma psdExpSum_def {ι : Type*}
    (C₀ : Matrix ι ι ℝ) (S : Finset ℤ) (C : ℤ → Matrix ι ι ℝ) (θ : ℝ) :
    psdExpSum C₀ S C θ = C₀ + ∑ s ∈ S, Real.exp ((s : ℝ) * θ) • C s := rfl

/-! ### Quadratic Folded Law, Reduced Functional, and Two-Point System -/

/-- The quadratic folded law `A I_1(q)^2 + B (I_2(q) - I_1(q)^2)`. -/
@[expose]
noncomputable def quadraticFoldedLaw (N : ℕ) (A B q : ℝ) : ℝ :=
  A * (foldedMoment N 1 q) ^ 2 + B * foldedVariance N q

lemma quadraticFoldedLaw_def (N : ℕ) (A B q : ℝ) :
    quadraticFoldedLaw N A B q = A * (foldedMoment N 1 q) ^ 2 + B * foldedVariance N q := rfl

/-- The reduced functional `F_red(θ) = N - (4 I_1(e^θ)^2) / (N m_ρ^2) + κ(θ) / N`. -/
@[expose]
noncomputable def reducedFunctional (N : ℕ) (mRhoSq : ℝ) (κ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (N : ℝ) - 4 * (foldedMoment N 1 (Real.exp θ)) ^ 2 / ((N : ℝ) * mRhoSq) + κ θ / (N : ℝ)

lemma reducedFunctional_def (N : ℕ) (mRhoSq : ℝ) (κ : ℝ → ℝ) (θ : ℝ) :
    reducedFunctional N mRhoSq κ θ =
      (N : ℝ) - 4 * (foldedMoment N 1 (Real.exp θ)) ^ 2 / ((N : ℝ) * mRhoSq) + κ θ / (N : ℝ) :=
  rfl

/-- Closed-form coefficient `A` recovered from two sample points `(M_a, V_a, K_a)` and
`(M_b, V_b, K_b)`. -/
@[expose]
noncomputable def twoPointCoeffA (Ma Va Ka Mb Vb Kb : ℝ) : ℝ :=
  (Ka * Vb - Kb * Va) / (Ma * Vb - Mb * Va)

lemma twoPointCoeffA_def (Ma Va Ka Mb Vb Kb : ℝ) :
    twoPointCoeffA Ma Va Ka Mb Vb Kb = (Ka * Vb - Kb * Va) / (Ma * Vb - Mb * Va) := rfl

/-- Closed-form coefficient `B` recovered from two sample points `(M_a, V_a, K_a)` and
`(M_b, V_b, K_b)`. -/
@[expose]
noncomputable def twoPointCoeffB (Ma Va Ka Mb Vb Kb : ℝ) : ℝ :=
  (Ma * Kb - Mb * Ka) / (Ma * Vb - Mb * Va)

lemma twoPointCoeffB_def (Ma Va Ka Mb Vb Kb : ℝ) :
    twoPointCoeffB Ma Va Ka Mb Vb Kb = (Ma * Kb - Mb * Ka) / (Ma * Vb - Mb * Va) := rfl

end Papers.arxiv_2510_20845
