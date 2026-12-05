module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PCP-Free APX-Hardness of MDP and NCP (`arXiv:2503.11131`)

This module defines the computational problems, encodings, promise gap problems, and
quasipolynomial-time hardness notions for `arXiv:2503.11131` (Sections 1, 2, 3, and 5):

- **MDP and NCP instances and encodings** (Definitions 1 and 2, `main.tex:112-120`): linear
  subspaces (`MDPInstance`) and affine subspaces (`NCPInstance`) of `F ^ n` encoded by bases,
  together with gap promise problems (`GapMDPWithFactor`, `DistGapMDPWithFactor`,
  `GapNCPWithFactor`), constant-factor and `2 ^ (log_2 n ^ (1 - ε))` specializations,
  `GapRNC` (Remark 14, `main.tex:403-410`), and direct approximation-algorithm predicates.
- **Homogeneous quadratic equations** (Section 2.1, Proposition `prop:quadeq`, `main.tex:172-188`):
  `QuadEqSystem`, quadratic form evaluation `evalQuadMatrix`, and the promise problems
  `HomQuadEqPromise` and `DistHomQuadEqPromise`.
- **Quasipolynomial time and Quasi-NP-hardness** (`main.tex:134`): `QP`, `QuasiPolyReducible`,
  `QuasiNPHard`, composition with polynomial-time reductions on either side, and the consequence
  that solving a Quasi-NP-hard promise problem in `PromiseP` puts `NP ⊆ QP`.
- **`ε`-balanced linear codes** (Definition `def:eps-balanced`, `main.tex:267-276`):
  `IsEpsBalanced`.
-/

public section

namespace Papers.arxiv_2503_11131

open Cslib.Complexity Turing.MultiTapeTM Filter

/-! ### Vector and matrix list helpers -/

/-- Interpret a list of field elements as a vector in `Fin n → F`, zero-padded past the end. -/
@[expose] def vecOfList {F : Type*} [Zero F] (n : ℕ) (l : List F) : Fin n → F :=
  fun i => l.getD i.val 0

/-- Coordinate projection of `vecOfList`. -/
theorem vecOfList_apply {F : Type*} [Zero F] (n : ℕ) (l : List F) (i : Fin n) :
    vecOfList n l i = l.getD i.val 0 := by
  rfl

/-- Interpret a list of rows as an `n × m` matrix over `F`, zero-padded past the end. -/
@[expose] def matOfList {F : Type*} [Zero F] (n m : ℕ) (rows : List (List F)) :
    Matrix (Fin n) (Fin m) F :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- Entry projection of `matOfList`. -/
theorem matOfList_apply {F : Type*} [Zero F] (n m : ℕ) (rows : List (List F))
    (i : Fin n) (j : Fin m) :
    matOfList n m rows i j = (rows.getD i.val []).getD j.val 0 := by
  rfl

/-- The Hamming weight of a matrix `M : Matrix ι κ F` as the number of nonzero entries. -/
def matrixHammingWeight {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F] [DecidableEq F]
    (M : Matrix ι κ F) : ℕ :=
  (Finset.univ.filter fun p : ι × κ => M p.1 p.2 ≠ 0).card

/-- `matrixHammingWeight M` equals the Hamming norm of `M` viewed as a word on `ι × κ`. -/
theorem matrixHammingWeight_eq_hammingNorm {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [Zero F] [DecidableEq F] (M : Matrix ι κ F) :
    matrixHammingWeight M = hammingNorm (fun p : ι × κ => M p.1 p.2) := by
  rfl

/-- `matrixHammingWeight M` is the sum of the Hamming weights of its rows. -/
theorem matrixHammingWeight_eq_sum_rows {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [Zero F] [DecidableEq F] (M : Matrix ι κ F) :
    matrixHammingWeight M = ∑ i : ι, hammingNorm (M i) := by
  simp only [matrixHammingWeight, hammingNorm, Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- The Hamming weight of an outer product `Matrix.vecMulVec u v` is the product of the Hamming
weights of `u` and `v`. -/
theorem matrixHammingWeight_vecMulVec {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [MulZeroClass F] [NoZeroDivisors F] [DecidableEq F] (u : ι → F) (v : κ → F) :
    matrixHammingWeight (Matrix.vecMulVec u v) = hammingNorm u * hammingNorm v := by
  simp only [matrixHammingWeight, hammingNorm]
  have h : (Finset.univ.filter fun p : ι × κ => Matrix.vecMulVec u v p.1 p.2 ≠ 0) =
      (Finset.univ.filter fun i : ι => u i ≠ 0) ×ˢ (Finset.univ.filter fun j : κ => v j ≠ 0) := by
    ext ⟨i, j⟩
    simp [Matrix.vecMulVec_apply]
  rw [h, Finset.card_product]

/-- Entrywise inner product `Q(X) = ∑ i, ∑ j, Q i j * X i j` of two `n × n` matrices
(`main.tex:172-173`). -/
def evalQuadMatrix {n : ℕ} {F : Type*} [Semiring F]
    (Q X : Matrix (Fin n) (Fin n) F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * X i j

/-- Unfolding formula for `evalQuadMatrix`. -/
theorem evalQuadMatrix_eq {n : ℕ} {F : Type*} [Semiring F]
    (Q X : Matrix (Fin n) (Fin n) F) :
    evalQuadMatrix Q X = ∑ i : Fin n, ∑ j : Fin n, Q i j * X i j := by
  rfl

/-- `evalQuadMatrix Q` is additive in `X`. -/
theorem evalQuadMatrix_add {n : ℕ} {F : Type*} [Semiring F]
    (Q X Y : Matrix (Fin n) (Fin n) F) :
    evalQuadMatrix Q (X + Y) = evalQuadMatrix Q X + evalQuadMatrix Q Y := by
  simp only [evalQuadMatrix, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- `evalQuadMatrix Q` commutes with scalar multiplication in `X`. -/
theorem evalQuadMatrix_smul {n : ℕ} {F : Type*} [CommSemiring F]
    (Q X : Matrix (Fin n) (Fin n) F) (c : F) :
    evalQuadMatrix Q (c • X) = c * evalQuadMatrix Q X := by
  simp only [evalQuadMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `evalQuadMatrix Q (x xᵀ) = ∑ i, ∑ j, Q i j * x i * x j` (`main.tex:173`). -/
theorem evalQuadMatrix_vecMulVec {n : ℕ} {F : Type*} [Semiring F]
    (Q : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    evalQuadMatrix Q (Matrix.vecMulVec x x) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * (x i * x j) := by
  rfl

/-! ### `ε`-balanced linear codes (Definition `def:eps-balanced`, `main.tex:267-276`) -/

/-- A linear map `C : (Fin n → F) →ₗ[F] (Fin N → F)` is **`ε`-balanced** with distance parameter
`d` if every nonzero codeword `C x` has Hamming weight in `[d, (1 + ε) * d]`
(`main.tex:267-276`, Definition `def:eps-balanced`). -/
def IsEpsBalanced {F : Type*} [Semiring F] [DecidableEq F] {n N : ℕ}
    (C : (Fin n → F) →ₗ[F] (Fin N → F)) (ε : ℝ) (d : ℕ) : Prop :=
  ∀ x : Fin n → F, x ≠ 0 →
    (d : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧ (hammingNorm (C x) : ℝ) ≤ (1 + ε) * (d : ℝ)

/-- Every `ε`-balanced linear code with `1 ≤ d` is injective. -/
theorem IsEpsBalanced.injective {F : Type*} [Ring F] [DecidableEq F] {n N : ℕ}
    {C : (Fin n → F) →ₗ[F] (Fin N → F)} {ε : ℝ} {d : ℕ}
    (hC : IsEpsBalanced C ε d) (hd : 1 ≤ d) : Function.Injective C := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlb := (hC x hx0).1
  rw [hx, hammingNorm_zero, Nat.cast_zero] at hlb
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Weight bounds for a nonzero codeword of an `ε`-balanced linear code. -/
theorem IsEpsBalanced.bounds {F : Type*} [Semiring F] [DecidableEq F] {n N : ℕ}
    {C : (Fin n → F) →ₗ[F] (Fin N → F)} {ε : ℝ} {d : ℕ}
    (hC : IsEpsBalanced C ε d) {x : Fin n → F} (hx : x ≠ 0) :
    (d : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧ (hammingNorm (C x) : ℝ) ≤ (1 + ε) * (d : ℝ) :=
  hC x hx

/-- Unfolding characterization of `IsEpsBalanced`. -/
theorem isEpsBalanced_iff {F : Type*} [Semiring F] [DecidableEq F] {n N : ℕ}
    {C : (Fin n → F) →ₗ[F] (Fin N → F)} {ε : ℝ} {d : ℕ} :
    IsEpsBalanced C ε d ↔
      ∀ x : Fin n → F, x ≠ 0 →
        (d : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧ (hammingNorm (C x) : ℝ) ≤ (1 + ε) * (d : ℝ) := by
  rfl

/-! ### Homogeneous quadratic equations (Section 2.1, `main.tex:171-188`) -/

/-- An instance of the Homogeneous Quadratic Equations problem over `F`: `numVars` variables and a
list of `numVars × numVars` coefficient matrices `Q₁, …, Qₘ` (`main.tex:172-188`). -/
@[ext]
structure QuadEqSystem (F : Type) where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- Coefficient matrices `Q₁, …, Qₘ`, each represented as a list of rows. -/
  equations : List (List (List F))

/-- Binary encoding of a `QuadEqSystem F`: `numVars` in unary, followed by the framed list of
coefficient matrices over `encFinite F`. -/
noncomputable def encQuadEqSystem (F : Type) [Finite F] : QuadEqSystem F ↪ List Bool :=
  ⟨fun sys => encPair encUnary (encList (encList (encList (encFinite F))))
      (sys.numVars, sys.equations),
    fun a b h => by
      have hab := (encPair encUnary _).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      exact congrArg₂ QuadEqSystem.mk hab.1 hab.2⟩

/-- Unfolding formula for `encQuadEqSystem`. -/
theorem encQuadEqSystem_apply {F : Type} [Finite F] (sys : QuadEqSystem F) :
    encQuadEqSystem F sys =
      encPair encUnary (encList (encList (encList (encFinite F))))
        (sys.numVars, sys.equations) := by
  rfl

/-- A vector `x : Fin sys.numVars → F` satisfies all equations of `sys`. -/
def QuadEqSystem.SatisfiedBy {F : Type} [Semiring F] (sys : QuadEqSystem F)
    (x : Fin sys.numVars → F) : Prop :=
  ∀ Q ∈ sys.equations,
    evalQuadMatrix (matOfList sys.numVars sys.numVars Q) (Matrix.vecMulVec x x) = 0

/-- Unfolding formula for `QuadEqSystem.SatisfiedBy`. -/
theorem QuadEqSystem.satisfiedBy_iff {F : Type} [Semiring F] (sys : QuadEqSystem F)
    (x : Fin sys.numVars → F) :
    sys.SatisfiedBy x ↔
      ∀ Q ∈ sys.equations,
        evalQuadMatrix (matOfList sys.numVars sys.numVars Q) (Matrix.vecMulVec x x) = 0 := by
  rfl

/-- The Homogeneous Quadratic Equations promise problem over `F` (`main.tex:179-186`,
Proposition `prop:quadeq`). -/
def HomQuadEqPromise (F : Type) [Field F] : PromiseProblem (QuadEqSystem F) where
  yes := {sys | ∃ x : Fin sys.numVars → F, x ≠ 0 ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ sys.SatisfiedBy x}
  no := {sys | ∀ x : Fin sys.numVars → F, x ≠ 0 → ¬ sys.SatisfiedBy x}
  disjoint := Set.disjoint_left.mpr fun _ ⟨x, hx0, _, hsat⟩ hno => hno x hx0 hsat

/-- YES-instance characterization of `HomQuadEqPromise`. -/
theorem mem_homQuadEqPromise_yes {F : Type} [Field F] {sys : QuadEqSystem F} :
    sys ∈ (HomQuadEqPromise F).yes ↔
      ∃ x : Fin sys.numVars → F, x ≠ 0 ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ sys.SatisfiedBy x := by
  rfl

/-- NO-instance characterization of `HomQuadEqPromise`. -/
theorem mem_homQuadEqPromise_no {F : Type} [Field F] {sys : QuadEqSystem F} :
    sys ∈ (HomQuadEqPromise F).no ↔
      ∀ x : Fin sys.numVars → F, x ≠ 0 → ¬ sys.SatisfiedBy x := by
  rfl

/-- The Homogeneous Quadratic Equations promise problem with the distinguished-coordinate property
`xₙ = 1` (`main.tex:187`, Proposition `prop:quadeq`). -/
def DistHomQuadEqPromise (F : Type) [Field F] : PromiseProblem (QuadEqSystem F) where
  yes := {sys | ∃ hpos : 0 < sys.numVars,
    ∃ x : Fin sys.numVars → F, x ≠ 0 ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
      x ⟨sys.numVars - 1, Nat.sub_lt hpos Nat.one_pos⟩ = 1 ∧ sys.SatisfiedBy x}
  no := {sys | 0 < sys.numVars ∧ ∀ x : Fin sys.numVars → F, x ≠ 0 → ¬ sys.SatisfiedBy x}
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, x, hx0, _, _, hsat⟩ ⟨_, hno⟩ => hno x hx0 hsat

/-- YES-instance characterization of `DistHomQuadEqPromise`. -/
theorem mem_distHomQuadEqPromise_yes {F : Type} [Field F] {sys : QuadEqSystem F} :
    sys ∈ (DistHomQuadEqPromise F).yes ↔
      ∃ hpos : 0 < sys.numVars,
        ∃ x : Fin sys.numVars → F, x ≠ 0 ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
          x ⟨sys.numVars - 1, Nat.sub_lt hpos Nat.one_pos⟩ = 1 ∧ sys.SatisfiedBy x := by
  rfl

/-- NO-instance characterization of `DistHomQuadEqPromise`. -/
theorem mem_distHomQuadEqPromise_no {F : Type} [Field F] {sys : QuadEqSystem F} :
    sys ∈ (DistHomQuadEqPromise F).no ↔
      0 < sys.numVars ∧ ∀ x : Fin sys.numVars → F, x ≠ 0 → ¬ sys.SatisfiedBy x := by
  rfl

/-! ### MDP and NCP instances, encodings, and gap promise problems (Definitions 1 & 2) -/

/-- An instance of the Minimum Distance Problem (MDP) over `F`: a linear subspace `V ⊆ F ^ dim`
encoded by a list of basis vectors (`main.tex:118-120`, Definition 2). -/
@[ext]
structure MDPInstance (F : Type) where
  /-- Ambient block length `n`. -/
  dim : ℕ
  /-- Basis vectors of the subspace `V ⊆ F ^ dim`. -/
  basis : List (List F)

/-- Binary encoding of an `MDPInstance F`: `dim` in unary and `basis` as a framed list of vectors
over `encFinite F`. -/
noncomputable def encMDPInstance (F : Type) [Finite F] : MDPInstance F ↪ List Bool :=
  ⟨fun inst => encPair encUnary (encList (encList (encFinite F))) (inst.dim, inst.basis),
    fun a b h => by
      have hab := (encPair encUnary _).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      exact congrArg₂ MDPInstance.mk hab.1 hab.2⟩

/-- The `i`-th basis vector of an `MDPInstance` as a vector in `Fin inst.dim → F`. -/
@[expose] def MDPInstance.basisVec {F : Type} [Zero F] (inst : MDPInstance F)
    (i : Fin inst.basis.length) : Fin inst.dim → F :=
  vecOfList inst.dim inst.basis[i.val]

/-- Coordinate projection of `MDPInstance.basisVec`. -/
theorem MDPInstance.basisVec_apply {F : Type} [Zero F] (inst : MDPInstance F)
    (i : Fin inst.basis.length) (j : Fin inst.dim) :
    inst.basisVec i j = inst.basis[i.val].getD j.val 0 := by
  rfl

/-- The linear subspace `V ⊆ F ^ dim` spanned by the basis of `inst` (`TauCeti.LinearCode`). -/
def MDPInstance.toSubspace {F : Type} [Field F] (inst : MDPInstance F) :
    Submodule F (Fin inst.dim → F) :=
  Submodule.span F (Set.range inst.basisVec)

/-- `inst` is well-formed when every basis vector has length `dim` and the basis vectors are
linearly independent over `F`. -/
def MDPInstance.IsWellFormed {F : Type} [Field F] (inst : MDPInstance F) : Prop :=
  (∀ v ∈ inst.basis, v.length = inst.dim) ∧ LinearIndependent F inst.basisVec

/-- `inst` is a nontrivial well-formed MDP instance (`V ≠ ⊥`). -/
def MDPInstance.IsNontrivial {F : Type} [Field F] (inst : MDPInstance F) : Prop :=
  inst.IsWellFormed ∧ inst.toSubspace ≠ ⊥

/-- A gap-MDP instance pairs a subspace `mdp` with a distance threshold `threshold` (`k`). -/
@[ext]
structure GapMDPInstance (F : Type) where
  /-- The input subspace `V ⊆ F ^ dim`. -/
  mdp : MDPInstance F
  /-- The Hamming weight threshold `k`. -/
  threshold : ℕ

/-- Binary encoding of a `GapMDPInstance F`: `mdp` via `encMDPInstance` and `threshold` in binary
(`encNat`). -/
noncomputable def encGapMDP (F : Type) [Finite F] : GapMDPInstance F ↪ List Bool :=
  ⟨fun inst => encPair (encMDPInstance F) encNat (inst.mdp, inst.threshold),
    fun a b h => by
      have hab := (encPair (encMDPInstance F) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      exact congrArg₂ GapMDPInstance.mk hab.1 hab.2⟩

/-- An instance of the Nearest Codeword Problem (NCP) over `F`: an affine subspace
`V = shift + span(basis) ⊆ F ^ dim` encoded by a shift vector and a basis
(`main.tex:112-114`, Definition 1). -/
@[ext]
structure NCPInstance (F : Type) where
  /-- Ambient block length `n`. -/
  dim : ℕ
  /-- A base point `b ∈ V` of the affine subspace. -/
  shift : List F
  /-- Basis vectors of the linear direction subspace `W ⊆ F ^ dim`. -/
  basis : List (List F)

/-- Binary encoding of an `NCPInstance F`: `dim` in unary, `shift`, and `basis` over
`encFinite F`. -/
noncomputable def encNCPInstance (F : Type) [Finite F] : NCPInstance F ↪ List Bool :=
  ⟨fun inst => encPair encUnary (encPair (encList (encFinite F))
      (encList (encList (encFinite F)))) (inst.dim, inst.shift, inst.basis),
    fun a b h => by
      have hab := (encPair encUnary _).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- The shift vector of an `NCPInstance` in `Fin inst.dim → F`. -/
@[expose] def NCPInstance.shiftVec {F : Type} [Zero F] (inst : NCPInstance F) : Fin inst.dim → F :=
  vecOfList inst.dim inst.shift

/-- Unfolding formula for `NCPInstance.shiftVec`. -/
theorem NCPInstance.shiftVec_eq {F : Type} [Zero F] (inst : NCPInstance F) :
    inst.shiftVec = vecOfList inst.dim inst.shift := by
  rfl

/-- Coordinate projection of `NCPInstance.shiftVec`. -/
theorem NCPInstance.shiftVec_apply {F : Type} [Zero F] (inst : NCPInstance F) (j : Fin inst.dim) :
    inst.shiftVec j = inst.shift.getD j.val 0 := by
  rfl

/-- The `i`-th direction basis vector of an `NCPInstance` in `Fin inst.dim → F`. -/
@[expose] def NCPInstance.basisVec {F : Type} [Zero F] (inst : NCPInstance F)
    (i : Fin inst.basis.length) : Fin inst.dim → F :=
  vecOfList inst.dim inst.basis[i.val]

/-- Coordinate projection of `NCPInstance.basisVec`. -/
theorem NCPInstance.basisVec_apply {F : Type} [Zero F] (inst : NCPInstance F)
    (i : Fin inst.basis.length) (j : Fin inst.dim) :
    inst.basisVec i j = inst.basis[i.val].getD j.val 0 := by
  rfl

/-- The linear direction subspace `W ⊆ F ^ dim` of an `NCPInstance`. -/
def NCPInstance.toDirection {F : Type} [Field F] (inst : NCPInstance F) :
    Submodule F (Fin inst.dim → F) :=
  Submodule.span F (Set.range inst.basisVec)

/-- The affine subspace `V = shift + W ⊆ F ^ dim` of an `NCPInstance`. -/
def NCPInstance.toAffineSubspace {F : Type} [Field F] (inst : NCPInstance F) :
    AffineSubspace F (Fin inst.dim → F) :=
  AffineSubspace.mk' inst.shiftVec inst.toDirection

/-- Membership in `inst.toAffineSubspace`: `x ∈ V ↔ x - shift ∈ W`. -/
theorem NCPInstance.mem_toAffineSubspace_iff {F : Type} [Field F] (inst : NCPInstance F)
    (x : Fin inst.dim → F) :
    x ∈ inst.toAffineSubspace ↔ ∃ w ∈ inst.toDirection, x = inst.shiftVec + w := by
  rw [toAffineSubspace, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · intro hx
    exact ⟨x - inst.shiftVec, hx, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [add_sub_cancel_left] using hw

/-- `inst` is well-formed when `shift` and every basis vector have length `dim` and the basis
vectors are linearly independent over `F`. -/
def NCPInstance.IsWellFormed {F : Type} [Field F] (inst : NCPInstance F) : Prop :=
  inst.shift.length = inst.dim ∧
    (∀ v ∈ inst.basis, v.length = inst.dim) ∧ LinearIndependent F inst.basisVec

/-- A gap-NCP instance pairs an affine subspace `ncp` with a weight threshold `threshold` (`k`). -/
@[ext]
structure GapNCPInstance (F : Type) where
  /-- The input affine subspace `V ⊆ F ^ dim`. -/
  ncp : NCPInstance F
  /-- The Hamming weight threshold `k`. -/
  threshold : ℕ

/-- Binary encoding of a `GapNCPInstance F`: `ncp` via `encNCPInstance` and `threshold` in binary
(`encNat`). -/
noncomputable def encGapNCP (F : Type) [Finite F] : GapNCPInstance F ↪ List Bool :=
  ⟨fun inst => encPair (encNCPInstance F) encNat (inst.ncp, inst.threshold),
    fun a b h => by
      have hab := (encPair (encNCPInstance F) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      exact congrArg₂ GapNCPInstance.mk hab.1 hab.2⟩

/-- Unfolding formula for `encMDPInstance`. -/
theorem encMDPInstance_apply {F : Type} [Finite F] (inst : MDPInstance F) :
    encMDPInstance F inst =
      encPair encUnary (encList (encList (encFinite F))) (inst.dim, inst.basis) := by
  rfl

/-- Unfolding formula for `encGapMDP`. -/
theorem encGapMDP_apply {F : Type} [Finite F] (inst : GapMDPInstance F) :
    encGapMDP F inst = encPair (encMDPInstance F) encNat (inst.mdp, inst.threshold) := by
  rfl

/-- Unfolding formula for `encNCPInstance`. -/
theorem encNCPInstance_apply {F : Type} [Finite F] (inst : NCPInstance F) :
    encNCPInstance F inst =
      encPair encUnary (encPair (encList (encFinite F)) (encList (encList (encFinite F))))
        (inst.dim, inst.shift, inst.basis) := by
  rfl

/-- Unfolding formula for `encGapNCP`. -/
theorem encGapNCP_apply {F : Type} [Finite F] (inst : GapNCPInstance F) :
    encGapNCP F inst = encPair (encNCPInstance F) encNat (inst.ncp, inst.threshold) := by
  rfl

/-- Unfolding formula for `MDPInstance.toSubspace`. -/
theorem MDPInstance.toSubspace_eq {F : Type} [Field F] (inst : MDPInstance F) :
    inst.toSubspace = Submodule.span F (Set.range inst.basisVec) := by
  rfl

/-- Unfolding formula for `MDPInstance.IsWellFormed`. -/
theorem MDPInstance.isWellFormed_iff {F : Type} [Field F] (inst : MDPInstance F) :
    inst.IsWellFormed ↔
      (∀ v ∈ inst.basis, v.length = inst.dim) ∧ LinearIndependent F inst.basisVec := by
  rfl

/-- Unfolding formula for `MDPInstance.IsNontrivial`. -/
theorem MDPInstance.isNontrivial_iff {F : Type} [Field F] (inst : MDPInstance F) :
    inst.IsNontrivial ↔ inst.IsWellFormed ∧ inst.toSubspace ≠ ⊥ := by
  rfl

/-- Unfolding formula for `NCPInstance.toDirection`. -/
theorem NCPInstance.toDirection_eq {F : Type} [Field F] (inst : NCPInstance F) :
    inst.toDirection = Submodule.span F (Set.range inst.basisVec) := by
  rfl

/-- Unfolding formula for `NCPInstance.IsWellFormed`. -/
theorem NCPInstance.isWellFormed_iff {F : Type} [Field F] (inst : NCPInstance F) :
    inst.IsWellFormed ↔
      inst.shift.length = inst.dim ∧
        (∀ v ∈ inst.basis, v.length = inst.dim) ∧ LinearIndependent F inst.basisVec := by
  rfl

/-- The almost-polynomial approximation factor `2 ^ (log_2 n ^ (1 - ε))`
(`main.tex:131,138,379`). -/
noncomputable def quasiFactor (ε : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ (1 - ε))

/-- Unfolding formula for `quasiFactor`. -/
theorem quasiFactor_eq (ε : ℝ) (n : ℕ) :
    quasiFactor ε n = (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ (1 - ε)) := by
  rfl

/-- `quasiFactor ε n ≥ 1` for every `ε : ℝ` and every `n : ℕ`. -/
theorem one_le_quasiFactor (ε : ℝ) (n : ℕ) : 1 ≤ quasiFactor ε n := by
  unfold quasiFactor
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases n with _ | _ | k
    · simp
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k + 2))
  exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg hlog _)

/-- Gap-MDP with approximation factor `γ : ℕ → ℝ` (`∀ n, 1 ≤ γ n`): distinguish subspaces with
a nonzero vector of Hamming weight `≤ k` from subspaces whose nonzero vectors all have Hamming
weight `> γ(dim) * k` (`main.tex:129-132`). -/
def GapMDPWithFactor (F : Type) [Field F] [DecidableEq F]
    (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) : PromiseProblem (GapMDPInstance F) where
  yes := {x | x.mdp.IsNontrivial ∧
    ∃ v ∈ x.mdp.toSubspace, v ≠ 0 ∧ hammingNorm v ≤ x.threshold}
  no := {x | x.mdp.IsNontrivial ∧
    ∀ v ∈ x.mdp.toSubspace, v ≠ 0 → γ x.mdp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ)}
  disjoint := Set.disjoint_left.mpr fun x ⟨_, v, hv, hv0, hle⟩ ⟨_, hgt⟩ => by
    have h1 := hgt v hv hv0
    have h2 : (hammingNorm v : ℝ) ≤ (x.threshold : ℝ) := by exact_mod_cast hle
    have h3 : (x.threshold : ℝ) ≤ γ x.mdp.dim * (x.threshold : ℝ) := by
      nlinarith [hγ x.mdp.dim, Nat.cast_nonneg (α := ℝ) x.threshold]
    linarith

/-- Gap-MDP with constant approximation factor `c ≥ 1`. -/
def GapMDP (F : Type) [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    PromiseProblem (GapMDPInstance F) :=
  GapMDPWithFactor F (fun _ => c) (fun _ => hc)

/-- Gap-MDP with almost-polynomial approximation factor `2 ^ (log_2 n ^ (1 - ε))`. -/
noncomputable def QuasiGapMDP (F : Type) [Field F] [DecidableEq F] (ε : ℝ) :
    PromiseProblem (GapMDPInstance F) :=
  GapMDPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε)

/-- Gap-MDP with the distinguished-coordinate property (`main.tex:373-381`, Proposition
`dist:mdp`): YES instances have a nonzero vector `v ∈ V` with `‖v‖₀ ≤ k` and `vₙ = 1`; NO
instances have `‖v‖₀ > γ(N) * k` for all `v ∈ V \ {0}`. -/
def DistGapMDPWithFactor (F : Type) [Field F] [DecidableEq F]
    (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) : PromiseProblem (GapMDPInstance F) where
  yes := {x | x.mdp.IsNontrivial ∧ ∃ hpos : 0 < x.mdp.dim,
    ∃ v ∈ x.mdp.toSubspace, v ≠ 0 ∧ hammingNorm v ≤ x.threshold ∧
      v ⟨x.mdp.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩ = 1}
  no := {x | x.mdp.IsNontrivial ∧ 0 < x.mdp.dim ∧
    ∀ v ∈ x.mdp.toSubspace, v ≠ 0 → γ x.mdp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ)}
  disjoint := Set.disjoint_left.mpr fun x ⟨_, _, v, hv, hv0, hle, _⟩ ⟨_, _, hgt⟩ => by
    have h1 := hgt v hv hv0
    have h2 : (hammingNorm v : ℝ) ≤ (x.threshold : ℝ) := by exact_mod_cast hle
    have h3 : (x.threshold : ℝ) ≤ γ x.mdp.dim * (x.threshold : ℝ) := by
      nlinarith [hγ x.mdp.dim, Nat.cast_nonneg (α := ℝ) x.threshold]
    linarith

/-- Constant-factor Gap-MDP with a distinguished coordinate (`main.tex:375-380`). -/
def DistGapMDP (F : Type) [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    PromiseProblem (GapMDPInstance F) :=
  DistGapMDPWithFactor F (fun _ => c) (fun _ => hc)

/-- Almost-polynomial Gap-MDP with a distinguished coordinate (`main.tex:375-380`). -/
noncomputable def DistQuasiGapMDP (F : Type) [Field F] [DecidableEq F] (ε : ℝ) :
    PromiseProblem (GapMDPInstance F) :=
  DistGapMDPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε)

/-- Gap-NCP with approximation factor `γ : ℕ → ℝ` (`∀ n, 1 ≤ γ n`): distinguish affine subspaces
containing a vector of Hamming weight `≤ k` from those whose vectors all have weight
`> γ(dim) * k` (`main.tex:136-139`). -/
def GapNCPWithFactor (F : Type) [Field F] [DecidableEq F]
    (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) : PromiseProblem (GapNCPInstance F) where
  yes := {x | x.ncp.IsWellFormed ∧ ∃ v ∈ x.ncp.toAffineSubspace, hammingNorm v ≤ x.threshold}
  no := {x | x.ncp.IsWellFormed ∧
    ∀ v ∈ x.ncp.toAffineSubspace, γ x.ncp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ)}
  disjoint := Set.disjoint_left.mpr fun x ⟨_, v, hv, hle⟩ ⟨_, hgt⟩ => by
    have h1 := hgt v hv
    have h2 : (hammingNorm v : ℝ) ≤ (x.threshold : ℝ) := by exact_mod_cast hle
    have h3 : (x.threshold : ℝ) ≤ γ x.ncp.dim * (x.threshold : ℝ) := by
      nlinarith [hγ x.ncp.dim, Nat.cast_nonneg (α := ℝ) x.threshold]
    linarith

/-- Constant-factor Gap-NCP (`main.tex:136-139`). -/
def GapNCP (F : Type) [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    PromiseProblem (GapNCPInstance F) :=
  GapNCPWithFactor F (fun _ => c) (fun _ => hc)

/-- Almost-polynomial Gap-NCP (`main.tex:136-139`). -/
noncomputable def QuasiGapNCP (F : Type) [Field F] [DecidableEq F] (ε : ℝ) :
    PromiseProblem (GapNCPInstance F) :=
  GapNCPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε)

/-- The gap version of the Relatively Near Codeword problem `RNC^(ρ)` (`main.tex:403-410`,
Remark 14): given a linear subspace `W = x.ncp.toDirection` of unknown minimum distance `d(W)`,
a target vector `b = x.ncp.shiftVec`, and a threshold `t = x.threshold` with the promise
`t < ρ * d(W)` (meaning every nonzero codeword in `W` has `t < ρ * ‖w‖₀`), distinguish whether
there is a vector in `b + W` of Hamming weight `≤ t` vs. all vectors having weight `> c * t`. -/
def GapRNC (F : Type) [Field F] [DecidableEq F] (ρ c : ℝ) (hc : 1 ≤ c) :
    PromiseProblem (GapNCPInstance F) where
  yes := {x | x.ncp.IsWellFormed ∧ x.ncp.toDirection ≠ ⊥ ∧
    (x.threshold : ℝ) < ρ * (Set.hammingMinDist (x.ncp.toDirection : Set (Fin x.ncp.dim → F)) : ℝ) ∧
    ∃ v ∈ x.ncp.toAffineSubspace, hammingNorm v ≤ x.threshold}
  no := {x | x.ncp.IsWellFormed ∧ x.ncp.toDirection ≠ ⊥ ∧
    (x.threshold : ℝ) < ρ * (Set.hammingMinDist (x.ncp.toDirection : Set (Fin x.ncp.dim → F)) : ℝ) ∧
    ∀ v ∈ x.ncp.toAffineSubspace, c * (x.threshold : ℝ) < (hammingNorm v : ℝ)}
  disjoint := Set.disjoint_left.mpr fun x ⟨_, _, _, v, hv, hle⟩ ⟨_, _, _, hgt⟩ => by
    have h1 := hgt v hv
    have h2 : (hammingNorm v : ℝ) ≤ (x.threshold : ℝ) := by exact_mod_cast hle
    have h3 : (x.threshold : ℝ) ≤ c * (x.threshold : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) x.threshold]
    linarith

/-- An algorithm `alg : MDPInstance F → ℕ` approximates MDP within factor `γ : ℕ → ℝ` if on every
nontrivial well-formed subspace `V`, `d(V) ≤ alg V ≤ γ(dim) * d(V)`. -/
def ApproximatesMDP (F : Type) [Field F] [DecidableEq F] (γ : ℕ → ℝ)
    (alg : MDPInstance F → ℕ) : Prop :=
  ∀ inst : MDPInstance F, inst.IsNontrivial →
    let d := Set.hammingMinDist (inst.toSubspace : Set (Fin inst.dim → F))
    d ≤ alg inst ∧ (alg inst : ℝ) ≤ γ inst.dim * (d : ℝ)

/-- An algorithm `alg : NCPInstance F → ℕ` approximates NCP within factor `γ : ℕ → ℝ` if on every
well-formed affine subspace `V = b + W`, `w_min(V) ≤ alg V ≤ γ(dim) * w_min(V)`. -/
def ApproximatesNCP (F : Type) [Field F] [DecidableEq F] (γ : ℕ → ℝ)
    (alg : NCPInstance F → ℕ) : Prop :=
  ∀ inst : NCPInstance F, inst.IsWellFormed →
    let d := sInf {k : ℕ | ∃ v ∈ inst.toAffineSubspace, hammingNorm v = k}
    d ≤ alg inst ∧ (alg inst : ℝ) ≤ γ inst.dim * (d : ℝ)

/-- YES-instance characterization of `GapMDPWithFactor`. -/
theorem mem_gapMDPWithFactor_yes {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapMDPInstance F} :
    x ∈ (GapMDPWithFactor F γ hγ).yes ↔
      x.mdp.IsNontrivial ∧ ∃ v ∈ x.mdp.toSubspace, v ≠ 0 ∧ hammingNorm v ≤ x.threshold := by
  rfl

/-- NO-instance characterization of `GapMDPWithFactor`. -/
theorem mem_gapMDPWithFactor_no {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapMDPInstance F} :
    x ∈ (GapMDPWithFactor F γ hγ).no ↔
      x.mdp.IsNontrivial ∧
        ∀ v ∈ x.mdp.toSubspace, v ≠ 0 → γ x.mdp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ) := by
  rfl

/-- Unfolding formula for `GapMDP`. -/
theorem gapMDP_eq {F : Type} [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    GapMDP F c hc = GapMDPWithFactor F (fun _ => c) (fun _ => hc) := by
  rfl

/-- Unfolding formula for `QuasiGapMDP`. -/
theorem quasiGapMDP_eq {F : Type} [Field F] [DecidableEq F] (ε : ℝ) :
    QuasiGapMDP F ε = GapMDPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε) := by
  rfl

/-- YES-instance characterization of `DistGapMDPWithFactor`. -/
theorem mem_distGapMDPWithFactor_yes {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapMDPInstance F} :
    x ∈ (DistGapMDPWithFactor F γ hγ).yes ↔
      x.mdp.IsNontrivial ∧ ∃ hpos : 0 < x.mdp.dim,
        ∃ v ∈ x.mdp.toSubspace, v ≠ 0 ∧ hammingNorm v ≤ x.threshold ∧
          v ⟨x.mdp.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩ = 1 := by
  rfl

/-- NO-instance characterization of `DistGapMDPWithFactor`. -/
theorem mem_distGapMDPWithFactor_no {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapMDPInstance F} :
    x ∈ (DistGapMDPWithFactor F γ hγ).no ↔
      x.mdp.IsNontrivial ∧ 0 < x.mdp.dim ∧
        ∀ v ∈ x.mdp.toSubspace, v ≠ 0 → γ x.mdp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ) := by
  rfl

/-- Unfolding formula for `DistGapMDP`. -/
theorem distGapMDP_eq {F : Type} [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    DistGapMDP F c hc = DistGapMDPWithFactor F (fun _ => c) (fun _ => hc) := by
  rfl

/-- Unfolding formula for `DistQuasiGapMDP`. -/
theorem distQuasiGapMDP_eq {F : Type} [Field F] [DecidableEq F] (ε : ℝ) :
    DistQuasiGapMDP F ε = DistGapMDPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε) := by
  rfl

/-- YES-instance characterization of `GapNCPWithFactor`. -/
theorem mem_gapNCPWithFactor_yes {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapNCPInstance F} :
    x ∈ (GapNCPWithFactor F γ hγ).yes ↔
      x.ncp.IsWellFormed ∧ ∃ v ∈ x.ncp.toAffineSubspace, hammingNorm v ≤ x.threshold := by
  rfl

/-- NO-instance characterization of `GapNCPWithFactor`. -/
theorem mem_gapNCPWithFactor_no {F : Type} [Field F] [DecidableEq F]
    {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {x : GapNCPInstance F} :
    x ∈ (GapNCPWithFactor F γ hγ).no ↔
      x.ncp.IsWellFormed ∧
        ∀ v ∈ x.ncp.toAffineSubspace, γ x.ncp.dim * (x.threshold : ℝ) < (hammingNorm v : ℝ) := by
  rfl

/-- Unfolding formula for `GapNCP`. -/
theorem gapNCP_eq {F : Type} [Field F] [DecidableEq F] (c : ℝ) (hc : 1 ≤ c) :
    GapNCP F c hc = GapNCPWithFactor F (fun _ => c) (fun _ => hc) := by
  rfl

/-- Unfolding formula for `QuasiGapNCP`. -/
theorem quasiGapNCP_eq {F : Type} [Field F] [DecidableEq F] (ε : ℝ) :
    QuasiGapNCP F ε = GapNCPWithFactor F (quasiFactor ε) (one_le_quasiFactor ε) := by
  rfl

/-- YES-instance characterization of `GapRNC`. -/
theorem mem_gapRNC_yes {F : Type} [Field F] [DecidableEq F]
    {ρ c : ℝ} {hc : 1 ≤ c} {x : GapNCPInstance F} :
    x ∈ (GapRNC F ρ c hc).yes ↔
      x.ncp.IsWellFormed ∧ x.ncp.toDirection ≠ ⊥ ∧
        (x.threshold : ℝ) <
          ρ * (Set.hammingMinDist (x.ncp.toDirection : Set (Fin x.ncp.dim → F)) : ℝ) ∧
        ∃ v ∈ x.ncp.toAffineSubspace, hammingNorm v ≤ x.threshold := by
  rfl

/-- NO-instance characterization of `GapRNC`. -/
theorem mem_gapRNC_no {F : Type} [Field F] [DecidableEq F]
    {ρ c : ℝ} {hc : 1 ≤ c} {x : GapNCPInstance F} :
    x ∈ (GapRNC F ρ c hc).no ↔
      x.ncp.IsWellFormed ∧ x.ncp.toDirection ≠ ⊥ ∧
        (x.threshold : ℝ) <
          ρ * (Set.hammingMinDist (x.ncp.toDirection : Set (Fin x.ncp.dim → F)) : ℝ) ∧
        ∀ v ∈ x.ncp.toAffineSubspace, c * (x.threshold : ℝ) < (hammingNorm v : ℝ) := by
  rfl

/-- Unfolding formula for `ApproximatesMDP`. -/
theorem approximatesMDP_iff {F : Type} [Field F] [DecidableEq F] {γ : ℕ → ℝ}
    {alg : MDPInstance F → ℕ} :
    ApproximatesMDP F γ alg ↔
      ∀ inst : MDPInstance F, inst.IsNontrivial →
        let d := Set.hammingMinDist (inst.toSubspace : Set (Fin inst.dim → F))
        d ≤ alg inst ∧ (alg inst : ℝ) ≤ γ inst.dim * (d : ℝ) := by
  rfl

/-- Unfolding formula for `ApproximatesNCP`. -/
theorem approximatesNCP_iff {F : Type} [Field F] [DecidableEq F] {γ : ℕ → ℝ}
    {alg : NCPInstance F → ℕ} :
    ApproximatesNCP F γ alg ↔
      ∀ inst : NCPInstance F, inst.IsWellFormed →
        let d := sInf {k : ℕ | ∃ v ∈ inst.toAffineSubspace, hammingNorm v = k}
        d ≤ alg inst ∧ (alg inst : ℝ) ≤ γ inst.dim * (d : ℝ) := by
  rfl

/-! ### Quasipolynomial time (`QP`) and Quasi-NP-hardness (`main.tex:134`) -/

/-- Quasipolynomial deterministic time `QP = ⋃ c, DTIME(2 ^ (log_2 n + 1) ^ c)`. -/
def QP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c

/-- Membership characterization for `QP`. -/
theorem mem_QP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QP enc ↔ ∃ c : ℕ, A ∈ DTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c) := by
  simp [QP]

/-- `QP` coincides with `⋃ c, DTIME(2 ^ (log_2 n) ^ c)`. -/
theorem QP_eq_iUnion_DTIME_log {α : Type*} (enc : α ↪ List Bool) :
    QP enc = ⋃ c : ℕ, DTIME enc fun n => 2 ^ (Nat.log 2 n) ^ c := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun c => Set.subset_iUnion_of_subset (c + 1) ?_
    refine DTIME_mono_of_eventually_le ?_
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ (2 ^ c), fun n hn => Nat.pow_le_pow_right (by omega) ?_⟩
    have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
    have hlog : 2 ^ c ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
    have hlog1 : 1 ≤ Nat.log 2 n := le_trans Nat.one_le_two_pow hlog
    calc (Nat.log 2 n + 1) ^ c
        ≤ (2 * Nat.log 2 n) ^ c := Nat.pow_le_pow_left (by omega) c
      _ = 2 ^ c * (Nat.log 2 n) ^ c := Nat.mul_pow 2 _ c
      _ ≤ Nat.log 2 n * (Nat.log 2 n) ^ c := Nat.mul_le_mul_right _ hlog
      _ = (Nat.log 2 n) ^ (c + 1) := by rw [pow_succ']
  · refine Set.iUnion_subset fun c => Set.subset_iUnion_of_subset c ?_
    exact DTIME_mono fun n => Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) c)

/-- A deterministic quasipolynomial-time many-one reduction between promise problems: `f` is
computable in time and charged space `O(2 ^ (D * (log_2 |encA a| + 1) ^ E))` and preserves YES and
NO instances. -/
def QuasiPolyReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ (f : α → β) (C D E : ℕ),
    ComputableInO f encA encB
      (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E))
      (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)) ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

/-- Unfolding characterization of `QuasiPolyReducible`. -/
theorem quasiPolyReducible_iff {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} :
    QuasiPolyReducible encA encB X Y ↔
      ∃ (f : α → β) (C D E : ℕ),
        ComputableInO f encA encB
          (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E))
          (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)) ∧
        Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no := by
  rfl

/-- A promise problem `Y` is **Quasi-NP-hard** (`main.tex:134`) if every problem in `NP` reduces
to `Y` via a deterministic quasipolynomial-time reduction. -/
def QuasiNPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
    QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y

/-- Unfolding characterization of `QuasiNPHard`. -/
theorem quasiNPHard_iff {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    QuasiNPHard encB Y ↔
      ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
        QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y := by
  rfl

private lemma log_poly_le (c d L : ℕ) :
    Nat.log 2 (c * (L + 1) ^ d) + 1 ≤
      (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
  have h1 : c * (L + 1) ^ d < 2 ^ (Nat.log 2 c + 1 + d * (Nat.log 2 L + 1)) := by
    have hc : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by omega) c
    have hL : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hLd : (L + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 L + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hL d
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _))
      (Nat.mul_le_mul_left _ hLd)
  have hlog : Nat.log 2 (c * (L + 1) ^ d) < Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) := by
    rcases Nat.eq_zero_or_pos (c * (L + 1) ^ d) with h0 | hpos
    · rw [h0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hpos)).2 h1
  have hle : Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) ≤
      (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
    have : 1 ≤ Nat.log 2 L + 1 := Nat.succ_pos _
    nlinarith
  omega

private lemma poly_le_two_pow_log (c d L : ℕ) :
    c * (L + 1) ^ d ≤ c * 2 ^ (d * (Nat.log 2 L + 1)) := by
  have hL : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hLd : (L + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 L + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hL d
  exact Nat.mul_le_mul_left c hLd

/-- Pre-composing a quasipolynomial-time reduction with a polynomial-time reduction yields a
quasipolynomial-time reduction. -/
theorem QuasiPolyReducible.comp_polyLeft {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hYZ : QuasiPolyReducible encB encC Y Z) :
    QuasiPolyReducible encA encC X Z := by
  obtain ⟨g, hg, hgyes, hgno⟩ := hXY
  obtain ⟨f, C, D, E, hf, hfyes, hfno⟩ := hYZ
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := hg.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hTg.exists_le
  obtain ⟨cS, dS, hSle⟩ := hSg.exists_le
  obtain ⟨cL, hLle⟩ := hgO.length_le
  have hlen (a : α) : (encB (g a)).length ≤ (cL * (cS + 1)) * ((encA a).length + 1) ^ dS := by
    have h1 := hLle a
    have h2 := hSle a
    have h3 : 1 ≤ ((encA a).length + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  set K := Nat.log 2 (cL * (cS + 1)) + dS + 2
  set E' := max E 1
  set D' := max (D * K ^ E) (max dT dS)
  set C' := cT + cS + C + 1
  have hcomp := hf.comp hgO
  refine ⟨f ∘ g, C', D', E', hcomp.mono_le (fun a => ?_) (fun a => ?_),
    hfyes.comp hgyes, hfno.comp hgno⟩
  · set L := (encA a).length
    have hlogg : Nat.log 2 (encB (g a)).length + 1 ≤ K * (Nat.log 2 L + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right (hlen a)) 1).trans (log_poly_le _ dS L)
    have hpowE : (Nat.log 2 (encB (g a)).length + 1) ^ E ≤ K ^ E * (Nat.log 2 L + 1) ^ E' := by
      calc (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ (K * (Nat.log 2 L + 1)) ^ E := Nat.pow_le_pow_left hlogg E
        _ = K ^ E * (Nat.log 2 L + 1) ^ E := Nat.mul_pow _ _ _
        _ ≤ K ^ E * (Nat.log 2 L + 1) ^ E' :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left E 1))
    have h1 : Tg a ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      calc Tg a ≤ cT * (L + 1) ^ dT := hTle a
        _ ≤ cT * 2 ^ (dT * (Nat.log 2 L + 1)) := poly_le_two_pow_log cT dT L
        _ ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
            have hle1 : Nat.log 2 L + 1 ≤ (Nat.log 2 L + 1) ^ E' :=
              Nat.le_self_pow (by omega) _
            exact Nat.mul_le_mul (le_trans (le_max_left dT dS) (le_max_right _ _)) hle1
    have h2 : C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E) ≤
        C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      calc D * (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ D * (K ^ E * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_left D hpowE
        _ = (D * K ^ E) * (Nat.log 2 L + 1) ^ E' := (mul_assoc _ _ _).symm
        _ ≤ D' * (Nat.log 2 L + 1) ^ E' := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hadd : cT + C ≤ C' := by omega
    calc Tg a + C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E)
        ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') + C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') :=
          Nat.add_le_add h1 h2
      _ = (cT + C) * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := (Nat.add_mul _ _ _).symm
      _ ≤ C' * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_right _ hadd
  · set L := (encA a).length
    have hlogg : Nat.log 2 (encB (g a)).length + 1 ≤ K * (Nat.log 2 L + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right (hlen a)) 1).trans (log_poly_le _ dS L)
    have hpowE : (Nat.log 2 (encB (g a)).length + 1) ^ E ≤ K ^ E * (Nat.log 2 L + 1) ^ E' := by
      calc (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ (K * (Nat.log 2 L + 1)) ^ E := Nat.pow_le_pow_left hlogg E
        _ = K ^ E * (Nat.log 2 L + 1) ^ E := Nat.mul_pow _ _ _
        _ ≤ K ^ E * (Nat.log 2 L + 1) ^ E' :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left E 1))
    have h1 : Sg a ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      calc Sg a ≤ cS * (L + 1) ^ dS := hSle a
        _ ≤ cS * 2 ^ (dS * (Nat.log 2 L + 1)) := poly_le_two_pow_log cS dS L
        _ ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
            have hle1 : Nat.log 2 L + 1 ≤ (Nat.log 2 L + 1) ^ E' :=
              Nat.le_self_pow (by omega) _
            exact Nat.mul_le_mul (le_trans (le_max_right dT dS) (le_max_right _ _)) hle1
    have h2 : C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E) ≤
        C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      calc D * (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ D * (K ^ E * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_left D hpowE
        _ = (D * K ^ E) * (Nat.log 2 L + 1) ^ E' := (mul_assoc _ _ _).symm
        _ ≤ D' * (Nat.log 2 L + 1) ^ E' := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hadd : cS + C ≤ C' := by omega
    calc Sg a + C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E)
        ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') + C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') :=
          Nat.add_le_add h1 h2
      _ = (cS + C) * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := (Nat.add_mul _ _ _).symm
      _ ≤ C' * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_right _ hadd

/-- Post-composing a quasipolynomial-time reduction with a polynomial-time reduction yields a
quasipolynomial-time reduction. -/
theorem QuasiPolyReducible.comp_polyRight {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : QuasiPolyReducible encA encB X Y)
    (hYZ : PromiseProblem.PolyTimeReducible encB encC Y Z) :
    QuasiPolyReducible encA encC X Z := by
  obtain ⟨f, C, D, E, hf, hfyes, hfno⟩ := hXY
  obtain ⟨g, hg, hgyes, hgno⟩ := hYZ
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := hg.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hTg.exists_le
  obtain ⟨cS, dS, hSle⟩ := hSg.exists_le
  obtain ⟨cL, hLle⟩ := hf.length_le
  set d := max dT dS + 1
  set M := cL * (C + 1) + 1
  set C' := C + (cT + cS) * M ^ d
  set D' := D * d
  have hcomp := hgO.comp hf
  have hbound (c0 d0 : ℕ) (hc0 : c0 ≤ cT + cS) (hd0 : d0 ≤ d) (a : α) :
      C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E) +
        c0 * ((encB (f a)).length + 1) ^ d0 ≤
      C' * 2 ^ (D' * (Nat.log 2 (encA a).length + 1) ^ E) := by
    set P := 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hPpow : P ^ d = 2 ^ (D' * (Nat.log 2 (encA a).length + 1) ^ E) := by
      dsimp only [P, D']
      rw [← pow_mul, mul_right_comm]
    have hlen : (encB (f a)).length + 1 ≤ M * P := by
      have h := hLle a
      have : C * P + 1 ≤ (C + 1) * P := by nlinarith
      calc (encB (f a)).length + 1 ≤ cL * (C * P + 1) + 1 := Nat.add_le_add_right h 1
        _ ≤ cL * ((C + 1) * P) + P := Nat.add_le_add (Nat.mul_le_mul_left _ this) hP1
        _ = M * P := by dsimp only [M]; ring
    have hpow : ((encB (f a)).length + 1) ^ d0 ≤ M ^ d * P ^ d := by
      have h1 : ((encB (f a)).length + 1) ^ d0 ≤ (M * P) ^ d0 := Nat.pow_le_pow_left hlen d0
      have h2 : (M * P) ^ d0 ≤ (M * P) ^ d :=
        Nat.pow_le_pow_right (Nat.mul_pos (by omega) hP1) hd0
      exact (h1.trans h2).trans_eq (Nat.mul_pow M P d)
    have hPd : P ≤ P ^ d := Nat.le_self_pow (by omega) P
    rw [← hPpow]
    calc C * P + c0 * ((encB (f a)).length + 1) ^ d0
        ≤ C * P ^ d + (cT + cS) * (M ^ d * P ^ d) :=
          Nat.add_le_add (Nat.mul_le_mul_left C hPd) (Nat.mul_le_mul hc0 hpow)
      _ = C' * P ^ d := by dsimp only [C']; ring
  refine ⟨g ∘ f, C', D', E, hcomp.mono_le (fun a => ?_) (fun a => ?_),
    hgyes.comp hfyes, hgno.comp hfno⟩
  · exact (Nat.add_le_add_left (hTle (f a)) _).trans
      (hbound cT dT (Nat.le_add_right _ _) (le_trans (le_max_left _ _) (Nat.le_succ _)) a)
  · exact (Nat.add_le_add_left (hSle (f a)) _).trans
      (hbound cS dS (Nat.le_add_left _ _) (le_trans (le_max_right _ _) (Nat.le_succ _)) a)

/-- Quasi-NP-hardness transfers along polynomial-time promise reductions. -/
theorem QuasiNPHard.trans_poly {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : QuasiNPHard encA X) (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) :
    QuasiNPHard encB Y :=
  fun encC A hA => (hX encC A hA).comp_polyRight hXY

/-- A quasipolynomial-time reduction from an `NP`-hard decision problem establishes
`QuasiNPHard`. -/
theorem quasiNPHard_of_npHard {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {Y : PromiseProblem β}
    (hA : NPHard encA A) (hAY : QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y) :
    QuasiNPHard encB Y :=
  fun encC C hC => hAY.comp_polyLeft (PromiseProblem.polyTimeReducible_ofSet_iff.2 (hA encC C hC))

/-- **Main consequence of Quasi-NP-hardness (`main.tex:134`)**: if a Quasi-NP-hard promise problem
is solved in polynomial time (`Y ∈ PromiseP`), then `NP ⊆ QP` for every encoding of instances. -/
theorem QuasiNPHard.NP_subset_QP_of_mem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : QuasiNPHard encB Y) (hP : Y ∈ PromiseP encB)
    {α : Type} (encA : α ↪ List Bool) : NP encA ⊆ QP encA := by
  intro A hA
  obtain ⟨dec, hdec, hdecYes, hdecNo⟩ := mem_PromiseP_iff.1 hP
  have hred : QuasiPolyReducible encA encBool (PromiseProblem.ofSet A)
      (PromiseProblem.ofSet {true}) :=
    (hY encA A hA).comp_polyRight ⟨dec, hdec,
      fun b hb => hdecYes b hb,
      fun b hb htrue => by simp [hdecNo b hb] at htrue⟩
  obtain ⟨g, C, D, E, hg, hgyes, hgno⟩ := hred
  have hAeq : A = {a | g a = true} := by
    ext a
    constructor
    · intro ha; exact hgyes ha
    · intro hga
      by_contra ha
      exact hgno ha hga
  have hmem : A ∈ DTIME encA (fun n => C * 2 ^ (D * (Nat.log 2 n + 1) ^ E)) := by
    rw [hAeq]
    exact setOf_mem_DTIME_of_computableInO hg (fun _ => le_rfl)
  refine Set.mem_iUnion.2 ⟨E + 2, DTIME_mono_of_eventually_le ?_ hmem⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (C + D + 2), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
  have hlog : C + D + 2 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
  have hpowC : C ≤ 2 ^ (Nat.log 2 n + 1) :=
    le_trans (by omega) (Nat.lt_two_pow_self.le)
  calc C * 2 ^ (D * (Nat.log 2 n + 1) ^ E)
      ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ (D * (Nat.log 2 n + 1) ^ E) :=
        Nat.mul_le_mul_right _ hpowC
    _ = 2 ^ ((Nat.log 2 n + 1) + D * (Nat.log 2 n + 1) ^ E) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((Nat.log 2 n + 1) ^ (E + 2)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : 1 ≤ (Nat.log 2 n + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h2 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ (E + 1) := by
          rw [pow_succ']
          exact Nat.le_mul_of_pos_right _ h1
        have h3 : (Nat.log 2 n + 1) ^ E ≤ (Nat.log 2 n + 1) ^ (E + 1) := by
          rw [pow_succ']
          exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h4 : (D + 1) * (Nat.log 2 n + 1) ^ (E + 1) ≤ (Nat.log 2 n + 1) ^ (E + 2) := by
          conv_rhs => rw [show E + 2 = (E + 1) + 1 from rfl, pow_succ']
          exact Nat.mul_le_mul_right _ (by omega)
        calc Nat.log 2 n + 1 + D * (Nat.log 2 n + 1) ^ E
            ≤ (Nat.log 2 n + 1) ^ (E + 1) + D * (Nat.log 2 n + 1) ^ (E + 1) :=
              Nat.add_le_add h2 (Nat.mul_le_mul_left D h3)
          _ = (D + 1) * (Nat.log 2 n + 1) ^ (E + 1) := by ring
          _ ≤ (Nat.log 2 n + 1) ^ (E + 2) := h4

/-- Contrapositive of `NP_subset_QP_of_mem_PromiseP`: assuming `NP` is not contained in `QP`,
no Quasi-NP-hard promise problem is solved in polynomial time (`main.tex:134`). -/
theorem QuasiNPHard.notMem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : QuasiNPHard encB Y)
    {α : Type} {encA : α ↪ List Bool} (hNP : ¬ NP encA ⊆ QP encA) :
    Y ∉ PromiseP encB :=
  fun hP => hNP (hY.NP_subset_QP_of_mem_PromiseP hP encA)

end Papers.arxiv_2503_11131
