module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Köppl, René Zander, Louis Henkel,
   Nikolay Tcholtchev, "A parameter study for LLL and BKZ with application to shortest vector
   problems", arXiv:2502.05160, https://arxiv.org/abs/2502.05160. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Crypto.Computational.Lattice.QaryKernel
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2502_05160.MLWE
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bai–Galbraith Embedding of LWE into the Shortest Vector Problem

Formalizes Steps (1)–(3) of Section 2 (`\label{sec:SVPs}`, `main.tex:168-197`, equations
`\eqref{eq:LWE1}`–`\eqref{eq:LWE3}`) of `arXiv:2502.05160`:

1. **Step (1) (`main.tex:169-177`)**: Defines the `q`-ary kernel lattice
   `Λ = { x ∈ ℤ^{2m+1} | (A | I_m | -t) x ≡ 0 (mod q) }` using `Cslib.Crypto.InKernelLattice`,
   and proves that for any LWE instance `t = A s + e (mod q)`, the target vector
   `y = (s | e | 1)^T` lies in `Λ`. (We use the dimensionally well-typed product
   `(A | I_m | -t) x ≡ 0 (mod q)`, equivalently `x^T (A | I_m | -t)^T ≡ 0 (mod q)`, matching
   both the membership of `y` and the basis matrix `B` in Step (2).)
2. **Step (2) (`main.tex:179-185`, `eq:LWE2`)**: Defines the `(2m+1) × (2m+1)` Bai–Galbraith
   basis matrix `B = [[I_m, -A^T, 0], [0, q I_m, 0], [0, t^T, 1]]`, proves `det B = q^m`, proves
   that the integer row span of `B` equals `Λ`, proves that for `q ≠ 0` the rows of `B` are
   `ℝ`-linearly independent so the Euclidean image `Λ_ℝ ⊆ EuclideanSpace ℝ (Fin (2m+1))` is a
   full-rank discrete lattice (`DiscreteTopology`, `IsZLattice ℝ`) of covolume `q^m`.
3. **Step (3) (`main.tex:187-196`, `eq:LWE3`)**: Proves the transpose equivalence
   `z^T B = y^T ↔ y = B^T z`, existence of an exact SVP minimizer `z ∈ ℤ^{2m+1} \ {0}`, the
   upper bound `λ₁(Λ_ℝ) ≤ √(‖s‖² + ‖e‖² + 1)` (and `√(2m B₀² + 1)` under `|s_i|, |e_i| ≤ B₀`),
   secret-and-error recovery under the unique-SVP condition, and a concrete non-degenerate
   negacyclic `q = 71` witness.

## Main definitions

* `Papers.arxiv_2502_05160.baiGalbraithEquiv`: block index equivalence
  `(Fin m ⊕ (Fin m ⊕ Unit)) ≃ Fin (2 * m + 1)`.
* `Papers.arxiv_2502_05160.baiGalbraithParityMatrix`: the parity matrix `(A | I_m | -t)`.
* `Papers.arxiv_2502_05160.baiGalbraithLattice`: the integer lattice `Λ ⊆ ℤ^{2m+1}`.
* `Papers.arxiv_2502_05160.baiGalbraithTarget`: the embedded vector `y = (s | e | 1)^T`.
* `Papers.arxiv_2502_05160.baiGalbraithBasisMatrix`: the Bai–Galbraith basis matrix `B`.
* `Papers.arxiv_2502_05160.baiGalbraithRealLattice`: the Euclidean lattice `Λ_ℝ`.

## Main results

* `Papers.arxiv_2502_05160.baiGalbraithTarget_mem_lattice`: Step (1) membership `y ∈ Λ`.
* `Papers.arxiv_2502_05160.det_baiGalbraithBasisMatrix`: `det B = q ^ m`.
* `Papers.arxiv_2502_05160.span_rows_baiGalbraithBasisMatrix_eq`: Step (2) row span equals `Λ`.
* `Papers.arxiv_2502_05160.covolume_baiGalbraithRealLattice`: `covolume Λ_ℝ = q ^ m`.
* `Papers.arxiv_2502_05160.vecMul_eq_iff_transpose_mulVec`: Step (3) transpose equivalence
  `z^T B = y^T ↔ y = B^T z`.
* `Papers.arxiv_2502_05160.exists_baiGalbraith_svp_minimizer`: Step (3) exact SVP attainment.
* `Papers.arxiv_2502_05160.recover_secret_of_unique_svp`: unique-SVP secret/error recovery.
* `Papers.arxiv_2502_05160.baiGalbraith_nonvacuity`: concrete `q = 71` negacyclic unique-SVP
  witness.
-/

public section

namespace Papers.arxiv_2502_05160

open scoped Matrix
open Cslib.Algorithms.LatticeReduction

/-! ### Block indexing for `Fin (2 * m + 1)` -/

/-- Canonical block equivalence `(Fin m ⊕ (Fin m ⊕ Unit)) ≃ Fin (2 * m + 1)` splitting indices
into the secret block (`0 .. m - 1`), the error block (`m .. 2m - 1`), and the homogenizing
coordinate (`2m`). -/
def baiGalbraithEquiv (m : ℕ) : (Fin m ⊕ (Fin m ⊕ Unit)) ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨m + i.val, by omega⟩
    | Sum.inr (Sum.inr ()) => ⟨2 * m, by omega⟩
  invFun idx :=
    if h1 : idx.val < m then Sum.inl ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * m then Sum.inr (Sum.inl ⟨idx.val - m, by omega⟩)
    else Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with i | (i | u)
    · simp [i.isLt]
    · have h1 : ¬ m + i.val < m := by omega
      have h2 : m + i.val < 2 * m := by omega
      simp [h1, h2]
    · cases u
      have h1 : ¬ 2 * m < m := by omega
      simp [h1]
  right_inv idx := by
    by_cases h1 : idx.val < m
    · simp [h1]
    · by_cases h2 : idx.val < 2 * m
      · ext; simp [h1, h2]; omega
      · ext; simp [h1, h2]; omega

/-- First `m` coordinates (secret component) of a vector in `α^{2m+1}`. -/
def splitSecret {m : ℕ} {α : Type*} (x : Fin (2 * m + 1) → α) : Fin m → α :=
  fun i ↦ x (baiGalbraithEquiv m (Sum.inl i))

/-- Middle `m` coordinates (error component) of a vector in `α^{2m+1}`. -/
def splitError {m : ℕ} {α : Type*} (x : Fin (2 * m + 1) → α) : Fin m → α :=
  fun i ↦ x (baiGalbraithEquiv m (Sum.inr (Sum.inl i)))

/-- Final coordinate (homogenizing component) of a vector in `α^{2m+1}`. -/
def splitHomog {m : ℕ} {α : Type*} (x : Fin (2 * m + 1) → α) : α :=
  x (baiGalbraithEquiv m (Sum.inr (Sum.inr ())))

/-- Assemble `(s | e | w)` into a vector of length `2 * m + 1`. -/
def joinBaiGalbraith {m : ℕ} {α : Type*} (s e : Fin m → α) (w : α) : Fin (2 * m + 1) → α :=
  Sum.elim s (Sum.elim e (fun _ ↦ w)) ∘ (baiGalbraithEquiv m).symm

/-- Secret block of `joinBaiGalbraith s e w` is `s`. -/
@[simp] theorem splitSecret_joinBaiGalbraith {m : ℕ} {α : Type*} (s e : Fin m → α) (w : α) :
    splitSecret (joinBaiGalbraith s e w) = s := by
  funext i
  simp only [splitSecret, joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl]

/-- Error block of `joinBaiGalbraith s e w` is `e`. -/
@[simp] theorem splitError_joinBaiGalbraith {m : ℕ} {α : Type*} (s e : Fin m → α) (w : α) :
    splitError (joinBaiGalbraith s e w) = e := by
  funext i
  simp only [splitError, joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inr, Sum.elim_inl]

/-- Homogenizing coordinate of `joinBaiGalbraith s e w` is `w`. -/
@[simp] theorem splitHomog_joinBaiGalbraith {m : ℕ} {α : Type*} (s e : Fin m → α) (w : α) :
    splitHomog (joinBaiGalbraith s e w) = w := by
  simp only [splitHomog, joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inr]

/-- Reassembling the three projections recovers the original vector. -/
@[simp] theorem joinBaiGalbraith_split {m : ℕ} {α : Type*} (x : Fin (2 * m + 1) → α) :
    joinBaiGalbraith (splitSecret x) (splitError x) (splitHomog x) = x := by
  funext idx
  obtain ⟨p, rfl⟩ := (baiGalbraithEquiv m).surjective idx
  rcases p with i | (i | u)
  · simp only [joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      splitSecret]
  · simp only [joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      Sum.elim_inl, splitError]
  · cases u
    simp only [joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      splitHomog]

/-- Negation commutes with `splitSecret`. -/
@[simp] theorem splitSecret_neg {m : ℕ} {α : Type*} [Neg α] (x : Fin (2 * m + 1) → α) :
    splitSecret (-x) = -splitSecret x := by
  funext i
  rfl

/-- Negation commutes with `splitError`. -/
@[simp] theorem splitError_neg {m : ℕ} {α : Type*} [Neg α] (x : Fin (2 * m + 1) → α) :
    splitError (-x) = -splitError x := by
  funext i
  rfl

/-- Negation commutes with `splitHomog`. -/
@[simp] theorem splitHomog_neg {m : ℕ} {α : Type*} [Neg α] (x : Fin (2 * m + 1) → α) :
    splitHomog (-x) = -splitHomog x := by
  rfl

/-- Splitting a finite sum over `Fin (2 * m + 1)` into secret, error, and homogenizing parts. -/
theorem sum_baiGalbraithEquiv {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * m + 1) → M) :
    ∑ idx : Fin (2 * m + 1), f idx =
      (∑ i : Fin m, f (baiGalbraithEquiv m (Sum.inl i))) +
      (∑ i : Fin m, f (baiGalbraithEquiv m (Sum.inr (Sum.inl i)))) +
      f (baiGalbraithEquiv m (Sum.inr (Sum.inr ()))) := by
  rw [← (baiGalbraithEquiv m).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), add_assoc]

/-! ### Step (1): The Bai–Galbraith `q`-ary kernel lattice `Λ` (`main.tex:169-177`) -/

/-- The `m × (2m + 1)` parity-check matrix `(A | I_m | -t)` over `ZMod q` (`main.tex:171`). -/
def baiGalbraithParityMatrix {m q : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod q))
    (t : Fin m → ZMod q) : Matrix (Fin m) (Fin (2 * m + 1)) (ZMod q) :=
  Matrix.of fun r c ↦
    match (baiGalbraithEquiv m).symm c with
    | Sum.inl j => A r j
    | Sum.inr (Sum.inl j) => (1 : Matrix (Fin m) (Fin m) (ZMod q)) r j
    | Sum.inr (Sum.inr ()) => -t r

/-- Action of the parity matrix `(A | I_m | -t)` on an integer vector `x` cast modulo `q`. -/
theorem baiGalbraithParityMatrix_mulVec {m q : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod q))
    (t : Fin m → ZMod q) (x : Fin (2 * m + 1) → ℤ) :
    baiGalbraithParityMatrix A t *ᵥ (Int.cast ∘ x) =
      A *ᵥ (Int.cast ∘ splitSecret x) + (Int.cast ∘ splitError x) -
        ((splitHomog x : ℤ) : ZMod q) • t := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [sum_baiGalbraithEquiv]
  simp only [baiGalbraithParityMatrix, Matrix.of_apply, Equiv.symm_apply_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [splitSecret, splitError, splitHomog]
  ring

/-- The Bai–Galbraith `q`-ary kernel lattice
`Λ = { x ∈ ℤ^{2m+1} | (A | I_m | -t) x ≡ 0 (mod q) }` (`main.tex:171`), constructed as a
`ℤ`-submodule via `Cslib.Crypto.InKernelLattice`. -/
def baiGalbraithLattice {m q : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod q))
    (t : Fin m → ZMod q) : Submodule ℤ (Fin (2 * m + 1) → ℤ) where
  carrier := {x | Cslib.Crypto.InKernelLattice (baiGalbraithParityMatrix A t) x}
  zero_mem' := by
    change baiGalbraithParityMatrix A t *ᵥ (Int.cast ∘ (0 : Fin (2 * m + 1) → ℤ)) = 0
    have h0 : (Int.cast ∘ (0 : Fin (2 * m + 1) → ℤ)) = (0 : Fin (2 * m + 1) → ZMod q) := by
      funext i; simp
    rw [h0, Matrix.mulVec_zero]
  add_mem' {x y} hx hy := by
    change baiGalbraithParityMatrix A t *ᵥ (Int.cast ∘ (x + y)) = 0
    have hadd :
        (Int.cast ∘ (x + y)) =
          (Int.cast ∘ x : Fin (2 * m + 1) → ZMod q) + (Int.cast ∘ y) := by
      funext i; simp
    rw [hadd, Matrix.mulVec_add, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change baiGalbraithParityMatrix A t *ᵥ (Int.cast ∘ (c • x)) = 0
    have hsmul :
        (Int.cast ∘ (c • x)) = (c : ZMod q) • (Int.cast ∘ x : Fin (2 * m + 1) → ZMod q) := by
      funext i; simp
    rw [hsmul, Matrix.mulVec_smul, hx, smul_zero]

/-- Characterization of membership in `baiGalbraithLattice A t` via `Cslib.Crypto.InKernelLattice`
and block coordinates. -/
theorem mem_baiGalbraithLattice_iff {m q : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod q)}
    {t : Fin m → ZMod q} {x : Fin (2 * m + 1) → ℤ} :
    x ∈ baiGalbraithLattice A t ↔
      A *ᵥ (Int.cast ∘ splitSecret x) + (Int.cast ∘ splitError x) =
        ((splitHomog x : ℤ) : ZMod q) • t := by
  change baiGalbraithParityMatrix A t *ᵥ (Int.cast ∘ x) = 0 ↔ _
  rw [baiGalbraithParityMatrix_mulVec, sub_eq_zero]

/-- The embedded LWE target vector `y = (s | e | 1)^T ∈ ℤ^{2m+1}` (`main.tex:175`). -/
def baiGalbraithTarget {m : ℕ} (s e : Fin m → ℤ) : Fin (2 * m + 1) → ℤ :=
  joinBaiGalbraith s e 1

/-- Secret block of `baiGalbraithTarget s e` is `s`. -/
@[simp] theorem splitSecret_baiGalbraithTarget {m : ℕ} (s e : Fin m → ℤ) :
    splitSecret (baiGalbraithTarget s e) = s :=
  splitSecret_joinBaiGalbraith s e 1

/-- Error block of `baiGalbraithTarget s e` is `e`. -/
@[simp] theorem splitError_baiGalbraithTarget {m : ℕ} (s e : Fin m → ℤ) :
    splitError (baiGalbraithTarget s e) = e :=
  splitError_joinBaiGalbraith s e 1

/-- Homogenizing coordinate of `baiGalbraithTarget s e` is `1`. -/
@[simp] theorem splitHomog_baiGalbraithTarget {m : ℕ} (s e : Fin m → ℤ) :
    splitHomog (baiGalbraithTarget s e) = 1 :=
  splitHomog_joinBaiGalbraith s e 1

/-- The embedded target vector `y = (s | e | 1)^T` is always nonzero (its last entry is `1`). -/
theorem baiGalbraithTarget_ne_zero {m : ℕ} (s e : Fin m → ℤ) :
    baiGalbraithTarget s e ≠ 0 := by
  intro h
  have h1 : splitHomog (baiGalbraithTarget s e) = 0 := by rw [h]; rfl
  rw [baiGalbraithTarget, splitHomog_joinBaiGalbraith] at h1
  exact one_ne_zero h1

/-- **Step (1) membership (`main.tex:173-177`)**: if `t = A s + e` in `(ZMod q)^m` (`eq:LWE1`),
then `y = (s | e | 1)^T` belongs to the Bai–Galbraith lattice `Λ`. -/
theorem baiGalbraithTarget_mem_lattice {m q : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod q)}
    {t : Fin m → ZMod q} {s e : Fin m → ℤ}
    (hlwe : A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t) :
    baiGalbraithTarget s e ∈ baiGalbraithLattice A t := by
  rw [mem_baiGalbraithLattice_iff, baiGalbraithTarget, splitSecret_joinBaiGalbraith,
    splitError_joinBaiGalbraith, splitHomog_joinBaiGalbraith, Int.cast_one, one_smul]
  exact hlwe

/-! ### Step (2): Bai–Galbraith basis matrix `B`, determinant, and covolume (`main.tex:179-185`) -/

/-- Block-indexed form of the Bai–Galbraith basis matrix
`B = [[I_m, -A^T, 0], [0, q I_m, 0], [0, t^T, 1]]` (`eq:LWE2`, `main.tex:180-184`). -/
def baiGalbraithBasisMatrixSum {m : ℕ} (q : ℕ) (A_int : Matrix (Fin m) (Fin m) ℤ)
    (t_int : Fin m → ℤ) :
    Matrix (Fin m ⊕ (Fin m ⊕ Unit)) (Fin m ⊕ (Fin m ⊕ Unit)) ℤ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin m) (Fin m) ℤ)
    (Matrix.of fun r c ↦ match c with | Sum.inl j => -A_int j r | Sum.inr () => 0)
    (0 : Matrix (Fin m ⊕ Unit) (Fin m) ℤ)
    (Matrix.fromBlocks
      ((q : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
      (0 : Matrix (Fin m) Unit ℤ)
      (Matrix.of fun (_ : Unit) j ↦ t_int j)
      (1 : Matrix Unit Unit ℤ))

/-- The `(2m + 1) × (2m + 1)` integer Bai–Galbraith basis matrix `B` (`eq:LWE2`,
`main.tex:180-184`). -/
def baiGalbraithBasisMatrix {m : ℕ} (q : ℕ) (A_int : Matrix (Fin m) (Fin m) ℤ)
    (t_int : Fin m → ℤ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
  Matrix.reindex (baiGalbraithEquiv m) (baiGalbraithEquiv m)
    (baiGalbraithBasisMatrixSum q A_int t_int)

/-- Canonical integer lift of a matrix over `ZMod q` via `ZMod.val`. -/
def zmodLiftMatrix {m : ℕ} {q : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod q)) :
    Matrix (Fin m) (Fin m) ℤ :=
  A.map fun x ↦ (x.val : ℤ)

/-- Canonical integer lift of a vector over `ZMod q` via `ZMod.val`. -/
def zmodLiftVec {m : ℕ} {q : ℕ} (t : Fin m → ZMod q) : Fin m → ℤ :=
  fun i ↦ ((t i).val : ℤ)

/-- For `NeZero q`, casting `zmodLiftMatrix A` back to `ZMod q` recovers `A`. -/
theorem map_intCast_zmodLiftMatrix {m q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin m) (ZMod q)) :
    (zmodLiftMatrix A).map (Int.cast : ℤ → ZMod q) = A := by
  ext i j
  simp only [zmodLiftMatrix, Matrix.map_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- For `NeZero q`, casting `zmodLiftVec t` back to `ZMod q` recovers `t`. -/
theorem intCast_comp_zmodLiftVec {m q : ℕ} [NeZero q] (t : Fin m → ZMod q) :
    (Int.cast ∘ zmodLiftVec t : Fin m → ZMod q) = t := by
  funext i
  simp only [Function.comp_apply, zmodLiftVec, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Determinant of the Bai–Galbraith basis matrix**: `det B = q ^ m`. -/
theorem det_baiGalbraithBasisMatrix {m : ℕ} (q : ℕ) (A_int : Matrix (Fin m) (Fin m) ℤ)
    (t_int : Fin m → ℤ) :
    (baiGalbraithBasisMatrix q A_int t_int).det = (q : ℤ) ^ m := by
  rw [baiGalbraithBasisMatrix, Matrix.det_reindex_self, baiGalbraithBasisMatrixSum,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, Matrix.det_one, Fintype.card_fin, mul_one, mul_one]

/-- Explicit block formula for the row combination `x ᵥ* B`. -/
theorem vecMul_baiGalbraithBasisMatrix {m : ℕ} (q : ℕ) (A_int : Matrix (Fin m) (Fin m) ℤ)
    (t_int : Fin m → ℤ) (x : Fin (2 * m + 1) → ℤ) :
    x ᵥ* baiGalbraithBasisMatrix q A_int t_int =
      joinBaiGalbraith (splitSecret x)
        (-(A_int *ᵥ splitSecret x) + (q : ℤ) • splitError x + splitHomog x • t_int)
        (splitHomog x) := by
  funext c
  obtain ⟨c', rfl⟩ := (baiGalbraithEquiv m).surjective c
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_baiGalbraithEquiv]
  simp only [baiGalbraithBasisMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, baiGalbraithBasisMatrixSum, joinBaiGalbraith, Function.comp_apply]
  rcases c' with j | (j | u)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.elim_inl, splitSecret]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Matrix.fromBlocks_apply₂₁, Sum.elim_inr, Sum.elim_inl, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, splitSecret, splitError, splitHomog]
    have h1 :
        (∑ i : Fin m, x (baiGalbraithEquiv m (Sum.inl i)) * -A_int j i) =
          -(∑ i : Fin m, A_int j i * x (baiGalbraithEquiv m (Sum.inl i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · cases u
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply_eq,
      mul_one, Sum.elim_inr, splitHomog]

private theorem mem_span_rows_iff_exists_vecMul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) :
    v ∈ Submodule.span ℤ (Set.range fun i ↦ B i) ↔ ∃ x : Fin d → ℤ, x ᵥ* B = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, funext fun j ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨x, rfl⟩
    refine ⟨x, funext fun j ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Step (2) basis-span theorem (`main.tex:179-185`, `eq:LWE2`)**: for any integer lifts
`A_int`, `t_int` of `A`, `t` modulo `q`, the integer combinations of the rows of the
Bai–Galbraith matrix `B` equal the `q`-ary kernel lattice `Λ`. -/
theorem span_rows_baiGalbraithBasisMatrix_eq {m q : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q}
    (A_int : Matrix (Fin m) (Fin m) ℤ) (t_int : Fin m → ℤ)
    (hA : A_int.map (Int.cast : ℤ → ZMod q) = A)
    (ht : (Int.cast ∘ t_int : Fin m → ZMod q) = t) :
    Submodule.span ℤ (Set.range fun i ↦ baiGalbraithBasisMatrix q A_int t_int i) =
      baiGalbraithLattice A t := by
  ext v
  rw [mem_span_rows_iff_exists_vecMul, mem_baiGalbraithLattice_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [vecMul_baiGalbraithBasisMatrix, splitSecret_joinBaiGalbraith,
      splitError_joinBaiGalbraith, splitHomog_joinBaiGalbraith]
    funext r
    have hAr : ∀ j, (A_int r j : ZMod q) = A r j := fun j ↦ by
      simpa only [Matrix.map_apply] using congr_fun (congr_fun hA r) j
    have htr : (t_int r : ZMod q) = t r := by
      simpa only [Function.comp_apply] using congr_fun ht r
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Function.comp_apply, Matrix.mulVec,
      dotProduct, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      smul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero, hAr, htr]
    ring
  · intro hv
    have hdvd : ∀ r : Fin m,
        (q : ℤ) ∣ (A_int *ᵥ splitSecret v + splitError v - splitHomog v • t_int) r := by
      intro r
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hvr := congr_fun hv r
      have hAr : ∀ j, (A_int r j : ZMod q) = A r j := fun j ↦ by
        simpa only [Matrix.map_apply] using congr_fun (congr_fun hA r) j
      have htr : (t_int r : ZMod q) = t r := by
        simpa only [Function.comp_apply] using congr_fun ht r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, smul_eq_mul, hAr, htr]
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
        smul_eq_mul] at hvr
      rw [hvr, sub_self]
    choose k hk using hdvd
    refine ⟨joinBaiGalbraith (splitSecret v) k (splitHomog v), ?_⟩
    rw [vecMul_baiGalbraithBasisMatrix, splitSecret_joinBaiGalbraith,
      splitError_joinBaiGalbraith, splitHomog_joinBaiGalbraith]
    have herr :
        -(A_int *ᵥ splitSecret v) + (q : ℤ) • k + splitHomog v • t_int = splitError v := by
      funext r
      have hkr := hk r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hkr
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [herr, joinBaiGalbraith_split]

/-- For `q ≠ 0`, the real-embedded rows of `baiGalbraithBasisMatrix q A_int t_int` are
`ℝ`-linearly independent in `EuclideanSpace ℝ (Fin (2 * m + 1))`. -/
theorem linearIndependent_rows_baiGalbraithBasisMatrix {m q : ℕ} (hq : q ≠ 0)
    (A_int : Matrix (Fin m) (Fin m) ℤ) (t_int : Fin m → ℤ) :
    LinearIndependent ℝ
      (fun i : Fin (2 * m + 1) ↦ intToEuclidean (baiGalbraithBasisMatrix q A_int t_int i)) := by
  let B := baiGalbraithBasisMatrix q A_int t_int
  let Bℝ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := B.map Int.cast
  have hdet : Bℝ.det ≠ 0 := by
    have hmap : Bℝ.det = ((B.det : ℤ) : ℝ) := by
      simpa [Bℝ] using ((Int.castRingHom ℝ).map_det B).symm
    rw [hmap, det_baiGalbraithBasisMatrix]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
    exact_mod_cast pow_ne_zero m hqR
  have hunit : IsUnit Bℝ := (Matrix.isUnit_iff_isUnit_det Bℝ).2 (isUnit_iff_ne_zero.2 hdet)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* Bℝ = 0 := by
    funext j
    have hcj := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ v j) hc
    simp only [PiLp.zero_apply] at hcj
    have hsum :
        (∑ i : Fin (2 * m + 1), c i • intToEuclidean (B i)) j =
          ∑ i : Fin (2 * m + 1), c i * (B i j : ℝ) := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, Rat.cast_intCast]
    rw [hsum] at hcj
    simpa only [Matrix.vecMul, dotProduct, Bℝ, Matrix.map_apply, Pi.zero_apply] using hcj
  obtain ⟨u, hu⟩ := hunit
  have hc0 : c = 0 := by
    calc c = c ᵥ* (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) := by simp
      _ = c ᵥ* (Bℝ * (↑u⁻¹ : Matrix _ _ ℝ)) := by rw [← hu, Units.mul_inv]
      _ = (c ᵥ* Bℝ) ᵥ* (↑u⁻¹ : Matrix _ _ ℝ) := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  exact congr_fun hc0

/-- The real Euclidean image `Λ_ℝ ⊆ EuclideanSpace ℝ (Fin (2 * m + 1))` of the Bai–Galbraith
lattice `Λ`. -/
noncomputable def baiGalbraithRealLattice {m q : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod q))
    (t : Fin m → ZMod q) : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
  (baiGalbraithLattice A t).map intToEuclidean

/-- Characterization of membership in `baiGalbraithRealLattice A t`. -/
theorem mem_baiGalbraithRealLattice_iff {m q : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod q)}
    {t : Fin m → ZMod q} {v : EuclideanSpace ℝ (Fin (2 * m + 1))} :
    v ∈ baiGalbraithRealLattice A t ↔ ∃ x ∈ baiGalbraithLattice A t, intToEuclidean x = v :=
  Iff.rfl

/-- The Euclidean Bai–Galbraith lattice equals the integer span of the embedded rows of `B`. -/
theorem baiGalbraithRealLattice_eq_span_rows {m q : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q}
    (A_int : Matrix (Fin m) (Fin m) ℤ) (t_int : Fin m → ℤ)
    (hA : A_int.map (Int.cast : ℤ → ZMod q) = A)
    (ht : (Int.cast ∘ t_int : Fin m → ZMod q) = t) :
    baiGalbraithRealLattice A t =
      Submodule.span ℤ
        (Set.range fun i ↦ intToEuclidean (baiGalbraithBasisMatrix q A_int t_int i)) := by
  rw [baiGalbraithRealLattice, ← span_rows_baiGalbraithBasisMatrix_eq A_int t_int hA ht,
    Submodule.map_span, ← Set.range_comp]
  rfl

/-- Real basis of `EuclideanSpace ℝ (Fin (2 * m + 1))` formed by the embedded rows of `B` for
`q ≠ 0`. -/
noncomputable def baiGalbraithRealBasis {m q : ℕ} (hq : q ≠ 0)
    (A_int : Matrix (Fin m) (Fin m) ℤ) (t_int : Fin m → ℤ) :
    Module.Basis (Fin (2 * m + 1)) ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_rows_baiGalbraithBasisMatrix hq A_int t_int)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- For `NeZero q`, `baiGalbraithRealLattice A t` has the discrete topology. -/
theorem discreteTopology_baiGalbraithRealLattice {m q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin m) (ZMod q)) (t : Fin m → ZMod q) :
    DiscreteTopology (baiGalbraithRealLattice A t) := by
  have hq : q ≠ 0 := NeZero.ne q
  let b := baiGalbraithRealBasis hq (zmodLiftMatrix A) (zmodLiftVec t)
  have hspan : baiGalbraithRealLattice A t = Submodule.span ℤ (Set.range b) := by
    rw [baiGalbraithRealLattice_eq_span_rows (zmodLiftMatrix A) (zmodLiftVec t)
      (map_intCast_zmodLiftMatrix A) (intCast_comp_zmodLiftVec t)]
    congr 1
    ext v
    simp only [Set.mem_range, b, baiGalbraithRealBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hspan]
  infer_instance

/-- For `NeZero q`, `baiGalbraithRealLattice A t` is a full-rank `ℤ`-lattice in
`EuclideanSpace ℝ (Fin (2 * m + 1))`. -/
theorem isZLattice_baiGalbraithRealLattice {m q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin m) (ZMod q)) (t : Fin m → ZMod q)
    [DiscreteTopology (baiGalbraithRealLattice A t)] :
    IsZLattice ℝ (baiGalbraithRealLattice A t) := by
  have hq : q ≠ 0 := NeZero.ne q
  let b := baiGalbraithRealBasis hq (zmodLiftMatrix A) (zmodLiftVec t)
  have hspan : baiGalbraithRealLattice A t = Submodule.span ℤ (Set.range b) := by
    rw [baiGalbraithRealLattice_eq_span_rows (zmodLiftMatrix A) (zmodLiftVec t)
      (map_intCast_zmodLiftMatrix A) (intCast_comp_zmodLiftVec t)]
    congr 1
    ext v
    simp only [Set.mem_range, b, baiGalbraithRealBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨?_⟩
  rw [hspan]
  exact IsZLattice.span_top (K := ℝ) (L := Submodule.span ℤ (Set.range b))

/-- **Covolume of the Bai–Galbraith lattice**: for `NeZero q`,
`covolume (baiGalbraithRealLattice A t) = q ^ m`. -/
theorem covolume_baiGalbraithRealLattice {m q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin m) (ZMod q)) (t : Fin m → ZMod q)
    [DiscreteTopology (baiGalbraithRealLattice A t)]
    [IsZLattice ℝ (baiGalbraithRealLattice A t)] :
    ZLattice.covolume (baiGalbraithRealLattice A t) = (q : ℝ) ^ m := by
  have hq : q ≠ 0 := NeZero.ne q
  let A_int := zmodLiftMatrix A
  let t_int := zmodLiftVec t
  let B := baiGalbraithBasisMatrix q A_int t_int
  let b := baiGalbraithRealBasis hq A_int t_int
  have hspan : baiGalbraithRealLattice A t = Submodule.span ℤ (Set.range b) := by
    rw [baiGalbraithRealLattice_eq_span_rows A_int t_int
      (map_intCast_zmodLiftMatrix A) (intCast_comp_zmodLiftVec t)]
    congr 1
    ext v
    simp only [Set.mem_range, b, baiGalbraithRealBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  let e : (Fin (2 * m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    (EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm
  have hcov :
      ZLattice.covolume (ZLattice.comap ℝ (baiGalbraithRealLattice A t) e.toLinearMap) =
        ZLattice.covolume (baiGalbraithRealLattice A t) :=
    ZLattice.covolume_comap (baiGalbraithRealLattice A t)
      MeasureTheory.volume MeasureTheory.volume (PiLp.volume_preserving_toLp (Fin (2 * m + 1)))
  rw [← hcov]
  let bL : Module.Basis (Fin (2 * m + 1)) ℤ (baiGalbraithRealLattice A t) :=
    (Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ hspan.symm)
  let bC := bL.ofZLatticeComap ℝ (baiGalbraithRealLattice A t) e.toLinearEquiv
  rw [ZLattice.covolume_eq_det _ bC]
  have hmat : Matrix.of ((↑) ∘ bC) = B.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, bC, Module.Basis.ofZLatticeComap_apply,
      Matrix.map_apply, B]
    have hbL : ((bL i : baiGalbraithRealLattice A t) : EuclideanSpace ℝ (Fin (2 * m + 1))) =
        intToEuclidean (baiGalbraithBasisMatrix q A_int t_int i) := by
      change ((Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ) i :
        Submodule.span ℤ (Set.range b)) : EuclideanSpace ℝ (Fin (2 * m + 1))) = _
      rw [Module.Basis.span_apply]
      simp [b, baiGalbraithRealBasis]
    rw [hbL]
    change (intToEuclidean (baiGalbraithBasisMatrix q A_int t_int i)) j = _
    simp only [intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, Rat.cast_intCast]
  rw [hmat]
  have hdet : (B.map (Int.cast : ℤ → ℝ)).det = ((B.det : ℤ) : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det B).symm
  rw [hdet, det_baiGalbraithBasisMatrix, Int.cast_pow, Int.cast_natCast,
    abs_of_nonneg (by positivity)]

/-! ### Step (3): SVP equivalence, norm bounds, and secret recovery (`main.tex:187-196`) -/

/-- **Transpose equivalence (`main.tex:194`)**: `z^T B = y^T ↔ y = B^T z`. -/
theorem vecMul_eq_iff_transpose_mulVec {d : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin d) (Fin d) R) (z y : Fin d → R) :
    z ᵥ* B = y ↔ y = Bᵀ *ᵥ z := by
  rw [← Matrix.mulVec_transpose, eq_comm]

/-- Squared Euclidean norm of `y = (s | e | 1)^T` equals `‖s‖₂² + ‖e‖₂² + 1`. -/
theorem norm_sq_baiGalbraithTarget {m : ℕ} (s e : Fin m → ℤ) :
    ‖intToEuclidean (baiGalbraithTarget s e)‖ ^ 2 =
      ((dotProduct s s + dotProduct e e + 1 : ℤ) : ℝ) := by
  rw [norm_sq_intToEuclidean]
  congr 1
  simp only [dotProduct]
  rw [sum_baiGalbraithEquiv]
  simp only [baiGalbraithTarget, joinBaiGalbraith, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, mul_one]

/-- **Step (3) exact SVP attainment (`eq:LWE3`, `main.tex:188-191`)**: for `NeZero q`, there
exists a nonzero coordinate vector `z ∈ ℤ^{2m+1} \ {0}` whose lattice vector `z ᵥ* B` solves
exact `1`-SVP on `baiGalbraithRealLattice A t`. -/
theorem exists_baiGalbraith_svp_minimizer {m q : ℕ} [NeZero q]
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q}
    (A_int : Matrix (Fin m) (Fin m) ℤ) (t_int : Fin m → ℤ)
    (hA : A_int.map (Int.cast : ℤ → ZMod q) = A)
    (ht : (Int.cast ∘ t_int : Fin m → ZMod q) = t) :
    ∃ z : Fin (2 * m + 1) → ℤ, z ≠ 0 ∧
      Cslib.Crypto.SVP.IsSolution 1 (baiGalbraithRealLattice A t)
        (intToEuclidean (z ᵥ* baiGalbraithBasisMatrix q A_int t_int)) := by
  have hdisc := discreteTopology_baiGalbraithRealLattice A t
  have hne : baiGalbraithRealLattice A t ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    let idxLast : Fin (2 * m + 1) := baiGalbraithEquiv m (Sum.inr (Sum.inr ()))
    refine ⟨intToEuclidean (baiGalbraithBasisMatrix q A_int t_int idxLast), ?_, ?_⟩
    · rw [baiGalbraithRealLattice_eq_span_rows A_int t_int hA ht]
      exact Submodule.subset_span ⟨idxLast, rfl⟩
    · intro h0
      have hli := linearIndependent_rows_baiGalbraithBasisMatrix (NeZero.ne q) A_int t_int
      exact hli.ne_zero idxLast h0
  obtain ⟨v, hv⟩ := Cslib.Crypto.SVP.exists_isSolution_one hne
  obtain ⟨y, hyL, rfl⟩ := hv.mem
  have hySpan :
      y ∈ Submodule.span ℤ (Set.range fun i ↦ baiGalbraithBasisMatrix q A_int t_int i) := by
    rwa [span_rows_baiGalbraithBasisMatrix_eq A_int t_int hA ht]
  obtain ⟨z, hz⟩ := (mem_span_rows_iff_exists_vecMul _ _).1 hySpan
  refine ⟨z, ?_, hz ▸ hv⟩
  intro hz0
  rw [hz0, Matrix.zero_vecMul] at hz
  rw [← hz, map_zero] at hv
  exact hv.ne_zero rfl

/-- Upper bound on the first minimum `λ₁(Λ_ℝ)` in terms of the target vector `y = (s | e | 1)^T`:
under `eq:LWE1`, `λ₁(Λ_ℝ) ≤ √(‖s‖₂² + ‖e‖₂² + 1)`. -/
theorem minimum_baiGalbraithRealLattice_le_target {m q : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q} {s e : Fin m → ℤ}
    (hlwe : A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t) :
    ZLattice.minimum (baiGalbraithRealLattice A t) ≤
      Real.sqrt (((dotProduct s s + dotProduct e e + 1 : ℤ) : ℝ)) := by
  have hmem : intToEuclidean (baiGalbraithTarget s e) ∈ baiGalbraithRealLattice A t :=
    ⟨baiGalbraithTarget s e, baiGalbraithTarget_mem_lattice hlwe, rfl⟩
  have hne : intToEuclidean (baiGalbraithTarget s e) ≠ 0 := by
    intro h0
    exact baiGalbraithTarget_ne_zero s e (intToEuclidean_injective (by simpa using h0))
  have hle := ZLattice.minimum_le_norm hmem hne
  have hnorm :
      ‖intToEuclidean (baiGalbraithTarget s e)‖ =
        Real.sqrt (((dotProduct s s + dotProduct e e + 1 : ℤ) : ℝ)) := by
    rw [← norm_sq_baiGalbraithTarget s e, Real.sqrt_sq (norm_nonneg _)]
  rwa [hnorm] at hle

/-- Bounded-coordinate norm estimate (`main.tex:119, 156, 223`): if `|s_i| ≤ B₀` and `|e_i| ≤ B₀`
for all `i`, then `λ₁(Λ_ℝ) ≤ √(2 * m * B₀² + 1)`. -/
theorem minimum_baiGalbraithRealLattice_le_of_bounded {m q B₀ : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q} {s e : Fin m → ℤ}
    (hlwe : A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t)
    (hs : s ∈ boundedIntSet m B₀) (he : e ∈ boundedIntSet m B₀) :
    ZLattice.minimum (baiGalbraithRealLattice A t) ≤
      Real.sqrt ((2 * m * B₀ ^ 2 + 1 : ℕ) : ℝ) := by
  refine (minimum_baiGalbraithRealLattice_le_target hlwe).trans (Real.sqrt_le_sqrt ?_)
  have hs' : ∀ i : Fin m, s i * s i ≤ (B₀ : ℤ) ^ 2 := fun i ↦ by
    have hi := (mem_boundedIntSet_iff.1 hs) i
    nlinarith [sq_abs (s i), abs_nonneg (s i)]
  have he' : ∀ i : Fin m, e i * e i ≤ (B₀ : ℤ) ^ 2 := fun i ↦ by
    have hi := (mem_boundedIntSet_iff.1 he) i
    nlinarith [sq_abs (e i), abs_nonneg (e i)]
  have hsum_s : dotProduct s s ≤ (m : ℤ) * (B₀ : ℤ) ^ 2 := by
    calc dotProduct s s = ∑ i : Fin m, s i * s i := rfl
      _ ≤ ∑ _i : Fin m, (B₀ : ℤ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hs' i
      _ = (m : ℤ) * (B₀ : ℤ) ^ 2 := by simp
  have hsum_e : dotProduct e e ≤ (m : ℤ) * (B₀ : ℤ) ^ 2 := by
    calc dotProduct e e = ∑ i : Fin m, e i * e i := rfl
      _ ≤ ∑ _i : Fin m, (B₀ : ℤ) ^ 2 := Finset.sum_le_sum fun i _ ↦ he' i
      _ = (m : ℤ) * (B₀ : ℤ) ^ 2 := by simp
  have hint : dotProduct s s + dotProduct e e + 1 ≤ ((2 * m * B₀ ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hint

/-- **Unique-SVP secret and error recovery (`main.tex:187-196`)**: if `y = (s | e | 1)^T` is the
unique shortest nonzero vector of `Λ` up to sign, then any exact `1`-SVP solution `z ᵥ* B`
equals `±y`, so scaling its secret and error blocks by its last coordinate `±1` recovers `(s, e)`
exactly. -/
theorem recover_secret_of_unique_svp {m q : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod q)} {t : Fin m → ZMod q} {s e : Fin m → ℤ}
    (hlwe : A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t)
    (huniq : ∀ v ∈ baiGalbraithLattice A t, v ≠ 0 →
      ‖intToEuclidean v‖ ≤ ‖intToEuclidean (baiGalbraithTarget s e)‖ →
      v = baiGalbraithTarget s e ∨ v = -baiGalbraithTarget s e)
    {v : Fin (2 * m + 1) → ℤ}
    (hv : Cslib.Crypto.SVP.IsSolution 1 (baiGalbraithRealLattice A t) (intToEuclidean v)) :
    (v = baiGalbraithTarget s e ∨ v = -baiGalbraithTarget s e) ∧
      splitHomog v • splitSecret v = s ∧ splitHomog v • splitError v = e := by
  have hvL : v ∈ baiGalbraithLattice A t := by
    obtain ⟨w, hwL, hwEq⟩ := hv.mem
    exact (intToEuclidean_injective hwEq) ▸ hwL
  have hv0 : v ≠ 0 := fun h0 ↦ hv.ne_zero (by rw [h0, map_zero])
  have hyMem : intToEuclidean (baiGalbraithTarget s e) ∈ baiGalbraithRealLattice A t :=
    ⟨baiGalbraithTarget s e, baiGalbraithTarget_mem_lattice hlwe, rfl⟩
  have hy0 : intToEuclidean (baiGalbraithTarget s e) ≠ 0 :=
    fun h0 ↦ baiGalbraithTarget_ne_zero s e (intToEuclidean_injective (by simpa using h0))
  have hnorm : ‖intToEuclidean v‖ ≤ ‖intToEuclidean (baiGalbraithTarget s e)‖ := by
    calc ‖intToEuclidean v‖ ≤ 1 * ZLattice.minimum (baiGalbraithRealLattice A t) := hv.norm_le
      _ = ZLattice.minimum (baiGalbraithRealLattice A t) := one_mul _
      _ ≤ ‖intToEuclidean (baiGalbraithTarget s e)‖ := ZLattice.minimum_le_norm hyMem hy0
  have hpm := huniq v hvL hv0 hnorm
  refine ⟨hpm, ?_, ?_⟩
  · rcases hpm with rfl | rfl
    · simp [baiGalbraithTarget]
    · simp [baiGalbraithTarget]
  · rcases hpm with rfl | rfl
    · simp [baiGalbraithTarget]
    · simp [baiGalbraithTarget]

/-! ### Non-degenerate intended-domain witness (`q = 71`, `n = 2`, `k = 1`, negacyclic `A`) -/

/-- Concrete negacyclic LWE instance (`k = 1`, `n = 2`, `q = 71`, `a = ![3, 5]`, `s = ![1, -1]`,
`e = ![0, 1]`, `t = ![8, 3]`) demonstrating that all hypotheses of
`baiGalbraithTarget_mem_lattice`, `covolume_baiGalbraithRealLattice`, and
`recover_secret_of_unique_svp` hold jointly on a non-degenerate intended-domain instance from
the paper's `q = 71` experimental regime. -/
theorem baiGalbraith_nonvacuity :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 71) := negacyclicBlock ![(3 : ZMod 71), 5]
    let s : Fin 2 → ℤ := ![1, -1]
    let e : Fin 2 → ℤ := ![0, 1]
    let t : Fin 2 → ZMod 71 := ![8, 3]
    A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t ∧
    s ∈ boundedIntSet 2 2 ∧
    e ∈ boundedIntSet 2 2 ∧
    (∀ v ∈ baiGalbraithLattice A t, v ≠ 0 →
      ‖intToEuclidean v‖ ≤ ‖intToEuclidean (baiGalbraithTarget s e)‖ →
      v = baiGalbraithTarget s e ∨ v = -baiGalbraithTarget s e) := by
  intro A s e t
  have hA00 : A 0 0 = 3 := by
    simpa [A] using negacyclicBlock_apply_of_le ![(3 : ZMod 71), 5] (i := 0) (j := 0) le_rfl
  have hA01 : A 0 1 = -5 := by
    simpa [A] using negacyclicBlock_apply_of_lt ![(3 : ZMod 71), 5] (i := 0) (j := 1) (by decide)
  have hA10 : A 1 0 = 5 := by
    simpa [A] using negacyclicBlock_apply_of_le ![(3 : ZMod 71), 5] (i := 1) (j := 0) (by decide)
  have hA11 : A 1 1 = 3 := by
    simpa [A] using negacyclicBlock_apply_of_le ![(3 : ZMod 71), 5] (i := 1) (j := 1) le_rfl
  have hlwe : A *ᵥ (Int.cast ∘ s) + (Int.cast ∘ e) = t := by
    funext i
    fin_cases i <;>
      simp [s, e, t, hA00, hA01, hA10, hA11, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hs : s ∈ boundedIntSet 2 2 := by
    rw [mem_boundedIntSet_iff]
    intro i; fin_cases i <;> simp [s]
  have he : e ∈ boundedIntSet 2 2 := by
    rw [mem_boundedIntSet_iff]
    intro i; fin_cases i <;> simp [e]
  refine ⟨hlwe, hs, he, ?_⟩
  intro v hvL hv0 hnorm
  have hsq : ‖intToEuclidean v‖ ^ 2 ≤ ‖intToEuclidean (baiGalbraithTarget s e)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_sq_intToEuclidean, norm_sq_baiGalbraithTarget] at hsq
  have hsqZ : dotProduct v v ≤ dotProduct s s + dotProduct e e + 1 := by exact_mod_cast hsq
  have hrhs : dotProduct s s + dotProduct e e + 1 = 4 := by
    simp [s, e, dotProduct, Fin.sum_univ_two]
  rw [hrhs] at hsqZ
  set x0 : ℤ := v 0
  set x1 : ℤ := v 1
  set e0 : ℤ := v 2
  set e1 : ℤ := v 3
  set w : ℤ := v 4
  have hsum : x0 * x0 + x1 * x1 + e0 * e0 + e1 * e1 + w * w ≤ 4 := by
    simpa [dotProduct, Fin.sum_univ_five, x0, x1, e0, e1, w] using hsqZ
  have hx0b : -2 ≤ x0 ∧ x0 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg e0,
      mul_self_nonneg e1, mul_self_nonneg w]
  have hx1b : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg e0,
      mul_self_nonneg e1, mul_self_nonneg w]
  have he0b : -2 ≤ e0 ∧ e0 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg e0,
      mul_self_nonneg e1, mul_self_nonneg w]
  have he1b : -2 ≤ e1 ∧ e1 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg e0,
      mul_self_nonneg e1, mul_self_nonneg w]
  have hwb : -2 ≤ w ∧ w ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg e0,
      mul_self_nonneg e1, mul_self_nonneg w]
  have hmem := mem_baiGalbraithLattice_iff.1 hvL
  have hm0 := congr_fun hmem 0
  have hm1 := congr_fun hmem 1
  have hmod0 : ((3 * x0 - 5 * x1 + e0 - 8 * w : ℤ) : ZMod 71) = 0 := by
    have h0' :
        (3 : ZMod 71) * (x0 : ZMod 71) + (-5 : ZMod 71) * (x1 : ZMod 71) + (e0 : ZMod 71) =
          (w : ZMod 71) * 8 := by
      simpa [t, hA00, hA01, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        splitSecret, splitError, splitHomog, baiGalbraithEquiv, x0, x1, e0, w] using hm0
    push_cast
    linear_combination h0'
  have hmod1 : ((5 * x0 + 3 * x1 + e1 - 3 * w : ℤ) : ZMod 71) = 0 := by
    have h1' :
        (5 : ZMod 71) * (x0 : ZMod 71) + (3 : ZMod 71) * (x1 : ZMod 71) + (e1 : ZMod 71) =
          (w : ZMod 71) * 3 := by
      simpa [t, hA10, hA11, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        splitSecret, splitError, splitHomog, baiGalbraithEquiv, x0, x1, e1, w] using hm1
    push_cast
    linear_combination h1'
  have hd0 : (71 : ℤ) ∣ (3 * x0 - 5 * x1 + e0 - 8 * w) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).1 hmod0
  have hd1 : (71 : ℤ) ∣ (5 * x0 + 3 * x1 + e1 - 3 * w) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).1 hmod1
  have heq0 : 3 * x0 - 5 * x1 + e0 - 8 * w = 0 := by
    obtain ⟨k, hk⟩ := hd0; omega
  have heq1 : 5 * x0 + 3 * x1 + e1 - 3 * w = 0 := by
    obtain ⟨k, hk⟩ := hd1; omega
  have hnz : x0 ≠ 0 ∨ x1 ≠ 0 ∨ e0 ≠ 0 ∨ e1 ≠ 0 ∨ w ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    funext i
    fin_cases i <;> simp [x0, x1, e0, e1, w] at hall ⊢ <;> tauto
  have hcases :
      (x0 = 1 ∧ x1 = -1 ∧ e0 = 0 ∧ e1 = 1 ∧ w = 1) ∨
      (x0 = -1 ∧ x1 = 1 ∧ e0 = 0 ∧ e1 = -1 ∧ w = -1) := by
    have he0_eq : e0 = 8 * w - 3 * x0 + 5 * x1 := by omega
    have he1_eq : e1 = 3 * w - 5 * x0 - 3 * x1 := by omega
    have hws : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
    have hx0s : x0 = -2 ∨ x0 = -1 ∨ x0 = 0 ∨ x0 = 1 ∨ x0 = 2 := by omega
    have hx1s : x1 = -2 ∨ x1 = -1 ∨ x1 = 0 ∨ x1 = 1 ∨ x1 = 2 := by omega
    rw [he0_eq, he1_eq] at hsum hnz ⊢
    rcases hws with hw | hw | hw | hw | hw <;>
      rcases hx0s with hx0 | hx0 | hx0 | hx0 | hx0 <;>
      rcases hx1s with hx1 | hx1 | hx1 | hx1 | hx1 <;>
      (rw [hw, hx0, hx1] at hsum hnz ⊢; omega)
  rcases hcases with ⟨hx0, hx1, he0, he1, hw⟩ | ⟨hx0, hx1, he0, he1, hw⟩
  · left
    funext i
    fin_cases i <;>
      simp [baiGalbraithTarget, joinBaiGalbraith, baiGalbraithEquiv, s, e,
        show v 0 = 1 from hx0, show v 1 = -1 from hx1, show v 2 = 0 from he0,
        show v 3 = 1 from he1, show v 4 = 1 from hw]
  · right
    funext i
    fin_cases i <;>
      simp [baiGalbraithTarget, joinBaiGalbraith, baiGalbraithEquiv, s, e,
        show v 0 = -1 from hx0, show v 1 = 1 from hx1, show v 2 = 0 from he0,
        show v 3 = -1 from he1, show v 4 = -1 from hw]

end Papers.arxiv_2502_05160
