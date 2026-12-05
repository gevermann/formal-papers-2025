module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A lower bound on
   the number of bent squares", arXiv:2508.14605, https://arxiv.org/abs/2508.14605. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Algebra.Order.Ring.Abs

/-!
# Preliminaries for Bent Functions, Hadamard Matrices, and Bent Squares

Foundational definitions and structural bridges for Sections 2 and 3 of Jan Kristian Haugland,
"A lower bound on the number of bent squares" (`arXiv:2508.14605`).

## Main declarations

- `Papers.arxiv_2508_14605.lexIdx`, `Papers.arxiv_2508_14605.halfSplitEquiv`:
  lexicographical indexing `(Fin n → ZMod 2) ≃ Fin (2 ^ n)` and half-coordinate splitting
  `(Fin (2 * m) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin m → ZMod 2)`.
- `Papers.arxiv_2508_14605.IsAffineBoolean`, `Papers.arxiv_2508_14605.IsEAEquivalent`:
  affine Boolean functions (degree `≤ 1` ANF polynomial) and extended affine equivalence.
- `Papers.arxiv_2508_14605.zmodTwoSign`, `Papers.arxiv_2508_14605.walshTransform`,
  `Papers.arxiv_2508_14605.signVec`, `Papers.arxiv_2508_14605.walshSpectrumVec`:
  sign encoding `(-1)^z`, unnormalized Walsh transform `W_f`, and row-vector Walsh spectrum.
- `Papers.arxiv_2508_14605.IsBent`, `Papers.arxiv_2508_14605.bentCount`:
  bent Boolean functions, proof that bent functions exist only in even dimensions, bridge to
  `BooleanFunction.IsBentFunction`, and the bent-function count `b_n`.
- `Papers.arxiv_2508_14605.hadamardPowTwo_symm`,
  `Papers.arxiv_2508_14605.hadamardPowTwo_mul_self`,
  `Papers.arxiv_2508_14605.hadamardPowTwo_lexIdx`,
  `Papers.arxiv_2508_14605.signVec_vecMul_hadamardPowTwo`:
  symmetry, `H_n ^ 2 = 2^n • I`, and character evaluation of `Matrix.hadamardPowTwo`.
- `Papers.arxiv_2508_14605.signMatrix`, `Papers.arxiv_2508_14605.bentSquareMatrix`,
  `Papers.arxiv_2508_14605.IsWalshSpectrum`, `Papers.arxiv_2508_14605.IsBentSquare`,
  `Papers.arxiv_2508_14605.bentSquareCount`:
  bent-square matrix `B_f = A_f * H_{n/2}` and bent-square predicate.

## Source correspondence

- `bent_squares_3.tex`, Section 2 (`Preliminaries`, L41-47) and
  Section 3 (`Bent squares`, L48-52).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset
open scoped Matrix

/-! ### Lexicographical Indexing and Coordinate Splitting -/

section LexIndexing

/-- Lexicographical indexing equivalence `(Fin n → ZMod 2) ≃ Fin (2 ^ n)` induced by
`BooleanFunction.boolVecEquivZMod2` and `BooleanFunction.boolCubeEquivFin`. -/
noncomputable def lexIdx (n : ℕ) : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
  (BooleanFunction.boolVecEquivZMod2 n).symm.trans (BooleanFunction.boolCubeEquivFin n)

/-- Definitional unfolding of `lexIdx`. -/
lemma lexIdx_def (n : ℕ) :
    lexIdx n =
      (BooleanFunction.boolVecEquivZMod2 n).symm.trans (BooleanFunction.boolCubeEquivFin n) :=
  (rfl)

/-- Applying `lexIdx n` to `x`. -/
@[grind =]
lemma lexIdx_apply {n : ℕ} (x : Fin n → ZMod 2) :
    lexIdx n x =
      BooleanFunction.boolCubeEquivFin n ((BooleanFunction.boolVecEquivZMod2 n).symm x) :=
  (rfl)

/-- Applying `(lexIdx n).symm` to `i`. -/
@[grind =]
lemma lexIdx_symm_apply {n : ℕ} (i : Fin (2 ^ n)) :
    (lexIdx n).symm i = BooleanFunction.boolVecEquivZMod2 n
      ((BooleanFunction.boolCubeEquivFin n).symm i) :=
  (rfl)

private lemma val_finProdFinEquiv {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).val = p.2.val + b * p.1.val :=
  rfl

private lemma boolCubeEquivFin_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₁ → Bool) :
    (BooleanFunction.boolCubeEquivFin n₁ x).val =
      (BooleanFunction.boolCubeEquivFin n₂ (fun i ↦ x (finCongr h.symm i))).val := by
  subst h
  rfl

private lemma boolCubeEquivFin_add (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂) → Bool) :
    (BooleanFunction.boolCubeEquivFin (n₁ + n₂) x).val =
      (BooleanFunction.boolCubeEquivFin n₁ (fun i ↦ x (Fin.castAdd n₂ i))).val * 2 ^ n₂ +
        (BooleanFunction.boolCubeEquivFin n₂ (fun j ↦ x (Fin.natAdd n₁ j))).val := by
  induction n₁ with
  | zero =>
    have h0 : (fun j : Fin n₂ ↦ x (Fin.natAdd 0 j)) =
        (fun j : Fin n₂ ↦ x (finCongr (Nat.zero_add n₂).symm j)) := by
      ext j
      exact congrArg x (Fin.ext (by simp))
    rw [BooleanFunction.boolCubeEquivFin_zero_apply, Fin.val_mk, zero_mul, h0]
    conv_rhs => rw [zero_add]
    exact boolCubeEquivFin_cast (Nat.zero_add n₂) x
  | succ k ih =>
    have hsucc : (k + 1) + n₂ = (k + n₂) + 1 := Nat.succ_add k n₂
    let x' : Fin ((k + n₂) + 1) → Bool := fun p ↦ x (finCongr hsucc.symm p)
    have hx : (BooleanFunction.boolCubeEquivFin ((k + 1) + n₂) x).val =
        (BooleanFunction.boolCubeEquivFin ((k + n₂) + 1) x').val :=
      boolCubeEquivFin_cast hsucc x
    rw [hx, BooleanFunction.boolCubeEquivFin_succ_apply]
    simp only [finCongr_apply, Fin.val_cast, val_finProdFinEquiv]
    have h0 : x' 0 = x (Fin.castAdd n₂ 0) :=
      congrArg x (Fin.ext rfl)
    have ih_app := ih (Fin.tail x')
    have hleft :
        (fun i : Fin k ↦ (Fin.tail x') (Fin.castAdd n₂ i)) =
          Fin.tail (fun i : Fin (k + 1) ↦ x (Fin.castAdd n₂ i)) := by
      ext i
      exact congrArg x (Fin.ext (by simp))
    have hright :
        (fun j : Fin n₂ ↦ (Fin.tail x') (Fin.natAdd k j)) =
          (fun j : Fin n₂ ↦ x (Fin.natAdd (k + 1) j)) := by
      ext j
      exact congrArg x (Fin.ext (by simp [Nat.succ_add]))
    rw [h0, ih_app, hleft, hright, BooleanFunction.boolCubeEquivFin_succ_apply]
    simp only [finCongr_apply, Fin.val_cast, val_finProdFinEquiv]
    rw [pow_add]
    ring

/-- Recursive splitting formula for `lexIdx (r + 1)` into first bit and tail. -/
lemma lexIdx_succ_apply {r : ℕ} (x : Fin (r + 1) → ZMod 2) :
    lexIdx (r + 1) x =
      finCongr (@Nat.pow_succ' 2 r).symm
        (finProdFinEquiv (finTwoEquiv.symm (x 0 == 1), lexIdx r (Fin.tail x))) :=
  (rfl)

/-- Inverse formula for `(lexIdx (r + 1)).symm` on `finProdFinEquiv (b, j)`. -/
lemma lexIdx_symm_succ_prod {r : ℕ} (b : Fin 2) (j : Fin (2 ^ r)) :
    (lexIdx (r + 1)).symm
        (finCongr (@Nat.pow_succ' 2 r).symm (finProdFinEquiv (b, j))) =
      Fin.cons (if b = 1 then 1 else 0) ((lexIdx r).symm j) := by
  apply (lexIdx (r + 1)).injective
  rw [Equiv.apply_symm_apply, lexIdx_succ_apply]
  congr 1
  rw [Fin.tail_cons, Equiv.apply_symm_apply]
  congr 1
  apply Prod.ext
  · simp only [Fin.cons_zero]
    fin_cases b <;> rfl
  · rfl

/-- Splitting `(Fin (2 * m) → ZMod 2)` into left and right `m`-tuples. -/
def halfSplitEquiv (m : ℕ) :
    (Fin (2 * m) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin m → ZMod 2) where
  toFun x :=
    (fun i ↦ x (finCongr (two_mul m).symm (Fin.castAdd m i)),
     fun j ↦ x (finCongr (two_mul m).symm (Fin.natAdd m j)))
  invFun p k :=
    if h : (finCongr (two_mul m) k).val < m then
      p.1 ⟨(finCongr (two_mul m) k).val, h⟩
    else
      p.2 ⟨(finCongr (two_mul m) k).val - m, by omega⟩
  left_inv x := by
    ext k
    dsimp only
    split_ifs with h
    · exact congrArg x (Fin.ext (by simp [finCongr_apply]))
    · refine congrArg x (Fin.ext ?_)
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h ⊢
      omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [finCongr_apply]
    · simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      split_ifs with h
      · omega
      · exact congrArg p.2 (Fin.ext (by simp))

/-- Definitional unfolding of the first component of `halfSplitEquiv`. -/
lemma halfSplitEquiv_apply_fst {m : ℕ} (x : Fin (2 * m) → ZMod 2) (i : Fin m) :
    (halfSplitEquiv m x).1 i = x (finCongr (two_mul m).symm (Fin.castAdd m i)) :=
  (rfl)

/-- Definitional unfolding of the second component of `halfSplitEquiv`. -/
lemma halfSplitEquiv_apply_snd {m : ℕ} (x : Fin (2 * m) → ZMod 2) (j : Fin m) :
    (halfSplitEquiv m x).2 j = x (finCongr (two_mul m).symm (Fin.natAdd m j)) :=
  (rfl)

/-- Inverse evaluation of `halfSplitEquiv` on the first half of coordinates. -/
@[simp, grind =]
lemma halfSplitEquiv_symm_castAdd {m : ℕ} (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (i : Fin m) :
    (halfSplitEquiv m).symm p (Fin.cast (two_mul m).symm (Fin.castAdd m i)) = p.1 i := by
  have hp := congrArg Prod.fst ((halfSplitEquiv m).apply_symm_apply p)
  exact congrFun hp i

/-- Inverse evaluation of `halfSplitEquiv` on the second half of coordinates. -/
@[simp, grind =]
lemma halfSplitEquiv_symm_natAdd {m : ℕ} (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (j : Fin m) :
    (halfSplitEquiv m).symm p (Fin.cast (two_mul m).symm (j.addNat m)) = p.2 j := by
  have hp := congrArg Prod.snd ((halfSplitEquiv m).apply_symm_apply p)
  have h1 := congrFun hp j
  rw [halfSplitEquiv_apply_snd, finCongr_apply, Fin.natAdd_eq_addNat] at h1
  exact h1

/-- `halfSplitEquiv` respects `dotProduct` over `ZMod 2`. -/
lemma dotProduct_halfSplitEquiv {m : ℕ} (x y : Fin (2 * m) → ZMod 2) :
    dotProduct x y =
      dotProduct (halfSplitEquiv m x).1 (halfSplitEquiv m y).1 +
        dotProduct (halfSplitEquiv m x).2 (halfSplitEquiv m y).2 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finCongr (two_mul m)).symm, Fin.sum_univ_add]
  rfl

/-- `lexIdx (2 * m)` decomposes into `finProdFinEquiv` of `lexIdx m` on the two halves. -/
lemma lexIdx_two_mul_val {m : ℕ} (x : Fin (2 * m) → ZMod 2) :
    (lexIdx (2 * m) x).val =
      (lexIdx m (halfSplitEquiv m x).1).val * 2 ^ m + (lexIdx m (halfSplitEquiv m x).2).val := by
  let b : Fin (m + m) → Bool := fun k ↦
    (BooleanFunction.boolVecEquivZMod2 (2 * m)).symm x (finCongr (two_mul m).symm k)
  have hcast :=
    boolCubeEquivFin_cast (two_mul m) ((BooleanFunction.boolVecEquivZMod2 (2 * m)).symm x)
  have hadd := boolCubeEquivFin_add m m b
  have hb1 : (fun i : Fin m ↦ b (Fin.castAdd m i)) =
      (BooleanFunction.boolVecEquivZMod2 m).symm (halfSplitEquiv m x).1 := by
    ext i
    rfl
  have hb2 : (fun j : Fin m ↦ b (Fin.natAdd m j)) =
      (BooleanFunction.boolVecEquivZMod2 m).symm (halfSplitEquiv m x).2 := by
    ext j
    rfl
  rw [lexIdx_apply, hcast]
  change (BooleanFunction.boolCubeEquivFin (m + m) b).val = _
  rw [hadd, hb1, hb2]
  rfl

/-- Equivalence version of `lexIdx_two_mul_val`. -/
lemma lexIdx_two_mul_eq {m : ℕ} (x : Fin (2 * m) → ZMod 2) :
    lexIdx (2 * m) x =
      finCongr (by rw [← pow_add, ← two_mul] : 2 ^ m * 2 ^ m = 2 ^ (2 * m))
        (finProdFinEquiv (lexIdx m (halfSplitEquiv m x).1, lexIdx m (halfSplitEquiv m x).2)) := by
  ext
  rw [lexIdx_two_mul_val, finCongr_apply, Fin.val_cast, val_finProdFinEquiv]
  ring

end LexIndexing

/-! ### Affine Boolean Functions and Extended Affine Equivalence -/

section AffineAndEA

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is *affine* if every monomial in its
multilinear algebraic normal form polynomial over `ZMod 2` has total degree `0` or `1`. -/
def IsAffineBoolean {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (BooleanFunction.anfPoly f).totalDegree ≤ 1

/-- Definitional unfolding of `IsAffineBoolean`. -/
lemma isAffineBoolean_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsAffineBoolean f = ((BooleanFunction.anfPoly f).totalDegree ≤ 1) :=
  (rfl)

/-- Logical characterization of `IsAffineBoolean`. -/
@[simp, grind =]
lemma isAffineBoolean_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsAffineBoolean f ↔ (BooleanFunction.anfPoly f).totalDegree ≤ 1 :=
  Iff.rfl

private lemma isMultilinearPoly_C {σ : Type*} (c : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.C c : MvPolynomial σ (ZMod 2)) := by
  classical
  intro m hm i
  rw [MvPolynomial.support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [Finset.mem_singleton] at hm
    subst hm
    simp

private lemma isMultilinearPoly_C_mul_X {σ : Type*} (c : ZMod 2) (j : σ) :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.C c * MvPolynomial.X j : MvPolynomial σ (ZMod 2)) := by
  classical
  intro m hm i
  rw [MvPolynomial.C_mul_X_eq_monomial] at hm
  have hm0 := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm0
  subst hm0
  rw [Finsupp.single_apply]
  split_ifs <;> omega

private lemma isMultilinearPoly_add_aux {σ : Type*} {p q : MvPolynomial σ (ZMod 2)}
    (hp : BooleanFunction.IsMultilinearPoly p) (hq : BooleanFunction.IsMultilinearPoly q) :
    BooleanFunction.IsMultilinearPoly (p + q) := by
  classical
  intro m hm i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (fun h ↦ hp m h i)
    (fun h ↦ hq m h i)

private lemma isMultilinearPoly_sum_aux {σ ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ (ZMod 2))
    (hg : ∀ j ∈ s, BooleanFunction.IsMultilinearPoly (g j)) :
    BooleanFunction.IsMultilinearPoly (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro m hm
    simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinearPoly_add_aux (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma totalDegree_le_one_mem_support {σ : Type*} {p : MvPolynomial σ (ZMod 2)}
    (hp : p.totalDegree ≤ 1) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    m = 0 ∨ ∃ i : σ, m = Finsupp.single i 1 := by
  classical
  have hsum : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hmi_le : m i ≤ m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hmi_eq : m i = 1 := by omega
    refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      simp [hmi_eq]
    · rw [Finsupp.single_eq_of_ne hji]
      by_contra hmj
      have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
      have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hmj
      have hpair : m i + m j ≤ m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hi]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, hj⟩)) _
      omega

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is affine iff there exist
`a : Fin n → ZMod 2` and `c : ZMod 2` such that `f x = dotProduct a x + c` for all `x`. -/
theorem isAffineBoolean_iff_exists_dotProduct {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsAffineBoolean f ↔ ∃ (a : Fin n → ZMod 2) (c : ZMod 2), ∀ x, f x = dotProduct a x + c := by
  classical
  constructor
  · intro hp
    let p := BooleanFunction.anfPoly f
    refine ⟨fun i ↦ p.coeff (Finsupp.single i 1), p.coeff 0, fun x ↦ ?_⟩
    rw [← BooleanFunction.eval_anfPoly f x]
    change MvPolynomial.eval x p = dotProduct (fun i ↦ p.coeff (Finsupp.single i 1)) x + p.coeff 0
    let S : Finset (Fin n →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1)
    have hsub : p.support ⊆ S := by
      intro m hm
      rcases totalDegree_le_one_mem_support hp hm with rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have heval : MvPolynomial.eval x p =
        ∑ m ∈ S, p.coeff m * ∏ i : Fin n, x i ^ m i := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_subset hsub fun m _ hmp ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hmp, zero_mul]
    have h0_not : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have h := Finsupp.ext_iff.mp hi i
      simp at h
    have hinj : Function.Injective (fun i : Fin n ↦ Finsupp.single i 1) := by
      intro i j hij
      have h := Finsupp.ext_iff.mp hij i
      simp only [Finsupp.single_apply, ↓reduceIte] at h
      by_contra hne
      have hne' : j ≠ i := Ne.symm hne
      simp [hne'] at h
    rw [heval, Finset.sum_insert h0_not,
      Finset.prod_eq_one (fun i _ ↦ by simp), mul_one,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : (∏ j : Fin n, x j ^ (Finsupp.single i 1) j) = x i := by
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rw [hprod]
  · rintro ⟨a, c, hf⟩
    let p : MvPolynomial (Fin n) (ZMod 2) :=
      MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i
    have hp_ml : BooleanFunction.IsMultilinearPoly p :=
      isMultilinearPoly_add_aux (isMultilinearPoly_C c)
        (isMultilinearPoly_sum_aux Finset.univ _ fun j _ ↦ isMultilinearPoly_C_mul_X (a j) j)
    have hp_eval : (fun x ↦ MvPolynomial.eval x p) = f := by
      ext x
      rw [hf x]
      simp only [p, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
        dotProduct, add_comm c]
    have hanf : BooleanFunction.anfPoly f = p := by
      rw [← hp_eval]
      exact BooleanFunction.anfPoly_eval_eq_self hp_ml
    rw [isAffineBoolean_iff, hanf]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Every `AffineMap` `(Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2` is an affine Boolean function. -/
lemma isAffineBoolean_affineMap {n : ℕ} (h : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) :
    IsAffineBoolean h := by
  rw [isAffineBoolean_iff_exists_dotProduct]
  refine ⟨fun i ↦ h.linear (Pi.single i 1), h 0, fun x ↦ ?_⟩
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : h x = h.linear x + h 0 := by
    simpa [vadd_eq_add, sub_zero] using h.map_vadd 0 x
  rw [hlin]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, dotProduct, mul_comm]

/-- Adding two affine Boolean functions yields an affine Boolean function. -/
lemma isAffineBoolean_add {n : ℕ} {h₁ h₂ : (Fin n → ZMod 2) → ZMod 2}
    (hh₁ : IsAffineBoolean h₁) (hh₂ : IsAffineBoolean h₂) :
    IsAffineBoolean (fun x ↦ h₁ x + h₂ x) := by
  rw [isAffineBoolean_iff_exists_dotProduct] at hh₁ hh₂ ⊢
  rcases hh₁ with ⟨a₁, c₁, h₁_eq⟩
  rcases hh₂ with ⟨a₂, c₂, h₂_eq⟩
  refine ⟨a₁ + a₂, c₁ + c₂, fun x ↦ ?_⟩
  rw [h₁_eq x, h₂_eq x, add_dotProduct]
  ring

/-- Composing an affine Boolean function with an affine map yields an affine Boolean function. -/
lemma isAffineBoolean_comp_affineMap {n : ℕ} {h : (Fin n → ZMod 2) → ZMod 2}
    (hh : IsAffineBoolean h) (π : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2)) :
    IsAffineBoolean (fun x ↦ h (π x)) := by
  rw [isAffineBoolean_iff_exists_dotProduct] at hh
  rcases hh with ⟨a, c, h_eq⟩
  let φ : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ dotProduct a y + c
      linear :=
        { toFun := fun y ↦ dotProduct a y
          map_add' := fun u v ↦ dotProduct_add a u v
          map_smul' := fun r u ↦ by simp [dotProduct_smul] }
      map_vadd' := fun p v ↦ by
        simp [vadd_eq_add, dotProduct_add]
        ring }
  have hcomp : (fun x ↦ h (π x)) = ⇑(φ.comp π) := by
    ext x
    simp [φ, h_eq]
  rw [hcomp]
  exact isAffineBoolean_affineMap (φ.comp π)

/-- Two Boolean functions `f, g : (Fin n → ZMod 2) → ZMod 2` are *extended affine equivalent*
(`EA-equivalent`) if there exist an affine permutation `π` of `Fin n → ZMod 2` and an affine
Boolean function `h` such that `g x = f (π x) + h x` for all `x`. -/
def IsEAEquivalent {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (π : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (h : (Fin n → ZMod 2) → ZMod 2), IsAffineBoolean h ∧ ∀ x, g x = f (π x) + h x

/-- Definitional unfolding of `IsEAEquivalent`. -/
lemma isEAEquivalent_def {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    IsEAEquivalent f g =
      ∃ (π : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
        (h : (Fin n → ZMod 2) → ZMod 2), IsAffineBoolean h ∧ ∀ x, g x = f (π x) + h x :=
  (rfl)

/-- Equivalence characterization of `IsEAEquivalent`. -/
@[simp, grind =]
lemma isEAEquivalent_iff {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} :
    IsEAEquivalent f g ↔
      ∃ (π : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
        (h : (Fin n → ZMod 2) → ZMod 2), IsAffineBoolean h ∧ ∀ x, g x = f (π x) + h x :=
  Iff.rfl

/-- `IsEAEquivalent` is reflexive. -/
lemma isEAEquivalent_refl {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : IsEAEquivalent f f :=
  ⟨AffineEquiv.refl (ZMod 2) _, fun _ ↦ 0,
    isAffineBoolean_iff_exists_dotProduct.mpr ⟨0, 0, fun _ ↦ by simp⟩,
    fun _ ↦ by simp⟩

/-- `IsEAEquivalent` is symmetric. -/
lemma isEAEquivalent_symm {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} (hfg : IsEAEquivalent f g) :
    IsEAEquivalent g f := by
  rcases hfg with ⟨π, h, hh, h_eq⟩
  refine ⟨π.symm, fun x ↦ h (π.symm x), isAffineBoolean_comp_affineMap hh π.symm.toAffineMap,
    fun x ↦ ?_⟩
  have hx := h_eq (π.symm x)
  rw [AffineEquiv.apply_symm_apply] at hx
  rw [hx, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `IsEAEquivalent` is transitive. -/
lemma isEAEquivalent_trans {n : ℕ} {f g k : (Fin n → ZMod 2) → ZMod 2}
    (hfg : IsEAEquivalent f g) (hgk : IsEAEquivalent g k) : IsEAEquivalent f k := by
  rcases hfg with ⟨π₁, h₁, hh₁, h₁_eq⟩
  rcases hgk with ⟨π₂, h₂, hh₂, h₂_eq⟩
  refine ⟨π₂.trans π₁, fun x ↦ h₁ (π₂ x) + h₂ x,
    isAffineBoolean_add (isAffineBoolean_comp_affineMap hh₁ π₂.toAffineMap) hh₂, fun x ↦ ?_⟩
  simp only [AffineEquiv.coe_trans, Function.comp_apply]
  rw [h₂_eq x, h₁_eq (π₂ x), add_assoc]

end AffineAndEA

/-! ### Sign Encoding, Walsh Transform, and Bent Functions -/

section WalshAndBent

/-- Sign encoding `(-1)^z ∈ {1, -1} ⊆ ℤ` for `z : ZMod 2`. -/
def zmodTwoSign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

/-- Definitional unfolding of `zmodTwoSign`. -/
lemma zmodTwoSign_def (z : ZMod 2) : zmodTwoSign z = if z = 0 then 1 else -1 :=
  (rfl)

/-- `zmodTwoSign 0 = 1`. -/
@[simp, grind =]
lemma zmodTwoSign_zero : zmodTwoSign 0 = 1 :=
  (rfl)

/-- `zmodTwoSign 1 = -1`. -/
@[simp, grind =]
lemma zmodTwoSign_one : zmodTwoSign 1 = -1 :=
  (rfl)

/-- `zmodTwoSign` turns addition in `ZMod 2` into multiplication in `ℤ`. -/
@[simp, grind =]
lemma zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `zmodTwoSign` equals `(-1 : ℤ) ^ z.val`. -/
lemma zmodTwoSign_eq_neg_one_pow (z : ZMod 2) : zmodTwoSign z = (-1 : ℤ) ^ z.val := by
  fin_cases z <;> rfl

/-- `zmodTwoSign` squares to `1`. -/
@[simp, grind =]
lemma zmodTwoSign_sq (z : ZMod 2) : (zmodTwoSign z) ^ 2 = 1 := by
  fin_cases z <;> rfl

/-- `zmodTwoSign` is `1` or `-1`. -/
lemma zmodTwoSign_eq_one_or_neg_one (z : ZMod 2) : zmodTwoSign z = 1 ∨ zmodTwoSign z = -1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `zmodTwoSign` is injective. -/
lemma zmodTwoSign_injective : Function.Injective zmodTwoSign := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · rfl

/-- Bridge from `zmodTwoSign` to `CommunicationComplexity.boolSign`. -/
lemma zmodTwoSign_boolEquivZMod2 (b : Bool) :
    (zmodTwoSign (BooleanFunction.boolEquivZMod2 b) : ℝ) = CommunicationComplexity.boolSign b := by
  cases b
  · rw [CommunicationComplexity.boolSign_false]
    simp
  · rw [CommunicationComplexity.boolSign_true]
    simp

/-- Unnormalized Walsh transform `W_f(y) = ∑_{x ∈ F_2^n} (-1)^{f(x) ⊕ ⟨x, y⟩}` of a Boolean
function `f : (Fin n → ZMod 2) → ZMod 2`. -/
def walshTransform {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmodTwoSign (f x + dotProduct x y)

/-- Definitional unfolding of `walshTransform`. -/
lemma walshTransform_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshTransform f y = ∑ x : Fin n → ZMod 2, zmodTwoSign (f x + dotProduct x y) :=
  (rfl)

/-- Row vector `[(-1)^{f(x)}]` of sign values of `f` in lexicographical order. -/
noncomputable def signVec {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Fin (2 ^ n) → ℤ :=
  fun i ↦ zmodTwoSign (f ((lexIdx n).symm i))

/-- Definitional unfolding of `signVec`. -/
lemma signVec_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    signVec f = fun i ↦ zmodTwoSign (f ((lexIdx n).symm i)) :=
  (rfl)

/-- Evaluating `signVec f` at `lexIdx n x`. -/
@[simp, grind =]
lemma signVec_lexIdx {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    signVec f (lexIdx n x) = zmodTwoSign (f x) := by
  simp [signVec]

/-- Row vector of Walsh spectrum values `[W_f(y)]` indexed lexicographically. -/
noncomputable def walshSpectrumVec {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Fin (2 ^ n) → ℤ :=
  fun j ↦ walshTransform f ((lexIdx n).symm j)

/-- Definitional unfolding of `walshSpectrumVec`. -/
lemma walshSpectrumVec_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    walshSpectrumVec f = fun j ↦ walshTransform f ((lexIdx n).symm j) :=
  (rfl)

/-- Evaluating `walshSpectrumVec f` at `lexIdx n y`. -/
@[simp, grind =]
lemma walshSpectrumVec_lexIdx {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshSpectrumVec f (lexIdx n y) = walshTransform f y := by
  simp [walshSpectrumVec]

/-- Conversion from `(Fin n → ZMod 2) → ZMod 2` to `(Fin n → Bool) → Bool`. -/
def toBoolFun {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : (Fin n → Bool) → Bool :=
  fun x ↦ BooleanFunction.boolEquivZMod2.symm (f (BooleanFunction.boolVecEquivZMod2 n x))

/-- Definitional unfolding of `toBoolFun`. -/
lemma toBoolFun_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    toBoolFun f =
      fun x ↦ BooleanFunction.boolEquivZMod2.symm (f (BooleanFunction.boolVecEquivZMod2 n x)) :=
  (rfl)

/-- Equivalence `( (Fin n → ZMod 2) → ZMod 2 ) ≃ ( (Fin n → Bool) → Bool )` induced by
`toBoolFun`. -/
def zmodFunEquivBoolFun (n : ℕ) :
    ((Fin n → ZMod 2) → ZMod 2) ≃ ((Fin n → Bool) → Bool) where
  toFun := toBoolFun
  invFun g u := BooleanFunction.boolEquivZMod2 (g ((BooleanFunction.boolVecEquivZMod2 n).symm u))
  left_inv f := by
    ext u
    rw [toBoolFun_def]
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  right_inv g := by
    ext x
    rw [toBoolFun_def]
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Bridge expressing `walshTransform f y` via `BooleanFunction.walshHadamardTransform`. -/
lemma walshTransform_eq_two_rpow_mul_walshHadamardTransform {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (walshTransform f y : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) / 2) *
        BooleanFunction.walshHadamardTransform (toBoolFun f)
          ((BooleanFunction.boolVecEquivZMod2 n).symm y) := by
  rw [BooleanFunction.walshHadamardTransform_def, ← mul_assoc,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
    show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul,
    walshTransform_def, Int.cast_sum,
    ← (BooleanFunction.boolVecEquivZMod2 n).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : CommunicationComplexity.boolSign (toBoolFun f x) =
      (zmodTwoSign (f (BooleanFunction.boolVecEquivZMod2 n x)) : ℝ) := by
    rw [toBoolFun_def, ← zmodTwoSign_boolEquivZMod2, Equiv.apply_symm_apply]
  have h2 : CommunicationComplexity.walshChar (BooleanFunction.boolSupport x)
        ((BooleanFunction.boolVecEquivZMod2 n).symm y) =
      (zmodTwoSign (dotProduct (BooleanFunction.boolVecEquivZMod2 n x) y) : ℝ) := by
    rw [BooleanFunction.walshChar_boolSupport_eq_prod]
    have hprod :
        (∏ i : Fin n, CommunicationComplexity.boolSign
            (x i && (BooleanFunction.boolVecEquivZMod2 n).symm y i)) =
          ∏ i : Fin n,
            (zmodTwoSign (BooleanFunction.boolVecEquivZMod2 n x i * y i) : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [BooleanFunction.boolVecEquivZMod2_apply, BooleanFunction.boolVecEquivZMod2_symm_apply]
      have hyz : y i = 0 ∨ y i = 1 := by
        generalize y i = z
        fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
      cases x i
      · rcases hyz with hy0 | hy1
        · rw [hy0, Bool.false_and, CommunicationComplexity.boolSign_false]
          simp
        · rw [hy1, Bool.false_and, CommunicationComplexity.boolSign_false]
          simp
      · rcases hyz with hy0 | hy1
        · rw [hy0, show ((0 : ZMod 2) == 1) = false by decide, Bool.true_and,
            CommunicationComplexity.boolSign_false]
          simp
        · rw [hy1, show ((1 : ZMod 2) == 1) = true by decide, Bool.true_and,
            CommunicationComplexity.boolSign_true]
          simp
    rw [hprod]
    clear hprod
    have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod 2),
        (∏ i ∈ s, (zmodTwoSign (g i) : ℝ)) = (zmodTwoSign (∑ i ∈ s, g i) : ℝ) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zmodTwoSign_add, Int.cast_mul, ih]
    exact hsum Finset.univ (fun i ↦ BooleanFunction.boolVecEquivZMod2 n x i * y i)
  rw [h1, h2, ← Int.cast_mul, ← zmodTwoSign_add]

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is *bent* if
`(walshTransform f y) ^ 2 = 2 ^ n` for all `y : Fin n → ZMod 2`. -/
def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ y : Fin n → ZMod 2, (walshTransform f y) ^ 2 = (2 : ℤ) ^ n

/-- Definitional unfolding of `IsBent`. -/
lemma isBent_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f = ∀ y : Fin n → ZMod 2, (walshTransform f y) ^ 2 = (2 : ℤ) ^ n :=
  (rfl)

/-- Logical characterization of `IsBent`. -/
@[simp, grind =]
lemma isBent_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBent f ↔ ∀ y : Fin n → ZMod 2, (walshTransform f y) ^ 2 = (2 : ℤ) ^ n :=
  Iff.rfl

/-- Real absolute-value characterization of `IsBent`: `|W_f(y)| = 2 ^ (n / 2)` for all `y`. -/
lemma isBent_iff_abs_real {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBent f ↔ ∀ y : Fin n → ZMod 2, |(walshTransform f y : ℝ)| = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  refine ⟨fun hf y ↦ ?_, fun hf y ↦ ?_⟩
  · have hy : ((walshTransform f y : ℝ)) ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact_mod_cast hf y
    rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)] at hy
    exact hy
  · have hy := congrArg (fun r : ℝ ↦ r ^ 2) (hf y)
    rw [sq_abs, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hy
    exact_mod_cast hy

private lemma even_of_sq_eq_two_pow {w : ℕ} {n : ℕ} (h : w ^ 2 = 2 ^ n) : Even n := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact Even.zero
    · exfalso
      have hodd : w ^ 2 = 2 := by simpa using h
      have h1 : w ≤ 1 ∨ 2 ≤ w := by omega
      rcases h1 with hw | hw
      · have : w ^ 2 ≤ 1 := by nlinarith
        omega
      · have : 4 ≤ w ^ 2 := by nlinarith
        omega
    · have h2dvd : 2 ∣ w ^ 2 := h ▸ dvd_pow_self 2 (by omega)
      have hwdvd : 2 ∣ w := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      rcases hwdvd with ⟨u, rfl⟩
      have hsub : 4 * u ^ 2 = 4 * 2 ^ k := by
        calc
          4 * u ^ 2 = (2 * u) ^ 2 := by ring
          _ = 2 ^ (k + 2) := h
          _ = 4 * 2 ^ k := by rw [pow_add]; ring
      have huk : u ^ 2 = 2 ^ k := by omega
      exact (ih k (by omega) huk).add even_two

/-- Bent functions in `n` variables exist only for even `n`. -/
theorem IsBent.even {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) : Even n := by
  have h0 := hf 0
  have hnat : (walshTransform f 0).natAbs ^ 2 = 2 ^ n := by
    have h1 : ((walshTransform f 0).natAbs : ℤ) ^ 2 = (2 : ℤ) ^ n := by
      rw [Int.natAbs_sq, h0]
    exact_mod_cast h1
  exact even_of_sq_eq_two_pow hnat

/-- For `n = 2 * m`, `f` is bent iff `|walshTransform f y| = 2 ^ m` for all `y`. -/
lemma isBent_two_mul_iff_abs_eq {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    IsBent f ↔ ∀ y : Fin (2 * m) → ZMod 2, |walshTransform f y| = (2 : ℤ) ^ m := by
  refine ⟨fun hf y ↦ ?_, fun hf y ↦ ?_⟩
  · have hy := hf y
    have hy' : (walshTransform f y) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
      rw [hy, ← pow_mul, mul_comm m 2]
    rw [sq_eq_sq_iff_abs_eq_abs] at hy'
    exact hy'.trans (abs_of_nonneg (by positivity))
  · rw [← sq_abs, hf y, ← pow_mul, mul_comm m 2]

/-- For `n = 2 * m`, `f` is bent iff every Walsh transform entry is `± 2 ^ m`. -/
lemma isBent_two_mul_iff_eq_pm {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    IsBent f ↔
      ∀ y : Fin (2 * m) → ZMod 2,
        walshTransform f y = (2 : ℤ) ^ m ∨ walshTransform f y = -((2 : ℤ) ^ m) := by
  rw [isBent_two_mul_iff_abs_eq]
  refine forall_congr' fun y ↦ ?_
  rw [abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m)]

/-- Equivalence between `IsBent f` and `BooleanFunction.IsBentFunction (toBoolFun f)`. -/
theorem isBent_iff_isBentFunction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f ↔ BooleanFunction.IsBentFunction (toBoolFun f) := by
  rw [isBent_iff_abs_real, BooleanFunction.isBentFunction_iff]
  constructor
  · intro hf ω
    have hy := hf (BooleanFunction.boolVecEquivZMod2 n ω)
    rw [walshTransform_eq_two_rpow_mul_walshHadamardTransform, Equiv.symm_apply_apply,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2))] at hy
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    nlinarith
  · intro hf y
    have hω := hf ((BooleanFunction.boolVecEquivZMod2 n).symm y)
    rw [walshTransform_eq_two_rpow_mul_walshHadamardTransform, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2)), hω, mul_one]

/-- The number `b_n` of bent Boolean functions in `n` variables. -/
noncomputable def bentCount (n : ℕ) : ℕ :=
  by classical exact #(Finset.univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 ↦ IsBent f)

/-- Definitional characterization of `bentCount n` via `Nat.card`. -/
lemma bentCount_eq_natCard (n : ℕ) :
    bentCount n = Nat.card {f : (Fin n → ZMod 2) → ZMod 2 // IsBent f} := by
  classical
  rw [bentCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For odd `n`, `bentCount n = 0`. -/
theorem bentCount_of_odd {n : ℕ} (hn : Odd n) : bentCount n = 0 := by
  classical
  rw [bentCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hf
  exact (Nat.not_even_iff_odd.mpr hn) hf.even

/-- Base case `n = 0`: both constant functions are bent, so `bentCount 0 = 2`. -/
theorem bentCount_zero : bentCount 0 = 2 := by
  classical
  have hall : (Finset.univ.filter fun f : (Fin 0 → ZMod 2) → ZMod 2 ↦ IsBent f) = Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro y
    rw [walshTransform_def, Fintype.sum_subsingleton _ y]
    simp [zmodTwoSign_sq]
  rw [bentCount, hall, Finset.card_univ, Fintype.card_fun, ZMod.card,
    show Fintype.card (Fin 0 → ZMod 2) = 1 by simp, pow_one]

end WalshAndBent

/-! ### Hadamard Matrix Properties (`Matrix.hadamardPowTwo`) -/

section HadamardProps

private lemma hadamardTwo_lex (a b : ZMod 2) :
    Matrix.hadamardTwo (finTwoEquiv.symm (a == 1)) (finTwoEquiv.symm (b == 1)) =
      zmodTwoSign (a * b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit character formula for `Matrix.hadamardPowTwo n` in lexicographical order:
`(H_n)_{lex(x), lex(y)} = (-1)^{⟨x, y⟩}`. -/
theorem hadamardPowTwo_lexIdx (n : ℕ) (x y : Fin n → ZMod 2) :
    Matrix.hadamardPowTwo n (lexIdx n x) (lexIdx n y) = zmodTwoSign (dotProduct x y) := by
  induction n with
  | zero =>
    simp [Matrix.hadamardPowTwo_zero, Matrix.hadamardOne_apply, dotProduct]
  | succ k ih =>
    rw [Matrix.hadamardPowTwo_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.sylvesterDouble_apply, lexIdx_succ_apply, lexIdx_succ_apply]
    have hcast : ∀ (h₁ h₂ : 2 * 2 ^ k = 2 ^ (k + 1))
        (u : Fin (2 * 2 ^ k)), (finCongr h₁).symm (finCongr h₂ u) = u :=
      fun _ _ _ ↦ Fin.ext (by simp)
    rw [hcast, hcast, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hadamardTwo_lex, ih (Fin.tail x) (Fin.tail y), ← zmodTwoSign_add]
    congr 1
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    rfl

/-- `Matrix.hadamardPowTwo n` is symmetric for every `n`. -/
theorem hadamardPowTwo_symm (n : ℕ) :
    (Matrix.hadamardPowTwo n)ᵀ = Matrix.hadamardPowTwo n := by
  ext i j
  rw [Matrix.transpose_apply]
  have hi : i = lexIdx n ((lexIdx n).symm i) := (Equiv.apply_symm_apply _ i).symm
  have hj : j = lexIdx n ((lexIdx n).symm j) := (Equiv.apply_symm_apply _ j).symm
  conv_lhs => rw [hi, hj]
  conv_rhs => rw [hi, hj]
  rw [hadamardPowTwo_lexIdx, hadamardPowTwo_lexIdx, dotProduct_comm]

/-- `H_n ^ 2 = 2^n • I` for `Matrix.hadamardPowTwo n`. -/
theorem hadamardPowTwo_mul_self (n : ℕ) :
    Matrix.hadamardPowTwo n * Matrix.hadamardPowTwo n =
      (2 ^ n : ℤ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) := by
  have hH := (Matrix.isHadamard_hadamardPowTwo n).mul_conjTranspose
  have hconj : (Matrix.hadamardPowTwo n)ᴴ = Matrix.hadamardPowTwo n := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hadamardPowTwo_symm]
  rw [hconj, Fintype.card_fin] at hH
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hH

/-- Matrix multiplication of `signVec f` by `Matrix.hadamardPowTwo n` yields
`walshSpectrumVec f`. -/
theorem signVec_vecMul_hadamardPowTwo {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix.vecMul (signVec f) (Matrix.hadamardPowTwo n) = walshSpectrumVec f := by
  ext j
  rw [Matrix.vecMul, dotProduct, walshSpectrumVec_def]
  dsimp only
  rw [walshTransform_def, ← (lexIdx n).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hj : j = lexIdx n ((lexIdx n).symm j) := (Equiv.apply_symm_apply _ j).symm
  conv_lhs => rw [hj]
  rw [signVec_lexIdx, hadamardPowTwo_lexIdx, ← zmodTwoSign_add]

/-- Inverse transform identity: `walshSpectrumVec f ᵥ* H_n = 2^n • signVec f`. -/
theorem walshSpectrumVec_vecMul_hadamardPowTwo {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix.vecMul (walshSpectrumVec f) (Matrix.hadamardPowTwo n) = (2 ^ n : ℤ) • signVec f := by
  rw [← signVec_vecMul_hadamardPowTwo, Matrix.vecMul_vecMul, hadamardPowTwo_mul_self,
    Matrix.vecMul_smul, Matrix.vecMul_one]

/-- Matrix-spectrum characterization of bentness for `n = 2 * m`. -/
theorem isBent_two_mul_iff_walshSpectrumVec {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    IsBent f ↔
      ∀ j : Fin (2 ^ (2 * m)),
        walshSpectrumVec f j = (2 : ℤ) ^ m ∨ walshSpectrumVec f j = -((2 : ℤ) ^ m) := by
  rw [isBent_two_mul_iff_eq_pm]
  refine ⟨fun h j ↦ h _, fun h y ↦ ?_⟩
  have hy := h (lexIdx (2 * m) y)
  rwa [walshSpectrumVec_lexIdx] at hy

end HadamardProps

/-! ### Bent Squares (Section 3) -/

section BentSquareDefs

/-- The `2^m × 2^m` `±1`-matrix `A_f` associated with a Boolean function `f` in `2 * m` variables,
obtained by reshaping `[(-1)^{f(x)}]` row-by-row in lexicographical order. -/
noncomputable def signMatrix {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ :=
  Matrix.of fun i j ↦
    zmodTwoSign (f ((halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j)))

/-- Definitional entry formula for `signMatrix`. -/
@[simp, grind =]
lemma signMatrix_apply {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) (i j : Fin (2 ^ m)) :
    signMatrix f i j =
      zmodTwoSign (f ((halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j))) :=
  (rfl)

/-- Row-by-row flattening identity: `signMatrix f i j` equals `signVec f` at `i * 2^m + j`. -/
lemma signMatrix_eq_signVec {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) (i j : Fin (2 ^ m)) :
    signMatrix f i j =
      signVec f (finCongr (by rw [← pow_add, ← two_mul] : 2 ^ m * 2 ^ m = 2 ^ (2 * m))
        (finProdFinEquiv (i, j))) := by
  let x := (halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j)
  have hx : lexIdx (2 * m) x =
      finCongr (by rw [← pow_add, ← two_mul] : 2 ^ m * 2 ^ m = 2 ^ (2 * m))
        (finProdFinEquiv (i, j)) := by
    rw [lexIdx_two_mul_eq]
    simp [x]
  rw [← hx, signVec_lexIdx, signMatrix_apply]

/-- The *bent square matrix* `B_f = A_f * H_m` corresponding to `f` in `2 * m` variables. -/
noncomputable def bentSquareMatrix {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ :=
  signMatrix f * Matrix.hadamardPowTwo m

/-- Definitional unfolding of `bentSquareMatrix`. -/
lemma bentSquareMatrix_def {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    bentSquareMatrix f = signMatrix f * Matrix.hadamardPowTwo m :=
  (rfl)

/-- A vector `v : Fin (2 ^ m) → ℤ` is a *Walsh spectrum* if `v = walshSpectrumVec g` for some
Boolean function `g : (Fin m → ZMod 2) → ZMod 2`. -/
def IsWalshSpectrum (m : ℕ) (v : Fin (2 ^ m) → ℤ) : Prop :=
  ∃ g : (Fin m → ZMod 2) → ZMod 2, v = walshSpectrumVec g

/-- Definitional unfolding of `IsWalshSpectrum`. -/
lemma isWalshSpectrum_def (m : ℕ) (v : Fin (2 ^ m) → ℤ) :
    IsWalshSpectrum m v = ∃ g : (Fin m → ZMod 2) → ZMod 2, v = walshSpectrumVec g :=
  (rfl)

/-- Logical characterization of `IsWalshSpectrum`. -/
@[simp, grind =]
lemma isWalshSpectrum_iff {m : ℕ} {v : Fin (2 ^ m) → ℤ} :
    IsWalshSpectrum m v ↔ ∃ g : (Fin m → ZMod 2) → ZMod 2, v = walshSpectrumVec g :=
  Iff.rfl

/-- A `2^m × 2^m` integer matrix `B` is a *bent square* if every row of `B` and every column of `B`
(viewed as a row of `Bᵀ`) is the Walsh spectrum of some Boolean function in `m` variables. -/
def IsBentSquare (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) : Prop :=
  (∀ i : Fin (2 ^ m), IsWalshSpectrum m (B i)) ∧
    (∀ j : Fin (2 ^ m), IsWalshSpectrum m (Bᵀ j))

/-- Definitional unfolding of `IsBentSquare`. -/
lemma isBentSquare_def (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    IsBentSquare m B =
      ((∀ i : Fin (2 ^ m), IsWalshSpectrum m (B i)) ∧
        (∀ j : Fin (2 ^ m), IsWalshSpectrum m (Bᵀ j))) :=
  (rfl)

/-- Logical characterization of `IsBentSquare`. -/
@[simp, grind =]
lemma isBentSquare_iff {m : ℕ} {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ} :
    IsBentSquare m B ↔
      (∀ i : Fin (2 ^ m), IsWalshSpectrum m (B i)) ∧
        (∀ j : Fin (2 ^ m), IsWalshSpectrum m (Bᵀ j)) :=
  Iff.rfl

/-- Number of `2^m × 2^m` bent squares. -/
noncomputable def bentSquareCount (m : ℕ) : ℕ :=
  Nat.card {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsBentSquare m B}

/-- Definitional unfolding of `bentSquareCount`. -/
lemma bentSquareCount_def (m : ℕ) :
    bentSquareCount m =
      Nat.card {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsBentSquare m B} :=
  (rfl)

end BentSquareDefs

end Papers.arxiv_2508_14605
