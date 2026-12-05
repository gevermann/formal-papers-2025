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

public import Papers.arxiv_2508_14605.Defs
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Finite.Perm

/-!
# Bent Squares, Agievich Bijection, and Type 1 Characterization

Formalizes the bent-square bijection and Type 1 classification from Section 3 of Jan Kristian
Haugland, "A lower bound on the number of bent squares" (`arXiv:2508.14605`):

- Row and column Walsh identities for `bentSquareMatrix f`: every row `i` is `walshSpectrumVec`
  of the `i`-th slice of `f`, and `(bentSquareMatrix f)ᵀ * H_m` carries the full Walsh transform
  values `walshTransform f`.
- Agievich's equivalence (`isBent_iff_isBentSquare`, `bentSquareEquiv`,
  `bentCount_two_mul_eq_bentSquareCount`): `f` is bent iff `bentSquareMatrix f` is a bent square,
  yielding `b_{2m} = bentSquareCount m`.
- Type 1 vectors (`IsTypeOneVector`, `isTypeOneVector_iff_exists_isAffineBoolean`): a vector is the
  Walsh spectrum of an affine Boolean function iff it has a single nonzero entry `± 2^m`.
- Exact Type 1 bent square count (`typeOneBentSquareEquiv`, `typeOneBentSquareCount_eq`,
  `pow_mul_factorial_le_bentCount`): `2^(2^m) * (2^m)! ≤ bentCount (2 * m)`.

## Main declarations

- `Papers.arxiv_2508_14605.bentSquareMatrix_row`,
  `Papers.arxiv_2508_14605.bentSquareMatrix_transpose_mul_hadamardPowTwo`: row and column
  Walsh-Hadamard transform formulas for `bentSquareMatrix f`.
- `Papers.arxiv_2508_14605.isBent_iff_isBentSquare`,
  `Papers.arxiv_2508_14605.bentSquareEquiv`,
  `Papers.arxiv_2508_14605.bentCount_two_mul_eq_bentSquareCount`: Agievich's bijection between
  bent functions in `2 * m` variables and `2^m × 2^m` bent squares.
- `Papers.arxiv_2508_14605.IsTypeOneVector`,
  `Papers.arxiv_2508_14605.isTypeOneVector_iff_exists_isAffineBoolean`: Type 1 characterization.
- `Papers.arxiv_2508_14605.IsTypeOneBentSquare`,
  `Papers.arxiv_2508_14605.typeOneBentSquareEquiv`,
  `Papers.arxiv_2508_14605.typeOneBentSquareCount_eq`,
  `Papers.arxiv_2508_14605.pow_mul_factorial_le_bentCount`: Type 1 bent square enumeration and
  `2^(2^m) * (2^m)! ≤ bentCount (2 * m)`.

## Source correspondence

- `bent_squares_3.tex`, Section 3 (`Bent squares`, L49-56, L59).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset
open scoped Matrix Nat

/-! ### Agievich's Bent-Square Equivalence -/

section AgievichBijection

private noncomputable def rowSlice {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (i : Fin (2 ^ m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun y ↦ f ((halfSplitEquiv m).symm ((lexIdx m).symm i, y))

private lemma signMatrix_row_eq_signVec {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (i : Fin (2 ^ m)) : signMatrix f i = signVec (rowSlice f i) := by
  ext j
  have hj : j = lexIdx m ((lexIdx m).symm j) := (Equiv.apply_symm_apply _ j).symm
  conv_rhs => rw [hj]
  rw [signVec_lexIdx, signMatrix_apply]
  rfl

/-- Every row `i` of `bentSquareMatrix f` is the Walsh spectrum of the `i`-th slice of `f`. -/
theorem bentSquareMatrix_row {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) (i : Fin (2 ^ m)) :
    (bentSquareMatrix f) i =
      walshSpectrumVec (fun y ↦ f ((halfSplitEquiv m).symm ((lexIdx m).symm i, y))) := by
  change (bentSquareMatrix f) i = walshSpectrumVec (rowSlice f i)
  rw [← signVec_vecMul_hadamardPowTwo, ← signMatrix_row_eq_signVec]
  ext j
  rw [bentSquareMatrix_def, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Multiplying `bentSquareMatrix f` on the right by `H_m` recovers `2^m • signMatrix f`. -/
theorem bentSquareMatrix_mul_hadamardPowTwo {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    bentSquareMatrix f * Matrix.hadamardPowTwo m = (2 ^ m : ℤ) • signMatrix f := by
  rw [bentSquareMatrix_def, Matrix.mul_assoc, hadamardPowTwo_mul_self, Matrix.mul_smul,
    Matrix.mul_one]

/-- Entry `(j, i)` of `(bentSquareMatrix f)ᵀ * H_m` equals `walshTransform f (y_i, y_j)`. -/
theorem bentSquareMatrix_transpose_mul_hadamardPowTwo {m : ℕ}
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) (i j : Fin (2 ^ m)) :
    ((bentSquareMatrix f)ᵀ * Matrix.hadamardPowTwo m) j i =
      walshTransform f ((halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j)) := by
  have hmul : ((bentSquareMatrix f)ᵀ * Matrix.hadamardPowTwo m) j i =
      ∑ b : Fin (2 ^ m), ∑ a : Fin (2 ^ m),
        signMatrix f b a * (Matrix.hadamardPowTwo m a j * Matrix.hadamardPowTwo m b i) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.transpose_apply, bentSquareMatrix_def, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
  rw [hmul]
  have hterm : ∀ b a : Fin (2 ^ m),
      signMatrix f b a * (Matrix.hadamardPowTwo m a j * Matrix.hadamardPowTwo m b i) =
        zmodTwoSign (f ((halfSplitEquiv m).symm ((lexIdx m).symm b, (lexIdx m).symm a)) +
          dotProduct ((halfSplitEquiv m).symm ((lexIdx m).symm b, (lexIdx m).symm a))
            ((halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j))) := by
    intro b a
    have ha : a = lexIdx m ((lexIdx m).symm a) := (Equiv.apply_symm_apply _ a).symm
    have hb : b = lexIdx m ((lexIdx m).symm b) := (Equiv.apply_symm_apply _ b).symm
    have hi : i = lexIdx m ((lexIdx m).symm i) := (Equiv.apply_symm_apply _ i).symm
    have hj : j = lexIdx m ((lexIdx m).symm j) := (Equiv.apply_symm_apply _ j).symm
    rw [signMatrix_apply]
    conv_lhs =>
      rw [ha, hj, hadamardPowTwo_lexIdx, hb, hi, hadamardPowTwo_lexIdx]
    rw [← zmodTwoSign_add, ← zmodTwoSign_add]
    congr 1
    simp only [dotProduct_halfSplitEquiv, Equiv.apply_symm_apply]
    ring
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type' (f := fun b a ↦ zmodTwoSign _)]
  let e : (Fin (2 * m) → ZMod 2) ≃ Fin (2 ^ m) × Fin (2 ^ m) :=
    (halfSplitEquiv m).trans (Equiv.prodCongr (lexIdx m) (lexIdx m))
  rw [← Equiv.sum_comp e, walshTransform_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp [e]
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply,
    Prod.mk.eta]

private lemma isWalshSpectrum_of_vecMul_hadamard_eq_pm {m : ℕ} (w : Fin (2 ^ m) → ℤ)
    (hw : ∀ i : Fin (2 ^ m),
      (w ᵥ* Matrix.hadamardPowTwo m) i = (2 : ℤ) ^ m ∨
        (w ᵥ* Matrix.hadamardPowTwo m) i = -((2 : ℤ) ^ m)) :
    IsWalshSpectrum m w := by
  let g : (Fin m → ZMod 2) → ZMod 2 := fun x ↦
    if (w ᵥ* Matrix.hadamardPowTwo m) (lexIdx m x) = (2 : ℤ) ^ m then 0 else 1
  refine isWalshSpectrum_iff.mpr ⟨g, ?_⟩
  have hmul : w ᵥ* Matrix.hadamardPowTwo m = (2 ^ m : ℤ) • signVec g := by
    ext i
    have hi : i = lexIdx m ((lexIdx m).symm i) := (Equiv.apply_symm_apply _ i).symm
    rw [Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [hi]
    rw [signVec_lexIdx]
    dsimp [g]
    rw [← hi]
    rcases hw i with hpos | hneg
    · simp [hpos]
    · have hne : -((2 : ℤ) ^ m) ≠ (2 : ℤ) ^ m := by
        have h2 : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
        omega
      rw [hneg]
      simp [hne]
  have h2 : Matrix.vecMul (w ᵥ* Matrix.hadamardPowTwo m) (Matrix.hadamardPowTwo m) =
      Matrix.vecMul ((2 ^ m : ℤ) • signVec g) (Matrix.hadamardPowTwo m) :=
    congrArg (fun u ↦ Matrix.vecMul u (Matrix.hadamardPowTwo m)) hmul
  rw [Matrix.vecMul_vecMul, hadamardPowTwo_mul_self, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.smul_vecMul, signVec_vecMul_hadamardPowTwo] at h2
  exact smul_right_injective (Fin (2 ^ m) → ℤ) (pow_ne_zero m (by norm_num : (2 : ℤ) ≠ 0)) h2

/-- A Boolean function `f` in `2 * m` variables is bent iff `bentSquareMatrix f` is a bent
square. -/
theorem isBent_iff_isBentSquare {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    IsBent f ↔ IsBentSquare m (bentSquareMatrix f) := by
  rw [isBent_two_mul_iff_eq_pm, isBentSquare_iff]
  constructor
  · intro hf
    refine ⟨fun i ↦ isWalshSpectrum_iff.mpr ⟨_, bentSquareMatrix_row f i⟩, fun j ↦ ?_⟩
    refine isWalshSpectrum_of_vecMul_hadamard_eq_pm ((bentSquareMatrix f)ᵀ j) fun i ↦ ?_
    have hrow : ((bentSquareMatrix f)ᵀ j ᵥ* Matrix.hadamardPowTwo m) i =
        ((bentSquareMatrix f)ᵀ * Matrix.hadamardPowTwo m) j i := by
      rw [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hrow, bentSquareMatrix_transpose_mul_hadamardPowTwo]
    exact hf _
  · rintro ⟨_, hcols⟩ y
    let i := lexIdx m (halfSplitEquiv m y).1
    let j := lexIdx m (halfSplitEquiv m y).2
    have hy : y = (halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j) := by
      dsimp [i, j]
      simp
    rw [hy, ← bentSquareMatrix_transpose_mul_hadamardPowTwo]
    obtain ⟨c, hc⟩ := isWalshSpectrum_iff.mp (hcols j)
    have hentry : ((bentSquareMatrix f)ᵀ * Matrix.hadamardPowTwo m) j i =
        (walshSpectrumVec c ᵥ* Matrix.hadamardPowTwo m) i := by
      rw [← hc, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hentry, walshSpectrumVec_vecMul_hadamardPowTwo, Pi.smul_apply, smul_eq_mul, signVec_def]
    dsimp only
    rcases zmodTwoSign_eq_one_or_neg_one (c ((lexIdx m).symm i)) with h1 | hm1
    · left; rw [h1, mul_one]
    · right; rw [hm1]; ring

/-- `bentSquareMatrix` is injective. -/
theorem bentSquareMatrix_injective (m : ℕ) :
    Function.Injective (@bentSquareMatrix m) := by
  intro f₁ f₂ hEq
  have hmul : bentSquareMatrix f₁ * Matrix.hadamardPowTwo m =
      bentSquareMatrix f₂ * Matrix.hadamardPowTwo m :=
    congrArg (· * Matrix.hadamardPowTwo m) hEq
  rw [bentSquareMatrix_mul_hadamardPowTwo, bentSquareMatrix_mul_hadamardPowTwo] at hmul
  have hsig : signMatrix f₁ = signMatrix f₂ :=
    smul_right_injective (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
      (pow_ne_zero m (by norm_num : (2 : ℤ) ≠ 0)) hmul
  ext x
  let i := lexIdx m (halfSplitEquiv m x).1
  let j := lexIdx m (halfSplitEquiv m x).2
  have hx : x = (halfSplitEquiv m).symm ((lexIdx m).symm i, (lexIdx m).symm j) := by
    dsimp [i, j]; simp
  have hval := congrArg (fun M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ ↦ M i j) hsig
  rw [signMatrix_apply, signMatrix_apply, ← hx] at hval
  exact zmodTwoSign_injective hval

/-- Inverse map reconstructing a Boolean function `Fin (2 * m) → ZMod 2` from a bent square
`B`. -/
noncomputable def bentSquareInverse (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    (Fin (2 * m) → ZMod 2) → ZMod 2 :=
  fun x ↦
    if (B * Matrix.hadamardPowTwo m) (lexIdx m (halfSplitEquiv m x).1)
        (lexIdx m (halfSplitEquiv m x).2) = (2 : ℤ) ^ m then 0 else 1

/-- Definitional unfolding of `bentSquareInverse`. -/
lemma bentSquareInverse_def (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
    (x : Fin (2 * m) → ZMod 2) :
    bentSquareInverse m B x =
      if (B * Matrix.hadamardPowTwo m) (lexIdx m (halfSplitEquiv m x).1)
          (lexIdx m (halfSplitEquiv m x).2) = (2 : ℤ) ^ m then 0 else 1 :=
  (rfl)

/-- Every `B` satisfying `IsBentSquare m B` equals `bentSquareMatrix (bentSquareInverse m B)`. -/
theorem bentSquareMatrix_bentSquareInverse {m : ℕ}
    {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ} (hB : IsBentSquare m B) :
    bentSquareMatrix (bentSquareInverse m B) = B := by
  have hsign : (2 ^ m : ℤ) • signMatrix (bentSquareInverse m B) = B * Matrix.hadamardPowTwo m := by
    ext i j
    obtain ⟨r, hr⟩ := isWalshSpectrum_iff.mp ((isBentSquare_iff.mp hB).1 i)
    have hmul : (B * Matrix.hadamardPowTwo m) i j = (2 ^ m : ℤ) * signVec r j := by
      have hi : (B * Matrix.hadamardPowTwo m) i j = ((B i) ᵥ* Matrix.hadamardPowTwo m) j := by
        rw [Matrix.mul_apply, Matrix.vecMul, dotProduct]
      rw [hi, hr, walshSpectrumVec_vecMul_hadamardPowTwo, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.smul_apply, smul_eq_mul, signMatrix_apply, bentSquareInverse_def]
    simp only [Equiv.apply_symm_apply]
    rw [signVec_def] at hmul
    dsimp only at hmul
    rcases zmodTwoSign_eq_one_or_neg_one (r ((lexIdx m).symm j)) with h1 | hm1
    · have hpos : (B * Matrix.hadamardPowTwo m) i j = (2 : ℤ) ^ m := by
        rw [hmul, h1, mul_one]
      simp [hpos]
    · have hneg : (B * Matrix.hadamardPowTwo m) i j = -((2 : ℤ) ^ m) := by
        rw [hmul, hm1]; ring
      have hne : -((2 : ℤ) ^ m) ≠ (2 : ℤ) ^ m := by
        have h2 : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
        omega
      rw [hneg]
      simp [hne]
  have h2 : (2 ^ m : ℤ) • bentSquareMatrix (bentSquareInverse m B) = (2 ^ m : ℤ) • B := by
    calc
      (2 ^ m : ℤ) • bentSquareMatrix (bentSquareInverse m B)
          = ((2 ^ m : ℤ) • signMatrix (bentSquareInverse m B)) * Matrix.hadamardPowTwo m := by
            rw [bentSquareMatrix_def, Matrix.smul_mul]
      _ = (B * Matrix.hadamardPowTwo m) * Matrix.hadamardPowTwo m := by rw [hsign]
      _ = B * (Matrix.hadamardPowTwo m * Matrix.hadamardPowTwo m) := Matrix.mul_assoc _ _ _
      _ = (2 ^ m : ℤ) • B := by
            rw [hadamardPowTwo_mul_self, Matrix.mul_smul, Matrix.mul_one]
  exact smul_right_injective (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
    (pow_ne_zero m (by norm_num : (2 : ℤ) ≠ 0)) h2

/-- Agievich's bijection between bent Boolean functions in `2 * m` variables and `2^m × 2^m`
bent squares. -/
noncomputable def bentSquareEquiv (m : ℕ) :
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2 // IsBent f} ≃
      {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsBentSquare m B} where
  toFun f := ⟨bentSquareMatrix f.1, (isBent_iff_isBentSquare f.1).mp f.2⟩
  invFun B :=
    ⟨bentSquareInverse m B.1, by
      rw [isBent_iff_isBentSquare, bentSquareMatrix_bentSquareInverse B.2]
      exact B.2⟩
  left_inv f := by
    apply Subtype.ext
    apply bentSquareMatrix_injective m
    exact bentSquareMatrix_bentSquareInverse ((isBent_iff_isBentSquare f.1).mp f.2)
  right_inv B := by
    apply Subtype.ext
    exact bentSquareMatrix_bentSquareInverse B.2

/-- Number of bent functions in `2 * m` variables equals the number of `2^m × 2^m` bent
squares. -/
theorem bentCount_two_mul_eq_bentSquareCount (m : ℕ) :
    bentCount (2 * m) = bentSquareCount m := by
  rw [bentCount_eq_natCard, bentSquareCount_def]
  exact Nat.card_congr (bentSquareEquiv m)

end AgievichBijection

/-! ### Type 1 Vectors and Enumeration -/

section TypeOne

/-- A vector `v : Fin (2 ^ m) → ℤ` is of *Type 1* if it has a single nonzero entry `± 2^m`. -/
def IsTypeOneVector (m : ℕ) (v : Fin (2 ^ m) → ℤ) : Prop :=
  ∃ (j₀ : Fin (2 ^ m)) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧ ∀ j : Fin (2 ^ m), v j = if j = j₀ then ε * (2 : ℤ) ^ m else 0

/-- Definitional unfolding of `IsTypeOneVector`. -/
lemma isTypeOneVector_def (m : ℕ) (v : Fin (2 ^ m) → ℤ) :
    IsTypeOneVector m v =
      ∃ (j₀ : Fin (2 ^ m)) (ε : ℤ),
        (ε = 1 ∨ ε = -1) ∧ ∀ j : Fin (2 ^ m), v j = if j = j₀ then ε * (2 : ℤ) ^ m else 0 :=
  (rfl)

/-- Logical characterization of `IsTypeOneVector`. -/
@[simp, grind =]
lemma isTypeOneVector_iff {m : ℕ} {v : Fin (2 ^ m) → ℤ} :
    IsTypeOneVector m v ↔
      ∃ (j₀ : Fin (2 ^ m)) (ε : ℤ),
        (ε = 1 ∨ ε = -1) ∧ ∀ j : Fin (2 ^ m), v j = if j = j₀ then ε * (2 : ℤ) ^ m else 0 :=
  Iff.rfl

private lemma walshTransform_affine {m : ℕ} (a : Fin m → ZMod 2) (c : ZMod 2)
    (y : Fin m → ZMod 2) :
    walshTransform (fun x ↦ dotProduct a x + c) y =
      if y = a then zmodTwoSign c * (2 : ℤ) ^ m else 0 := by
  classical
  have hsum_eq : walshTransform (fun x ↦ dotProduct a x + c) y =
      zmodTwoSign c * ∑ x : Fin m → ZMod 2, zmodTwoSign (dotProduct x (a + y)) := by
    rw [walshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← zmodTwoSign_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm a x]
    ring
  rw [hsum_eq]
  split_ifs with hya
  · subst hya
    have hzero : (∑ x : Fin m → ZMod 2, zmodTwoSign (dotProduct x (y + y))) = (2 : ℤ) ^ m := by
      have hyy : y + y = 0 := by
        ext k
        simp [CharTwo.add_self_eq_zero]
      simp [hyy]
    rw [hzero]
  · have hex : ∃ k : Fin m, (a + y) k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hya
      ext k
      have hk := hall k
      simp only [Pi.add_apply] at hk
      have hsub := congrArg (· + y k) hk
      simpa [add_assoc, CharTwo.add_self_eq_zero] using hsub.symm
    obtain ⟨k, hk⟩ := hex
    have hk1 : (a + y) k = 1 := by
      generalize (a + y) k = z at hk ⊢
      fin_cases z <;> [exact absurd rfl hk; rfl]
    let τ : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      { toFun := fun x ↦ x + Pi.single k 1
        invFun := fun x ↦ x + Pi.single k 1
        left_inv := fun x ↦ by
          ext i
          simp only [Pi.add_apply]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        right_inv := fun x ↦ by
          ext i
          simp only [Pi.add_apply]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] }
    have hneg : ∀ x : Fin m → ZMod 2,
        zmodTwoSign (dotProduct (τ x) (a + y)) = - zmodTwoSign (dotProduct x (a + y)) := by
      intro x
      have hdot : dotProduct (τ x) (a + y) = dotProduct x (a + y) + 1 := by
        dsimp [τ]
        rw [add_dotProduct, single_dotProduct, one_mul, hk1]
      rw [hdot, zmodTwoSign_add, zmodTwoSign_one, mul_neg_one]
    let S := ∑ x : Fin m → ZMod 2, zmodTwoSign (dotProduct x (a + y))
    have hS : S = -S := by
      calc
        S = ∑ x : Fin m → ZMod 2, zmodTwoSign (dotProduct (τ x) (a + y)) :=
            (Equiv.sum_comp τ _).symm
        _ = ∑ x : Fin m → ZMod 2, - zmodTwoSign (dotProduct x (a + y)) :=
            Finset.sum_congr rfl fun x _ ↦ hneg x
        _ = -S := by
            rw [Finset.sum_neg_distrib]
    have hS0 : S = 0 := by omega
    change zmodTwoSign c * S = 0
    rw [hS0, mul_zero]

/-- **Type 1 characterization**: a vector `v : Fin (2 ^ m) → ℤ` has Type 1 (a single nonzero
entry `± 2^m`) if and only if it is the Walsh spectrum of an affine Boolean function in `m`
variables. -/
theorem isTypeOneVector_iff_exists_isAffineBoolean {m : ℕ} {v : Fin (2 ^ m) → ℤ} :
    IsTypeOneVector m v ↔
      ∃ g : (Fin m → ZMod 2) → ZMod 2, IsAffineBoolean g ∧ v = walshSpectrumVec g := by
  constructor
  · rintro ⟨j₀, ε, hε, hv⟩
    let a := (lexIdx m).symm j₀
    let c : ZMod 2 := if ε = 1 then 0 else 1
    refine ⟨fun x ↦ dotProduct a x + c, ?_, ?_⟩
    · exact isAffineBoolean_iff_exists_dotProduct.mpr ⟨a, c, fun _ ↦ rfl⟩
    · ext j
      have hj : j = lexIdx m ((lexIdx m).symm j) := (Equiv.apply_symm_apply _ j).symm
      rw [hv j]
      conv_rhs => rw [hj]
      rw [walshSpectrumVec_lexIdx, walshTransform_affine]
      have hif : ((lexIdx m).symm j = a) ↔ (j = j₀) := by
        simp [a]
      rw [ite_congr (propext hif) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      have hc : zmodTwoSign c = ε := by
        rcases hε with rfl | rfl <;> simp [c]
      rw [hc]
  · rintro ⟨g, hg, rfl⟩
    rw [isAffineBoolean_iff_exists_dotProduct] at hg
    rcases hg with ⟨a, c, hg⟩
    have hfun : g = fun x ↦ dotProduct a x + c := funext hg
    subst hfun
    refine ⟨lexIdx m a, zmodTwoSign c, zmodTwoSign_eq_one_or_neg_one c, fun j ↦ ?_⟩
    have hj : j = lexIdx m ((lexIdx m).symm j) := (Equiv.apply_symm_apply _ j).symm
    conv_lhs => rw [hj]
    rw [walshSpectrumVec_lexIdx, walshTransform_affine]
    have hif : ((lexIdx m).symm j = a) ↔ (j = lexIdx m a) :=
      (lexIdx m).symm_apply_eq
    rw [ite_congr (propext hif) (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- A `2^m × 2^m` integer matrix `B` is a *Type 1 bent square* if it is a bent square whose
rows and transposed columns are all Type 1 vectors. -/
def IsTypeOneBentSquare (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) : Prop :=
  IsBentSquare m B ∧ (∀ i : Fin (2 ^ m), IsTypeOneVector m (B i)) ∧
    (∀ j : Fin (2 ^ m), IsTypeOneVector m (Bᵀ j))

/-- Definitional unfolding of `IsTypeOneBentSquare`. -/
lemma isTypeOneBentSquare_def (m : ℕ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    IsTypeOneBentSquare m B =
      (IsBentSquare m B ∧ (∀ i : Fin (2 ^ m), IsTypeOneVector m (B i)) ∧
        (∀ j : Fin (2 ^ m), IsTypeOneVector m (Bᵀ j))) :=
  (rfl)

/-- Logical characterization of `IsTypeOneBentSquare`. -/
@[simp, grind =]
lemma isTypeOneBentSquare_iff {m : ℕ} {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ} :
    IsTypeOneBentSquare m B ↔
      IsBentSquare m B ∧ (∀ i : Fin (2 ^ m), IsTypeOneVector m (B i)) ∧
        (∀ j : Fin (2 ^ m), IsTypeOneVector m (Bᵀ j)) :=
  Iff.rfl

private lemma isTypeOneVector_unique_pos {m : ℕ} {v : Fin (2 ^ m) → ℤ}
    (hv : IsTypeOneVector m v) :
    ∃! j₀ : Fin (2 ^ m), v j₀ ≠ 0 := by
  rcases hv with ⟨j₀, ε, hε, hval⟩
  refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [hval j₀]
    simp only [↓reduceIte]
    have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rcases hε with rfl | rfl <;> simp [h2]
  · dsimp only at hj
    rw [hval j] at hj
    by_contra hne
    simp [hne] at hj

private noncomputable def uniqueNonzeroIdx {m : ℕ} {v : Fin (2 ^ m) → ℤ}
    (hv : IsTypeOneVector m v) : Fin (2 ^ m) :=
  (isTypeOneVector_unique_pos hv).choose

private lemma uniqueNonzeroIdx_spec {m : ℕ} {v : Fin (2 ^ m) → ℤ}
    (hv : IsTypeOneVector m v) :
    v (uniqueNonzeroIdx hv) ≠ 0 ∧ ∀ j, v j ≠ 0 → j = uniqueNonzeroIdx hv :=
  (isTypeOneVector_unique_pos hv).choose_spec

private lemma uniqueNonzeroIdx_eq {m : ℕ} {v : Fin (2 ^ m) → ℤ}
    (hv : IsTypeOneVector m v) {j₀ : Fin (2 ^ m)} (hj₀ : v j₀ ≠ 0) :
    uniqueNonzeroIdx hv = j₀ :=
  ((uniqueNonzeroIdx_spec hv).2 j₀ hj₀).symm

private noncomputable def typeOnePerm {m : ℕ} (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
    (hrows : ∀ i : Fin (2 ^ m), IsTypeOneVector m (B i))
    (hcols : ∀ j : Fin (2 ^ m), IsTypeOneVector m (Bᵀ j)) :
    Equiv.Perm (Fin (2 ^ m)) where
  toFun i := uniqueNonzeroIdx (hrows i)
  invFun j := uniqueNonzeroIdx (hcols j)
  left_inv i := by
    have hne : (Bᵀ (uniqueNonzeroIdx (hrows i))) i ≠ 0 := by
      rw [Matrix.transpose_apply]
      exact (uniqueNonzeroIdx_spec (hrows i)).1
    exact uniqueNonzeroIdx_eq (hcols _) hne
  right_inv j := by
    have hne : B (uniqueNonzeroIdx (hcols j)) j ≠ 0 := by
      have ht := (uniqueNonzeroIdx_spec (hcols j)).1
      rwa [Matrix.transpose_apply] at ht
    exact uniqueNonzeroIdx_eq (hrows _) hne

private lemma typeOnePerm_apply_eq {m : ℕ} (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
    (hrows : ∀ i : Fin (2 ^ m), IsTypeOneVector m (B i))
    (hcols : ∀ j : Fin (2 ^ m), IsTypeOneVector m (Bᵀ j))
    (i j₀ : Fin (2 ^ m)) (hne : B i j₀ ≠ 0) :
    typeOnePerm B hrows hcols i = j₀ :=
  uniqueNonzeroIdx_eq (hrows i) hne

/-- Explicit bijection between `(Equiv.Perm (Fin (2 ^ m)) × (Fin (2 ^ m) → Bool))` and Type 1
bent squares of order `2 ^ m`. -/
noncomputable def typeOneBentSquareEquiv (m : ℕ) :
    (Equiv.Perm (Fin (2 ^ m)) × (Fin (2 ^ m) → Bool)) ≃
      {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsTypeOneBentSquare m B} where
  toFun p :=
    ⟨Matrix.of fun i j ↦ if j = p.1 i then (if p.2 i then (1 : ℤ) else -1) * (2 : ℤ) ^ m else 0,
      by
        have hrows : ∀ i : Fin (2 ^ m), IsTypeOneVector m
            ((Matrix.of fun i j ↦
              if j = p.1 i then (if p.2 i then (1 : ℤ) else -1) * (2 : ℤ) ^ m else 0) i) :=
          fun i ↦ ⟨p.1 i, if p.2 i then 1 else -1,
            by cases p.2 i <;> [exact Or.inr rfl; exact Or.inl rfl], fun j ↦ rfl⟩
        have hcols : ∀ j : Fin (2 ^ m), IsTypeOneVector m
            ((Matrix.of fun i j ↦
              if j = p.1 i then (if p.2 i then (1 : ℤ) else -1) * (2 : ℤ) ^ m else 0)ᵀ j) := by
          intro j
          refine ⟨p.1.symm j, if p.2 (p.1.symm j) then 1 else -1,
            by cases p.2 (p.1.symm j) <;> [exact Or.inr rfl; exact Or.inl rfl], fun i ↦ ?_⟩
          rw [Matrix.transpose_apply, Matrix.of_apply]
          by_cases h : p.1 i = j
          · have hi : i = p.1.symm j := p.1.eq_symm_apply.mpr h
            subst hi
            simp [Equiv.apply_symm_apply]
          · have hi : i ≠ p.1.symm j := fun hi' ↦ h (p.1.eq_symm_apply.mp hi')
            have h' : j ≠ p.1 i := Ne.symm h
            simp only [h', hi, ↓reduceIte]
        refine isTypeOneBentSquare_iff.mpr ⟨isBentSquare_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
          hrows, hcols⟩
        · exact isWalshSpectrum_iff.mpr
            ((isTypeOneVector_iff_exists_isAffineBoolean.mp (hrows i)).imp fun g hg ↦ hg.2)
        · exact isWalshSpectrum_iff.mpr
            ((isTypeOneVector_iff_exists_isAffineBoolean.mp (hcols j)).imp fun g hg ↦ hg.2)⟩
  invFun B :=
    let hB := isTypeOneBentSquare_iff.mp B.2
    let σ := typeOnePerm B.1 hB.2.1 hB.2.2
    (σ, fun i ↦ decide (B.1 i (σ i) = (2 : ℤ) ^ m))
  left_inv p := by
    rcases p with ⟨σ, s⟩
    have hperm : ∀ i h1 h2,
        typeOnePerm (Matrix.of fun i j ↦
          if j = σ i then (if s i then (1 : ℤ) else -1) * (2 : ℤ) ^ m else 0)
          h1 h2 i = σ i := fun i h1 h2 ↦ by
      refine typeOnePerm_apply_eq _ h1 h2 i (σ i) ?_
      simp only [Matrix.of_apply, ↓reduceIte]
      have h2' : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      cases s i <;> simp [h2']
    apply Prod.ext
    · apply Equiv.ext
      intro i
      dsimp only
      exact hperm i _ _
    · ext i
      dsimp only
      rw [hperm i]
      simp only [Matrix.of_apply, ↓reduceIte]
      have h2 : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
      by_cases hsi : s i = true
      · simp [hsi]
      · have hsif : s i = false := Bool.eq_false_iff.mpr hsi
        simp [hsif, show -((2 : ℤ) ^ m) ≠ (2 : ℤ) ^ m by omega]
  right_inv B := by
    apply Subtype.ext
    ext i j
    dsimp only
    rw [Matrix.of_apply]
    have hB := isTypeOneBentSquare_iff.mp B.2
    rcases hB.2.1 i with ⟨j₀, ε, hε, hv⟩
    have hj₀_ne : B.1 i j₀ ≠ 0 := by
      rw [hv j₀]
      simp only [↓reduceIte]
      have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      rcases hε with rfl | rfl <;> simp [h2]
    have hperm : ∀ h1 h2, typeOnePerm B.1 h1 h2 i = j₀ :=
      fun h1 h2 ↦ typeOnePerm_apply_eq B.1 h1 h2 i j₀ hj₀_ne
    change (if j = typeOnePerm B.1 _ _ i
        then (if decide (B.1 i (typeOnePerm B.1 _ _ i) = (2 : ℤ) ^ m) = true
          then (1 : ℤ) else -1) * (2 : ℤ) ^ m
        else 0) = B.1 i j
    rw [hperm, hv j]
    split_ifs with hjj₀ hb
    · have hval : B.1 i j₀ = (2 : ℤ) ^ m := of_decide_eq_true hb
      rw [hv j₀] at hval
      simp only [↓reduceIte] at hval
      have h2 : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
      rcases hε with rfl | rfl
      · ring
      · exfalso
        have : -((2 : ℤ) ^ m) ≠ (2 : ℤ) ^ m := by omega
        exact this (by linarith)
    · have hne : B.1 i j₀ ≠ (2 : ℤ) ^ m := by simpa using hb
      rw [hv j₀] at hne
      simp only [↓reduceIte] at hne
      rcases hε with rfl | rfl
      · exact absurd (one_mul _) hne
      · ring
    · rfl

/-- The exact number of Type 1 bent squares of order `2^m` is `2^(2^m) * (2^m)!`. -/
theorem typeOneBentSquareCount_eq (m : ℕ) :
    Nat.card {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsTypeOneBentSquare m B} =
      2 ^ (2 ^ m) * (2 ^ m)! := by
  rw [← Nat.card_congr (typeOneBentSquareEquiv m)]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- Counting Type 1 bent squares yields the lower bound `2^(2^m) * (2^m)! ≤ bentCount (2 * m)`. -/
theorem pow_mul_factorial_le_bentCount (m : ℕ) :
    2 ^ (2 ^ m) * (2 ^ m)! ≤ bentCount (2 * m) := by
  classical
  rw [bentCount_eq_natCard, Nat.card_eq_fintype_card, ← typeOneBentSquareCount_eq m,
    ← Nat.card_congr (typeOneBentSquareEquiv m), Nat.card_eq_fintype_card]
  let g : Equiv.Perm (Fin (2 ^ m)) × (Fin (2 ^ m) → Bool) →
      {f : (Fin (2 * m) → ZMod 2) → ZMod 2 // IsBent f} :=
    fun p ↦ (bentSquareEquiv m).symm
      ⟨(typeOneBentSquareEquiv m p).1,
        (isTypeOneBentSquare_iff.mp (typeOneBentSquareEquiv m p).2).1⟩
  have hg : Function.Injective g := by
    intro p₁ p₂ hEq
    have hsub := (bentSquareEquiv m).symm.injective hEq
    have hval : (typeOneBentSquareEquiv m p₁).1 = (typeOneBentSquareEquiv m p₂).1 :=
      congrArg (fun x : {B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ // IsBentSquare m B} ↦ x.1) hsub
    exact (typeOneBentSquareEquiv m).injective (Subtype.ext hval)
  exact Fintype.card_le_of_injective g hg

end TypeOne

end Papers.arxiv_2508_14605
