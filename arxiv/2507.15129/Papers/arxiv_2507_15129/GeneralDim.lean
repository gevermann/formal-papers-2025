module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15129.LogLowerBound
public import Papers.arxiv_2507_15129.Triangularization
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Dimension Split Two-Eigenvalue Polynomials, Hermite Bounds, and Stabilizers

This module formalizes Sections 6 and 9, Appendix B, and the asymptotic premise of Section 6.4 and
Appendix C of Igor Rivin, *Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely
Split Character Polynomial: Preliminary Upper Bounds* (`arXiv:2507.15129`).

## Main declarations

* `Papers.arxiv_2507_15129.charpoly_upperBlockMatrix`,
  `Papers.arxiv_2507_15129.det_upperBlockMatrix`, and
  `Papers.arxiv_2507_15129.upperBlockSL`: prove Lemma 6.1 (`lem:block-det`) that every upper
  block matrix $\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$ with strictly upper
  triangular $X, Y$ has characteristic polynomial $(x - 1)^a (x + 1)^b$ and lies in
  $\mathrm{SL}_{a+b}(\mathbb{Z})$ when $b$ is even.
* `Papers.arxiv_2507_15129.exists_sl_conj_upperBlock`: proves the integral upper-block reduction
  of Sections 6.1 and 9 for all $a, b \in \mathbb{N}$ with $b$ even.
* `Papers.arxiv_2507_15129.upperBlock_param_count` and
  `Papers.arxiv_2507_15129.crude_upperBlock_card_eq`: prove the exact parameter identity
  $\binom{a}{2} + ab + \binom{b}{2} = \binom{a+b}{2}$ (Section 6.2) and the exact crude upper-block
  box count $(2K + 1)^{\binom{a+b}{2}}$ (Appendix B).
* `Papers.arxiv_2507_15129.unipotent_count_lower_bound_poly`: proves the polynomial lower bound
  $N_{(x-1)^n}(H) \ge H^{\binom{n}{2}}$ ($H \ge 1$) of Theorem 6.3 (`thm:unipotent-upper`).
* `Papers.arxiv_2507_15129.not_literal_thm_general_upper`,
  `Papers.arxiv_2507_15129.not_literal_thm_unipotent_upper`,
  `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_hnf`,
  `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_unipotent`,
  `Papers.arxiv_2507_15129.upperBlock_centralizer_infinite`,
  `Papers.arxiv_2507_15129.not_literal_lem_stabilizer_finite`, and
  `Papers.arxiv_2507_15129.not_literal_prop_crude_vs_reduced`: refute `thm:general-upper`, the
  upper bound of `thm:unipotent-upper`, both parts of `lem:bounded-hermite`,
  `lem:stabilizer-finite`, and `prop:crude-vs-reduced` for all $n \ge 2$.

## Source correspondence

* `main.tex` lines 278--390 (`sec:general-n`, `lem:block-det`,
  `thm:general-upper`, `thm:unipotent-upper`, `lem:bounded-hermite`, `sec:asymptotic-outline`).
* `main.tex` lines 434--448 (`sec:algorithm`).
* `main.tex` lines 514--570 (`sec:crude-vs-reduced`,
  `lem:stabilizer-finite`, `prop:crude-vs-reduced`, `sec:local-density`).

## Formalization Notes

See `README.md#formalization-notes` for full details on `thm:general-upper`,
`thm:unipotent-upper`, `lem:bounded-hermite`, `lem:stabilizer-finite`, and
`prop:crude-vs-reduced`.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial Filter Asymptotics

/-! ### Section 6.1 & Lemma 6.1 (`lem:block-det`): Upper block matrices -/

/-- Lemma 6.1 (`lem:block-det`, `main.tex` lines 303--305): for any strictly upper triangular
$X \in M_a(\mathbb{Z})$, strictly upper triangular $Y \in M_b(\mathbb{Z})$, and rectangular block
$B \in M_{a \times b}(\mathbb{Z})$, the block matrix
$\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$ has characteristic polynomial
$(X - 1)^a (X + 1)^b$. -/
theorem charpoly_upperBlockMatrix {a b : ℕ}
    {X : Matrix (Fin a) (Fin a) ℤ} {Y : Matrix (Fin b) (Fin b) ℤ}
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y) :
    (upperBlockMatrix X Y B).charpoly = splitTwoEigenPoly a b := by
  rcases isStrictlyUpperTriangularInt_iff.mp hX with ⟨hX_tri, hX_diag⟩
  rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨hY_tri, hY_diag⟩
  have hre :
      upperBlockMatrix X Y B =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 + X) B 0 (-1 + Y)) := by
    rw [upperBlockMatrix_def]
    rfl
  have h1X_tri : (1 + X).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hX_tri hij]
  have h1Y_tri : (-1 + Y).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hY_tri hij]
  have hcharX : (1 + X).charpoly = (Polynomial.X - 1) ^ a := by
    rw [Matrix.charpoly_of_isUpperTriangular _ h1X_tri]
    calc
      ∏ i : Fin a, (Polynomial.X - C ((1 + X) i i))
          = ∏ _i : Fin a, (Polynomial.X - (1 : ℤ[X])) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            simp [hX_diag i]
      _ = (Polynomial.X - 1) ^ a := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcharY : (-1 + Y).charpoly = (Polynomial.X + 1) ^ b := by
    rw [Matrix.charpoly_of_isUpperTriangular _ h1Y_tri]
    calc
      ∏ i : Fin b, (Polynomial.X - C ((-1 + Y) i i))
          = ∏ _i : Fin b, (Polynomial.X + (1 : ℤ[X])) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            simp [hY_diag i, sub_neg_eq_add]
      _ = (Polynomial.X + 1) ^ b := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hcharX, hcharY,
    splitTwoEigenPoly_def]

/-- Determinant of `upperBlockMatrix X Y B` equals $(-1)^b$ when $X$ and $Y$ are strictly upper
triangular. -/
theorem det_upperBlockMatrix {a b : ℕ}
    {X : Matrix (Fin a) (Fin a) ℤ} {Y : Matrix (Fin b) (Fin b) ℤ}
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y) :
    (upperBlockMatrix X Y B).det = (-1 : ℤ) ^ b := by
  rcases isStrictlyUpperTriangularInt_iff.mp hX with ⟨hX_tri, hX_diag⟩
  rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨hY_tri, hY_diag⟩
  rw [upperBlockMatrix_def, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  have h1X_tri : (1 + X).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hX_tri hij]
  have h1Y_tri : (-1 + Y).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hY_tri hij]
  have hdetX : (1 + X).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular h1X_tri]
    refine Finset.prod_eq_one ?_
    intro i _
    simp [hX_diag i]
  have hdetY : (-1 + Y).det = (-1 : ℤ) ^ b := by
    rw [Matrix.det_of_isUpperTriangular h1Y_tri]
    calc
      ∏ i : Fin b, (-1 + Y) i i = ∏ _i : Fin b, (-1 : ℤ) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        simp [hY_diag i]
      _ = (-1 : ℤ) ^ b := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdetX, hdetY, one_mul]

/-- Bundled element of $\mathrm{SL}_{a+b}(\mathbb{Z})$ corresponding to
$\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$ when $b$ is even. -/
def upperBlockSL {a b : ℕ} (hb : Even b)
    (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y) :
    SpecialLinearGroup (Fin (a + b)) ℤ :=
  ⟨upperBlockMatrix X Y B, by rw [det_upperBlockMatrix B hX hY, hb.neg_one_pow]⟩

@[simp]
theorem coe_upperBlockSL {a b : ℕ} (hb : Even b)
    (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y) :
    (upperBlockSL hb X Y B hX hY : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) =
      upperBlockMatrix X Y B := by
  rfl

/-- Every `upperBlockMatrix X Y B` with strictly upper triangular $X, Y$ is itself upper
triangular on `Fin (a + b)` with diagonal `1` on the first $a$ indices and `-1` on the last $b$. -/
theorem isUpperTriangular_upperBlockMatrix {a b : ℕ}
    {X : Matrix (Fin a) (Fin a) ℤ} {Y : Matrix (Fin b) (Fin b) ℤ}
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y) :
    (upperBlockMatrix X Y B).IsUpperTriangular := by
  rcases isStrictlyUpperTriangularInt_iff.mp hX with ⟨hX_tri, _⟩
  rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨hY_tri, _⟩
  intro u v huv
  obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
  rw [upperBlockMatrix_def, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
    finSumFinEquiv.symm_apply_apply]
  match su, sv with
  | Sum.inl iu, Sum.inl iv =>
    have hij : iv < iu := by
      simpa only [id_eq, Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] using huv
    have hne : iu ≠ iv := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hX_tri hij]
  | Sum.inl iu, Sum.inr jv =>
    exfalso
    have hlt : iu.1 < a + jv.1 := by omega
    have hgt : a + jv.1 < iu.1 := by
      simpa only [id_eq, Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] using huv
    omega
  | Sum.inr _, Sum.inl _ =>
    simp
  | Sum.inr ju, Sum.inr jv =>
    have hij : jv < ju := by
      have hgt : a + jv.1 < a + ju.1 := by
        simpa only [id_eq, Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] using huv
      exact Nat.lt_of_add_lt_add_left hgt
    have hne : ju ≠ jv := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hY_tri hij]

/-! ### Sections 6.1 & 9: Integral reduction to upper block normal form -/

/-- Sections 6.1 and 9 (`main.tex` lines 289--301, 434--444): every $A \in
\mathrm{SL}_{a+b}(\mathbb{Z})$ with characteristic polynomial $(X - 1)^a (X + 1)^b$ ($b$ even) is
integrally conjugate in $\mathrm{SL}_{a+b}(\mathbb{Z})$ to an upper block matrix
$\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$ with strictly upper triangular
$X, Y$. -/
theorem exists_sl_conj_upperBlock {a b : ℕ} (hb : Even b)
    (A : SpecialLinearGroup (Fin (a + b)) ℤ)
    (hchar : (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ).charpoly = splitTwoEigenPoly a b) :
    ∃ (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
      (B : Matrix (Fin a) (Fin b) ℤ)
      (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y),
      IsIntegrallyConjugate A (upperBlockSL hb X Y B hX hY) := by
  let μ : Fin (a + b) → ℤ := fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  have hprod :
      (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ).charpoly =
        ∏ k : Fin (a + b), (Polynomial.X - C (μ k)) := by
    rw [hchar, splitTwoEigenPoly_def, ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    have hp1 :
        ∏ i : Fin a, (Polynomial.X - C (μ (finSumFinEquiv (Sum.inl i)))) =
          (Polynomial.X - 1) ^ a := by
      calc
        ∏ i : Fin a, (Polynomial.X - C (μ (finSumFinEquiv (Sum.inl i))))
            = ∏ _i : Fin a, (Polynomial.X - (1 : ℤ[X])) := by
              refine Finset.prod_congr rfl ?_
              intro i _
              simp [μ]
        _ = (Polynomial.X - 1) ^ a := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp2 :
        ∏ j : Fin b, (Polynomial.X - C (μ (finSumFinEquiv (Sum.inr j)))) =
          (Polynomial.X + 1) ^ b := by
      calc
        ∏ j : Fin b, (Polynomial.X - C (μ (finSumFinEquiv (Sum.inr j))))
            = ∏ _j : Fin b, (Polynomial.X + (1 : ℤ[X])) := by
              refine Finset.prod_congr rfl ?_
              intro j _
              simp [μ, sub_neg_eq_add]
        _ = (Polynomial.X + 1) ^ b := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp1, hp2]
  obtain ⟨P, hU_tri, hU_diag⟩ := exists_sl_conj_upperTriangular_of_charpoly_prod A μ hprod
  let U : Matrix (Fin (a + b)) (Fin (a + b)) ℤ :=
    ((P * A * P⁻¹ : SpecialLinearGroup (Fin (a + b)) ℤ) : Matrix (Fin (a + b)) (Fin (a + b)) ℤ)
  let Xmat : Matrix (Fin a) (Fin a) ℤ := Matrix.of fun i j ↦
    if i < j then U (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) else 0
  let Ymat : Matrix (Fin b) (Fin b) ℤ := Matrix.of fun i j ↦
    if i < j then U (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) else 0
  let Bmat : Matrix (Fin a) (Fin b) ℤ := Matrix.of fun i j ↦
    U (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  have hX : IsStrictlyUpperTriangularInt Xmat := by
    rw [isStrictlyUpperTriangularInt_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hnot : ¬ (i < j) := not_lt.mpr hij.le
      simp [Xmat, hnot]
    · intro i
      simp [Xmat]
  have hY : IsStrictlyUpperTriangularInt Ymat := by
    rw [isStrictlyUpperTriangularInt_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hnot : ¬ (i < j) := not_lt.mpr hij.le
      simp [Ymat, hnot]
    · intro i
      simp [Ymat]
  refine ⟨Xmat, Ymat, Bmat, hX, hY, isIntegrallyConjugate_iff.mpr ⟨P, ?_⟩⟩
  apply Subtype.ext
  change U = upperBlockMatrix Xmat Ymat Bmat
  ext u v
  obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
  rw [upperBlockMatrix_def, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
    finSumFinEquiv.symm_apply_apply]
  match su, sv with
  | Sum.inl iu, Sum.inl iv =>
    rcases lt_trichotomy iu iv with hlt | rfl | hgt
    · have hne : iu ≠ iv := ne_of_lt hlt
      simp [Xmat, hlt, Matrix.one_apply_ne hne]
    · have hdiag := hU_diag (finSumFinEquiv (Sum.inl iu))
      simpa [Xmat, μ, U] using hdiag
    · have hne : iu ≠ iv := ne_of_gt hgt
      have hnot : ¬ (iu < iv) := not_lt.mpr hgt.le
      have hlt_sum :
          finSumFinEquiv (Sum.inl iv : Fin a ⊕ Fin b) <
            finSumFinEquiv (Sum.inl iu : Fin a ⊕ Fin b) := by
        simpa only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] using hgt
      simpa [Xmat, hnot, Matrix.one_apply_ne hne, U] using hU_tri hlt_sum
  | Sum.inl iu, Sum.inr jv =>
    simp [Bmat]
  | Sum.inr ju, Sum.inl iv =>
    have hlt_sum :
        finSumFinEquiv (Sum.inl iv : Fin a ⊕ Fin b) <
          finSumFinEquiv (Sum.inr ju : Fin a ⊕ Fin b) := by
      simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      omega
    simpa [U] using hU_tri hlt_sum
  | Sum.inr ju, Sum.inr jv =>
    rcases lt_trichotomy ju jv with hlt | rfl | hgt
    · have hne : ju ≠ jv := ne_of_lt hlt
      simp [Ymat, hlt, Matrix.one_apply_ne hne]
    · have hdiag := hU_diag (finSumFinEquiv (Sum.inr ju))
      simpa [Ymat, μ, U] using hdiag
    · have hne : ju ≠ jv := ne_of_gt hgt
      have hnot : ¬ (ju < jv) := not_lt.mpr hgt.le
      have hlt_sum :
          finSumFinEquiv (Sum.inr jv : Fin a ⊕ Fin b) <
            finSumFinEquiv (Sum.inr ju : Fin a ⊕ Fin b) := by
        simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd]
        exact Nat.add_lt_add_left hgt a
      simpa [Ymat, hnot, Matrix.one_apply_ne hne, U] using hU_tri hlt_sum

/-! ### Section 6.2 & Appendix B: Parameter count and exact crude box count -/

private theorem two_mul_choose_two : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, mul_add]
    rw [two_mul_choose_two (k + 1)]
    change 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1)
    ring

/-- Section 6.2 parameter identity (`main.tex` lines 316--318):
$\binom{a}{2} + ab + \binom{b}{2} = \binom{a + b}{2}$. -/
theorem upperBlock_param_count (a b : ℕ) :
    a.choose 2 + a * b + b.choose 2 = (a + b).choose 2 := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  have ha := two_mul_choose_two a
  have hb := two_mul_choose_two b
  have hab := two_mul_choose_two (a + b)
  have hmul :
      2 * (a.choose 2 + a * b + b.choose 2) = 2 * a.choose 2 + 2 * (a * b) + 2 * b.choose 2 := by
    ring
  rw [hmul, ha, hb, hab]
  cases a with
  | zero => simp
  | succ a' =>
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.add_sub_cancel]
      have hsum_sub : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      rw [hsum_sub]
      ring

private def strictUpperFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2

private theorem card_strictUpperFinset :
    ∀ n : ℕ, (strictUpperFinset n).card = n.choose 2
  | 0 => by simp [strictUpperFinset]
  | n + 1 => by
    let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) :=
      (strictUpperFinset n).map
        ⟨fun ij ↦ (Fin.castSucc ij.1, Fin.castSucc ij.2), by
          intro a b h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.castSucc_injective n h1) (Fin.castSucc_injective n h2)⟩
    let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.map ⟨fun i : Fin n ↦ (Fin.castSucc i, Fin.last n), by
        intro a b h
        exact Fin.castSucc_injective n (Prod.mk.inj h).1⟩
    have hpart : strictUpperFinset (n + 1) = S₁ ∪ S₂ := by
      ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [strictUpperFinset, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Prod.exists]
      constructor
      · intro hij
        change i < j at hij
        by_cases hj_last : j = n
        · right
          refine ⟨⟨i, by omega⟩, ?_⟩
          apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext hj_last.symm
        · left
          exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, rfl⟩
      · rintro (⟨⟨a, _⟩, ⟨b, _⟩, hab, hEq⟩ | ⟨⟨a, ha⟩, hEq⟩)
        · have hi_eq : a = i := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1) hEq
          have hj_eq : b = j := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) hEq
          change i < j
          change a < b at hab
          omega
        · have hi_eq : a = i := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1) hEq
          have hj_eq : n = j := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) hEq
          change i < j
          omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S₁, S₂, strictUpperFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.exists] at hx₁ hx₂
      obtain ⟨_, ⟨b, hb⟩, _, rfl⟩ := hx₁
      obtain ⟨_, hEq⟩ := hx₂
      have hlast : n = b := congrArg Fin.val (Prod.mk.inj hEq).2
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [card_strictUpperFinset n, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

private def crudeBoxX {a b : ℕ} (f : strictUpperFinset (a + b) → ℤ) : Matrix (Fin a) (Fin a) ℤ :=
  Matrix.of fun i j ↦
    if hij : i < j then
      f ⟨(finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl j)), by
        simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
        exact hij⟩
    else 0

private def crudeBoxY {a b : ℕ} (f : strictUpperFinset (a + b) → ℤ) : Matrix (Fin b) (Fin b) ℤ :=
  Matrix.of fun i j ↦
    if hij : i < j then
      f ⟨(finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr j)), by
        simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
        exact Nat.add_lt_add_left hij a⟩
    else 0

private def crudeBoxB {a b : ℕ} (f : strictUpperFinset (a + b) → ℤ) : Matrix (Fin a) (Fin b) ℤ :=
  Matrix.of fun i j ↦
    f ⟨(finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr j)), by
      simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      omega⟩

private theorem isStrictlyUpper_crudeBoxX {a b : ℕ} (f : strictUpperFinset (a + b) → ℤ) :
    IsStrictlyUpperTriangularInt (crudeBoxX f) := by
  rw [isStrictlyUpperTriangularInt_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hnot : ¬ (i < j) := not_lt.mpr hij.le
    simp [crudeBoxX, hnot]
  · intro i
    simp [crudeBoxX]

private theorem isStrictlyUpper_crudeBoxY {a b : ℕ} (f : strictUpperFinset (a + b) → ℤ) :
    IsStrictlyUpperTriangularInt (crudeBoxY f) := by
  rw [isStrictlyUpperTriangularInt_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hnot : ¬ (i < j) := not_lt.mpr hij.le
    simp [crudeBoxY, hnot]
  · intro i
    simp [crudeBoxY]

/-- Exact crude upper-block box count (Appendix B, `main.tex` lines 516--520): for any $a, b \in
\mathbb{N}$ with $b$ even and any integer height $K \ge 1$, the number of distinct upper block
matrices $\begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix} \in
\mathrm{SL}_{a+b}(\mathbb{Z})$ of supremum height at most $K$ equals $(2K + 1)^{\binom{a+b}{2}}$. -/
theorem crude_upperBlock_card_eq {a b K : ℕ} (hb : Even b) (hK : 1 ≤ K) :
    Set.ncard {A : SpecialLinearGroup (Fin (a + b)) ℤ |
      (∃ (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
        (B : Matrix (Fin a) (Fin b) ℤ)
        (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y),
          A = upperBlockSL hb X Y B hX hY) ∧
      infHeight (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) ≤ (K : ℝ)} =
      (2 * K + 1) ^ (a + b).choose 2 := by
  classical
  let Box : Finset (strictUpperFinset (a + b) → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let mkSL : (strictUpperFinset (a + b) → ℤ) → SpecialLinearGroup (Fin (a + b)) ℤ := fun f ↦
    upperBlockSL hb (crudeBoxX f) (crudeBoxY f) (crudeBoxB f)
      (isStrictlyUpper_crudeBoxX f) (isStrictlyUpper_crudeBoxY f)
  have hmk_apply_lt : ∀ (f : strictUpperFinset (a + b) → ℤ) (u v : Fin (a + b))
      (huv : (u, v) ∈ strictUpperFinset (a + b)),
      (mkSL f : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) u v = f ⟨(u, v), huv⟩ := by
    intro f u v huv
    obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
    dsimp [mkSL]
    rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.submatrix_apply,
      finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    match su, sv with
    | Sum.inl iu, Sum.inl iv =>
      have hij : iu < iv := by
        simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          finSumFinEquiv_apply_left, Fin.val_castAdd] at huv
        exact huv
      have hne : iu ≠ iv := ne_of_lt hij
      simp [crudeBoxX, Matrix.one_apply_ne hne, hij]
    | Sum.inl iu, Sum.inr jv =>
      simp [crudeBoxB]
    | Sum.inr ju, Sum.inl iv =>
      exfalso
      simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd] at huv
      omega
    | Sum.inr ju, Sum.inr jv =>
      have hij : ju < jv := by
        simp only [strictUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          finSumFinEquiv_apply_right, Fin.val_natAdd] at huv
        exact Nat.lt_of_add_lt_add_left huv
      have hne : ju ≠ jv := ne_of_lt hij
      simp [crudeBoxY, Matrix.one_apply_ne hne, hij]
  have hmk_inj : Function.Injective mkSL := by
    intro f₁ f₂ hEq
    ext ⟨⟨u, v⟩, huv⟩
    rw [← hmk_apply_lt f₁ u v huv, ← hmk_apply_lt f₂ u v huv, hEq]
  have hset_eq :
      (Box.image mkSL : Set (SpecialLinearGroup (Fin (a + b)) ℤ)) =
        {A : SpecialLinearGroup (Fin (a + b)) ℤ |
          (∃ (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
            (B : Matrix (Fin a) (Fin b) ℤ)
            (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y),
              A = upperBlockSL hb X Y B hX hY) ∧
          infHeight (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) ≤ (K : ℝ)} := by
    ext A
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨⟨_, _, _, _, _, rfl⟩, ?_⟩
      rw [infHeight_le_iff (Nat.cast_nonneg K)]
      intro u v
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · have huv : (u, v) ∈ strictUpperFinset (a + b) := by
          simp [strictUpperFinset, hlt]
        rw [hmk_apply_lt f u v huv]
        have hfx := Fintype.mem_piFinset.mp hf ⟨(u, v), huv⟩
        rw [Finset.mem_Icc] at hfx
        have habs : |f ⟨(u, v), huv⟩| ≤ (K : ℤ) := abs_le.mpr hfx
        exact_mod_cast habs
      · obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        dsimp [mkSL]
        rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        match su with
        | Sum.inl iu => simpa [crudeBoxX] using hK1
        | Sum.inr ju => simpa [crudeBoxY] using hK1
      · dsimp [mkSL]
        have htri := isUpperTriangular_upperBlockMatrix (crudeBoxB f)
          (isStrictlyUpper_crudeBoxX f) (isStrictlyUpper_crudeBoxY f) hgt
        rw [coe_upperBlockSL, htri]
        simp
    · rintro ⟨⟨Xmat, Ymat, Bmat, hX, hY, rfl⟩, hH⟩
      let f : strictUpperFinset (a + b) → ℤ := fun p ↦ (upperBlockMatrix Xmat Ymat Bmat) p.1.1 p.1.2
      refine ⟨f, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro p
        have hp_abs : |((upperBlockMatrix Xmat Ymat Bmat) p.1.1 p.1.2 : ℝ)| ≤ (K : ℝ) :=
          (infHeight_le_iff (Nat.cast_nonneg K)).mp hH p.1.1 p.1.2
        have hp_Z : |(upperBlockMatrix Xmat Ymat Bmat) p.1.1 p.1.2| ≤ (K : ℤ) := by
          exact_mod_cast hp_abs
        exact Finset.mem_Icc.mpr (abs_le.mp hp_Z)
      · apply Subtype.ext
        ext u v
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · have huv : (u, v) ∈ strictUpperFinset (a + b) := by
            simp [strictUpperFinset, hlt]
          exact hmk_apply_lt f u v huv
        · obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
          rcases isStrictlyUpperTriangularInt_iff.mp hX with ⟨_, hXd⟩
          rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨_, hYd⟩
          dsimp [mkSL]
          rw [coe_upperBlockSL, coe_upperBlockSL, upperBlockMatrix_def, upperBlockMatrix_def,
            Matrix.submatrix_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply]
          match su with
          | Sum.inl iu => simp [crudeBoxX, hXd iu]
          | Sum.inr ju => simp [crudeBoxY, hYd ju]
        · have htri₁ := isUpperTriangular_upperBlockMatrix (crudeBoxB f)
            (isStrictlyUpper_crudeBoxX f) (isStrictlyUpper_crudeBoxY f) hgt
          have htri₂ := isUpperTriangular_upperBlockMatrix Bmat hX hY hgt
          dsimp [mkSL]
          rw [coe_upperBlockSL, coe_upperBlockSL, htri₁, htri₂]
  rw [← hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hmk_inj]
  simp only [Box, Fintype.card_piFinset, Finset.prod_const]
  have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hIcc, Finset.card_univ, Fintype.card_coe, card_strictUpperFinset]

/-- Lower bound $N_p(K) \ge (2K + 1)^{\binom{a+b}{2}}$ from the crude upper-block parameter box
for integer height $K \ge 1$ and $b$ even. -/
theorem splitTwoEigen_count_ge_crude_box {a b K : ℕ} (hb : Even b) (hK : 1 ≤ K) :
    (2 * K + 1) ^ (a + b).choose 2 ≤ charpolyCount (a + b) (splitTwoEigenPoly a b) K := by
  rw [← crude_upperBlock_card_eq hb hK, charpolyCount_def]
  refine Set.ncard_le_ncard ?_ ?_
  · rintro A ⟨⟨X, Y, B, hX, hY, rfl⟩, hH⟩
    exact ⟨charpoly_upperBlockMatrix B hX hY, hH⟩
  · exact (finite_sl_infHeight_le (a + b) K).subset fun _ h ↦ h.2

/-- Lower bound half of Theorem 6.3 (`thm:unipotent-upper`, `main.tex` lines 340--341 & 354):
for every $n \in \mathbb{N}$ and every real $H \ge 1$,
$H^{\binom{n}{2}} \le N_{(x-1)^n}(H)$. -/
theorem unipotent_count_lower_bound_poly (n : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    H ^ n.choose 2 ≤ (charpolyCount n (unipotentPoly n) H : ℝ) := by
  let K : ℕ := ⌊H⌋₊
  have hH0 : 0 ≤ H := by linarith
  have hK1 : 1 ≤ K := (Nat.le_floor_iff hH0).mpr (by norm_num [hH])
  have hK_le_H : (K : ℝ) ≤ H := Nat.floor_le hH0
  have hH_lt : H < (K : ℝ) + 1 := Nat.lt_floor_add_one H
  have hbox := splitTwoEigen_count_ge_crude_box (a := n) (b := 0) (K := K) Even.zero hK1
  simp only [Nat.add_zero, splitTwoEigenPoly_zero_right] at hbox
  have hmono : charpolyCount n (unipotentPoly n) K ≤ charpolyCount n (unipotentPoly n) H :=
    charpolyCount_mono n (unipotentPoly n) hK_le_H
  have hH_le_2K1 : H ≤ ((2 * K + 1 : ℕ) : ℝ) := by
    have hK_real1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    push_cast
    linarith
  calc
    H ^ n.choose 2 ≤ (((2 * K + 1 : ℕ) : ℝ)) ^ n.choose 2 := pow_le_pow_left₀ hH0 hH_le_2K1 _
    _ = (((2 * K + 1) ^ n.choose 2 : ℕ) : ℝ) := by rw [Nat.cast_pow]
    _ ≤ (charpolyCount n (unipotentPoly n) K : ℝ) := by exact_mod_cast hbox
    _ ≤ (charpolyCount n (unipotentPoly n) H : ℝ) := by exact_mod_cast hmono

/-! ### Sections 6.2--6.4: Refuting `thm:general-upper` & `thm:unipotent-upper` -/

/-- Degenerate dimensions $n \le 1$: for $a + b = n \le 1$ with $b$ even, $N_p(H) \le 1$. -/
theorem general_upper_le_one_dim {n a b : ℕ} (hn : n ≤ 1) (hab : a + b = n) (H : ℝ) :
    charpolyCount n (splitTwoEigenPoly a b) H ≤ 1 := by
  rw [charpolyCount_def]
  match n with
  | 0 =>
    have hsub : Subsingleton (SpecialLinearGroup (Fin 0) ℤ) := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      ext i
      exact Fin.elim0 i
    exact Set.ncard_le_one_of_subsingleton _
  | 1 =>
    have hsub : Subsingleton (SpecialLinearGroup (Fin 1) ℤ) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x.val 0 0 = 1 := by
        have := x.prop
        simpa [Matrix.det_fin_one] using this
      have hy : y.val 0 0 = 1 := by
        have := y.prop
        simpa [Matrix.det_fin_one] using this
      apply Subtype.ext
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, hx, hy]
    exact Set.ncard_le_one_of_subsingleton _

/-- Refutation of Theorem 6.2 (`thm:general-upper`, `main.tex` lines 321--327) for every $n \ge 2$:
for $p(x) = (x - 1)^a (x + 1)^b$ with $a + b = n \ge 2$ and $b$ even, $N_p(H)$ is not
$O\bigl(H^{n(n-1)/2}\bigr)$ as $H \to \infty$. -/
theorem not_literal_thm_general_upper {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) :
    ¬ ((fun H : ℝ ↦ (charpolyCount n (splitTwoEigenPoly a b) H : ℝ)) =O[atTop]
        fun H : ℝ ↦ H ^ (n * (n - 1) / 2)) := by
  have hchoose_eq : n * (n - 1) / 2 = n.choose 2 := by
    have h2 := two_mul_choose_two n
    omega
  rw [hchoose_eq]
  exact not_isBigO_splitTwoEigen_count hn hab hb

/-- Refutation of Theorem 6.3 (`thm:unipotent-upper`, `main.tex` lines 334--342) for every
$n \ge 2$: $N_{(x-1)^n}(H)$ is not $\Theta\bigl(H^{\binom{n}{2}}\bigr)$ because the upper bound
$O\bigl(H^{\binom{n}{2}}\bigr)$ fails. -/
theorem not_literal_thm_unipotent_upper {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((fun H : ℝ ↦ (charpolyCount n (unipotentPoly n) H : ℝ)) =Θ[atTop]
        fun H : ℝ ↦ H ^ n.choose 2) := by
  intro hTheta
  have hBigO := hTheta.isBigO
  rw [← splitTwoEigenPoly_zero_right n] at hBigO
  exact not_isBigO_splitTwoEigen_count hn (Nat.add_zero n) Even.zero hBigO

/-- Refutation of the conditional asymptotic premise $N_p(H) \sim C_p H^{\binom{n}{2}}$ of
Section 6.4 and Appendix C (`main.tex` lines 378 & 551--554) for every $n \ge 2$: the ratio
$N_p(H) / H^{\binom{n}{2}}$ diverges to $+\infty$ and therefore converges to no finite real limit
$C_p$. -/
theorem not_exists_polynomial_asymptotic_constant {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) :
    ¬ ∃ C : ℝ, Tendsto
        (fun H : ℝ ↦ (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) / H ^ n.choose 2)
        atTop (nhds C) := by
  rintro ⟨C, hTendsto⟩
  apply not_isBigO_splitTwoEigen_count hn hab hb
  rw [Asymptotics.isBigO_iff']
  refine ⟨|C| + 1, by positivity, ?_⟩
  have hIoo : Set.Ioo (C - 1) (|C| + 1) ∈ nhds C := by
    refine Ioo_mem_nhds (by linarith) ?_
    have : C ≤ |C| := le_abs_self C
    linarith
  filter_upwards [hTendsto.eventually hIoo, eventually_ge_atTop (1 : ℝ)] with H hmem hH1
  have hHd_pos : 0 < H ^ n.choose 2 := pow_pos (by linarith) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hHd_pos.le]
  have hlt : (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) / H ^ n.choose 2 < |C| + 1 := hmem.2
  exact (div_lt_iff₀ hHd_pos).mp hlt |>.le

/-! ### Section 6.3: Refutation of Lemma 6.4 (`lem:bounded-hermite`) -/

/-- Refutation of the first sentence of Lemma 6.4 (`lem:bounded-hermite`, `main.tex`
lines 345--346) for every $n \ge 2$: there is no constant $C_n > 0$ depending only on $n$ such
that every full-rank integer matrix $M \in M_n(\mathbb{Z})$ admits $U \in \mathrm{SL}_n(\mathbb{Z})$
with $\|U\|_\infty \le C_n$ and $U M$ in Hermite normal form. -/
theorem not_literal_lem_bounded_hermite_hnf {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C > (0 : ℝ),
        ∀ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 →
          ∃ U : SpecialLinearGroup (Fin n) ℤ,
            infHeight (U : Matrix (Fin n) (Fin n) ℤ) ≤ C ∧
              ((U : Matrix (Fin n) (Fin n) ℤ) * M).IsHermiteNormalForm := by
  rintro ⟨C, hC_pos, hbound⟩
  let k : ℤ := ⌊C⌋ + 1
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := by
    change (0 : ℕ) < 1
    omega
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦
    if i = j then 1 else if i = i1 ∧ j = i0 then k else 0
  have hM_low : M.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hnot10 : ¬ (i = i1 ∧ j = i0) := by
      rintro ⟨rfl, rfl⟩
      exact lt_irrefl _ (hi01.trans hij)
    simp [M, hne, hnot10]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hM_low]
    refine Finset.prod_eq_one ?_
    intro i _
    simp [M]
  obtain ⟨U, hU_height, hHNF⟩ := hbound M (by rw [hM_det]; exact one_ne_zero)
  have h11 : (U.val * M) i1 i1 = U.val i1 i1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i1]
    · simp [M]
    · intro x _ hx
      simp [M, hx]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i1))
  have hU11_pos : 0 < U.val i1 i1 := by
    have hp := hHNF.diag_pos i1
    rwa [h11] at hp
  have h10 : (U.val * M) i1 i0 = U.val i1 i0 + U.val i1 i1 * k := by
    rw [Matrix.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨ne_of_gt hi01, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have hrest :
        ∑ x ∈ (Finset.univ.erase i0).erase i1, U.val i1 x * M x i0 = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [M, hx0, hx1]
    rw [hrest, add_zero]
    have h10_ne : i1 ≠ i0 := ne_of_gt hi01
    simp [M, h10_ne]
  have h10_zero : (U.val * M) i1 i0 = 0 := hHNF.isUpperTriangular hi01
  have hU10_eq : U.val i1 i0 = -(U.val i1 i1 * k) := by linarith
  have hk_gt_C : C < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Int.lt_floor_add_one C
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < (k : ℝ) := hC_pos.trans hk_gt_C
    exact_mod_cast hk_real
  have habs_ge_k : k ≤ |U.val i1 i0| := by
    rw [hU10_eq, abs_neg, abs_of_pos (mul_pos hU11_pos hk_pos)]
    nlinarith
  have habs_le_C : |(U.val i1 i0 : ℝ)| ≤ C :=
    (infHeight_le_iff hC_pos.le).mp hU_height i1 i0
  have hk_le_C : (k : ℝ) ≤ C := by
    have hcast : (k : ℝ) ≤ |(U.val i1 i0 : ℝ)| := by exact_mod_cast habs_ge_k
    exact hcast.trans habs_le_C
  linarith

/-- Refutation of the second sentence of Lemma 6.4 (`lem:bounded-hermite`, `main.tex`
lines 346--347) for every $n \ge 2$: bounded-height conjugators to upper unitriangular matrices of
height $\le C_n H$ would force $N_{(x-1)^n}(H) = O\bigl(H^{\binom{n}{2}}\bigr)$, contradicting
`not_exists_const_pow_bound_splitTwoEigen`. -/
theorem not_literal_lem_bounded_hermite_unipotent {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C > (0 : ℝ),
        ∀ (H : ℝ), 1 ≤ H →
          ∀ A : SpecialLinearGroup (Fin n) ℤ,
            (A : Matrix (Fin n) (Fin n) ℤ).charpoly = unipotentPoly n →
            infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H →
            ∃ g : SpecialLinearGroup (Fin n) ℤ,
              infHeight (g : Matrix (Fin n) (Fin n) ℤ) ≤ C ∧
                (((g * A * g⁻¹ : SpecialLinearGroup (Fin n) ℤ) :
                  Matrix (Fin n) (Fin n) ℤ)).IsUpperUnitriangular ∧
                infHeight (((g * A * g⁻¹ : SpecialLinearGroup (Fin n) ℤ) :
                  Matrix (Fin n) (Fin n) ℤ)) ≤ C * H := by
  rintro ⟨C, hC_pos, hconj⟩
  classical
  let C' : ℝ := max C 1
  have hC_le_C' : C ≤ C' := le_max_left C 1
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'_ge1
  let GSet : Set (SpecialLinearGroup (Fin n) ℤ) :=
    {g | infHeight (g : Matrix (Fin n) (Fin n) ℤ) ≤ C'}
  have hG_fin : GSet.Finite := finite_sl_infHeight_le n C'
  let GFin : Finset (SpecialLinearGroup (Fin n) ℤ) := hG_fin.toFinset
  have hG_pos : 0 < GFin.card := by
    rw [Finset.card_pos]
    refine ⟨1, hG_fin.mem_toFinset.mpr ?_⟩
    dsimp [GSet]
    rw [infHeight_le_iff hC'_pos.le]
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa using hC'_ge1
    · simp [Matrix.one_apply_ne hij, hC'_pos.le]
  let mkUnitri : (strictUpperFinset n → ℤ) → SpecialLinearGroup (Fin n) ℤ := fun f ↦
    let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦
      if hij : i < j then f ⟨(i, j), by simp [strictUpperFinset, hij]⟩
      else if i = j then 1 else 0
    ⟨M, by
      have htri : M.IsUpperTriangular := by
        intro i j hij
        have hnot : ¬ (i < j) := not_lt.mpr hij.le
        have hne : i ≠ j := ne_of_gt hij
        simp [M, hnot, hne]
      rw [Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_eq_one ?_
      intro i _
      simp [M]⟩
  have hbound_pow :
      ∃ D > (0 : ℝ), ∀ H : ℝ, 1 ≤ H →
        (charpolyCount n (unipotentPoly n) H : ℝ) ≤ D * H ^ n.choose 2 := by
    refine ⟨(GFin.card : ℝ) * (2 * C' + 3) ^ n.choose 2, by positivity, ?_⟩
    intro H hH
    let K : ℕ := ⌊C' * H⌋₊ + 1
    have hCH_nn : 0 ≤ C' * H := by positivity
    have hCH_le_K : C * H ≤ (K : ℝ) := by
      have h1 : C * H ≤ C' * H := mul_le_mul_of_nonneg_right hC_le_C' (by linarith)
      have h2 : C' * H < (K : ℝ) := by
        dsimp [K]
        push_cast
        exact Nat.lt_floor_add_one (C' * H)
      exact h1.trans h2.le
    have h2K1_le : ((2 * K + 1 : ℕ) : ℝ) ≤ (2 * C' + 3) * H := by
      have hfl : (⌊C' * H⌋₊ : ℝ) ≤ C' * H := Nat.floor_le hCH_nn
      dsimp [K]
      push_cast
      nlinarith
    let Box : Finset (strictUpperFinset n → ℤ) :=
      Fintype.piFinset fun _ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)
    let unconj : SpecialLinearGroup (Fin n) ℤ × (strictUpperFinset n → ℤ) →
        SpecialLinearGroup (Fin n) ℤ := fun gf ↦
      gf.1⁻¹ * mkUnitri gf.2 * gf.1
    have hsub :
        {A : SpecialLinearGroup (Fin n) ℤ |
          (A : Matrix (Fin n) (Fin n) ℤ).charpoly = unipotentPoly n ∧
            infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H} ⊆
          (((GFin ×ˢ Box).image unconj : Finset (SpecialLinearGroup (Fin n) ℤ)) :
            Set (SpecialLinearGroup (Fin n) ℤ)) := by
      intro A hA
      obtain ⟨g, hg_height, hU_unitri, hU_height⟩ := hconj H hH A hA.1 hA.2
      let U : SpecialLinearGroup (Fin n) ℤ := g * A * g⁻¹
      let f : strictUpperFinset n → ℤ := fun p ↦ U.val p.1.1 p.1.2
      have hg_mem : g ∈ GFin :=
        hG_fin.mem_toFinset.mpr (hg_height.trans hC_le_C')
      have hf_mem : f ∈ Box := by
        rw [Fintype.mem_piFinset]
        intro p
        have hUK : infHeight U.val ≤ (K : ℝ) := hU_height.trans hCH_le_K
        have hp_abs : |(U.val p.1.1 p.1.2 : ℝ)| ≤ (K : ℝ) :=
          (infHeight_le_iff (Nat.cast_nonneg K)).mp hUK p.1.1 p.1.2
        have hp_Z : |U.val p.1.1 p.1.2| ≤ (K : ℤ) := by exact_mod_cast hp_abs
        exact Finset.mem_Icc.mpr (abs_le.mp hp_Z)
      have hmk_eq : mkUnitri f = U := by
        rw [Matrix.isUpperUnitriangular_def] at hU_unitri
        rcases hU_unitri with ⟨hU_tri, hU_diag⟩
        apply Subtype.ext
        ext i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [mkUnitri, hlt, f]
        · simp [mkUnitri, U, hU_diag i]
        · have hnot : ¬ (i < j) := not_lt.mpr hgt.le
          have hne : i ≠ j := ne_of_gt hgt
          simp [mkUnitri, U, hnot, hne, hU_tri hgt]
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨(g, f), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hg_mem, hf_mem⟩), ?_⟩
      dsimp [unconj]
      rw [hmk_eq]
      dsimp [U]
      group
    have hncard_le :
        charpolyCount n (unipotentPoly n) H ≤ GFin.card * (2 * K + 1) ^ n.choose 2 := by
      rw [charpolyCount_def]
      calc
        Set.ncard {A : SpecialLinearGroup (Fin n) ℤ |
            (A : Matrix (Fin n) (Fin n) ℤ).charpoly = unipotentPoly n ∧
              infHeight (A : Matrix (Fin n) (Fin n) ℤ) ≤ H}
            ≤ Set.ncard (((GFin ×ˢ Box).image unconj : Finset _) : Set _) :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((GFin ×ˢ Box).image unconj).card := Set.ncard_coe_finset _
        _ ≤ (GFin ×ˢ Box).card := Finset.card_image_le
        _ = GFin.card * Box.card := Finset.card_product GFin Box
        _ = GFin.card * (2 * K + 1) ^ n.choose 2 := by
            congr 1
            simp only [Box, Fintype.card_piFinset, Finset.prod_const]
            have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
              rw [Int.card_Icc]
              omega
            rw [hIcc, Finset.card_univ, Fintype.card_coe, card_strictUpperFinset]
    have hpow_le :
        (((2 * K + 1 : ℕ) : ℝ)) ^ n.choose 2 ≤ ((2 * C' + 3) * H) ^ n.choose 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2K1_le _
    calc
      (charpolyCount n (unipotentPoly n) H : ℝ)
          ≤ ((GFin.card * (2 * K + 1) ^ n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hncard_le
      _ = (GFin.card : ℝ) * (((2 * K + 1 : ℕ) : ℝ)) ^ n.choose 2 := by
          push_cast
          ring
      _ ≤ (GFin.card : ℝ) * ((2 * C' + 3) * H) ^ n.choose 2 :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (GFin.card : ℝ) * (2 * C' + 3) ^ n.choose 2 * H ^ n.choose 2 := by
          rw [mul_pow]
          ring
  have hnot := not_exists_const_pow_bound_splitTwoEigen hn (Nat.add_zero n) Even.zero 1
  rw [splitTwoEigenPoly_zero_right] at hnot
  exact hnot hbound_pow

/-! ### Appendix B: Infinite centralizers (`lem:stabilizer-finite`) and `prop:crude-vs-reduced` -/

private theorem strictUpper_one_add_pow_injective {m : ℕ}
    {Z : Matrix (Fin m) (Fin m) ℤ}
    (hZ : IsStrictlyUpperTriangularInt Z) (hne : Z ≠ 0) :
    Function.Injective (fun k : ℕ ↦ (1 + Z) ^ k) := by
  classical
  rcases isStrictlyUpperTriangularInt_iff.mp hZ with ⟨hZ_tri, hZ_diag⟩
  have hNil : ∃ k : ℕ, Z ^ k = 0 :=
    Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero hZ_tri hZ_diag
  let d : ℕ := Nat.find hNil
  have hd_spec : Z ^ d = 0 := Nat.find_spec hNil
  have hd_ne0 : d ≠ 0 := by
    intro h0
    have h10 : (1 : Matrix (Fin m) (Fin m) ℤ) = 0 := by simpa [h0] using hd_spec
    apply hne
    rw [← mul_one Z, h10, mul_zero]
  have hd_ne1 : d ≠ 1 := by
    intro h1
    apply hne
    simpa [h1] using hd_spec
  have hd_ge2 : 2 ≤ d := by omega
  let W : Matrix (Fin m) (Fin m) ℤ := Z ^ (d - 2)
  have hZW_ne : Z * W ≠ 0 := by
    have hlt : d - 1 < d := by omega
    have hmin : Z ^ (d - 1) ≠ 0 := Nat.find_min hNil hlt
    have hpow : Z ^ (d - 1) = Z * W := by
      have hsub : d - 1 = (d - 2) + 1 := by omega
      rw [hsub, pow_succ']
    rwa [← hpow]
  have hZZW_zero : Z * (Z * W) = 0 := by
    have hpow : Z * (Z * W) = Z ^ d := by
      dsimp [W]
      rw [← pow_succ', ← pow_succ']
      have hsub : d - 2 + 1 + 1 = d := by omega
      rw [hsub]
    rw [hpow, hd_spec]
  have hlin : ∀ k : ℕ, ((1 + Z) ^ k) * W = W + (k : ℤ) • (Z * W) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, add_mul, one_mul, mul_add, mul_smul_comm, hZZW_zero, smul_zero,
        add_zero]
      have hcast : ((k + 1 : ℕ) : ℤ) • (Z * W) = (k : ℤ) • (Z * W) + Z * W := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [hcast]
      abel
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hZW_ne
  obtain ⟨j, hij⟩ := Function.ne_iff.mp hi
  intro k₁ k₂ hEq
  have hW_eq : ((1 + Z) ^ k₁) * W = ((1 + Z) ^ k₂) * W := congrArg (· * W) hEq
  rw [hlin k₁, hlin k₂] at hW_eq
  have hentry := congrArg (fun M ↦ M i j) hW_eq
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hmul_eq : (k₁ : ℤ) * (Z * W) i j = (k₂ : ℤ) * (Z * W) i j := by linarith
  have hkZ : (k₁ : ℤ) = (k₂ : ℤ) := mul_right_cancel₀ hij hmul_eq
  exact Int.ofNat.inj hkZ

private theorem sl_pow_conj_self {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) :
    ∀ m : ℕ, A ^ m * A * (A ^ m)⁻¹ = A
  | 0 => by simp
  | m + 1 => by
    have hcomm : A ^ (m + 1) * A = A * A ^ (m + 1) := by
      rw [← pow_succ, ← pow_succ']
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]

private theorem submatrix_finSumFinEquiv_mul {a b : ℕ}
    (M N : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ) :
    M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (M * N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finSumFinEquiv.symm
    (fun s ↦ M (finSumFinEquiv.symm u) s * N s (finSumFinEquiv.symm v))

private def centBlockA {a b : ℕ} (E : Matrix (Fin a) (Fin a) ℤ) (B : Matrix (Fin a) (Fin b) ℤ)
    (k : ℕ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ :=
  Matrix.fromBlocks (1 + (2 * (k : ℤ)) • E) ((k : ℤ) • (E * B)) 0 1

private def centBlockB {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℤ) (F : Matrix (Fin b) (Fin b) ℤ)
    (k : ℕ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ :=
  Matrix.fromBlocks 1 (-((k : ℤ) • (B * F))) 0 (1 + (2 * (k : ℤ)) • F)

private theorem mat_add_mul {m n p : Type*} [Fintype n]
    (M₁ M₂ : Matrix m n ℤ) (N : Matrix n p ℤ) :
    (M₁ + M₂) * N = M₁ * N + M₂ * N := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]

private theorem mat_mul_add {m n p : Type*} [Fintype n]
    (M : Matrix m n ℤ) (N₁ N₂ : Matrix n p ℤ) :
    M * (N₁ + N₂) = M * N₁ + M * N₂ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]

private theorem mat_smul_mul {m n p : Type*} [Fintype n]
    (c : ℤ) (M : Matrix m n ℤ) (N : Matrix n p ℤ) :
    (c • M) * N = c • (M * N) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem mat_mul_smul {m n p : Type*} [Fintype n]
    (c : ℤ) (M : Matrix m n ℤ) (N : Matrix n p ℤ) :
    M * (c • N) = c • (M * N) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- For every $a, b \in \mathbb{N}$ with $2 \le a + b$ and $b$ even, and every upper-block matrix
$A = \begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix} \in \mathrm{SL}_{a+b}(\mathbb{Z})$
with strictly upper triangular $X, Y$, the centralizer
$\{g \in \mathrm{SL}_{a+b}(\mathbb{Z}) : g A g^{-1} = A\}$ is infinite. -/
theorem upperBlock_centralizer_infinite {a b : ℕ}
    (hn : 2 ≤ a + b) (hb : Even b)
    (Xmat : Matrix (Fin a) (Fin a) ℤ) (Ymat : Matrix (Fin b) (Fin b) ℤ)
    (B : Matrix (Fin a) (Fin b) ℤ)
    (hX : IsStrictlyUpperTriangularInt Xmat) (hY : IsStrictlyUpperTriangularInt Ymat) :
    {g : SpecialLinearGroup (Fin (a + b)) ℤ |
      g * upperBlockSL hb Xmat Ymat B hX hY * g⁻¹ =
        upperBlockSL hb Xmat Ymat B hX hY}.Infinite := by
  let A : SpecialLinearGroup (Fin (a + b)) ℤ := upperBlockSL hb Xmat Ymat B hX hY
  by_cases hA2 : A ^ 2 = 1
  · have hA_sq_block :
        (A ^ 2 : SpecialLinearGroup (Fin (a + b)) ℤ).val =
          (Matrix.fromBlocks ((1 + Xmat) ^ 2) ((1 + Xmat) * B + B * (-1 + Ymat))
            (0 : Matrix (Fin b) (Fin a) ℤ) ((-1 + Ymat) ^ 2)).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [sq, SpecialLinearGroup.coe_mul, coe_upperBlockSL, upperBlockMatrix_def,
        submatrix_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
      simp [sq]
    have h1_block :
        (1 : SpecialLinearGroup (Fin (a + b)) ℤ).val =
          (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℤ) 0 0
            (1 : Matrix (Fin b) (Fin b) ℤ)).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext u v
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
      rw [SpecialLinearGroup.coe_one, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        finSumFinEquiv.symm_apply_apply]
      match su, sv with
      | Sum.inl iu, Sum.inl iv =>
        by_cases h : iu = iv
        · subst h
          simp
        · have hne : finSumFinEquiv (Sum.inl iu : Fin a ⊕ Fin b) ≠ finSumFinEquiv (Sum.inl iv) :=
            fun heq ↦ h (Sum.inl.inj (finSumFinEquiv.injective heq))
          simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h]
      | Sum.inl iu, Sum.inr jv =>
        have hne : finSumFinEquiv (Sum.inl iu : Fin a ⊕ Fin b) ≠ finSumFinEquiv (Sum.inr jv) :=
          fun heq ↦ nomatch finSumFinEquiv.injective heq
        simp [Matrix.one_apply_ne hne]
      | Sum.inr ju, Sum.inl iv =>
        have hne : finSumFinEquiv (Sum.inr ju : Fin a ⊕ Fin b) ≠ finSumFinEquiv (Sum.inl iv) :=
          fun heq ↦ nomatch finSumFinEquiv.injective heq
        simp [Matrix.one_apply_ne hne]
      | Sum.inr ju, Sum.inr jv =>
        by_cases h : ju = jv
        · subst h
          simp
        · have hne : finSumFinEquiv (Sum.inr ju : Fin a ⊕ Fin b) ≠ finSumFinEquiv (Sum.inr jv) :=
            fun heq ↦ h (Sum.inr.inj (finSumFinEquiv.injective heq))
          simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h]
    have hFromEq :
        Matrix.fromBlocks ((1 + Xmat) ^ 2) ((1 + Xmat) * B + B * (-1 + Ymat))
            (0 : Matrix (Fin b) (Fin a) ℤ) ((-1 + Ymat) ^ 2) =
          Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℤ) 0 0 (1 : Matrix (Fin b) (Fin b) ℤ) := by
      have hval : (A ^ 2).val = (1 : SpecialLinearGroup (Fin (a + b)) ℤ).val :=
        congrArg Subtype.val hA2
      rw [hA_sq_block, h1_block] at hval
      ext su sv
      have h := congrArg (fun M ↦ M (finSumFinEquiv su) (finSumFinEquiv sv)) hval
      simpa only [Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply] using h
    have hX_zero : Xmat = 0 := by
      by_contra hX_ne
      have hinj := strictUpper_one_add_pow_injective hX hX_ne
      have h11 : (1 + Xmat) ^ 2 = (1 + Xmat) ^ 0 := by
        have hmat : (1 + Xmat) ^ 2 = 1 := by
          ext i j
          simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hFromEq
        simpa using hmat
      exact absurd (hinj h11) (by decide)
    have hY_zero : Ymat = 0 := by
      by_contra hY_ne
      have hnegY : IsStrictlyUpperTriangularInt (-Ymat) := by
        rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨htri, hdiag⟩
        exact isStrictlyUpperTriangularInt_iff.mpr
          ⟨fun i j hij ↦ by simp [htri hij], fun i ↦ by simp [hdiag i]⟩
      have hnegY_ne : -Ymat ≠ 0 := neg_ne_zero.mpr hY_ne
      have hinj := strictUpper_one_add_pow_injective hnegY hnegY_ne
      have h22 : (1 + (-Ymat)) ^ 2 = (1 + (-Ymat)) ^ 0 := by
        have hmat : (-1 + Ymat) ^ 2 = 1 := by
          ext i j
          simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hFromEq
        have hneg_sq : (-1 + Ymat) ^ 2 = (1 + (-Ymat)) ^ 2 := by
          have hneg_eq : -1 + Ymat = -(1 + (-Ymat)) := by abel
          rw [hneg_eq, neg_sq]
        rw [← hneg_sq]
        simpa using hmat
      exact absurd (hinj h22) (by decide)
    have hab_cases : 2 ≤ a ∨ 2 ≤ b := by
      rcases hb with ⟨m, hm⟩
      omega
    rcases hab_cases with ha2 | hb2
    · let E : Matrix (Fin a) (Fin a) ℤ :=
        Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
      let g : ℕ → SpecialLinearGroup (Fin (a + b)) ℤ := fun k ↦
        ⟨(centBlockA E B k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
          rw [Matrix.det_submatrix_equiv_self]
          unfold centBlockA
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
          have htri : (1 + (2 * (k : ℤ)) • E).IsUpperTriangular := by
            intro i j hij
            have hne : i ≠ j := ne_of_gt hij
            have hnot : ¬ (i.1 = 0 ∧ j.1 = 1) := by
              rintro ⟨hi0, hj1⟩
              change j.1 < i.1 at hij
              omega
            simp [E, Matrix.one_apply_ne hne, hnot]
          rw [Matrix.det_of_isUpperTriangular htri]
          refine Finset.prod_eq_one ?_
          intro i _
          have hnot : ¬ (i.1 = 0 ∧ i.1 = 1) := by omega
          simp [E, hnot]⟩
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ hEq
        let u0 : Fin (a + b) := finSumFinEquiv (Sum.inl ⟨0, by omega⟩)
        let u1 : Fin (a + b) := finSumFinEquiv (Sum.inl ⟨1, by omega⟩)
        have hentry : (g k₁).val u0 u1 = (g k₂).val u0 u1 :=
          congrArg (fun x : SpecialLinearGroup (Fin (a + b)) ℤ ↦ x.val u0 u1) hEq
        have hval : ∀ k : ℕ, (g k).val u0 u1 = 2 * (k : ℤ) := by
          intro k
          change (centBlockA E B k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm u0 u1 =
            2 * (k : ℤ)
          rw [Matrix.submatrix_apply]
          dsimp only [u0, u1]
          rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
          unfold centBlockA
          have hne : (⟨0, by omega⟩ : Fin a) ≠ ⟨1, by omega⟩ := by
            intro h
            simp at h
          simp [E, Matrix.one_apply_ne hne]
        rw [hval k₁, hval k₂] at hentry
        omega
      have hg_comm : ∀ k : ℕ, g k * A * (g k)⁻¹ = A := by
        intro k
        rw [mul_inv_eq_iff_eq_mul]
        apply Subtype.ext
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
        dsimp [A]
        rw [coe_upperBlockSL, upperBlockMatrix_def, hX_zero, hY_zero, add_zero, add_zero]
        dsimp [g]
        rw [submatrix_finSumFinEquiv_mul, submatrix_finSumFinEquiv_mul]
        congr 1
        unfold centBlockA
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        congr 1
        · simp
        · rw [mat_add_mul, Matrix.one_mul, mat_smul_mul, Matrix.mul_neg, Matrix.mul_one,
            Matrix.one_mul, Matrix.mul_one,
            (by ring : 2 * (k : ℤ) = (k : ℤ) + (k : ℤ)), add_smul]
          abel
        · simp
        · simp
      exact Set.infinite_of_injective_forall_mem hg_inj hg_comm
    · let F : Matrix (Fin b) (Fin b) ℤ :=
        Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
      let g : ℕ → SpecialLinearGroup (Fin (a + b)) ℤ := fun k ↦
        ⟨(centBlockB B F k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
          rw [Matrix.det_submatrix_equiv_self]
          unfold centBlockB
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
          have htri : (1 + (2 * (k : ℤ)) • F).IsUpperTriangular := by
            intro i j hij
            have hne : i ≠ j := ne_of_gt hij
            have hnot : ¬ (i.1 = 0 ∧ j.1 = 1) := by
              rintro ⟨hi0, hj1⟩
              change j.1 < i.1 at hij
              omega
            simp [F, Matrix.one_apply_ne hne, hnot]
          rw [Matrix.det_of_isUpperTriangular htri]
          refine Finset.prod_eq_one ?_
          intro i _
          have hnot : ¬ (i.1 = 0 ∧ i.1 = 1) := by omega
          simp [F, hnot]⟩
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ hEq
        let v0 : Fin (a + b) := finSumFinEquiv (Sum.inr ⟨0, by omega⟩)
        let v1 : Fin (a + b) := finSumFinEquiv (Sum.inr ⟨1, by omega⟩)
        have hentry : (g k₁).val v0 v1 = (g k₂).val v0 v1 :=
          congrArg (fun x : SpecialLinearGroup (Fin (a + b)) ℤ ↦ x.val v0 v1) hEq
        have hval : ∀ k : ℕ, (g k).val v0 v1 = 2 * (k : ℤ) := by
          intro k
          change (centBlockB B F k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm v0 v1 =
            2 * (k : ℤ)
          rw [Matrix.submatrix_apply]
          dsimp only [v0, v1]
          rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
          unfold centBlockB
          have hne : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ := by
            intro h
            simp at h
          simp [F, Matrix.one_apply_ne hne]
        rw [hval k₁, hval k₂] at hentry
        omega
      have hg_comm : ∀ k : ℕ, g k * A * (g k)⁻¹ = A := by
        intro k
        rw [mul_inv_eq_iff_eq_mul]
        apply Subtype.ext
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
        dsimp [A]
        rw [coe_upperBlockSL, upperBlockMatrix_def, hX_zero, hY_zero, add_zero, add_zero]
        dsimp [g]
        rw [submatrix_finSumFinEquiv_mul, submatrix_finSumFinEquiv_mul]
        congr 1
        unfold centBlockB
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        congr 1
        · simp
        · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg,
            Matrix.one_mul, mat_mul_add, Matrix.mul_one, mat_mul_smul,
            (by ring : 2 * (k : ℤ) = (k : ℤ) + (k : ℤ)), add_smul]
          abel
        · simp
        · ext i j
          simp
      exact Set.infinite_of_injective_forall_mem hg_inj hg_comm
  · let Amat : Matrix (Fin (a + b)) (Fin (a + b)) ℤ := A.val
    have hA_tri : Amat.IsUpperTriangular :=
      isUpperTriangular_upperBlockMatrix B hX hY
    have hA_diag_sq : ∀ u : Fin (a + b), (Amat u u) ^ 2 = 1 := by
      intro u
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      rcases isStrictlyUpperTriangularInt_iff.mp hX with ⟨_, hXd⟩
      rcases isStrictlyUpperTriangularInt_iff.mp hY with ⟨_, hYd⟩
      dsimp [Amat, A]
      rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.submatrix_apply,
        finSumFinEquiv.symm_apply_apply]
      match su with
      | Sum.inl iu => simp [hXd iu]
      | Sum.inr ju => simp [hYd ju]
    let Z : Matrix (Fin (a + b)) (Fin (a + b)) ℤ := Amat ^ 2 - 1
    have hA2_tri : (Amat ^ 2).IsUpperTriangular := by
      intro u v huv
      rw [sq, Matrix.mul_apply]
      refine Finset.sum_eq_zero ?_
      intro w _
      rcases lt_or_ge w u with hwu | huw
      · rw [hA_tri hwu, zero_mul]
      · have hvw : v < w := lt_of_lt_of_le huv huw
        rw [hA_tri hvw, mul_zero]
    have hA2_diag : ∀ u : Fin (a + b), (Amat ^ 2) u u = 1 := by
      intro u
      rw [sq, Matrix.mul_apply, Finset.sum_eq_single u]
      · rw [← sq]
        exact hA_diag_sq u
      · intro w _ hwu
        rcases lt_or_gt_of_ne hwu with hlt | hgt
        · rw [hA_tri hlt, zero_mul]
        · rw [hA_tri hgt, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    have hZ_strict : IsStrictlyUpperTriangularInt Z := by
      refine isStrictlyUpperTriangularInt_iff.mpr ⟨?_, ?_⟩
      · intro u v huv
        have hne : u ≠ v := ne_of_gt huv
        simp [Z, hA2_tri huv, Matrix.one_apply_ne hne]
      · intro u
        simp [Z, hA2_diag u]
    have hZ_ne : Z ≠ 0 := by
      intro hZ0
      apply hA2
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_pow]
      exact sub_eq_zero.mp hZ0
    have h1Z : 1 + Z = Amat ^ 2 := by simp [Z]
    have hinj_mat := strictUpper_one_add_pow_injective hZ_strict hZ_ne
    let g : ℕ → SpecialLinearGroup (Fin (a + b)) ℤ := fun k ↦ (A ^ 2) ^ k
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hEq
      apply hinj_mat
      have hval := congrArg Subtype.val hEq
      simpa only [g, Amat, h1Z, SpecialLinearGroup.coe_pow] using hval
    have hg_comm : ∀ k : ℕ, g k * A * (g k)⁻¹ = A := by
      intro k
      dsimp [g]
      rw [← pow_mul]
      exact sl_pow_conj_self A (2 * k)
    exact Set.infinite_of_injective_forall_mem hg_inj hg_comm

/-- Refutation of Lemma B.1 (`lem:stabilizer-finite`, `main.tex` lines 522--524) for all
$a + b \ge 2$ with $b$ even: there does not exist even a single upper-block matrix whose
centralizer in $\mathrm{SL}_{a+b}(\mathbb{Z})$ is finite. -/
theorem not_literal_lem_stabilizer_finite {a b : ℕ} (hn : 2 ≤ a + b) (hb : Even b) :
    ¬ ∃ (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
        (B : Matrix (Fin a) (Fin b) ℤ)
        (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y),
        {g : SpecialLinearGroup (Fin (a + b)) ℤ |
          g * upperBlockSL hb X Y B hX hY * g⁻¹ = upperBlockSL hb X Y B hX hY}.Finite := by
  rintro ⟨X, Y, B, hX, hY, hFin⟩
  exact upperBlock_centralizer_infinite hn hb X Y B hX hY hFin

/-- Non-vacuity producer for `lem:stabilizer-finite`: the parameter space of upper-block matrices
in $\mathrm{SL}_{a+b}(\mathbb{Z})$ is always inhabited for $b$ even. -/
theorem upperBlock_inhabited {a b : ℕ} (hb : Even b) :
    ∃ (X : Matrix (Fin a) (Fin a) ℤ) (Y : Matrix (Fin b) (Fin b) ℤ)
      (B : Matrix (Fin a) (Fin b) ℤ)
      (hX : IsStrictlyUpperTriangularInt X) (hY : IsStrictlyUpperTriangularInt Y),
      ((upperBlockSL hb X Y B hX hY : SpecialLinearGroup (Fin (a + b)) ℤ) :
        Matrix (Fin (a + b)) (Fin (a + b)) ℤ).charpoly = splitTwoEigenPoly a b :=
  ⟨0, 0, 0, isStrictlyUpperTriangularInt_zero _, isStrictlyUpperTriangularInt_zero _,
    charpoly_upperBlockMatrix 0
      (isStrictlyUpperTriangularInt_zero _) (isStrictlyUpperTriangularInt_zero _)⟩

/-- Refutation of Proposition B.2 (`prop:crude-vs-reduced`, `main.tex` lines 532--538) for all
$n \ge 2$, $a + b = n$, and $b$ even: the difference
$N_p(H) - (2H + 1)^{\binom{n}{2}}$ is not $O\bigl(H^{\binom{n}{2} - 1}\bigr)$ as $H \to \infty$. -/
theorem not_literal_prop_crude_vs_reduced {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) :
    ¬ ((fun H : ℝ ↦
          (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) - (2 * H + 1) ^ n.choose 2) =O[atTop]
        fun H : ℝ ↦ H ^ (n.choose 2 - 1)) := by
  intro hDiff
  have hSub_le_Pow :
      (fun H : ℝ ↦ H ^ (n.choose 2 - 1)) =O[atTop] fun H : ℝ ↦ H ^ n.choose 2 := by
    rw [Asymptotics.isBigO_iff']
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH1
    have hnn : 0 ≤ H := by linarith
    rw [Real.norm_of_nonneg (pow_nonneg hnn _), Real.norm_of_nonneg (pow_nonneg hnn _), one_mul]
    exact pow_le_pow_right₀ hH1 (Nat.sub_le _ _)
  have hDiff_pow :
      (fun H : ℝ ↦
        (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) - (2 * H + 1) ^ n.choose 2) =O[atTop]
          fun H : ℝ ↦ H ^ n.choose 2 :=
    hDiff.trans hSub_le_Pow
  have hCrude_pow :
      (fun H : ℝ ↦ (2 * H + 1) ^ n.choose 2) =O[atTop] fun H : ℝ ↦ H ^ n.choose 2 := by
    rw [Asymptotics.isBigO_iff']
    refine ⟨(3 : ℝ) ^ n.choose 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH1
    have hnn : 0 ≤ H := by linarith
    have h2H1_nn : 0 ≤ 2 * H + 1 := by linarith
    have h2H1_le : 2 * H + 1 ≤ 3 * H := by linarith
    rw [Real.norm_of_nonneg (pow_nonneg h2H1_nn _), Real.norm_of_nonneg (pow_nonneg hnn _),
      ← mul_pow]
    exact pow_le_pow_left₀ h2H1_nn h2H1_le _
  have hSum := hDiff_pow.add hCrude_pow
  have hCount_pow :
      (fun H : ℝ ↦ (charpolyCount n (splitTwoEigenPoly a b) H : ℝ)) =O[atTop]
        fun H : ℝ ↦ H ^ n.choose 2 := by
    simpa only [sub_add_cancel] using hSum
  exact not_isBigO_splitTwoEigen_count hn hab hb hCount_pow

end Papers.arxiv_2507_15129
