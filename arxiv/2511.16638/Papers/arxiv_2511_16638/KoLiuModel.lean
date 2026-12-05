module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16638.Defs

/-!
# Ko–Liu Corner-Swap Model and Heisenberg Specialization

Formalization in Lean with standard axioms of the Ko–Liu corner subring $\Omega_n(R)$, the
corner-swap additive map $\nu_a$ on the non-unital ring `Matrix.strictlyUpperSubring n R`
($n \ge 3$), central scalar multiplication and Ko–Liu form, restriction to the Heisenberg
algebra `Matrix.heisenbergSubalgebra n F`, and a concrete counterexample over $\mathbb{Q}$ at
$n = 4$ to the typographical matrix-unit subscript printed in the source display.

## Main declarations

- **Corner subring $\Omega_n(R)$ and corner-swap map $\nu_a$**: `IsKoLiuOmega`,
  `koLiuOmegaSubring`, `mem_koLiuOmegaSubring_iff`, `koLiuNuMatrix`, `koLiuNu`,
  `coe_koLiuNu_eq_strictUpperUnit`, `koLiuNu_commute`, `isAdditiveCommutingMap_koLiuNu`
- **Central scalar multiplication and Ko–Liu form**: `strictUpperCentralMul`, `HasKoLiuForm`,
  `HasKoLiuForm.isCommutingMap`
- **Restriction to the Heisenberg algebra $\mathcal{H}_n(F)$**: `heisenbergKoLiuNu`,
  `heisenbergKoLiuNu_eq_smul_eRow_add_eCol`, `HasHeisenbergKoLiuForm`,
  `HasLinearHeisenbergKoLiuForm`, `hasHeisenbergKoLiuForm_toAddMonoidHom_iff`
- **Literal printed subscript analysis**: `koLiuLiteralNuMatrix`,
  `koLiuLiteral_second_term_eq_zero`, `koLiuLiteralNuMatrix_eq_single`,
  `exists_commuting_strictUpper_four_rat_not_literal_koLiu`

## Source correspondence

- `heisenberg3.tex`:
  - Section 1, Theorem 1.1 (`\label{koliu}`, lines 74–80) — `koLiuOmegaSubring`, `koLiuNu`,
    `HasKoLiuForm`
  - Section 2, Examples 2.1–2.2 (`\label{hn1}`, lines 113–122) —
    `heisenbergKoLiuNu`, `HasHeisenbergKoLiuForm`, `HasLinearHeisenbergKoLiuForm`

## Formalization notes

- Section 1, Theorem 1.1 (`\label{koliu}`, line 78 of `arXiv:2511.16638v1`) prints the corner-swap
  map as $\nu(X) = e_{1,1} X a e_{2,n-1} + e_{2,n} a X e_{n,n}$ instead of
  $\nu(X) = e_{1,1} X a e_{2,n-1} + e_{2,n-1} a X e_{n,n}$ (as in Ko and Liu, 2023, Theorem 1.1,
  and consistent with Example 2.1, line 114). Because $X_{n,n} = 0$ for every
  $X \in \mathcal{N}_n(R)$, the literal second summand $e_{2,n} a X e_{n,n}$ vanishes identically
  (`koLiuLiteral_second_term_eq_zero`), and
  `exists_commuting_strictUpper_four_rat_not_literal_koLiu` exhibits a $\mathbb{Q}$-linear
  commuting map on `Matrix.strictlyUpperSubring 4 ℚ` not representable using the literal
  expression.
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

section MatrixSingleHelpers

/-- Entrywise evaluation of left multiplication by a single-entry matrix `Matrix.single p q r`. -/
theorem single_mul_apply {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (p q : Fin n) (r : R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.single p q r * M) i j = if i = p then r * M q j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    simp only [↓reduceIte]
    refine (Finset.sum_eq_single q ?_ ?_).trans (by rw [Matrix.single_apply_same])
    · intro k _ hkq
      rw [Matrix.single_apply_of_col_ne _ _ hkq.symm, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ q) hnot
  · simp only [hip, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.single_apply_of_row_ne (Ne.symm hip), zero_mul]

/-- Entrywise evaluation of right multiplication by a single-entry matrix `Matrix.single p q r`. -/
theorem mul_single_apply {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (p q : Fin n) (r : R) (i j : Fin n) :
    (M * Matrix.single p q r) i j = if j = q then M i p * r else 0 := by
  rw [Matrix.mul_apply]
  by_cases hjq : j = q
  · subst hjq
    simp only [↓reduceIte]
    refine (Finset.sum_eq_single p ?_ ?_).trans (by rw [Matrix.single_apply_same])
    · intro k _ hkp
      rw [Matrix.single_apply_of_row_ne hkp.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ p) hnot
  · simp only [hjq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hjq), mul_zero]

end MatrixSingleHelpers

section KoLiuCornerAndModel

/-- Support predicate for the Ko–Liu corner subring $\Omega_n(R) \subseteq \mathcal{N}_n(R)$
(`3 ≤ n`): every entry outside `(0, n - 2)`, `(1, n - 1)`, and `(0, n - 1)` vanishes. -/
def IsKoLiuOmega {n : ℕ} {R : Type*} [NonUnitalRing R] (_hn : 3 ≤ n)
    (X : Matrix.strictlyUpperSubring n R) : Prop :=
  ∀ i j : Fin n,
    ¬((i.1 = 0 ∧ j.1 + 2 = n) ∨ (i.1 = 1 ∧ j.1 + 1 = n) ∨ (i.1 = 0 ∧ j.1 + 1 = n)) →
      X.1 i j = 0

theorem isKoLiuOmega_def {n : ℕ} {R : Type*} [NonUnitalRing R] (hn : 3 ≤ n)
    (X : Matrix.strictlyUpperSubring n R) :
    IsKoLiuOmega hn X =
      ∀ i j : Fin n,
        ¬((i.1 = 0 ∧ j.1 + 2 = n) ∨ (i.1 = 1 ∧ j.1 + 1 = n) ∨ (i.1 = 0 ∧ j.1 + 1 = n)) →
          X.1 i j = 0 := by
  unfold IsKoLiuOmega; rfl

@[simp, grind =]
theorem isKoLiuOmega_iff {n : ℕ} {R : Type*} [NonUnitalRing R] {hn : 3 ≤ n}
    {X : Matrix.strictlyUpperSubring n R} :
    IsKoLiuOmega hn X ↔
      ∀ i j : Fin n,
        ¬((i.1 = 0 ∧ j.1 + 2 = n) ∨ (i.1 = 1 ∧ j.1 + 1 = n) ∨ (i.1 = 0 ∧ j.1 + 1 = n)) →
          X.1 i j = 0 := by
  rw [isKoLiuOmega_def]

/-- The zero strictly upper triangular matrix satisfies `IsKoLiuOmega`. -/
theorem isKoLiuOmega_zero {n : ℕ} {R : Type*} [NonUnitalRing R] (hn : 3 ≤ n) :
    IsKoLiuOmega hn (0 : Matrix.strictlyUpperSubring n R) :=
  isKoLiuOmega_iff.mpr fun _ _ _ ↦ rfl

/-- `IsKoLiuOmega` is closed under addition. -/
theorem IsKoLiuOmega.add {n : ℕ} {R : Type*} [NonUnitalRing R] {hn : 3 ≤ n}
    {X Y : Matrix.strictlyUpperSubring n R} (hX : IsKoLiuOmega hn X) (hY : IsKoLiuOmega hn Y) :
    IsKoLiuOmega hn (X + Y) :=
  isKoLiuOmega_iff.mpr fun i j h ↦ by
    change (X.1 + Y.1) i j = 0
    rw [Matrix.add_apply, isKoLiuOmega_iff.mp hX i j h, isKoLiuOmega_iff.mp hY i j h, add_zero]

/-- `IsKoLiuOmega` is closed under negation. -/
theorem IsKoLiuOmega.neg {n : ℕ} {R : Type*} [NonUnitalRing R] {hn : 3 ≤ n}
    {X : Matrix.strictlyUpperSubring n R} (hX : IsKoLiuOmega hn X) :
    IsKoLiuOmega hn (-X) :=
  isKoLiuOmega_iff.mpr fun i j h ↦ by
    change (-X.1) i j = 0
    rw [Matrix.neg_apply, isKoLiuOmega_iff.mp hX i j h, neg_zero]

/-- `IsKoLiuOmega` is closed under subtraction. -/
theorem IsKoLiuOmega.sub {n : ℕ} {R : Type*} [NonUnitalRing R] {hn : 3 ≤ n}
    {X Y : Matrix.strictlyUpperSubring n R} (hX : IsKoLiuOmega hn X) (hY : IsKoLiuOmega hn Y) :
    IsKoLiuOmega hn (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-- Any product of two elements satisfying `IsKoLiuOmega` vanishes outside `(0, n - 1)`. -/
theorem IsKoLiuOmega.mul_apply_eq_zero_of_not_corner {n : ℕ} {R : Type*} [NonUnitalRing R]
    {hn : 3 ≤ n} {X Y : Matrix.strictlyUpperSubring n R} (hX : IsKoLiuOmega hn X)
    (hY : IsKoLiuOmega hn Y) {i j : Fin n} (h : ¬(i.1 = 0 ∧ j.1 + 1 = n)) :
    (X * Y).1 i j = 0 := by
  change (X.1 * Y.1) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkY : (k.1 = 0 ∧ j.1 + 2 = n) ∨ (k.1 = 1 ∧ j.1 + 1 = n) ∨ (k.1 = 0 ∧ j.1 + 1 = n)
  · have hkX : ¬((i.1 = 0 ∧ k.1 + 2 = n) ∨ (i.1 = 1 ∧ k.1 + 1 = n) ∨
        (i.1 = 0 ∧ k.1 + 1 = n)) := by omega
    rw [isKoLiuOmega_iff.mp hX i k hkX, zero_mul]
  · rw [isKoLiuOmega_iff.mp hY k j hkY, mul_zero]

/-- `IsKoLiuOmega` is closed under multiplication for all `3 ≤ n` (including `n = 3`). -/
theorem IsKoLiuOmega.mul {n : ℕ} {R : Type*} [NonUnitalRing R] {hn : 3 ≤ n}
    {X Y : Matrix.strictlyUpperSubring n R} (hX : IsKoLiuOmega hn X) (hY : IsKoLiuOmega hn Y) :
    IsKoLiuOmega hn (X * Y) :=
  isKoLiuOmega_iff.mpr fun _ _ h ↦
    hX.mul_apply_eq_zero_of_not_corner hY fun hc ↦ h (Or.inr (Or.inr hc))

/-- The Ko–Liu corner non-unital subring $\Omega_n(R) \subseteq \mathcal{N}_n(R)$ (`3 ≤ n`),
spanned by positions `(0, n - 2)`, `(1, n - 1)`, and `(0, n - 1)`. -/
def koLiuOmegaSubring (n : ℕ) (R : Type*) [NonUnitalRing R] (hn : 3 ≤ n) :
    NonUnitalSubring (Matrix.strictlyUpperSubring n R) where
  carrier := {X | IsKoLiuOmega hn X}
  mul_mem' hX hY := IsKoLiuOmega.mul (hn := hn) hX hY
  add_mem' hX hY := IsKoLiuOmega.add (hn := hn) hX hY
  zero_mem' := isKoLiuOmega_zero hn
  neg_mem' hX := IsKoLiuOmega.neg (hn := hn) hX

@[simp, grind =]
theorem mem_koLiuOmegaSubring_iff {n : ℕ} {R : Type*} [NonUnitalRing R]
    {hn : 3 ≤ n} {X : Matrix.strictlyUpperSubring n R} :
    X ∈ koLiuOmegaSubring n R hn ↔ IsKoLiuOmega hn X := by
  unfold koLiuOmegaSubring; rfl

/-- For `4 ≤ n`, `koLiuOmegaSubring n R hn` has trivial multiplication (`X * Y = 0`). -/
theorem koLiuOmega_mul_eq_zero_of_four_le {n : ℕ} {R : Type*} [NonUnitalRing R] (hn : 3 ≤ n)
    (hn4 : 4 ≤ n) (X Y : koLiuOmegaSubring n R hn) : X * Y = 0 := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  change (X.1.1 * Y.1.1) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkY : (k.1 = 0 ∧ j.1 + 2 = n) ∨ (k.1 = 1 ∧ j.1 + 1 = n) ∨ (k.1 = 0 ∧ j.1 + 1 = n)
  · have hkX : ¬((i.1 = 0 ∧ k.1 + 2 = n) ∨ (i.1 = 1 ∧ k.1 + 1 = n) ∨
        (i.1 = 0 ∧ k.1 + 1 = n)) := by omega
    rw [isKoLiuOmega_iff.mp (mem_koLiuOmegaSubring_iff.mp X.2) i k hkX, zero_mul]
  · rw [isKoLiuOmega_iff.mp (mem_koLiuOmegaSubring_iff.mp Y.2) k j hkY, mul_zero]

/-- Underlying $n \times n$ matrix $e_{1,1} X a e_{2,n-1} + e_{2,n-1} a X e_{n,n}$ of the
Ko–Liu corner-swap map (`3 ≤ n`). -/
def koLiuNuMatrix {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) : Matrix (Fin n) (Fin n) R :=
  Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * X.1 *
      Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
    Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a * X.1 *
      Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1

theorem koLiuNuMatrix_def {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    koLiuNuMatrix hn a X =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * X.1 *
          Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
        Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a * X.1 *
          Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 := by
  unfold koLiuNuMatrix; rfl

/-- Explicit two-unit expansion of `koLiuNuMatrix hn a X`. -/
theorem koLiuNuMatrix_eq_single_add_single {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    koLiuNuMatrix hn a X =
      Matrix.single ⟨0, by omega⟩ ⟨n - 2, by omega⟩
          (X.1 ⟨0, by omega⟩ ⟨1, by omega⟩ * a) +
        Matrix.single ⟨1, by omega⟩ ⟨n - 1, by omega⟩
          (a * X.1 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := by
  ext i j
  simp only [koLiuNuMatrix_def, Matrix.add_apply, mul_single_apply, single_mul_apply,
    Matrix.single_apply]
  congr 1 <;> split_ifs <;> simp_all

/-- `koLiuNuMatrix hn a X` is strictly upper triangular (`3 ≤ n`). -/
theorem isStrictUpperTriangular_koLiuNuMatrix {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    (koLiuNuMatrix hn a X).IsStrictlyUpperTriangular := by
  rw [koLiuNuMatrix_eq_single_add_single]
  exact (Matrix.isStrictlyBlockTriangular_single (Fin.lt_def.mpr (by simp; omega)) _).add
    (Matrix.isStrictlyBlockTriangular_single (Fin.lt_def.mpr (by simp; omega)) _)

/-- `koLiuNuMatrix hn a X` lies in the Ko–Liu corner subring $\Omega_n(R)$. -/
theorem isKoLiuOmega_koLiuNuMatrix {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    IsKoLiuOmega hn ⟨koLiuNuMatrix hn a X,
      Matrix.mem_strictlyUpperSubring_iff.mpr (isStrictUpperTriangular_koLiuNuMatrix hn a X)⟩ := by
  rw [isKoLiuOmega_iff]
  intro i j h
  change koLiuNuMatrix hn a X i j = 0
  rw [koLiuNuMatrix_eq_single_add_single, Matrix.add_apply, Matrix.single_apply_of_ne,
    Matrix.single_apply_of_ne, add_zero]
  · rintro ⟨h1, h2⟩
    exact h (Or.inr (Or.inl ⟨by simpa using congrArg Fin.val h1.symm,
      by have := congrArg Fin.val h2.symm; simp at this; omega⟩))
  · rintro ⟨h1, h2⟩
    exact h (Or.inl ⟨by simpa using congrArg Fin.val h1.symm,
      by have := congrArg Fin.val h2.symm; simp at this; omega⟩)

/-- The Ko–Liu corner-swap additive homomorphism $\nu_a : \mathcal{N}_n(R) \to \Omega_n(R)$
(`3 ≤ n`, `a : R`) with underlying matrix
$e_{1,1} X a e_{2,n-1} + e_{2,n-1} a X e_{n,n}$. -/
def koLiuNu {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R) :
    Matrix.strictlyUpperSubring n R →+ koLiuOmegaSubring n R hn where
  toFun X :=
    ⟨⟨koLiuNuMatrix hn a X,
        Matrix.mem_strictlyUpperSubring_iff.mpr (isStrictUpperTriangular_koLiuNuMatrix hn a X)⟩,
      mem_koLiuOmegaSubring_iff.mpr (isKoLiuOmega_koLiuNuMatrix hn a X)⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    change koLiuNuMatrix hn a 0 = 0
    simp [koLiuNuMatrix_def]
  map_add' X Y := by
    apply Subtype.ext; apply Subtype.ext
    change koLiuNuMatrix hn a (X + Y) = koLiuNuMatrix hn a X + koLiuNuMatrix hn a Y
    simp only [koLiuNuMatrix_def]
    change Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * (X.1 + Y.1) *
        Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
      Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a * (X.1 + Y.1) *
        Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 = _
    simp only [mul_add, add_mul]
    abel

@[simp, grind =]
theorem coe_koLiuNu_matrix {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    ((koLiuNu hn a X : Matrix.strictlyUpperSubring n R) : Matrix (Fin n) (Fin n) R) =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * X.1 *
          Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
        Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a * X.1 *
          Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 := by
  unfold koLiuNu koLiuNuMatrix; rfl

/-- Explicit `Matrix.strictlyUpperUnit` expansion of `koLiuNu hn a X` in
`Matrix.strictlyUpperSubring n R`. -/
theorem coe_koLiuNu_eq_strictUpperUnit {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) =
      Matrix.strictlyUpperUnit
          (show (⟨0, by omega⟩ : Fin n) < ⟨n - 2, by omega⟩ from
            Fin.lt_def.mpr (by simp; omega))
          (X.1 ⟨0, by omega⟩ ⟨1, by omega⟩ * a) +
        Matrix.strictlyUpperUnit
          (show (⟨1, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ from
            Fin.lt_def.mpr (by simp; omega))
          (a * X.1 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := by
  apply Subtype.ext
  change koLiuNuMatrix hn a X = _
  rw [koLiuNuMatrix_eq_single_add_single, NonUnitalSubsemiring.coe_add,
    Matrix.coe_strictlyUpperUnit, Matrix.coe_strictlyUpperUnit]

/-- Entrywise evaluation of `koLiuNu hn a X` (`3 ≤ n`). -/
theorem koLiuNu_apply_entry {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) (i j : Fin n) :
    (koLiuNu hn a X : Matrix.strictlyUpperSubring n R).1 i j =
      (if i = ⟨0, by omega⟩ ∧ j = ⟨n - 2, by omega⟩ then
          X.1 ⟨0, by omega⟩ ⟨1, by omega⟩ * a else 0) +
        (if i = ⟨1, by omega⟩ ∧ j = ⟨n - 1, by omega⟩ then
          a * X.1 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ else 0) := by
  rw [coe_koLiuNu_eq_strictUpperUnit]
  rw [NonUnitalSubsemiring.coe_add, Matrix.add_apply, Matrix.coe_strictlyUpperUnit,
    Matrix.coe_strictlyUpperUnit, Matrix.single_apply, Matrix.single_apply]
  congr 1 <;> split_ifs with h1 h2 h2 <;> tauto

/-- For every `a : R` (including non-central `a` in a non-commutative ring `R`) and every
`X : Matrix.strictlyUpperSubring n R`, `koLiuNu hn a X` commutes with `X`. -/
theorem koLiuNu_commute {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) * X =
      X * (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zn2 : Fin n := ⟨n - 2, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hX := Matrix.isStrictlyUpperTriangular_iff_le.mp
    (Matrix.mem_strictlyUpperSubring_iff.mp X.2)
  apply Subtype.ext; ext i j
  change ((koLiuNu hn a X : Matrix.strictlyUpperSubring n R).1 * X.1) i j =
    (X.1 * (koLiuNu hn a X : Matrix.strictlyUpperSubring n R).1) i j
  rw [coe_koLiuNu_eq_strictUpperUnit]
  rw [NonUnitalSubsemiring.coe_add, Matrix.coe_strictlyUpperUnit, Matrix.coe_strictlyUpperUnit,
    add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, single_mul_apply, single_mul_apply,
    mul_single_apply, mul_single_apply]
  have hlast : X.1 zn1 j = 0 := hX (Fin.le_def.mpr (by have := j.isLt; simp [zn1]; omega))
  have hfirst : X.1 i z0 = 0 := hX (Fin.le_def.mpr (by simp [z0]))
  have hzn2 : X.1 zn2 j = if j = zn1 then X.1 zn2 zn1 else 0 := by
    split_ifs with hj
    · rw [hj]
    · exact hX (Fin.le_def.mpr (by
        have := j.isLt
        have : j.1 ≠ n - 1 := fun hc ↦ hj (Fin.ext (by simp [zn1]; omega))
        dsimp [zn2]; omega))
  have hz1 : X.1 i z1 = if i = z0 then X.1 z0 z1 else 0 := by
    split_ifs with hi
    · rw [hi]
    · exact hX (Fin.le_def.mpr (by
        have : i.1 ≠ 0 := fun hc ↦ hi (Fin.ext hc)
        dsimp [z1]; omega))
  rw [hlast, mul_zero, ite_id, add_zero, hfirst, zero_mul, ite_id, zero_add, hzn2, hz1]
  dsimp only [z0, z1, zn2, zn1]
  split_ifs <;> simp [mul_assoc]

/-- `koLiuNu hn a` composed with the subtype inclusion into `Matrix.strictlyUpperSubring n R` is
an additive commuting map for every `a : R`. -/
theorem isAdditiveCommutingMap_koLiuNu {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R) :
    ({ toFun := fun Y : koLiuOmegaSubring n R hn ↦ (Y : Matrix.strictlyUpperSubring n R)
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl :
       koLiuOmegaSubring n R hn →+ Matrix.strictlyUpperSubring n R }.comp
      (koLiuNu hn a)).IsCommutingMap :=
  AddMonoidHom.isCommutingMap_iff_mul_eq.mpr fun X ↦ koLiuNu_commute hn a X

/-- Entrywise left multiplication by a central scalar `c : Subring.center R` on
`Matrix.strictlyUpperSubring n R`. -/
def strictUpperCentralMul {n : ℕ} {R : Type*} [Ring R] (c : Subring.center R) :
    Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R where
  toFun X := ⟨(c : R) • X.1,
    Matrix.mem_strictlyUpperSubring_iff.mpr
      ((Matrix.mem_strictlyUpperSubring_iff.mp X.2).smul (c : R))⟩
  map_zero' := Subtype.ext (smul_zero (c : R))
  map_add' X Y := Subtype.ext (smul_add (c : R) X.1 Y.1)

@[simp, grind =]
theorem coe_strictUpperCentralMul_apply {n : ℕ} {R : Type*} [Ring R]
    (c : Subring.center R) (X : Matrix.strictlyUpperSubring n R) :
    (strictUpperCentralMul c X : Matrix (Fin n) (Fin n) R) = (c : R) • X.1 := by
  unfold strictUpperCentralMul; rfl

/-- Entrywise formula for `strictUpperCentralMul c X`. -/
theorem strictUpperCentralMul_apply_entry {n : ℕ} {R : Type*} [Ring R] (c : Subring.center R)
    (X : Matrix.strictlyUpperSubring n R) (i j : Fin n) :
    (strictUpperCentralMul c X).1 i j = (c : R) * X.1 i j := by
  unfold strictUpperCentralMul; rfl

/-- Compatibility of `strictUpperCentralMul c` with multiplication in
`Matrix.strictlyUpperSubring n R`. -/
theorem strictUpperCentralMul_mul_comm {n : ℕ} {R : Type*} [Ring R] (c : Subring.center R)
    (X Y : Matrix.strictlyUpperSubring n R) :
    strictUpperCentralMul c X * Y = X * strictUpperCentralMul c Y := by
  apply Subtype.ext; ext i j
  change (((c : R) • X.1) * Y.1) i j = (X.1 * ((c : R) • Y.1)) i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (Subring.mem_center_iff.mp c.2 (X.1 i k)), mul_assoc]

/-- Left multiplication by a central scalar `c : Subring.center R` is an additive commuting map on
`Matrix.strictlyUpperSubring n R`. -/
theorem isAdditiveCommutingMap_strictUpperCentralMul {n : ℕ} {R : Type*} [Ring R]
    (c : Subring.center R) :
    (strictUpperCentralMul (n := n) c).IsCommutingMap :=
  AddMonoidHom.isCommutingMap_iff_mul_eq.mpr fun X ↦ strictUpperCentralMul_mul_comm c X X

/-- An additive map `f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R`
(`3 ≤ n`) has *Ko–Liu form* if `f X = c • X + μ X + ν_a X` for some `c ∈ Z(R)`, `a : R`, and
additive `μ` taking values in `NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)`. -/
def HasKoLiuForm {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    (f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R) : Prop :=
  ∃ (c : Subring.center R) (a : R)
    (μ : Matrix.strictlyUpperSubring n R →+
      NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)),
    ∀ X : Matrix.strictlyUpperSubring n R,
      f X = strictUpperCentralMul c X + (μ X : Matrix.strictlyUpperSubring n R) +
        (koLiuNu hn a X : Matrix.strictlyUpperSubring n R)

theorem hasKoLiuForm_def {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    (f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R) :
    HasKoLiuForm hn f =
      ∃ (c : Subring.center R) (a : R)
        (μ : Matrix.strictlyUpperSubring n R →+
          NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)),
        ∀ X : Matrix.strictlyUpperSubring n R,
          f X = strictUpperCentralMul c X + (μ X : Matrix.strictlyUpperSubring n R) +
            (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) := by
  unfold HasKoLiuForm; rfl

@[simp, grind =]
theorem hasKoLiuForm_iff {n : ℕ} {R : Type*} [Ring R] {hn : 3 ≤ n}
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R} :
    HasKoLiuForm hn f ↔
      ∃ (c : Subring.center R) (a : R)
        (μ : Matrix.strictlyUpperSubring n R →+
          NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)),
        ∀ X : Matrix.strictlyUpperSubring n R,
          f X = strictUpperCentralMul c X + (μ X : Matrix.strictlyUpperSubring n R) +
            (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) := by
  rw [hasKoLiuForm_def]

/-- Sufficiency of Ko–Liu form: every additive map in `HasKoLiuForm` is commuting. -/
theorem HasKoLiuForm.isCommutingMap {n : ℕ} {R : Type*} [Ring R] {hn : 3 ≤ n}
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : HasKoLiuForm hn f) : f.IsCommutingMap := by
  rcases hasKoLiuForm_iff.mp hf with ⟨c, a, μ, h⟩
  have hμ : ({ toFun := fun Y : NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) ↦
                 (Y : Matrix.strictlyUpperSubring n R)
               map_zero' := rfl
               map_add' := fun _ _ ↦ rfl :
               NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) →+
                 Matrix.strictlyUpperSubring n R }.comp μ).IsCommutingMap :=
    AddMonoidHom.isCommutingMap_iff_mul_eq.mpr fun X ↦
      (NonUnitalSubring.mem_center_iff.mp (μ X).2 X).symm
  have hsum := ((isAdditiveCommutingMap_strictUpperCentralMul c).add hμ).add
    (isAdditiveCommutingMap_koLiuNu hn a)
  rw [AddMonoidHom.isCommutingMap_iff_mul_eq]
  intro X
  rw [h X]
  exact hsum.mul_eq X

end KoLiuCornerAndModel

section HeisenbergSpecialization

/-- Every image `(koLiuNu hn a X : Matrix.strictlyUpperSubring n R).1` is a Heisenberg matrix. -/
theorem isHeisenbergMatrix_koLiuNu {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    (koLiuNu hn a X : Matrix.strictlyUpperSubring n R).1.IsHeisenbergMatrix := by
  change (koLiuNuMatrix hn a X).IsHeisenbergMatrix
  rw [koLiuNuMatrix_eq_single_add_single]
  exact (Matrix.isHeisenbergMatrix_single
    (show (⟨0, by omega⟩ : Fin n) < ⟨n - 2, by omega⟩ from Fin.lt_def.mpr (by simp; omega))
    (Or.inl rfl) _).add
    (Matrix.isHeisenbergMatrix_single
      (show (⟨1, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega))
      (Or.inr (by simp; omega)) _)

/-- Canonical non-unital ring inclusion
`Matrix.heisenbergSubalgebra n F →ₙ+* Matrix.strictlyUpperSubring n F`. -/
def heisenbergToStrictUpperSubring (n : ℕ) (F : Type*) [CommRing F] :
    Matrix.heisenbergSubalgebra n F →ₙ+* Matrix.strictlyUpperSubring n F where
  toFun X := ⟨X.1, Matrix.mem_strictlyUpperSubring_iff.mpr
    (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).1⟩
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem coe_heisenbergToStrictUpperSubring {n : ℕ} {F : Type*} [CommRing F]
    (X : Matrix.heisenbergSubalgebra n F) :
    (heisenbergToStrictUpperSubring n F X : Matrix (Fin n) (Fin n) F) = X.1 := by
  unfold heisenbergToStrictUpperSubring; rfl

/-- Restriction of the Ko–Liu corner-swap map $\nu_a$ to an `F`-linear endomorphism of the
Heisenberg algebra $\mathcal{H}_n(F)$ (`3 ≤ n`). -/
def heisenbergKoLiuNu {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    ⟨(koLiuNu hn a (heisenbergToStrictUpperSubring n F X) : Matrix.strictlyUpperSubring n F).1,
      Matrix.mem_heisenbergSubalgebra_iff.mpr
        (isHeisenbergMatrix_koLiuNu hn a (heisenbergToStrictUpperSubring n F X))⟩
  map_add' X Y := Subtype.ext <| by
    have h := congrArg (fun Z : koLiuOmegaSubring n F hn ↦ Z.1.1)
      (map_add (koLiuNu hn a) (heisenbergToStrictUpperSubring n F X)
        (heisenbergToStrictUpperSubring n F Y))
    exact h
  map_smul' r X := Subtype.ext <| by
    change koLiuNuMatrix hn a (heisenbergToStrictUpperSubring n F (r • X)) =
      r • koLiuNuMatrix hn a (heisenbergToStrictUpperSubring n F X)
    rw [koLiuNuMatrix_eq_single_add_single, koLiuNuMatrix_eq_single_add_single]
    ext i j
    simp only [coe_heisenbergToStrictUpperSubring, NonUnitalSubalgebra.coe_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp, grind =]
theorem coe_heisenbergKoLiuNu_apply {n : ℕ} {F : Type*} [CommRing F]
    (hn : 3 ≤ n) (a : F) (X : Matrix.heisenbergSubalgebra n F) :
    (heisenbergKoLiuNu hn a X : Matrix.heisenbergSubalgebra n F).1 =
      (koLiuNu hn a (heisenbergToStrictUpperSubring n F X) :
        Matrix.strictlyUpperSubring n F).1 := by
  unfold heisenbergKoLiuNu; rfl

/-- Basis expansion `heisenbergKoLiuNu hn a X = (a * X_{0,1}) • Matrix.heisenbergRowUnit (n - 2) +
(a * X_{n-2, n-1}) • Matrix.heisenbergColUnit 1` on `Matrix.heisenbergSubalgebra n F`. -/
theorem heisenbergKoLiuNu_eq_smul_eRow_add_eCol {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : F) (X : Matrix.heisenbergSubalgebra n F) :
    heisenbergKoLiuNu hn a X =
      (a * X.1 ⟨0, by omega⟩ ⟨1, by omega⟩) •
          Matrix.heisenbergRowUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
            (by simp; omega : 0 < (⟨n - 2, by omega⟩ : Fin n).1 ∧
              (⟨n - 2, by omega⟩ : Fin n).1 + 1 < n)) +
        (a * X.1 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) •
          Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
            (by simp; omega : 0 < (⟨1, by omega⟩ : Fin n).1 ∧
              (⟨1, by omega⟩ : Fin n).1 + 1 < n)) := by
  apply Subtype.ext
  change koLiuNuMatrix hn a (heisenbergToStrictUpperSubring n F X) = _
  rw [koLiuNuMatrix_eq_single_add_single, NonUnitalSubalgebra.coe_add,
    NonUnitalSubalgebra.coe_smul, NonUnitalSubalgebra.coe_smul,
    Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit]
  ext i j
  simp only [coe_heisenbergToStrictUpperSubring, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `heisenbergKoLiuNu hn a` is a commuting `F`-linear map on `Matrix.heisenbergSubalgebra n F`. -/
theorem isCommutingMap_heisenbergKoLiuNu {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F) :
    NonAssocRing.IsCommutingMap (heisenbergKoLiuNu hn a) := by
  rw [NonAssocRing.isCommutingMap_iff]
  intro X
  apply Subtype.ext
  change (heisenbergKoLiuNu hn a X).1 * X.1 = X.1 * (heisenbergKoLiuNu hn a X).1
  rw [coe_heisenbergKoLiuNu_apply]
  exact congrArg Subtype.val (koLiuNu_commute hn a (heisenbergToStrictUpperSubring n F X))

/-- `heisenbergKoLiuNu hn a` is an additive commuting map on `Matrix.heisenbergSubalgebra n F`. -/
theorem isAddCommutingMap_heisenbergKoLiuNu {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : F) :
    (heisenbergKoLiuNu hn a).toAddMonoidHom.IsCommutingMap :=
  isCommutingMap_iff_addMonoidHom_isCommutingMap.mp (isCommutingMap_heisenbergKoLiuNu hn a)

/-- Additive Ko–Liu form restricted to `Matrix.heisenbergSubalgebra n F`:
`f X = c • X + μ X + heisenbergKoLiuNu hn a X` (`3 ≤ n`). -/
def HasHeisenbergKoLiuForm {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F) : Prop :=
  ∃ (c a : F)
    (μ : Matrix.heisenbergSubalgebra n F →+
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
    ∀ X : Matrix.heisenbergSubalgebra n F,
      f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X

theorem hasHeisenbergKoLiuForm_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F) :
    HasHeisenbergKoLiuForm hn f =
      ∃ (c a : F)
        (μ : Matrix.heisenbergSubalgebra n F →+
          NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
        ∀ X : Matrix.heisenbergSubalgebra n F,
          f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X := by
  unfold HasHeisenbergKoLiuForm; rfl

@[simp, grind =]
theorem hasHeisenbergKoLiuForm_iff {n : ℕ} {F : Type*} [CommRing F] {hn : 3 ≤ n}
    {f : Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F} :
    HasHeisenbergKoLiuForm hn f ↔
      ∃ (c a : F)
        (μ : Matrix.heisenbergSubalgebra n F →+
          NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
        ∀ X : Matrix.heisenbergSubalgebra n F,
          f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X := by
  rw [hasHeisenbergKoLiuForm_def]

/-- Every additive map in `HasHeisenbergKoLiuForm` is commuting on
`Matrix.heisenbergSubalgebra n F`. -/
theorem HasHeisenbergKoLiuForm.isCommutingMap {n : ℕ} {F : Type*} [CommRing F]
    {hn : 3 ≤ n} {f : Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F}
    (hf : HasHeisenbergKoLiuForm hn f) : f.IsCommutingMap := by
  rcases hasHeisenbergKoLiuForm_iff.mp hf with ⟨c, a, μ, h⟩
  have hstd : HasStandardForm F (f - (heisenbergKoLiuNu hn a).toAddMonoidHom) := by
    refine (hasStandardForm_iff F).mpr
      ⟨c, { toFun := fun X ↦ ⟨(μ X : Matrix.heisenbergSubalgebra n F), (μ X).2⟩
            map_zero' := Subtype.ext (congrArg Subtype.val (map_zero μ))
            map_add' := fun X Y ↦ Subtype.ext (congrArg Subtype.val (map_add μ X Y)) },
      fun X ↦ ?_⟩
    change f X - heisenbergKoLiuNu hn a X = c • X + (μ X : Matrix.heisenbergSubalgebra n F)
    exact (eq_sub_of_add_eq (h X).symm).symm
  have hsum := hstd.isCommutingMap.add (isAddCommutingMap_heisenbergKoLiuNu hn a)
  rw [AddMonoidHom.isCommutingMap_iff_mul_eq]
  intro X
  have hX := hsum.mul_eq X
  simp only [sub_add_cancel] at hX
  exact hX

/-- `F`-linear Ko–Liu form restricted to `Matrix.heisenbergSubalgebra n F`:
`f X = c • X + μ X + heisenbergKoLiuNu hn a X` with `F`-linear `μ` (`3 ≤ n`). -/
def HasLinearHeisenbergKoLiuForm {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F) : Prop :=
  ∃ (c a : F)
    (μ : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
    ∀ X : Matrix.heisenbergSubalgebra n F,
      f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X

theorem hasLinearHeisenbergKoLiuForm_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F) :
    HasLinearHeisenbergKoLiuForm hn f =
      ∃ (c a : F)
        (μ : Matrix.heisenbergSubalgebra n F →ₗ[F]
          NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
        ∀ X : Matrix.heisenbergSubalgebra n F,
          f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X := by
  unfold HasLinearHeisenbergKoLiuForm; rfl

@[simp, grind =]
theorem hasLinearHeisenbergKoLiuForm_iff {n : ℕ} {F : Type*} [CommRing F]
    {hn : 3 ≤ n} {f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F} :
    HasLinearHeisenbergKoLiuForm hn f ↔
      ∃ (c a : F)
        (μ : Matrix.heisenbergSubalgebra n F →ₗ[F]
          NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
        ∀ X : Matrix.heisenbergSubalgebra n F,
          f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X := by
  rw [hasLinearHeisenbergKoLiuForm_def]

/-- Equivalence between `HasHeisenbergKoLiuForm` and `HasLinearHeisenbergKoLiuForm` for an
`F`-linear map `f` on `Matrix.heisenbergSubalgebra n F`. -/
theorem hasHeisenbergKoLiuForm_toAddMonoidHom_iff {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F} :
    HasHeisenbergKoLiuForm hn f.toAddMonoidHom ↔ HasLinearHeisenbergKoLiuForm hn f := by
  rw [hasHeisenbergKoLiuForm_iff, hasLinearHeisenbergKoLiuForm_iff]
  refine ⟨fun ⟨c, a, μ, h⟩ ↦ ?_, fun ⟨c, a, μ, h⟩ ↦ ⟨c, a, μ.toAddMonoidHom, h⟩⟩
  have hval : ∀ X : Matrix.heisenbergSubalgebra n F,
      (μ X : Matrix.heisenbergSubalgebra n F) = f X - c • X - heisenbergKoLiuNu hn a X :=
    fun X ↦ by
      have hX : f X = c • X + (μ X : Matrix.heisenbergSubalgebra n F) + heisenbergKoLiuNu hn a X :=
        h X
      rw [hX]
      abel
  refine ⟨c, a, {
    toFun := μ
    map_add' := map_add μ
    map_smul' := fun r X ↦ Subtype.ext <| by
      change (μ (r • X) : Matrix.heisenbergSubalgebra n F) =
        r • (μ X : Matrix.heisenbergSubalgebra n F)
      rw [hval (r • X), hval X, map_smul, map_smul, smul_sub, smul_sub, smul_comm r c X] }, h⟩

/-- Every `F`-linear map in `HasLinearHeisenbergKoLiuForm` is commuting. -/
theorem HasLinearHeisenbergKoLiuForm.isCommutingMap {n : ℕ} {F : Type*} [CommRing F] {hn : 3 ≤ n}
    {f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F}
    (hf : HasLinearHeisenbergKoLiuForm hn f) : NonAssocRing.IsCommutingMap f :=
  isCommutingMap_iff_addMonoidHom_isCommutingMap.mpr
    (((hasHeisenbergKoLiuForm_toAddMonoidHom_iff hn).mpr hf).isCommutingMap)

/-- Every map in `HasStandardForm F` on `Matrix.heisenbergSubalgebra n F` has
`HasHeisenbergKoLiuForm` with corner-swap scalar `0`. -/
theorem HasStandardForm.hasHeisenbergKoLiuForm {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F}
    (hf : HasStandardForm F f) :
    HasHeisenbergKoLiuForm hn f := by
  rcases (hasStandardForm_iff F).mp hf with ⟨c, μ, h⟩
  refine hasHeisenbergKoLiuForm_iff.mpr ⟨c, 0, {
    toFun := fun X ↦ ⟨(μ X : Matrix.heisenbergSubalgebra n F),
      NonUnitalSubalgebra.mem_center_iff.mpr (NonUnitalSubsemiring.mem_center_iff.mp (μ X).2)⟩
    map_zero' := Subtype.ext (congrArg Subtype.val (map_zero μ))
    map_add' := fun X Y ↦ Subtype.ext (congrArg Subtype.val (map_add μ X Y)) }, fun X ↦ ?_⟩
  have hnu : heisenbergKoLiuNu hn 0 X = 0 := by
    rw [heisenbergKoLiuNu_eq_smul_eRow_add_eCol]; simp
  rw [hnu, add_zero]
  exact h X

/-- Every map in `HasLinearStandardForm` on `Matrix.heisenbergSubalgebra n F` has
`HasLinearHeisenbergKoLiuForm` with corner-swap scalar `0`. -/
theorem HasLinearStandardForm.hasLinearHeisenbergKoLiuForm {n : ℕ} {F : Type*} [CommRing F]
    (hn : 3 ≤ n) {f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F}
    (hf : HasLinearStandardForm f) : HasLinearHeisenbergKoLiuForm hn f :=
  (hasHeisenbergKoLiuForm_toAddMonoidHom_iff hn).mp
    ((hasStandardForm_toAddMonoidHom_iff.mpr hf).hasHeisenbergKoLiuForm hn)

end HeisenbergSpecialization

section CenterAndLiteralSubscriptCounterexample

/-- An element of `Matrix.strictlyUpperSubring n R` (`2 ≤ n`) whose strictly upper entries outside
`(0, n - 1)` vanish belongs to `NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)`. -/
theorem mem_center_strictUpperSubring_of_apply_eq_zero {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n)
    {X : Matrix.strictlyUpperSubring n R}
    (h : ∀ i j : Fin n, i < j → ¬(i.1 = 0 ∧ j.1 + 1 = n) → X.1 i j = 0) :
    X ∈ NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
  rw [Matrix.mem_center_strictlyUpperSubring_iff]
  intro i j hij
  rcases lt_or_ge i j with hlt | hle
  · exact h i j hlt fun ⟨hi0, hjn⟩ ↦ hij (Prod.ext hi0 (by omega))
  · exact Matrix.isStrictlyUpperTriangular_iff_le.mp
      (Matrix.mem_strictlyUpperSubring_iff.mp X.2) hle

/-- Every element in `NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)` vanishes at all
entries `(i, j)` other than `(0, n - 1)`. -/
theorem strictUpper_apply_eq_zero_of_mem_center {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n)
    {X : Matrix.strictlyUpperSubring n R}
    (hX : X ∈ NonUnitalSubring.center (Matrix.strictlyUpperSubring n R))
    {i j : Fin n} (hc : ¬(i.1 = 0 ∧ j.1 + 1 = n)) : X.1 i j = 0 :=
  Matrix.mem_center_strictlyUpperSubring_iff.mp hX i j fun hij ↦
    hc ⟨congrArg Prod.fst hij, by have := congrArg Prod.snd hij; dsimp at this; omega⟩

/-- The literal matrix expression $e_{1,1} X a e_{2,n-1} + e_{2,n} a X e_{n,n}$ printed with
subscript $e_{2,n}$ instead of $e_{2,n-1}$ (`3 ≤ n`). -/
def koLiuLiteralNuMatrix {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) : Matrix (Fin n) (Fin n) R :=
  Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * X.1 *
      Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
    Matrix.single ⟨1, by omega⟩ ⟨n - 1, by omega⟩ a * X.1 *
      Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1

theorem koLiuLiteralNuMatrix_def {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    koLiuLiteralNuMatrix hn a X =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 * X.1 *
          Matrix.single ⟨1, by omega⟩ ⟨n - 2, by omega⟩ a +
        Matrix.single ⟨1, by omega⟩ ⟨n - 1, by omega⟩ a * X.1 *
          Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 := by
  unfold koLiuLiteralNuMatrix; rfl

/-- The second summand $e_{2,n} a X e_{n,n}$ of `koLiuLiteralNuMatrix` vanishes identically for
every strictly upper triangular matrix `X` because $X_{n,n} = 0$. -/
theorem koLiuLiteral_second_term_eq_zero {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    Matrix.single (⟨1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ a * X.1 *
        Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 = 0 := by
  ext i j
  rw [mul_single_apply, single_mul_apply, Matrix.zero_apply]
  have hdiag : X.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 :=
    (Matrix.mem_strictlyUpperSubring_iff.mp X.2).diag_eq_zero ⟨n - 1, by omega⟩
  rw [hdiag, mul_zero]
  split_ifs <;> simp

/-- `koLiuLiteralNuMatrix hn a X` collapses to the single matrix unit
$X_{1,2} a \, e_{1, n-1}$ at `(0, n - 2)`. -/
theorem koLiuLiteralNuMatrix_eq_single {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (a : R)
    (X : Matrix.strictlyUpperSubring n R) :
    koLiuLiteralNuMatrix hn a X =
      Matrix.single ⟨0, by omega⟩ ⟨n - 2, by omega⟩
        (X.1 ⟨0, by omega⟩ ⟨1, by omega⟩ * a) := by
  rw [koLiuLiteralNuMatrix_def, koLiuLiteral_second_term_eq_zero hn a X, add_zero]
  ext i j
  simp only [mul_single_apply, single_mul_apply, Matrix.single_apply]
  split_ifs <;> simp_all

/-- Concrete counterexample over `ℚ` at $n = 4$: there exists an additive (`ℚ`-linear) commuting
map `f` on `Matrix.strictlyUpperSubring 4 ℚ` (namely `koLiuNu (by decide) 1`) that cannot be
decomposed using `koLiuLiteralNuMatrix`. -/
theorem exists_commuting_strictUpper_four_rat_not_literal_koLiu :
    ∃ f : Matrix.strictlyUpperSubring 4 ℚ →+ Matrix.strictlyUpperSubring 4 ℚ,
      f.IsCommutingMap ∧
        (∀ (q : ℚ) (X : Matrix.strictlyUpperSubring 4 ℚ),
          (f ⟨q • X.1, Matrix.mem_strictlyUpperSubring_iff.mpr
            ((Matrix.mem_strictlyUpperSubring_iff.mp X.2).smul q)⟩).1 = q • (f X).1) ∧
        ¬∃ (c : Subring.center ℚ) (a : ℚ)
          (μ : Matrix.strictlyUpperSubring 4 ℚ →+
            NonUnitalSubring.center (Matrix.strictlyUpperSubring 4 ℚ)),
          ∀ X : Matrix.strictlyUpperSubring 4 ℚ,
            (f X).1 = (c : ℚ) • X.1 + (μ X).1.1 +
              koLiuLiteralNuMatrix (by decide : 3 ≤ 4) a X := by
  have hn4 : 3 ≤ 4 := by decide
  let f : Matrix.strictlyUpperSubring 4 ℚ →+ Matrix.strictlyUpperSubring 4 ℚ :=
    ({ toFun := fun Y : koLiuOmegaSubring 4 ℚ hn4 ↦ (Y : Matrix.strictlyUpperSubring 4 ℚ)
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl :
       koLiuOmegaSubring 4 ℚ hn4 →+ Matrix.strictlyUpperSubring 4 ℚ }.comp
      (koLiuNu hn4 (1 : ℚ)))
  refine ⟨f, isAdditiveCommutingMap_koLiuNu hn4 (1 : ℚ), ?_, ?_⟩
  · intro q X
    change koLiuNuMatrix hn4 (1 : ℚ) ⟨q • X.1, _⟩ = q • koLiuNuMatrix hn4 (1 : ℚ) X
    rw [koLiuNuMatrix_eq_single_add_single, koLiuNuMatrix_eq_single_add_single]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> ring
  · rintro ⟨c, a, μ, h⟩
    let X₂ : Matrix.strictlyUpperSubring 4 ℚ :=
      Matrix.strictlyUpperUnit (by decide : (2 : Fin 4) < 3) 1
    have h13 := congrFun (congrFun (h X₂) 1) 3
    have hf13 : (f X₂).1 1 3 = 1 := by
      change (koLiuNu hn4 (1 : ℚ) X₂ : Matrix.strictlyUpperSubring 4 ℚ).1 1 3 = 1
      rw [koLiuNu_apply_entry]
      simp [X₂]
    have hc13 : ((c : ℚ) • X₂.1) 1 3 = 0 := by
      simp [X₂]
    have hμ13 : (μ X₂).1.1 1 3 = 0 :=
      strictUpper_apply_eq_zero_of_mem_center (by decide : 2 ≤ 4) (μ X₂).2 (by decide)
    have hlit13 : koLiuLiteralNuMatrix hn4 a X₂ 1 3 = 0 := by
      rw [koLiuLiteralNuMatrix_eq_single]
      simp
    rw [Matrix.add_apply, Matrix.add_apply, hf13, hc13, hμ13, hlit13, add_zero, add_zero] at h13
    exact one_ne_zero h13

end CenterAndLiteralSubscriptCounterexample

end Papers.arxiv_2511_16638
