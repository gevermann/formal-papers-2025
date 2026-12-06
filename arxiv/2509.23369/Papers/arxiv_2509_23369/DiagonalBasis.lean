module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_23369.MultIndex

/-!
# Multiplicative Diagonal Basis and XOR Necessary Conditions

Formalization of Section 4 of Derek Courchesne and Sébastien Tremblay,
*Binary Representation in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1`
(`main.tex:421-550`).

## Main declarations

- `IsDiagBasis`: predicate stating that a basis `b : Module.Basis ι K V` satisfies
  `b α * b β = if α = β then b α else 0`.
- `IsDiagBasis.exists_mul_eq_zero`: in dimension at least `2`, every element of a diagonal basis
  is a two-sided zero divisor.
- `changeOfCoordMatrix` and `diagBasis_coord_eq`: the change-of-coordinates matrix `T` from a
  diagonal basis to a basis with multiplier and index functions `(s, r)` satisfies
  `s p q * T α (r p q) = T α p * T α q`.
- `xor_diagBasis_matrix_ne_zero`: when `r = bitXor n` over a field `K`, every entry `T α p` is
  nonzero.
- `xor_diagBasis_conditions`, `xor_diagBasis_conditions_of_two_ne_zero`, and
  `xor_diagBasis_conditions_charZero`: the six necessary conditions relating `T` and `s` for an
  algebra with XOR index function to admit a diagonal basis.
- `xor_diagBasis_conditions_of_idempotent`, `xor_diagBasis_conditions_of_one`,
  `xor_diagBasis_conditions_of_one_of_two_ne_zero`, `xor_diagBasis_conditions_of_one_charZero`,
  and `xor_diagBasis_item6_zmod2_counterexample`: simplified necessary conditions when
  `b 0 * b 0 = b 0` or `b 0 = 1`, together with the `n = 0` `GF(2)` boundary counterexample.

## Source correspondence

- `main.tex:425-431` (Definition 9):
  `IsDiagBasis`, `isDiagBasis_iff`, `IsDiagBasis.hasMultIndex`, `hasMultIndex_diag_iff`.
- `main.tex:433-435` (Proposition 10): `IsDiagBasis.exists_mul_eq_zero`.
- `main.tex:436-462` (Theorem 11):
  `changeOfCoordMatrix`, `diagBasis_coord_eq`.
- `main.tex:468-508` (Lemma 12):
  `xor_diagBasis_matrix_ne_zero`.
- `main.tex:509-533` (Theorem 13): `xor_diagBasis_col_zero`, `xor_diagBasis_sq`,
  `xor_diagBasis_symm`, `xor_diagBasis_diag_ne_zero`, `xor_diagBasis_zero_eq`,
  `xor_diagBasis_exists_two_sqRoots`, `xor_diagBasis_conditions`,
  `xor_diagBasis_conditions_of_two_ne_zero`, `xor_diagBasis_conditions_charZero`,
  `xor_diagBasis_item6_zmod2_counterexample`.
- `main.tex:538-549` (Corollary 15):
  `HasMultIndex.self_zero_eq_one_of_mul_self`, `xor_diagBasis_conditions_of_idempotent`,
  `xor_diagBasis_conditions_of_one`, `xor_diagBasis_conditions_of_idempotent_of_two_ne_zero`,
  `xor_diagBasis_conditions_of_one_of_two_ne_zero`, `xor_diagBasis_conditions_of_one_charZero`.

## Formalization Notes

Theorem 13 item 6 in `main.tex:517` (and Corollary 15 item 6 in `main.tex:547`), asserting at
least two distinct square roots of `s(p, p) s(0, 0)` in `K`, fails in the degenerate
characteristic-2 one-dimensional case `n = 0` over `GF(2)` (`ZMod 2`), where `T = [1]` is
invertible yet `1` has only a single square root in `ZMod 2`
(`xor_diagBasis_item6_zmod2_counterexample`). Over an arbitrary field `K`, item 6 holds whenever
`1 ≤ n` (`xor_diagBasis_conditions`, `xor_diagBasis_conditions_of_one`), which automatically forces
`(2 : K) ≠ 0`; for all `n ≥ 0`, it holds whenever `(2 : K) ≠ 0`
(`xor_diagBasis_conditions_of_two_ne_zero`, `xor_diagBasis_conditions_of_one_of_two_ne_zero`, and in
particular under `[CharZero K]` in `xor_diagBasis_conditions_charZero`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23369

section DiagonalBasisDef

variable {ι K V : Type*} [CommRing K] [NonUnitalNonAssocRing V] [Module K V]

/-- A basis `b` of a `K`-algebra `V` is a multiplicative diagonal (or canonical) basis if
`b α * b β = b α` for `α = β` and `b α * b β = 0` for `α ≠ β`. -/
@[expose] def IsDiagBasis (b : Module.Basis ι K V) : Prop :=
  ∀ α β : ι, b α * b β = @ite _ (α = β) (Classical.propDecidable _) (b α) 0

theorem isDiagBasis_iff {b : Module.Basis ι K V} :
    IsDiagBasis b ↔ ∀ α β : ι, b α * b β = @ite _ (α = β) (Classical.propDecidable _) (b α) 0 :=
  Iff.rfl

theorem IsDiagBasis.mul_basis {b : Module.Basis ι K V} (hb : IsDiagBasis b) (α β : ι) :
    b α * b β = @ite _ (α = β) (Classical.propDecidable _) (b α) 0 :=
  hb α β

theorem IsDiagBasis.mul_self {b : Module.Basis ι K V} (hb : IsDiagBasis b) (α : ι) :
    b α * b α = b α := by
  simpa using hb α α

theorem IsDiagBasis.mul_of_ne {b : Module.Basis ι K V} (hb : IsDiagBasis b) {α β : ι}
    (h : α ≠ β) : b α * b β = 0 := by
  simpa [h] using hb α β

/-- Every diagonal basis satisfies `HasMultIndex` with Kronecker-delta multiplier
`s α β = if α = β then 1 else 0` and diagonal index `r α _ = α`. -/
theorem IsDiagBasis.hasMultIndex {b : Module.Basis ι K V} (hb : IsDiagBasis b) :
    HasMultIndex b (fun α β ↦ @ite _ (α = β) (Classical.propDecidable _) (1 : K) 0)
      (fun α _ ↦ α) := by
  intro α β
  by_cases h : α = β
  · subst h
    simp [hb.mul_self]
  · simp [hb.mul_of_ne h, h]

/-- Characterization of a diagonal basis in terms of `HasMultIndex` with Kronecker-delta
multiplier and index function fixing the diagonal `∀ α, r α α = α`. -/
theorem hasMultIndex_diag_iff {b : Module.Basis ι K V} {r : ι → ι → ι}
    (hr : ∀ α : ι, r α α = α) :
    HasMultIndex b (fun α β ↦ @ite _ (α = β) (Classical.propDecidable _) (1 : K) 0) r ↔
      IsDiagBasis b := by
  constructor
  · intro h α β
    by_cases hab : α = β
    · subst hab
      have h0 := h α α
      simp [hr α] at h0
      simp [h0]
    · have h0 := h α β
      simp [hab] at h0
      simp [h0, hab]
  · intro hb α β
    by_cases hab : α = β
    · subst hab
      simp [hb.mul_self, hr α]
    · simp [hb.mul_of_ne hab, hab]

/-- If `V` has finite dimension at least `2` over a nontrivial commutative ring `K` and admits a
diagonal basis `b`, then every element `b α` is a two-sided zero divisor. -/
theorem IsDiagBasis.exists_mul_eq_zero [Fintype ι] [Nontrivial K]
    {b : Module.Basis ι K V} (hb : IsDiagBasis b) (hcard : 2 ≤ Fintype.card ι) (α : ι) :
    ∃ y : V, y ≠ 0 ∧ b α * y = 0 ∧ y * b α = 0 := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨β, hβα⟩ := exists_ne α
  refine ⟨b β, b.ne_zero β, hb.mul_of_ne hβα.symm, hb.mul_of_ne hβα⟩

end DiagonalBasisDef

section ChangeOfCoordinates

/-- The change-of-coordinates matrix `T` expressing a basis `b` in terms of `bDiag`, so that
`T α k = bDiag.repr (b k) α` and `b k = ∑ α, T α k • bDiag α`. -/
noncomputable def changeOfCoordMatrix {ι K V : Type*} [CommRing K] [AddCommMonoid V]
    [Module K V] (bDiag b : Module.Basis ι K V) : Matrix ι ι K :=
  bDiag.toMatrix b

@[simp]
theorem changeOfCoordMatrix_apply {ι K V : Type*} [CommRing K] [AddCommMonoid V]
    [Module K V] (bDiag b : Module.Basis ι K V) (α k : ι) :
    changeOfCoordMatrix bDiag b α k = bDiag.repr (b k) α :=
  Module.Basis.toMatrix_apply bDiag b α k

theorem basis_eq_sum_changeOfCoordMatrix {ι K V : Type*} [Fintype ι] [CommRing K]
    [AddCommMonoid V] [Module K V] (bDiag b : Module.Basis ι K V) (k : ι) :
    b k = ∑ α : ι, changeOfCoordMatrix bDiag b α k • bDiag α := by
  simp [changeOfCoordMatrix_apply]

theorem changeOfCoordMatrix_mul_symm {ι K V : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [AddCommMonoid V] [Module K V] (bDiag b : Module.Basis ι K V) :
    changeOfCoordMatrix bDiag b * changeOfCoordMatrix b bDiag = 1 :=
  bDiag.toMatrix_mul_toMatrix_flip b

theorem changeOfCoordMatrix_symm_mul {ι K V : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [AddCommMonoid V] [Module K V] (bDiag b : Module.Basis ι K V) :
    changeOfCoordMatrix b bDiag * changeOfCoordMatrix bDiag b = 1 :=
  b.toMatrix_mul_toMatrix_flip bDiag

theorem changeOfCoordMatrix_isUnit {ι K V : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [AddCommMonoid V] [Module K V] (bDiag b : Module.Basis ι K V) :
    IsUnit (changeOfCoordMatrix bDiag b) :=
  ⟨⟨changeOfCoordMatrix bDiag b, changeOfCoordMatrix b bDiag,
    changeOfCoordMatrix_mul_symm bDiag b, changeOfCoordMatrix_symm_mul bDiag b⟩, rfl⟩

/-- Basic identity for a diagonal basis: if `b` has multiplier and index functions `(s, r)` and
`bDiag` is a diagonal basis with change-of-coordinates matrix `T = changeOfCoordMatrix bDiag b`,
then `s p q * T α (r p q) = T α p * T α q` for all `α, p, q`. -/
theorem diagBasis_coord_eq {ι K V : Type*} [Finite ι] [CommRing K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis ι K V} {s : ι → ι → K} {r : ι → ι → ι}
    (hb : HasMultIndex b s r) (hbDiag : IsDiagBasis bDiag) (α p q : ι) :
    s p q * changeOfCoordMatrix bDiag b α (r p q) =
      changeOfCoordMatrix bDiag b α p * changeOfCoordMatrix bDiag b α q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hdiag :
      b p * b q = ∑ γ : ι,
        (changeOfCoordMatrix bDiag b γ p * changeOfCoordMatrix bDiag b γ q) • bDiag γ := by
    calc
      b p * b q = (∑ γ : ι, changeOfCoordMatrix bDiag b γ p • bDiag γ) *
            (∑ δ : ι, changeOfCoordMatrix bDiag b δ q • bDiag δ) := by
          rw [← basis_eq_sum_changeOfCoordMatrix bDiag b p,
            ← basis_eq_sum_changeOfCoordMatrix bDiag b q]
      _ = ∑ γ : ι, ∑ δ : ι,
            (changeOfCoordMatrix bDiag b γ p * changeOfCoordMatrix bDiag b δ q) •
              (bDiag γ * bDiag δ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ γ : ι,
            (changeOfCoordMatrix bDiag b γ p * changeOfCoordMatrix bDiag b γ q) • bDiag γ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_eq_single γ]
          · rw [hbDiag.mul_self]
          · intro δ _ hδ
            rw [hbDiag.mul_of_ne hδ.symm, smul_zero]
          · intro hγ
            exact False.elim (hγ (Finset.mem_univ γ))
  have hmult :
      b p * b q = ∑ γ : ι, (s p q * changeOfCoordMatrix bDiag b γ (r p q)) • bDiag γ := by
    calc
      b p * b q = s p q • b (r p q) := hb p q
      _ = s p q • ∑ γ : ι, changeOfCoordMatrix bDiag b γ (r p q) • bDiag γ := by
          rw [← basis_eq_sum_changeOfCoordMatrix bDiag b (r p q)]
      _ = ∑ γ : ι, (s p q * changeOfCoordMatrix bDiag b γ (r p q)) • bDiag γ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [smul_smul]
  have heq :
      (∑ γ : ι, (s p q * changeOfCoordMatrix bDiag b γ (r p q)) • bDiag γ) =
        ∑ γ : ι, (changeOfCoordMatrix bDiag b γ p * changeOfCoordMatrix bDiag b γ q) • bDiag γ :=
    hmult.symm.trans hdiag
  have hcoord := congr_arg (fun v ↦ bDiag.repr v α) heq
  simpa [map_sum, bDiag.repr_self, Finsupp.single_apply] using hcoord

/-- Variant of `diagBasis_coord_eq` for any matrix `T` satisfying
`b k = ∑ α, T α k • bDiag α`. -/
theorem diagBasis_coord_eq_of_sum {ι K V : Type*} [Fintype ι] [CommRing K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis ι K V} {s : ι → ι → K} {r : ι → ι → ι}
    (hb : HasMultIndex b s r) (hbDiag : IsDiagBasis bDiag)
    (T : Matrix ι ι K) (hT : ∀ k : ι, b k = ∑ α : ι, T α k • bDiag α) (α p q : ι) :
    s p q * T α (r p q) = T α p * T α q := by
  classical
  have hTeq : T = changeOfCoordMatrix bDiag b := by
    ext γ k
    rw [changeOfCoordMatrix_apply, hT k]
    simp [map_sum, bDiag.repr_self, Finsupp.single_apply]
  rw [hTeq]
  exact diagBasis_coord_eq hb hbDiag α p q

end ChangeOfCoordinates

section XorDiagonalBasis

/-- Every row of the change-of-coordinates matrix `changeOfCoordMatrix bDiag b` over a field `K`
has at least one nonzero entry. -/
theorem changeOfCoordMatrix_exists_row_ne_zero {ι K V : Type*} [Finite ι] [Field K]
    [AddCommGroup V] [Module K V] (bDiag b : Module.Basis ι K V) (α : ι) :
    ∃ p' : ι, changeOfCoordMatrix bDiag b α p' ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_contra hall
  push Not at hall
  simp only [changeOfCoordMatrix_apply] at hall
  have hmul := congr_fun (congr_fun (changeOfCoordMatrix_mul_symm bDiag b) α) α
  simp [Matrix.mul_apply, hall] at hmul

/-- Every column of the change-of-coordinates matrix `changeOfCoordMatrix bDiag b` over a field `K`
has at least one nonzero entry. -/
theorem changeOfCoordMatrix_exists_col_ne_zero {ι K V : Type*} [Finite ι] [Field K]
    [AddCommGroup V] [Module K V] (bDiag b : Module.Basis ι K V) (p : ι) :
    ∃ α' : ι, changeOfCoordMatrix bDiag b α' p ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_contra hall
  push Not at hall
  simp only [changeOfCoordMatrix_apply] at hall
  have hmul := congr_fun (congr_fun (changeOfCoordMatrix_symm_mul bDiag b) p) p
  simp [Matrix.mul_apply, hall] at hmul

private theorem xor_coord_mul_zero_right {n : ℕ} {K V : Type*} [CommRing K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p : Fin (2 ^ n)) :
    s p 0 * changeOfCoordMatrix bDiag b α p =
      changeOfCoordMatrix bDiag b α p * changeOfCoordMatrix bDiag b α 0 := by
  have h := diagBasis_coord_eq hb hbDiag α p 0
  rwa [bitXor_zero] at h

private theorem xor_coord_zero_eq_s_right {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    {α p' : Fin (2 ^ n)} (hp' : changeOfCoordMatrix bDiag b α p' ≠ 0) :
    changeOfCoordMatrix bDiag b α 0 = s p' 0 := by
  have h := xor_coord_mul_zero_right hb hbDiag α p'
  rw [mul_comm (changeOfCoordMatrix bDiag b α p') (changeOfCoordMatrix bDiag b α 0)] at h
  exact mul_right_cancel₀ hp' h.symm

private theorem xor_coord_sq_eq {n : ℕ} {K V : Type*} [CommRing K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p * changeOfCoordMatrix bDiag b α 0 := by
  have h := diagBasis_coord_eq hb hbDiag α p p
  rw [bitXor_self, ← sq] at h
  exact h.symm

/-- When `K` is a field and the basis `b` of `V` has index function `bitXor n`, every entry of
the change-of-coordinates matrix `changeOfCoordMatrix bDiag b` to a diagonal basis `bDiag` is
nonzero. -/
theorem xor_diagBasis_matrix_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α p ≠ 0 := by
  intro hzero
  obtain ⟨p'₀, hp'₀⟩ := changeOfCoordMatrix_exists_row_ne_zero bDiag b α
  have hT0 : changeOfCoordMatrix bDiag b α 0 = s p'₀ 0 :=
    xor_coord_zero_eq_s_right hb hbDiag hp'₀
  have hp'₀_sq : changeOfCoordMatrix bDiag b α p'₀ ^ 2 = s p'₀ p'₀ * s p'₀ 0 := by
    rw [xor_coord_sq_eq hb hbDiag α p'₀, hT0]
  have hp'₀_sq_ne : s p'₀ p'₀ * s p'₀ 0 ≠ 0 := by
    rw [← hp'₀_sq]
    exact pow_ne_zero 2 hp'₀
  have hs0_ne : s p'₀ 0 ≠ 0 := right_ne_zero_of_mul hp'₀_sq_ne
  have hp_sq : s p p * s p'₀ 0 = 0 := by
    rw [← hT0, ← xor_coord_sq_eq hb hbDiag α p, hzero]
    simp
  have hspp : s p p = 0 := (mul_eq_zero.mp hp_sq).resolve_right hs0_ne
  have hcol_zero : ∀ γ : Fin (2 ^ n), changeOfCoordMatrix bDiag b γ p = 0 := by
    intro γ
    have hγ := xor_coord_sq_eq hb hbDiag γ p
    rw [hspp, zero_mul] at hγ
    exact sq_eq_zero_iff.mp hγ
  obtain ⟨α', hα'⟩ := changeOfCoordMatrix_exists_col_ne_zero bDiag b p
  exact hα' (hcol_zero α')

/-- The `0`-th column of `T = changeOfCoordMatrix bDiag b` is constant and equal to `s 0 0`. -/
theorem xor_diagBasis_col_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = s 0 0 :=
  xor_coord_zero_eq_s_right hb hbDiag (xor_diagBasis_matrix_ne_zero hb hbDiag α 0)

/-- Every entry of `T = changeOfCoordMatrix bDiag b` satisfies `T α p ^ 2 = s p p * s 0 0`. -/
theorem xor_diagBasis_sq {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p * s 0 0 := by
  rw [xor_coord_sq_eq hb hbDiag α p, xor_diagBasis_col_zero hb hbDiag α]

/-- When an XOR-indexed basis admits a diagonal basis over a field `K`, the multiplier function `s`
is symmetric (`s p q = s q p`). -/
theorem xor_diagBasis_symm {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (p q : Fin (2 ^ n)) :
    s p q = s q p := by
  let α : Fin (2 ^ n) := 0
  have hpq := diagBasis_coord_eq hb hbDiag α p q
  have hqp := diagBasis_coord_eq hb hbDiag α q p
  rw [bitXor_comm n q p, mul_comm (changeOfCoordMatrix bDiag b α q)] at hqp
  have heq :
      s p q * changeOfCoordMatrix bDiag b α (bitXor n p q) =
        s q p * changeOfCoordMatrix bDiag b α (bitXor n p q) :=
    hpq.trans hqp.symm
  exact mul_right_cancel₀ (xor_diagBasis_matrix_ne_zero hb hbDiag α (bitXor n p q)) heq

/-- When an XOR-indexed basis admits a diagonal basis over a field `K`, every diagonal multiplier
`s p p` is nonzero. -/
theorem xor_diagBasis_diag_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (p : Fin (2 ^ n)) :
    s p p ≠ 0 := by
  have hsq : s p p * s 0 0 = changeOfCoordMatrix bDiag b 0 p ^ 2 :=
    (xor_diagBasis_sq hb hbDiag 0 p).symm
  have hne : s p p * s 0 0 ≠ 0 := by
    rw [hsq]
    exact pow_ne_zero 2 (xor_diagBasis_matrix_ne_zero hb hbDiag 0 p)
  exact left_ne_zero_of_mul hne

/-- When an XOR-indexed basis admits a diagonal basis over a field `K`, `s p 0 = s 0 q = s 0 0` for
all `p, q`. -/
theorem xor_diagBasis_zero_eq {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (p q : Fin (2 ^ n)) :
    s p 0 = s 0 q ∧ s 0 q = s 0 0 := by
  have hp0 : s p 0 = s 0 0 := by
    rw [← xor_coord_zero_eq_s_right hb hbDiag (xor_diagBasis_matrix_ne_zero hb hbDiag 0 p),
      xor_diagBasis_col_zero hb hbDiag 0]
  have h0q : s 0 q = s 0 0 := by
    rw [xor_diagBasis_symm hb hbDiag 0 q]
    rw [← xor_coord_zero_eq_s_right hb hbDiag (xor_diagBasis_matrix_ne_zero hb hbDiag 0 q),
      xor_diagBasis_col_zero hb hbDiag 0]
  exact ⟨hp0.trans h0q.symm, h0q⟩

private theorem xor_diagBasis_col_not_const {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    {p : Fin (2 ^ n)} (hp : p ≠ 0) :
    ∃ α : Fin (2 ^ n), changeOfCoordMatrix bDiag b 0 p ≠ changeOfCoordMatrix bDiag b α p := by
  by_contra hall
  push Not at hall
  have hs00 : s 0 0 ≠ 0 := xor_diagBasis_diag_ne_zero hb hbDiag 0
  let c : K := changeOfCoordMatrix bDiag b 0 p * (s 0 0)⁻¹
  have hcol : ∀ α : Fin (2 ^ n),
      changeOfCoordMatrix bDiag b α p = c * changeOfCoordMatrix bDiag b α 0 := by
    intro α
    rw [← hall α, xor_diagBasis_col_zero hb hbDiag α]
    simp [c, inv_mul_cancel_right₀ hs00]
  have hlin : b p = c • b 0 := by
    rw [basis_eq_sum_changeOfCoordMatrix bDiag b p, basis_eq_sum_changeOfCoordMatrix bDiag b 0,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hcol α, smul_smul]
  have hrepr := congr_arg (fun v ↦ b.repr v p) hlin
  simp [hp] at hrepr

private theorem xor_diagBasis_two_ne_zero_of_one_le {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag) (hn : 1 ≤ n) :
    (2 : K) ≠ 0 := by
  have hpow : 2 ≤ 2 ^ n := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
  let p₁ : Fin (2 ^ n) := ⟨1, by omega⟩
  have hp₁ : p₁ ≠ 0 := by
    intro h0
    have := congr_arg Fin.val h0
    simp [p₁] at this
  obtain ⟨α, hα⟩ := xor_diagBasis_col_not_const hb hbDiag hp₁
  have hsq : changeOfCoordMatrix bDiag b 0 p₁ ^ 2 = changeOfCoordMatrix bDiag b α p₁ ^ 2 := by
    rw [xor_diagBasis_sq hb hbDiag 0 p₁, xor_diagBasis_sq hb hbDiag α p₁]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact False.elim (hα heq)
  · intro h2
    have h2a : changeOfCoordMatrix bDiag b α p₁ + changeOfCoordMatrix bDiag b α p₁ = 0 := by
      rw [← two_mul, h2, zero_mul]
    have hneg_eq : -changeOfCoordMatrix bDiag b α p₁ = changeOfCoordMatrix bDiag b α p₁ :=
      neg_eq_of_add_eq_zero_right h2a
    apply hα
    rw [hneg, hneg_eq]

private theorem xor_diagBasis_exists_two_sqRoots_of_two_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (h2 : (2 : K) ≠ 0) (p : Fin (2 ^ n)) :
    ∃ x y : K, x ≠ y ∧ x ^ 2 = s p p * s 0 0 ∧ y ^ 2 = s p p * s 0 0 := by
  let x : K := changeOfCoordMatrix bDiag b 0 p
  have hx_ne : x ≠ 0 := xor_diagBasis_matrix_ne_zero hb hbDiag 0 p
  have hx_sq : x ^ 2 = s p p * s 0 0 := xor_diagBasis_sq hb hbDiag 0 p
  refine ⟨x, -x, ?_, hx_sq, ?_⟩
  · intro hxx
    have h2x : (2 : K) * x = 0 := by
      calc
        (2 : K) * x = x + x := two_mul x
        _ = x + -x := by nth_rw 2 [hxx]
        _ = 0 := add_neg_cancel x
    rcases mul_eq_zero.mp h2x with h20 | hx0
    · exact h2 h20
    · exact hx_ne hx0
  · rw [neg_sq]
    exact hx_sq

/-- When `1 ≤ n` over an arbitrary field `K`, `s p p * s 0 0` admits at least two distinct square
roots in `K`. -/
theorem xor_diagBasis_exists_two_sqRoots {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (hn : 1 ≤ n) (p : Fin (2 ^ n)) :
    ∃ x y : K, x ≠ y ∧ x ^ 2 = s p p * s 0 0 ∧ y ^ 2 = s p p * s 0 0 :=
  xor_diagBasis_exists_two_sqRoots_of_two_ne_zero hb hbDiag
    (xor_diagBasis_two_ne_zero_of_one_le hb hbDiag hn) p

/-- All six necessary conditions over an arbitrary field `K` for a basis with index function
`bitXor n` to admit a diagonal basis. -/
theorem xor_diagBasis_conditions {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = s 0 0 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p * s 0 0 ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = s 0 q ∧ s 0 q = s 0 0) ∧
    (1 ≤ n → ∃ x y : K, x ≠ y ∧ x ^ 2 = s p p * s 0 0 ∧ y ^ 2 = s p p * s 0 0) :=
  ⟨xor_diagBasis_col_zero hb hbDiag α,
   xor_diagBasis_sq hb hbDiag α p,
   xor_diagBasis_symm hb hbDiag p q,
   xor_diagBasis_diag_ne_zero hb hbDiag p,
   xor_diagBasis_zero_eq hb hbDiag p q,
   fun hn ↦ xor_diagBasis_exists_two_sqRoots hb hbDiag hn p⟩

/-- Over any field `K` with `(2 : K) ≠ 0`, all six necessary conditions for a basis with index
function `bitXor n` to admit a diagonal basis hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_of_two_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (h2 : (2 : K) ≠ 0) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = s 0 0 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p * s 0 0 ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = s 0 q ∧ s 0 q = s 0 0) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p * s 0 0 ∧ y ^ 2 = s p p * s 0 0) :=
  ⟨xor_diagBasis_col_zero hb hbDiag α,
   xor_diagBasis_sq hb hbDiag α p,
   xor_diagBasis_symm hb hbDiag p q,
   xor_diagBasis_diag_ne_zero hb hbDiag p,
   xor_diagBasis_zero_eq hb hbDiag p q,
   xor_diagBasis_exists_two_sqRoots_of_two_ne_zero hb hbDiag h2 p⟩

/-- Over a characteristic-zero field `K`, all six necessary conditions for a basis with index
function `bitXor n` to admit a diagonal basis hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_charZero {n : ℕ} {K V : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = s 0 0 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p * s 0 0 ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = s 0 q ∧ s 0 q = s 0 0) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p * s 0 0 ∧ y ^ 2 = s p p * s 0 0) :=
  xor_diagBasis_conditions_of_two_ne_zero hb hbDiag two_ne_zero α p q

/-- If `r 0 0 = 0` and `b 0` is idempotent (`b 0 * b 0 = b 0`), then `s 0 0 = 1`. -/
theorem HasMultIndex.self_zero_eq_one_of_mul_self {ι K V : Type*} [Zero ι] [CommRing K]
    [NonUnitalNonAssocRing V] [Module K V] {b : Module.Basis ι K V}
    {s : ι → ι → K} {r : ι → ι → ι}
    (hb : HasMultIndex b s r) (hr0 : r 0 0 = 0) (hb0 : b 0 * b 0 = b 0) :
    s 0 0 = 1 := by
  have h00 : b 0 * b 0 = s 0 0 • b 0 := by
    simpa [hr0] using hb 0 0
  have heq : s 0 0 • b 0 = (1 : K) • b 0 := by
    rw [← h00, hb0, one_smul]
  have hcoord := congr_arg (fun v ↦ b.repr v 0) heq
  simpa using hcoord

/-- When `b 0 * b 0 = b 0` over an arbitrary field `K`, `s 0 0 = 1` and all six necessary
conditions simplify accordingly. -/
theorem xor_diagBasis_conditions_of_idempotent {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (hb0 : b 0 * b 0 = b 0) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (1 ≤ n → ∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) := by
  have hs00 : s 0 0 = 1 := hb.self_zero_eq_one_of_mul_self (bitXor_zero n 0) hb0
  obtain ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, h6⟩ := xor_diagBasis_conditions hb hbDiag α p q
  rw [hs00] at h1 h2 h5b h6
  rw [mul_one] at h2 h6
  exact ⟨h1, hs00, h2, h3, h4, ⟨h5a.trans h5b, h5b⟩, h6⟩

/-- When `b 0 = 1` in a unital algebra `V` over an arbitrary field `K`, `s 0 0 = 1` and all six
necessary conditions simplify accordingly. -/
theorem xor_diagBasis_conditions_of_one {n : ℕ} {K V : Type*} [Field K]
    [Ring V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (hb0 : b 0 = 1) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (1 ≤ n → ∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) :=
  xor_diagBasis_conditions_of_idempotent hb hbDiag (by rw [hb0, mul_one]) α p q

/-- Over any field `K` with `(2 : K) ≠ 0`, when `b 0 * b 0 = b 0`, all six simplified necessary
conditions hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_of_idempotent_of_two_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V]
    [SMulCommClass K V V] {b bDiag : Module.Basis (Fin (2 ^ n)) K V}
    {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (h2 : (2 : K) ≠ 0) (hb0 : b 0 * b 0 = b 0) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) := by
  have hs00 : s 0 0 = 1 := hb.self_zero_eq_one_of_mul_self (bitXor_zero n 0) hb0
  obtain ⟨h1, h2', h3, h4, ⟨h5a, h5b⟩, h6⟩ :=
    xor_diagBasis_conditions_of_two_ne_zero hb hbDiag h2 α p q
  rw [hs00] at h1 h2' h5b h6
  rw [mul_one] at h2' h6
  exact ⟨h1, hs00, h2', h3, h4, ⟨h5a.trans h5b, h5b⟩, h6⟩

/-- Over any field `K` with `(2 : K) ≠ 0`, when `b 0 = 1` in a unital algebra `V`, all six
simplified necessary conditions hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_of_one_of_two_ne_zero {n : ℕ} {K V : Type*} [Field K]
    [Ring V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (h2 : (2 : K) ≠ 0) (hb0 : b 0 = 1) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) :=
  xor_diagBasis_conditions_of_idempotent_of_two_ne_zero hb hbDiag h2 (by rw [hb0, mul_one]) α p q

/-- Over a characteristic-zero field `K`, when `b 0 * b 0 = b 0` (in particular when `b 0 = 1`),
all six simplified necessary conditions hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_of_idempotent_charZero {n : ℕ} {K V : Type*} [Field K]
    [CharZero K] [NonUnitalNonAssocRing V] [Module K V] [IsScalarTower K V V]
    [SMulCommClass K V V] {b bDiag : Module.Basis (Fin (2 ^ n)) K V}
    {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (hb0 : b 0 * b 0 = b 0) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) :=
  xor_diagBasis_conditions_of_idempotent_of_two_ne_zero hb hbDiag two_ne_zero hb0 α p q

/-- Over a characteristic-zero field `K`, when `b 0 = 1` in a unital algebra `V`, all six
simplified necessary conditions hold unconditionally for every `n : ℕ`. -/
theorem xor_diagBasis_conditions_of_one_charZero {n : ℕ} {K V : Type*} [Field K] [CharZero K]
    [Ring V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V]
    {b bDiag : Module.Basis (Fin (2 ^ n)) K V} {s : Fin (2 ^ n) → Fin (2 ^ n) → K}
    (hb : HasMultIndex b s (bitXor n)) (hbDiag : IsDiagBasis bDiag)
    (hb0 : b 0 = 1) (α p q : Fin (2 ^ n)) :
    changeOfCoordMatrix bDiag b α 0 = 1 ∧
    s 0 0 = 1 ∧
    changeOfCoordMatrix bDiag b α p ^ 2 = s p p ∧
    s p q = s q p ∧
    s p p ≠ 0 ∧
    (s p 0 = 1 ∧ s 0 q = 1) ∧
    (∃ x y : K, x ≠ y ∧ x ^ 2 = s p p ∧ y ^ 2 = s p p) :=
  xor_diagBasis_conditions_of_idempotent_charZero hb hbDiag (by rw [hb0, mul_one]) α p q

/-- Counterexample showing that item 6 of Theorem 13 (`main.tex:517`) and Corollary 15
(`main.tex:547`) fails at `n = 0` over `GF(2)` (`ZMod 2`): the canonical 1-dimensional algebra over
`ZMod 2` admits a diagonal basis and has `s 0 0 = 1`, yet `1 : ZMod 2` has only a single square
root in `ZMod 2`. -/
theorem xor_diagBasis_item6_zmod2_counterexample :
    ∃ (b : Module.Basis (Fin (2 ^ 0)) (ZMod 2) (ZMod 2))
      (s : Fin (2 ^ 0) → Fin (2 ^ 0) → ZMod 2),
      HasMultIndex b s (bitXor 0) ∧
      IsDiagBasis b ∧
      b 0 = 1 ∧
      ¬ ∃ x y : ZMod 2, x ≠ y ∧ x ^ 2 = s 0 0 * s 0 0 ∧ y ^ 2 = s 0 0 * s 0 0 := by
  let b : Module.Basis (Fin (2 ^ 0)) (ZMod 2) (ZMod 2) :=
    (Module.Basis.singleton (Fin 1) (ZMod 2)).reindex (finCongr (by norm_num : 1 = 2 ^ 0))
  have hb_one : ∀ p : Fin (2 ^ 0), b p = 1 := fun p ↦ by
    simp [b]
  refine ⟨b, fun _ _ ↦ 1, ?_, ?_, hb_one 0, ?_⟩
  · intro p q
    simp [hb_one]
  · intro α β
    have hαβ : α = β := Fin.ext (by omega)
    subst hαβ
    simp [hb_one]
  · decide

end XorDiagonalBasis

end Papers.arxiv_2509_23369
