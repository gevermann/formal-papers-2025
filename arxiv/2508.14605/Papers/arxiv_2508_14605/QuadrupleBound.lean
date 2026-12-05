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

public import Papers.arxiv_2508_14605.BentSquares
public import Papers.arxiv_2508_14605.TwoRegularMatrices
public import Papers.arxiv_2508_14605.TypeTwo

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Matching-Signature Quadruples, Block Bent Squares, and Equation `specific`

Formalizes the quadruple-matrix block construction from Section 4 of Jan Kristian Haugland,
"A lower bound on the number of bent squares" (`arXiv:2508.14605`):

- `blockIdxEquiv`: block index splitting `Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1))`
  matching the top-bit split of `lexIdx (r + 1)`.
- `IsMatchingQuadruple`, `matchingQuadrupleFinset`,
  `pow_four_twoRegularCount_le_sigCount_mul_quadruple`: double Cauchy–Schwarz bound
  `s_n^4 * |Q_n| ≥ m_n^4` on quadruples `(A, B, C, D) ∈ M_n^4` with matching vertical and
  horizontal signatures.
- `blockSignedMatrix`, `thirtyTwo_mul_matchingQuadruple_le_bentCount`: for every matching
  quadruple `(A, B, C, D)` and each of the `32` balanced/uniform block signings `(sA, sB, sC,
  sD)`, scaling `fromBlocks sA sB sC sD` by `2 ^ r` yields a `2^(r+1) × 2^(r+1)` bent square whose
  rows and columns are Type 2 vectors.
- `twoBlockDiag`, `sigCount_pos`: concrete `2`-regular witness for `1 ≤ r`, giving `1 ≤ sigCount r`.
- `bentCount_mul_sigCount_pow_four_ge`, `bentCount_ge_specific`: Equation `specific`,
  `b_n ≥ 32 * m_n^4 / s_n^4` for all even `n ≥ 4`.

## Main declarations

- `Papers.arxiv_2508_14605.blockIdxEquiv`: block index equivalence on `Fin (2 ^ (r + 1))`.
- `Papers.arxiv_2508_14605.IsMatchingQuadruple`,
  `Papers.arxiv_2508_14605.matchingQuadrupleFinset`: matching-signature quadruples.
- `Papers.arxiv_2508_14605.blockSignedMatrix`: signed `2^(r+1) × 2^(r+1)` block matrix.
- `Papers.arxiv_2508_14605.sigCount_pos`: positivity of `sigCount r` for `1 ≤ r`.
- `Papers.arxiv_2508_14605.bentCount_mul_sigCount_pow_four_ge`,
  `Papers.arxiv_2508_14605.bentCount_ge_specific`: Equation `specific`.

## Source correspondence

- `bent_squares_3.tex`, Section 4 (`L107-115`, Eq. `specific`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset
open scoped Matrix

/-! ### Block Indexing Equivalence and `lexIdx` Splitting -/

section BlockIndexing

/-- Equivalence splitting `Fin (2 ^ (r + 1))` into upper and lower blocks of size `2 ^ r`. -/
def blockIdxEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul]))

/-- Definitional unfolding of `blockIdxEquiv`. -/
lemma blockIdxEquiv_def (r : ℕ) :
    blockIdxEquiv r = finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul])) :=
  (rfl)

@[simp, grind =]
lemma blockIdxEquiv_inl_val {r : ℕ} (j : Fin (2 ^ r)) :
    (blockIdxEquiv r (.inl j)).val = j.val := by
  simp [blockIdxEquiv_def, finSumFinEquiv]

@[simp, grind =]
lemma blockIdxEquiv_inr_val {r : ℕ} (j : Fin (2 ^ r)) :
    (blockIdxEquiv r (.inr j)).val = 2 ^ r + j.val := by
  simp [blockIdxEquiv, finSumFinEquiv, add_comm]

private lemma val_finProdFinEquiv' {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).val = p.2.val + b * p.1.val :=
  rfl

private lemma blockIdxEquiv_inl_eq_prod {r : ℕ} (j : Fin (2 ^ r)) :
    blockIdxEquiv r (.inl j) =
      finCongr (@Nat.pow_succ' 2 r).symm (finProdFinEquiv (0, j)) := by
  ext
  simp

private lemma blockIdxEquiv_inr_eq_prod {r : ℕ} (j : Fin (2 ^ r)) :
    blockIdxEquiv r (.inr j) =
      finCongr (@Nat.pow_succ' 2 r).symm (finProdFinEquiv (1, j)) := by
  ext
  simp only [blockIdxEquiv_inr_val, finCongr_apply, Fin.val_cast, val_finProdFinEquiv',
    Fin.val_one, mul_one]
  ring

private lemma lexIdx_succ_symm_blockIdxEquiv_inl {r : ℕ} (j : Fin (2 ^ r)) :
    (lexIdx (r + 1)).symm (blockIdxEquiv r (.inl j)) = Fin.cons 0 ((lexIdx r).symm j) := by
  rw [blockIdxEquiv_inl_eq_prod, lexIdx_symm_succ_prod]
  rfl

private lemma lexIdx_succ_symm_blockIdxEquiv_inr {r : ℕ} (j : Fin (2 ^ r)) :
    (lexIdx (r + 1)).symm (blockIdxEquiv r (.inr j)) = Fin.cons 1 ((lexIdx r).symm j) := by
  rw [blockIdxEquiv_inr_eq_prod, lexIdx_symm_succ_prod]
  rfl

private lemma lexIdx_succ_cons_zero {r : ℕ} (v : Fin r → ZMod 2) :
    lexIdx (r + 1) (Fin.cons 0 v) = blockIdxEquiv r (.inl (lexIdx r v)) := by
  apply (lexIdx (r + 1)).symm.injective
  rw [Equiv.symm_apply_apply, lexIdx_succ_symm_blockIdxEquiv_inl, Equiv.symm_apply_apply]

private lemma lexIdx_succ_cons_one {r : ℕ} (v : Fin r → ZMod 2) :
    lexIdx (r + 1) (Fin.cons 1 v) = blockIdxEquiv r (.inr (lexIdx r v)) := by
  apply (lexIdx (r + 1)).symm.injective
  rw [Equiv.symm_apply_apply, lexIdx_succ_symm_blockIdxEquiv_inr, Equiv.symm_apply_apply]

private lemma eq_finCons_of_zmod2 {r : ℕ} (y : Fin (r + 1) → ZMod 2) :
    (y 0 = 0 ∧ y = Fin.cons 0 (Fin.tail y)) ∨ (y 0 = 1 ∧ y = Fin.cons 1 (Fin.tail y)) := by
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by
    generalize y 0 = z
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hy0 with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact h0
    · rfl
  · right
    refine ⟨h1, ?_⟩
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact h1
    · rfl

end BlockIndexing

/-! ### Affine 2-Plane Lifting and Type 2 Row Construction -/

section AffinePlaneLifting

private lemma zmod2_add_self_fun {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  ext k
  exact CharTwo.add_self_eq_zero (x k)

private lemma zmod2_add_cancel_fun {α : Type*} (x y : α → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_add_self_fun, add_zero]

private lemma finCons_add {r : ℕ} (a₁ a₂ : ZMod 2) (v₁ v₂ : Fin r → ZMod 2) :
    (Fin.cons (α := fun _ ↦ ZMod 2) a₁ v₁ + Fin.cons (α := fun _ ↦ ZMod 2) a₂ v₂) =
      Fin.cons (α := fun _ ↦ ZMod 2) (a₁ + a₂) (v₁ + v₂) := by
  ext k
  refine Fin.cases rfl (fun _ ↦ rfl) k

private lemma finCons_four_plane {r : ℕ} {v₁ v₂ w₁ w₂ : Fin r → ZMod 2}
    (hv : v₁ ≠ v₂) (hsum : v₁ + v₂ = w₁ + w₂) :
    ∃ S : AffineSubspace (ZMod 2) (Fin (r + 1) → ZMod 2),
      (S : Set (Fin (r + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) S.direction = 2 ∧
      ∀ y : Fin (r + 1) → ZMod 2,
        y ∈ S ↔ y = Fin.cons 0 v₁ ∨ y = Fin.cons 0 v₂ ∨
          y = Fin.cons 1 w₁ ∨ y = Fin.cons 1 w₂ := by
  let p₀ : Fin (r + 1) → ZMod 2 := Fin.cons 0 v₁
  let d₁ : Fin (r + 1) → ZMod 2 := Fin.cons 0 (v₁ + v₂)
  let d₂ : Fin (r + 1) → ZMod 2 := Fin.cons 1 (v₁ + w₁)
  have hd₁ : d₁ ≠ 0 := by
    intro h0
    have htail : v₁ + v₂ = 0 := congrArg Fin.tail h0
    apply hv
    have h := congrArg (· + v₂) htail
    rwa [zmod2_add_cancel_fun, zero_add] at h
  have hlin : LinearIndependent (ZMod 2) ![d₁, d₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hc1 : g 1 = 0 := by
      have h0 := congrFun hg 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, d₁, d₂, Fin.cons_zero] at h0
      simpa using h0
    have hg0 : g 0 • d₁ = 0 := by
      rw [hc1, zero_smul, add_zero] at hg
      exact hg
    have hc0 : g 0 = 0 := by
      have hz : g 0 = 0 ∨ g 0 = 1 := by
        generalize g 0 = q
        fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hz with h0 | h1
      · exact h0
      · exfalso
        rw [h1, one_smul] at hg0
        exact hd₁ hg0
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  let S : AffineSubspace (ZMod 2) (Fin (r + 1) → ZMod 2) :=
    AffineSubspace.mk' p₀ (Submodule.span (ZMod 2) (Set.range ![d₁, d₂]))
  refine ⟨S, AffineSubspace.mk'_nonempty p₀ _, ?_, fun y ↦ ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_eq_card hlin, Fintype.card_fin]
  · rw [AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun]
    have hp0d1 : p₀ + d₁ = Fin.cons 0 v₂ := by
      dsimp [p₀, d₁]
      rw [finCons_add, zero_add, ← add_assoc, zmod2_add_self_fun, zero_add]
    have hp0d2 : p₀ + d₂ = Fin.cons 1 w₁ := by
      dsimp [p₀, d₂]
      rw [finCons_add, zero_add, ← add_assoc, zmod2_add_self_fun, zero_add]
    have hp0d12 : p₀ + (d₁ + d₂) = Fin.cons 1 w₂ := by
      dsimp [p₀, d₁, d₂]
      rw [finCons_add, finCons_add, zero_add, zero_add]
      congr 1
      have h1 : v₁ + (v₁ + v₂ + (v₁ + w₁)) = (v₁ + v₁) + (v₁ + v₂ + w₁) := by abel
      rw [h1, zmod2_add_self_fun, zero_add, hsum, add_comm w₁ w₂, add_assoc,
        zmod2_add_self_fun, add_zero]
    constructor
    · rintro ⟨c, hc⟩
      rw [Fin.sum_univ_two] at hc
      have hy_eq : y = p₀ + c 0 • d₁ + c 1 • d₂ := by
        have hsub : y - p₀ = c 0 • d₁ + c 1 • d₂ := hc.symm
        have h := congrArg (· + p₀) hsub
        rw [sub_add_cancel] at h
        rw [h]
        abel
      have hc0 : c 0 = 0 ∨ c 0 = 1 := by
        generalize c 0 = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hc1 : c 1 = 0 ∨ c 1 = 1 := by
        generalize c 1 = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hc0 with h00 | h01 <;> rcases hc1 with h10 | h11
      · left; rw [hy_eq, h00, h10]; simp [p₀]
      · right; right; left; rw [hy_eq, h00, h11]; simp [hp0d2]
      · right; left; rw [hy_eq, h01, h10]; simp [hp0d1]
      · right; right; right
        rw [hy_eq, h01, h11, ← hp0d12, one_smul, one_smul, add_assoc]
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun _ ↦ 0, ?_⟩
        rw [Fin.sum_univ_two]
        simp [p₀]
      · refine ⟨![1, 0], ?_⟩
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero]
        rw [← hp0d1, vsub_eq_sub, add_sub_cancel_left]
      · refine ⟨![0, 1], ?_⟩
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, zero_add]
        rw [← hp0d2, vsub_eq_sub, add_sub_cancel_left]
      · refine ⟨![1, 1], ?_⟩
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
        rw [← hp0d12, vsub_eq_sub, add_sub_cancel_left]

private def rowVecOfPair {r : ℕ} (sx sy : Fin (2 ^ r) → ℤ) : Fin (2 ^ (r + 1)) → ℤ :=
  fun j ↦ (2 : ℤ) ^ r * Sum.elim sx sy ((blockIdxEquiv r).symm j)

private lemma rowVecOfPair_inl {r : ℕ} (sx sy : Fin (2 ^ r) → ℤ) (j : Fin (2 ^ r)) :
    rowVecOfPair sx sy (blockIdxEquiv r (.inl j)) = (2 : ℤ) ^ r * sx j := by
  simp [rowVecOfPair]

private lemma rowVecOfPair_inr {r : ℕ} (sx sy : Fin (2 ^ r) → ℤ) (j : Fin (2 ^ r)) :
    rowVecOfPair sx sy (blockIdxEquiv r (.inr j)) = (2 : ℤ) ^ r * sy j := by
  simp [rowVecOfPair]

private lemma isTypeTwoVector_rowVecOfPair {r : ℕ}
    {x y : Fin (2 ^ r) → ZMod 2} {sx sy : Fin (2 ^ r) → ℤ}
    {j₁ j₂ k₁ k₂ : Fin (2 ^ r)} (hj : j₁ ≠ j₂)
    (hx_supp : ∀ j, x j = 1 ↔ j = j₁ ∨ j = j₂)
    (hy_supp : ∀ k, y k = 1 ↔ k = k₁ ∨ k = k₂)
    (hsig : (lexIdx r).symm j₁ + (lexIdx r).symm j₂ =
      (lexIdx r).symm k₁ + (lexIdx r).symm k₂)
    (hsx : ∀ j, (x j = 1 → sx j = 1 ∨ sx j = -1) ∧ (x j ≠ 1 → sx j = 0))
    (hsy : ∀ k, (y k = 1 → sy k = 1 ∨ sy k = -1) ∧ (y k ≠ 1 → sy k = 0))
    (hparity :
      ((#{j : Fin (2 ^ r) | sx j = 1} = 0 ∨ #{j : Fin (2 ^ r) | sx j = 1} = 2) ∧
        #{k : Fin (2 ^ r) | sy k = 1} = 1) ∨
      (#{j : Fin (2 ^ r) | sx j = 1} = 1 ∧
        (#{k : Fin (2 ^ r) | sy k = 1} = 0 ∨ #{k : Fin (2 ^ r) | sy k = 1} = 2))) :
    IsTypeTwoVector (r + 1) (rowVecOfPair sx sy) := by
  classical
  have hv : (lexIdx r).symm j₁ ≠ (lexIdx r).symm j₂ := fun h ↦ hj ((lexIdx r).symm.injective h)
  obtain ⟨S, hSne, hSdim, hSmem⟩ :=
    finCons_four_plane hv hsig
  refine isTypeTwoVector_iff.mpr ⟨S, hSne, hSdim, ?_, ?_, ?_⟩
  · intro z hz
    rcases eq_finCons_of_zmod2 z with ⟨_, hz0⟩ | ⟨_, hz1⟩
    · rw [hz0, lexIdx_succ_cons_zero, rowVecOfPair_inl]
      have hne : lexIdx r (Fin.tail z) ≠ j₁ ∧ lexIdx r (Fin.tail z) ≠ j₂ := by
        constructor <;> intro hEq <;> apply hz <;> rw [hSmem, hz0]
        · left; rw [← hEq, Equiv.symm_apply_apply]
        · right; left; rw [← hEq, Equiv.symm_apply_apply]
      have hxn : x (lexIdx r (Fin.tail z)) ≠ 1 := fun hx1 ↦
        ((hx_supp _).mp hx1).elim hne.1 hne.2
      rw [(hsx _).2 hxn, mul_zero]
    · rw [hz1, lexIdx_succ_cons_one, rowVecOfPair_inr]
      have hne : lexIdx r (Fin.tail z) ≠ k₁ ∧ lexIdx r (Fin.tail z) ≠ k₂ := by
        constructor <;> intro hEq <;> apply hz <;> rw [hSmem, hz1]
        · right; right; left; rw [← hEq, Equiv.symm_apply_apply]
        · right; right; right; rw [← hEq, Equiv.symm_apply_apply]
      have hyn : y (lexIdx r (Fin.tail z)) ≠ 1 := fun hy1 ↦
        ((hy_supp _).mp hy1).elim hne.1 hne.2
      rw [(hsy _).2 hyn, mul_zero]
  · intro z hz
    rw [show (r + 1 - 1 : ℕ) = r by omega]
    rw [hSmem z] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [lexIdx_succ_cons_zero, Equiv.apply_symm_apply, rowVecOfPair_inl]
      rcases (hsx j₁).1 ((hx_supp j₁).mpr (Or.inl rfl)) with h | h <;>
        [left; right] <;> rw [h] <;> ring
    · rw [lexIdx_succ_cons_zero, Equiv.apply_symm_apply, rowVecOfPair_inl]
      rcases (hsx j₂).1 ((hx_supp j₂).mpr (Or.inr rfl)) with h | h <;>
        [left; right] <;> rw [h] <;> ring
    · rw [lexIdx_succ_cons_one, Equiv.apply_symm_apply, rowVecOfPair_inr]
      rcases (hsy k₁).1 ((hy_supp k₁).mpr (Or.inl rfl)) with h | h <;>
        [left; right] <;> rw [h] <;> ring
    · rw [lexIdx_succ_cons_one, Equiv.apply_symm_apply, rowVecOfPair_inr]
      rcases (hsy k₂).1 ((hy_supp k₂).mpr (Or.inr rfl)) with h | h <;>
        [left; right] <;> rw [h] <;> ring
  · rw [show (r + 1 - 1 : ℕ) = r by omega]
    have hpow_ne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    let e : (Fin (r + 1) → ZMod 2) ≃ Fin (2 ^ r) ⊕ Fin (2 ^ r) :=
      (lexIdx (r + 1)).trans (blockIdxEquiv r).symm
    have hcard_eq : #{z : Fin (r + 1) → ZMod 2 | rowVecOfPair sx sy (lexIdx (r + 1) z) =
        (2 : ℤ) ^ r} =
        #{j : Fin (2 ^ r) | sx j = 1} + #{k : Fin (2 ^ r) | sy k = 1} := by
      have h1 : #{z : Fin (r + 1) → ZMod 2 | rowVecOfPair sx sy (lexIdx (r + 1) z) =
            (2 : ℤ) ^ r} =
          #{p : Fin (2 ^ r) ⊕ Fin (2 ^ r) | (2 : ℤ) ^ r * Sum.elim sx sy p = (2 : ℤ) ^ r} := by
        refine Finset.card_bij (fun z _ ↦ e z) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          simpa [e, rowVecOfPair] using hz
        · intro z₁ _ z₂ _ hEq
          exact e.injective hEq
        · intro p hp
          refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
          have hp' := (Finset.mem_filter.mp hp).2
          simpa [e, rowVecOfPair] using hp'
      have h2 : (Finset.univ.filter fun p : Fin (2 ^ r) ⊕ Fin (2 ^ r) ↦
            (2 : ℤ) ^ r * Sum.elim sx sy p = (2 : ℤ) ^ r) =
          (Finset.univ.filter fun j : Fin (2 ^ r) ↦ sx j = 1).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun k : Fin (2 ^ r) ↦ sy k = 1).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext p
        cases p with
        | inl j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
            exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h ↦ mul_left_cancel₀ hpow_ne (h.trans (mul_one _).symm),
            fun h ↦ by rw [h, mul_one]⟩
        | inr k =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
            reduceCtorEq, and_false, exists_false, exists_eq_right, false_or]
          exact ⟨fun h ↦ mul_left_cancel₀ hpow_ne (h.trans (mul_one _).symm),
            fun h ↦ by rw [h, mul_one]⟩
      have hdisj : Disjoint
          ((Finset.univ.filter fun j : Fin (2 ^ r) ↦ sx j = 1).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ.filter fun k : Fin (2 ^ r) ↦ sy k = 1).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        rintro p hp₁ hp₂
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hp₁ hp₂
        rcases hp₁ with ⟨j, _, rfl⟩
        rcases hp₂ with ⟨k, _, hEq⟩
        cases hEq
      rw [h1, h2, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [hcard_eq]
    rcases hparity with ⟨hx02, hy1⟩ | ⟨hx1, hy02⟩
    · rcases hx02 with h | h <;> rw [h, hy1]
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · rcases hy02 with h | h <;> rw [hx1, h]
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩

end AffinePlaneLifting

/-! ### Matching-Signature Quadruples (`Q_n`) and Cauchy–Schwarz Count -/

section MatchingQuadruples

/-- A quadruple `(A, B, C, D)` of `2^r × 2^r` binary matrices is a *matching quadruple* if each
matrix is 2-regular binary, `A` and `B` share their vertical signature, `C` and `D` share their
vertical signature, `A` and `C` share their horizontal signature, and `B` and `D` share their
horizontal signature. -/
def IsMatchingQuadruple {r : ℕ}
    (A B C D : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) : Prop :=
  IsTwoRegularBinary A ∧ IsTwoRegularBinary B ∧ IsTwoRegularBinary C ∧ IsTwoRegularBinary D ∧
    verticalSig A = verticalSig B ∧ verticalSig C = verticalSig D ∧
    horizontalSig A = horizontalSig C ∧ horizontalSig B = horizontalSig D

/-- Definitional unfolding of `IsMatchingQuadruple`. -/
lemma isMatchingQuadruple_def {r : ℕ}
    (A B C D : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    IsMatchingQuadruple A B C D =
      (IsTwoRegularBinary A ∧ IsTwoRegularBinary B ∧ IsTwoRegularBinary C ∧
        IsTwoRegularBinary D ∧ verticalSig A = verticalSig B ∧ verticalSig C = verticalSig D ∧
        horizontalSig A = horizontalSig C ∧ horizontalSig B = horizontalSig D) :=
  (rfl)

/-- Logical characterization of `IsMatchingQuadruple`. -/
@[simp, grind =]
lemma isMatchingQuadruple_iff {r : ℕ}
    {A B C D : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    IsMatchingQuadruple A B C D ↔
      IsTwoRegularBinary A ∧ IsTwoRegularBinary B ∧ IsTwoRegularBinary C ∧ IsTwoRegularBinary D ∧
        verticalSig A = verticalSig B ∧ verticalSig C = verticalSig D ∧
        horizontalSig A = horizontalSig C ∧ horizontalSig B = horizontalSig D :=
  Iff.rfl

/-- Finite set of all matching quadruples `((A, B), (C, D))` of `2^r × 2^r` matrices. -/
noncomputable def matchingQuadrupleFinset (r : ℕ) :
    Finset ((Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2) ×
        Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) ×
      (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2) ×
        Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))) :=
  by classical
    exact Finset.univ.filter fun q ↦ IsMatchingQuadruple q.1.1 q.1.2 q.2.1 q.2.2

/-- Membership characterization for `matchingQuadrupleFinset r`. -/
@[simp, grind =]
lemma mem_matchingQuadrupleFinset_iff {r : ℕ}
    {q : (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2) ×
        Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) ×
      (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2) ×
        Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))} :
    q ∈ matchingQuadrupleFinset r ↔ IsMatchingQuadruple q.1.1 q.1.2 q.2.1 q.2.2 := by
  classical
  simp [matchingQuadrupleFinset]

/-- Double Cauchy–Schwarz bound: `twoRegularCount r ^ 4 ≤ sigCount r ^ 4 * |Q_n|`. -/
theorem pow_four_twoRegularCount_le_sigCount_mul_quadruple (r : ℕ) :
    (twoRegularCount r) ^ 4 ≤ (sigCount r) ^ 4 * #(matchingQuadrupleFinset r) := by
  classical
  let X := twoRegularFinset r
  let Y := verticalSigSet r
  let F₁ : X → Y := fun A ↦
    ⟨verticalSig A.1, mem_verticalSigSet_iff.mpr ⟨A.1, mem_twoRegularFinset_iff.mp A.2, rfl⟩⟩
  have h1 := card_mul_le_card_eq_pairs F₁
  let P_vert : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ F₁ p.1 = F₁ p.2
  have h1' : (twoRegularCount r) ^ 2 ≤ sigCount r * #P_vert := by
    simpa only [X, Y, P_vert, twoRegularCount_def, sigCount_def, Fintype.card_coe] using h1
  let H := horizontalSigSet r
  let F₂ : P_vert → H × H := fun p ↦
    (⟨horizontalSig p.1.1.1,
      mem_horizontalSigSet_iff.mpr ⟨p.1.1.1, mem_twoRegularFinset_iff.mp p.1.1.2, rfl⟩⟩,
     ⟨horizontalSig p.1.2.1,
      mem_horizontalSigSet_iff.mpr ⟨p.1.2.1, mem_twoRegularFinset_iff.mp p.1.2.2, rfl⟩⟩)
  have h2 := card_mul_le_card_eq_pairs F₂
  let P_quad : Finset (P_vert × P_vert) :=
    Finset.univ.filter fun q : P_vert × P_vert ↦ F₂ q.1 = F₂ q.2
  have h2' : (#P_vert) ^ 2 ≤ (sigCount r) ^ 2 * #P_quad := by
    have hcardH : Fintype.card (H × H) = (sigCount r) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_coe, card_horizontalSigSet_eq, sq]
    simpa only [P_quad, Fintype.card_coe, hcardH] using h2
  have hinj : #P_quad ≤ #(matchingQuadrupleFinset r) := by
    let φ : P_quad → matchingQuadrupleFinset r := fun q ↦
      ⟨((q.1.1.1.1.1, q.1.1.1.2.1), (q.1.2.1.1.1, q.1.2.1.2.1)), by
        have hmem := (Finset.mem_filter.mp q.2).2
        have hv1 := (Finset.mem_filter.mp q.1.1.2).2
        have hv2 := (Finset.mem_filter.mp q.1.2.2).2
        have hv1' : verticalSig q.1.1.1.1.1 = verticalSig q.1.1.1.2.1 :=
          congrArg Subtype.val hv1
        have hv2' : verticalSig q.1.2.1.1.1 = verticalSig q.1.2.1.2.1 :=
          congrArg Subtype.val hv2
        have hh1' : horizontalSig q.1.1.1.1.1 = horizontalSig q.1.2.1.1.1 :=
          congrArg (fun p ↦ p.1.1) hmem
        have hh2' : horizontalSig q.1.1.1.2.1 = horizontalSig q.1.2.1.2.1 :=
          congrArg (fun p ↦ p.2.1) hmem
        exact mem_matchingQuadrupleFinset_iff.mpr
          ⟨mem_twoRegularFinset_iff.mp q.1.1.1.1.2,
           mem_twoRegularFinset_iff.mp q.1.1.1.2.2,
           mem_twoRegularFinset_iff.mp q.1.2.1.1.2,
           mem_twoRegularFinset_iff.mp q.1.2.1.2.2,
           hv1', hv2', hh1', hh2'⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hEq
      apply Subtype.ext
      have h11 : q₁.1.1.1.1.1 = q₂.1.1.1.1.1 := congrArg (fun z ↦ z.1.1.1) hEq
      have h12 : q₁.1.1.1.2.1 = q₂.1.1.1.2.1 := congrArg (fun z ↦ z.1.1.2) hEq
      have h21 : q₁.1.2.1.1.1 = q₂.1.2.1.1.1 := congrArg (fun z ↦ z.1.2.1) hEq
      have h22 : q₁.1.2.1.2.1 = q₂.1.2.1.2.1 := congrArg (fun z ↦ z.1.2.2) hEq
      exact Prod.ext
        (Subtype.ext (Prod.ext (Subtype.ext h11) (Subtype.ext h12)))
        (Subtype.ext (Prod.ext (Subtype.ext h21) (Subtype.ext h22)))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  calc
    (twoRegularCount r) ^ 4 = ((twoRegularCount r) ^ 2) ^ 2 := by ring
    _ ≤ (sigCount r * #P_vert) ^ 2 := Nat.pow_le_pow_left h1' 2
    _ = (sigCount r) ^ 2 * (#P_vert) ^ 2 := by ring
    _ ≤ (sigCount r) ^ 2 * ((sigCount r) ^ 2 * #P_quad) :=
        Nat.mul_le_mul_left _ h2'
    _ ≤ (sigCount r) ^ 2 * ((sigCount r) ^ 2 * #(matchingQuadrupleFinset r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
    _ = (sigCount r) ^ 4 * #(matchingQuadrupleFinset r) := by ring

end MatchingQuadruples

/-! ### Signed Block Matrix Construction and 32-Way Type 2 Injection -/

section BlockBentSquares

/-- Scaled `2^(r+1) × 2^(r+1)` integer matrix constructed from four `2^r × 2^r` signed block
matrices `(sA, sB, sC, sD)`. -/
def blockSignedMatrix {r : ℕ}
    (sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) :
    Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℤ :=
  ((2 : ℤ) ^ r) •
    Matrix.reindex (blockIdxEquiv r) (blockIdxEquiv r) (Matrix.fromBlocks sA sB sC sD)

/-- Definitional unfolding of `blockSignedMatrix`. -/
lemma blockSignedMatrix_def {r : ℕ}
    (sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) :
    blockSignedMatrix sA sB sC sD =
      ((2 : ℤ) ^ r) •
        Matrix.reindex (blockIdxEquiv r) (blockIdxEquiv r) (Matrix.fromBlocks sA sB sC sD) :=
  (rfl)

private lemma blockSignedMatrix_transpose {r : ℕ}
    (sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) :
    (blockSignedMatrix sA sB sC sD)ᵀ = blockSignedMatrix sAᵀ sCᵀ sBᵀ sDᵀ := by
  ext i j
  simp only [blockSignedMatrix_def, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1
  cases (blockIdxEquiv r).symm i <;> cases (blockIdxEquiv r).symm j <;> simp

private lemma blockSignedMatrix_injective {r : ℕ}
    {sA₁ sB₁ sC₁ sD₁ sA₂ sB₂ sC₂ sD₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ}
    (hEq : blockSignedMatrix sA₁ sB₁ sC₁ sD₁ = blockSignedMatrix sA₂ sB₂ sC₂ sD₂) :
    sA₁ = sA₂ ∧ sB₁ = sB₂ ∧ sC₁ = sC₂ ∧ sD₁ = sD₂ := by
  have h2 : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hre : Matrix.reindex (blockIdxEquiv r) (blockIdxEquiv r)
        (Matrix.fromBlocks sA₁ sB₁ sC₁ sD₁) =
      Matrix.reindex (blockIdxEquiv r) (blockIdxEquiv r)
        (Matrix.fromBlocks sA₂ sB₂ sC₂ sD₂) :=
    smul_right_injective (Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℤ) h2 hEq
  have hblk : Matrix.fromBlocks sA₁ sB₁ sC₁ sD₁ = Matrix.fromBlocks sA₂ sB₂ sC₂ sD₂ :=
    (Matrix.reindex (blockIdxEquiv r) (blockIdxEquiv r)).injective hre
  rwa [Matrix.fromBlocks_inj] at hblk

private lemma blockSignedMatrix_row_inl {r : ℕ}
    (sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) (i₀ : Fin (2 ^ r)) :
    blockSignedMatrix sA sB sC sD (blockIdxEquiv r (.inl i₀)) =
      rowVecOfPair (sA i₀) (sB i₀) := by
  ext j
  rcases h : (blockIdxEquiv r).symm j with k | k <;>
    simp [blockSignedMatrix_def, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, rowVecOfPair, h]

private lemma blockSignedMatrix_row_inr {r : ℕ}
    (sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) (i₀ : Fin (2 ^ r)) :
    blockSignedMatrix sA sB sC sD (blockIdxEquiv r (.inr i₀)) =
      rowVecOfPair (sC i₀) (sD i₀) := by
  ext j
  rcases h : (blockIdxEquiv r).symm j with k | k <;>
    simp [blockSignedMatrix_def, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, rowVecOfPair, h]

private lemma isBalancedSigning_transpose {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ} (hM : IsBalancedSigning A M) :
    IsBalancedSigning Aᵀ Mᵀ := by
  rw [isBalancedSigning_iff] at hM ⊢
  exact ⟨fun i j ↦ hM.1 j i, hM.2.2, hM.2.1⟩

private lemma isUniformSigning_transpose {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ} (hM : IsUniformSigning A M) :
    IsUniformSigning Aᵀ Mᵀ := by
  rw [isUniformSigning_iff] at hM ⊢
  rcases hM with rfl | rfl
  · left; ext i j; rfl
  · right; ext i j; rfl

private lemma IsUniformSigning.row_card_pos_eq_zero_or_two {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ} (hM : IsUniformSigning A M) (i : Fin (2 ^ r)) :
    (#{j : Fin (2 ^ r) | M i j = 1} = 0 ∨ #{j : Fin (2 ^ r) | M i j = 1} = 2) ∧
      (∀ j, (A i j = 1 → M i j = 1 ∨ M i j = -1) ∧ (A i j ≠ 1 → M i j = 0)) := by
  rw [isUniformSigning_iff] at hM
  rcases hM with rfl | rfl
  · refine ⟨Or.inr ?_, fun j ↦ ⟨fun h ↦ Or.inl (by simp [h]), fun h ↦ by simp [h]⟩⟩
    have hfilt : Finset.univ.filter
        (fun j : Fin (2 ^ r) ↦ (Matrix.of fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) i j = 1) =
        Finset.univ.filter (fun j : Fin (2 ^ r) ↦ A i j = 1) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Matrix.of_apply]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 h⟩
    rw [hfilt, (isTwoRegularBinary_iff.mp hA).1 i]
  · refine ⟨Or.inl ?_, fun j ↦ ⟨fun h ↦ Or.inr (by simp [h]), fun h ↦ by simp [h]⟩⟩
    have hfilt : Finset.univ.filter
        (fun j : Fin (2 ^ r) ↦
          (Matrix.of fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0) i j = 1) = ∅ := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Matrix.of_apply]
      split_ifs <;> decide
    rw [hfilt, Finset.card_empty]

private lemma isTypeTwoVector_row_pair {r : ℕ}
    {X Y : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    (hX : IsTwoRegularBinary X) (hY : IsTwoRegularBinary Y)
    (hsig : verticalSig X = verticalSig Y)
    {sX sY : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ}
    (hs : (IsUniformSigning X sX ∧ IsBalancedSigning Y sY) ∨
      (IsBalancedSigning X sX ∧ IsUniformSigning Y sY))
    (i₀ : Fin (2 ^ r)) :
    IsTypeTwoVector (r + 1) (rowVecOfPair (sX i₀) (sY i₀)) := by
  obtain ⟨j₁, j₂, hjne, hjpair⟩ := hX.exists_row_pair i₀
  obtain ⟨k₁, k₂, hkne, hkpair⟩ := hY.exists_row_pair i₀
  have hX_supp : ∀ j, X i₀ j = 1 ↔ j = j₁ ∨ j = j₂ := fun j ↦ by
    have hm : j ∈ Finset.univ.filter (fun j ↦ X i₀ j = 1) ↔ j ∈ ({j₁, j₂} : Finset _) := by
      rw [hjpair]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using hm
  have hY_supp : ∀ k, Y i₀ k = 1 ↔ k = k₁ ∨ k = k₂ := fun k ↦ by
    have hm : k ∈ Finset.univ.filter (fun k ↦ Y i₀ k = 1) ↔ k ∈ ({k₁, k₂} : Finset _) := by
      rw [hkpair]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using hm
  have hvsig : (lexIdx r).symm j₁ + (lexIdx r).symm j₂ =
      (lexIdx r).symm k₁ + (lexIdx r).symm k₂ := by
    have h := congrFun hsig i₀
    rw [verticalSig_def, hjpair, Finset.sum_pair hjne,
      verticalSig_def, hkpair, Finset.sum_pair hkne] at h
    exact h
  rcases hs with ⟨hU, hB⟩ | ⟨hB, hU⟩
  · have hUx := hU.row_card_pos_eq_zero_or_two hX i₀
    refine isTypeTwoVector_rowVecOfPair hjne hX_supp hY_supp hvsig hUx.2
      (fun k ↦ (isBalancedSigning_iff.mp hB).1 i₀ k) (Or.inl ⟨hUx.1, ?_⟩)
    exact (isBalancedSigning_iff.mp hB).2.1 i₀
  · have hUy := hU.row_card_pos_eq_zero_or_two hY i₀
    refine isTypeTwoVector_rowVecOfPair hjne hX_supp hY_supp hvsig
      (fun j ↦ (isBalancedSigning_iff.mp hB).1 i₀ j) hUy.2 (Or.inr ⟨?_, hUy.1⟩)
    exact (isBalancedSigning_iff.mp hB).2.1 i₀

private lemma isTwoRegularBinary.one_le_dim {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    1 ≤ r := by
  by_contra hr
  have hr0 : r = 0 := by omega
  subst hr0
  have h0 := (isTwoRegularBinary_iff.mp hA).1 0
  have hle : #{j : Fin (2 ^ 0) | A 0 j = 1} ≤ Fintype.card (Fin (2 ^ 0)) :=
    Finset.card_le_univ _
  simp at h0 hle
  omega

private lemma isBentSquare_and_typeTwo_blockSignedMatrix {r : ℕ}
    {A B C D : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    (hq : IsMatchingQuadruple A B C D)
    {sA sB sC sD : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ}
    (hs :
      (IsUniformSigning A sA ∧ IsBalancedSigning B sB ∧
        IsBalancedSigning C sC ∧ IsUniformSigning D sD) ∨
      (IsBalancedSigning A sA ∧ IsUniformSigning B sB ∧
        IsUniformSigning C sC ∧ IsBalancedSigning D sD)) :
    IsBentSquare (r + 1) (blockSignedMatrix sA sB sC sD) ∧
      (∀ i, IsTypeTwoVector (r + 1) (blockSignedMatrix sA sB sC sD i)) ∧
      (∀ j, IsTypeTwoVector (r + 1) ((blockSignedMatrix sA sB sC sD)ᵀ j)) := by
  rcases isMatchingQuadruple_iff.mp hq with ⟨hA, hB, hC, hD, hvAB, hvCD, hhAC, hhBD⟩
  have hr1 : 1 ≤ r := isTwoRegularBinary.one_le_dim hA
  have hm2 : 2 ≤ r + 1 := by omega
  have hrows : ∀ i : Fin (2 ^ (r + 1)),
      IsTypeTwoVector (r + 1) (blockSignedMatrix sA sB sC sD i) := by
    intro i
    obtain ⟨p, rfl⟩ := (blockIdxEquiv r).surjective i
    cases p with
    | inl i₀ =>
      rw [blockSignedMatrix_row_inl]
      refine isTypeTwoVector_row_pair hA hB hvAB ?_ i₀
      rcases hs with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    | inr i₀ =>
      rw [blockSignedMatrix_row_inr]
      refine isTypeTwoVector_row_pair hC hD hvCD ?_ i₀
      rcases hs with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
  have hcols : ∀ j : Fin (2 ^ (r + 1)),
      IsTypeTwoVector (r + 1) ((blockSignedMatrix sA sB sC sD)ᵀ j) := by
    intro j
    rw [blockSignedMatrix_transpose]
    obtain ⟨p, rfl⟩ := (blockIdxEquiv r).surjective j
    cases p with
    | inl j₀ =>
      rw [blockSignedMatrix_row_inl]
      rw [horizontalSig_def, horizontalSig_def] at hhAC
      refine isTypeTwoVector_row_pair (isTwoRegularBinary_transpose hA)
        (isTwoRegularBinary_transpose hC) hhAC ?_ j₀
      rcases hs with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
      · exact Or.inl ⟨isUniformSigning_transpose h1, isBalancedSigning_transpose h3⟩
      · exact Or.inr ⟨isBalancedSigning_transpose h1, isUniformSigning_transpose h3⟩
    | inr j₀ =>
      rw [blockSignedMatrix_row_inr]
      rw [horizontalSig_def, horizontalSig_def] at hhBD
      refine isTypeTwoVector_row_pair (isTwoRegularBinary_transpose hB)
        (isTwoRegularBinary_transpose hD) hhBD ?_ j₀
      rcases hs with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩
      · exact Or.inr ⟨isBalancedSigning_transpose h2, isUniformSigning_transpose h4⟩
      · exact Or.inl ⟨isUniformSigning_transpose h2, isBalancedSigning_transpose h4⟩
  refine ⟨isBentSquare_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, hrows, hcols⟩
  · exact isWalshSpectrum_iff.mpr
      (Exists.imp (fun _ h ↦ h.2) ((isTypeTwoVector_iff_exists_isEAEquivalent hm2).mp (hrows i)))
  · exact isWalshSpectrum_iff.mpr
      (Exists.imp (fun _ h ↦ h.2) ((isTypeTwoVector_iff_exists_isEAEquivalent hm2).mp (hcols j)))

private def uniformChoice {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (b : Bool) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
  Matrix.of fun i j ↦ if A i j = 1 then (if b then 1 else -1) else 0

private lemma uniformChoice_isUniform {r : ℕ}
    (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) (b : Bool) :
    IsUniformSigning A (uniformChoice A b) := by
  cases b
  · exact isUniformSigning_iff.mpr (Or.inr rfl)
  · exact isUniformSigning_iff.mpr (Or.inl rfl)

private lemma uniformChoice_not_balanced {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) (b : Bool) :
    ¬IsBalancedSigning A (uniformChoice A b) := by
  have hu := uniformSignings_distinct_and_not_balanced hA
  cases b
  · exact hu.2.2.2.2
  · exact hu.2.2.2.1

private lemma uniformChoice_injective {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    Function.Injective (uniformChoice A) := by
  have hu := uniformSignings_distinct_and_not_balanced hA
  intro b₁ b₂ hEq
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd hEq.symm hu.1
  · exact absurd hEq hu.1
  · rfl

private noncomputable def balancedChoice {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (b : Bool) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
  let h := exists_two_balancedSignings hA
  if b then h.choose else h.choose_spec.choose

private lemma balancedChoice_isBalanced {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (b : Bool) : IsBalancedSigning A (balancedChoice hA b) := by
  dsimp [balancedChoice]
  split_ifs
  · exact (exists_two_balancedSignings hA).choose_spec.choose_spec.2.1
  · exact (exists_two_balancedSignings hA).choose_spec.choose_spec.2.2

private lemma balancedChoice_injective {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    Function.Injective (balancedChoice hA) := by
  intro b₁ b₂ hEq
  dsimp [balancedChoice] at hEq
  have hne := (exists_two_balancedSignings hA).choose_spec.choose_spec.1
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd hEq.symm hne
  · exact absurd hEq hne
  · rfl

private lemma support_uniformChoice {r : ℕ}
    (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) (b : Bool) (i j : Fin (2 ^ r)) :
    uniformChoice A b i j ≠ 0 ↔ A i j = 1 := by
  change (if A i j = 1 then (if b then (1 : ℤ) else -1) else 0) ≠ 0 ↔ A i j = 1
  by_cases h : A i j = 1
  · simp only [h, ↓reduceIte]
    exact ⟨fun _ ↦ trivial, fun _ ↦ by cases b <;> decide⟩
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]

private lemma support_balancedChoice {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (b : Bool) (i j : Fin (2 ^ r)) :
    balancedChoice hA b i j ≠ 0 ↔ A i j = 1 := by
  have hb := (isBalancedSigning_iff.mp (balancedChoice_isBalanced hA b)).1 i j
  constructor
  · intro hne
    by_contra hA0
    exact hne (hb.2 hA0)
  · intro hA1
    rcases hb.1 hA1 with h1 | h1 <;> rw [h1] <;> decide

private noncomputable def mkSignedQuad {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) :
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ × Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ ×
      Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ × Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
  let hq := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
  if c.1 then
    (balancedChoice hq.1 c.2.1, uniformChoice q.1.1.2 c.2.2.1,
     uniformChoice q.1.2.1 c.2.2.2.1, balancedChoice hq.2.2.2.1 c.2.2.2.2)
  else
    (uniformChoice q.1.1.1 c.2.1, balancedChoice hq.2.1 c.2.2.1,
     balancedChoice hq.2.2.1 c.2.2.2.1, uniformChoice q.1.2.2 c.2.2.2.2)

private lemma mkSignedQuad_true {r : ℕ} (q : matchingQuadrupleFinset r)
    (bA bB bC bD : Bool) :
    let hq := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
    mkSignedQuad q (true, bA, bB, bC, bD) =
      (balancedChoice hq.1 bA, uniformChoice q.1.1.2 bB,
       uniformChoice q.1.2.1 bC, balancedChoice hq.2.2.2.1 bD) :=
  rfl

private lemma mkSignedQuad_false {r : ℕ} (q : matchingQuadrupleFinset r)
    (bA bB bC bD : Bool) :
    let hq := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
    mkSignedQuad q (false, bA, bB, bC, bD) =
      (uniformChoice q.1.1.1 bA, balancedChoice hq.2.1 bB,
       balancedChoice hq.2.2.1 bC, uniformChoice q.1.2.2 bD) :=
  rfl

private lemma support_mkSignedQuad_A {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) (i j : Fin (2 ^ r)) :
    (mkSignedQuad q c).1 i j ≠ 0 ↔ q.1.1.1 i j = 1 := by
  have hqr := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
  rcases c with ⟨g, bA, bB, bC, bD⟩
  cases g
  · rw [mkSignedQuad_false]; exact support_uniformChoice _ _ i j
  · rw [mkSignedQuad_true]; exact support_balancedChoice hqr.1 _ i j

private lemma support_mkSignedQuad_B {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) (i j : Fin (2 ^ r)) :
    (mkSignedQuad q c).2.1 i j ≠ 0 ↔ q.1.1.2 i j = 1 := by
  have hqr := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
  rcases c with ⟨g, bA, bB, bC, bD⟩
  cases g
  · rw [mkSignedQuad_false]; exact support_balancedChoice hqr.2.1 _ i j
  · rw [mkSignedQuad_true]; exact support_uniformChoice _ _ i j

private lemma support_mkSignedQuad_C {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) (i j : Fin (2 ^ r)) :
    (mkSignedQuad q c).2.2.1 i j ≠ 0 ↔ q.1.2.1 i j = 1 := by
  have hqr := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
  rcases c with ⟨g, bA, bB, bC, bD⟩
  cases g
  · rw [mkSignedQuad_false]; exact support_balancedChoice hqr.2.2.1 _ i j
  · rw [mkSignedQuad_true]; exact support_uniformChoice _ _ i j

private lemma support_mkSignedQuad_D {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) (i j : Fin (2 ^ r)) :
    (mkSignedQuad q c).2.2.2 i j ≠ 0 ↔ q.1.2.2 i j = 1 := by
  have hqr := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q.2)
  rcases c with ⟨g, bA, bB, bC, bD⟩
  cases g
  · rw [mkSignedQuad_false]; exact support_uniformChoice _ _ i j
  · rw [mkSignedQuad_true]; exact support_balancedChoice hqr.2.2.2.1 _ i j

private lemma zmod2_eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  have ha : a = 0 ∨ a = 1 := by
    generalize a = z
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hb : b = 0 ∨ b = 1 := by
    generalize b = z
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

private lemma mkSignedQuad_isBentSquare {r : ℕ} (q : matchingQuadrupleFinset r)
    (c : Bool × Bool × Bool × Bool × Bool) :
    IsBentSquare (r + 1) (let s := mkSignedQuad q c; blockSignedMatrix s.1 s.2.1 s.2.2.1 s.2.2.2) ∧
      (∀ i, IsTypeTwoVector (r + 1)
        (let s := mkSignedQuad q c; blockSignedMatrix s.1 s.2.1 s.2.2.1 s.2.2.2 i)) ∧
      (∀ j, IsTypeTwoVector (r + 1)
        (let s := mkSignedQuad q c; (blockSignedMatrix s.1 s.2.1 s.2.2.1 s.2.2.2)ᵀ j)) := by
  have hq := mem_matchingQuadrupleFinset_iff.mp q.2
  have hqr := isMatchingQuadruple_iff.mp hq
  rcases c with ⟨g, bA, bB, bC, bD⟩
  cases g
  · rw [mkSignedQuad_false]
    refine isBentSquare_and_typeTwo_blockSignedMatrix hq (Or.inl ?_)
    refine ⟨uniformChoice_isUniform _ bA, balancedChoice_isBalanced hqr.2.1 bB,
      balancedChoice_isBalanced hqr.2.2.1 bC, uniformChoice_isUniform _ bD⟩
  · rw [mkSignedQuad_true]
    refine isBentSquare_and_typeTwo_blockSignedMatrix hq (Or.inr ?_)
    refine ⟨balancedChoice_isBalanced hqr.1 bA, uniformChoice_isUniform _ bB,
      uniformChoice_isUniform _ bC, balancedChoice_isBalanced hqr.2.2.2.1 bD⟩

private lemma mkSignedQuad_injective (r : ℕ) :
    Function.Injective (fun p : matchingQuadrupleFinset r × (Bool × Bool × Bool × Bool × Bool) ↦
      let s := mkSignedQuad p.1 p.2
      blockSignedMatrix s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  rintro ⟨q₁, ⟨g₁, bA₁, bB₁, bC₁, bD₁⟩⟩ ⟨q₂, ⟨g₂, bA₂, bB₂, bC₂, bD₂⟩⟩ hEq
  dsimp only at hEq
  obtain ⟨hsA, hsB, hsC, hsD⟩ := blockSignedMatrix_injective hEq
  have hA : q₁.1.1.1 = q₂.1.1.1 := Matrix.ext fun i j ↦ zmod2_eq_of_eq_one_iff <| by
    rw [← support_mkSignedQuad_A q₁ _ i j, ← support_mkSignedQuad_A q₂ _ i j, hsA]
  have hB : q₁.1.1.2 = q₂.1.1.2 := Matrix.ext fun i j ↦ zmod2_eq_of_eq_one_iff <| by
    rw [← support_mkSignedQuad_B q₁ _ i j, ← support_mkSignedQuad_B q₂ _ i j, hsB]
  have hC : q₁.1.2.1 = q₂.1.2.1 := Matrix.ext fun i j ↦ zmod2_eq_of_eq_one_iff <| by
    rw [← support_mkSignedQuad_C q₁ _ i j, ← support_mkSignedQuad_C q₂ _ i j, hsC]
  have hD : q₁.1.2.2 = q₂.1.2.2 := Matrix.ext fun i j ↦ zmod2_eq_of_eq_one_iff <| by
    rw [← support_mkSignedQuad_D q₁ _ i j, ← support_mkSignedQuad_D q₂ _ i j, hsD]
  have hq : q₁ = q₂ := Subtype.ext (Prod.ext (Prod.ext hA hB) (Prod.ext hC hD))
  subst hq
  have hqr := isMatchingQuadruple_iff.mp (mem_matchingQuadrupleFinset_iff.mp q₁.2)
  cases g₁ <;> cases g₂
  · rw [mkSignedQuad_false, mkSignedQuad_false] at hsA hsB hsC hsD
    dsimp only at hsA hsB hsC hsD
    have eA := uniformChoice_injective hqr.1 hsA
    have eB := balancedChoice_injective hqr.2.1 hsB
    have eC := balancedChoice_injective hqr.2.2.1 hsC
    have eD := uniformChoice_injective hqr.2.2.2.1 hsD
    subst eA; subst eB; subst eC; subst eD; rfl
  · exfalso
    rw [mkSignedQuad_false, mkSignedQuad_true] at hsA
    dsimp only at hsA
    have hbal := balancedChoice_isBalanced hqr.1 bA₂
    rw [← hsA] at hbal
    exact uniformChoice_not_balanced hqr.1 bA₁ hbal
  · exfalso
    rw [mkSignedQuad_true, mkSignedQuad_false] at hsA
    dsimp only at hsA
    have hbal := balancedChoice_isBalanced hqr.1 bA₁
    rw [hsA] at hbal
    exact uniformChoice_not_balanced hqr.1 bA₂ hbal
  · rw [mkSignedQuad_true, mkSignedQuad_true] at hsA hsB hsC hsD
    dsimp only at hsA hsB hsC hsD
    have eA := balancedChoice_injective hqr.1 hsA
    have eB := uniformChoice_injective hqr.2.1 hsB
    have eC := uniformChoice_injective hqr.2.2.1 hsC
    have eD := balancedChoice_injective hqr.2.2.2.1 hsD
    subst eA; subst eB; subst eC; subst eD; rfl

/-- Each matching quadruple yields at least `32` distinct Type 2 bent squares of order `2^(r+1)`,
giving `32 * |Q_n| ≤ bentCount (2 * (r + 1))`. -/
theorem thirtyTwo_mul_matchingQuadruple_le_bentCount (r : ℕ) :
    32 * #(matchingQuadrupleFinset r) ≤ bentCount (2 * (r + 1)) := by
  classical
  let φ : matchingQuadrupleFinset r × (Bool × Bool × Bool × Bool × Bool) →
      {f : (Fin (2 * (r + 1)) → ZMod 2) → ZMod 2 // IsBent f} :=
    fun p ↦ (bentSquareEquiv (r + 1)).symm
      ⟨let s := mkSignedQuad p.1 p.2; blockSignedMatrix s.1 s.2.1 s.2.2.1 s.2.2.2,
        (mkSignedQuad_isBentSquare p.1 p.2).1⟩
  have hφ : Function.Injective φ := by
    intro p₁ p₂ hEq
    have hsub := (bentSquareEquiv (r + 1)).symm.injective hEq
    have hval := congrArg
      (fun x : {B : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℤ // IsBentSquare (r + 1) B} ↦
        x.1) hsub
    exact mkSignedQuad_injective r hval
  have hle := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at hle
  have hbent : Fintype.card {f : (Fin (2 * (r + 1)) → ZMod 2) → ZMod 2 // IsBent f} =
      bentCount (2 * (r + 1)) := by
    rw [bentCount_eq_natCard, Nat.card_eq_fintype_card]
  rw [hbent] at hle
  simpa [mul_comm, mul_assoc] using hle

/-- **Equation `specific` (integer product form)**:
`32 * twoRegularCount r ^ 4 ≤ sigCount r ^ 4 * bentCount (2 * (r + 1))`. -/
theorem bentCount_mul_sigCount_pow_four_ge (r : ℕ) :
    32 * (twoRegularCount r) ^ 4 ≤ (sigCount r) ^ 4 * bentCount (2 * (r + 1)) := by
  calc
    32 * (twoRegularCount r) ^ 4
        ≤ 32 * ((sigCount r) ^ 4 * #(matchingQuadrupleFinset r)) :=
          Nat.mul_le_mul_left 32 (pow_four_twoRegularCount_le_sigCount_mul_quadruple r)
    _ = (sigCount r) ^ 4 * (32 * #(matchingQuadrupleFinset r)) := by ring
    _ ≤ (sigCount r) ^ 4 * bentCount (2 * (r + 1)) :=
          Nat.mul_le_mul_left _ (thirtyTwo_mul_matchingQuadruple_le_bentCount r)

/-- Concrete `2`-regular binary matrix of `2 × 2` all-ones blocks on the diagonal for `1 ≤ r`. -/
def twoBlockDiag (r : ℕ) : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val / 2 = j.val / 2 then 1 else 0

/-- For `1 ≤ r`, `twoBlockDiag r` is a `2`-regular binary matrix in `M_{2(r+1)}`. -/
theorem twoBlockDiag_isTwoRegularBinary {r : ℕ} (hr : 1 ≤ r) :
    IsTwoRegularBinary (twoBlockDiag r) := by
  have hpow : ∃ k : ℕ, 2 ^ r = 2 * k :=
    ⟨2 ^ (r - 1), by rw [← pow_succ', show r - 1 + 1 = r by omega]⟩
  rcases hpow with ⟨k, hk⟩
  have hrow : ∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | twoBlockDiag r i j = 1} = 2 := by
    intro i
    have hi : i.val < 2 ^ r := i.isLt
    let j₀ : Fin (2 ^ r) := ⟨2 * (i.val / 2), by omega⟩
    let j₁ : Fin (2 ^ r) := ⟨2 * (i.val / 2) + 1, by omega⟩
    have hjne : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [j₀, j₁] at hv
      omega
    have hfilt : Finset.univ.filter (fun j : Fin (2 ^ r) ↦ twoBlockDiag r i j = 1) = {j₀, j₁} := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, twoBlockDiag, Matrix.of_apply,
        Finset.mem_insert, Finset.mem_singleton]
      split_ifs with h
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        by_cases he : j.val % 2 = 0
        · left; apply Fin.ext; dsimp [j₀]; omega
        · right; apply Fin.ext; dsimp [j₁]; omega
      · refine ⟨fun h1 ↦ absurd h1 (by decide), fun hj ↦ ?_⟩
        exfalso
        rcases hj with rfl | rfl <;> dsimp [j₀, j₁] at h <;> omega
    rw [hfilt, Finset.card_pair hjne]
  refine isTwoRegularBinary_iff.mpr ⟨hrow, fun j ↦ ?_⟩
  have hfilt_eq : Finset.univ.filter (fun i : Fin (2 ^ r) ↦ twoBlockDiag r i j = 1) =
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ twoBlockDiag r j i = 1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [twoBlockDiag, eq_comm]
  rw [hfilt_eq]
  exact hrow j

/-- For `1 ≤ r`, there is at least one vertical signature (`0 < sigCount r`). -/
theorem sigCount_pos {r : ℕ} (hr : 1 ≤ r) : 0 < sigCount r := by
  rw [sigCount_def, Finset.card_pos]
  exact ⟨verticalSig (twoBlockDiag r),
    mem_verticalSigSet_iff.mpr ⟨twoBlockDiag r, twoBlockDiag_isTwoRegularBinary hr, rfl⟩⟩

/-- **Equation `specific`**: for every even `n ≥ 4`, with `r = n / 2 - 1`,
`32 * m_n^4 / s_n^4 ≤ b_n`. -/
theorem bentCount_ge_specific {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n) :
    32 * (twoRegularCount (n / 2 - 1) : ℝ) ^ 4 / (sigCount (n / 2 - 1) : ℝ) ^ 4 ≤
      (bentCount n : ℝ) := by
  let r := n / 2 - 1
  have hr : 1 ≤ r := by omega
  have hsig : (0 : ℝ) < (sigCount r : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (sigCount_pos hr)) 4
  have hn_eq : 2 * (r + 1) = n := by
    rcases hn_even with ⟨k, hk⟩
    omega
  have hnat := bentCount_mul_sigCount_pow_four_ge r
  rw [hn_eq] at hnat
  rw [div_le_iff₀ hsig]
  have hreal : 32 * (twoRegularCount r : ℝ) ^ 4 ≤ (sigCount r : ℝ) ^ 4 * (bentCount n : ℝ) := by
    exact_mod_cast hnat
  linarith

end BlockBentSquares

end Papers.arxiv_2508_14605

