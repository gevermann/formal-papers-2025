module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2512_23872.DisjunctConstruction
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Tactic.FinCases

/-!
# Code Equivalence, Monomial Equivalence, and Non-Equivalence Examples

This module formalizes the remaining results of Section `\label{sec:equivalence}` of
`arXiv:2512.23872v1`: Remark `\label{remark:mono}` (both its valid scope `n ≤ 3` and `q - 1 ≤ n`
and the `[4, 2, 3]_7` counterexample for `4 ≤ n ≤ q - 2`), the `[3, 2, 2]_4` Reed–Solomon
permutation-equivalence example, the permutation-equivalence proposition (aligned `=` vs general
`IsPermutationEquivalent` plus the `[3, 2, 2]_3` counterexample under independent
`codewordPAryEquiv`), Theorem `\label{thm:monequiv}` (monomial equivalence preservation), and the
three non-monomially-equivalent `[5, 3, 2]_3` codes producing `[27, 16, 4]_2`, `[27, 18, 4]_2`,
and `[27, 16, 4]_2` binary Construction I codes.

## Main declarations

* `Papers.arxiv_2512_23872.isMonomialEquivalent_reedSolomonCode_two_of_le_three`,
  `Papers.arxiv_2512_23872.isPermutationEquivalent_reedSolomonCode_card_sub_one`,
  `Papers.arxiv_2512_23872.isPermutationEquivalent_reedSolomonCode_card`,
  `Papers.arxiv_2512_23872.not_isMonomialEquivalent_reedSolomonCode_zmod7_fin4`,
  `Papers.arxiv_2512_23872.example_f4_rs_322_permutationEquivalent`: valid scope and
  counterexample for `\label{remark:mono}`, and the `[3, 2, 2]_4` Reed–Solomon example.
* `Papers.arxiv_2512_23872.checkedBy_mhParityCheckMatrix_eq_of_permAligned`,
  `Papers.arxiv_2512_23872.isPermutationEquivalent_mhParityCheckMatrix_of_perm`,
  `Papers.arxiv_2512_23872.exists_permEquiv_mds_mhParityCheckMatrix_ne`,
  `Papers.arxiv_2512_23872.isPermutationEquivalent_mhParityCheckMatrix_of_monomial`,
  `Papers.arxiv_2512_23872.isMonomialEquivalent_mhParityCheckMatrix_of_monomial`:
  permutation-equivalence and monomial-equivalence preservation plus the
  `[3, 2, 2]_3` counterexample showing strict equality requires aligned codeword indexing.
* `Papers.arxiv_2512_23872.zmod3TwoZpowers`: `2 : (ZMod 3)ˣ` generates `(ZMod 3)ˣ`.
* `Papers.arxiv_2512_23872.ex46G1`, `ex46G2`, `ex46G3`, `ex46C1`, `ex46C2`, `ex46C3`,
  `ex46_finranks`, `ex46_hammingMinDists`, `ex46C1_weightEnumerator`, `ex46C2_weightEnumerator`,
  `ex46C3_weightEnumerator`, `ex46_pairwise_not_isMonomialEquivalent`, `ex46C1_mh_params`,
  `ex46C2_mh_params`, `ex46C3_mh_params`, `ex46_canonical_mh_params`: exact ternary and binary
  parameters for Example 4.6 (`[5, 3, 2]_3`).

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{remark:mono}` (lines 800–803), the `[3, 2, 2]_4` example (lines 805–861), the
  permutation-equivalence proposition (lines 864–871), `\label{thm:monequiv}` (lines 874–880),
  and the `[5, 3, 2]_3` example (lines 884–903).

## Formalization Notes

* In `\label{remark:mono}` (lines 800–803), two `[n, 2, n - 1]_q` Reed–Solomon codes with
  `n < q` are not always monomially equivalent once `4 ≤ n ≤ q - 2`: `PGL_2(F_q)` preserves
  unlabelled cross-ratios, and we prove `[4, 2, 3]_7` codes on `![0, 1, 2, 3]` and `![0, 1, 2, 4]`
  are not monomially equivalent (`not_isMonomialEquivalent_reedSolomonCode_zmod7_fin4`). The claim
  holds for `n ≤ 3` (via `PGL_2`) and `q - 1 ≤ n` (via affine translations).
* In the permutation-equivalence proposition (lines 864–871), literal equality
  `C(H_{C_1}) = C(H_{C_2})` holds when `H_{C_1}` and `H_{C_2}` share aligned codeword indexing
  matching the coordinate permutation (`checkedBy_mhParityCheckMatrix_eq_of_permAligned`); under
  the independent `p`-ary lexicographic codeword ordering `codewordPAryEquiv`, the binary codes are
  permutation equivalent (`isPermutationEquivalent_mhParityCheckMatrix_of_perm`) but need not be
  equal as subspaces (`exists_permEquiv_mds_mhParityCheckMatrix_ne` over `ZMod 3`).
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators

namespace Papers.arxiv_2512_23872

/-! ### 1. Reed–Solomon Equivalence Scope (`remark:mono`), Counterexample, and `[3, 2, 2]_4` -/

section ReedSolomonEquivalence

private lemma mem_degreeLT_two_iff {F : Type*} [Field F] {f : F[X]} :
    f ∈ Polynomial.degreeLT F 2 ↔ ∃ c₀ c₁ : F, f = C c₀ + C c₁ * X := by
  constructor
  · intro hf
    rw [Polynomial.mem_degreeLT] at hf
    refine ⟨f.coeff 0, f.coeff 1, ?_⟩
    ext k
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, zero_add]
      have hne1 : 1 ≠ m + 2 := by omega
      rw [ite_eq_right hne1, mul_zero]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr (by exact Nat.le_add_left 2 m)))
  · rintro ⟨c₀, c₁, rfl⟩
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c₁) (by norm_cast)

private lemma degree_C_mul_X_add_C_eq_one {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) :
    (C a * X + C b : F[X]).degree = 1 := by
  have h1 : (C a * X : F[X]).degree = 1 := by
    rw [Polynomial.degree_C_mul ha, Polynomial.degree_X]
  have hlt : (C b : F[X]).degree < (C a * X : F[X]).degree := by
    rw [h1]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, h1]

private lemma isPermutationEquivalent_reedSolomonCode_of_affine {F ι : Type*} [Field F]
    (β₁ β₂ : ι → F) (k : ℕ) (a b : F) (ha : a ≠ 0) (e : ι ≃ ι)
    (haff : ∀ i : ι, a * β₁ i + b = β₂ (e i)) :
    TauCeti.IsPermutationEquivalent
      (TauCeti.reedSolomonCode β₁ k) (TauCeti.reedSolomonCode β₂ k) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨e, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, TauCeti.mem_reedSolomonCode, TauCeti.mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfe⟩
    let q : F[X] := f.comp (C a⁻¹ * X + C (-(a⁻¹ * b)))
    refine ⟨q, ?_, fun j ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT] at hf ⊢
      have hdeg := degree_C_mul_X_add_C_eq_one (b := -(a⁻¹ * b)) (inv_ne_zero ha)
      by_cases hf0 : f = 0
      · simp [q, hf0]
      · have hdeg_pos : 0 < (C a⁻¹ * X + C (-(a⁻¹ * b)) : F[X]).degree := by rw [hdeg]; decide
        have hcomp : (f.comp (C a⁻¹ * X + C (-(a⁻¹ * b)))).degree =
            f.degree * (C a⁻¹ * X + C (-(a⁻¹ * b))).degree := by
          rw [Polynomial.degree_comp]; exact hdeg_pos
        rw [show q = f.comp (C a⁻¹ * X + C (-(a⁻¹ * b))) from rfl, hcomp, hdeg, mul_one]
        exact hf
    · have h1 : f.eval (β₁ (e.symm j)) = y j := by
        simpa using hfe (e.symm j)
      have h2 := haff (e.symm j)
      rw [Equiv.apply_symm_apply] at h2
      have hlin : a⁻¹ * β₂ j + -(a⁻¹ * b) = β₁ (e.symm j) := by
        rw [← h2]; field_simp [ha]; ring
      change (f.comp (C a⁻¹ * X + C (-(a⁻¹ * b)))).eval (β₂ j) = y j
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, hlin]
      exact h1
  · rintro ⟨g, hg, hge⟩
    let f : F[X] := g.comp (C a * X + C b)
    refine ⟨f, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT] at hg ⊢
      have hdeg := degree_C_mul_X_add_C_eq_one (b := b) ha
      by_cases hg0 : g = 0
      · simp [f, hg0]
      · have hdeg_pos : 0 < (C a * X + C b : F[X]).degree := by rw [hdeg]; decide
        have hcomp : (g.comp (C a * X + C b)).degree = g.degree * (C a * X + C b).degree := by
          rw [Polynomial.degree_comp]; exact hdeg_pos
        rw [show f = g.comp (C a * X + C b) from rfl, hcomp, hdeg, mul_one]
        exact hg
    · change (g.comp (C a * X + C b)).eval (β₁ i) = y (e i)
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, haff i]
      exact hge (e i)

/-- **Valid scope of Remark `remark:mono` (`n ≤ 3`)**: over any field `F`, any two `[n, 2]_F`
Reed–Solomon codes with `n ≤ 3` and injective evaluation tuples are monomially equivalent (via
affine maps for `n ≤ 2` and a projective linear transformation in `PGL_2(F)` for `n = 3`). -/
theorem isMonomialEquivalent_reedSolomonCode_two_of_le_three {F : Type*} [Field F] {n : ℕ}
    (hn : n ≤ 3) {β₁ β₂ : Fin n → F} (h₁ : Function.Injective β₁) (h₂ : Function.Injective β₂) :
    TauCeti.IsMonomialEquivalent
      (TauCeti.reedSolomonCode β₁ 2) (TauCeti.reedSolomonCode β₂ 2) := by
  match n with
  | 0 =>
    exact (isPermutationEquivalent_reedSolomonCode_of_affine β₁ β₂ 2 1 0 one_ne_zero
      (Equiv.refl _) fun i ↦ Fin.elim0 i).isMonomialEquivalent
  | 1 =>
    refine (isPermutationEquivalent_reedSolomonCode_of_affine β₁ β₂ 2 1 (β₂ 0 - β₁ 0) one_ne_zero
      (Equiv.refl _) fun i ↦ ?_).isMonomialEquivalent
    fin_cases i; simp
  | 2 =>
    have hd₁ : β₁ 1 - β₁ 0 ≠ 0 := sub_ne_zero.mpr (h₁.ne (by decide))
    have hd₂ : β₂ 1 - β₂ 0 ≠ 0 := sub_ne_zero.mpr (h₂.ne (by decide))
    let a := (β₂ 1 - β₂ 0) / (β₁ 1 - β₁ 0)
    have ha : a ≠ 0 := div_ne_zero hd₂ hd₁
    refine (isPermutationEquivalent_reedSolomonCode_of_affine β₁ β₂ 2 a (β₂ 0 - a * β₁ 0) ha
      (Equiv.refl _) fun i ↦ ?_).isMonomialEquivalent
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Equiv.refl_apply, a]
      field_simp [hd₁]; ring
  | 3 =>
    have hd₁ : β₁ 1 - β₁ 0 ≠ 0 := sub_ne_zero.mpr (h₁.ne (by decide))
    have hd₂ : β₂ 1 - β₂ 0 ≠ 0 := sub_ne_zero.mpr (h₂.ne (by decide))
    let γ₁ : Fin 3 → F := fun i ↦ (β₁ 1 - β₁ 0)⁻¹ * β₁ i + (-(β₁ 1 - β₁ 0)⁻¹ * β₁ 0)
    let γ₂ : Fin 3 → F := fun i ↦ (β₂ 1 - β₂ 0)⁻¹ * β₂ i + (-(β₂ 1 - β₂ 0)⁻¹ * β₂ 0)
    have heq₁ : TauCeti.IsPermutationEquivalent
        (TauCeti.reedSolomonCode β₁ 2) (TauCeti.reedSolomonCode γ₁ 2) :=
      isPermutationEquivalent_reedSolomonCode_of_affine β₁ γ₁ 2 (β₁ 1 - β₁ 0)⁻¹
        (-(β₁ 1 - β₁ 0)⁻¹ * β₁ 0) (inv_ne_zero hd₁) (Equiv.refl _) (fun _ ↦ rfl)
    have heq₂ : TauCeti.IsPermutationEquivalent
        (TauCeti.reedSolomonCode β₂ 2) (TauCeti.reedSolomonCode γ₂ 2) :=
      isPermutationEquivalent_reedSolomonCode_of_affine β₂ γ₂ 2 (β₂ 1 - β₂ 0)⁻¹
        (-(β₂ 1 - β₂ 0)⁻¹ * β₂ 0) (inv_ne_zero hd₂) (Equiv.refl _) (fun _ ↦ rfl)
    have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁]
    have hγ₁1 : γ₁ 1 = 1 := by simp only [γ₁]; field_simp [hd₁]; ring
    have hγ₂0 : γ₂ 0 = 0 := by simp [γ₂]
    have hγ₂1 : γ₂ 1 = 1 := by simp only [γ₂]; field_simp [hd₂]; ring
    set l₁ := γ₁ 2
    set l₂ := γ₂ 2
    have hγ₁_inj : Function.Injective γ₁ := fun i j h ↦ by
      have h1 : (β₁ 1 - β₁ 0)⁻¹ * β₁ i = (β₁ 1 - β₁ 0)⁻¹ * β₁ j := add_right_cancel h
      exact h₁ (mul_left_cancel₀ (inv_ne_zero hd₁) h1)
    have hγ₂_inj : Function.Injective γ₂ := fun i j h ↦ by
      have h1 : (β₂ 1 - β₂ 0)⁻¹ * β₂ i = (β₂ 1 - β₂ 0)⁻¹ * β₂ j := add_right_cancel h
      exact h₂ (mul_left_cancel₀ (inv_ne_zero hd₂) h1)
    have hl₁0 : l₁ ≠ 0 := by rw [← hγ₁0]; exact hγ₁_inj.ne (by decide)
    have hl₁1 : l₁ - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← hγ₁1]; exact hγ₁_inj.ne (by decide))
    have hl₂0 : l₂ ≠ 0 := by rw [← hγ₂0]; exact hγ₂_inj.ne (by decide)
    have hl₂1 : l₂ - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← hγ₂1]; exact hγ₂_inj.ne (by decide))
    let a : F := l₂ * (l₁ - 1)
    let d : F := l₁ * (l₂ - 1)
    let c : F := l₁ - l₂
    have hden_ne : ∀ i : Fin 3, c * γ₁ i + d ≠ 0 := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, hγ₁0, mul_zero, zero_add, d]
        exact mul_ne_zero hl₁0 hl₂1
      · simp only [Fin.mk_one, hγ₁1, mul_one, c, d]
        rw [show l₁ - l₂ + l₁ * (l₂ - 1) = l₂ * (l₁ - 1) by ring]
        exact mul_ne_zero hl₂0 hl₁1
      · change c * l₁ + d ≠ 0
        rw [show c * l₁ + d = l₁ * (l₁ - 1) by simp only [c, d]; ring]
        exact mul_ne_zero hl₁0 hl₁1
    have hnum_eq : ∀ i : Fin 3, a * γ₁ i = γ₂ i * (c * γ₁ i + d) := by
      intro i
      fin_cases i
      · simp [hγ₁0, hγ₂0]
      · simp only [Fin.mk_one, hγ₁1, hγ₂1, mul_one, one_mul, a, c, d]; ring
      · change a * l₁ = l₂ * (c * l₁ + d); simp only [a, c, d]; ring
    let u : Fin 3 → Fˣ := fun i ↦ Units.mk0 (c * γ₁ i + d)⁻¹ (inv_ne_zero (hden_ne i))
    have huinv : ∀ i : Fin 3, ((u i)⁻¹ : Fˣ) = c * γ₁ i + d := fun i ↦ by
      simp [u]
    have hmid : TauCeti.IsMonomialEquivalent
        (TauCeti.reedSolomonCode γ₁ 2) (TauCeti.reedSolomonCode γ₂ 2) := by
      rw [TauCeti.isMonomialEquivalent_iff]
      refine ⟨u, Equiv.refl _, ?_⟩
      ext y
      rw [Submodule.mem_map_equiv, TauCeti.mem_reedSolomonCode, TauCeti.mem_reedSolomonCode]
      constructor
      · rintro ⟨f, hf, hfe⟩
        obtain ⟨k₀, k₁, rfl⟩ := mem_degreeLT_two_iff.mp hf
        have ha_ne : a ≠ 0 := mul_ne_zero hl₂0 hl₁1
        have hd_ne : d ≠ 0 := mul_ne_zero hl₁0 hl₂1
        refine ⟨C (k₀ / d) + C ((k₁ - (k₀ / d) * c) / a) * X,
          mem_degreeLT_two_iff.mpr ⟨_, _, rfl⟩, fun i ↦ ?_⟩
        have h1 : (C k₀ + C k₁ * X).eval (γ₁ i) = (c * γ₁ i + d) * y i := by
          have hi := hfe i
          rw [TauCeti.monomialEquiv_symm_apply, Equiv.refl_apply, huinv i] at hi
          exact hi
        simp only [eval_add, eval_mul, eval_C, eval_X] at h1 ⊢
        apply mul_left_cancel₀ (hden_ne i)
        calc
          (c * γ₁ i + d) * (k₀ / d + (k₁ - k₀ / d * c) / a * γ₂ i)
              = (k₀ / d) * (c * γ₁ i + d) + (k₁ - k₀ / d * c) / a * (γ₂ i * (c * γ₁ i + d)) := by
                ring
          _ = (k₀ / d) * (c * γ₁ i + d) + (k₁ - k₀ / d * c) / a * (a * γ₁ i) := by
                rw [← hnum_eq i]
          _ = k₀ + k₁ * γ₁ i := by field_simp [ha_ne, hd_ne]; ring
          _ = (c * γ₁ i + d) * y i := h1
      · rintro ⟨g, hg, hge⟩
        obtain ⟨m₀, m₁, rfl⟩ := mem_degreeLT_two_iff.mp hg
        refine ⟨C (m₀ * d) + C (m₀ * c + m₁ * a) * X,
          mem_degreeLT_two_iff.mpr ⟨_, _, rfl⟩, fun i ↦ ?_⟩
        have h1 : m₀ + m₁ * γ₂ i = y i := by
          simpa [eval_add, eval_mul, eval_C, eval_X] using hge i
        rw [TauCeti.monomialEquiv_symm_apply, Equiv.refl_apply, huinv i, ← h1]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        calc
          m₀ * d + (m₀ * c + m₁ * a) * γ₁ i
              = m₀ * (c * γ₁ i + d) + m₁ * (a * γ₁ i) := by ring
          _ = m₀ * (c * γ₁ i + d) + m₁ * (γ₂ i * (c * γ₁ i + d)) := by rw [hnum_eq i]
          _ = (c * γ₁ i + d) * (m₀ + m₁ * γ₂ i) := by ring
    exact heq₁.isMonomialEquivalent.trans (hmid.trans heq₂.symm.isMonomialEquivalent)

/-- **Valid scope of Remark `remark:mono` (`n = q - 1`)**: over a finite field `F` of size `q`,
any two `[q - 1, k]_q` Reed–Solomon codes are permutation equivalent (via the translation
`x ↦ x + (s₂ - s₁)` between their unique omitted field elements `s₁, s₂`). -/
theorem isPermutationEquivalent_reedSolomonCode_card_sub_one {F : Type*} [Field F] [Fintype F]
    {k : ℕ} {β₁ β₂ : Fin (Fintype.card F - 1) → F}
    (h₁ : Function.Injective β₁) (h₂ : Function.Injective β₂) :
    TauCeti.IsPermutationEquivalent
      (TauCeti.reedSolomonCode β₁ k) (TauCeti.reedSolomonCode β₂ k) := by
  classical
  have hcard1 : (Finset.univ.image β₁).card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ h₁, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image β₂).card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ h₂, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have hcomp1 : (Finset.univ \ Finset.univ.image β₁).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard1]; omega
  have hcomp2 : (Finset.univ \ Finset.univ.image β₂).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard2]; omega
  obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hcomp1
  obtain ⟨s₂, hs₂⟩ := Finset.card_eq_one.mp hcomp2
  have hnot₁ : ∀ i, β₁ i ≠ s₁ := by
    intro i hi
    have hmem : s₁ ∈ Finset.univ \ Finset.univ.image β₁ := by rw [hs₁]; simp
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hmem₂ : ∀ x : F, x ≠ s₂ → ∃ j, β₂ j = x := by
    intro x hx
    by_contra hno
    have hmem : x ∈ Finset.univ \ Finset.univ.image β₂ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
        let ⟨j, _, hj⟩ := Finset.mem_image.mp hm; hno ⟨j, hj⟩⟩
    rw [hs₂, Finset.mem_singleton] at hmem
    exact hx hmem
  have hshift : ∀ i, ∃ j, β₂ j = β₁ i + (s₂ - s₁) := fun i ↦
    hmem₂ _ (fun h ↦ hnot₁ i (by linear_combination h))
  let f : Fin (Fintype.card F - 1) → Fin (Fintype.card F - 1) := fun i ↦ (hshift i).choose
  have hf_spec : ∀ i, β₂ (f i) = β₁ i + (s₂ - s₁) := fun i ↦ (hshift i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have heq : β₁ i₁ + (s₂ - s₁) = β₁ i₂ + (s₂ - s₁) := by
      rw [← hf_spec i₁, ← hf_spec i₂, h]
    exact h₁ (add_right_cancel heq)
  let e : Fin (Fintype.card F - 1) ≃ Fin (Fintype.card F - 1) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine isPermutationEquivalent_reedSolomonCode_of_affine β₁ β₂ k 1 (s₂ - s₁) one_ne_zero e ?_
  intro i
  rw [one_mul]
  exact (hf_spec i).symm

/-- **Full-length case (`n = q`)**: any two `[q, k]_q` Reed–Solomon codes over a finite field `F`
are permutation equivalent. -/
theorem isPermutationEquivalent_reedSolomonCode_card {F : Type*} [Field F] [Fintype F]
    {k : ℕ} {β₁ β₂ : Fin (Fintype.card F) → F}
    (h₁ : Function.Injective β₁) (h₂ : Function.Injective β₂) :
    TauCeti.IsPermutationEquivalent
      (TauCeti.reedSolomonCode β₁ k) (TauCeti.reedSolomonCode β₂ k) := by
  let e₁ := Equiv.ofBijective β₁ ((Fintype.bijective_iff_injective_and_card β₁).mpr ⟨h₁, by simp⟩)
  let e₂ := Equiv.ofBijective β₂ ((Fintype.bijective_iff_injective_and_card β₂).mpr ⟨h₂, by simp⟩)
  refine isPermutationEquivalent_reedSolomonCode_of_affine β₁ β₂ k 1 0 one_ne_zero
    (e₁.trans e₂.symm) fun i ↦ ?_
  simp only [one_mul, add_zero, Equiv.trans_apply]
  exact (e₂.apply_symm_apply (e₁ i)).symm

/-- Local primality witness for `7`, used to synthesize `Field (ZMod 7)` in the `[4, 2, 3]_7`
counterexample without leaking a global instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Counterexample to Remark `remark:mono` (`[4, 2, 3]_7`)**: over `ZMod 7`, the `[4, 2, 3]_7`
Reed–Solomon codes evaluated at `![0, 1, 2, 3]` and `![0, 1, 2, 4]` are NOT monomially equivalent
(their evaluation loci lie in distinct `PGL_2(ZMod 7)` cross-ratio orbits `{2, 4, 6}` vs `{3, 5}`).
-/
theorem not_isMonomialEquivalent_reedSolomonCode_zmod7_fin4 :
    ¬ TauCeti.IsMonomialEquivalent
      (TauCeti.reedSolomonCode (![0, 1, 2, 3] : Fin 4 → ZMod 7) 2)
      (TauCeti.reedSolomonCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 2) := by
  intro h
  rw [TauCeti.isMonomialEquivalent_iff] at h
  obtain ⟨u, e, he⟩ := h
  let β₁ : Fin 4 → ZMod 7 := ![0, 1, 2, 3]
  let β₂ : Fin 4 → ZMod 7 := ![0, 1, 2, 4]
  have hmem_const : (fun _ : Fin 4 ↦ (1 : ZMod 7)) ∈ TauCeti.reedSolomonCode β₁ 2 :=
    TauCeti.mem_reedSolomonCode.mpr ⟨1, mem_degreeLT_two_iff.mpr ⟨1, 0, by simp⟩, fun _ ↦ by simp⟩
  have hmem_id : β₁ ∈ TauCeti.reedSolomonCode β₁ 2 :=
    TauCeti.mem_reedSolomonCode.mpr ⟨X, mem_degreeLT_two_iff.mpr ⟨0, 1, by simp⟩, fun _ ↦ by simp⟩
  have himg1 : TauCeti.monomialEquiv u e (fun _ ↦ (1 : ZMod 7)) ∈ TauCeti.reedSolomonCode β₂ 2 := by
    rw [← he]; exact Submodule.mem_map_of_mem hmem_const
  have himg2 : TauCeti.monomialEquiv u e β₁ ∈ TauCeti.reedSolomonCode β₂ 2 := by
    rw [← he]; exact Submodule.mem_map_of_mem hmem_id
  obtain ⟨f, hf, hfe⟩ := TauCeti.mem_reedSolomonCode.mp himg1
  obtain ⟨g, hg, hge⟩ := TauCeti.mem_reedSolomonCode.mp himg2
  obtain ⟨a, b, rfl⟩ := mem_degreeLT_two_iff.mp hf
  obtain ⟨c, d, rfl⟩ := mem_degreeLT_two_iff.mp hg
  have hrel1 : ∀ j : Fin 4, a + b * β₂ j = (u (e.symm j) : ZMod 7) := fun j ↦ by
    simpa [TauCeti.monomialEquiv_apply] using hfe j
  have hrel2 : ∀ j : Fin 4, c + d * β₂ j = (u (e.symm j) : ZMod 7) * β₁ (e.symm j) := fun j ↦ by
    simpa [TauCeti.monomialEquiv_apply] using hge j
  have hdiff : ∀ j k : Fin 4, (u (e.symm j) : ZMod 7) * (u (e.symm k) : ZMod 7) *
      (β₁ (e.symm k) - β₁ (e.symm j)) = (a * d - b * c) * (β₂ k - β₂ j) := by
    intro j k
    have hj1 := hrel1 j; have hk1 := hrel1 k
    have hj2 := hrel2 j; have hk2 := hrel2 k
    linear_combination (u (e.symm k) : ZMod 7) * hj2 - (u (e.symm j) : ZMod 7) * hk2 +
      (c + d * β₂ j) * hk1 - (c + d * β₂ k) * hj1
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have h01 := hdiff 0 1
    rw [h0, zero_mul] at h01
    have hu0 : (u (e.symm 0) : ZMod 7) ≠ 0 := Units.ne_zero _
    have hu1 : (u (e.symm 1) : ZMod 7) ≠ 0 := Units.ne_zero _
    have hβ : β₁ (e.symm 1) - β₁ (e.symm 0) = 0 :=
      (mul_eq_zero.mp h01).resolve_left (mul_ne_zero hu0 hu1)
    have hβ_inj : Function.Injective β₁ := by decide
    exact absurd (e.symm.injective (hβ_inj (sub_eq_zero.mp hβ))) (by decide)
  let p := e.symm
  have hnum := congrArg₂ (· * ·) (hdiff 0 2) (hdiff 1 3)
  have hden := congrArg₂ (· * ·) (hdiff 0 3) (hdiff 1 2)
  set U : ZMod 7 :=
    (u (p 0) : ZMod 7) * (u (p 1) : ZMod 7) * (u (p 2) : ZMod 7) * (u (p 3) : ZMod 7)
  have hU_ne : U ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _))
      (Units.ne_zero _)
  have hcr_eq : (β₁ (p 2) - β₁ (p 0)) * (β₁ (p 3) - β₁ (p 1)) *
      ((β₂ 3 - β₂ 0) * (β₂ 2 - β₂ 1)) =
      (β₁ (p 3) - β₁ (p 0)) * (β₁ (p 2) - β₁ (p 1)) *
      ((β₂ 2 - β₂ 0) * (β₂ 3 - β₂ 1)) := by
    have hmul : U * (a * d - b * c) ^ 2 *
        ((β₁ (p 2) - β₁ (p 0)) * (β₁ (p 3) - β₁ (p 1)) * ((β₂ 3 - β₂ 0) * (β₂ 2 - β₂ 1))) =
        U * (a * d - b * c) ^ 2 *
        ((β₁ (p 3) - β₁ (p 0)) * (β₁ (p 2) - β₁ (p 1)) * ((β₂ 2 - β₂ 0) * (β₂ 3 - β₂ 1))) := by
      have h1 : U * ((β₁ (p 2) - β₁ (p 0)) * (β₁ (p 3) - β₁ (p 1))) =
          (a * d - b * c) ^ 2 * ((β₂ 2 - β₂ 0) * (β₂ 3 - β₂ 1)) := by linear_combination hnum
      have h2 : U * ((β₁ (p 3) - β₁ (p 0)) * (β₁ (p 2) - β₁ (p 1))) =
          (a * d - b * c) ^ 2 * ((β₂ 3 - β₂ 0) * (β₂ 2 - β₂ 1)) := by linear_combination hden
      linear_combination (a * d - b * c) ^ 2 * ((β₂ 3 - β₂ 0) * (β₂ 2 - β₂ 1)) * h1 -
        (a * d - b * c) ^ 2 * ((β₂ 2 - β₂ 0) * (β₂ 3 - β₂ 1)) * h2
    exact mul_left_cancel₀ (mul_ne_zero hU_ne (pow_ne_zero 2 hdet)) hmul
  have hno_perm : ∀ (q₀ q₁ q₂ q₃ : Fin 4),
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₀ ≠ q₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      (β₁ q₂ - β₁ q₀) * (β₁ q₃ - β₁ q₁) * ((β₂ 3 - β₂ 0) * (β₂ 2 - β₂ 1)) ≠
        (β₁ q₃ - β₁ q₀) * (β₁ q₂ - β₁ q₁) * ((β₂ 2 - β₂ 0) * (β₂ 3 - β₂ 1)) := by
    decide
  exact hno_perm (p 0) (p 1) (p 2) (p 3)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide)) hcr_eq

/-- **Example (lines 805–861)**: over any `4`-element field `F`, any two `[3, 2, 2]_4`
Reed–Solomon codes (in particular the four codes evaluated at `{0, 1, α}`, `{1, α, α²}`,
`{0, α, α²}`, `{0, 1, α²}`) are permutation equivalent. -/
theorem example_f4_rs_322_permutationEquivalent {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) {β₁ β₂ : Fin 3 → F}
    (h₁ : Function.Injective β₁) (h₂ : Function.Injective β₂) :
    TauCeti.IsPermutationEquivalent
      (TauCeti.reedSolomonCode β₁ 2) (TauCeti.reedSolomonCode β₂ 2) := by
  have h3 : Fintype.card F - 1 = 3 := by omega
  let e : Fin (Fintype.card F - 1) ≃ Fin 3 := finCongr h3
  have hperm := isPermutationEquivalent_reedSolomonCode_card_sub_one (k := 2)
    (β₁ := β₁ ∘ e) (β₂ := β₂ ∘ e) (h₁.comp e.injective) (h₂.comp e.injective)
  have hre : ∀ β : Fin 3 → F, TauCeti.IsPermutationEquivalent
      (TauCeti.reedSolomonCode β 2) (TauCeti.reedSolomonCode (β ∘ e) 2) := fun β ↦ by
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨e.symm, ?_⟩
    ext y
    rw [Submodule.mem_map_equiv, TauCeti.mem_reedSolomonCode, TauCeti.mem_reedSolomonCode]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun hf i ↦ by simpa using hf (e i), fun hf j ↦ by simpa using hf (e.symm j)⟩
  exact (hre β₁).trans (hperm.trans (hre β₂).symm)

end ReedSolomonEquivalence

/-! ### 2. Permutation and Monomial Equivalence Preservation (`thm:monequiv`) -/

section EquivalencePreservation

/-- **Proposition (lines 864–871), aligned indexing (`=`)**: if `e : Fin n ≃ Fin n` witnesses
`C₁.map (LinearEquiv.funCongrLeft F F e.symm) = C₂`, and `eC₂` aligns column indices with `eC₁`
via `TauCeti.permutationCodeEquiv e h`, then Construction I produces literally equal binary codes
`(mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy = (mhParityCheckMatrix hcard hα C₂ eC₂).checkedBy`.
-/
theorem checkedBy_mhParityCheckMatrix_eq_of_permAligned
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n k : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)} (e : Fin n ≃ Fin n)
    (h : C₁.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap = C₂)
    (eC₁ : C₁ ≃ Fin ((p ^ r) ^ k)) :
    (mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy =
      (mhParityCheckMatrix hcard hα C₂
        ((TauCeti.permutationCodeEquiv e h).toEquiv.symm.trans eC₁)).checkedBy := by
  let eC₂ := (TauCeti.permutationCodeEquiv e h).toEquiv.symm.trans eC₁
  let eRow : Fin n × Fin (p ^ r) ≃ Fin n × Fin (p ^ r) :=
    Equiv.prodCongr e (Equiv.refl (Fin (p ^ r)))
  have hmat : mhParityCheckMatrix hcard hα C₂ eC₂ =
      Matrix.reindex eRow (Equiv.refl _) (mhParityCheckMatrix hcard hα C₁ eC₁) := by
    ext ⟨i, b⟩ col
    simp only [mhParityCheckMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eRow,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    have hc : (eC₂.symm col).1 i = (eC₁.symm col).1 (e.symm i) := by
      change ((TauCeti.permutationCodeEquiv e h) (eC₁.symm col) : Fin n → F) i = _
      rw [TauCeti.coe_permutationCodeEquiv_apply]
      rfl
    rw [hc]
  rw [hmat, checkedBy_reindex]
  have hid : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (Equiv.refl (Fin ((p ^ r) ^ k))).symm).toLinearMap = LinearMap.id := by
    ext x j; rfl
  rw [hid, Submodule.map_id]

/-- **Theorem `thm:monequiv` (lines 874–880), permutation equivalence**: if `C₁` and `C₂` are
monomially equivalent, then for any codeword orderings `eC₁, eC₂`, the Construction I binary codes
`(mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy` and
`(mhParityCheckMatrix hcard hα C₂ eC₂).checkedBy` are permutation equivalent. -/
theorem isPermutationEquivalent_mhParityCheckMatrix_of_monomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n k : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)} (h : TauCeti.IsMonomialEquivalent C₁ C₂)
    (eC₁ : C₁ ≃ Fin ((p ^ r) ^ k)) (eC₂ : C₂ ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.IsPermutationEquivalent
      (mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy
      (mhParityCheckMatrix hcard hα C₂ eC₂).checkedBy := by
  let _ : Fintype C₁ := Fintype.ofEquiv _ eC₁.symm
  let _ : Fintype C₂ := Fintype.ofEquiv _ eC₂.symm
  rw [TauCeti.isMonomialEquivalent_iff] at h
  obtain ⟨u, e, he⟩ := h
  let φ : C₁ ≃ C₂ := (TauCeti.monomialCodeEquiv u e he).toEquiv
  let eRow : Fin n × F ≃ Fin n × F :=
    { toFun := fun p ↦ (e p.1, (u p.1 : F) * p.2)
      invFun := fun p ↦ (e.symm p.1, ((u (e.symm p.1))⁻¹ : Fˣ) * p.2)
      left_inv := fun p ↦ Prod.ext (e.symm_apply_apply p.1) (by
        dsimp only
        rw [e.symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul])
      right_inv := fun p ↦ Prod.ext (e.apply_symm_apply p.1) (by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]) }
  have hre : Matrix.reindex eRow φ (ksMatrix C₁) = ksMatrix C₂ := by
    ext ⟨j, β⟩ c₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ksMatrix_apply, eRow,
      Equiv.coe_fn_symm_mk]
    have hφ : (φ.symm c₂).1 (e.symm j) = ((u (e.symm j))⁻¹ : Fˣ) * c₂.1 j := by
      change ((TauCeti.monomialCodeEquiv u e he).symm c₂ : Fin n → F) (e.symm j) = _
      rw [TauCeti.coe_monomialCodeEquiv_symm_apply, TauCeti.monomialEquiv_symm_apply,
        Equiv.apply_symm_apply]
    rw [hφ]
    have hiff : ((u (e.symm j))⁻¹ : Fˣ) * c₂.1 j = ((u (e.symm j))⁻¹ : Fˣ) * β ↔ c₂.1 j = β :=
      mul_right_inj' (Units.ne_zero _)
    by_cases hc : c₂.1 j = β
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hks : TauCeti.IsPermutationEquivalent (ksMatrix C₁).checkedBy (ksMatrix C₂).checkedBy := by
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨φ, ?_⟩
    have hchk := checkedBy_reindex (ksMatrix C₁) eRow φ
    rw [hre] at hchk
    exact hchk.symm
  exact (isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C₁ eC₁).symm.trans
    (hks.trans (isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C₂ eC₂))

/-- **Theorem `thm:monequiv` (lines 874–880), monomial equivalence**: if `C₁` and `C₂` are
monomially equivalent, then their Construction I binary codes are also monomially equivalent. -/
theorem isMonomialEquivalent_mhParityCheckMatrix_of_monomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n k : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)} (h : TauCeti.IsMonomialEquivalent C₁ C₂)
    (eC₁ : C₁ ≃ Fin ((p ^ r) ^ k)) (eC₂ : C₂ ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.IsMonomialEquivalent
      (mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy
      (mhParityCheckMatrix hcard hα C₂ eC₂).checkedBy :=
  (isPermutationEquivalent_mhParityCheckMatrix_of_monomial hcard hα h eC₁ eC₂).isMonomialEquivalent

/-- **Proposition (lines 864–871), general codeword indexing**: if `C₁` and `C₂` are permutation
equivalent, then for any codeword orderings `eC₁, eC₂` (including independent `codewordPAryEquiv`),
their Construction I binary codes are permutation equivalent. -/
theorem isPermutationEquivalent_mhParityCheckMatrix_of_perm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n k : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)} (h : TauCeti.IsPermutationEquivalent C₁ C₂)
    (eC₁ : C₁ ≃ Fin ((p ^ r) ^ k)) (eC₂ : C₂ ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.IsPermutationEquivalent
      (mhParityCheckMatrix hcard hα C₁ eC₁).checkedBy
      (mhParityCheckMatrix hcard hα C₂ eC₂).checkedBy :=
  isPermutationEquivalent_mhParityCheckMatrix_of_monomial hcard hα h.isMonomialEquivalent eC₁ eC₂

private def permCexG1 : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1

private def permCexG2 : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1

/-- The unit `2 : (ZMod 3)ˣ` is a primitive element generating `(ZMod 3)ˣ`. -/
theorem zmod3TwoZpowers : Subgroup.zpowers (Units.mk0 (2 : ZMod 3) (by decide)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  have hcase : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  have hu : u = Units.mk0 (1 : ZMod 3) (by decide) ∨ u = Units.mk0 (2 : ZMod 3) (by decide) := by
    rcases hcase (u : ZMod 3) (Units.ne_zero u) with h1 | h2
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h2)
  rcases hu with rfl | rfl
  · exact Subgroup.mem_zpowers_iff.mpr ⟨0, Units.ext rfl⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, Units.ext rfl⟩

/-- **Counterexample to literal `=` under independent $p$-ary lexicographic indexing
(lines 864–871)**: over `ZMod 3` (`p = 3, r = 1, α = 2`), there exist two permutation-equivalent
`[3, 2, 2]_3` MDS codes `C₁, C₂` whose Construction I binary codes under independent $p$-ary
lexicographic codeword indexing (`codewordPAryEquiv`) are NOT equal as subspaces (`≠`). -/
theorem exists_permEquiv_mds_mhParityCheckMatrix_ne :
    ∃ (C₁ C₂ : TauCeti.LinearCode (ZMod 3) (Fin 3))
      (hk₁ : Module.finrank (ZMod 3) C₁ = 2) (hk₂ : Module.finrank (ZMod 3) C₂ = 2),
      TauCeti.IsMDS C₁ ∧ TauCeti.IsMDS C₂ ∧ TauCeti.IsPermutationEquivalent C₁ C₂ ∧
        (mhParityCheckMatrix (p := 3) (r := 1) (F := ZMod 3) (by decide) zmod3TwoZpowers C₁
          (codewordPAryEquiv (by decide) zmod3TwoZpowers C₁ hk₁)).checkedBy ≠
        (mhParityCheckMatrix (p := 3) (r := 1) (F := ZMod 3) (by decide) zmod3TwoZpowers C₂
          (codewordPAryEquiv (by decide) zmod3TwoZpowers C₂ hk₂)).checkedBy := by
  let C₁ := permCexG1.generatedBy
  let C₂ := permCexG2.generatedBy
  let swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hswap_mat : permCexG2 = permCexG1.submatrix id swap01.symm := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hperm : TauCeti.IsPermutationEquivalent C₁ C₂ := by
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨swap01, ?_⟩
    simp only [C₁, C₂, hswap_mat, Matrix.generatedBy_submatrix_equiv]
  have hli₁ : LinearIndependent (ZMod 3) permCexG1.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_two, permCexG1, Matrix.of_apply] at h1 h2
    fin_cases i <;> simp_all
  have hk₁ : Module.finrank (ZMod 3) C₁ = 2 := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy permCexG1) hli₁
    rw [Fintype.card_fin] at h
    exact h.symm
  have hk₂ : Module.finrank (ZMod 3) C₂ = 2 := hperm.finrank_eq.symm.trans hk₁
  have hne₁ : C₁ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hk₁; omega
  have hmds₁ : TauCeti.IsMDS C₁ := by
    rw [TauCeti.isMDS_iff_of_ne_bot hne₁, hk₁, Fintype.card_fin]
    have hd_le : (C₁ : Set (Fin 3 → ZMod 3)).hammingMinDist ≤ 2 := by
      have hrow0 : permCexG1.row 0 ∈ C₁ := Matrix.row_mem_generatedBy permCexG1 0
      have hne0 : permCexG1.row 0 ≠ 0 := fun h0 ↦ absurd (congrFun h0 0) (by decide)
      have hle := Set.hammingMinDist_le_hammingNorm C₁.zero_mem hrow0 hne0
      have hwt : hammingNorm (permCexG1.row 0) = 2 := by decide
      omega
    have hd_ge : 2 ≤ (C₁ : Set (Fin 3 → ZMod 3)).hammingMinDist := by
      have hne_add : (C₁.toAddSubgroup : AddSubgroup (Fin 3 → ZMod 3)) ≠ ⊥ := by
        intro hbot; apply hne₁; ext x
        exact (Submodule.mem_toAddSubgroup C₁).symm.trans
          (by rw [hbot]; exact AddSubgroup.mem_bot)
      have hle_iff := Set.le_hammingMinDist_iff_hammingNorm (E := C₁.toAddSubgroup) hne_add (d := 2)
      change 2 ≤ ((C₁.toAddSubgroup : AddSubgroup (Fin 3 → ZMod 3)) :
        Set (Fin 3 → ZMod 3)).hammingMinDist
      rw [hle_iff]
      intro x hx hx0
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      have ha : a ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
      have hdec : ∀ a : Fin 2 → ZMod 3, a ≠ 0 → 2 ≤ hammingNorm (a ᵥ* permCexG1) := by decide
      exact hdec a ha
    omega
  have hmds₂ : TauCeti.IsMDS C₂ := hperm.isMonomialEquivalent.isMDS_iff.mp hmds₁
  refine ⟨C₁, C₂, hk₁, hk₂, hmds₁, hmds₂, hperm, ?_⟩
  have hcard3 : Fintype.card (ZMod 3) = 3 ^ 1 := by decide
  let α : (ZMod 3)ˣ := Units.mk0 2 (by decide)
  have hidx3 : ∀ x : ZMod 3, (pAryIndexEquiv hcard3 zmod3TwoZpowers x : ℕ) = x.val := by
    intro x
    have hx : x = ∑ i : Fin 1,
        (((⟨x.val, x.val_lt⟩ : Fin 3) : ℕ) : ZMod 3) * (α : ZMod 3) ^ i.1 := by
      simp
    conv_lhs => rw [hx]
    rw [pAryIndexEquiv_apply_sum]
    simp
  have hsymm3 : ∀ b : Fin (3 ^ 1),
      (pAryIndexEquiv hcard3 zmod3TwoZpowers).symm b = (b.1 : ZMod 3) := by
    intro b
    apply (pAryIndexEquiv hcard3 zmod3TwoZpowers).injective
    ext
    rw [Equiv.apply_symm_apply, hidx3, ZMod.val_natCast]
    have hb : (b : ℕ) < 3 := by simp
    exact (Nat.mod_eq_of_lt hb).symm
  have htup3 : ∀ v : Fin 3 → ZMod 3,
      (tuplePAryIndexEquiv hcard3 zmod3TwoZpowers 3 v : ℕ) =
        (v 0).val + 3 * (v 1).val + 9 * (v 2).val := by
    intro v
    rw [tuplePAryIndexEquiv_apply, tupleBaseEquiv_apply_val, Fin.sum_univ_three]
    simp only [hidx3, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two]
    ring
  let w₁ : Fin 9 → Fin 3 → ZMod 3 :=
    ![![0,0,0], ![1,1,0], ![2,2,0], ![2,0,1], ![0,1,1], ![1,2,1], ![1,0,2], ![2,1,2], ![0,2,2]]
  let w₂ : Fin 9 → Fin 3 → ZMod 3 :=
    ![![0,0,0], ![1,1,0], ![2,2,0], ![1,0,1], ![2,1,1], ![0,2,1], ![2,0,2], ![0,1,2], ![1,2,2]]
  have hw₁_mem : ∀ k : Fin 9, w₁ k ∈ C₁ := fun k ↦
    Matrix.mem_generatedBy_iff.mpr
      ((by decide : ∀ k : Fin 9, ∃ a : Fin 2 → ZMod 3, a ᵥ* permCexG1 = w₁ k) k)
  have hw₂_mem : ∀ k : Fin 9, w₂ k ∈ C₂ := fun k ↦
    Matrix.mem_generatedBy_iff.mpr
      ((by decide : ∀ k : Fin 9, ∃ a : Fin 2 → ZMod 3, a ᵥ* permCexG2 = w₂ k) k)
  have heC_eq : ∀ (C : TauCeti.LinearCode (ZMod 3) (Fin 3)) (hk : Module.finrank (ZMod 3) C = 2)
      (w : Fin 9 → Fin 3 → ZMod 3) (hw : ∀ k, w k ∈ C)
      (hmono : ∀ i j : Fin 9, i < j →
        (w i 0).val + 3 * (w i 1).val + 9 * (w i 2).val <
          (w j 0).val + 3 * (w j 1).val + 9 * (w j 2).val),
      ∀ k : Fin 9, ((codewordPAryEquiv hcard3 zmod3TwoZpowers C hk).symm k).1 = w k := by
    intro C hk w hw hmono
    let _ : Fintype C := Fintype.ofFinite C
    let rk : C → ℕ := fun c ↦ (tuplePAryIndexEquiv hcard3 zmod3TwoZpowers 3 c.1 : ℕ)
    let f₁ : Fin 9 → C := fun k ↦ (codewordPAryEquiv hcard3 zmod3TwoZpowers C hk).symm k
    let f₂ : Fin 9 → C := fun k ↦ ⟨w k, hw k⟩
    have hf₁_mono : StrictMono (rk ∘ f₁) :=
      codewordPAryEquiv_symm_strictMono hcard3 zmod3TwoZpowers C hk
    have hf₂_mono : StrictMono (rk ∘ f₂) := fun i j hij ↦ by
      change rk ⟨w i, hw i⟩ < rk ⟨w j, hw j⟩
      simp only [rk, htup3]
      exact hmono i j hij
    have hcardC : Fintype.card C = 9 := by
      have hm : Fintype.card C = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) C :=
        Module.card_eq_pow_finrank
      rw [hm, ZMod.card 3, hk]
      norm_num
    have hf₂_bij : Function.Bijective f₂ :=
      (Fintype.bijective_iff_injective_and_card f₂).mpr
        ⟨fun i j h ↦ hf₂_mono.injective (congrArg rk h), by rw [Fintype.card_fin, hcardC]⟩
    let σ : Fin 9 ≃ Fin 9 :=
      (codewordPAryEquiv hcard3 zmod3TwoZpowers C hk).symm.trans
        (Equiv.ofBijective f₂ hf₂_bij).symm
    have hσ_mono : StrictMono σ := fun i j hij ↦ by
      have h1 : rk (f₁ i) < rk (f₁ j) := hf₁_mono hij
      have h2 : rk (f₂ (σ i)) < rk (f₂ (σ j)) := by
        have hi : f₂ (σ i) = f₁ i := Equiv.apply_symm_apply (Equiv.ofBijective f₂ hf₂_bij) (f₁ i)
        have hj : f₂ (σ j) = f₁ j := Equiv.apply_symm_apply (Equiv.ofBijective f₂ hf₂_bij) (f₁ j)
        rwa [hi, hj]
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (hf₂_mono.monotone hle) h2
    have hσ_id : ∀ k : Fin 9, σ k = k := by
      have hge : ∀ n : ℕ, ∀ (hn : n < 9), n ≤ (σ ⟨n, hn⟩ : ℕ) := by
        intro n
        induction n with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hlt : (σ ⟨m, by omega⟩ : ℕ) < (σ ⟨m + 1, hm⟩ : ℕ) :=
            hσ_mono (show (⟨m, by omega⟩ : Fin 9) < ⟨m + 1, hm⟩ by simp [Fin.lt_def])
          have ihm := ih (by omega)
          omega
      have hle : ∀ n : ℕ, ∀ (hn : n < 9), (σ ⟨8 - n, by omega⟩ : ℕ) ≤ 8 - n := by
        intro n
        induction n with
        | zero => intro _; have := (σ ⟨8, by omega⟩).2; omega
        | succ m ih =>
          intro hm
          have hlt : (σ ⟨8 - (m + 1), by omega⟩ : ℕ) < (σ ⟨8 - m, by omega⟩ : ℕ) :=
            hσ_mono (show (⟨8 - (m + 1), by omega⟩ : Fin 9) < ⟨8 - m, by omega⟩ by
              simp [Fin.lt_def]; omega)
          have ihm := ih (by omega)
          omega
      intro k
      have hk_fin : (⟨k.1, k.2⟩ : Fin 9) = k := Fin.eta k k.2
      have h1 : k.1 ≤ (σ k : ℕ) := by simpa [hk_fin] using hge k.1 k.2
      have h2 := hle (8 - k.1) (by omega)
      have hk_eq : (⟨8 - (8 - k.1), by omega⟩ : Fin 9) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq] at h2
      have h2' : (σ k : ℕ) ≤ k.1 := by omega
      exact Fin.ext (by omega)
    intro k
    have h1 : f₂ (σ k) = f₁ k := Equiv.apply_symm_apply (Equiv.ofBijective f₂ hf₂_bij) (f₁ k)
    rw [hσ_id k] at h1
    exact (congrArg Subtype.val h1).symm
  have he₁ := heC_eq C₁ hk₁ w₁ hw₁_mem (by decide)
  have he₂ := heC_eq C₂ hk₂ w₂ hw₂_mem (by decide)
  let v : Fin 9 → ZMod 2 := ![1, 1, 0, 1, 0, 1, 0, 1, 1]
  have hv₁ : v ∈ (mhParityCheckMatrix hcard3 zmod3TwoZpowers C₁
      (codewordPAryEquiv hcard3 zmod3TwoZpowers C₁ hk₁)).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨j, b⟩
    simp only [Matrix.mulVec, dotProduct, mhParityCheckMatrix_apply, Pi.zero_apply]
    simp_rw [he₁, hsymm3]
    exact (by decide : ∀ (j : Fin 3) (b : Fin (3 ^ 1)),
      (∑ k : Fin 9, (if w₁ k j = (b.1 : ZMod 3) then (1 : ZMod 2) else 0) * v k) = 0) j b
  have hv₂ : v ∉ (mhParityCheckMatrix hcard3 zmod3TwoZpowers C₂
      (codewordPAryEquiv hcard3 zmod3TwoZpowers C₂ hk₂)).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    intro h0
    have hrow := congrFun h0 (0, 0)
    simp only [Matrix.mulVec, dotProduct, mhParityCheckMatrix_apply, Pi.zero_apply] at hrow
    simp_rw [he₂, hsymm3] at hrow
    exact absurd hrow (by decide)
  intro heq
  exact hv₂ (heq ▸ hv₁)

end EquivalencePreservation

/-! ### 3. Example: Three Non-Monomially Equivalent `[5, 3, 2]_3` Codes (lines 884–903) -/

section Example532

/-- First `[5, 3, 2]_3` generator matrix `G₁` from the final example of Section `sec:equivalence`.
-/
def ex46G1 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 2

/-- Second `[5, 3, 2]_3` generator matrix `G₂` from the final example of Section `sec:equivalence`.
-/
def ex46G2 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 2 | 0, 4 => 2
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 2

/-- Third `[5, 3, 2]_3` generator matrix `G₃` from the final example of Section `sec:equivalence`.
-/
def ex46G3 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 2

/-- Linear code `C₁` generated by `ex46G1`. -/
def ex46C1 : TauCeti.LinearCode (ZMod 3) (Fin 5) := ex46G1.generatedBy

/-- Linear code `C₂` generated by `ex46G2`. -/
def ex46C2 : TauCeti.LinearCode (ZMod 3) (Fin 5) := ex46G2.generatedBy

/-- Linear code `C₃` generated by `ex46G3`. -/
def ex46C3 : TauCeti.LinearCode (ZMod 3) (Fin 5) := ex46G3.generatedBy

private lemma linearIndependent_rows_systematic {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0) :
    LinearIndependent (ZMod 3) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrFun hg ⟨j.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at h
  have hsum : (∑ i : Fin 3, g i * G i ⟨j.1, by omega⟩) = g j := by
    rw [Finset.sum_eq_single j]
    · simp [hsys]
    · intro i _ hij; simp [hsys, hij]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  exact hsum ▸ h

private lemma finrank_ex46_helper {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0) :
    Module.finrank (ZMod 3) G.generatedBy = 3 := by
  have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) (linearIndependent_rows_systematic hsys)
  rw [Fintype.card_fin] at h
  exact h.symm

private lemma weightDist_ex46_helper {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0) (w : ℕ) :
    (G.generatedBy : Set (Fin 5 → ZMod 3)).weightDistribution w =
      (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = w).card := by
  classical
  have hli := linearIndependent_rows_systematic hsys
  let enc := (Matrix.isGeneratorMatrix_generatedBy G).encodingEquiv hli
  rw [Set.weightDistribution_def]
  have hcard1 :
      Nat.card {x : Fin 5 → ZMod 3 // x ∈ (G.generatedBy : Set (Fin 5 → ZMod 3)) ∧
        hammingNorm x = w} =
      Fintype.card {m : Fin 3 → ZMod 3 // hammingNorm (m ᵥ* G) = w} := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨enc.symm ⟨x.1, x.2.1⟩, by
          have h := (Matrix.isGeneratorMatrix_generatedBy G).vecMul_encodingEquiv_symm_apply hli
            ⟨x.1, x.2.1⟩
          rw [h]; exact x.2.2⟩
        invFun := fun m ↦ ⟨m.1 ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨m.1, rfl⟩, m.2⟩
        left_inv := fun x ↦ Subtype.ext
          ((Matrix.isGeneratorMatrix_generatedBy G).vecMul_encodingEquiv_symm_apply hli
            ⟨x.1, x.2.1⟩)
        right_inv := fun m ↦ Subtype.ext (by
          dsimp only
          apply enc.injective
          apply Subtype.ext
          rw [enc.apply_symm_apply]
          exact ((Matrix.isGeneratorMatrix_generatedBy G).coe_encodingEquiv_apply hli m.1).symm) }
  rw [hcard1, Fintype.card_subtype]

private lemma weightEnum_ex46_helper {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0)
    {c2 c3 c4 c5 : ℕ}
    (h0 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 0).card = 1)
    (h1 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 1).card = 0)
    (h2 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 2).card = c2)
    (h3 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 3).card = c3)
    (h4 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 4).card = c4)
    (h5 : (Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦ hammingNorm (m ᵥ* G) = 5).card = c5) :
    (G.generatedBy : Set (Fin 5 → ZMod 3)).weightEnumerator =
      MvPolynomial.X 0 ^ 5 +
        (c2 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        (c3 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
        (c4 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 +
        (c5 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 5 := by
  rw [Set.weightEnumerator_def, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weightDist_ex46_helper hsys, h0, h1, h2, h3, h4, h5]
  simp only [Nat.cast_one, Nat.cast_zero, map_one, map_zero, zero_mul, add_zero, one_mul,
    pow_zero, mul_one, pow_one, map_natCast]
  ring

private lemma hammingMinDist_ex46_helper {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0)
    (h1 : (G.generatedBy : Set (Fin 5 → ZMod 3)).weightDistribution 1 = 0)
    (h2 : (G.generatedBy : Set (Fin 5 → ZMod 3)).weightDistribution 2 ≠ 0) :
    (G.generatedBy : Set (Fin 5 → ZMod 3)).hammingMinDist = 2 := by
  have hne : G.generatedBy ≠ ⊥ := by
    intro hbot
    have hk := finrank_ex46_helper hsys
    rw [hbot, finrank_bot] at hk; omega
  have hne_add : (G.generatedBy.toAddSubgroup : AddSubgroup (Fin 5 → ZMod 3)) ≠ ⊥ := by
    intro hbot; apply hne; ext x
    exact (Submodule.mem_toAddSubgroup _).symm.trans (by rw [hbot]; exact AddSubgroup.mem_bot)
  have hfin : (G.generatedBy : Set (Fin 5 → ZMod 3)).Finite := Set.toFinite _
  obtain ⟨x₂, hx₂, hwt₂⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp h2
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hwt₂
  have hle : (G.generatedBy : Set (Fin 5 → ZMod 3)).hammingMinDist ≤ 2 := by
    simpa [hwt₂] using Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hx₂ hx₂0
  have hge : 2 ≤ (G.generatedBy : Set (Fin 5 → ZMod 3)).hammingMinDist := by
    change 2 ≤ ((G.generatedBy.toAddSubgroup : AddSubgroup (Fin 5 → ZMod 3)) :
      Set (Fin 5 → ZMod 3)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    by_contra hlt
    have hwt1 : hammingNorm x = 1 := by omega
    have hne1 : (G.generatedBy : Set (Fin 5 → ZMod 3)).weightDistribution 1 ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨x, hx, hwt1⟩
    exact hne1 h1
  omega

/-- Dimensions of `ex46C1`, `ex46C2`, `ex46C3` are all `3`. -/
theorem ex46_finranks :
    Module.finrank (ZMod 3) ex46C1 = 3 ∧
      Module.finrank (ZMod 3) ex46C2 = 3 ∧
      Module.finrank (ZMod 3) ex46C3 = 3 :=
  ⟨finrank_ex46_helper (by decide), finrank_ex46_helper (by decide),
    finrank_ex46_helper (by decide)⟩

/-- Bivariate weight enumerator of `ex46C1`: `X₀⁵ + 2 X₀³ X₁² + 14 X₀² X₁³ + 6 X₀ X₁⁴ + 4 X₁⁵`. -/
theorem ex46C1_weightEnumerator :
    (ex46C1 : Set (Fin 5 → ZMod 3)).weightEnumerator =
      MvPolynomial.X 0 ^ 5 + 2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        14 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 + 4 * MvPolynomial.X 1 ^ 5 := by
  change (ex46G1.generatedBy : Set (Fin 5 → ZMod 3)).weightEnumerator = _
  rw [weightEnum_ex46_helper (by decide) (c2 := 2) (c3 := 14) (c4 := 6) (c5 := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Bivariate weight enumerator of `ex46C2`: `X₀⁵ + 6 X₀³ X₁² + 8 X₀² X₁³ + 6 X₀ X₁⁴ + 6 X₁⁵`. -/
theorem ex46C2_weightEnumerator :
    (ex46C2 : Set (Fin 5 → ZMod 3)).weightEnumerator =
      MvPolynomial.X 0 ^ 5 + 6 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        8 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 + 6 * MvPolynomial.X 1 ^ 5 := by
  change (ex46G2.generatedBy : Set (Fin 5 → ZMod 3)).weightEnumerator = _
  rw [weightEnum_ex46_helper (by decide) (c2 := 6) (c3 := 8) (c4 := 6) (c5 := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Bivariate weight enumerator of `ex46C3`: `X₀⁵ + 4 X₀³ X₁² + 8 X₀² X₁³ + 12 X₀ X₁⁴ + 2 X₁⁵`. -/
theorem ex46C3_weightEnumerator :
    (ex46C3 : Set (Fin 5 → ZMod 3)).weightEnumerator =
      MvPolynomial.X 0 ^ 5 + 4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        8 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
        12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 + 2 * MvPolynomial.X 1 ^ 5 := by
  change (ex46G3.generatedBy : Set (Fin 5 → ZMod 3)).weightEnumerator = _
  rw [weightEnum_ex46_helper (by decide) (c2 := 4) (c3 := 8) (c4 := 12) (c5 := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Minimum Hamming distances of `ex46C1`, `ex46C2`, `ex46C3` are all `2`. -/
theorem ex46_hammingMinDists :
    (ex46C1 : Set (Fin 5 → ZMod 3)).hammingMinDist = 2 ∧
      (ex46C2 : Set (Fin 5 → ZMod 3)).hammingMinDist = 2 ∧
      (ex46C3 : Set (Fin 5 → ZMod 3)).hammingMinDist = 2 := by
  have hsys1 : ∀ i j : Fin 3, ex46G1 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hsys2 : ∀ i j : Fin 3, ex46G2 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hsys3 : ∀ i j : Fin 3, ex46G3 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  refine ⟨hammingMinDist_ex46_helper hsys1 (by rw [weightDist_ex46_helper hsys1]; decide)
      (by rw [weightDist_ex46_helper hsys1]; decide),
    hammingMinDist_ex46_helper hsys2 (by rw [weightDist_ex46_helper hsys2]; decide)
      (by rw [weightDist_ex46_helper hsys2]; decide),
    hammingMinDist_ex46_helper hsys3 (by rw [weightDist_ex46_helper hsys3]; decide)
      (by rw [weightDist_ex46_helper hsys3]; decide)⟩

/-- `ex46C1`, `ex46C2`, and `ex46C3` are pairwise non-monomially equivalent (proved via their
distinct bivariate weight enumerators). -/
theorem ex46_pairwise_not_isMonomialEquivalent :
    ¬ TauCeti.IsMonomialEquivalent ex46C1 ex46C2 ∧
      ¬ TauCeti.IsMonomialEquivalent ex46C1 ex46C3 ∧
      ¬ TauCeti.IsMonomialEquivalent ex46C2 ex46C3 := by
  have hsys1 : ∀ i j : Fin 3, ex46G1 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hsys2 : ∀ i j : Fin 3, ex46G2 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hsys3 : ∀ i j : Fin 3, ex46G3 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hw1 : (ex46C1 : Set (Fin 5 → ZMod 3)).weightDistribution 2 = 2 := by
    rw [ex46C1, weightDist_ex46_helper hsys1]; decide
  have hw2 : (ex46C2 : Set (Fin 5 → ZMod 3)).weightDistribution 2 = 6 := by
    rw [ex46C2, weightDist_ex46_helper hsys2]; decide
  have hw3 : (ex46C3 : Set (Fin 5 → ZMod 3)).weightDistribution 2 = 4 := by
    rw [ex46C3, weightDist_ex46_helper hsys3]; decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.weightDistribution_eq 2; omega
  · have := h.weightDistribution_eq 2; omega
  · have := h.weightDistribution_eq 2; omega

private def ksMsgMatrix (G : Matrix (Fin 3) (Fin 5) (ZMod 3)) :
    Matrix (Fin 5 × ZMod 3) (Fin 3 → ZMod 3) (ZMod 2) :=
  Matrix.of fun ⟨j, β⟩ m ↦ if (m ᵥ* G) j = β then (1 : ZMod 2) else 0

private lemma ksMatrix_rank_eq_ksMsgMatrix {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0)
    [Fintype G.generatedBy] :
    (ksMatrix G.generatedBy).rank = (ksMsgMatrix G).rank := by
  have hli := linearIndependent_rows_systematic hsys
  let enc := (Matrix.isGeneratorMatrix_generatedBy G).encodingEquiv hli
  have hre : ksMatrix G.generatedBy =
      Matrix.reindex (Equiv.refl _) enc.toEquiv (ksMsgMatrix G) := by
    ext ⟨j, β⟩ c
    simp only [ksMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, ksMsgMatrix, Matrix.of_apply]
    have h := (Matrix.isGeneratorMatrix_generatedBy G).vecMul_encodingEquiv_symm_apply hli c
    change (if c.1 j = β then (1 : ZMod 2) else 0) = if (enc.symm c ᵥ* G) j = β then 1 else 0
    rw [h]
  rw [hre]
  exact Matrix.rank_reindex _ _ _

private lemma rank_ksMsgMatrix_of_witness {G : Matrix (Fin 3) (Fin 5) (ZMod 3)} {rk : ℕ}
    (rows : Fin rk → Fin 5 × ZMod 3) (cols : Fin rk → Fin 3 → ZMod 3)
    (invM : Matrix (Fin rk) (Fin rk) (ZMod 2))
    (hprod : (Matrix.of fun r c : Fin rk ↦ ksMsgMatrix G (rows r) (cols c)) * invM = 1)
    (hspan : ∀ (j : Fin 5) (β : ZMod 3),
      (ksMsgMatrix G).row (j, β) ∈ Submodule.span (ZMod 2) (Set.range fun r : Fin rk ↦
        (ksMsgMatrix G).row (rows r))) :
    (ksMsgMatrix G).rank = rk := by
  classical
  have hle : (ksMsgMatrix G).rank ≤ rk := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hsub : Submodule.span (ZMod 2) (Set.range (ksMsgMatrix G).row) ≤
        Submodule.span (ZMod 2) (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨j, β⟩, rfl⟩
      exact hspan j β
    have h1 := Submodule.finrank_mono hsub
    have h2 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r))) ≤
        rk := by
      have hcard := finrank_span_le_card (R := ZMod 2)
        (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r))
      have hrc : (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r)).toFinset.card ≤ rk := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact hcard.trans hrc
    exact h1.trans h2
  have hge : rk ≤ (ksMsgMatrix G).rank := by
    let S : Matrix (Fin rk) (Fin rk) (ZMod 2) :=
      Matrix.of fun r c ↦ ksMsgMatrix G (rows r) (cols c)
    have hS_rk : S.rank = rk := by
      have h1 : (S * invM).rank = rk := by
        rw [hprod, Matrix.rank_one, Fintype.card_fin]
      have h2 : (S * invM).rank ≤ S.rank := Matrix.rank_mul_le_left S invM
      have h3 : S.rank ≤ rk := Matrix.rank_le_width S
      omega
    have hS_eq : S = (ksMsgMatrix G).submatrix rows cols := rfl
    have hS_le : S.rank ≤ (ksMsgMatrix G).rank := by
      rw [hS_eq]
      exact Matrix.rank_submatrix_le (ksMsgMatrix G) rows cols
    omega
  omega

private lemma ksMsgMatrix_row_two_mem_span (G : Matrix (Fin 3) (Fin 5) (ZMod 3))
    {rk : ℕ} (rows : Fin rk → Fin 5 × ZMod 3)
    (h00 : (0, 0) ∈ Set.range rows) (h01 : (0, 1) ∈ Set.range rows)
    (h02 : (0, 2) ∈ Set.range rows)
    {j : Fin 5} (hj0 : (j, 0) ∈ Set.range rows) (hj1 : (j, 1) ∈ Set.range rows) :
    (ksMsgMatrix G).row (j, 2) ∈
      Submodule.span (ZMod 2) (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r)) := by
  let S := Submodule.span (ZMod 2) (Set.range fun r : Fin rk ↦ (ksMsgMatrix G).row (rows r))
  have hmem : ∀ p, p ∈ Set.range rows → (ksMsgMatrix G).row p ∈ S := by
    rintro p ⟨r, rfl⟩
    exact Submodule.subset_span ⟨r, rfl⟩
  have hsum : (ksMsgMatrix G).row (j, 2) =
      (ksMsgMatrix G).row (0, 0) + (ksMsgMatrix G).row (0, 1) + (ksMsgMatrix G).row (0, 2) +
        (ksMsgMatrix G).row (j, 0) + (ksMsgMatrix G).row (j, 1) := by
    ext m
    simp only [Pi.add_apply, Matrix.row_apply, ksMsgMatrix, Matrix.of_apply]
    have hdec : ∀ a b : ZMod 3,
        (if b = 2 then (1 : ZMod 2) else 0) =
          (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0) + (if a = 2 then 1 else 0) +
            (if b = 0 then 1 else 0) + (if b = 1 then 1 else 0) := by decide
    exact hdec ((m ᵥ* G) 0) ((m ᵥ* G) j)
  rw [hsum]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (hmem _ h00) (hmem _ h01)) (hmem _ h02))
    (hmem _ hj0)) (hmem _ hj1)

private def ex46Rows11 : Fin 11 → Fin 5 × ZMod 3 :=
  ![(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (4,1)]

private def ex46Rows9 : Fin 9 → Fin 5 × ZMod 3 :=
  ![(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1)]

private def ex46Cols1 : Fin 11 → Fin 3 → ZMod 3 :=
  ![![0,0,0], ![0,0,1], ![0,0,2], ![0,1,0], ![0,1,1], ![0,1,2], ![0,2,0],
    ![1,0,0], ![1,1,0], ![1,2,0], ![2,0,0]]

private def ex46Cols2 : Fin 9 → Fin 3 → ZMod 3 :=
  ![![0,0,0], ![0,0,1], ![0,0,2], ![0,1,0], ![0,1,1], ![0,1,2], ![0,2,0], ![1,0,0], ![2,0,0]]

private def ex46Cols3 : Fin 11 → Fin 3 → ZMod 3 :=
  ![![0,0,0], ![0,0,1], ![0,0,2], ![0,1,0], ![0,2,0], ![1,0,0], ![1,0,1],
    ![1,0,2], ![1,1,0], ![1,2,0], ![2,0,0]]

private def bitMatrix {n : ℕ} (masks : Fin n → ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit (masks i) j.1 then (1 : ZMod 2) else 0

private lemma hammingMinDist_ksMatrix_eq_four_of_disjoint {G : Matrix (Fin 3) (Fin 5) (ZMod 3)}
    (hsys : ∀ i j : Fin 3, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0)
    (m₁ m₂ : Fin 3 → ZMod 3) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hdisj : ∀ j : Fin 5, (m₁ ᵥ* G) j = 0 ∨ (m₂ ᵥ* G) j = 0)
    [Fintype G.generatedBy] :
    ((ksMatrix G.generatedBy).checkedBy : Set (G.generatedBy → ZMod 2)).hammingMinDist = 4 := by
  classical
  let C := G.generatedBy
  let c₁ : C := ⟨m₁ ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨m₁, rfl⟩⟩
  let c₂ : C := ⟨m₂ ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨m₂, rfl⟩⟩
  have hli := linearIndependent_rows_systematic hsys
  let enc := (Matrix.isGeneratorMatrix_generatedBy G).encodingEquiv hli
  have henc_inj : ∀ a b : Fin 3 → ZMod 3, a ᵥ* G = b ᵥ* G → a = b := fun a b h ↦ by
    apply enc.injective
    apply Subtype.ext
    rw [(Matrix.isGeneratorMatrix_generatedBy G).coe_encodingEquiv_apply hli a,
      (Matrix.isGeneratorMatrix_generatedBy G).coe_encodingEquiv_apply hli b]
    exact h
  have hc₁0 : c₁ ≠ 0 := fun h ↦ hm₁ (henc_inj m₁ 0 (by simpa [c₁] using congrArg Subtype.val h))
  have hc₂0 : c₂ ≠ 0 := fun h ↦ hm₂ (henc_inj m₂ 0 (by simpa [c₂] using congrArg Subtype.val h))
  have hc₁₂ : c₁ ≠ c₂ := by
    intro h
    have h0 : ∀ j : Fin 5, (m₁ ᵥ* G) j = 0 := fun j ↦ by
      rcases hdisj j with hj | hj
      · exact hj
      · have heq : (m₁ ᵥ* G) j = (m₂ ᵥ* G) j := congrFun (congrArg Subtype.val h) j
        rw [heq]; exact hj
    exact hc₁0 (Subtype.ext (funext h0))
  have hc_sum0 : c₁ + c₂ ≠ 0 := by
    intro h
    have h0 : ∀ j : Fin 5, (m₁ ᵥ* G) j = 0 := fun j ↦ by
      rcases hdisj j with hj | hj
      · exact hj
      · have hs := congrFun (congrArg Subtype.val h) j
        change (m₁ ᵥ* G) j + (m₂ ᵥ* G) j = 0 at hs
        rwa [hj, add_zero] at hs
    exact hc₁0 (Subtype.ext (funext h0))
  have h01 : (0 : C) ≠ c₁ := hc₁0.symm
  have h02 : (0 : C) ≠ c₂ := hc₂0.symm
  have h03 : (0 : C) ≠ c₁ + c₂ := hc_sum0.symm
  have h13 : c₁ ≠ c₁ + c₂ := fun h ↦ hc₂0 (by simpa using h.symm)
  have h23 : c₂ ≠ c₁ + c₂ := fun h ↦ hc₁0 (by simpa using h.symm)
  let S : Finset C := {0, c₁, c₂, c₁ + c₂}
  have hS_card : S.card = 4 := by
    simp [S, h01, h02, h03, hc₁₂, h13, h23]
  let x : C → ZMod 2 := fun c ↦ if c ∈ S then 1 else 0
  have hx_mem : x ∈ (ksMatrix C).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨j, β⟩
    simp only [Matrix.mulVec, dotProduct, ksMatrix_apply, Pi.zero_apply, x]
    have hsum_S : (∑ c : C, (if c.1 j = β then (1 : ZMod 2) else 0) *
        (if c ∈ S then 1 else 0)) =
        ∑ c ∈ S, if c.1 j = β then (1 : ZMod 2) else 0 := by
      have h1 : (∑ c : C, (if c.1 j = β then (1 : ZMod 2) else 0) * (if c ∈ S then 1 else 0)) =
          ∑ c : C, if c ∈ S then (if c.1 j = β then (1 : ZMod 2) else 0) else 0 :=
        Finset.sum_congr rfl fun c _ ↦ by by_cases h : c ∈ S <;> simp [h]
      rw [h1, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun c : C ↦ c ∈ S) = S := by ext c; simp
      rw [hfilt]
    rw [hsum_S]
    have hsum4 : (∑ c ∈ S, if c.1 j = β then (1 : ZMod 2) else 0) =
        (if (0 : C).1 j = β then (1 : ZMod 2) else 0) +
        (if c₁.1 j = β then 1 else 0) +
        (if c₂.1 j = β then 1 else 0) +
        (if (c₁ + c₂).1 j = β then 1 else 0) := by
      simp only [S]
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [hc₁₂, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      ring
    rw [hsum4]
    have h0 : (0 : C).1 j = 0 := rfl
    have h2_0 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hdisj j with hj | hj
    · have h1 : c₁.1 j = 0 := hj
      have h3 : (c₁ + c₂).1 j = c₂.1 j := by
        change c₁.1 j + c₂.1 j = c₂.1 j; rw [h1, zero_add]
      rw [h0, h1, h3]
      by_cases h0β : (0 : ZMod 3) = β <;> by_cases h2β : c₂.1 j = β <;>
        simp [h0β, h2β, h2_0]
    · have h2 : c₂.1 j = 0 := hj
      have h3 : (c₁ + c₂).1 j = c₁.1 j := by
        change c₁.1 j + c₂.1 j = c₁.1 j; rw [h2, add_zero]
      rw [h0, h2, h3]
      by_cases h0β : (0 : ZMod 3) = β <;> by_cases h1β : c₁.1 j = β <;>
        simp [h0β, h1β, h2_0]
  have hx_wt : hammingNorm x = 4 := by
    have : Finset.univ.filter (fun c : C ↦ x c ≠ 0) = S := by ext c; simp [x]
    change (Finset.univ.filter (fun c : C ↦ x c ≠ 0)).card = 4
    rw [this, hS_card]
  have hx0 : x ≠ 0 := hammingNorm_pos_iff.mp (by omega)
  have hne : (ksMatrix C).checkedBy ≠ ⊥ := fun hbot ↦
    hx0 (Submodule.mem_bot (R := ZMod 2) |>.mp (hbot ▸ hx_mem))
  have hne_add : ((ksMatrix C).checkedBy.toAddSubgroup : AddSubgroup (C → ZMod 2)) ≠ ⊥ := by
    intro hbot; apply hne; ext y
    exact (Submodule.mem_toAddSubgroup _).symm.trans (by rw [hbot]; exact AddSubgroup.mem_bot)
  have hle : ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist ≤ 4 := by
    simpa [hx_wt] using Set.hammingMinDist_le_hammingNorm (ksMatrix C).checkedBy.zero_mem hx_mem hx0
  have hdisj1 : IsDisjunct 1 (ksMatrix C) := by
    refine isDisjunct_ksMatrix C fun T c₀ hT hc₀ ↦ ?_
    by_cases hT0 : T = ∅
    · subst hT0; exact ⟨0, fun _ hc ↦ False.elim (Finset.notMem_empty _ hc)⟩
    · have hcard1 : T.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        omega
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hne_cc : c.1 ≠ c₀.1 := fun h ↦ hc₀ (by rw [Finset.mem_singleton, Subtype.ext h])
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne_cc
      exact ⟨j, fun c' hc' ↦ by rwa [Finset.mem_singleton.mp hc']⟩
  have h3 : 3 ≤ ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist :=
    hammingMinDist_checkedBy_ge_of_isDisjunct hdisj1 hne
  obtain ⟨y, hy, hy0, hy_eq⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (ksMatrix C).checkedBy.toAddSubgroup) hne_add
  obtain ⟨k, hk⟩ := even_hammingNorm_of_mem_checkedBy_ksMatrix hy
  have hy_eq' : hammingNorm y = ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist := hy_eq
  have h4 : ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist = 4 := by omega
  exact h4

private lemma ksMsgMatrix_span_ex46Rows11 (G : Matrix (Fin 3) (Fin 5) (ZMod 3)) (j : Fin 5)
    (β : ZMod 3) :
    (ksMsgMatrix G).row (j, β) ∈
      Submodule.span (ZMod 2) (Set.range fun r : Fin 11 ↦ (ksMsgMatrix G).row (ex46Rows11 r)) := by
  fin_cases j <;> fin_cases β
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact ksMsgMatrix_row_two_mem_span G ex46Rows11 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact ksMsgMatrix_row_two_mem_span G ex46Rows11 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩
  · exact ksMsgMatrix_row_two_mem_span G ex46Rows11 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨7, rfl⟩ ⟨8, rfl⟩
  · exact Submodule.subset_span ⟨9, rfl⟩
  · exact Submodule.subset_span ⟨10, rfl⟩
  · exact ksMsgMatrix_row_two_mem_span G ex46Rows11 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨9, rfl⟩ ⟨10, rfl⟩

/-- Exact binary Construction I parameters `[27, 16, 4]_2` for `ex46C1` (lines 902–903). -/
theorem ex46C1_mh_params (eC : ex46C1 ≃ Fin ((3 ^ 1) ^ 3)) :
    Module.finrank (ZMod 2)
        (mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C1 eC).checkedBy =
        16 ∧
      ((mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C1 eC).checkedBy :
        Set (Fin 27 → ZMod 2)).hammingMinDist = 4 := by
  let _ : Fintype ex46C1 := Fintype.ofFinite _
  let _ : Fintype ex46G1.generatedBy := ‹Fintype ex46C1›
  have hsys : ∀ i j : Fin 3, ex46G1 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
    (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C1 eC
  rw [← hperm.finrank_eq, ← hperm.hammingMinDist_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.finrank_checkedBy]
    have hcardC : Fintype.card ex46C1 = 27 := by
      have hm : Fintype.card ex46C1 = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) ex46C1 :=
        Module.card_eq_pow_finrank
      rw [hm, ZMod.card 3, ex46_finranks.1]
      norm_num
    have hrk : (ksMatrix ex46C1).rank = 11 := by
      rw [show (ksMatrix ex46C1).rank = (ksMsgMatrix ex46G1).rank from
        ksMatrix_rank_eq_ksMsgMatrix hsys]
      exact rank_ksMsgMatrix_of_witness ex46Rows11 ex46Cols1
        (bitMatrix ![1345, 891, 1960, 1130, 827, 1999, 269, 414, 142, 274, 4]) (by decide)
        (ksMsgMatrix_span_ex46Rows11 ex46G1)
    rw [hcardC, hrk]
  · exact hammingMinDist_ksMatrix_eq_four_of_disjoint hsys ![0, 0, 1] ![1, 1, 0]
      (by decide) (by decide) (by decide)

/-- Exact binary Construction I parameters `[27, 18, 4]_2` for `ex46C2` (lines 902–903). -/
theorem ex46C2_mh_params (eC : ex46C2 ≃ Fin ((3 ^ 1) ^ 3)) :
    Module.finrank (ZMod 2)
        (mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C2 eC).checkedBy =
        18 ∧
      ((mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C2 eC).checkedBy :
        Set (Fin 27 → ZMod 2)).hammingMinDist = 4 := by
  let _ : Fintype ex46C2 := Fintype.ofFinite _
  let _ : Fintype ex46G2.generatedBy := ‹Fintype ex46C2›
  have hsys : ∀ i j : Fin 3, ex46G2 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
    (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C2 eC
  rw [← hperm.finrank_eq, ← hperm.hammingMinDist_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.finrank_checkedBy]
    have hcardC : Fintype.card ex46C2 = 27 := by
      have hm : Fintype.card ex46C2 = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) ex46C2 :=
        Module.card_eq_pow_finrank
      rw [hm, ZMod.card 3, ex46_finranks.2.1]
      norm_num
    have hcol34 :
        ∀ β : ZMod 3, (ksMsgMatrix ex46G2).row (4, β) = (ksMsgMatrix ex46G2).row (3, β) := by
      intro β
      ext m
      have h34 : (m ᵥ* ex46G2) 4 = (m ᵥ* ex46G2) 3 := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ex46G2]
      simp [Matrix.row_apply, ksMsgMatrix, h34]
    have hrk : (ksMatrix ex46C2).rank = 9 := by
      rw [show (ksMatrix ex46C2).rank = (ksMsgMatrix ex46G2).rank from
        ksMatrix_rank_eq_ksMsgMatrix hsys]
      refine rank_ksMsgMatrix_of_witness ex46Rows9 ex46Cols2
        (bitMatrix ![341, 233, 434, 364, 169, 469, 31, 2, 4]) (by decide) ?_
      intro j β
      fin_cases j <;> fin_cases β
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
      · exact Submodule.subset_span ⟨4, rfl⟩
      · exact ksMsgMatrix_row_two_mem_span ex46G2 ex46Rows9 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
          ⟨3, rfl⟩ ⟨4, rfl⟩
      · exact Submodule.subset_span ⟨5, rfl⟩
      · exact Submodule.subset_span ⟨6, rfl⟩
      · exact ksMsgMatrix_row_two_mem_span ex46G2 ex46Rows9 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
          ⟨5, rfl⟩ ⟨6, rfl⟩
      · exact Submodule.subset_span ⟨7, rfl⟩
      · exact Submodule.subset_span ⟨8, rfl⟩
      · exact ksMsgMatrix_row_two_mem_span ex46G2 ex46Rows9 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
          ⟨7, rfl⟩ ⟨8, rfl⟩
      · exact (hcol34 0).symm ▸ Submodule.subset_span ⟨7, rfl⟩
      · exact (hcol34 1).symm ▸ Submodule.subset_span ⟨8, rfl⟩
      · exact (hcol34 2).symm ▸
          ksMsgMatrix_row_two_mem_span ex46G2 ex46Rows9 ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
            ⟨7, rfl⟩ ⟨8, rfl⟩
    rw [hcardC, hrk]
  · exact hammingMinDist_ksMatrix_eq_four_of_disjoint hsys ![0, 0, 1] ![1, 2, 0]
      (by decide) (by decide) (by decide)

/-- Exact binary Construction I parameters `[27, 16, 4]_2` for `ex46C3` (lines 902–903). -/
theorem ex46C3_mh_params (eC : ex46C3 ≃ Fin ((3 ^ 1) ^ 3)) :
    Module.finrank (ZMod 2)
        (mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C3 eC).checkedBy =
        16 ∧
      ((mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C3 eC).checkedBy :
        Set (Fin 27 → ZMod 2)).hammingMinDist = 4 := by
  let _ : Fintype ex46C3 := Fintype.ofFinite _
  let _ : Fintype ex46G3.generatedBy := ‹Fintype ex46C3›
  have hsys : ∀ i j : Fin 3, ex46G3 i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by decide
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
    (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C3 eC
  rw [← hperm.finrank_eq, ← hperm.hammingMinDist_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.finrank_checkedBy]
    have hcardC : Fintype.card ex46C3 = 27 := by
      have hm : Fintype.card ex46C3 = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) ex46C3 :=
        Module.card_eq_pow_finrank
      rw [hm, ZMod.card 3, ex46_finranks.2.2]
      norm_num
    have hrk : (ksMatrix ex46C3).rank = 11 := by
      rw [show (ksMatrix ex46C3).rank = (ksMsgMatrix ex46G3).rank from
        ksMatrix_rank_eq_ksMsgMatrix hsys]
      exact rank_ksMsgMatrix_of_witness ex46Rows11 ex46Cols3
        (bitMatrix ![2041, 1061, 577, 269, 145, 2002, 1125, 550, 285, 142, 4]) (by decide)
        (ksMsgMatrix_span_ex46Rows11 ex46G3)
    rw [hcardC, hrk]
  · exact hammingMinDist_ksMatrix_eq_four_of_disjoint hsys ![0, 0, 1] ![0, 1, 0]
      (by decide) (by decide) (by decide)

/-- Unconditional binary Construction I parameters `[27, 16, 4]_2`, `[27, 18, 4]_2`, and
`[27, 16, 4]_2` for `ex46C1`, `ex46C2`, and `ex46C3` under canonical `codewordPAryEquiv`
ordering (Example 4.6, lines 902–903). -/
theorem ex46_canonical_mh_params :
    let _ : Fintype ex46C1 := Fintype.ofFinite _
    let _ : Fintype ex46C2 := Fintype.ofFinite _
    let _ : Fintype ex46C3 := Fintype.ofFinite _
    let H₁ := mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C1
      (codewordPAryEquiv (by decide) zmod3TwoZpowers ex46C1 ex46_finranks.1)
    let H₂ := mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C2
      (codewordPAryEquiv (by decide) zmod3TwoZpowers ex46C2 ex46_finranks.2.1)
    let H₃ := mhParityCheckMatrix (p := 3) (r := 1) (by decide) zmod3TwoZpowers ex46C3
      (codewordPAryEquiv (by decide) zmod3TwoZpowers ex46C3 ex46_finranks.2.2)
    (Module.finrank (ZMod 2) H₁.checkedBy = 16 ∧
      (H₁.checkedBy : Set (Fin 27 → ZMod 2)).hammingMinDist = 4) ∧
    (Module.finrank (ZMod 2) H₂.checkedBy = 18 ∧
      (H₂.checkedBy : Set (Fin 27 → ZMod 2)).hammingMinDist = 4) ∧
    (Module.finrank (ZMod 2) H₃.checkedBy = 16 ∧
      (H₃.checkedBy : Set (Fin 27 → ZMod 2)).hammingMinDist = 4) := by
  let _ : Fintype ex46C1 := Fintype.ofFinite _
  let _ : Fintype ex46C2 := Fintype.ofFinite _
  let _ : Fintype ex46C3 := Fintype.ofFinite _
  exact ⟨ex46C1_mh_params _, ex46C2_mh_params _, ex46C3_mh_params _⟩

end Example532

end Papers.arxiv_2512_23872
