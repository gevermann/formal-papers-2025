module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.EncodedProd
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card

/-!
# Primitive-Recursive Indexing and Transition Evaluator for `foldedTM M₀' w`

This module defines canonical finite bijections for the universal TM0 alphabet `UnivΓ`, state set
`UnivΛ`, folded symbols `FoldedSym UnivΓ`, and folded states `FoldedState UnivΛ L`, and constructs
a primitive-recursive transition evaluator `foldedDeltaCode : List ℕ → ℕ → ℕ → ℕ` matching
`(foldedTM Turing.TM0.Universal.M₀' w).delta` exactly.

## Main definitions

* `eUnivΓ`, `nUnivΓ`, `eUnivΛ`, `nUnivΛ`: canonical finite indexing of `UnivΓ` and `UnivΛ`.
* `nFoldSym`, `foldedSymEquiv`: bijection `FoldedSym UnivΓ ≃ Fin nFoldSym`.
* `nFoldQ`, `foldedStateEquiv`: bijection `FoldedState UnivΛ L ≃ Fin (nFoldQ L)`.
* `packDelta`, `foldedDeltaCode`: packed transition code for `(foldedTM M₀' w).delta`.

## Main results

* `primrec_of_finite`: every function from a finite `Primcodable` type to `ℕ` is primitive
  recursive.
* `nUnivΓ_pos`, `nUnivΛ_pos`: positivity of the universal alphabet and state cardinalities.
* `primrec_foldedDeltaCode`, `foldedDeltaCode_spec`, `foldedDeltaCode_bounds`.
-/

namespace Papers.arxiv_2504_07339

public section

/-! ### Finite-Domain Primitive Recursion & Universal Alphabet/State Indexing -/

/-- Any function from a finite `Primcodable` type to `ℕ` is primitive recursive. -/
theorem primrec_of_finite {α : Type} [Finite α] [Primcodable α] (f : α → ℕ) : Primrec f := by
  let _ : Fintype α := Fintype.ofFinite α
  let M := Finset.univ.sup (fun a : α ↦ Encodable.encode a) + 1
  let tbl : List ℕ := (List.range M).map fun k ↦
    match Encodable.decode (α := α) k with
    | some a => f a
    | none => 0
  refine ((Primrec.list_getD 0).comp (Primrec.const tbl) Primrec.encode).of_eq fun a ↦ ?_
  have hlt : Encodable.encode a < M :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x : α ↦ Encodable.encode x) (Finset.mem_univ a))
  dsimp only [tbl]
  rw [getD_map_range _ hlt, Encodable.encodek]

/-- Cardinality of `UnivΓ`. -/
noncomputable def nUnivΓ : ℕ := Nat.card UnivΓ

/-- Cardinality of `UnivΛ`. -/
noncomputable def nUnivΛ : ℕ := Nat.card UnivΛ

/-- `0 < nUnivΓ`. -/
theorem nUnivΓ_pos : 0 < nUnivΓ := Nat.card_pos

/-- `0 < nUnivΛ`. -/
theorem nUnivΛ_pos : 0 < nUnivΛ := Nat.card_pos

/-- Canonical bijection `UnivΓ ≃ Fin nUnivΓ`. -/
noncomputable def eUnivΓ : UnivΓ ≃ Fin nUnivΓ := by
  let _ : Fintype UnivΓ := Fintype.ofFinite UnivΓ
  exact (Fintype.equivFin UnivΓ).trans (finCongr Nat.card_eq_fintype_card.symm)

/-- Canonical bijection `UnivΛ ≃ Fin nUnivΛ`. -/
noncomputable def eUnivΛ : UnivΛ ≃ Fin nUnivΛ := by
  let _ : Fintype UnivΛ := Fintype.ofFinite UnivΛ
  exact (Fintype.equivFin UnivΛ).trans (finCongr Nat.card_eq_fintype_card.symm)

private noncomputable def defΓCode : ℕ := (eUnivΓ default).val

private noncomputable def defΛCode : ℕ := (eUnivΛ default).val

/-! ### Folded Symbol and Control State Bijections -/

/-- Number of folded tape symbols `2 + |UnivΓ|²`. -/
noncomputable def nFoldSym : ℕ := 2 + nUnivΓ * nUnivΓ

/-- `2 < nFoldSym`. -/
theorem two_lt_nFoldSym : 2 < nFoldSym := by
  have h := nUnivΓ_pos
  have h2 := Nat.mul_pos h h
  dsimp only [nFoldSym]; omega

/-- Canonical bijection `FoldedSym UnivΓ ≃ Fin nFoldSym`. -/
noncomputable def foldedSymEquiv : FoldedSym UnivΓ ≃ Fin nFoldSym where
  toFun
    | .blank => ⟨0, by have := two_lt_nFoldSym; omega⟩
    | .leftEnd => ⟨1, by have := two_lt_nFoldSym; omega⟩
    | .cell p n =>
      ⟨2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val, by
        have hp : (eUnivΓ p).val + 1 ≤ nUnivΓ := (eUnivΓ p).isLt
        have hn := (eUnivΓ n).isLt
        have hm : ((eUnivΓ p).val + 1) * nUnivΓ ≤ nUnivΓ * nUnivΓ := Nat.mul_le_mul_right _ hp
        rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [nFoldSym]; omega⟩
  invFun k :=
    if h0 : k.val = 0 then .blank
    else if h1 : k.val = 1 then .leftEnd
    else
      .cell (eUnivΓ.symm ⟨(k.val - 2) / nUnivΓ, Nat.div_lt_of_lt_mul (by
          have := k.isLt; dsimp only [nFoldSym] at this; omega)⟩)
        (eUnivΓ.symm ⟨(k.val - 2) % nUnivΓ, Nat.mod_lt _ nUnivΓ_pos⟩)
  left_inv s := by
    cases s with
    | blank => rfl
    | leftEnd => rfl
    | cell p n =>
      have hne0 : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val ≠ 0 := by omega
      have hne1 : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceDIte]
      have hsub : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val - 2 =
          (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val := by omega
      congr 1
      · apply eUnivΓ.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        dsimp only []; rw [hsub]; exact mul_right_add_div nUnivΓ_pos (eUnivΓ n).isLt
      · apply eUnivΓ.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        dsimp only []; rw [hsub]; exact mul_right_add_mod (eUnivΓ n).isLt
  right_inv k := by
    have hΓ := nUnivΓ_pos
    apply Fin.ext
    dsimp only []
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : k.val = 1
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte, Equiv.apply_symm_apply]
        have hdm := Nat.div_add_mod (k.val - 2) nUnivΓ
        rw [Nat.mul_comm ((k.val - 2) / nUnivΓ) nUnivΓ]; omega

/-- `foldedSymEquiv .blank` has index `0`. -/
theorem foldedSymEquiv_blank_val : (foldedSymEquiv .blank).val = 0 := by rfl

private noncomputable def foldedSymPos (s : ℕ) : ℕ := if s < 2 then defΓCode else (s - 2) / nUnivΓ

private noncomputable def foldedSymNeg (s : ℕ) : ℕ := if s < 2 then defΓCode else (s - 2) % nUnivΓ

private theorem foldedSymPos_eq (s : FoldedSym UnivΓ) :
    foldedSymPos (foldedSymEquiv s).val = (eUnivΓ s.pos).val := by
  cases s with
  | blank => rfl
  | leftEnd => rfl
  | cell p n =>
    rw [FoldedSym.pos_cell]
    dsimp only [foldedSymPos, foldedSymEquiv, Equiv.coe_fn_mk]
    have hge : ¬ 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val < 2 := by omega
    simp only [hge, ↓reduceIte]
    rw [show 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val - 2 =
      (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val by omega]
    exact mul_right_add_div nUnivΓ_pos (eUnivΓ n).isLt

private theorem foldedSymNeg_eq (s : FoldedSym UnivΓ) :
    foldedSymNeg (foldedSymEquiv s).val = (eUnivΓ s.neg).val := by
  cases s with
  | blank => rfl
  | leftEnd => rfl
  | cell p n =>
    rw [FoldedSym.neg_cell]
    dsimp only [foldedSymNeg, foldedSymEquiv, Equiv.coe_fn_mk]
    have hge : ¬ 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val < 2 := by omega
    simp only [hge, ↓reduceIte]
    rw [show 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val - 2 =
      (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val by omega]
    exact mul_right_add_mod (eUnivΓ n).isLt

/-- Number of control states of `foldedTM M₀' w` for `w.length = L`. -/
noncomputable def nFoldQ (L : ℕ) : ℕ := 2 + L + 6 * nUnivΛ

/-- `2 < nFoldQ L`. -/
theorem two_lt_nFoldQ (L : ℕ) : 2 < nFoldQ L := by
  have := nUnivΛ_pos; dsimp only [nFoldQ]; omega

/-- `nFoldQ` is primitive recursive. -/
theorem primrec_nFoldQ : Primrec nFoldQ :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) Primrec.id)
    (Primrec.const (6 * nUnivΛ))

/-- Canonical bijection `FoldedState UnivΛ L ≃ Fin (nFoldQ L)`. -/
noncomputable def foldedStateEquiv (L : ℕ) : FoldedState UnivΛ L ≃ Fin (nFoldQ L) where
  toFun
    | .start => ⟨0, by have := two_lt_nFoldQ L; omega⟩
    | .rewind => ⟨1, by have := two_lt_nFoldQ L; omega⟩
    | .writeInput i => ⟨2 + i.val, by have := i.isLt; dsimp only [nFoldQ]; omega⟩
    | .sim b q =>
      ⟨2 + L + (if b then nUnivΛ else 0) + (eUnivΛ q).val, by
        have := (eUnivΛ q).isLt; dsimp only [nFoldQ]; split_ifs <;> omega⟩
    | .returnLeft b q =>
      ⟨2 + L + 2 * nUnivΛ + (if b then nUnivΛ else 0) + (eUnivΛ q).val, by
        have := (eUnivΛ q).isLt; dsimp only [nFoldQ]; split_ifs <;> omega⟩
    | .stepLeft b q =>
      ⟨2 + L + 4 * nUnivΛ + (if b then nUnivΛ else 0) + (eUnivΛ q).val, by
        have := (eUnivΛ q).isLt; dsimp only [nFoldQ]; split_ifs <;> omega⟩
  invFun k :=
    if h0 : k.val = 0 then .start
    else if h1 : k.val = 1 then .rewind
    else if h : k.val < 2 + L then .writeInput ⟨k.val - 2, by omega⟩
    else if k.val < 2 + L + 2 * nUnivΛ then
      let r := k.val - (2 + L)
      .sim (decide (nUnivΛ ≤ r)) (eUnivΛ.symm ⟨r % nUnivΛ, Nat.mod_lt _ nUnivΛ_pos⟩)
    else if k.val < 2 + L + 4 * nUnivΛ then
      let r := k.val - (2 + L + 2 * nUnivΛ)
      .returnLeft (decide (nUnivΛ ≤ r)) (eUnivΛ.symm ⟨r % nUnivΛ, Nat.mod_lt _ nUnivΛ_pos⟩)
    else
      let r := k.val - (2 + L + 4 * nUnivΛ)
      .stepLeft (decide (nUnivΛ ≤ r)) (eUnivΛ.symm ⟨r % nUnivΛ, Nat.mod_lt _ nUnivΛ_pos⟩)
  left_inv q := by
    have hΛ := nUnivΛ_pos
    cases q with
    | start => rfl
    | rewind => rfl
    | writeInput i =>
      have hi := i.isLt
      simp only [show 2 + i.val ≠ 0 by omega, show 2 + i.val ≠ 1 by omega,
        show 2 + i.val < 2 + L by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    | sim b st =>
      have hst := (eUnivΛ st).isLt
      cases b <;> dsimp only [] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [show 2 + L + 0 + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + 0 + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + 0 + (eUnivΛ st).val < 2 + L by omega,
          show 2 + L + 0 + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega, ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + 0 + (eUnivΛ st).val - (2 + L) = (eUnivΛ st).val := by omega
        simp only [hsub, show ¬ nUnivΛ ≤ (eUnivΛ st).val by omega, decide_false,
          Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
      · simp only [show 2 + L + nUnivΛ + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + nUnivΛ + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + nUnivΛ + (eUnivΛ st).val < 2 + L by omega,
          show 2 + L + nUnivΛ + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega,
          ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + nUnivΛ + (eUnivΛ st).val - (2 + L) = nUnivΛ + (eUnivΛ st).val := by
          omega
        simp only [hsub, show nUnivΛ ≤ nUnivΛ + (eUnivΛ st).val by omega, decide_true,
          Nat.add_mod_left, Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
    | returnLeft b st =>
      have hst := (eUnivΛ st).isLt
      cases b <;> dsimp only [] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [show 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L by omega,
          show ¬ 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega,
          show 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L + 4 * nUnivΛ by omega,
          ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + 2 * nUnivΛ + 0 + (eUnivΛ st).val - (2 + L + 2 * nUnivΛ) =
            (eUnivΛ st).val := by omega
        simp only [hsub, show ¬ nUnivΛ ≤ (eUnivΛ st).val by omega, decide_false,
          Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
      · simp only [show 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L by omega,
          show ¬ 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega,
          show 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L + 4 * nUnivΛ by omega,
          ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + 2 * nUnivΛ + nUnivΛ + (eUnivΛ st).val - (2 + L + 2 * nUnivΛ) =
            nUnivΛ + (eUnivΛ st).val := by omega
        simp only [hsub, show nUnivΛ ≤ nUnivΛ + (eUnivΛ st).val by omega, decide_true,
          Nat.add_mod_left, Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
    | stepLeft b st =>
      have hst := (eUnivΛ st).isLt
      cases b <;> dsimp only [] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [show 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L by omega,
          show ¬ 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega,
          show ¬ 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val < 2 + L + 4 * nUnivΛ by omega,
          ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + 4 * nUnivΛ + 0 + (eUnivΛ st).val - (2 + L + 4 * nUnivΛ) =
            (eUnivΛ st).val := by omega
        simp only [hsub, show ¬ nUnivΛ ≤ (eUnivΛ st).val by omega, decide_false,
          Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
      · simp only [show 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val ≠ 0 by omega,
          show 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val ≠ 1 by omega,
          show ¬ 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L by omega,
          show ¬ 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L + 2 * nUnivΛ by omega,
          show ¬ 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val < 2 + L + 4 * nUnivΛ by omega,
          ↓reduceIte, ↓reduceDIte]
        have hsub : 2 + L + 4 * nUnivΛ + nUnivΛ + (eUnivΛ st).val - (2 + L + 4 * nUnivΛ) =
            nUnivΛ + (eUnivΛ st).val := by omega
        simp only [hsub, show nUnivΛ ≤ nUnivΛ + (eUnivΛ st).val by omega, decide_true,
          Nat.add_mod_left, Nat.mod_eq_of_lt hst, Fin.eta, Equiv.symm_apply_apply]
  right_inv k := by
    have hk := k.isLt; dsimp only [nFoldQ] at hk
    apply Fin.ext
    dsimp only []
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : k.val = 1
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k.val < 2 + L
        · simp only [h2, ↓reduceDIte]; omega
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : k.val < 2 + L + 2 * nUnivΛ
          · simp only [h3, ↓reduceIte, Equiv.apply_symm_apply]
            by_cases hb : nUnivΛ ≤ k.val - (2 + L)
            · have hm : (k.val - (2 + L)) % nUnivΛ = k.val - (2 + L) - nUnivΛ := by
                rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)]
              simp only [hb, decide_true, ↓reduceIte, hm]; omega
            · have hm : (k.val - (2 + L)) % nUnivΛ = k.val - (2 + L) := Nat.mod_eq_of_lt (by omega)
              simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, hm]; omega
          · simp only [h3, ↓reduceIte]
            by_cases h4 : k.val < 2 + L + 4 * nUnivΛ
            · simp only [h4, ↓reduceIte, Equiv.apply_symm_apply]
              by_cases hb : nUnivΛ ≤ k.val - (2 + L + 2 * nUnivΛ)
              · have hm : (k.val - (2 + L + 2 * nUnivΛ)) % nUnivΛ =
                    k.val - (2 + L + 2 * nUnivΛ) - nUnivΛ := by
                  rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)]
                simp only [hb, decide_true, ↓reduceIte, hm]; omega
              · have hm : (k.val - (2 + L + 2 * nUnivΛ)) % nUnivΛ =
                    k.val - (2 + L + 2 * nUnivΛ) := Nat.mod_eq_of_lt (by omega)
                simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, hm]; omega
            · simp only [h4, ↓reduceIte, Equiv.apply_symm_apply]
              by_cases hb : nUnivΛ ≤ k.val - (2 + L + 4 * nUnivΛ)
              · have hm : (k.val - (2 + L + 4 * nUnivΛ)) % nUnivΛ =
                    k.val - (2 + L + 4 * nUnivΛ) - nUnivΛ := by
                  rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)]
                simp only [hb, decide_true, ↓reduceIte, hm]; omega
              · have hm : (k.val - (2 + L + 4 * nUnivΛ)) % nUnivΛ =
                    k.val - (2 + L + 4 * nUnivΛ) := Nat.mod_eq_of_lt (by omega)
                simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, hm]; omega

/-- `foldedStateEquiv L .start` has index `0`. -/
theorem foldedStateEquiv_start_val (L : ℕ) : (foldedStateEquiv L .start).val = 0 := by rfl

/-! ### Constant `M₀'` Table and Primitive-Recursive `foldedDeltaCode` -/

private noncomputable def m0Tbl : List ℕ :=
  (List.range (nUnivΛ * nUnivΓ)).map fun idx ↦
    if h : idx < nUnivΛ * nUnivΓ then
      let q : UnivΛ := eUnivΛ.symm ⟨idx / nUnivΓ,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩
      let a : UnivΓ := eUnivΓ.symm ⟨idx % nUnivΓ, Nat.mod_lt _ nUnivΓ_pos⟩
      match Turing.TM0.Universal.M₀' q a with
      | none => 0
      | some (q', .move .left) => 1 + (eUnivΛ q').val
      | some (q', .move .right) => 1 + nUnivΛ + (eUnivΛ q').val
      | some (q', .write b) => 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ b).val
    else 0

private theorem m0Tbl_lookup (q : UnivΛ) (a : UnivΓ) :
    m0Tbl.getD ((eUnivΛ q).val * nUnivΓ + (eUnivΓ a).val) 0 =
      match Turing.TM0.Universal.M₀' q a with
      | none => 0
      | some (q', .move .left) => 1 + (eUnivΛ q').val
      | some (q', .move .right) => 1 + nUnivΛ + (eUnivΛ q').val
      | some (q', .write b) => 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ b).val := by
  have hlt : (eUnivΛ q).val * nUnivΓ + (eUnivΓ a).val < nUnivΛ * nUnivΓ := by
    have hq : (eUnivΛ q).val + 1 ≤ nUnivΛ := (eUnivΛ q).isLt
    have ha := (eUnivΓ a).isLt
    have hm := Nat.mul_le_mul_right nUnivΓ hq
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [m0Tbl, getD_map_range _ hlt]
  simp only [hlt, ↓reduceDIte]
  have hq : eUnivΛ.symm ⟨((eUnivΛ q).val * nUnivΓ + (eUnivΓ a).val) / nUnivΓ,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm _ _))⟩ = q := by
    apply eUnivΛ.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    exact mul_right_add_div nUnivΓ_pos (eUnivΓ a).isLt
  have ha : eUnivΓ.symm ⟨((eUnivΛ q).val * nUnivΓ + (eUnivΓ a).val) % nUnivΓ,
      Nat.mod_lt _ nUnivΓ_pos⟩ = a := by
    apply eUnivΓ.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    exact mul_right_add_mod (eUnivΓ a).isLt
  rw [hq, ha]

/-- Pack `(q', γ', dirBit)` (`dirBit = 0` for `.left`, `1` for `.right`) into a positive `ℕ`. -/
noncomputable def packDelta (q' γ' dirBit : ℕ) : ℕ :=
  1 + dirBit + 2 * (γ' + nFoldSym * q')

/-- `packDelta` is strictly positive. -/
theorem packDelta_pos (q' γ' dirBit : ℕ) : 0 < packDelta q' γ' dirBit := by
  dsimp only [packDelta]; omega

/-- Direction bit projection of `packDelta`. -/
theorem packDelta_dir (q' γ' dirBit : ℕ) (hd : dirBit < 2) :
    (packDelta q' γ' dirBit - 1) % 2 = dirBit := by
  dsimp only [packDelta]; omega

/-- Written-symbol projection of `packDelta`. -/
theorem packDelta_sym (q' γ' dirBit : ℕ) (hd : dirBit < 2) (hγ : γ' < nFoldSym) :
    ((packDelta q' γ' dirBit - 1) / 2) % nFoldSym = γ' := by
  dsimp only [packDelta]
  rw [show 1 + dirBit + 2 * (γ' + nFoldSym * q') - 1 = dirBit + 2 * (γ' + nFoldSym * q') by omega,
    show (dirBit + 2 * (γ' + nFoldSym * q')) / 2 = γ' + nFoldSym * q' by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hγ]

/-- Next-state projection of `packDelta`. -/
theorem packDelta_state (q' γ' dirBit : ℕ) (hd : dirBit < 2) (hγ : γ' < nFoldSym) :
    ((packDelta q' γ' dirBit - 1) / 2) / nFoldSym = q' := by
  dsimp only [packDelta]
  have hpos : 0 < nFoldSym := by have := two_lt_nFoldSym; omega
  rw [show 1 + dirBit + 2 * (γ' + nFoldSym * q') - 1 = dirBit + 2 * (γ' + nFoldSym * q') by omega,
    show (dirBit + 2 * (γ' + nFoldSym * q')) / 2 = γ' + nFoldSym * q' by omega,
    Nat.add_comm γ' (nFoldSym * q'), Nat.mul_comm nFoldSym q']
  exact mul_right_add_div hpos hγ

/-- Primitive-recursive transition code of `(foldedTM M₀' w).delta` for `wn = w.map eUnivΓ`. -/
noncomputable def foldedDeltaCode (wn : List ℕ) (q s : ℕ) : ℕ :=
  let L := wn.length
  if q = 0 then
    if 0 < L then packDelta 2 1 1 else packDelta (2 + L + defΛCode) 1 1
  else if q = 1 then
    if s = 1 then packDelta (2 + L + defΛCode) 1 1 else packDelta 1 s 0
  else if q < 2 + L then
    let sym := 2 + wn.getD (q - 2) 0 * nUnivΓ + defΓCode
    if (q - 2) + 1 < L then packDelta (q + 1) sym 1 else packDelta 1 sym 0
  else if q < 2 + L + 2 * nUnivΛ then
    let k := q - (2 + L)
    let side := nUnivΛ ≤ k
    let q0 := k % nUnivΛ
    let a := if side then foldedSymNeg s else foldedSymPos s
    let c := m0Tbl.getD (q0 * nUnivΓ + a) 0
    if c = 0 then 0
    else if c < 1 + nUnivΛ then
      let q' := c - 1
      if side then packDelta (2 + L + nUnivΛ + q') s 1
      else packDelta (2 + L + 4 * nUnivΛ + q') s 0
    else if c < 1 + 2 * nUnivΛ then
      let q' := c - (1 + nUnivΛ)
      if side then packDelta (2 + L + 5 * nUnivΛ + q') s 0
      else packDelta (2 + L + q') s 1
    else
      let m := c - (1 + 2 * nUnivΛ)
      let q' := m / nUnivΓ
      let b := m % nUnivΓ
      let wSym :=
        if side then 2 + foldedSymPos s * nUnivΓ + b
        else 2 + b * nUnivΓ + foldedSymNeg s
      packDelta (2 + L + 2 * nUnivΛ + (if side then nUnivΛ else 0) + q') wSym 1
  else if q < 2 + L + 4 * nUnivΛ then
    let k := q - (2 + L + 2 * nUnivΛ)
    packDelta (2 + L + k) s 0
  else
    let k := q - (2 + L + 4 * nUnivΛ)
    if s = 1 then
      packDelta (2 + L + (if nUnivΛ ≤ k then 0 else nUnivΛ) + k % nUnivΛ) 1 1
    else
      packDelta (2 + L + 2 * nUnivΛ + k) s 1

private theorem primrec_foldedSymPos : Primrec foldedSymPos :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const defΓCode)
    (Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
      (Primrec.const nUnivΓ))

private theorem primrec_foldedSymNeg : Primrec foldedSymNeg :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const defΓCode)
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
      (Primrec.const nUnivΓ))

private theorem primrec_packDelta {α : Type*} [Primcodable α] {q' γ' d : α → ℕ}
    (hq : Primrec q') (hγ : Primrec γ') (hd : Primrec d) :
    Primrec fun x ↦ packDelta (q' x) (γ' x) (d x) :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hd)
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp hγ (Primrec.nat_mul.comp (Primrec.const nFoldSym) hq)))).of_eq
    fun _ ↦ rfl

/-- `foldedDeltaCode` is primitive recursive. -/
theorem primrec_foldedDeltaCode :
    Primrec fun y : List ℕ × ℕ × ℕ ↦ foldedDeltaCode y.1 y.2.1 y.2.2 := by
  let Y := List ℕ × ℕ × ℕ
  have hwn : Primrec fun y : Y ↦ y.1 := Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hL : Primrec fun y : Y ↦ y.1.length := Primrec.list_length.comp hwn
  have h2L : Primrec fun y : Y ↦ 2 + y.1.length := Primrec.nat_add.comp (Primrec.const 2) hL
  have h2L2 : Primrec fun y : Y ↦ 2 + y.1.length + 2 * nUnivΛ :=
    Primrec.nat_add.comp h2L (Primrec.const (2 * nUnivΛ))
  have h2L4 : Primrec fun y : Y ↦ 2 + y.1.length + 4 * nUnivΛ :=
    Primrec.nat_add.comp h2L (Primrec.const (4 * nUnivΛ))
  have hpos : Primrec fun y : Y ↦ foldedSymPos y.2.2 := primrec_foldedSymPos.comp hs
  have hneg : Primrec fun y : Y ↦ foldedSymNeg y.2.2 := primrec_foldedSymNeg.comp hs
  have hbr0 : Primrec fun y : Y ↦
      if 0 < y.1.length then packDelta 2 1 1 else packDelta (2 + y.1.length + defΛCode) 1 1 :=
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hL)
      (primrec_packDelta (Primrec.const 2) (Primrec.const 1) (Primrec.const 1))
      (primrec_packDelta (Primrec.nat_add.comp h2L (Primrec.const defΛCode))
        (Primrec.const 1) (Primrec.const 1))).of_eq fun _ ↦ rfl
  have hbr1 : Primrec fun y : Y ↦
      if y.2.2 = 1 then packDelta (2 + y.1.length + defΛCode) 1 1 else packDelta 1 y.2.2 0 :=
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1))
      (primrec_packDelta (Primrec.nat_add.comp h2L (Primrec.const defΛCode))
        (Primrec.const 1) (Primrec.const 1))
      (primrec_packDelta (Primrec.const 1) hs (Primrec.const 0))).of_eq fun _ ↦ rfl
  have hbrW : Primrec fun y : Y ↦
      let sym := 2 + y.1.getD (y.2.1 - 2) 0 * nUnivΓ + defΓCode
      if (y.2.1 - 2) + 1 < y.1.length then packDelta (y.2.1 + 1) sym 1 else packDelta 1 sym 0 := by
    have hq2 : Primrec fun y : Y ↦ y.2.1 - 2 := Primrec.nat_sub.comp hq (Primrec.const 2)
    have hsym : Primrec fun y : Y ↦ 2 + y.1.getD (y.2.1 - 2) 0 * nUnivΓ + defΓCode :=
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 2)
          (Primrec.nat_mul.comp ((Primrec.list_getD 0).comp hwn hq2) (Primrec.const nUnivΓ)))
        (Primrec.const defΓCode)).of_eq fun _ ↦ rfl
    exact (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hq2) hL)
      (primrec_packDelta (Primrec.succ.comp hq) hsym (Primrec.const 1))
      (primrec_packDelta (Primrec.const 1) hsym (Primrec.const 0))).of_eq fun _ ↦ rfl
  have hbrS : Primrec fun y : Y ↦
      let k := y.2.1 - (2 + y.1.length)
      let side := nUnivΛ ≤ k
      let q0 := k % nUnivΛ
      let a := if side then foldedSymNeg y.2.2 else foldedSymPos y.2.2
      let c := m0Tbl.getD (q0 * nUnivΓ + a) 0
      if c = 0 then 0
      else if c < 1 + nUnivΛ then
        let q' := c - 1
        if side then packDelta (2 + y.1.length + nUnivΛ + q') y.2.2 1
        else packDelta (2 + y.1.length + 4 * nUnivΛ + q') y.2.2 0
      else if c < 1 + 2 * nUnivΛ then
        let q' := c - (1 + nUnivΛ)
        if side then packDelta (2 + y.1.length + 5 * nUnivΛ + q') y.2.2 0
        else packDelta (2 + y.1.length + q') y.2.2 1
      else
        let m := c - (1 + 2 * nUnivΛ)
        let q' := m / nUnivΓ
        let b := m % nUnivΓ
        let wSym :=
          if side then 2 + foldedSymPos y.2.2 * nUnivΓ + b
          else 2 + b * nUnivΓ + foldedSymNeg y.2.2
        packDelta (2 + y.1.length + 2 * nUnivΛ + (if side then nUnivΛ else 0) + q') wSym 1 := by
    have hk : Primrec fun y : Y ↦ y.2.1 - (2 + y.1.length) := Primrec.nat_sub.comp hq h2L
    have hside : PrimrecPred fun y : Y ↦ nUnivΛ ≤ y.2.1 - (2 + y.1.length) :=
      Primrec.nat_le.comp (Primrec.const nUnivΛ) hk
    have hq0 : Primrec fun y : Y ↦ (y.2.1 - (2 + y.1.length)) % nUnivΛ :=
      Primrec.nat_mod.comp hk (Primrec.const nUnivΛ)
    have ha : Primrec fun y : Y ↦
        if nUnivΛ ≤ y.2.1 - (2 + y.1.length) then foldedSymNeg y.2.2 else foldedSymPos y.2.2 :=
      (Primrec.ite hside hneg hpos).of_eq fun _ ↦ rfl
    have hc : Primrec fun y : Y ↦
        m0Tbl.getD ((y.2.1 - (2 + y.1.length)) % nUnivΛ * nUnivΓ +
          if nUnivΛ ≤ y.2.1 - (2 + y.1.length) then foldedSymNeg y.2.2 else foldedSymPos y.2.2)
          0 :=
      ((Primrec.list_getD 0).comp (Primrec.const m0Tbl)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 (Primrec.const nUnivΓ)) ha)).of_eq
        fun _ ↦ rfl
    have hL1 :=
      (Primrec.ite hside
        (primrec_packDelta (Primrec.nat_add.comp (Primrec.nat_add.comp h2L (Primrec.const nUnivΛ))
          (Primrec.nat_sub.comp hc (Primrec.const 1))) hs (Primrec.const 1))
        (primrec_packDelta (Primrec.nat_add.comp h2L4
          (Primrec.nat_sub.comp hc (Primrec.const 1))) hs (Primrec.const 0))).of_eq fun _ ↦ rfl
    have hR1 :=
      (Primrec.ite hside
        (primrec_packDelta (Primrec.nat_add.comp
          (Primrec.nat_add.comp h2L (Primrec.const (5 * nUnivΛ)))
          (Primrec.nat_sub.comp hc (Primrec.const (1 + nUnivΛ)))) hs (Primrec.const 0))
        (primrec_packDelta (Primrec.nat_add.comp h2L
          (Primrec.nat_sub.comp hc (Primrec.const (1 + nUnivΛ)))) hs (Primrec.const 1))).of_eq
        fun _ ↦ rfl
    have hm := Primrec.nat_sub.comp hc (Primrec.const (1 + 2 * nUnivΛ))
    have hq' := Primrec.nat_div.comp hm (Primrec.const nUnivΓ)
    have hb := Primrec.nat_mod.comp hm (Primrec.const nUnivΓ)
    have hwSym :=
      (Primrec.ite hside
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 2)
            (Primrec.nat_mul.comp hpos (Primrec.const nUnivΓ))) hb)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 2)
            (Primrec.nat_mul.comp hb (Primrec.const nUnivΓ))) hneg)).of_eq fun _ ↦ rfl
    have hnq :=
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp h2L2
          (Primrec.ite hside (Primrec.const nUnivΛ) (Primrec.const 0))) hq').of_eq fun _ ↦ rfl
    have hW1 := primrec_packDelta hnq hwSym (Primrec.const 1)
    exact (Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.nat_lt.comp hc (Primrec.const (1 + nUnivΛ))) hL1
        (Primrec.ite (Primrec.nat_lt.comp hc (Primrec.const (1 + 2 * nUnivΛ))) hR1 hW1))).of_eq
      fun _ ↦ rfl
  have hbrRet : Primrec fun y : Y ↦
      packDelta (2 + y.1.length + (y.2.1 - (2 + y.1.length + 2 * nUnivΛ))) y.2.2 0 :=
    primrec_packDelta (Primrec.nat_add.comp h2L (Primrec.nat_sub.comp hq h2L2)) hs (Primrec.const 0)
  have hbrStep : Primrec fun y : Y ↦
      let k := y.2.1 - (2 + y.1.length + 4 * nUnivΛ)
      if y.2.2 = 1 then
        packDelta (2 + y.1.length + (if nUnivΛ ≤ k then 0 else nUnivΛ) + k % nUnivΛ) 1 1
      else packDelta (2 + y.1.length + 2 * nUnivΛ + k) y.2.2 1 := by
    have hk : Primrec fun y : Y ↦ y.2.1 - (2 + y.1.length + 4 * nUnivΛ) :=
      Primrec.nat_sub.comp hq h2L4
    have hside : PrimrecPred fun y : Y ↦ nUnivΛ ≤ y.2.1 - (2 + y.1.length + 4 * nUnivΛ) :=
      Primrec.nat_le.comp (Primrec.const nUnivΛ) hk
    exact (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1))
      (primrec_packDelta
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp h2L (Primrec.ite hside (Primrec.const 0) (Primrec.const nUnivΛ)))
          (Primrec.nat_mod.comp hk (Primrec.const nUnivΛ)))
        (Primrec.const 1) (Primrec.const 1))
      (primrec_packDelta (Primrec.nat_add.comp h2L2 hk) hs (Primrec.const 1))).of_eq fun _ ↦ rfl
  exact (Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) hbr0
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 1)) hbr1
      (Primrec.ite (Primrec.nat_lt.comp hq h2L) hbrW
        (Primrec.ite (Primrec.nat_lt.comp hq h2L2) hbrS
          (Primrec.ite (Primrec.nat_lt.comp hq h2L4) hbrRet hbrStep))))).of_eq fun _ ↦ rfl

/-- Exact specification of `foldedDeltaCode` against `(foldedTM M₀' w).delta`. -/
theorem foldedDeltaCode_spec (w : List UnivΓ)
    (q : FoldedState UnivΛ w.length) (s : FoldedSym UnivΓ) :
    foldedDeltaCode (w.map fun a ↦ (eUnivΓ a).val) (foldedStateEquiv w.length q).val
      (foldedSymEquiv s).val =
      match (foldedTM Turing.TM0.Universal.M₀' w).delta q s with
      | none => 0
      | some (q', γ', dir) =>
        packDelta (foldedStateEquiv w.length q').val (foldedSymEquiv γ').val
          (match dir with | .left => 0 | .right => 1) := by
  set wn := w.map fun a ↦ (eUnivΓ a).val
  have hlen : wn.length = w.length := List.length_map _
  have hΛ := nUnivΛ_pos
  have hΓ := nUnivΓ_pos
  cases q with
  | start =>
    rw [foldedTM_delta_start]
    dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk]
    rw [hlen]
    simp only [↓reduceIte]
    by_cases hw : 0 < w.length
    · simp only [hw, ↓reduceIte, ↓reduceDIte, foldedSymEquiv, Equiv.coe_fn_mk]
    · simp only [hw, ↓reduceIte, ↓reduceDIte, foldedSymEquiv, Equiv.coe_fn_mk,
        Bool.false_eq_true, Nat.add_zero, defΛCode]
  | rewind =>
    rw [foldedTM_delta_rewind]
    dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk]
    rw [hlen]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    cases s with
    | blank =>
      simp only [foldedSymEquiv, Equiv.coe_fn_mk, Nat.zero_ne_one, ↓reduceIte]
    | leftEnd =>
      simp only [foldedSymEquiv, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, Nat.add_zero,
        defΛCode]
    | cell p n =>
      have hne1 : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val ≠ 1 := by omega
      simp only [foldedSymEquiv, Equiv.coe_fn_mk, hne1, ↓reduceIte]
  | writeInput i =>
    have hi := i.isLt
    rw [foldedTM_delta_writeInput]
    dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk]
    rw [hlen]
    simp only [show 2 + i.val ≠ 0 by omega, show 2 + i.val ≠ 1 by omega,
      show 2 + i.val < 2 + w.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hget : wn.getD i.val 0 = (eUnivΓ (w.get i)).val := by
      have hlt : i.val < wn.length := by rw [hlen]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      dsimp only [wn]; rw [List.getElem_map, List.get_eq_getElem]
    rw [hget]
    by_cases h1 : i.val + 1 < w.length
    · simp only [h1, ↓reduceIte, ↓reduceDIte, foldedSymEquiv, Equiv.coe_fn_mk, defΓCode]
      rw [Nat.add_assoc]
    · simp only [h1, ↓reduceIte, ↓reduceDIte, foldedSymEquiv, Equiv.coe_fn_mk, defΓCode]
  | returnLeft b q' =>
    have hq' := (eUnivΛ q').isLt
    rw [foldedTM_delta_returnLeft]
    cases b <;> dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk] <;>
      rw [hlen] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [show 2 + w.length + 2 * nUnivΛ + 0 + (eUnivΛ q').val ≠ 0 by omega,
        show 2 + w.length + 2 * nUnivΛ + 0 + (eUnivΛ q').val ≠ 1 by omega,
        show ¬ 2 + w.length + 2 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length by omega,
        show ¬ 2 + w.length + 2 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length + 2 * nUnivΛ by omega,
        show 2 + w.length + 2 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length + 4 * nUnivΛ by omega,
        ↓reduceIte]
      congr 1; omega
    · simp only [show 2 + w.length + 2 * nUnivΛ + nUnivΛ + (eUnivΛ q').val ≠ 0 by omega,
        show 2 + w.length + 2 * nUnivΛ + nUnivΛ + (eUnivΛ q').val ≠ 1 by omega,
        show ¬ 2 + w.length + 2 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length by omega,
        show ¬ 2 + w.length + 2 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length + 2 * nUnivΛ by
          omega,
        show 2 + w.length + 2 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length + 4 * nUnivΛ by
          omega, ↓reduceIte]
      congr 1; omega
  | stepLeft b q' =>
    have hq' := (eUnivΛ q').isLt
    rw [foldedTM_delta_stepLeft]
    cases b <;> dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk] <;>
      rw [hlen] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [show 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val ≠ 0 by omega,
        show 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val ≠ 1 by omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length by omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length + 2 * nUnivΛ by omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val < 2 + w.length + 4 * nUnivΛ by omega,
        ↓reduceIte]
      have hsub : 2 + w.length + 4 * nUnivΛ + 0 + (eUnivΛ q').val -
          (2 + w.length + 4 * nUnivΛ) = (eUnivΛ q').val := by omega
      simp only [hsub]
      cases s with
      | leftEnd =>
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, ↓reduceIte,
          show ¬ nUnivΛ ≤ (eUnivΛ q').val by omega, Nat.mod_eq_of_lt hq', Bool.not_false]
      | blank =>
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, Nat.zero_ne_one, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
      | cell p n =>
        have hne1 : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val ≠ 1 := by omega
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, hne1, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
    · simp only [show 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val ≠ 0 by omega,
        show 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val ≠ 1 by omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length by omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length + 2 * nUnivΛ by
          omega,
        show ¬ 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val < 2 + w.length + 4 * nUnivΛ by
          omega, ↓reduceIte]
      have hsub : 2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val -
          (2 + w.length + 4 * nUnivΛ) = nUnivΛ + (eUnivΛ q').val := by omega
      simp only [hsub]
      cases s with
      | leftEnd =>
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, ↓reduceIte,
          show nUnivΛ ≤ nUnivΛ + (eUnivΛ q').val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hq', Bool.not_true, Bool.false_eq_true]
      | blank =>
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, Nat.zero_ne_one, ↓reduceIte]
        congr 1; omega
      | cell p n =>
        have hne1 : 2 + (eUnivΓ p).val * nUnivΓ + (eUnivΓ n).val ≠ 1 := by omega
        simp only [foldedSymEquiv, Equiv.coe_fn_mk, hne1, ↓reduceIte]
        congr 1; omega
  | sim b q0 =>
    have hq0 := (eUnivΛ q0).isLt
    rw [foldedTM_delta_sim]
    dsimp only [foldedDeltaCode, foldedStateEquiv, Equiv.coe_fn_mk]
    rw [hlen]
    have hpre :
        2 + w.length + (if b then nUnivΛ else 0) + (eUnivΛ q0).val ≠ 0 ∧
        2 + w.length + (if b then nUnivΛ else 0) + (eUnivΛ q0).val ≠ 1 ∧
        ¬ 2 + w.length + (if b then nUnivΛ else 0) + (eUnivΛ q0).val < 2 + w.length ∧
        2 + w.length + (if b then nUnivΛ else 0) + (eUnivΛ q0).val < 2 + w.length + 2 * nUnivΛ := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    simp only [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2, ↓reduceIte]
    have hsub : 2 + w.length + (if b then nUnivΛ else 0) + (eUnivΛ q0).val - (2 + w.length) =
        (if b then nUnivΛ else 0) + (eUnivΛ q0).val := by omega
    simp only [hsub]
    have hside_iff : (nUnivΛ ≤ (if b then nUnivΛ else 0) + (eUnivΛ q0).val) ↔ b = true := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, iff_false, iff_true] <;>
        omega
    have hq0_mod : ((if b then nUnivΛ else 0) + (eUnivΛ q0).val) % nUnivΛ = (eUnivΛ q0).val := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_mod_left,
        Nat.mod_eq_of_lt hq0]
    have ha_eq : (if nUnivΛ ≤ (if b then nUnivΛ else 0) + (eUnivΛ q0).val then
          foldedSymNeg (foldedSymEquiv s).val else foldedSymPos (foldedSymEquiv s).val) =
        (eUnivΓ (if b then s.neg else s.pos)).val := by
      simp only [hside_iff]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, foldedSymPos_eq, foldedSymNeg_eq]
    simp only [hq0_mod, ha_eq, m0Tbl_lookup]
    cases hM : Turing.TM0.Universal.M₀' q0 (if b then s.neg else s.pos) with
    | none => simp only [↓reduceIte]
    | some act =>
      rcases act with ⟨q', stmt⟩
      have hq' := (eUnivΛ q').isLt
      cases stmt with
      | move dir =>
        cases dir with
        | left =>
          simp only [show 1 + (eUnivΛ q').val ≠ 0 by omega,
            show 1 + (eUnivΛ q').val < 1 + nUnivΛ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          simp only [hside_iff]
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        | right =>
          simp only [show 1 + nUnivΛ + (eUnivΛ q').val ≠ 0 by omega,
            show ¬ 1 + nUnivΛ + (eUnivΛ q').val < 1 + nUnivΛ by omega,
            show 1 + nUnivΛ + (eUnivΛ q').val < 1 + 2 * nUnivΛ by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
          simp only [hside_iff]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · simp only [↓reduceIte]
            rw [show 2 + w.length + 5 * nUnivΛ + (eUnivΛ q').val =
                2 + w.length + 4 * nUnivΛ + nUnivΛ + (eUnivΛ q').val by omega]
      | write symW =>
        have hsw := (eUnivΓ symW).isLt
        simp only [show 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ symW).val ≠ 0 by omega,
          show ¬ 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ symW).val < 1 + nUnivΛ by
            omega,
          show ¬ 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ symW).val < 1 + 2 * nUnivΛ by
            omega, ↓reduceIte]
        have hm : 1 + 2 * nUnivΛ + (eUnivΛ q').val * nUnivΓ + (eUnivΓ symW).val -
            (1 + 2 * nUnivΛ) = (eUnivΛ q').val * nUnivΓ + (eUnivΓ symW).val := by omega
        rw [hm, mul_right_add_div hΓ hsw, mul_right_add_mod hsw, foldedSymPos_eq, foldedSymNeg_eq]
        simp only [hside_iff]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, foldedSymEquiv, Equiv.coe_fn_mk,
          Nat.add_zero]

/-- Bounds on decoded next-state and written-symbol fields of `foldedDeltaCode`. -/
theorem foldedDeltaCode_bounds (w : List UnivΓ) {q s : ℕ}
    (hq : q < nFoldQ w.length) (hs : s < nFoldSym) :
    let d := foldedDeltaCode (w.map fun a ↦ (eUnivΓ a).val) q s
    d = 0 ∨ (((d - 1) / 2) / nFoldSym < nFoldQ w.length ∧ ((d - 1) / 2) % nFoldSym < nFoldSym) := by
  intro d
  let q0 : FoldedState UnivΛ w.length := (foldedStateEquiv w.length).symm ⟨q, hq⟩
  let s0 : FoldedSym UnivΓ := foldedSymEquiv.symm ⟨s, hs⟩
  have hspec := foldedDeltaCode_spec w q0 s0
  simp only [q0, s0, Equiv.apply_symm_apply] at hspec
  change d = _ at hspec
  cases hdel : (foldedTM Turing.TM0.Universal.M₀' w).delta q0 s0 with
  | none => left; rw [hspec, hdel]
  | some res =>
    rcases res with ⟨q', γ', dir⟩
    right; rw [hspec, hdel]
    have hdl : (match dir with | .left => 0 | .right => 1) < 2 := by
      cases dir <;> dsimp only [] <;> omega
    rw [packDelta_state _ _ _ hdl (foldedSymEquiv γ').isLt,
      packDelta_sym _ _ _ hdl (foldedSymEquiv γ').isLt]
    exact ⟨(foldedStateEquiv w.length q').isLt, (foldedSymEquiv γ').isLt⟩

end

end Papers.arxiv_2504_07339
