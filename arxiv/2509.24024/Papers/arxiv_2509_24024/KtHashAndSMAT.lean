module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The `K_t[#]` Fragment in Masked NoPE-AHAT and SMAT (Theorem 4b & Proposition 3)

This module proves:

- **Theorem 4, Part 2 (`main.tex:660`)**: `ktHash_subset_maskedNoPE_AHAT` — every language over a
  finite alphabet definable in `K_t[#]` (`KtHashDefinable`) is recognized by a strict-future-masked
  NoPE-AHAT (`InMaskedNoPE_AHAT`), using only strict-future-masked bilinear attention layers and
  zero position embeddings (`noPE`).
- **Proposition 3 (`main.tex:738-740`)**: `ktHash_subset_smat` — every `K_t[#]`-definable language
  over a finite alphabet is recognized by a softmax attention transformer (`InSMAT`).

Both theorems are proved via a single unified strict-future-masked structural compiler
(`compile_ktHash`) parameterized by `useSMAT : Bool`: uniform layers compute `isZero`, `invI`, and
scaled left counts `cnt(φ, i) / i` identically under `aha` and `softmax`, while comparisons
`t₁ ≤ t₂` separate `i = 0`, `i = 1`, and `i ≥ 2` and apply an exact piecewise-linear clamp
`ReLU(2w - 1/2) - ReLU(2w - 3/2)`.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### Helper lemmas for `softmax`, `aha`, and `K_t[#]` at position `0` -/

private noncomputable def ktBoolReal (p : Prop) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) 1 0

private theorem ktBoolReal_pos {p : Prop} (h : p) : ktBoolReal p = 1 := by
  simp [ktBoolReal, h]

private theorem ktBoolReal_neg {p : Prop} (h : ¬ p) : ktBoolReal p = 0 := by
  simp [ktBoolReal, h]

private theorem ktBoolReal_eq_ite (p : Prop) [Decidable p] :
    ktBoolReal p = if p then 1 else 0 := by
  by_cases h : p <;> simp [ktBoolReal, h]

private theorem softmax_const_eq {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin n) :
    softmax (fun _ : Fin n => c) j = 1 / (n : ℝ) := by
  simp only [softmax_eq_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp : Real.exp c ≠ 0 := ne_of_gt (Real.exp_pos c)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hexp, hnR]

private theorem ktHash_term_eval_zero {α : Type*} :
    ∀ (t : CountingTerm α), t.IsKtHash → ∀ (w : List α),
      t.eval w ⟨0, Nat.succ_pos _⟩ = t.eval ([] : List α) ⟨0, Nat.succ_pos _⟩
  | .const _, _, _ => rfl
  | .leftCount φ, _, w => by
    classical
    simp only [CountingTerm.eval]
    have h1 : (Finset.univ.filter fun j : Fin (w.length + 1) =>
        j < ⟨0, Nat.succ_pos _⟩ ∧ φ.eval w j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hlt; exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
    have h2 : (Finset.univ.filter fun j : Fin (([] : List α).length + 1) =>
        j < ⟨0, Nat.succ_pos _⟩ ∧ φ.eval [] j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hlt; exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
    rw [h1, h2]; simp
  | .rightCount _, h, _ => False.elim h
  | .add t₁ t₂, ⟨h1, h2⟩, w => by
    change t₁.eval w ⟨0, Nat.succ_pos _⟩ + t₂.eval w ⟨0, Nat.succ_pos _⟩ =
      t₁.eval [] ⟨0, Nat.succ_pos _⟩ + t₂.eval [] ⟨0, Nat.succ_pos _⟩
    rw [ktHash_term_eval_zero t₁ h1 w, ktHash_term_eval_zero t₂ h2 w]
  | .sub t₁ t₂, ⟨h1, h2⟩, w => by
    change t₁.eval w ⟨0, Nat.succ_pos _⟩ - t₂.eval w ⟨0, Nat.succ_pos _⟩ =
      t₁.eval [] ⟨0, Nat.succ_pos _⟩ - t₂.eval [] ⟨0, Nat.succ_pos _⟩
    rw [ktHash_term_eval_zero t₁ h1 w, ktHash_term_eval_zero t₂ h2 w]

private noncomputable def ktWt (useSMAT : Bool) : WeightNormalizer :=
  fun {n} => if useSMAT then softmax (n := n) else aha (n := n)

private theorem ktWt_const (useSMAT : Bool) {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin n) :
    ktWt useSMAT (fun _ : Fin n => c) j = 1 / (n : ℝ) := by
  cases useSMAT
  · simp [ktWt, aha_const]
  · simp [ktWt, softmax_const_eq hn]

/-! ### Base environment (`d₀ := 2 + Fintype.card α`) for `K_t[#]` compilation -/

private noncomputable def ktEm {α : Type*} [Fintype α] :
    Option α → Fin (2 + Fintype.card α) → ℝ :=
  let e := Fintype.equivFin α
  fun tok c =>
    if c.val = 0 then 1
    else if 2 ≤ c.val then
      match tok with
      | none => 0
      | some a => if (e a).val = c.val - 2 then 1 else 0
    else 0

private noncomputable def ktPE (α : Type*) [Fintype α] (useSMAT : Bool) :
    PositionEmbedding (2 + Fintype.card α) :=
  if useSMAT then
    fun i N c =>
      if c.val = 1 ∧ i = 0 then 4 * (N : ℝ) * Real.log (4 * (N : ℝ)) else 0
  else noPE (2 + Fintype.card α)

private noncomputable def ktInputSeq {α : Type*} [Fintype α]
    (useSMAT : Bool) (w : List α) : Fin (w.length + 1) → Fin (2 + Fintype.card α) → ℝ :=
  fun i c =>
    let tok : Option α := if h : i.val < w.length then some (w[i.val]'h) else none
    ktEm tok c + ktPE α useSMAT i.val (w.length + 1) c

private theorem ktInputSeq_c0 {α : Type*} [Fintype α] (useSMAT : Bool)
    (w : List α) (i : Fin (w.length + 1)) :
    ktInputSeq useSMAT w i ⟨0, by omega⟩ = 1 := by
  cases useSMAT <;> simp [ktInputSeq, ktEm, ktPE, noPE_eq_zero]

private theorem ktInputSeq_c1 {α : Type*} [Fintype α] (useSMAT : Bool)
    (w : List α) (i : Fin (w.length + 1)) :
    ktInputSeq useSMAT w i ⟨1, by omega⟩ =
      if useSMAT = true ∧ i.val = 0 then
        4 * ((w.length + 1 : ℕ) : ℝ) * Real.log (4 * ((w.length + 1 : ℕ) : ℝ))
      else 0 := by
  cases useSMAT <;> simp [ktInputSeq, ktEm, ktPE, noPE_eq_zero]

private theorem ktInputSeq_letter {α : Type*} [Fintype α] (useSMAT : Bool)
    (w : List α) (i : Fin (w.length + 1)) (a : α) :
    let e := Fintype.equivFin α
    ktInputSeq useSMAT w i ⟨2 + (e a).val, by omega⟩ =
      ktBoolReal (∃ h : i.val < w.length, w[i.val]'h = a) := by
  intro e
  have h1 : ¬ 2 + (e a).val = 0 := by omega
  have h2 : ¬ 2 + (e a).val = 1 := by omega
  have h3 : 2 ≤ 2 + (e a).val := by omega
  have hpe : ktPE α useSMAT i.val (w.length + 1) ⟨2 + (e a).val, by omega⟩ = 0 := by
    cases useSMAT <;> simp [ktPE, noPE_eq_zero, h2]
  simp only [ktInputSeq, hpe, add_zero, ktEm, h1, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases hi : i.val < w.length
  · have hiff : (e (w[i.val]'hi)).val = (e a).val ↔ ∃ h : i.val < w.length, w[i.val]'h = a :=
      ⟨fun hv => ⟨hi, e.injective (Fin.ext hv)⟩, fun ⟨_, hw⟩ => by rw [hw]⟩
    by_cases hc : (e (w[i.val]'hi)).val = (e a).val
    · rw [ktBoolReal_pos (hiff.mp hc)]
      simp [e, hi, hc]
    · rw [ktBoolReal_neg (mt hiff.mpr hc)]
      simp [e, hi, hc]
  · rw [ktBoolReal_neg (fun ⟨h, _⟩ => hi h)]
    simp [hi]

/-! ### Strict-future-masked feature stack `KtStack` -/

/-- A strict-future-masked `LayerStack` preserving base coordinates (`baseIdx`) plus the 4
structural prefix indicators (`isZeroIdx`, `invIIdx`, `isOneIdx`, `isGe2Idx`). -/
private structure KtStack {α : Type*} [Fintype α] (useSMAT : Bool) (dim : ℕ) where
  hdim : 2 + Fintype.card α + 4 ≤ dim
  stack : LayerStack (2 + Fintype.card α) dim
  all_masked : stack.AllMode .futureMasked
  baseIdx : Fin (2 + Fintype.card α) → Fin dim
  isZeroIdx : Fin dim
  invIIdx : Fin dim
  isOneIdx : Fin dim
  isGe2Idx : Fin dim
  preserves_base : ∀ (w : List α) (i : Fin (w.length + 1)) (c : Fin (2 + Fintype.card α)),
    stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i (baseIdx c) =
      ktInputSeq useSMAT w i c
  preserves_isZero : ∀ (w : List α) (i : Fin (w.length + 1)),
    stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i isZeroIdx =
      if i.val = 0 then 1 else 0
  preserves_invI : ∀ (w : List α) (i : Fin (w.length + 1)),
    stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i invIIdx =
      if i.val = 0 then 0 else ((i.val : ℝ))⁻¹
  preserves_isOne : ∀ (w : List α) (i : Fin (w.length + 1)),
    stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i isOneIdx =
      if i.val = 1 then 1 else 0
  preserves_isGe2 : ∀ (w : List α) (i : Fin (w.length + 1)),
    stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i isGe2Idx =
      if 2 ≤ i.val then 1 else 0

private noncomputable def KtStack.out {α : Type*} [Fintype α]
    {useSMAT : Bool} {r : ℕ} (S : KtStack (α := α) useSMAT r) (w : List α)
    (i : Fin (w.length + 1)) : Fin r → ℝ :=
  S.stack.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i

private def KtStack.init {α : Type*} [Fintype α] (useSMAT : Bool) :
    KtStack (α := α) useSMAT (2 + Fintype.card α + 1 + 1 + 1 + 1) :=
  let d0 := 2 + Fintype.card α
  -- Layer 1: future-masked uniform average of `1` gives `hasPast`, so `isZero := 1 - avg(1)`.
  let lay1 : AttentionLayer d0 (d0 + 1) :=
    { A := PiecewiseLinear.zero d0 d0
      B := PiecewiseLinear.zero d0 d0
      C := (PiecewiseLinear.fst d0 d0).prod
        ((PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add
          (((PiecewiseLinear.proj ⟨0, by omega⟩).comp (PiecewiseLinear.snd d0 d0)).smul (-1))) }
  -- Layer 2: future-masked uniform average of `isZero` gives `invI`; compute `isOne` and `isGe2`.
  let d1 := d0 + 1
  let pInvI : PiecewiseLinear (d1 + d1) 1 :=
    (PiecewiseLinear.proj (Fin.natAdd d0 0)).comp (PiecewiseLinear.snd d1 d1)
  let pZero : PiecewiseLinear (d1 + d1) 1 :=
    (PiecewiseLinear.proj (Fin.natAdd d0 0)).comp (PiecewiseLinear.fst d1 d1)
  let pOne : PiecewiseLinear (d1 + d1) 1 :=
    ((pInvI.smul 2).add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ)))).reluAll
  let pGe2 : PiecewiseLinear (d1 + d1) 1 :=
    (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add ((pZero.add pOne).smul (-1))
  let lay2 : AttentionLayer d1 (d1 + 1 + 1 + 1) :=
    { A := PiecewiseLinear.zero d1 d1
      B := PiecewiseLinear.zero d1 d1
      C := (((PiecewiseLinear.fst d1 d1).prod pInvI).prod pOne).prod pGe2 }
  let st : LayerStack d0 (d1 + 1 + 1 + 1) :=
    ((LayerStack.nil d0).snoc lay1 .futureMasked).snoc lay2 .futureMasked
  have hL1 : ∀ (w : List α) (i : Fin (w.length + 1)),
      let y1 := lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w) i
      (∀ c : Fin d0, y1 (Fin.castAdd 1 c) = ktInputSeq useSMAT w i c) ∧
      y1 (Fin.natAdd d0 0) = if i.val = 0 then 1 else 0 := by
    intro w i
    refine ⟨fun c => by simp [lay1, AttentionLayer.eval_futureMasked], ?_⟩
    simp only [lay1, AttentionLayer.eval_futureMasked, eval_prod, appendVec_natAdd, eval_add,
      eval_const, eval_smul, eval_comp, eval_proj, eval_snd, sndVec_appendVec, neg_one_mul,
      AttentionLayer.score_eq_dot, eval_zero, dot_eq_sum, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    by_cases hi0 : i.val = 0
    · have hs0 : (∑ j : Fin i.val, ktWt useSMAT (fun _ : Fin i.val => (0 : ℝ)) j *
          ktInputSeq useSMAT w ⟨j.val, j.isLt.trans i.isLt⟩ ⟨0, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      simp only [hi0, ↓reduceIte, hs0]; ring
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      simp_rw [ktWt_const useSMAT hipos, ktInputSeq_c0, mul_one]
      have hiR : (i.val : ℝ) ≠ 0 := by exact_mod_cast hi0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hi0,
        ↓reduceIte]
      field_simp [hiR]; ring
  have hInv : ∀ (w : List α) (i : Fin (w.length + 1)),
      let y1 := lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)
      (∑ j : Fin i.val,
        ktWt useSMAT (fun _ : Fin i.val => (0 : ℝ)) j *
        y1 ⟨j.val, j.isLt.trans i.isLt⟩ (Fin.natAdd d0 0)) =
      if i.val = 0 then 0 else ((i.val : ℝ))⁻¹ := by
    intro w i
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      simp only [hi0, ↓reduceIte]
      simp_rw [ktWt_const useSMAT hipos, (hL1 w _).2]
      let j0 : Fin i.val := ⟨0, hipos⟩
      rw [Finset.sum_eq_single j0]
      · simp [j0, one_div]
      · intro j _ hjj
        have hne : j.val ≠ 0 := fun h => hjj (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j0)).elim
  { hdim := by omega
    stack := st
    all_masked := by simp [st, d0, LayerStack.allMode_snoc, LayerStack.allMode_nil]
    baseIdx := fun c => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 c)))
    isZeroIdx := Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd d0 (0 : Fin 1))))
    invIIdx := Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd d1 (0 : Fin 1)))
    isOneIdx := Fin.castAdd 1 (Fin.natAdd (d1 + 1) (0 : Fin 1))
    isGe2Idx := Fin.natAdd (d1 + 1 + 1) (0 : Fin 1)
    preserves_base := fun w i c => by
      have h2 : st.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i
          (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 c)))) =
          lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w) i (Fin.castAdd 1 c) := by
        simp only [st, LayerStack.eval_snoc, lay2, AttentionLayer.eval_futureMasked, eval_prod,
          appendVec_castAdd, eval_fst, fstVec_appendVec]
        rfl
      rw [h2]; exact (hL1 w i).1 c
    preserves_isZero := fun w i => by
      have h2 : st.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i
          (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd d0 (0 : Fin 1))))) =
          lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w) i (Fin.natAdd d0 0) := by
        simp only [st, LayerStack.eval_snoc, lay2, AttentionLayer.eval_futureMasked, eval_prod,
          appendVec_castAdd, eval_fst, fstVec_appendVec]
        rfl
      rw [h2]; exact (hL1 w i).2
    preserves_invI := fun w i => by
      have h2 : st.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i
          (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd d1 (0 : Fin 1)))) =
          ∑ j : Fin i.val, ktWt useSMAT (fun _ : Fin i.val => (0 : ℝ)) j *
            lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)
              ⟨j.val, j.isLt.trans i.isLt⟩ (Fin.natAdd d0 0) := by
        change lay2.eval (ktWt useSMAT) .futureMasked
            (lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)) i
            (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd d1 (0 : Fin 1)))) = _
        dsimp only [lay2, pInvI, d1]
        simp only [AttentionLayer.eval_futureMasked, eval_prod, appendVec_castAdd, appendVec_natAdd,
          eval_comp, eval_proj, eval_snd, sndVec_appendVec, AttentionLayer.score_eq_dot,
          eval_zero, dot_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [h2]; exact hInv w i
    preserves_isOne := fun w i => by
      have h2 : st.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i
          (Fin.castAdd 1 (Fin.natAdd (d1 + 1) (0 : Fin 1))) =
          max 0 (2 * (∑ j : Fin i.val, ktWt useSMAT (fun _ : Fin i.val => (0 : ℝ)) j *
            lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)
              ⟨j.val, j.isLt.trans i.isLt⟩ (Fin.natAdd d0 0)) + -1) := by
        change lay2.eval (ktWt useSMAT) .futureMasked
            (lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)) i
            (Fin.castAdd 1 (Fin.natAdd (d1 + 1) (0 : Fin 1))) = _
        dsimp only [lay2, pOne, pInvI, d1]
        simp only [AttentionLayer.eval_futureMasked, eval_prod, appendVec_castAdd, appendVec_natAdd,
          eval_reluAll, eval_add, eval_smul, eval_const, eval_comp, eval_proj,
          eval_snd, sndVec_appendVec, AttentionLayer.score_eq_dot, eval_zero, dot_eq_sum,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [h2, hInv w i]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hi1 : i.val = 1
        · simp [hi1]; norm_num
        · have hge2 : (2 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (by omega : 2 ≤ i.val)
          have hinv_le : ((i.val : ℝ))⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          simp only [hi0, hi1, ↓reduceIte]
          exact max_eq_left (by linarith)
    preserves_isGe2 := fun w i => by
      have h2 : st.eval (ktWt useSMAT) (ktInputSeq useSMAT w) i
          (Fin.natAdd (d1 + 1 + 1) (0 : Fin 1)) =
          1 + -(lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w) i (Fin.natAdd d0 0) +
            max 0 (2 * (∑ j : Fin i.val, ktWt useSMAT (fun _ : Fin i.val => (0 : ℝ)) j *
              lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)
                ⟨j.val, j.isLt.trans i.isLt⟩ (Fin.natAdd d0 0)) + -1)) := by
        change lay2.eval (ktWt useSMAT) .futureMasked
            (lay1.eval (ktWt useSMAT) .futureMasked (ktInputSeq useSMAT w)) i
            (Fin.natAdd (d1 + 1 + 1) (0 : Fin 1)) = _
        dsimp only [lay2, pGe2, pZero, pOne, pInvI, d1]
        simp only [AttentionLayer.eval_futureMasked, eval_prod, appendVec_natAdd, eval_add,
          eval_const, eval_smul, eval_reluAll, eval_comp, eval_proj, eval_fst, eval_snd,
          fstVec_appendVec, sndVec_appendVec, neg_one_mul, AttentionLayer.score_eq_dot,
          eval_zero, dot_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [h2, (hL1 w i).2, hInv w i]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hi1 : i.val = 1
        · simp [hi1]; norm_num
        · have hge2N : 2 ≤ i.val := by omega
          have hge2R : (2 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hge2N
          have hinv_le : ((i.val : ℝ))⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          simp only [hi0, hge2N, ↓reduceIte, zero_add]
          rw [max_eq_left (by linarith)]; ring }

private def KtStack.appendAttn {α : Type*} [Fintype α] {useSMAT : Bool} {r : ℕ}
    (S : KtStack (α := α) useSMAT r) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m) :
    KtStack (α := α) useSMAT (r + m) :=
  let lay : AttentionLayer r (r + m) :=
    { A := A, B := B, C := (PiecewiseLinear.fst r r).prod Cnew }
  { hdim := le_trans S.hdim (Nat.le_add_right _ _)
    stack := S.stack.snoc lay .futureMasked
    all_masked := by simp [LayerStack.allMode_snoc, S.all_masked]
    baseIdx := fun c => Fin.castAdd m (S.baseIdx c)
    isZeroIdx := Fin.castAdd m S.isZeroIdx
    invIIdx := Fin.castAdd m S.invIIdx
    isOneIdx := Fin.castAdd m S.isOneIdx
    isGe2Idx := Fin.castAdd m S.isGe2Idx
    preserves_base := fun w i c => by
      simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_base w i c
    preserves_isZero := fun w i => by
      simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_isZero w i
    preserves_invI := fun w i => by
      simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_invI w i
    preserves_isOne := fun w i => by
      simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_isOne w i
    preserves_isGe2 := fun w i => by
      simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_isGe2 w i }

private theorem KtStack.out_appendAttn_old {α : Type*} [Fintype α]
    {useSMAT : Bool} {r : ℕ} (S : KtStack (α := α) useSMAT r) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin r) :
    (S.appendAttn A B Cnew).out w i (Fin.castAdd m c) = S.out w i c := by
  simp [KtStack.out, KtStack.appendAttn, AttentionLayer.eval_futureMasked]

private theorem KtStack.out_appendAttn_new {α : Type*} [Fintype α]
    {useSMAT : Bool} {r : ℕ} (S : KtStack (α := α) useSMAT r) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin m) :
    (S.appendAttn A B Cnew).out w i (Fin.natAdd r c) =
      Cnew.eval (appendVec (S.out w i)
        (fun k => ∑ j : Fin i.val,
          ktWt useSMAT (fun j' : Fin i.val => dot (A.eval (S.out w i))
            (B.eval (S.out w ⟨j'.val, j'.isLt.trans i.isLt⟩))) j *
            S.out w ⟨j.val, j.isLt.trans i.isLt⟩ k)) c := by
  simp [KtStack.out, KtStack.appendAttn, AttentionLayer.eval_futureMasked,
    AttentionLayer.score_eq_dot]

private def KtStack.appendPL {α : Type*} [Fintype α] {useSMAT : Bool} {r : ℕ}
    (S : KtStack (α := α) useSMAT r) {m : ℕ} (f : PiecewiseLinear r m) :
    KtStack (α := α) useSMAT (r + m) :=
  S.appendAttn (PiecewiseLinear.zero r r) (PiecewiseLinear.zero r r)
    (f.comp (PiecewiseLinear.fst r r))

private theorem KtStack.out_appendPL_old {α : Type*} [Fintype α]
    {useSMAT : Bool} {r : ℕ} (S : KtStack (α := α) useSMAT r) {m : ℕ}
    (f : PiecewiseLinear r m) (w : List α) (i : Fin (w.length + 1)) (c : Fin r) :
    (S.appendPL f).out w i (Fin.castAdd m c) = S.out w i c :=
  S.out_appendAttn_old _ _ _ w i c

private theorem KtStack.out_appendPL_new {α : Type*} [Fintype α]
    {useSMAT : Bool} {r : ℕ} (S : KtStack (α := α) useSMAT r) {m : ℕ}
    (f : PiecewiseLinear r m) (w : List α) (i : Fin (w.length + 1)) (c : Fin m) :
    (S.appendPL f).out w i (Fin.natAdd r c) = f.eval (S.out w i) c := by
  simp [KtStack.out, KtStack.appendPL, KtStack.appendAttn, AttentionLayer.eval_futureMasked]

/-! ### Unified `K_t[#]` structural compiler (both `MaskedNoPE_AHAT` and `SMAT`) -/

private theorem compile_ktHash {α : Type*} [Fintype α] (useSMAT : Bool) :
    (∀ (φ : CountingFormula α), φ.IsKtHash →
      ∀ {r : ℕ} (S : KtStack (α := α) useSMAT r),
        ∃ (r' : ℕ) (S' : KtStack (α := α) useSMAT r') (eOld : Fin r → Fin r') (cOut : Fin r'),
          (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
          (∀ w i, S'.out w i cOut = ktBoolReal (φ.eval w i))) ∧
    (∀ (t : CountingTerm α), t.IsKtHash →
      ∀ {r : ℕ} (S : KtStack (α := α) useSMAT r),
        ∃ (r' : ℕ) (S' : KtStack (α := α) useSMAT r') (eOld : Fin r → Fin r') (cOut : Fin r'),
          (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
          (∀ w i, S'.out w i cOut = if i.val = 0 then 0 else (t.eval w i : ℝ) / (i.val : ℝ))) := by
  classical
  let e := Fintype.equivFin α
  suffices hboth : ∀ (n : ℕ),
      (∀ (φ : CountingFormula α), sizeOf φ ≤ n → φ.IsKtHash →
        ∀ {r : ℕ} (S : KtStack (α := α) useSMAT r),
          ∃ (r' : ℕ) (S' : KtStack (α := α) useSMAT r') (eOld : Fin r → Fin r') (cOut : Fin r'),
            (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
            (∀ w i, S'.out w i cOut = ktBoolReal (φ.eval w i))) ∧
      (∀ (t : CountingTerm α), sizeOf t ≤ n → t.IsKtHash →
        ∀ {r : ℕ} (S : KtStack (α := α) useSMAT r),
          ∃ (r' : ℕ) (S' : KtStack (α := α) useSMAT r') (eOld : Fin r → Fin r') (cOut : Fin r'),
            (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
            (∀ w i, S'.out w i cOut = if i.val = 0 then 0 else (t.eval w i : ℝ) / (i.val : ℝ))) by
    exact ⟨fun φ hk {_} S => (hboth (sizeOf φ)).1 φ le_rfl hk S,
      fun t hk {_} S => (hboth (sizeOf t)).2 t le_rfl hk S⟩
  intro n
  induction n with
  | zero =>
    constructor
    · intro φ hsz; cases φ <;> simp at hsz
    · intro t hsz; cases t <;> simp at hsz
  | succ n ih =>
    constructor
    · intro φ hsz hkt r S
      cases φ with
      | letter a =>
        refine ⟨r, S, id, S.baseIdx ⟨2 + (e a).val, by omega⟩, fun _ _ _ => rfl, fun w i => ?_⟩
        have h := S.preserves_base w i ⟨2 + (e a).val, by omega⟩
        rw [ktInputSeq_letter] at h
        exact h
      | mon _ => exact False.elim hkt
      | falsum =>
        refine ⟨r + 1, S.appendPL (PiecewiseLinear.zero r 1), Fin.castAdd 1, Fin.natAdd r 0,
          fun w i c => S.out_appendPL_old _ w i c, fun w i => by
            rw [S.out_appendPL_new]; simp [CountingFormula.eval_falsum, ktBoolReal]⟩
      | imp φ₁ φ₂ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf φ₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hkt.1 S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.1 φ₂ h2 hkt.2 S1
        let p1 := PiecewiseLinear.proj (e2 c1)
        let p2 := PiecewiseLinear.proj c2
        let fImp : PiecewiseLinear r2 1 :=
          ((PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add (p1.smul (-1))).add
            ((p1.add (p2.add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ))))).reluAll)
        refine ⟨r2 + 1, S2.appendPL fImp, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
        rw [S2.out_appendPL_new]
        simp only [fImp, p1, p2, eval_add, eval_const, eval_smul, eval_reluAll, eval_proj,
          neg_one_mul, hS2_old, hS1_out, hS2_out, CountingFormula.eval_imp]
        by_cases hp1 : φ₁.eval w i <;> by_cases hp2 : φ₂.eval w i <;>
          simp [ktBoolReal, hp1, hp2]
      | prev _ => exact False.elim hkt
      | next _ => exact False.elim hkt
      | since _ _ => exact False.elim hkt
      | «until» _ _ => exact False.elim hkt
      | le t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1 hkt.1 S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2 hkt.2 S1
        let idxScale : Fin r2 := S2.baseIdx ⟨1, by omega⟩
        let idxZero : Fin r2 := S2.isZeroIdx
        let idxInvI : Fin r2 := S2.invIIdx
        let idxOne : Fin r2 := S2.isOneIdx
        let idxGe2 : Fin r2 := S2.isGe2Idx
        let c1' : Fin r2 := e2 c1
        -- Query `q(i) = (val(t₂) - val(t₁)) + (1/2) * invI(i)`;
        -- Key `k(j) = peScale(j)` (SMAT) or `isZero(j)` (AHAT).
        let A : PiecewiseLinear r2 r2 := ofLinear fun row col =>
          if row.val = 0 then
            (if col = c2 then 1 else 0) + (if col = c1' then -1 else 0) +
              (if col = idxInvI then (1 / 2 : ℝ) else 0)
          else 0
        let keyIdx : Fin r2 := if useSMAT then idxScale else idxZero
        let B : PiecewiseLinear r2 r2 := ofLinear fun row col =>
          if row.val = 0 ∧ col = keyIdx then 1 else 0
        let b0 : ℝ := if t₁.eval ([] : List α) ⟨0, Nat.succ_pos _⟩ ≤
            t₂.eval ([] : List α) ⟨0, Nat.succ_pos _⟩ then 1 else 0
        let xY := ((PiecewiseLinear.proj c2).comp (PiecewiseLinear.fst r2 r2)).add
          (((PiecewiseLinear.proj c1').comp (PiecewiseLinear.fst r2 r2)).smul (-1))
        let xZero := (PiecewiseLinear.proj idxZero).comp (PiecewiseLinear.fst r2 r2)
        let xOne := (PiecewiseLinear.proj idxOne).comp (PiecewiseLinear.fst r2 r2)
        let xGe2 := (PiecewiseLinear.proj idxGe2).comp (PiecewiseLinear.fst r2 r2)
        let vRaw := (PiecewiseLinear.proj idxZero).comp (PiecewiseLinear.snd r2 r2)
        let v1 := ((xY.add (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ)))).reluAll).add
          ((xY.reluAll).smul (-1))
        let v2 :=
          (((vRaw.smul 2).add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 / 2 : ℝ)))).reluAll).add
          ((((vRaw.smul 2).add
            (PiecewiseLinear.const (fun _ : Fin 1 => (-3 / 2 : ℝ)))).reluAll).smul (-1))
        let term0 := ((PiecewiseLinear.const (fun _ : Fin 1 => b0)).add
          (xZero.add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ))))).reluAll
        let term1 :=
          (v1.add (xOne.add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ))))).reluAll
        let term2 :=
          (v2.add (xGe2.add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ))))).reluAll
        let Cnew : PiecewiseLinear (r2 + r2) 1 := term0.add (term1.add term2)
        let S3 := S2.appendAttn A B Cnew
        refine ⟨r2 + 1, S3, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendAttn_old, hS2_old, hS1_old], fun w i => ?_⟩
        have hv1_bd : ∀ z : ℝ, 0 ≤ max (0 : ℝ) (z + 1) - max (0 : ℝ) z ∧
            max (0 : ℝ) (z + 1) - max (0 : ℝ) z ≤ 1 := fun z => by
          rcases le_total z (-1) with hle | hge
          · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
          · rcases le_total z 0 with hz0 | hz1
            · rw [max_eq_right (by linarith), max_eq_left hz0]; constructor <;> linarith
            · rw [max_eq_right (by linarith), max_eq_right hz1]; norm_num
        have hv2_bd : ∀ z : ℝ, 0 ≤ max (0 : ℝ) (2 * z - 1 / 2) - max (0 : ℝ) (2 * z - 3 / 2) ∧
            max (0 : ℝ) (2 * z - 1 / 2) - max (0 : ℝ) (2 * z - 3 / 2) ≤ 1 := fun z => by
          have h := hv1_bd (2 * z - 3 / 2)
          have heq : 2 * z - 3 / 2 + 1 = 2 * z - 1 / 2 := by ring
          rwa [heq] at h
        let sc (j : Fin i.val) : ℝ :=
          dot (A.eval (S2.out w i)) (B.eval (S2.out w ⟨j.val, j.isLt.trans i.isLt⟩))
        let wRaw : ℝ := ∑ j : Fin i.val,
          ktWt useSMAT sc j * S2.out w ⟨j.val, j.isLt.trans i.isLt⟩ idxZero
        have hY_val : S2.out w i c2 - S2.out w i c1' =
            if i.val = 0 then 0 else ((t₂.eval w i : ℝ) - (t₁.eval w i : ℝ)) / (i.val : ℝ) := by
          dsimp only [c1']
          rw [hS2_old, hS1_out, hS2_out]
          split_ifs
          · ring
          · rw [sub_div]
        have hS3_eval : S3.out w i (Fin.natAdd r2 0) =
            max 0 (b0 + S2.out w i idxZero - 1) +
            (max 0 ((max 0 (S2.out w i c2 - S2.out w i c1' + 1) -
                max 0 (S2.out w i c2 - S2.out w i c1')) + S2.out w i idxOne - 1) +
             max 0 ((max 0 (2 * wRaw - 1 / 2) - max 0 (2 * wRaw - 3 / 2)) +
                S2.out w i idxGe2 - 1)) := by
          rw [S2.out_appendAttn_new]
          simp only [Cnew, term0, term1, term2, v1, v2, xY, xZero, xOne, xGe2, vRaw, eval_add,
            eval_reluAll, eval_const, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
            fstVec_appendVec, sndVec_appendVec, neg_one_mul]
          dsimp only [wRaw, sc]
          ring_nf
        have hz_i : S2.out w i idxZero = if i.val = 0 then 1 else 0 := S2.preserves_isZero w i
        have ho_i : S2.out w i idxOne = if i.val = 1 then 1 else 0 := S2.preserves_isOne w i
        have hg_i : S2.out w i idxGe2 = if 2 ≤ i.val then 1 else 0 := S2.preserves_isGe2 w i
        rw [hS3_eval, hz_i, ho_i, hg_i]
        have h1bd := hv1_bd (S2.out w i c2 - S2.out w i c1')
        have h2bd := hv2_bd wRaw
        have hm0 : max (0 : ℝ) (b0 - 1) = 0 := by
          have hb0_le : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> norm_num
          exact max_eq_left (by linarith)
        have hm1 : max (0 : ℝ) ((max 0 (S2.out w i c2 - S2.out w i c1' + 1) -
            max 0 (S2.out w i c2 - S2.out w i c1')) - 1) = 0 :=
          max_eq_left (by linarith [h1bd.2])
        have hm2 : max (0 : ℝ) ((max 0 (2 * wRaw - 1 / 2) -
            max 0 (2 * wRaw - 3 / 2)) - 1) = 0 :=
          max_eq_left (by linarith [h2bd.2])
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
          have hcond : t₁.eval w i ≤ t₂.eval w i ↔
              t₁.eval ([] : List α) ⟨0, Nat.succ_pos _⟩ ≤
                t₂.eval ([] : List α) ⟨0, Nat.succ_pos _⟩ := by
            rw [hi_eq, ktHash_term_eval_zero t₁ hkt.1 w, ktHash_term_eval_zero t₂ hkt.2 w]
          have hne1 : ¬ i.val = 1 := by omega
          have hnge2 : ¬ 2 ≤ i.val := by omega
          simp only [hne1, hnge2, ↓reduceIte, add_zero]
          simp only [hi0, ↓reduceIte, add_sub_cancel_right]
          rw [hm1, hm2, add_zero, add_zero]
          simp only [CountingFormula.eval_le, ktBoolReal_eq_ite, hcond, b0]
          split_ifs <;> norm_num
        · by_cases hi1 : i.val = 1
          · have hnge2 : ¬ 2 ≤ i.val := by omega
            simp only [hi0, hnge2, ↓reduceIte, add_zero]
            simp only [hi1, ↓reduceIte, add_sub_cancel_right]
            rw [hm0, hm2, max_eq_right h1bd.1, zero_add, add_zero, hY_val]
            simp only [hi0, ↓reduceIte]
            simp only [hi1, Nat.cast_one, div_one, CountingFormula.eval_le]
            by_cases hle : t₁.eval w i ≤ t₂.eval w i
            · have hR : (0 : ℝ) ≤ (t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) := by
                have : (t₁.eval w i : ℝ) ≤ (t₂.eval w i : ℝ) := by exact_mod_cast hle
                linarith
              rw [ktBoolReal_pos hle, max_eq_right (by linarith), max_eq_right hR]; ring
            · have hR : (t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) ≤ -1 := by
                have hlt : t₂.eval w i + 1 ≤ t₁.eval w i := by omega
                have : (t₂.eval w i : ℝ) + 1 ≤ (t₁.eval w i : ℝ) := by exact_mod_cast hlt
                linarith
              rw [ktBoolReal_neg hle, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
          · have hge2 : 2 ≤ i.val := by omega
            simp only [hi0, hi1, hge2, ↓reduceIte, add_zero, add_sub_cancel_right]
            rw [hm0, hm1, max_eq_right h2bd.1, zero_add, zero_add]
            have hr2_pos : 0 < r2 := by have := S2.hdim; omega
            have hA0 : A.eval (S2.out w i) ⟨0, hr2_pos⟩ =
                ((t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) + 1 / 2) / (i.val : ℝ) := by
              simp only [A, eval_ofLinear, ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul,
                one_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
              have hinv : S2.out w i idxInvI = if i.val = 0 then 0 else ((i.val : ℝ))⁻¹ :=
                S2.preserves_invI w i
              rw [hinv,
                show S2.out w i c2 + -S2.out w i c1' = S2.out w i c2 - S2.out w i c1' by ring,
                hY_val]
              simp only [hi0, ↓reduceIte]
              ring
            have hsc_val : ∀ j : Fin i.val,
                sc j = (((t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) + 1 / 2) / (i.val : ℝ)) *
                  (if j.val = 0 then
                    (if useSMAT then
                      4 * ((w.length + 1 : ℕ) : ℝ) * Real.log (4 * ((w.length + 1 : ℕ) : ℝ))
                    else 1)
                  else 0) := by
              intro j
              dsimp only [sc, dot_eq_sum]
              rw [Finset.sum_eq_single (⟨0, hr2_pos⟩ : Fin r2)]
              · rw [hA0]
                congr 1
                have hB0 : B.eval (S2.out w ⟨j.val, j.isLt.trans i.isLt⟩) ⟨0, hr2_pos⟩ =
                    S2.out w ⟨j.val, j.isLt.trans i.isLt⟩ keyIdx := by
                  simp [B, eval_ofLinear]
                rw [hB0]
                by_cases hsm : useSMAT = true
                · simp only [keyIdx, hsm, ↓reduceIte]
                  have h1 := S2.preserves_base w ⟨j.val, j.isLt.trans i.isLt⟩ ⟨1, by omega⟩
                  rw [ktInputSeq_c1] at h1
                  simpa [hsm, idxScale, KtStack.out] using h1
                · simp only [keyIdx, hsm]
                  exact S2.preserves_isZero w ⟨j.val, j.isLt.trans i.isLt⟩
              · intro t _ ht
                have hv : t.val ≠ 0 := fun h => ht (Fin.ext h)
                simp [A, hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hwRaw_eq : wRaw = ktWt useSMAT sc ⟨0, by omega⟩ := by
              dsimp only [wRaw]
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin i.val)]
              · have hz : S2.out w ⟨0, by omega⟩ idxZero = 1 := by
                  simpa [KtStack.out] using S2.preserves_isZero w ⟨0, by omega⟩
                rw [hz, mul_one]
              · intro j _ hj0
                have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                have hz := S2.preserves_isZero w ⟨j.val, j.isLt.trans i.isLt⟩
                change S2.out w ⟨j.val, j.isLt.trans i.isLt⟩ idxZero = _ at hz
                simp [hz, hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hwRaw_eq]
            let q : ℝ := ((t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) + 1 / 2) / (i.val : ℝ)
            have hi_pos : (0 : ℝ) < (i.val : ℝ) := by exact_mod_cast (by omega : 0 < i.val)
            have hN_pos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by positivity
            have hi_le_N : (i.val : ℝ) ≤ ((w.length + 1 : ℕ) : ℝ) := by
              exact_mod_cast (le_of_lt i.isLt)
            by_cases hsm : useSMAT = true
            · let N : ℝ := ((w.length + 1 : ℕ) : ℝ)
              have hN_ne : N ≠ 0 := ne_of_gt hN_pos
              let R : ℝ := 4 * N * Real.log (4 * N)
              have hsc_sm : ∀ j : Fin i.val, sc j = if j.val = 0 then q * R else 0 := fun j => by
                simpa [hsm, q, N, R] using hsc_val j
              have hsum_exp : (∑ j : Fin i.val, Real.exp (sc j)) =
                  Real.exp (q * R) + ((i.val - 1 : ℕ) : ℝ) := by
                have hsplit : (∑ j : Fin i.val, Real.exp (sc j)) =
                    Real.exp (sc ⟨0, by omega⟩) +
                    ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin i.val), Real.exp (sc j) :=
                  (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
                rw [hsplit, hsc_sm ⟨0, by omega⟩]
                simp only [↓reduceIte]
                congr 1
                have hrest : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin i.val),
                    Real.exp (sc j) = 1 := fun j hj => by
                  have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                  simp [hsc_sm j, hne]
                rw [Finset.sum_congr rfl hrest]
                simp [Finset.card_erase_of_mem]
              have hwt_sm : ktWt useSMAT sc ⟨0, by omega⟩ =
                  Real.exp (q * R) / (Real.exp (q * R) + ((i.val - 1 : ℕ) : ℝ)) := by
                simp only [ktWt, hsm, ↓reduceIte, softmax_eq_div, hsum_exp, hsc_sm ⟨0, by omega⟩]
              have h4N_pos : 0 < 4 * N := by positivity
              have h4N_ge4 : 4 ≤ 4 * N := by
                have h1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_pos w.length
                linarith
              have hlog_pos : 0 < Real.log (4 * N) := Real.log_pos (by linarith)
              have hi_m1_pos : (1 : ℝ) ≤ ((i.val - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 1 ≤ i.val - 1)
              have hi_m1_le : ((i.val - 1 : ℕ) : ℝ) ≤ N := by
                dsimp only [N]; exact_mod_cast (by omega : i.val - 1 ≤ w.length + 1)
              have hden_pos : 0 < Real.exp (q * R) + ((i.val - 1 : ℕ) : ℝ) := by
                have := Real.exp_pos (q * R); linarith
              rw [hwt_sm]
              by_cases hle : t₁.eval w i ≤ t₂.eval w i
              · have hq_ge : 1 / (2 * N) ≤ q := by
                  have hR : (t₁.eval w i : ℝ) ≤ (t₂.eval w i : ℝ) := by exact_mod_cast hle
                  have h1 : (1 / 2 : ℝ) / (i.val : ℝ) ≤ q :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hi_pos)
                  have h2 : 1 / (2 * N) ≤ (1 / 2 : ℝ) / (i.val : ℝ) := by
                    rw [div_le_div_iff₀ (by positivity) hi_pos]; linarith
                  linarith
                have hqR_ge : 2 * Real.log (4 * N) ≤ q * R := by
                  have hRnn : 0 ≤ R := by dsimp only [R]; positivity
                  have hmul := mul_le_mul_of_nonneg_right hq_ge hRnn
                  have hsimp : 1 / (2 * N) * R = 2 * Real.log (4 * N) := by
                    dsimp only [R]; field_simp [hN_ne]; ring
                  linarith
                have hexp_ge : (4 * N) ^ 2 ≤ Real.exp (q * R) := by
                  have h1 := Real.exp_le_exp.mpr hqR_ge
                  have h2 : Real.exp (2 * Real.log (4 * N)) = (4 * N) ^ 2 := by
                    rw [show (2 : ℝ) * Real.log (4 * N) =
                          Real.log (4 * N) + Real.log (4 * N) by ring,
                      Real.exp_add, Real.exp_log h4N_pos, sq]
                  linarith
                have hgt34 :
                    3 / 4 < Real.exp (q * R) / (Real.exp (q * R) + ((i.val - 1 : ℕ) : ℝ)) := by
                  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
                  have hsq : 3 * N < (4 * N) ^ 2 := by nlinarith
                  linarith
                rw [show CountingFormula.eval w (CountingFormula.le t₁ t₂) i =
                    (t₁.eval w i ≤ t₂.eval w i) from rfl,
                  ktBoolReal_pos hle, max_eq_right (by linarith), max_eq_right (by linarith)]
                ring
              · have hq_le : q ≤ -(1 / (2 * N)) := by
                  have hlt : t₂.eval w i + 1 ≤ t₁.eval w i := by omega
                  have hR : (t₂.eval w i : ℝ) + 1 ≤ (t₁.eval w i : ℝ) := by exact_mod_cast hlt
                  have h1 : q ≤ (-1 / 2 : ℝ) / (i.val : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hi_pos)
                  have h2pos : 1 / (2 * N) ≤ (1 / 2 : ℝ) / (i.val : ℝ) := by
                    rw [div_le_div_iff₀ (by positivity) hi_pos]; linarith
                  have h2eq : (-1 / 2 : ℝ) / (i.val : ℝ) = -((1 / 2 : ℝ) / (i.val : ℝ)) := by ring
                  linarith
                have hqR_le : q * R ≤ -(2 * Real.log (4 * N)) := by
                  have hRnn : 0 ≤ R := by dsimp only [R]; positivity
                  have hmul := mul_le_mul_of_nonneg_right hq_le hRnn
                  have hsimp : -(1 / (2 * N)) * R = -(2 * Real.log (4 * N)) := by
                    dsimp only [R]; field_simp [hN_ne]; ring
                  linarith
                have hexp_le : Real.exp (q * R) ≤ ((4 * N) ^ 2)⁻¹ := by
                  have h1 := Real.exp_le_exp.mpr hqR_le
                  have h2 : Real.exp (-(2 * Real.log (4 * N))) = ((4 * N) ^ 2)⁻¹ := by
                    rw [Real.exp_neg,
                      show (2 : ℝ) * Real.log (4 * N) =
                        Real.log (4 * N) + Real.log (4 * N) by ring,
                      Real.exp_add, Real.exp_log h4N_pos, sq]
                  linarith
                have hlt14 :
                    Real.exp (q * R) / (Real.exp (q * R) + ((i.val - 1 : ℕ) : ℝ)) < 1 / 4 := by
                  rw [div_lt_div_iff₀ hden_pos (by norm_num)]
                  have hinv : ((4 * N) ^ 2)⁻¹ ≤ 1 / 16 := by
                    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
                  linarith
                rw [show CountingFormula.eval w (CountingFormula.le t₁ t₂) i =
                    (t₁.eval w i ≤ t₂.eval w i) from rfl,
                  ktBoolReal_neg hle, max_eq_left (by linarith), max_eq_left (by linarith)]
                ring
            · have hsc_aha : ∀ j : Fin i.val, sc j = if j.val = 0 then q else 0 := fun j => by
                simpa [hsm, q] using hsc_val j
              have hkt_aha : ktWt useSMAT sc ⟨0, by omega⟩ = aha sc ⟨0, by omega⟩ := by
                simp [ktWt, hsm]
              rw [hkt_aha]
              by_cases hle : t₁.eval w i ≤ t₂.eval w i
              · have hq_pos : 0 < q := by
                  have hR : (t₁.eval w i : ℝ) ≤ (t₂.eval w i : ℝ) := by exact_mod_cast hle
                  exact div_pos (by linarith) hi_pos
                have huniq : ∀ j : Fin i.val, j ≠ ⟨0, by omega⟩ → sc j < sc ⟨0, by omega⟩ := by
                  intro j hj
                  have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
                  simp [hsc_aha, hne, hq_pos]
                have hwt1 : aha sc ⟨0, by omega⟩ = 1 := by
                  simp only [aha_eq_ite]
                  have hP : Finset.univ.filter (fun j : Fin i.val => ∀ k, sc k ≤ sc j) =
                      {⟨0, by omega⟩} := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_singleton]
                    constructor
                    · intro h; by_contra hne; exact not_le_of_gt (huniq j hne) (h ⟨0, by omega⟩)
                    · rintro rfl k; by_cases hk : k = ⟨0, by omega⟩
                      · rw [hk]
                      · exact le_of_lt (huniq k hk)
                  rw [hP]; simp
                rw [hwt1, show CountingFormula.eval w (CountingFormula.le t₁ t₂) i =
                    (t₁.eval w i ≤ t₂.eval w i) from rfl, ktBoolReal_pos hle]
                norm_num
              · have hq_neg : q < 0 := by
                  have hlt : t₂.eval w i + 1 ≤ t₁.eval w i := by omega
                  have hR : (t₂.eval w i : ℝ) + 1 ≤ (t₁.eval w i : ℝ) := by exact_mod_cast hlt
                  exact div_neg_of_neg_of_pos (by linarith) hi_pos
                have hwt0 : aha sc ⟨0, by omega⟩ = 0 := by
                  have hnotmax : ¬ ∀ k : Fin i.val, sc k ≤ sc ⟨0, by omega⟩ := fun h => by
                    have h1 := h ⟨1, by omega⟩
                    simp [hsc_aha] at h1; linarith
                  simp [aha_eq_ite, hnotmax]
                rw [hwt0, show CountingFormula.eval w (CountingFormula.le t₁ t₂) i =
                    (t₁.eval w i ≤ t₂.eval w i) from rfl, ktBoolReal_neg hle]
                norm_num
    · intro t hsz hkt r S
      cases t with
      | const c =>
        refine ⟨r + 1, S.appendPL ((PiecewiseLinear.proj S.invIIdx).smul (c : ℝ)),
          Fin.castAdd 1, Fin.natAdd r 0,
          fun w i c' => S.out_appendPL_old _ w i c', fun w i => ?_⟩
        rw [S.out_appendPL_new]
        simp only [eval_smul, eval_proj, CountingTerm.eval_const,
          show S.out w i S.invIIdx = if i.val = 0 then 0 else ((i.val : ℝ))⁻¹ from
            S.preserves_invI w i]
        split_ifs <;> simp [div_eq_mul_inv]
      | leftCount φ₁ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hkt S
        let S2 := S1.appendAttn (PiecewiseLinear.zero r1 r1) (PiecewiseLinear.zero r1 r1)
          ((PiecewiseLinear.proj c1).comp (PiecewiseLinear.snd r1 r1))
        refine ⟨r1 + 1, S2, fun c => Fin.castAdd 1 (e1 c), Fin.natAdd r1 0,
          fun w i c => by rw [S1.out_appendAttn_old, hS1_old], fun w i => ?_⟩
        rw [S1.out_appendAttn_new]
        simp only [eval_comp, eval_proj, eval_snd, sndVec_appendVec, eval_zero, dot_eq_sum,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, CountingTerm.eval_leftCount]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
        · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
          simp only [hi0, ↓reduceIte]
          simp_rw [ktWt_const useSMAT hipos, hS1_out, ktBoolReal_eq_ite, ← Finset.mul_sum]
          have hsum_card : (∑ j : Fin i.val,
                if φ₁.eval w ⟨j.val, j.isLt.trans i.isLt⟩ then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun j : Fin (w.length + 1) =>
                j < i ∧ φ₁.eval w j).card : ℝ) := by
            rw [Finset.sum_boole]
            congr 1
            refine Finset.card_bij
              (fun j _ => (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (w.length + 1)))
              (fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Fin.lt_def.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
              (fun j hj => ⟨⟨j.val, Fin.lt_def.mp (Finset.mem_filter.mp hj).2.1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
          rw [hsum_card, one_div, mul_comm, div_eq_mul_inv]
          push_cast; rfl
      | rightCount _ => exact False.elim hkt
      | add t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1 hkt.1 S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2 hkt.2 S1
        let fAdd : PiecewiseLinear r2 1 :=
          (PiecewiseLinear.proj (e2 c1)).add (PiecewiseLinear.proj c2)
        refine ⟨r2 + 1, S2.appendPL fAdd, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
        rw [S2.out_appendPL_new]
        simp only [fAdd, eval_add, eval_proj, hS2_old, hS1_out, hS2_out, CountingTerm.eval_add]
        split_ifs
        · simp
        · push_cast; rw [add_div]
      | sub t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1 hkt.1 S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2 hkt.2 S1
        let fSub : PiecewiseLinear r2 1 :=
          (PiecewiseLinear.proj (e2 c1)).add ((PiecewiseLinear.proj c2).smul (-1))
        refine ⟨r2 + 1, S2.appendPL fSub, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
        rw [S2.out_appendPL_new]
        simp only [fSub, eval_add, eval_smul, eval_proj, neg_one_mul, hS2_old, hS1_out, hS2_out,
          CountingTerm.eval_sub]
        split_ifs
        · simp
        · push_cast; ring

/-! ### Theorem 4b (`main.tex:660`) and Proposition 3 (`main.tex:738-740`) -/

/-- **Theorem 4, Part 2 (`main.tex:660`)**: every `K_t[#]`-definable language over a finite
alphabet is recognized by a strict-future-masked NoPE-AHAT (`InMaskedNoPE_AHAT`). -/
theorem ktHash_subset_maskedNoPE_AHAT {α : Type*} [Finite α] {L : Language α}
    (h : KtHashDefinable L) : InMaskedNoPE_AHAT L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨φ, hkt, rfl⟩ := h
  let d0 := 2 + Fintype.card α
  obtain ⟨rS, S, _, cOut, _, hOut⟩ := (compile_ktHash (α := α) false).1 φ hkt (KtStack.init false)
  let T : Transformer α d0 rS :=
    { layers := S.stack
      tokenEm := ktEm
      pe := noPE d0
      acceptVec := fun c => if c = cOut then 1 else 0 }
  refine ⟨d0, rS, T, S.all_masked, rfl, ?_⟩
  ext w
  change 0 < dot T.acceptVec (T.layers.eval aha (T.inputSeq w) (Fin.last w.length)) ↔
    φ.eval w (Fin.last w.length)
  have hwt : (ktWt false : WeightNormalizer) = fun {n} => aha (n := n) := by funext n x; rfl
  have hin : T.inputSeq w = ktInputSeq false w := by
    funext i c; simp [T, Transformer.inputSeq_eq_add, ktInputSeq, ktPE, d0]
  have hdot : dot T.acceptVec (T.layers.eval aha (T.inputSeq w) (Fin.last w.length)) =
      S.out w (Fin.last w.length) cOut := by
    rw [hin, ← hwt]; simp [dot_eq_sum, T, KtStack.out]
  rw [hdot, hOut w (Fin.last w.length)]
  by_cases hp : φ.eval w (Fin.last w.length)
  · rw [ktBoolReal_pos hp]; simp [hp]
  · rw [ktBoolReal_neg hp]; simp [hp]

/-- **Proposition 3 (`main.tex:738-740`)**: every `K_t[#]`-definable language over a finite
alphabet is recognized by a softmax attention transformer (`InSMAT`). -/
theorem ktHash_subset_smat {α : Type*} [Finite α] {L : Language α}
    (h : KtHashDefinable L) : InSMAT L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨φ, hkt, rfl⟩ := h
  let d0 := 2 + Fintype.card α
  obtain ⟨rS, S, _, cOut, _, hOut⟩ := (compile_ktHash (α := α) true).1 φ hkt (KtStack.init true)
  let T : Transformer α d0 rS :=
    { layers := S.stack
      tokenEm := ktEm
      pe := ktPE α true
      acceptVec := fun c => if c = cOut then 1 else 0 }
  refine ⟨d0, rS, T, ?_⟩
  ext w
  change 0 < dot T.acceptVec (T.layers.eval softmax (T.inputSeq w) (Fin.last w.length)) ↔
    φ.eval w (Fin.last w.length)
  have hwt : (ktWt true : WeightNormalizer) = fun {n} => softmax (n := n) := by funext n x; rfl
  have hin : T.inputSeq w = ktInputSeq true w := rfl
  have hdot : dot T.acceptVec (T.layers.eval softmax (T.inputSeq w) (Fin.last w.length)) =
      S.out w (Fin.last w.length) cOut := by
    rw [hin, ← hwt]; simp [dot_eq_sum, T, KtStack.out]
  rw [hdot, hOut w (Fin.last w.length)]
  by_cases hp : φ.eval w (Fin.last w.length)
  · rw [ktBoolReal_pos hp]; simp [hp]
  · rw [ktBoolReal_neg hp]; simp [hp]

end Papers.arxiv_2509_24024
