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

public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.KampTheorem
public import Papers.arxiv_2509_24024.Logics
public import Papers.arxiv_2509_24024.MaskingAndSMAT

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Logical Characterizations of UHAT (`main.tex:524-529`)

This module proves Theorem 2 of Lin & Barcelo (`arXiv:2509.24024`), together with the sharp
leftmost-tie-breaking disproof and rightmost-tie-breaking repair:

- `monPastDefinable_imp_rightMaskedUHAT_finitePE` and `purePastDefinable_imp_rightMaskedNoPE_UHAT`:
  structural compilation of Past-LTL[Mon] and pure Past-LTL into strict-future-masked rightmost
  UHAT with finite-image PEs (respectively NoPE).
- `foMon_subset_rightMaskedUHAT_finitePE` and `foMon_subset_uhat_PE`: `FO[Mon]` is expressible by
  rightmost masked UHAT with finite-image PEs and by unmasked leftmost UHAT with PEs.
- `maskedNoPE_UHAT_imp_purePastDefinable` and `purePastDefinable_imp_foDefinable`: every
  strict-future-masked NoPE-UHAT (under either leftmost or rightmost tie-breaking) recognizes a
  pure Past-LTL and hence `FO[<]`-definable language.
- `rightMaskedNoPE_UHAT_iff_foDefinable` and `rightMaskedNoPE_UHAT_iff_isStarFree`: rightmost
  masked NoPE-UHAT coincides with `FO[<]` and with star-free languages (combining with the
  McNaughton–Papert theorem `Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`).

The sharp literal-leftmost disproof (`lastNonOneZeroLang`) lives in
`Papers.arxiv_2509_24024.UHATLeftDisproof`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Logic.WordMSO PiecewiseLinear PastLTLMod

/-! ### Part 1: Past-LTL[Mon] → Rightmost-Masked UHAT with Finite-Image PEs / NoPE -/

private def collectMonPreds {α : Type*} : PastLTLMod α → List (Set ℕ)
  | .letter _ => []
  | .mon U => [U]
  | .falsum => []
  | .imp φ ψ => collectMonPreds φ ++ collectMonPreds ψ
  | .prev φ => collectMonPreds φ
  | .since φ ψ => collectMonPreds φ ++ collectMonPreds ψ
  | .modCount _ _ φ => collectMonPreds φ

private theorem collectMonPreds_eq_nil_of_isPurePast {α : Type*} {φ : PastLTLMod α}
    (h : φ.IsPurePast) : collectMonPreds φ = [] := by
  induction φ with
  | letter _ => rfl
  | mon _ => exact h.elim
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp [collectMonPreds, ih₁ h.1, ih₂ h.2]
  | prev _ ih => exact ih h
  | since _ _ ih₁ ih₂ => simp [collectMonPreds, ih₁ h.1, ih₂ h.2]
  | modCount _ _ _ => exact h.elim

private noncomputable def indR (P : Prop) : ℝ := by
  classical exact if P then 1 else 0

private theorem indR_of_true {P : Prop} (h : P) : indR P = 1 := by
  classical simp [indR, h]

private theorem indR_of_false {P : Prop} (h : ¬ P) : indR P = 0 := by
  classical simp [indR, h]

private def impCoordPL (r : ℕ) (c₁ c₂ : Fin r) : PiecewiseLinear r 1 :=
  ((PiecewiseLinear.const (r := r) (fun _ : Fin 1 => (1 : ℝ))).add
    ((PiecewiseLinear.proj c₁).smul (-1))).maxPL (PiecewiseLinear.proj c₂)

private theorem eval_impCoordPL (r : ℕ) (c₁ c₂ : Fin r) (x : Fin r → ℝ) :
    (impCoordPL r c₁ c₂).eval x 0 = max (1 - x c₁) (x c₂) := by
  simp only [impCoordPL, eval_maxPL, eval_add, eval_const, eval_smul, eval_proj,
    neg_one_mul, sub_eq_add_neg]

private theorem max_sub_indR (P Q : Prop) :
    max (1 - indR P) (indR Q) = indR (P → Q) := by
  classical by_cases hP : P <;> by_cases hQ : Q <;> simp [indR, hP, hQ]

private theorem compilePastLTL {α : Type*} {m : ℕ} (preds : Fin m → Set ℕ) (φ : PastLTLMod α)
    (hmon : φ.IsMonPast) (hpreds : ∀ U ∈ collectMonPreds φ, ∃ k : Fin m, preds k = U) :
    ∀ (r : ℕ) (cLet : α → Fin r) (cMon : Fin m → Fin r),
      ∃ (s : ℕ) (hrs : r ≤ s) (st : LayerStack r s) (out : Fin s),
        st.AllMode .futureMasked ∧
        ∀ (w : List α) (x : Fin (w.length + 1) → Fin r → ℝ),
          (∀ (i : Fin w.length) (a : α),
            x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cLet a) = indR (w[i] = a)) →
          (∀ (i : Fin w.length) (k : Fin m),
            x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cMon k) = indR (i.val ∈ preds k)) →
          (∀ (i : Fin (w.length + 1)) (c : Fin r),
            st.eval uhaRight x i (Fin.castLE hrs c) = x i c) ∧
          (∀ i : Fin w.length,
            st.eval uhaRight x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ out =
              indR (φ.eval w i)) := by
  induction φ with
  | letter a =>
    intro r cLet _
    exact ⟨r, le_rfl, .nil r, cLet a, by simp [LayerStack.allMode_nil], fun w x hL _ =>
      ⟨fun _ _ => rfl, fun i => by simpa [PastLTLMod.eval_letter] using hL i a⟩⟩
  | mon U =>
    intro r _ cMon
    obtain ⟨k, hk⟩ := hpreds U (by simp [collectMonPreds])
    exact ⟨r, le_rfl, .nil r, cMon k, by simp [LayerStack.allMode_nil], fun w x _ hM =>
      ⟨fun _ _ => rfl, fun i => by simpa [PastLTLMod.eval_mon, hk] using hM i k⟩⟩
  | falsum =>
    intro r _ _
    let f : PiecewiseLinear r (r + 1) :=
      (PiecewiseLinear.id r).prod (PiecewiseLinear.const (r := r) (fun _ : Fin 1 => (0 : ℝ)))
    let lay : AttentionLayer r (r + 1) :=
      { A := PiecewiseLinear.zero r r
        B := PiecewiseLinear.zero r r
        C := f.comp (PiecewiseLinear.fst r r) }
    refine ⟨r + 1, Nat.le_succ r, (LayerStack.nil r).snoc lay .futureMasked, Fin.last r,
      by simp [LayerStack.allMode_snoc, LayerStack.allMode_nil],
      fun w x _ _ => ⟨fun i c => ?_, fun i => ?_⟩⟩
    · have hcast : Fin.castLE (Nat.le_succ r) c = Fin.castAdd 1 c := Fin.ext rfl
      rw [hcast]
      simp only [LayerStack.eval_snoc, LayerStack.eval_nil, AttentionLayer.eval_futureMasked, lay,
        eval_comp, eval_fst, fstVec_appendVec, f, eval_prod, eval_id, eval_const, appendVec_castAdd]
    · simp only [LayerStack.eval_snoc, LayerStack.eval_nil, AttentionLayer.eval_futureMasked, lay,
        eval_comp, eval_fst, fstVec_appendVec, f, eval_prod, eval_const, PastLTLMod.eval_falsum,
        indR_of_false not_false]
      have hlast : Fin.last r = Fin.natAdd r (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast, appendVec_natAdd]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro r cLet cMon
    have hp₁ : ∀ U ∈ collectMonPreds φ₁, ∃ k, preds k = U := fun U hU =>
      hpreds U (by simp [collectMonPreds, hU])
    have hp₂ : ∀ U ∈ collectMonPreds φ₂, ∃ k, preds k = U := fun U hU =>
      hpreds U (by simp [collectMonPreds, hU])
    obtain ⟨r₁, h₁, st₁, c₁, hm₁, hspec₁⟩ := ih₁ hmon.1 hp₁ r cLet cMon
    obtain ⟨r₂, h₂, st₂, c₂, hm₂, hspec₂⟩ :=
      ih₂ hmon.2 hp₂ r₁ (Fin.castLE h₁ ∘ cLet) (Fin.castLE h₁ ∘ cMon)
    let c₁' : Fin r₂ := Fin.castLE h₂ c₁
    let f : PiecewiseLinear r₂ (r₂ + 1) := (PiecewiseLinear.id r₂).prod (impCoordPL r₂ c₁' c₂)
    let lay : AttentionLayer r₂ (r₂ + 1) :=
      { A := PiecewiseLinear.zero r₂ r₂
        B := PiecewiseLinear.zero r₂ r₂
        C := f.comp (PiecewiseLinear.fst r₂ r₂) }
    let st : LayerStack r (r₂ + 1) := (st₁.append st₂).snoc lay .futureMasked
    refine ⟨r₂ + 1, le_trans (le_trans h₁ h₂) (Nat.le_succ r₂), st, Fin.last r₂,
      by simp [st, LayerStack.allMode_snoc, hm₁.append hm₂], fun w x hL hM => ?_⟩
    obtain ⟨hpres₁, hout₁⟩ := hspec₁ w x hL hM
    let y₁ := st₁.eval uhaRight x
    obtain ⟨hpres₂, hout₂⟩ := hspec₂ w y₁
      (fun i a => (hpres₁ _ (cLet a)).trans (hL i a))
      (fun i k => (hpres₁ _ (cMon k)).trans (hM i k))
    let y₂ := st₂.eval uhaRight y₁
    have hev : ∀ i, st.eval uhaRight x i = f.eval (y₂ i) := fun i => by
      simp only [st, LayerStack.eval_snoc, LayerStack.eval_append, AttentionLayer.eval_futureMasked,
        lay, eval_comp, eval_fst, fstVec_appendVec, y₁, y₂]
    refine ⟨fun i c => ?_, fun i => ?_⟩
    · rw [hev i]
      have hcast : Fin.castLE (le_trans (le_trans h₁ h₂) (Nat.le_succ r₂)) c =
          Fin.castAdd 1 (Fin.castLE h₂ (Fin.castLE h₁ c)) := Fin.ext rfl
      rw [hcast]
      simp only [f, eval_prod, eval_id, appendVec_castAdd]
      exact (hpres₂ i (Fin.castLE h₁ c)).trans (hpres₁ i c)
    · rw [hev]
      have hlast : Fin.last r₂ = Fin.natAdd r₂ (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast]
      simp only [f, eval_prod, appendVec_natAdd, eval_impCoordPL]
      have hc1 : y₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c₁' = indR (φ₁.eval w i) :=
        (hpres₂ _ c₁).trans (hout₁ i)
      have hc2 : y₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c₂ = indR (φ₂.eval w i) :=
        hout₂ i
      rw [hc1, hc2, max_sub_indR]
      rfl
  | prev φ ih =>
    intro r cLet cMon
    obtain ⟨r₁, h₁, st₁, c₁, hm₁, hspec₁⟩ := ih hmon hpreds r cLet cMon
    let lay : AttentionLayer r₁ (r₁ + 1) :=
      { A := PiecewiseLinear.zero r₁ r₁
        B := PiecewiseLinear.zero r₁ r₁
        C := (PiecewiseLinear.fst r₁ r₁).prod
          ((PiecewiseLinear.proj c₁).comp (PiecewiseLinear.snd r₁ r₁)) }
    let st : LayerStack r (r₁ + 1) := st₁.snoc lay .futureMasked
    refine ⟨r₁ + 1, le_trans h₁ (Nat.le_succ r₁), st, Fin.last r₁,
      by simp [st, LayerStack.allMode_snoc, hm₁], fun w x hL hM => ?_⟩
    obtain ⟨hpres₁, hout₁⟩ := hspec₁ w x hL hM
    let y₁ := st₁.eval uhaRight x
    refine ⟨fun i c => ?_, fun i => ?_⟩
    · have hcast : Fin.castLE (le_trans h₁ (Nat.le_succ r₁)) c = Fin.castAdd 1 (Fin.castLE h₁ c) :=
        Fin.ext rfl
      rw [hcast]
      simp only [st, LayerStack.eval_snoc, AttentionLayer.eval_futureMasked, lay, eval_prod,
        eval_fst, fstVec_appendVec, appendVec_castAdd]
      exact hpres₁ i c
    · have hlast : Fin.last r₁ = Fin.natAdd r₁ (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast]
      simp only [st, LayerStack.eval_snoc, AttentionLayer.eval_futureMasked, lay, eval_prod,
        eval_comp, eval_proj, eval_snd, sndVec_appendVec, appendVec_natAdd, PastLTLMod.eval_prev]
      by_cases hi0 : i.val = 0
      · have hnot : ¬ ∃ h : 0 < i.val, φ.eval w ⟨i.val - 1, by omega⟩ := by
          rintro ⟨h, _⟩; omega
        rw [indR_of_false hnot]
        exact Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hsc : (fun j : Fin i.val =>
            lay.score (y₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (y₁ ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)) =
            fun _ : Fin i.val => (0 : ℝ) := by
          funext j; simp [AttentionLayer.score_eq_dot, lay]
        have hsum := sum_uhaRight_smul (fun _ : Fin i.val => (0 : ℝ))
          (fun j : Fin i.val => y₁ ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
          ⟨i.val - 1, by omega⟩ (fun _ => le_rfl)
          (fun j hj => absurd (Fin.lt_def.mp hj) (by dsimp only; omega))
        have hcoord := congrFun hsum c₁
        simp only [y₁] at hsc hcoord ⊢
        rw [hsc]
        change (∑ j : Fin i.val,
            uhaRight (fun _ : Fin i.val => (0 : ℝ)) j *
              st₁.eval uhaRight x ⟨j.val, _⟩ c₁) = _
        rw [hcoord]
        have hprev := hout₁ ⟨i.val - 1, by omega⟩
        simp only [hipos, exists_true_left]
        exact hprev
  | since φ₁ φ₂ ih₁ ih₂ =>
    intro r cLet cMon
    have hp₁ : ∀ U ∈ collectMonPreds φ₁, ∃ k, preds k = U := fun U hU =>
      hpreds U (by simp [collectMonPreds, hU])
    have hp₂ : ∀ U ∈ collectMonPreds φ₂, ∃ k, preds k = U := fun U hU =>
      hpreds U (by simp [collectMonPreds, hU])
    obtain ⟨r₁, h₁, st₁, c₁, hm₁, hspec₁⟩ := ih₁ hmon.1 hp₁ r cLet cMon
    obtain ⟨r₂, h₂, st₂, c₂, hm₂, hspec₂⟩ :=
      ih₂ hmon.2 hp₂ r₁ (Fin.castLE h₁ ∘ cLet) (Fin.castLE h₁ ∘ cMon)
    let c₁' : Fin r₂ := Fin.castLE h₂ c₁
    let lay : AttentionLayer r₂ (r₂ + 1) :=
      { A := PiecewiseLinear.const (r := r₂) (fun k => if k = c₁' then 1 else 0)
        B := (PiecewiseLinear.ofLinear (fun k (_ : Fin 1) =>
          if k = c₁' then (1 : ℝ) else 0)).comp (impCoordPL r₂ c₁' c₂)
        C := (PiecewiseLinear.fst r₂ r₂).prod
          ((PiecewiseLinear.proj c₂).comp (PiecewiseLinear.snd r₂ r₂)) }
    have hlay_score : ∀ u v : Fin r₂ → ℝ, lay.score u v = max (1 - v c₁') (v c₂) := by
      intro u v
      simp only [AttentionLayer.score_eq_dot, lay, dot_eq_sum, eval_const, eval_comp, eval_ofLinear,
        Fin.sum_univ_one, eval_impCoordPL]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let st : LayerStack r (r₂ + 1) := (st₁.append st₂).snoc lay .futureMasked
    refine ⟨r₂ + 1, le_trans (le_trans h₁ h₂) (Nat.le_succ r₂), st, Fin.last r₂,
      by simp [st, LayerStack.allMode_snoc, hm₁.append hm₂], fun w x hL hM => ?_⟩
    obtain ⟨hpres₁, hout₁⟩ := hspec₁ w x hL hM
    let y₁ := st₁.eval uhaRight x
    obtain ⟨hpres₂, hout₂⟩ := hspec₂ w y₁
      (fun i a => (hpres₁ _ (cLet a)).trans (hL i a))
      (fun i k => (hpres₁ _ (cMon k)).trans (hM i k))
    let y₂ := st₂.eval uhaRight y₁
    have hc1 : ∀ j : Fin w.length,
        y₂ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ c₁' = indR (φ₁.eval w j) := fun j =>
      (hpres₂ _ c₁).trans (hout₁ j)
    have hc2 : ∀ j : Fin w.length,
        y₂ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ c₂ = indR (φ₂.eval w j) := fun j =>
      hout₂ j
    refine ⟨fun i c => ?_, fun i => ?_⟩
    · have hcast : Fin.castLE (le_trans (le_trans h₁ h₂) (Nat.le_succ r₂)) c =
          Fin.castAdd 1 (Fin.castLE h₂ (Fin.castLE h₁ c)) := Fin.ext rfl
      rw [hcast]
      simp only [st, LayerStack.eval_snoc, LayerStack.eval_append, AttentionLayer.eval_futureMasked,
        lay, eval_prod, eval_fst, fstVec_appendVec, appendVec_castAdd]
      exact (hpres₂ i (Fin.castLE h₁ c)).trans (hpres₁ i c)
    · have hlast : Fin.last r₂ = Fin.natAdd r₂ (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast]
      simp only [st, LayerStack.eval_snoc, LayerStack.eval_append, AttentionLayer.eval_futureMasked,
        lay, eval_prod, eval_comp, eval_proj, eval_snd, sndVec_appendVec, appendVec_natAdd,
        PastLTLMod.eval_since]
      by_cases hi0 : i.val = 0
      · have hno : ¬ ∃ j : Fin w.length, j < i ∧ φ₂.eval w j ∧
            ∀ k : Fin w.length, j < k → k < i → φ₁.eval w k := by
          rintro ⟨j, hj, _⟩
          have := Fin.lt_def.mp hj; omega
        rw [indR_of_false hno]
        exact Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        let sc : Fin i.val → ℝ := fun j =>
          lay.score (y₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (y₂ ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
        have hsc_val : ∀ j : Fin i.val, sc j =
            indR (φ₁.eval w ⟨j.val, lt_trans j.isLt i.isLt⟩ →
              φ₂.eval w ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
          intro j
          dsimp only [sc]
          rw [hlay_score, hc1 ⟨j.val, lt_trans j.isLt i.isLt⟩,
            hc2 ⟨j.val, lt_trans j.isLt i.isLt⟩, max_sub_indR]
        obtain ⟨j₀, ⟨hmax, hright⟩, _⟩ := existsUnique_rightmost_max hipos sc
        have hsum := sum_uhaRight_smul sc
          (fun j : Fin i.val => y₂ ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
          j₀ hmax hright
        have hcoord := congrFun hsum c₂
        change (∑ j : Fin i.val, uhaRight sc j *
          y₂ ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩ c₂) = _
        rw [hcoord, hc2 ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩]
        suffices hiff : φ₂.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩ ↔
            ∃ j : Fin w.length, j < i ∧ φ₂.eval w j ∧
              ∀ k : Fin w.length, j < k → k < i → φ₁.eval w k by
          by_cases h : φ₂.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩
          · rw [indR_of_true h, indR_of_true (hiff.mp h)]
          · rw [indR_of_false h, indR_of_false (mt hiff.mpr h)]
        constructor
        · intro hφ₂
          refine ⟨⟨j₀.val, lt_trans j₀.isLt i.isLt⟩, Fin.lt_def.mpr j₀.isLt, hφ₂,
            fun k hjk hki => ?_⟩
          have hsc0 : sc j₀ = 1 := by rw [hsc_val, indR_of_true (fun _ => hφ₂)]
          have hlt_k : sc ⟨k.val, Fin.lt_def.mp hki⟩ < 1 :=
            hsc0 ▸ hright ⟨k.val, Fin.lt_def.mp hki⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hjk))
          rw [hsc_val] at hlt_k
          by_contra hnot
          have : indR (φ₁.eval w k → φ₂.eval w k) = 1 := indR_of_true (fun h1 => (hnot h1).elim)
          linarith
        · rintro ⟨j, hji, hjφ₂, hall⟩
          have hj_lt : j.val < i.val := Fin.lt_def.mp hji
          have hscj : sc ⟨j.val, hj_lt⟩ = 1 := by rw [hsc_val, indR_of_true (fun _ => hjφ₂)]
          have hsc0_ge : 1 ≤ sc j₀ := hscj ▸ hmax ⟨j.val, hj_lt⟩
          have hsc0_eq : sc j₀ = 1 := by
            rw [hsc_val] at hsc0_ge ⊢
            by_cases himp : φ₁.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩ →
                φ₂.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩
            · exact indR_of_true himp
            · rw [indR_of_false himp] at hsc0_ge; linarith
          by_contra hnot
          have hj₀_not1 : ¬ φ₁.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩ := by
            intro h1
            rw [hsc_val] at hsc0_eq
            have : indR (φ₁.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩ →
                φ₂.eval w ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩) = 0 :=
              indR_of_false (fun himp => hnot (himp h1))
            linarith
          rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
          · exact hj₀_not1 (hall ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩ (Fin.lt_def.mpr hlt)
              (Fin.lt_def.mpr j₀.isLt))
          · exact hnot (by convert hjφ₂ using 1; exact Fin.ext heq.symm)
          · have hlt_sc := hright ⟨j.val, hj_lt⟩ (Fin.lt_def.mpr hgt)
            linarith
  | modCount _ _ _ => exact hmon.elim

private theorem pastLTL_to_rightMaskedUHAT {α : Type*} [Finite α] (b : Bool) (φ : PastLTLMod α)
    (hmon : φ.IsMonPast) :
    ∃ (d s : ℕ) (T : Transformer α d s),
      T.layers.AllMode .futureMasked ∧ T.pe.HasFiniteImage ∧
      (φ.IsPurePast → T.pe = noPE d) ∧ T.accepts uhaRight = PastLTLMod.language b φ := by
  classical
  have := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let plist := collectMonPreds φ
  let m := plist.length
  let preds : Fin m → Set ℕ := fun k => plist[k]
  have hpreds : ∀ U ∈ collectMonPreds φ, ∃ k : Fin m, preds k = U := fun U hU => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hU
    exact ⟨⟨idx, hidx⟩, rfl⟩
  let nA := Fintype.card α
  let d := nA + 1 + m
  let cLet : α → Fin d := fun a => ⟨(e a).val, by omega⟩
  let cWord : Fin d := ⟨nA, by omega⟩
  let cMon : Fin m → Fin d := fun k => ⟨nA + 1 + k.val, by omega⟩
  obtain ⟨s, hds, st, out, hmode, hspec⟩ := compilePastLTL preds φ hmon hpreds d cLet cMon
  let cWord' : Fin s := Fin.castLE hds cWord
  let readoutPL : PiecewiseLinear (s + s) 1 :=
    if b then
      (((PiecewiseLinear.const (r := s) (fun _ : Fin 1 => (1 : ℝ))).add
        ((PiecewiseLinear.proj cWord').smul (-1))).add (PiecewiseLinear.proj out)).comp
        (PiecewiseLinear.snd s s)
    else
      (PiecewiseLinear.proj out).comp (PiecewiseLinear.snd s s)
  let finalLayer : AttentionLayer s 1 :=
    { A := PiecewiseLinear.zero s s
      B := PiecewiseLinear.zero s s
      C := readoutPL }
  let tokEm : Option α → Fin d → ℝ := fun tok c =>
    match tok with
    | some a => if c.val = (e a).val then 1 else if c.val = nA then 1 else 0
    | none => 0
  let pe : PositionEmbedding d := fun i _ c =>
    if h : nA + 1 ≤ c.val then
      if i ∈ preds ⟨c.val - (nA + 1), by omega⟩ then 1 else 0
    else 0
  let T : Transformer α d 1 :=
    { layers := st.snoc finalLayer .futureMasked
      tokenEm := tokEm
      pe := pe
      acceptVec := fun _ => 1 }
  refine ⟨d, 1, T, by simp [T, LayerStack.allMode_snoc, hmode], ?_, ?_, ?_⟩
  · -- Finite image of `pe`: subset of `{0, 1}^d`.
    refine (Set.Finite.pi (fun _ : Fin d => ({0, 1} : Set ℝ).toFinite)).subset ?_
    rintro v ⟨⟨i, N⟩, rfl⟩ c _
    dsimp only [Function.uncurry, T, pe]
    split_ifs <;> simp
  · -- When `φ.IsPurePast`, `m = 0`, so `pe = noPE d`.
    intro hpure
    have hm0 : m = 0 := by simp [m, plist, collectMonPreds_eq_nil_of_isPurePast hpure]
    funext i N c
    have hlt : c.val < nA + 1 := by omega
    have hnot : ¬ nA + 1 ≤ c.val := not_le.mpr hlt
    simp only [T, pe, noPE_eq_zero, Pi.zero_apply]
    exact dite_eq_right_iff.mpr fun h => (hnot h).elim
  · -- Language equality.
    ext w
    change 0 < dot T.acceptVec (T.eval uhaRight w (Fin.last w.length)) ↔
      if h : w.length = 0 then b = true else φ.eval w ⟨w.length - 1, by omega⟩
    have hL : ∀ (i : Fin w.length) (a : α),
        T.inputSeq w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cLet a) = indR (w[i] = a) := by
      intro i a
      have hi : i.val < w.length := i.isLt
      have hne1 : ¬ nA + 1 ≤ (cLet a).val := by dsimp only [cLet]; omega
      have hne2 : (cLet a).val ≠ nA := by dsimp only [cLet]; omega
      have heq : ((cLet a).val = (e (w[i.val]'hi)).val) ↔ w[i] = a := by
        dsimp only [cLet]
        constructor
        · intro h; exact e.injective (Fin.ext h.symm)
        · intro h; rw [← h]; rfl
      simp only [Transformer.inputSeq_eq_add, T, tokEm, pe, hi, hne1, hne2, ↓reduceDIte, ↓reduceIte,
        add_zero, heq, indR]
    have hM : ∀ (i : Fin w.length) (k : Fin m),
        T.inputSeq w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (cMon k) =
          indR (i.val ∈ preds k) := by
      intro i k
      have hi : i.val < w.length := i.isLt
      have hge : nA + 1 ≤ (cMon k).val := by dsimp only [cMon]; omega
      have hne1 : (cMon k).val ≠ (e (w[i.val]'hi)).val := by dsimp only [cMon]; omega
      have hne2 : (cMon k).val ≠ nA := by dsimp only [cMon]; omega
      have hsub : (⟨(cMon k).val - (nA + 1), by omega⟩ : Fin m) = k :=
        Fin.ext (by dsimp only [cMon]; omega)
      simp only [Transformer.inputSeq_eq_add, T, tokEm, pe, hi, hge, hne1, hne2, hsub, ↓reduceDIte,
        ↓reduceIte, zero_add, indR]
    have hW : ∀ i : Fin w.length,
        T.inputSeq w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ cWord = 1 := by
      intro i
      have hi : i.val < w.length := i.isLt
      have hge : ¬ nA + 1 ≤ cWord.val := by dsimp only [cWord]; omega
      have hne1 : cWord.val ≠ (e (w[i.val]'hi)).val := by dsimp only [cWord]; omega
      simp only [Transformer.inputSeq_eq_add, T, tokEm, pe, hi, hge, hne1, ↓reduceDIte, ↓reduceIte,
        cWord, add_zero]
    obtain ⟨hpres, hout⟩ := hspec w (T.inputSeq w) hL hM
    have hdot : dot T.acceptVec (T.eval uhaRight w (Fin.last w.length)) =
        T.eval uhaRight w (Fin.last w.length) 0 := by
      simp [dot_eq_sum, T]
    rw [hdot]
    simp only [Transformer.eval_eq_layers, T, LayerStack.eval_snoc,
      AttentionLayer.eval_futureMasked, finalLayer]
    by_cases hw0 : w.length = 0
    · simp only [hw0, ↓reduceDIte]
      have hsum0 : (fun c : Fin s => ∑ j : Fin (Fin.last w.length).val,
          uhaRight (fun j' : Fin (Fin.last w.length).val =>
            finalLayer.score (st.eval uhaRight (T.inputSeq w) (Fin.last w.length))
              (st.eval uhaRight (T.inputSeq w)
                ⟨j'.val, lt_trans j'.isLt (Fin.last w.length).isLt⟩)) j *
            st.eval uhaRight (T.inputSeq w)
              ⟨j.val, lt_trans j.isLt (Fin.last w.length).isLt⟩ c) = 0 := by
        funext c
        exact Finset.sum_eq_zero fun j _ => (by have := j.isLt; simp [hw0] at this : False).elim
      change 0 < readoutPL.eval (appendVec _ (fun c : Fin s => ∑ j : Fin (Fin.last w.length).val,
          uhaRight (fun j' => finalLayer.score _ _) j *
            st.eval uhaRight (T.inputSeq w) ⟨j.val, _⟩ c)) 0 ↔ _
      rw [hsum0]
      cases b <;> simp [readoutPL]
    · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw0
      simp only [hw0, ↓reduceDIte]
      have hsc : (fun j : Fin (Fin.last w.length).val =>
          finalLayer.score (st.eval uhaRight (T.inputSeq w) (Fin.last w.length))
            (st.eval uhaRight (T.inputSeq w) ⟨j.val, lt_trans j.isLt (Fin.last w.length).isLt⟩)) =
          fun _ => (0 : ℝ) := by
        funext j; simp [AttentionLayer.score_eq_dot, finalLayer]
      have hsum := sum_uhaRight_smul (fun _ : Fin (Fin.last w.length).val => (0 : ℝ))
        (fun j : Fin (Fin.last w.length).val =>
          st.eval uhaRight (T.inputSeq w) ⟨j.val, lt_trans j.isLt (Fin.last w.length).isLt⟩)
        ⟨w.length - 1, by simp; omega⟩ (fun _ => le_rfl)
        (fun j hj => absurd (Fin.lt_def.mp hj) (by dsimp only; omega))
      change 0 < readoutPL.eval (appendVec _ (fun c => ∑ j : Fin (Fin.last w.length).val,
        uhaRight (fun j' => finalLayer.score _ _) j *
          st.eval uhaRight (T.inputSeq w) ⟨j.val, _⟩ c)) 0 ↔ _
      rw [hsc, hsum]
      have hcw : st.eval uhaRight (T.inputSeq w) ⟨w.length - 1, by omega⟩ cWord' = 1 :=
        (hpres ⟨w.length - 1, by omega⟩ cWord).trans (hW ⟨w.length - 1, by omega⟩)
      have hco : st.eval uhaRight (T.inputSeq w) ⟨w.length - 1, by omega⟩ out =
          indR (φ.eval w ⟨w.length - 1, by omega⟩) :=
        hout ⟨w.length - 1, by omega⟩
      cases b
      · simp only [readoutPL, Bool.false_eq_true, ↓reduceIte, eval_comp, eval_proj, eval_snd,
          sndVec_appendVec]
        rw [hco]
        by_cases hφ : φ.eval w ⟨w.length - 1, by omega⟩
        · rw [indR_of_true hφ]; simp [hφ]
        · rw [indR_of_false hφ]; simp [hφ]
      · simp only [readoutPL, ↓reduceIte, eval_comp, eval_add, eval_const, eval_smul, eval_proj,
          eval_snd, sndVec_appendVec, neg_one_mul]
        rw [hcw, hco]
        by_cases hφ : φ.eval w ⟨w.length - 1, by omega⟩
        · rw [indR_of_true hφ]; simp [hφ]
        · rw [indR_of_false hφ]; simp [hφ]

/-- Every monadic Past-LTL language over a finite alphabet is recognized by a strict-future-masked
rightmost UHAT with finite-image PEs. -/
theorem monPastDefinable_imp_rightMaskedUHAT_finitePE {α : Type*} [Finite α] {L : Language α}
    (h : MonPastDefinable L) : InRightMaskedUHAT_FinitePE L := by
  obtain ⟨b, φ, hmon, rfl⟩ := h
  obtain ⟨d, s, T, hmode, hfin, _, hacc⟩ := pastLTL_to_rightMaskedUHAT b φ hmon
  exact ⟨d, s, T, hmode, hfin, hacc⟩

/-- Every pure Past-LTL language over a finite alphabet is recognized by a strict-future-masked
rightmost NoPE-UHAT. -/
theorem purePastDefinable_imp_rightMaskedNoPE_UHAT {α : Type*} [Finite α] {L : Language α}
    (h : PurePastDefinable L) : InRightMaskedNoPE_UHAT L := by
  obtain ⟨b, φ, hpure, rfl⟩ := h
  have hmon : φ.IsMonPast := by
    induction φ with
    | letter _ | falsum => trivial
    | mon _ | modCount _ _ _ => exact hpure.elim
    | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hpure.1, ih₂ hpure.2⟩
    | prev _ ih => exact ih hpure
    | since _ _ ih₁ ih₂ => exact ⟨ih₁ hpure.1, ih₂ hpure.2⟩
  obtain ⟨d, s, T, hmode, _, hnope, hacc⟩ := pastLTL_to_rightMaskedUHAT b φ hmon
  exact ⟨d, s, T, hmode, hnope hpure, hacc⟩

/-- **Theorem 2 (`main.tex:524-529`), masked finite-image PE part**: `FO[Mon]` is expressible by
strict-future-masked rightmost UHATs with finite-image PEs. -/
theorem foMon_subset_rightMaskedUHAT_finitePE {α : Type} [Finite α] {L : Language α}
    (h : FOMonDefinable L) : InRightMaskedUHAT_FinitePE L :=
  monPastDefinable_imp_rightMaskedUHAT_finitePE (foMonDefinable_imp_monPastDefinable h)

/-- **Theorem 2 (`main.tex:524-529`), unmasked UHAT+PE part**: `FO[Mon]` is expressible by
unmasked leftmost UHATs with PEs. -/
theorem foMon_subset_uhat_PE {α : Type} [Finite α] {L : Language α}
    (h : FOMonDefinable L) : InUHAT_PE L := by
  obtain ⟨d, s, T, hmode, _, hacc⟩ := foMon_subset_rightMaskedUHAT_finitePE h
  exact rightMaskedUHAT_PE_subset_uhat_PE ⟨d, s, T, hmode, hacc⟩

/-- Every `FO[<]`-definable language over a finite alphabet is expressible by a rightmost masked
NoPE-UHAT. -/
theorem foDefinable_imp_rightMaskedNoPE_UHAT {α : Type*} [Finite α] {L : Language α}
    (h : FODefinable L) : InRightMaskedNoPE_UHAT L :=
  purePastDefinable_imp_rightMaskedNoPE_UHAT (foDefinable_imp_purePastDefinable h)

/-! ### Part 2: Masked NoPE-UHAT → Pure Past-LTL → `FO[<]` -/

private def noPEInput {α : Type*} {d : ℕ} (tokEm : Option α → Fin d → ℝ) (w : List α) :
    Fin (w.length + 1) → Fin d → ℝ :=
  fun i => tokEm (if h : i.val < w.length then some (w[i.val]'h) else none)

private theorem noPEInput_eq_inputSeq {α : Type*} {d s : ℕ} (T : Transformer α d s)
    (hnope : T.pe = noPE d) (w : List α) :
    noPEInput T.tokenEm w = T.inputSeq w := by
  funext i c
  simp [noPEInput, Transformer.inputSeq_eq_add, hnope, noPE_eq_zero]

private theorem eval_allList_pure {α : Type*} (l : List (PastLTLMod α))
    (hl : ∀ φ ∈ l, φ.IsPurePast) : (allList l).IsPurePast :=
  IsAllowed.allList (b := false) hl

private theorem eval_allList_map {α β : Type*} (w : List α) (l : List β)
    (f : β → PastLTLMod α) (i : Fin w.length) :
    (allList (l.map f)).eval w i ↔ ∀ x ∈ l, (f x).eval w i := by
  simp [eval_allList]

private noncomputable def uhaWeight (isRight : Bool) : WeightNormalizer :=
  fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)

private theorem maskedNoPE_stack_purePast {α : Type*} [Finite α] (isRight : Bool) {d s : ℕ}
    (tokEm : Option α → Fin d → ℝ) (st : LayerStack d s) (hmode : st.AllMode .futureMasked) :
    ∃ (V Veos : Finset (Fin s → ℝ)) (φV φEos : (Fin s → ℝ) → PastLTLMod α)
      (eosEmpty : Fin s → ℝ),
      (∀ v, (φV v).IsPurePast) ∧ (∀ v, (φEos v).IsPurePast) ∧
      (st.eval (uhaWeight isRight) (noPEInput tokEm []) (Fin.last 0) = eosEmpty) ∧
      (∀ (w : List α) (i : Fin w.length),
        st.eval (uhaWeight isRight) (noPEInput tokEm w) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ V ∧
        ∀ v, (φV v).eval w i ↔
          st.eval (uhaWeight isRight) (noPEInput tokEm w) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = v) ∧
      (∀ (w : List α) (hw : 0 < w.length),
        st.eval (uhaWeight isRight) (noPEInput tokEm w) (Fin.last w.length) ∈ Veos ∧
        ∀ v, (φEos v).eval w ⟨w.length - 1, by omega⟩ ↔
          st.eval (uhaWeight isRight) (noPEInput tokEm w) (Fin.last w.length) = v) := by
  classical
  have := Fintype.ofFinite α
  let wt : WeightNormalizer := uhaWeight isRight
  change ∃ (V Veos : Finset (Fin s → ℝ)) (φV φEos : (Fin s → ℝ) → PastLTLMod α)
      (eosEmpty : Fin s → ℝ),
      (∀ v, (φV v).IsPurePast) ∧ (∀ v, (φEos v).IsPurePast) ∧
      (st.eval wt (noPEInput tokEm []) (Fin.last 0) = eosEmpty) ∧
      (∀ (w : List α) (i : Fin w.length),
        st.eval wt (noPEInput tokEm w) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ V ∧
        ∀ v, (φV v).eval w i ↔
          st.eval wt (noPEInput tokEm w) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = v) ∧
      (∀ (w : List α) (hw : 0 < w.length),
        st.eval wt (noPEInput tokEm w) (Fin.last w.length) ∈ Veos ∧
        ∀ v, (φEos v).eval w ⟨w.length - 1, by omega⟩ ↔
          st.eval wt (noPEInput tokEm w) (Fin.last w.length) = v)
  induction st with
  | nil =>
    let V : Finset (Fin d → ℝ) := Finset.univ.image (fun a : α => tokEm (some a))
    let Veos : Finset (Fin d → ℝ) := {tokEm none}
    let φV (v : Fin d → ℝ) : PastLTLMod α :=
      PastLTLMod.anyList ((Finset.univ.filter (fun a : α => tokEm (some a) = v)).toList.map
        PastLTLMod.letter)
    let φEos (v : Fin d → ℝ) : PastLTLMod α :=
      if v = tokEm none then PastLTLMod.top else .falsum
    refine ⟨V, Veos, φV, φEos, tokEm none, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact IsAllowed.anyList (b := false) fun χ hχ => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hχ; trivial
    · intro v; dsimp only [φEos]; split_ifs
      · exact IsAllowed.top false
      · trivial
    · simp [noPEInput]
    · intro w i
      refine ⟨Finset.mem_image.mpr ⟨w[i], Finset.mem_univ _, by simp [noPEInput, i.isLt]⟩,
        fun v => ?_⟩
      simp only [φV, eval_anyList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_exists_and_eq_and, PastLTLMod.eval_letter,
        LayerStack.eval_nil, noPEInput, i.isLt, ↓reduceDIte]
      exact ⟨fun ⟨a, hav, hwa⟩ => by change tokEm (some w[i]) = v; rw [hwa, hav],
        fun heq => ⟨w[i], heq, rfl⟩⟩
    · intro w hw
      refine ⟨Finset.mem_singleton.mpr (by simp [noPEInput]), fun v => ?_⟩
      dsimp only [φEos]
      simp only [LayerStack.eval_nil, noPEInput, Fin.val_last, lt_irrefl, ↓reduceDIte]
      split_ifs with hv
      · simp [hv]
      · simp [PastLTLMod.eval_falsum, Ne.symm hv]
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    rcases hmode with ⟨hpmode, rfl⟩
    obtain ⟨V, Veos, φV, φEos, eos0, hφV_p, hφEos_p, heos0, hVspec, hEosspec⟩ := ih hpmode
    let outOp (u : Fin _ → ℝ) (ov : Option (Fin _ → ℝ)) :=
      lay.C.eval (appendVec u (ov.elim 0 id))
    let V' := (V ×ˢ (insert none (V.image some))).image (fun p => outOp p.1 p.2)
    let Veos' := (Veos ×ˢ V).image (fun p => outOp p.1 (some p.2))
    let noHigher (u v : Fin _ → ℝ) : PastLTLMod α :=
      allList ((V.filter (fun v' => lay.score u v < lay.score u v')).toList.map fun v' =>
        PastLTLMod.not (PastLTLMod.once (φV v')))
    let geList (u v : Fin _ → ℝ) : List (PastLTLMod α) :=
      (V.filter (fun v' => lay.score u v ≤ lay.score u v')).toList.map fun v' =>
        PastLTLMod.not (φV v')
    let winPast (u v : Fin _ → ℝ) : PastLTLMod α :=
      if isRight then
        PastLTLMod.and (noHigher u v) (.since (allList (geList u v)) (φV v))
      else
        PastLTLMod.and (noHigher u v)
          (PastLTLMod.once (PastLTLMod.and (φV v)
            (allList ((V.filter (fun v' => lay.score u v ≤ lay.score u v')).toList.map fun v' =>
              PastLTLMod.not (PastLTLMod.once (φV v'))))))
    let matchPair (u : Fin _ → ℝ) (ov : Option (Fin _ → ℝ)) : PastLTLMod α :=
      match ov with
      | none => PastLTLMod.and (φV u) (PastLTLMod.not (PastLTLMod.once PastLTLMod.top))
      | some v => PastLTLMod.and (φV u) (winPast u v)
    let φV' (z : Fin _ → ℝ) : PastLTLMod α :=
      PastLTLMod.anyList
        (((V ×ˢ (insert none (V.image some))).filter (fun p => outOp p.1 p.2 = z)).toList.map
          fun p => matchPair p.1 p.2)
    let noHigherLe (u v : Fin _ → ℝ) : PastLTLMod α :=
      allList ((V.filter (fun v' => lay.score u v < lay.score u v')).toList.map fun v' =>
        PastLTLMod.not (PastLTLMod.or (φV v') (PastLTLMod.once (φV v'))))
    let winLe (u v : Fin _ → ℝ) : PastLTLMod α :=
      if isRight then
        PastLTLMod.and (noHigherLe u v)
          (PastLTLMod.or (φV v)
            (PastLTLMod.and (allList (geList u v)) (.since (allList (geList u v)) (φV v))))
      else
        let firstAtV := PastLTLMod.and (φV v)
          (allList ((V.filter (fun v' => lay.score u v ≤ lay.score u v')).toList.map fun v' =>
            PastLTLMod.not (PastLTLMod.once (φV v'))))
        PastLTLMod.and (noHigherLe u v) (PastLTLMod.or firstAtV (PastLTLMod.once firstAtV))
    let φEos' (z : Fin _ → ℝ) : PastLTLMod α :=
      PastLTLMod.anyList
        (((Veos ×ˢ V).filter (fun p => outOp p.1 (some p.2) = z)).toList.map fun p =>
          PastLTLMod.and (φEos p.1) (winLe p.1 p.2))
    have hnoH_p : ∀ u v, (noHigher u v).IsPurePast := fun u v =>
      eval_allList_pure _ fun χ hχ => by
        obtain ⟨v', _, rfl⟩ := List.mem_map.mp hχ
        exact IsAllowed.not (b := false) (IsAllowed.once (b := false) (hφV_p v'))
    have hge_p : ∀ u v, (allList (geList u v)).IsPurePast := fun u v =>
      eval_allList_pure _ fun χ hχ => by
        obtain ⟨v', _, rfl⟩ := List.mem_map.mp hχ
        exact IsAllowed.not (b := false) (hφV_p v')
    have hnoHLe_p : ∀ u v, (noHigherLe u v).IsPurePast := fun u v =>
      eval_allList_pure _ fun χ hχ => by
        obtain ⟨v', _, rfl⟩ := List.mem_map.mp hχ
        exact IsAllowed.not (b := false) (IsAllowed.or (b := false) (hφV_p v')
          (IsAllowed.once (b := false) (hφV_p v')))
    have hwinP_p : ∀ u v, (winPast u v).IsPurePast := fun u v => by
      dsimp only [winPast]; split_ifs
      · exact IsAllowed.and (b := false) (hnoH_p u v) ⟨hge_p u v, hφV_p v⟩
      · refine IsAllowed.and (b := false) (hnoH_p u v)
          (IsAllowed.once (b := false) (IsAllowed.and (b := false) (hφV_p v) ?_))
        exact eval_allList_pure _ fun χ hχ => by
          obtain ⟨v', _, rfl⟩ := List.mem_map.mp hχ
          exact IsAllowed.not (b := false) (IsAllowed.once (b := false) (hφV_p v'))
    have hwinLe_p : ∀ u v, (winLe u v).IsPurePast := fun u v => by
      dsimp only [winLe]; split_ifs
      · exact IsAllowed.and (b := false) (hnoHLe_p u v) (IsAllowed.or (b := false) (hφV_p v)
          (IsAllowed.and (b := false) (hge_p u v) ⟨hge_p u v, hφV_p v⟩))
      · have hfa : (PastLTLMod.and (φV v)
            (allList ((V.filter (fun v' => lay.score u v ≤ lay.score u v')).toList.map fun v' =>
              PastLTLMod.not (PastLTLMod.once (φV v'))))).IsPurePast :=
          IsAllowed.and (b := false) (hφV_p v) (eval_allList_pure _ fun χ hχ => by
            obtain ⟨v', _, rfl⟩ := List.mem_map.mp hχ
            exact IsAllowed.not (b := false) (IsAllowed.once (b := false) (hφV_p v')))
        exact IsAllowed.and (b := false) (hnoHLe_p u v)
          (IsAllowed.or (b := false) hfa (IsAllowed.once (b := false) hfa))
    refine ⟨V', Veos', φV', φEos', outOp eos0 none, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      refine IsAllowed.anyList (b := false) fun χ hχ => ?_
      obtain ⟨⟨u, ov⟩, _, rfl⟩ := List.mem_map.mp hχ
      dsimp only [matchPair]
      cases ov with
      | none =>
        exact IsAllowed.and (b := false) (hφV_p u)
          (IsAllowed.not (b := false) (IsAllowed.once (b := false) (IsAllowed.top false)))
      | some v => exact IsAllowed.and (b := false) (hφV_p u) (hwinP_p u v)
    · intro z
      refine IsAllowed.anyList (b := false) fun χ hχ => ?_
      obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hχ
      exact IsAllowed.and (b := false) (hφEos_p u) (hwinLe_p u v)
    · rw [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
      dsimp only [outOp, Option.elim]
      rw [heos0]
      congr 1
    · -- Word-position correctness for `snoc`.
      intro w i
      let x := prev.eval wt (noPEInput tokEm w)
      have hxiV : x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ V := (hVspec w i).1
      have hxV : ∀ j : Fin w.length, x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∈ V :=
        fun j => (hVspec w j).1
      have hφx : ∀ (j : Fin w.length) (v : Fin _ → ℝ),
          (φV v).eval w j ↔ x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v := fun j v => (hVspec w j).2 v
      have hwin_iff : ∀ (u v : Fin _ → ℝ), (winPast u v).eval w i ↔
          ∃ (hipos : 0 < i.val) (j₀ : Fin i.val),
            x ⟨j₀.val, Nat.lt_succ_of_lt (lt_trans j₀.isLt i.isLt)⟩ = v ∧
            (∀ j : Fin i.val,
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩) ≤
                lay.score u v) ∧
            (∀ j : Fin i.val, (if isRight then j₀ < j else j < j₀) →
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩) <
                lay.score u v) := by
        intro u v
        have hnoH_iff : (noHigher u v).eval w i ↔
            ∀ j : Fin i.val,
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩) ≤
                lay.score u v := by
          simp only [noHigher, eval_allList_map, Finset.mem_toList, Finset.mem_filter,
            and_imp, eval_not, eval_once, not_exists, not_and]
          constructor
          · intro h j
            by_contra hgt; push Not at hgt
            let jf : Fin w.length := ⟨j.val, lt_trans j.isLt i.isLt⟩
            exact h (x ⟨j.val, Nat.lt_succ_of_lt jf.isLt⟩) (hxV jf) hgt jf
              (Fin.lt_def.mpr j.isLt) ((hφx jf _).mpr rfl)
          · rintro h v' _ hlt j hji hjv
            have hle := h ⟨j.val, Fin.lt_def.mp hji⟩
            rw [(hφx j v').mp hjv] at hle; linarith
        cases isRight with
        | true =>
          simp only [winPast, ↓reduceIte, eval_and, hnoH_iff, PastLTLMod.eval_since, geList,
            eval_allList_map, Finset.mem_toList, Finset.mem_filter, and_imp, eval_not]
          constructor
          · rintro ⟨hmax, j, hji, hjv, hall⟩
            have hjlt : j.val < i.val := Fin.lt_def.mp hji
            refine ⟨Nat.pos_of_ne_zero (by omega), ⟨j.val, hjlt⟩, (hφx j v).mp hjv, hmax,
              fun k hjk => ?_⟩
            by_contra hge; push Not at hge
            let kf : Fin w.length := ⟨k.val, lt_trans k.isLt i.isLt⟩
            exact hall kf (Fin.lt_def.mpr (Fin.lt_def.mp hjk)) (Fin.lt_def.mpr k.isLt)
              (x ⟨k.val, Nat.lt_succ_of_lt kf.isLt⟩) (hxV kf) hge ((hφx kf _).mpr rfl)
          · rintro ⟨_, j₀, hj₀v, hmax, hright⟩
            refine ⟨hmax, ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩, Fin.lt_def.mpr j₀.isLt,
              (hφx _ v).mpr hj₀v, fun k hjk hki v' _ hle hkv => ?_⟩
            have hlt := hright ⟨k.val, Fin.lt_def.mp hki⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hjk))
            rw [(hφx k v').mp hkv] at hlt; linarith
        | false =>
          simp only [winPast, Bool.false_eq_true, ↓reduceIte, eval_and, hnoH_iff, eval_once,
            eval_allList_map, Finset.mem_toList, Finset.mem_filter, and_imp, eval_not,
            not_exists, not_and]
          constructor
          · rintro ⟨hmax, j, hji, hjv, hnone⟩
            have hjlt : j.val < i.val := Fin.lt_def.mp hji
            refine ⟨Nat.pos_of_ne_zero (by omega), ⟨j.val, hjlt⟩, (hφx j v).mp hjv, hmax,
              fun k hkj => ?_⟩
            by_contra hge; push Not at hge
            let kf : Fin w.length := ⟨k.val, lt_trans k.isLt i.isLt⟩
            exact hnone (x ⟨k.val, Nat.lt_succ_of_lt kf.isLt⟩) (hxV kf) hge kf
              (Fin.lt_def.mpr (Fin.lt_def.mp hkj)) ((hφx kf _).mpr rfl)
          · rintro ⟨_, j₀, hj₀v, hmax, hleft⟩
            refine ⟨hmax, ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩, Fin.lt_def.mpr j₀.isLt,
              (hφx _ v).mpr hj₀v, fun v' _ hle k hkj hkv => ?_⟩
            have hlt := hleft ⟨k.val, lt_trans (Fin.lt_def.mp hkj) j₀.isLt⟩
              (Fin.lt_def.mpr (Fin.lt_def.mp hkj))
            rw [(hφx k v').mp hkv] at hlt; linarith
      have hstep : ∃ ov : Option (Fin _ → ℝ), ov ∈ insert none (V.image some) ∧
          (lay.eval wt .futureMasked x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
            outOp (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ov) ∧
          (matchPair (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ov).eval w i := by
        by_cases hi0 : i.val = 0
        · refine ⟨none, Finset.mem_insert_self _ _, ?_, ?_⟩
          · simp only [AttentionLayer.eval_futureMasked, outOp, Option.elim]
            congr 1; congr 1; funext c
            exact Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
          · simp only [matchPair, eval_and, hφx, eval_not, eval_once, eval_top, and_true,
              not_exists, true_and]
            intro j hj; have := Fin.lt_def.mp hj; omega
        · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
          let sc : Fin i.val → ℝ := fun j =>
            lay.score (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
          cases isRight with
          | true =>
            obtain ⟨j₀, ⟨hmax, hright⟩, _⟩ := existsUnique_rightmost_max hipos sc
            let v₀ := x ⟨j₀.val, Nat.lt_succ_of_lt (lt_trans j₀.isLt i.isLt)⟩
            refine ⟨some v₀, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (hxV ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩)), ?_, ?_⟩
            · have hsum := sum_uhaRight_smul sc
                (fun j : Fin i.val => x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
                j₀ hmax hright
              rw [AttentionLayer.eval_futureMasked]
              dsimp only [outOp, Option.elim, _root_.id]
              exact congrArg (fun z => lay.C.eval (appendVec _ z)) hsum
            · simp only [matchPair, eval_and, hφx, true_and]
              exact (hwin_iff _ v₀).mpr ⟨hipos, j₀, rfl, hmax, hright⟩
          | false =>
            obtain ⟨j₀, ⟨hmax, hleft⟩, _⟩ := existsUnique_leftmost_max hipos sc
            let v₀ := x ⟨j₀.val, Nat.lt_succ_of_lt (lt_trans j₀.isLt i.isLt)⟩
            refine ⟨some v₀, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (hxV ⟨j₀.val, lt_trans j₀.isLt i.isLt⟩)), ?_, ?_⟩
            · have hsum := sum_uhaLeft_smul sc
                (fun j : Fin i.val => x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
                j₀ hmax hleft
              rw [AttentionLayer.eval_futureMasked]
              dsimp only [outOp, Option.elim, _root_.id]
              exact congrArg (fun z => lay.C.eval (appendVec _ z)) hsum
            · simp only [matchPair, eval_and, hφx, true_and]
              exact (hwin_iff _ v₀).mpr ⟨hipos, j₀, rfl, hmax, hleft⟩
      obtain ⟨ov₀, hov₀_mem, heq_out, hmp₀⟩ := hstep
      refine ⟨?_, fun z => ?_⟩
      · rw [LayerStack.eval_snoc, heq_out]
        exact Finset.mem_image.mpr ⟨(x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ov₀),
          Finset.mem_product.mpr ⟨hxiV, hov₀_mem⟩, rfl⟩
      · simp only [φV', eval_anyList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_product, exists_exists_and_eq_and, LayerStack.eval_snoc]
        constructor
        · rintro ⟨⟨u, ov⟩, ⟨⟨_, _⟩, houtz⟩, hmp⟩
          cases ov with
          | none =>
            obtain ⟨hu, hno⟩ := (eval_and w _ _ i).mp hmp
            have hueq : x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u := (hφx i u).mp hu
            have hi0 : i.val = 0 := by
              by_contra hne
              have hwpos : 0 < w.length := lt_of_le_of_lt (Nat.zero_le _) i.isLt
              exact hno ((eval_once w .top i).mpr
                ⟨⟨0, hwpos⟩, Fin.lt_def.mpr (Nat.pos_of_ne_zero hne), eval_top w _⟩)
            rw [← houtz, ← hueq]
            simp only [AttentionLayer.eval_futureMasked, outOp, Option.elim]
            congr 1; congr 1; funext c
            exact Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
          | some v =>
            obtain ⟨hu, hwin⟩ := (eval_and w _ _ i).mp hmp
            have hueq : x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u := (hφx i u).mp hu
            obtain ⟨_, j₀, hj₀v, hmax, htie⟩ := (hwin_iff u v).mp hwin
            rw [← houtz, ← hueq]
            rw [← hueq] at hmax htie
            cases isRight with
            | true =>
              have hsum := sum_uhaRight_smul
                (fun j : Fin i.val => lay.score (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩))
                (fun j : Fin i.val => x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
                j₀ (fun j => by simpa [hj₀v] using hmax j)
                (fun j hj => by simpa [hj₀v] using htie j hj)
              rw [AttentionLayer.eval_futureMasked]
              dsimp only [outOp, Option.elim, _root_.id]
              exact congrArg (fun z => lay.C.eval (appendVec _ z)) (hsum.trans hj₀v)
            | false =>
              have hsum := sum_uhaLeft_smul
                (fun j : Fin i.val => lay.score (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩))
                (fun j : Fin i.val => x ⟨j.val, Nat.lt_succ_of_lt (lt_trans j.isLt i.isLt)⟩)
                j₀ (fun j => by simpa [hj₀v] using hmax j)
                (fun j hj => by simpa [hj₀v] using htie j hj)
              rw [AttentionLayer.eval_futureMasked]
              dsimp only [outOp, Option.elim, _root_.id]
              exact congrArg (fun z => lay.C.eval (appendVec _ z)) (hsum.trans hj₀v)
        · intro heqz
          exact ⟨(x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ov₀),
            ⟨⟨hxiV, hov₀_mem⟩, heq_out.symm.trans heqz⟩, hmp₀⟩
    · -- `EOS` correctness on nonempty `w` for `snoc`.
      intro w hw
      let x := prev.eval wt (noPEInput tokEm w)
      let ilast : Fin w.length := ⟨w.length - 1, by omega⟩
      have hxV : ∀ j : Fin w.length, x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∈ V :=
        fun j => (hVspec w j).1
      have hφx : ∀ (j : Fin w.length) (v : Fin _ → ℝ),
          (φV v).eval w j ↔ x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v := fun j v => (hVspec w j).2 v
      have heosV : x (Fin.last w.length) ∈ Veos := (hEosspec w hw).1
      have hφeos : ∀ u, (φEos u).eval w ilast ↔ x (Fin.last w.length) = u :=
        fun u => (hEosspec w hw).2 u
      have hwinLe_iff : ∀ (u v : Fin _ → ℝ), (winLe u v).eval w ilast ↔
          ∃ j₀ : Fin w.length,
            x ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩ = v ∧
            (∀ j : Fin w.length,
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ≤ lay.score u v) ∧
            (∀ j : Fin w.length, (if isRight then j₀ < j else j < j₀) →
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) < lay.score u v) := by
        intro u v
        have hnoHLe_iff : (noHigherLe u v).eval w ilast ↔
            ∀ j : Fin w.length,
              lay.score u (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ≤ lay.score u v := by
          simp only [noHigherLe, eval_allList_map, Finset.mem_toList, Finset.mem_filter,
            and_imp, eval_not, eval_or, eval_once, not_or, not_exists, not_and]
          constructor
          · intro h j
            by_contra hgt; push Not at hgt
            have h1 := h (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (hxV j) hgt
            rcases eq_or_lt_of_le (show j ≤ ilast from
                Fin.le_def.mpr (by dsimp only [ilast]; omega)) with rfl | hlt
            · exact h1.1 ((hφx ilast _).mpr rfl)
            · exact h1.2 j hlt ((hφx j _).mpr rfl)
          · rintro h v' _ hlt
            refine ⟨fun hv => ?_, fun j _ hjv => ?_⟩
            · have := h ilast; rw [(hφx ilast v').mp hv] at this; linarith
            · have := h j; rw [(hφx j v').mp hjv] at this; linarith
        cases isRight with
        | true =>
          simp only [winLe, ↓reduceIte, eval_and, hnoHLe_iff, eval_or, PastLTLMod.eval_since,
            geList, eval_allList_map, Finset.mem_toList, Finset.mem_filter, and_imp, eval_not]
          constructor
          · rintro ⟨hmax, hlast | ⟨hlast_lt, j, hji, hjv, hall⟩⟩
            · refine ⟨ilast, (hφx ilast v).mp hlast, hmax, fun k hk => ?_⟩
              have := Fin.lt_def.mp hk; dsimp only [ilast] at this; omega
            · refine ⟨j, (hφx j v).mp hjv, hmax, fun k hjk => ?_⟩
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le (show k ≤ ilast from
                  Fin.le_def.mpr (by dsimp only [ilast]; omega)) with rfl | hki
              · exact hlast_lt (x ⟨ilast.val, Nat.lt_succ_of_lt ilast.isLt⟩) (hxV ilast) hge
                  ((hφx ilast _).mpr rfl)
              · exact hall k hjk hki (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (hxV k) hge
                  ((hφx k _).mpr rfl)
          · rintro ⟨j₀, hj₀v, hmax, hright⟩
            refine ⟨hmax, ?_⟩
            rcases eq_or_lt_of_le (show j₀ ≤ ilast from
                Fin.le_def.mpr (by dsimp only [ilast]; omega)) with rfl | hj₀_lt
            · exact Or.inl ((hφx ilast v).mpr hj₀v)
            · refine Or.inr ⟨fun v' _ hle hv' => ?_, j₀, hj₀_lt, (hφx j₀ v).mpr hj₀v,
                fun k hjk _ v' _ hle hkv => ?_⟩
              · have := hright ilast hj₀_lt; rw [(hφx ilast v').mp hv'] at this; linarith
              · have := hright k hjk; rw [(hφx k v').mp hkv] at this; linarith
        | false =>
          simp only [winLe, Bool.false_eq_true, ↓reduceIte, eval_and, hnoHLe_iff, eval_or,
            eval_once, eval_allList_map, Finset.mem_toList, Finset.mem_filter, and_imp,
            eval_not, not_exists, not_and]
          constructor
          · rintro ⟨hmax, ⟨hlv, hnone⟩ | ⟨j, _, hjv, hnone⟩⟩
            · refine ⟨ilast, (hφx ilast v).mp hlv, hmax, fun k hk => ?_⟩
              by_contra hge; push Not at hge
              exact hnone (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (hxV k) hge k hk
                ((hφx k _).mpr rfl)
            · refine ⟨j, (hφx j v).mp hjv, hmax, fun k hk => ?_⟩
              by_contra hge; push Not at hge
              exact hnone (x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (hxV k) hge k hk
                ((hφx k _).mpr rfl)
          · rintro ⟨j₀, hj₀v, hmax, hleft⟩
            refine ⟨hmax, ?_⟩
            rcases eq_or_lt_of_le (show j₀ ≤ ilast from
                Fin.le_def.mpr (by dsimp only [ilast]; omega)) with rfl | hj₀_lt
            · refine Or.inl ⟨(hφx ilast v).mpr hj₀v, fun v' _ hle k hk hkv => ?_⟩
              have := hleft k hk; rw [(hφx k v').mp hkv] at this; linarith
            · refine Or.inr ⟨j₀, hj₀_lt, (hφx j₀ v).mpr hj₀v, fun v' _ hle k hk hkv => ?_⟩
              have := hleft k hk; rw [(hφx k v').mp hkv] at this; linarith
      let sc : Fin w.length → ℝ := fun j =>
        lay.score (x (Fin.last w.length)) (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have hstepE : ∃ v₀ ∈ V,
          lay.eval wt .futureMasked x (Fin.last w.length) =
            outOp (x (Fin.last w.length)) (some v₀) ∧
          (winLe (x (Fin.last w.length)) v₀).eval w ilast := by
        cases isRight with
        | true =>
          obtain ⟨j₀, ⟨hmax, hright⟩, _⟩ := existsUnique_rightmost_max hw sc
          let v₀ := x ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩
          refine ⟨v₀, hxV j₀, ?_, (hwinLe_iff _ v₀).mpr ⟨j₀, rfl, hmax, hright⟩⟩
          have hsum := sum_uhaRight_smul sc
            (fun j : Fin w.length => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) j₀ hmax hright
          rw [AttentionLayer.eval_futureMasked]
          dsimp only [outOp, Option.elim, _root_.id, Fin.val_last]
          exact congrArg (fun z => lay.C.eval (appendVec _ z)) hsum
        | false =>
          obtain ⟨j₀, ⟨hmax, hleft⟩, _⟩ := existsUnique_leftmost_max hw sc
          let v₀ := x ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩
          refine ⟨v₀, hxV j₀, ?_, (hwinLe_iff _ v₀).mpr ⟨j₀, rfl, hmax, hleft⟩⟩
          have hsum := sum_uhaLeft_smul sc
            (fun j : Fin w.length => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) j₀ hmax hleft
          rw [AttentionLayer.eval_futureMasked]
          dsimp only [outOp, Option.elim, _root_.id, Fin.val_last]
          exact congrArg (fun z => lay.C.eval (appendVec _ z)) hsum
      obtain ⟨v₀, hv₀_mem, heq_e, hwin₀⟩ := hstepE
      refine ⟨?_, fun z => ?_⟩
      · rw [LayerStack.eval_snoc, heq_e]
        exact Finset.mem_image.mpr ⟨(x (Fin.last w.length), v₀),
          Finset.mem_product.mpr ⟨heosV, hv₀_mem⟩, rfl⟩
      · simp only [φEos', eval_anyList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_product, exists_exists_and_eq_and, eval_and, LayerStack.eval_snoc]
        constructor
        · rintro ⟨⟨u, v⟩, ⟨⟨_, _⟩, houtz⟩, hu, hwin⟩
          have hueq : x (Fin.last w.length) = u := (hφeos u).mp hu
          subst hueq
          obtain ⟨j₀, hj₀v, hmax, htie⟩ := (hwinLe_iff _ v).mp hwin
          rw [← houtz]
          cases isRight with
          | true =>
            have hsum := sum_uhaRight_smul sc
              (fun j : Fin w.length => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              j₀ (fun j => by simpa [sc, hj₀v] using hmax j)
              (fun j hj => by simpa [sc, hj₀v] using htie j hj)
            rw [AttentionLayer.eval_futureMasked]
            dsimp only [outOp, Option.elim, _root_.id, Fin.val_last]
            exact congrArg (fun z => lay.C.eval (appendVec _ z)) (hsum.trans hj₀v)
          | false =>
            have hsum := sum_uhaLeft_smul sc
              (fun j : Fin w.length => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              j₀ (fun j => by simpa [sc, hj₀v] using hmax j)
              (fun j hj => by simpa [sc, hj₀v] using htie j hj)
            rw [AttentionLayer.eval_futureMasked]
            dsimp only [outOp, Option.elim, _root_.id, Fin.val_last]
            exact congrArg (fun z => lay.C.eval (appendVec _ z)) (hsum.trans hj₀v)
        · intro heqz
          exact ⟨(x (Fin.last w.length), v₀),
            ⟨⟨heosV, hv₀_mem⟩, heq_e.symm.trans heqz⟩, (hφeos _).mpr rfl, hwin₀⟩

/-- Every strict-future-masked NoPE-UHAT (under either leftmost or rightmost tie-breaking)
recognizes a pure Past-LTL definable language. -/
theorem maskedNoPE_UHAT_imp_purePastDefinable {α : Type*} [Finite α] (isRight : Bool)
    {d s : ℕ} (T : Transformer α d s) (hmode : T.layers.AllMode .futureMasked)
    (hnope : T.pe = noPE d) :
    PurePastDefinable (T.accepts
      (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k))) := by
  classical
  obtain ⟨_, Veos, _, φEos, eos0, _, hφEos_p, heos0, _, hEosspec⟩ :=
    maskedNoPE_stack_purePast isRight T.tokenEm T.layers hmode
  let ψ : PastLTLMod α :=
    PastLTLMod.anyList ((Veos.filter (fun z => 0 < dot T.acceptVec z)).toList.map φEos)
  refine ⟨decide (0 < dot T.acceptVec eos0), ψ, ?_, ?_⟩
  · exact IsAllowed.anyList (b := false) fun χ hχ => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hχ; exact hφEos_p z
  · ext w
    change (if h0 : w.length = 0 then (decide (0 < dot T.acceptVec eos0) = true)
        else ψ.eval w ⟨w.length - 1, by omega⟩) ↔
      0 < dot T.acceptVec (T.layers.eval (uhaWeight isRight) (T.inputSeq w) (Fin.last w.length))
    rw [← noPEInput_eq_inputSeq T hnope w]
    cases w with
    | nil =>
      change (decide (0 < dot T.acceptVec eos0) = true) ↔
        0 < dot T.acceptVec (T.layers.eval (uhaWeight isRight)
          (noPEInput T.tokenEm []) (Fin.last 0))
      rw [heos0]; simp
    | cons a t =>
      have hwpos : 0 < (a :: t).length := Nat.succ_pos _
      have hwne : (a :: t).length ≠ 0 := hwpos.ne'
      simp only [hwne, ↓reduceDIte, ψ, eval_anyList, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, exists_exists_and_eq_and]
      obtain ⟨hmem, hspec⟩ := hEosspec (a :: t) hwpos
      constructor
      · rintro ⟨z, ⟨_, hpos⟩, hφ⟩
        rw [(hspec z).mp hφ]; exact hpos
      · intro hpos
        exact ⟨_, ⟨hmem, hpos⟩, (hspec _).mpr rfl⟩

/-! ### Part 3: Pure Past-LTL → `FO[<]` and Theorem 2 (`main.tex:524-529`) -/

private def purePastToFO {α : Type*} :
    PastLTLMod α → ∀ {m : ℕ}, Fin m → Formula α m 0
  | .letter a, _, x => .letter a x
  | .mon _, _, _ => .falsum
  | .falsum, _, _ => .falsum
  | .imp φ ψ, _, x => .imp (purePastToFO φ x) (purePastToFO ψ x)
  | .prev φ, m, x =>
    .ex (.and (.succ (Fin.last m) x.castSucc) (purePastToFO φ (Fin.last m)))
  | .since φ ψ, m, x =>
    .ex (.and (.lt (Fin.last m) x.castSucc)
      (.and (purePastToFO ψ (Fin.last m))
        (.all (.imp (.and (.lt (Fin.last m).castSucc (Fin.last (m + 1)))
          (.lt (Fin.last (m + 1)) x.castSucc.castSucc))
          (purePastToFO φ (Fin.last (m + 1)))))))
  | .modCount _ _ _, _, _ => .falsum

private theorem isFO_purePastToFO {α : Type*} (φ : PastLTLMod α) {m : ℕ} (x : Fin m) :
    (purePastToFO φ x).IsFO := by
  induction φ generalizing m with
  | letter _ | mon _ | falsum | modCount _ _ _ => simp [purePastToFO]
  | imp _ _ ih₁ ih₂ => simp [purePastToFO, ih₁, ih₂]
  | prev _ ih => simp [purePastToFO, ih]
  | since _ _ ih₁ ih₂ => simp [purePastToFO, ih₁, ih₂]

private theorem realize_purePastToFO {α : Type*} (w : List α) (φ : PastLTLMod α)
    (hpure : φ.IsPurePast) {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length) :
    (purePastToFO φ x).Realize w.get v Fin.elim0 ↔
      φ.eval w (v x) := by
  induction φ generalizing m with
  | letter a => simp [purePastToFO, PastLTLMod.eval_letter]
  | mon _ => exact hpure.elim
  | falsum => simp [purePastToFO, PastLTLMod.eval_falsum]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [purePastToFO, PastLTLMod.eval_imp, ih₁ hpure.1 x v, ih₂ hpure.2 x v]
  | prev φ ih =>
    simp only [purePastToFO, Formula.realize_ex, Formula.realize_and,
      Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, PastLTLMod.eval_prev]
    constructor
    · rintro ⟨j, hsucc, hj⟩
      have hpos : 0 < (v x).val := by omega
      have hjeq : j = ⟨(v x).val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      refine ⟨hpos, ?_⟩
      have h := (ih hpure (Fin.last m) (Fin.snoc v j)).mp hj
      simpa [Fin.snoc_last, hjeq] using h
    · rintro ⟨hpos, hj⟩
      refine ⟨⟨(v x).val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      exact (ih hpure (Fin.last m) (Fin.snoc v ⟨(v x).val - 1, by omega⟩)).mpr
        (by simpa [Fin.snoc_last] using hj)
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [purePastToFO, Formula.realize_ex, Formula.realize_and,
      Formula.realize_lt, Formula.realize_all, Formula.realize_imp,
      Fin.snoc_last, Fin.snoc_castSucc, PastLTLMod.eval_since]
    constructor
    · rintro ⟨j, hlt, hψ, hall⟩
      refine ⟨j, hlt,
        by simpa [Fin.snoc_last] using (ih₂ hpure.2 (Fin.last m) (Fin.snoc v j)).mp hψ,
        fun k hjk hkx => ?_⟩
      have hk := hall k ⟨hjk, hkx⟩
      simpa [Fin.snoc_last] using
        (ih₁ hpure.1 (Fin.last (m + 1)) (Fin.snoc (Fin.snoc v j) k)).mp hk
    · rintro ⟨j, hlt, hψ, hall⟩
      refine ⟨j, hlt,
        (ih₂ hpure.2 (Fin.last m) (Fin.snoc v j)).mpr (by simpa [Fin.snoc_last] using hψ),
        fun k ⟨hjk, hkx⟩ => ?_⟩
      exact (ih₁ hpure.1 (Fin.last (m + 1)) (Fin.snoc (Fin.snoc v j) k)).mpr
        (by simpa [Fin.snoc_last] using hall k hjk hkx)
  | modCount _ _ _ => exact hpure.elim

/-- Every pure Past-LTL language is first-order definable (`FODefinable`). -/
theorem purePastDefinable_imp_foDefinable {α : Type*} {L : Language α}
    (h : PurePastDefinable L) : FODefinable L := by
  obtain ⟨b, φ, hpure, rfl⟩ := h
  let lastClause : Sentence α := .ex (.and (.last 0) (purePastToFO φ 0))
  let sent : Sentence α :=
    if b then .or (.not (.ex .top)) lastClause else lastClause
  refine ⟨sent, ?_, ?_⟩
  · dsimp only [sent, lastClause]
    split_ifs <;> simp [isFO_purePastToFO]
  · ext w
    change sent.Realize w.get Fin.elim0 Fin.elim0 ↔
      if h0 : w.length = 0 then b = true else φ.eval w ⟨w.length - 1, by omega⟩
    have hsnoc0 : ∀ i : Fin w.length, (Fin.snoc Fin.elim0 i : Fin 1 → Fin w.length) 0 = i :=
      fun i => by simp [Fin.snoc]
    have hlc : lastClause.Realize w.get Fin.elim0 Fin.elim0 ↔
        ∃ h0 : w.length ≠ 0, φ.eval w ⟨w.length - 1, by omega⟩ := by
      simp only [lastClause, Formula.realize_ex, Formula.realize_and, Formula.realize_last, hsnoc0]
      constructor
      · rintro ⟨i, hlast, hi⟩
        have hw0 : w.length ≠ 0 := by omega
        have hieq : i = ⟨w.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        refine ⟨hw0, ?_⟩
        have h := (realize_purePastToFO w φ hpure 0 (Fin.snoc Fin.elim0 i)).mp hi
        rwa [hsnoc0, hieq] at h
      · rintro ⟨hw0, hφ⟩
        let il : Fin w.length := ⟨w.length - 1, by omega⟩
        refine ⟨il, by dsimp only [il]; omega,
          (realize_purePastToFO w φ hpure 0 (Fin.snoc Fin.elim0 il)).mpr ?_⟩
        rw [hsnoc0]
        exact hφ
    cases b with
    | false =>
      simp only [sent, Bool.false_eq_true, ↓reduceIte, hlc]
      by_cases hw0 : w.length = 0 <;> simp [hw0]
    | true =>
      simp only [sent, ↓reduceIte, Formula.realize_or, Formula.realize_not,
        Formula.realize_ex, Formula.realize_top, hlc]
      by_cases hw0 : w.length = 0
      · simp [hw0]
      · have hex : ∃ _ : Fin w.length, True := ⟨⟨0, Nat.pos_of_ne_zero hw0⟩, trivial⟩
        simp [hw0, hex]

/-- Every literal leftmost strict-future-masked NoPE-UHAT language is `FO[<]`-definable. -/
theorem leftMaskedNoPE_UHAT_subset_foDefinable {α : Type*} [Finite α] {L : Language α}
    (h : InLeftMaskedNoPE_UHAT L) : FODefinable L := by
  obtain ⟨d, s, T, hmode, hnope, rfl⟩ := h
  exact purePastDefinable_imp_foDefinable
    (maskedNoPE_UHAT_imp_purePastDefinable false T hmode hnope)

/-- **Theorem 2 (`main.tex:524-529`), Masked NoPE-UHAT = `FO[<]`**: over a finite alphabet,
rightmost strict-future-masked NoPE-UHAT recognizes precisely the first-order definable
languages. -/
theorem rightMaskedNoPE_UHAT_iff_foDefinable {α : Type*} [Finite α] (L : Language α) :
    InRightMaskedNoPE_UHAT L ↔ FODefinable L := by
  constructor
  · rintro ⟨d, s, T, hmode, hnope, rfl⟩
    exact purePastDefinable_imp_foDefinable
      (maskedNoPE_UHAT_imp_purePastDefinable true T hmode hnope)
  · exact foDefinable_imp_rightMaskedNoPE_UHAT

/-- **Theorem 2 (`main.tex:524-529`), Masked NoPE-UHAT = Star-Free**: over a finite alphabet,
rightmost strict-future-masked NoPE-UHAT coincides with the star-free languages (combining with
the McNaughton–Papert theorem `Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`). -/
theorem rightMaskedNoPE_UHAT_iff_isStarFree {α : Type*} [Finite α] (L : Language α) :
    InRightMaskedNoPE_UHAT L ↔ Cslib.Language.IsStarFree L :=
  (rightMaskedNoPE_UHAT_iff_foDefinable L).trans foDefinable_iff_isStarFree

end Papers.arxiv_2509_24024
