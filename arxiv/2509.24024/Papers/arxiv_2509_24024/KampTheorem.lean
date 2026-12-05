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

public import CslibFrontier.Logics.SecondOrder.WordMSO.Composition
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import Papers.arxiv_2509_24024.KampAndSolvable
public import Papers.arxiv_2509_24024.LocalDivisor
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Tactic.Linarith

/-!
# Kamp's Theorem and Monadic Kamp Theorem via Ehrenfeucht–Fraïssé Games

This module proves the Ehrenfeucht–Fraïssé pumping lemma (`wordDuplicatorWins_rep`), showing that
the rank-`n` syntactic congruence quotient `(wordCon α n).Quotient` is aperiodic, and combines it
with `aperiodic_monoid_purePastDefinable` (`Papers.arxiv_2509_24024.KampAndSolvable`) to obtain:

- `isAperiodicMonoid_wordCon_quotient`: `(wordCon α n).Quotient` is aperiodic.
- `foDefinable_imp_purePastDefinable`: **Kamp's theorem** (`FO[<] ⊆ Past-LTL`).
- `foMonDefinable_imp_monPastDefinable`: **Monadic Kamp's theorem** (`FO[Mon] ⊆ Past-LTL[Mon]`).
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib.Logic
open Cslib.Logic.WordMSO
open FirstOrder
open PastLTLMod

/-! ### Aperiodicity of `wordCon` via Ehrenfeucht–Fraïssé games -/

private def repWord {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ repWord u k

private theorem length_repWord {α : Type*} (u : List α) (k : ℕ) :
    (repWord u k).length = k * u.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => simp [repWord, ih, Nat.succ_mul, add_comm]

private theorem repWord_add {α : Type*} (u : List α) (a b : ℕ) :
    repWord u (a + b) = repWord u a ++ repWord u b := by
  induction a with
  | zero => simp [repWord]
  | succ a ih => simp [repWord, Nat.succ_add, ih, List.append_assoc]

private theorem repWord_eq_toList_pow {α : Type*} (u : FreeMonoid α) (k : ℕ) :
    repWord u.toList k = (u ^ k).toList := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => rw [pow_succ', FreeMonoid.toList_mul, repWord, ih]

/-- Composition of EF games with a single pebble inside the middle factor `u`. -/
private theorem wordDuplicatorWins_middle_pebble {α : Type*} {n : ℕ}
    {u₁ u₂ v₁ v₂ u : List α} (r : Fin u.length)
    (h₁ : WordDuplicatorWins n u₁ v₁ Fin.elim0 Fin.elim0)
    (h₂ : WordDuplicatorWins n u₂ v₂ Fin.elim0 Fin.elim0) :
    WordDuplicatorWins n (u₁ ++ (u ++ u₂)) (v₁ ++ (u ++ v₂))
      ![⟨u₁.length + r.val, by simp; omega⟩]
      ![⟨v₁.length + r.val, by simp; omega⟩] := by
  have hmid : WordDuplicatorWins n (u ++ u₂) (u ++ v₂)
      ![⟨r.val, by simp; omega⟩] ![⟨r.val, by simp; omega⟩] :=
    WordDuplicatorWins.append n (a₂ := Fin.elim0) (b₂ := Fin.elim0) (fun _ => .inl 0)
      (fun i => Fin.ext (by simp only [Sum.map_inl]; rw [List.val_appendIndexEquiv_inl]; simp))
      (fun i => Fin.ext (by simp only [Sum.map_inl]; rw [List.val_appendIndexEquiv_inl]; simp))
      (WordDuplicatorWins.refl n u ![r]) h₂
  exact WordDuplicatorWins.append n (a₁ := Fin.elim0) (b₁ := Fin.elim0) (fun _ => .inr 0)
    (fun i => Fin.ext (by simp only [Sum.map_inr]; rw [List.val_appendIndexEquiv_inr]; simp))
    (fun i => Fin.ext (by simp only [Sum.map_inr]; rw [List.val_appendIndexEquiv_inr]; simp))
    h₁ hmid

/-- Ehrenfeucht–Fraïssé pumping lemma: Duplicator wins the `n`-round game between `u^k` and `u^l`
whenever `k, l ≥ 2^n - 1`. -/
private theorem wordDuplicatorWins_rep {α : Type*} :
    ∀ (n : ℕ) (u : List α) (k l : ℕ),
      2 ^ n - 1 ≤ k → 2 ^ n - 1 ≤ l →
      WordDuplicatorWins n (repWord u k) (repWord u l) Fin.elim0 Fin.elim0 := by
  intro n
  induction n with
  | zero =>
    intro u k l _ _
    rw [WordDuplicatorWins.zero_iff, wordStructure.partialIso_iff]
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro u k l hk hl
    have hforth : ∀ (k' l' : ℕ), 2 ^ (n + 1) - 1 ≤ k' → 2 ^ (n + 1) - 1 ≤ l' →
        ∀ c : Fin (repWord u k').length,
          ∃ d : Fin (repWord u l').length,
            WordDuplicatorWins n (repWord u k') (repWord u l')
              (Fin.snoc Fin.elim0 c : Fin 1 → _) (Fin.snoc Fin.elim0 d : Fin 1 → _) := by
      intro k' l' hk' hl' c
      have hulen : 0 < u.length := by
        by_contra h0
        have hlu : u.length = 0 := by omega
        have hlt : c.val < 0 := lt_of_lt_of_eq c.isLt (by rw [length_repWord, hlu, mul_zero])
        omega
      let b := c.val / u.length
      let r := c.val % u.length
      have hb_lt : b < k' := by
        have hlt : c.val < k' * u.length := lt_of_lt_of_eq c.isLt (length_repWord u k')
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : r < u.length := Nat.mod_lt _ hulen
      have hc_val : c.val = b * u.length + r := by
        have h := Nat.div_add_mod c.val u.length
        change u.length * b + r = c.val at h
        linarith [mul_comm b u.length]
      have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      let b' : ℕ :=
        if b < 2 ^ n - 1 then b
        else if k' - 1 - b < 2 ^ n - 1 then l' - 1 - (k' - 1 - b)
        else 2 ^ n - 1
      have hb'_lt : b' < l' := by
        dsimp only [b']; split_ifs <;> omega
      have hleft : WordDuplicatorWins n (repWord u b) (repWord u b') Fin.elim0 Fin.elim0 := by
        by_cases h1 : b < 2 ^ n - 1
        · have hb' : b' = b := by simp [b', h1]
          rw [hb']; exact WordDuplicatorWins.refl n _ _
        · by_cases h2 : k' - 1 - b < 2 ^ n - 1
          · have hb' : b' = l' - 1 - (k' - 1 - b) := by simp [b', h1, h2]
            rw [hb']; exact ih u b _ (by omega) (by omega)
          · have hb' : b' = 2 ^ n - 1 := by simp [b', h1, h2]
            rw [hb']; exact ih u b _ (by omega) le_rfl
      have hright : WordDuplicatorWins n (repWord u (k' - 1 - b)) (repWord u (l' - 1 - b'))
          Fin.elim0 Fin.elim0 := by
        by_cases h1 : b < 2 ^ n - 1
        · have hb' : b' = b := by simp [b', h1]
          rw [hb']; exact ih u (k' - 1 - b) (l' - 1 - b) (by omega) (by omega)
        · by_cases h2 : k' - 1 - b < 2 ^ n - 1
          · have hb' : b' = l' - 1 - (k' - 1 - b) := by simp [b', h1, h2]
            have heq : l' - 1 - b' = k' - 1 - b := by omega
            rw [heq]; exact WordDuplicatorWins.refl n _ _
          · have hb' : b' = 2 ^ n - 1 := by simp [b', h1, h2]
            rw [hb']; exact ih u (k' - 1 - b) (l' - 1 - (2 ^ n - 1)) (by omega) (by omega)
      have hsplit_k : repWord u k' = repWord u b ++ (u ++ repWord u (k' - 1 - b)) := by
        have heq : k' = b + (1 + (k' - 1 - b)) := by omega
        conv_lhs => rw [heq, repWord_add, repWord_add]
        simp [repWord]
      have hsplit_l : repWord u l' = repWord u b' ++ (u ++ repWord u (l' - 1 - b')) := by
        have heq : l' = b' + (1 + (l' - 1 - b')) := by omega
        conv_lhs => rw [heq, repWord_add, repWord_add]
        simp [repWord]
      have hmid := wordDuplicatorWins_middle_pebble ⟨r, hr_lt⟩ hleft hright
      let d : Fin (repWord u l').length := ⟨b' * u.length + r, by
        rw [length_repWord]
        have : (b' + 1) * u.length ≤ l' * u.length := Nat.mul_le_mul_right _ (by omega)
        linarith [Nat.succ_mul b' u.length]⟩
      refine ⟨d, ?_⟩
      have h1 : WordDuplicatorWins n (repWord u k')
          (repWord u b ++ (u ++ repWord u (k' - 1 - b)))
          (Fin.snoc Fin.elim0 c : Fin 1 → _)
          ![⟨(repWord u b).length + r, by simp; omega⟩] := by
        have := WordDuplicatorWins.of_eq hsplit_k n (Fin.snoc Fin.elim0 c : Fin 1 → _)
        convert this using 1
        funext i; fin_cases i
        refine Fin.ext ?_
        change (repWord u b).length + r = ((Fin.snoc Fin.elim0 c : Fin 1 → _) (Fin.last 0)).val
        rw [Fin.snoc_last, length_repWord, hc_val]
      have h2 : WordDuplicatorWins n (repWord u b' ++ (u ++ repWord u (l' - 1 - b')))
          (repWord u l')
          ![⟨(repWord u b').length + r, by simp; omega⟩]
          (Fin.snoc Fin.elim0 d : Fin 1 → _) := by
        have := WordDuplicatorWins.of_eq hsplit_l.symm n
          ![⟨(repWord u b').length + r, by simp; omega⟩]
        convert this using 1
        funext i; fin_cases i
        refine Fin.ext ?_
        change ((Fin.snoc Fin.elim0 d : Fin 1 → _) (Fin.last 0)).val = (repWord u b').length + r
        rw [Fin.snoc_last]
        change b' * u.length + r = (repWord u b').length + r
        rw [length_repWord]
      exact h1.trans (hmid.trans h2)
    rw [WordDuplicatorWins.succ_iff]
    refine ⟨wordStructure.partialIso_iff.mpr ⟨fun i => i.elim0, fun i => i.elim0⟩,
      hforth k l hk hl, fun d => ?_⟩
    obtain ⟨c, hc⟩ := hforth l k hl hk d
    exact ⟨c, hc.symm⟩

/-- For every `α` and quantifier rank `n`, the quotient monoid `(wordCon α n).Quotient` is
aperiodic (`x ^ (2^n - 1) = x ^ (2^n)`). -/
theorem isAperiodicMonoid_wordCon_quotient (α : Type*) (n : ℕ) :
    IsAperiodicMonoid (wordCon α n).Quotient := by
  intro x
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  refine ⟨2 ^ n - 1, ?_⟩
  change ((u ^ (2 ^ n - 1 + 1) : FreeMonoid α) : (wordCon α n).Quotient) =
    (u ^ (2 ^ n - 1) : FreeMonoid α)
  rw [Con.eq, wordCon_iff, ← repWord_eq_toList_pow, ← repWord_eq_toList_pow]
  exact wordDuplicatorWins_rep n u.toList (2 ^ n - 1 + 1) (2 ^ n - 1) (by omega) le_rfl

/-- **Kamp's theorem** (`FO[<] ⊆ Past-LTL` over finite alphabets): every first-order definable
language over a finite alphabet is definable in pure Past-LTL. -/
theorem foDefinable_imp_purePastDefinable {α : Type*} [Finite α] {L : Language α}
    (h : FODefinable L) : PurePastDefinable L := by
  obtain ⟨φ, rfl⟩ := foDefinable_iff_exists_sentence.mp h
  let n := FO.quantifierRank φ
  have hrec := wordCon_preimage_image_language φ
  rw [← hrec]
  exact aperiodic_monoid_purePastDefinable (isAperiodicMonoid_wordCon_quotient α n)
    (wordCon α n).mk' _

/-- **Monadic Kamp theorem** (`FO[Mon] ⊆ Past-LTL[Mon]`): every language over a finite alphabet
definable in `FO[Mon]` is definable in monadic Past-LTL (`MonPastDefinable`). -/
theorem foMonDefinable_imp_monPastDefinable {α : Type} [Finite α] {L : Language α}
    (h : FOMonDefinable L) : MonPastDefinable L := by
  classical
  obtain ⟨φ, rfl⟩ := h
  obtain ⟨m, preds, ψ, htag⟩ := foMon_reduces_to_tagged_wordFO φ
  obtain ⟨b, θ, hθ_pure, hθ_lang⟩ :=
    foDefinable_imp_purePastDefinable (WordFO.foDefinable_language ψ)
  let subF : α × (Fin m → Bool) → PastLTLMod α := fun ⟨a, bits⟩ =>
    PastLTLMod.and (.letter a)
      (allList ((List.finRange m).map fun r =>
        if bits r then .mon (preds r) else PastLTLMod.not (.mon (preds r))))
  have hsubF_mon : ∀ p, (subF p).IsMonPast := by
    rintro ⟨a, bits⟩
    refine ⟨⟨trivial, ⟨?_, trivial⟩⟩, trivial⟩
    have hall : ∀ l : List (PastLTLMod α), (∀ χ ∈ l, χ.IsMonPast) → (allList l).IsMonPast := by
      intro l hl
      induction l with
      | nil => exact ⟨trivial, trivial⟩
      | cons χ fs ih =>
        exact ⟨⟨hl χ (by simp), ⟨ih fun ξ hξ => hl ξ (by simp [hξ]), trivial⟩⟩, trivial⟩
    refine hall _ fun χ hχ => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hχ
    cases bits r with
    | false => exact PastLTLMod.isMonPast_not (PastLTLMod.isMonPast_mon _)
    | true => exact PastLTLMod.isMonPast_mon _
  refine ⟨b, subst subF θ, isMonPast_subst hsubF_mon hθ_pure, ?_⟩
  ext w
  rw [htag w, ← hθ_lang]
  have hlen : (tagWord preds w).length = w.length := length_tagWord preds w
  change (if h : w.length = 0 then b = true
      else (subst subF θ).eval w ⟨w.length - 1, by omega⟩) ↔
    (if h : (tagWord preds w).length = 0 then b = true
      else θ.eval (tagWord preds w) ⟨(tagWord preds w).length - 1, by omega⟩)
  by_cases hw0 : w.length = 0
  · have htw0 : (tagWord preds w).length = 0 := by omega
    simp only [hw0, htw0, ↓reduceDIte]
  · have htw0 : (tagWord preds w).length ≠ 0 := by omega
    simp only [hw0, htw0, ↓reduceDIte]
    have hmatch : ∀ (p : α × (Fin m → Bool)) (i : Fin w.length),
        (subF p).eval w i ↔ (tagWord preds w)[Fin.cast hlen.symm i] = p := by
      rintro ⟨a, bits⟩ i
      have hget : (tagWord preds w)[Fin.cast hlen.symm i] =
          (w[i], fun r => decide (i.val ∈ preds r)) :=
        getElem_tagWord preds w i.val (by omega)
      rw [hget]
      simp only [subF, eval_and, PastLTLMod.eval_letter, eval_allList, List.mem_map,
        List.mem_finRange, true_and, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨ha, hall⟩
        refine ⟨ha, fun r => ?_⟩
        have hr := hall _ ⟨r, rfl⟩
        cases hb : bits r
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_not, PastLTLMod.eval_mon] at hr
          exact decide_eq_false hr
        · simp only [hb, ↓reduceIte, PastLTLMod.eval_mon] at hr
          exact decide_eq_true hr
      · rintro ⟨ha, hbits⟩
        refine ⟨ha, ?_⟩
        rintro _ ⟨r, rfl⟩
        have hr := hbits r
        simp only [← hr]
        by_cases hm : i.val ∈ preds r
        · simp [hm, PastLTLMod.eval_mon]
        · simp [hm, eval_not, PastLTLMod.eval_mon]
    have hev := eval_subst subF w (tagWord preds w) hlen hmatch θ ⟨w.length - 1, by omega⟩
    have hcast : Fin.cast hlen.symm (⟨w.length - 1, by omega⟩ : Fin w.length) =
        ⟨(tagWord preds w).length - 1, by omega⟩ := Fin.ext (by simp [hlen])
    rwa [hcast] at hev

end Papers.arxiv_2509_24024
