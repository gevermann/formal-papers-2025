module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.ExcludedEdgeBounds
import Mathlib.Tactic.Ring

/-!
# Pairwise Intersection Bounds for Excluded Edge Sets

Upper bounds on the pairwise intersections $|P_{\mathrm{out}} \cap P_{\mathrm{in}}|$,
$|U_{\mathrm{out}} \cap P_{\mathrm{in}}|$, $|P_{\mathrm{out}} \cap U_{\mathrm{in}}|$, and
$|U_{\mathrm{out}} \cap U_{\mathrm{in}}|$ across parities of $k$ and $n$, proved from the
constraint-interaction periodicities of Section 2.4 (`arXiv:2507.02526v1`, Chris J. Mitchell and
Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Even-alphabet vanishings**:
   for even $k$, $P_{\mathrm{out}} \cap P_{\mathrm{in}} = \emptyset$ ($3 \le n$) and
   $U_{\mathrm{out}} \cap P_{\mathrm{in}} = P_{\mathrm{out}} \cap U_{\mathrm{in}} = \emptyset$
   ($4 \le n$).
2. **Periodic template counting bounds**:
   upper bounds on $|U_{\mathrm{out}} \cap U_{\mathrm{in}}|$ ($k^3 - k^2$ for odd $n$,
   $k(k - 1)$ for even $n$), $|U_{\mathrm{out}} \cap P_{\mathrm{in}}|$ and
   $|P_{\mathrm{out}} \cap U_{\mathrm{in}}|$ ($k(k - 1)$), and
   $|P_{\mathrm{out}} \cap P_{\mathrm{in}}|$ ($0$ for odd $n, k$, and $k(k - 1)$ for even $n$,
   odd $k$).

## Main declarations

- `card_inter_excludedOutParity_excludedInParity_of_even_k`
- `card_inter_excludedOutUnequal_excludedInParity_of_even_k`
- `card_inter_excludedOutParity_excludedInUnequal_of_even_k`
- `card_inter_excludedOutUnequal_excludedInUnequal_of_odd`
- `card_inter_excludedOutUnequal_excludedInUnequal_of_even`
- `card_inter_excludedOutUnequal_excludedInParity_le`
- `card_inter_excludedOutParity_excludedInUnequal_of_odd_k`
- `card_inter_excludedOutParity_excludedInParity_of_odd_n`
- `card_inter_excludedOutParity_excludedInParity_of_even_n_odd_k`

## Source correspondence

Formalizes the pairwise intersection bounds of Section 2.7 (`\label{theorem:OS_bound_4}`,
lines 678–779) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Counting Helpers for 3-Periodic and 4-Periodic Words -/

section PeriodicCountingHelpers

private lemma card_filter_ne_pair {k : ℕ} [NeZero k] :
    #{p : ZMod k × ZMod k | p.1 ≠ p.2} = k * (k - 1) := by
  have hdiag : (univ.filter fun p : ZMod k × ZMod k ↦ p.1 ≠ p.2) =
      univ \ univ.image (fun x : ZMod k ↦ (x, x)) := by
    ext ⟨x, y⟩; simp [eq_comm]
  have hinj : Injective (fun x : ZMod k ↦ (x, x)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [hdiag, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj,
    card_univ, card_univ, Fintype.card_prod, ZMod.card]
  rcases k with _ | k'
  · exact (NeZero.ne 0 rfl).elim
  · simp only [Nat.add_sub_cancel]
    have hmul : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
    omega

private lemma card_filter_ne_triple {k : ℕ} [NeZero k] :
    #{p : ZMod k × ZMod k × ZMod k | p.2.1 ≠ p.2.2} = k ^ 3 - k ^ 2 := by
  have hfilt : (univ.filter fun p : ZMod k × ZMod k × ZMod k ↦ p.2.1 ≠ p.2.2) =
      (univ : Finset (ZMod k)) ×ˢ (univ.filter fun q : ZMod k × ZMod k ↦ q.1 ≠ q.2) := by
    ext ⟨a, b, c⟩; simp
  rw [hfilt, card_product, card_univ, ZMod.card, card_filter_ne_pair]
  rcases k with _ | k'
  · exact (NeZero.ne 0 rfl).elim
  · simp only [Nat.add_sub_cancel]
    have hsub : (k' + 1) ^ 2 + (k' + 1) * ((k' + 1) * k') = (k' + 1) ^ 3 := by ring
    omega

private lemma eval_period_zero {α : Type*} {n d : ℕ} {u : Fin n → α} {c : Fin d → α}
    (hc : ∀ (i : ℕ) (j : Fin d) (h : d * i + j.1 < n), u ⟨d * i + j.1, h⟩ = c j)
    (j : Fin d) (hj : j.1 < n) : u ⟨j.1, hj⟩ = c j := by
  simpa only [Nat.mul_zero, zero_add] using hc 0 j (by simpa only [Nat.mul_zero, zero_add])

private lemma card_period_distinct_le {k n : ℕ} [NeZero k] (d : ℕ) [NeZero d] (hd : d ≤ n)
    (T : Finset (Fin n → ZMod k)) (p q : Fin d) (R : (Fin d → ZMod k) → Prop)
    (htemp : ∀ u ∈ T, ∃ c : Fin d → ZMod k,
      (∀ (i : ℕ) (j : Fin d) (h : d * i + j.1 < n), u ⟨d * i + j.1, h⟩ = c j) ∧
      R c ∧ c p ≠ c q)
    (hdet : ∀ c₁ c₂ : Fin d → ZMod k, R c₁ → R c₂ →
      c₁ p = c₂ p → c₁ q = c₂ q → ∀ j : Fin d, c₁ j = c₂ j) :
    #T ≤ k * (k - 1) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [← card_filter_ne_pair (k := k)]
  refine card_le_card_of_injOn (fun u ↦ (u ⟨p.1, by omega⟩, u ⟨q.1, by omega⟩))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hu
    obtain ⟨c, hc, _, hne⟩ := htemp u hu
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    rw [eval_period_zero hc p (by omega), eval_period_zero hc q (by omega)]
    exact hne
  · rw [Finset.mem_coe] at hu₁ hu₂
    obtain ⟨c₁, hc₁, hR₁, _⟩ := htemp u₁ hu₁
    obtain ⟨c₂, hc₂, hR₂, _⟩ := htemp u₂ hu₂
    dsimp only at heq
    have hp : c₁ p = c₂ p :=
      (eval_period_zero hc₁ p (by omega)).symm.trans
        ((congrArg Prod.fst heq).trans (eval_period_zero hc₂ p (by omega)))
    have hq : c₁ q = c₂ q :=
      (eval_period_zero hc₁ q (by omega)).symm.trans
        ((congrArg Prod.snd heq).trans (eval_period_zero hc₂ q (by omega)))
    ext ⟨i, hi⟩
    let r : Fin d := ⟨i % d, Nat.mod_lt i hd_pos⟩
    exact (word_apply_mod_eq hc₁ i hi r rfl).trans
      ((hdet c₁ c₂ hR₁ hR₂ hp hq r).trans (word_apply_mod_eq hc₂ i hi r rfl).symm)

private lemma card_fourPeriod_triple_le {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (T : Finset (Fin n → ZMod k)) (a p q : Fin 4) (R : (Fin 4 → ZMod k) → Prop)
    (htemp : ∀ u ∈ T, ∃ c : Fin 4 → ZMod k,
      (∀ (i : ℕ) (j : Fin 4) (h : 4 * i + j.1 < n), u ⟨4 * i + j.1, h⟩ = c j) ∧
      R c ∧ c p ≠ c q)
    (hdet : ∀ c₁ c₂ : Fin 4 → ZMod k, R c₁ → R c₂ →
      c₁ a = c₂ a → c₁ p = c₂ p → c₁ q = c₂ q → ∀ j : Fin 4, c₁ j = c₂ j) :
    #T ≤ k ^ 3 - k ^ 2 := by
  classical
  rw [← card_filter_ne_triple (k := k)]
  refine card_le_card_of_injOn
    (fun u ↦ (u ⟨a.1, by omega⟩, u ⟨p.1, by omega⟩, u ⟨q.1, by omega⟩))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hu
    obtain ⟨c, hc, _, hne⟩ := htemp u hu
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    rw [eval_period_zero hc p (by omega), eval_period_zero hc q (by omega)]
    exact hne
  · rw [Finset.mem_coe] at hu₁ hu₂
    obtain ⟨c₁, hc₁, hR₁, _⟩ := htemp u₁ hu₁
    obtain ⟨c₂, hc₂, hR₂, _⟩ := htemp u₂ hu₂
    dsimp only at heq
    have ha : c₁ a = c₂ a :=
      (eval_period_zero hc₁ a (by omega)).symm.trans
        ((congrArg Prod.fst heq).trans (eval_period_zero hc₂ a (by omega)))
    have hp : c₁ p = c₂ p :=
      (eval_period_zero hc₁ p (by omega)).symm.trans
        ((congrArg (fun t ↦ t.2.1) heq).trans (eval_period_zero hc₂ p (by omega)))
    have hq : c₁ q = c₂ q :=
      (eval_period_zero hc₁ q (by omega)).symm.trans
        ((congrArg (fun t ↦ t.2.2) heq).trans (eval_period_zero hc₂ q (by omega)))
    ext ⟨i, hi⟩
    let r : Fin 4 := ⟨i % 4, Nat.mod_lt i (by decide)⟩
    exact (word_apply_mod_eq hc₁ i hi r rfl).trans
      ((hdet c₁ c₂ hR₁ hR₂ ha hp hq r).trans (word_apply_mod_eq hc₂ i hi r rfl).symm)

private lemma not_uniform_prefix_of_three_period {α : Type*} {n : ℕ} (hn : 5 ≤ n)
    {u : Fin n → α} {c : Fin 3 → α}
    (hc : ∀ (i : ℕ) (j : Fin 3) (h : 3 * i + j.1 < n), u ⟨3 * i + j.1, h⟩ = c j)
    (hnu : ¬ IsUniformWord (wordPrefix u))
    (h01 : c 0 = c 1) (h12 : c 1 = c 2) : False := by
  apply hnu; rw [isUniformWord_iff]; intro i j
  have hval : ∀ t : Fin (n - 1), wordPrefix u t = c 0 := fun t ↦ by
    have hm := Nat.mod_lt t.1 (by decide : 0 < 3)
    have hmod := word_apply_mod_eq hc t.1 (by omega) ⟨t.1 % 3, hm⟩ rfl
    rcases show t.1 % 3 = 0 ∨ t.1 % 3 = 1 ∨ t.1 % 3 = 2 by omega with h | h | h
    · simpa [wordPrefix_apply, h] using hmod
    · simpa [wordPrefix_apply, h, h01] using hmod
    · simpa [wordPrefix_apply, h, h01.trans h12] using hmod
  exact (hval i).trans (hval j).symm

end PeriodicCountingHelpers

/-! ### 2. Upper Bounds on Pairwise Intersections of Excluded Edge Sets -/

section IntersectionBounds

/-- When `Even k` and `3 ≤ n`, $P_{\mathrm{out}} \cap P_{\mathrm{in}} = \emptyset$. -/
theorem card_inter_excludedOutParity_excludedInParity_of_even_k {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 3 ≤ n) (hk : Even k) :
    #(excludedOutParity hS ∩ excludedInParity hS) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter] at hu
  obtain ⟨hed, _, hpre, -⟩ := mem_excludedOutParity_prop hu.1
  obtain ⟨-, _, hsuf, -⟩ := mem_excludedInParity_prop hu.2
  have hpu := hpre hk
  have hsu := hsuf hk
  have hu_unif : IsUniformWord u := by
    have hval : ∀ i : Fin n, u i = u ⟨1, by omega⟩ := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · have h01 := hpu ⟨0, by omega⟩ ⟨1, by omega⟩
        simp only [wordPrefix_apply] at h01
        exact (congrArg u (Fin.ext hi0)).trans h01
      · have hs1 := hsu ⟨i.1 - 1, by omega⟩ ⟨0, by omega⟩
        simp only [wordSuffix_apply] at hs1
        have heq1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simpa only [heq1, zero_add] using hs1
    rw [isUniformWord_iff]; intro i j; exact (hval i).trans (hval j).symm
  exact (mem_excludedEdges.mp hed).1 hu_unif.isSymmetricWord

/-- When `Even k` and `4 ≤ n`, $U_{\mathrm{out}} \cap P_{\mathrm{in}} = \emptyset$. -/
theorem card_inter_excludedOutUnequal_excludedInParity_of_even_k {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) (hk : Even k) :
    #(excludedOutUnequal hS ∩ excludedInParity hS) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter] at hu
  obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
  obtain ⟨-, -, hsuf, -⟩ := mem_excludedInParity_prop hu.2
  have hsu := hsuf hk
  have hu0 : u ⟨0, by omega⟩ = u ⟨n - 3, by omega⟩ := by
    have h := isLeftSemiSymmetric_iff_index.mp hl 0 (by omega)
    simp only [wordPrefix_apply, Nat.sub_zero] at h
    exact h.trans (congrArg u (Fin.ext (by dsimp; omega)))
  have hval : ∀ i : Fin (n - 1), wordPrefix u i = u ⟨n - 3, by omega⟩ := fun i ↦ by
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · rw [wordPrefix_apply, show (⟨i.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext hi0, hu0]
    · have hs := hsu ⟨i.1 - 1, by omega⟩ ⟨n - 4, by omega⟩
      simp only [wordSuffix_apply] at hs
      have h1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨n - 4 + 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [wordPrefix_apply]
      rw [h1, h2] at hs
      exact hs
  exact hnu fun i j ↦ (hval i).trans (hval j).symm

/-- When `Even k` and `4 ≤ n`, $P_{\mathrm{out}} \cap U_{\mathrm{in}} = \emptyset$. -/
theorem card_inter_excludedOutParity_excludedInUnequal_of_even_k {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) (hk : Even k) :
    #(excludedOutParity hS ∩ excludedInUnequal hS) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter] at hu
  obtain ⟨-, -, hpre, -⟩ := mem_excludedOutParity_prop hu.1
  obtain ⟨-, -, hnu, -, hr⟩ := mem_excludedInUnequal_prop hu.2
  have hpu := hpre hk
  have hulast : u ⟨2, by omega⟩ = u ⟨n - 1, by omega⟩ := by
    have h := isRightSemiSymmetric_iff_index.mp hr 1 (by omega) (by omega)
    simp only [wordSuffix_apply] at h
    exact h.trans (congrArg u (Fin.ext (by dsimp; omega)))
  have hval : ∀ i : Fin (n - 1), wordSuffix u i = u ⟨2, by omega⟩ := fun i ↦ by
    by_cases hilast : i.1 + 1 < n - 1
    · have hp := hpu ⟨i.1 + 1, by omega⟩ ⟨2, by omega⟩
      simpa only [wordSuffix_apply, wordPrefix_apply] using hp
    · have hi' : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [wordSuffix_apply, hi', ← hulast]
  exact hnu fun i j ↦ (hval i).trans (hval j).symm

/-- When `5 ≤ n` and `Odd n`, $|U_{\mathrm{out}} \cap U_{\mathrm{in}}| \le k ^ 3 - k ^ 2$. -/
theorem card_inter_excludedOutUnequal_excludedInUnequal_of_odd {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) (hodd : Odd n) :
    #(excludedOutUnequal hS ∩ excludedInUnequal hS) ≤ k ^ 3 - k ^ 2 := by
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨q, rfl⟩ := hodd; omega
  have hnot_alt : ∀ (u : Fin n → ZMod k) (c : Fin 4 → ZMod k),
      (∀ (i : ℕ) (j : Fin 4) (h : 4 * i + j.1 < n), u ⟨4 * i + j.1, h⟩ = c j) →
      ¬ IsUniformWord (wordPrefix u) → ¬ IsAlternatingWord (wordPrefix u) →
      c 0 = c 2 → c 1 = c 3 → False := fun u c hc hnu hna h02 h13 ↦ by
    have hper : ∀ idx : Fin (n - 1),
        wordPrefix u idx = if Even idx.1 then c 0 else c 1 := fun ⟨idx, hidx⟩ ↦ by
      rw [wordPrefix_apply]
      rcases show idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 by omega with
        h0 | h1 | h2 | h3
      · simp [show Even idx from ⟨idx / 2, by omega⟩, word_apply_mod_eq hc idx (by omega) 0 h0]
      · simp [show ¬ Even idx from fun ⟨r, hr⟩ ↦ by omega,
          word_apply_mod_eq hc idx (by omega) 1 h1]
      · simp [show Even idx from ⟨idx / 2, by omega⟩,
          (word_apply_mod_eq hc idx (by omega) 2 h2).trans h02.symm]
      · simp [show ¬ Even idx from fun ⟨r, hr⟩ ↦ by omega,
          (word_apply_mod_eq hc idx (by omega) 3 h3).trans h13.symm]
    by_cases hc01 : c 0 = c 1
    · apply hnu; rw [isUniformWord_iff]; intro i j; rw [hper i, hper j, hc01]; split_ifs <;> rfl
    · exact hna (isAlternatingWord_iff.mpr ⟨⟨c 0, c 1, hper⟩, hnu⟩)
  rcases hmod with hm1 | hm3
  · refine card_fourPeriod_triple_le (by omega) _ 0 1 3 (fun c ↦ c 0 = c 2) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ ha hp hq j ↦ by
        fin_cases j
        · exact ha
        · exact hp
        · exact h₁.symm.trans (ha.trans h₂)
        · exact hq)
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, hna, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, _, h1, _, _⟩ :=
      constraint_interaction_leftSemiSymmetric_rightSemiSymmetric hn hl hr
    exact ⟨c, hc, h1 hm1, fun h13 ↦ hnot_alt u c hc hnu hna (h1 hm1) h13⟩
  · refine card_fourPeriod_triple_le (by omega) _ 1 0 2 (fun c ↦ c 1 = c 3) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ ha hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact ha
        · exact hq
        · exact h₁.symm.trans (ha.trans h₂))
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, hna, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, _, _, _, h3⟩ :=
      constraint_interaction_leftSemiSymmetric_rightSemiSymmetric hn hl hr
    exact ⟨c, hc, h3 hm3, fun h02 ↦ hnot_alt u c hc hnu hna h02 (h3 hm3)⟩

/-- When `5 ≤ n` and `Even n`, $|U_{\mathrm{out}} \cap U_{\mathrm{in}}| \le k * (k - 1)$. -/
theorem card_inter_excludedOutUnequal_excludedInUnequal_of_even {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) (heven : Even n) :
    #(excludedOutUnequal hS ∩ excludedInUnequal hS) ≤ k * (k - 1) := by
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨q, rfl⟩ := heven; omega
  have hnot_unif : ∀ (u : Fin n → ZMod k) (c : Fin 4 → ZMod k),
      (∀ (i : ℕ) (j : Fin 4) (h : 4 * i + j.1 < n), u ⟨4 * i + j.1, h⟩ = c j) →
      ¬ IsUniformWord (wordPrefix u) →
      c 0 = c 1 → c 1 = c 2 → c 2 = c 3 → False := fun u c hc hnu h01 h12 h23 ↦ by
    apply hnu; rw [isUniformWord_iff]; intro i j
    have hval : ∀ t : Fin (n - 1), wordPrefix u t = c 0 := fun t ↦ by
      have hm := Nat.mod_lt t.1 (by decide : 0 < 4)
      have hmod := word_apply_mod_eq hc t.1 (by omega) ⟨t.1 % 4, hm⟩ rfl
      rcases show t.1 % 4 = 0 ∨ t.1 % 4 = 1 ∨ t.1 % 4 = 2 ∨ t.1 % 4 = 3 by omega with
        h | h | h | h
      · simpa [wordPrefix_apply, h] using hmod
      · simpa [wordPrefix_apply, h, h01] using hmod
      · simpa [wordPrefix_apply, h, h01.trans h12] using hmod
      · simpa [wordPrefix_apply, h, h01.trans (h12.trans h23)] using hmod
    exact (hval i).trans (hval j).symm
  rcases hmod with hm0 | hm2
  · refine card_period_distinct_le 4 (by omega) _ 0 2 (fun c ↦ c 0 = c 1 ∧ c 2 = c 3)
      (fun u hu ↦ ?_) (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact h₁.1.symm.trans (hp.trans h₂.1)
        · exact hq
        · exact h₁.2.symm.trans (hq.trans h₂.2))
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, h0, _, _, _⟩ :=
      constraint_interaction_leftSemiSymmetric_rightSemiSymmetric hn hl hr
    have ⟨h01, h23⟩ := h0 hm0
    exact ⟨c, hc, ⟨h01, h23⟩, fun h02 ↦ hnot_unif u c hc hnu h01 (h01.symm.trans h02) h23⟩
  · refine card_period_distinct_le 4 (by omega) _ 0 1 (fun c ↦ c 0 = c 3 ∧ c 1 = c 2)
      (fun u hu ↦ ?_) (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact hq
        · exact h₁.2.symm.trans (hq.trans h₂.2)
        · exact h₁.1.symm.trans (hp.trans h₂.1))
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, _, _, h2, _⟩ :=
      constraint_interaction_leftSemiSymmetric_rightSemiSymmetric hn hl hr
    have ⟨h03, h12⟩ := h2 hm2
    exact ⟨c, hc, ⟨h03, h12⟩,
      fun h01 ↦ hnot_unif u c hc hnu h01 h12 (h12.symm.trans (h01.symm.trans h03))⟩

/-- When `5 ≤ n`, $|U_{\mathrm{out}} \cap P_{\mathrm{in}}| \le k * (k - 1)$, extending the odd-`k`
intersection bound to arbitrary `k`. -/
theorem card_inter_excludedOutUnequal_excludedInParity_le {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) :
    #(excludedOutUnequal hS ∩ excludedInParity hS) ≤ k * (k - 1) := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · refine card_period_distinct_le 3 (by omega) _ 0 1 (fun c ↦ c 1 = c 2) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact hq
        · exact h₁.symm.trans (hq.trans h₂))
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, hsym, -, -⟩ := mem_excludedInParity_prop hu.2
    obtain ⟨c, hc, h0, _, _⟩ := constraint_interaction_leftSemiSymmetric_symmetric hn hl hsym
    exact ⟨c, hc, h0 hm0, fun h01 ↦ not_uniform_prefix_of_three_period hn hc hnu h01 (h0 hm0)⟩
  · refine card_period_distinct_le 3 (by omega) _ 0 2 (fun c ↦ c 0 = c 1) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact h₁.symm.trans (hp.trans h₂)
        · exact hq)
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, hsym, -, -⟩ := mem_excludedInParity_prop hu.2
    obtain ⟨c, hc, _, h1, _⟩ := constraint_interaction_leftSemiSymmetric_symmetric hn hl hsym
    exact ⟨c, hc, h1 hm1, fun h02 ↦
      not_uniform_prefix_of_three_period hn hc hnu (h1 hm1) ((h1 hm1).symm.trans h02)⟩
  · refine card_period_distinct_le 3 (by omega) _ 0 1 (fun c ↦ c 0 = c 2) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact hq
        · exact h₁.symm.trans (hp.trans h₂))
    rw [mem_inter] at hu
    obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu.1
    obtain ⟨-, hsym, -, -⟩ := mem_excludedInParity_prop hu.2
    obtain ⟨c, hc, _, _, h2⟩ := constraint_interaction_leftSemiSymmetric_symmetric hn hl hsym
    exact ⟨c, hc, h2 hm2,
      fun h01 ↦ not_uniform_prefix_of_three_period hn hc hnu h01 (h01.symm.trans (h2 hm2))⟩

/-- When `5 ≤ n` and `Odd k`, $|P_{\mathrm{out}} \cap U_{\mathrm{in}}| \le k * (k - 1)$. -/
theorem card_inter_excludedOutParity_excludedInUnequal_of_odd_k {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) (hk : Odd k) :
    #(excludedOutParity hS ∩ excludedInUnequal hS) ≤ k * (k - 1) := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · refine card_period_distinct_le 3 (by omega) _ 0 2 (fun c ↦ c 0 = c 1) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact h₁.symm.trans (hp.trans h₂)
        · exact hq)
    rw [mem_inter] at hu
    obtain ⟨-, hsym, -, hk_nu⟩ := mem_excludedOutParity_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, h0, _, _⟩ := constraint_interaction_symmetric_rightSemiSymmetric hn hsym hr
    exact ⟨c, hc, h0 hm0, fun h02 ↦
      not_uniform_prefix_of_three_period hn hc (hk_nu hk) (h0 hm0) ((h0 hm0).symm.trans h02)⟩
  · refine card_period_distinct_le 3 (by omega) _ 0 1 (fun c ↦ c 0 = c 2) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact hq
        · exact h₁.symm.trans (hp.trans h₂))
    rw [mem_inter] at hu
    obtain ⟨-, hsym, -, hk_nu⟩ := mem_excludedOutParity_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, _, h1, _⟩ := constraint_interaction_symmetric_rightSemiSymmetric hn hsym hr
    exact ⟨c, hc, h1 hm1, fun h01 ↦
      not_uniform_prefix_of_three_period hn hc (hk_nu hk) h01 (h01.symm.trans (h1 hm1))⟩
  · refine card_period_distinct_le 3 (by omega) _ 0 1 (fun c ↦ c 1 = c 2) (fun u hu ↦ ?_)
      (fun c₁ c₂ h₁ h₂ hp hq j ↦ by
        fin_cases j
        · exact hp
        · exact hq
        · exact h₁.symm.trans (hq.trans h₂))
    rw [mem_inter] at hu
    obtain ⟨-, hsym, -, hk_nu⟩ := mem_excludedOutParity_prop hu.1
    obtain ⟨-, -, -, -, hr⟩ := mem_excludedInUnequal_prop hu.2
    obtain ⟨c, hc, _, _, h2⟩ := constraint_interaction_symmetric_rightSemiSymmetric hn hsym hr
    exact ⟨c, hc, h2 hm2,
      fun h01 ↦ not_uniform_prefix_of_three_period hn hc (hk_nu hk) h01 (h2 hm2)⟩

/-- When `5 ≤ n`, `Odd n`, and `Odd k`, $P_{\mathrm{out}} \cap P_{\mathrm{in}} = \emptyset$. -/
theorem card_inter_excludedOutParity_excludedInParity_of_odd_n {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) (hodd : Odd n)
    (hk : Odd k) :
    #(excludedOutParity hS ∩ excludedInParity hS) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter] at hu
  obtain ⟨-, hsym₁, -, hnu₁⟩ := mem_excludedOutParity_prop hu.1
  obtain ⟨-, hsym₂, -, _⟩ := mem_excludedInParity_prop hu.2
  rcases constraint_interaction_symmetric_symmetric (by omega) hsym₁ hsym₂ with
    ⟨huni, _⟩ | ⟨heven, _⟩
  · exact hnu₁ hk huni
  · exact Nat.not_odd_iff_even.mpr heven hodd

/-- When `5 ≤ n`, `Even n`, and `Odd k`,
$|P_{\mathrm{out}} \cap P_{\mathrm{in}}| \le k * (k - 1)$. -/
theorem card_inter_excludedOutParity_excludedInParity_of_even_n_odd_k {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 5 ≤ n) (heven : Even n)
    (hk : Odd k) :
    #(excludedOutParity hS ∩ excludedInParity hS) ≤ k * (k - 1) := by
  classical
  rw [← card_filter_ne_pair (k := k)]
  refine card_le_card_of_injOn (fun u ↦ (u ⟨0, by omega⟩, u ⟨1, by omega⟩))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
  · rw [Finset.mem_coe, mem_inter] at hu
    obtain ⟨-, hsym₁, -, hnu₁⟩ := mem_excludedOutParity_prop hu.1
    obtain ⟨-, hsym₂, -, _⟩ := mem_excludedInParity_prop hu.2
    rcases constraint_interaction_symmetric_symmetric (by omega) hsym₁ hsym₂ with
      ⟨huni, _⟩ | ⟨-, halt₁, -⟩
    · exact (hnu₁ hk huni).elim
    · obtain ⟨hne, _⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp halt₁
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      simpa only [wordPrefix_apply] using hne
  · rw [Finset.mem_coe, mem_inter] at hu₁ hu₂
    obtain ⟨-, hsym₁₁, -, hnu₁⟩ := mem_excludedOutParity_prop hu₁.1
    obtain ⟨-, hsym₁₂, -, _⟩ := mem_excludedInParity_prop hu₁.2
    obtain ⟨-, hsym₂₁, -, hnu₂⟩ := mem_excludedOutParity_prop hu₂.1
    obtain ⟨-, hsym₂₂, -, _⟩ := mem_excludedInParity_prop hu₂.2
    have halt₁ : IsAlternatingWord (wordPrefix u₁) ∧ IsAlternatingWord (wordSuffix u₁) := by
      rcases constraint_interaction_symmetric_symmetric (by omega) hsym₁₁ hsym₁₂ with
        ⟨huni, _⟩ | ⟨-, h⟩
      · exact (hnu₁ hk huni).elim
      · exact h
    have halt₂ : IsAlternatingWord (wordPrefix u₂) ∧ IsAlternatingWord (wordSuffix u₂) := by
      rcases constraint_interaction_symmetric_symmetric (by omega) hsym₂₁ hsym₂₂ with
        ⟨huni, _⟩ | ⟨-, h⟩
      · exact (hnu₂ hk huni).elim
      · exact h
    obtain ⟨_, hpre₁⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp halt₁.1
    obtain ⟨_, hsuf₁⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp halt₁.2
    obtain ⟨_, hpre₂⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp halt₂.1
    obtain ⟨_, hsuf₂⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp halt₂.2
    have hu0 : u₁ ⟨0, by omega⟩ = u₂ ⟨0, by omega⟩ := congrArg Prod.fst heq
    have hu1 : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩ := congrArg Prod.snd heq
    ext ⟨i, hi⟩
    by_cases hilt : i < n - 1
    · have h₁ := hpre₁ ⟨i, hilt⟩
      have h₂ := hpre₂ ⟨i, hilt⟩
      simp only [wordPrefix_apply] at h₁ h₂
      rw [h₁, h₂, hu0, hu1]
    · obtain rfl : i = n - 1 := by omega
      have hn_even : Even (n - 2) := by obtain ⟨q, rfl⟩ := heven; exact ⟨q - 1, by omega⟩
      have h₁ := hsuf₁ ⟨n - 2, by omega⟩
      have h₂ := hsuf₂ ⟨n - 2, by omega⟩
      simp only [wordSuffix_apply, hn_even, ↓reduceIte] at h₁ h₂
      have heq_idx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_idx] at h₁ h₂
      exact h₁.trans (hu1.trans h₂.symm)

end IntersectionBounds

end Papers.arxiv_2507_02526
