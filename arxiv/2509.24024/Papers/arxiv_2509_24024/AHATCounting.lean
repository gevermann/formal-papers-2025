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

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2509_24024.AHATBaseStack
import Papers.arxiv_2509_24024.BarringtonBridge
import Papers.arxiv_2509_24024.MaskingAndSMAT

/-!
# Counting LTL, Modular Past-LTL, and Regular Languages in TC⁰ via AHAT (Theorem 4a & Corollary 4)

This module proves:

- **Theorem 4, Part 1 (`main.tex:658-659`)**:
  `countingLTLMon_subset_mixedAHAT_PE` and `countingLTLMon_subset_plAHAT_PE` — every language over
  a finite alphabet definable in Counting LTL with unary numerical predicates is recognized by a
  mixed-masking AHAT with position embeddings (`InMixedAHAT_PE`), and hence by an unmasked
  piecewise-linear-score AHAT with position embeddings (`InPLAHAT_PE`).
- **Modular Past-LTL in AHAT**:
  `modPastDefinable_subset_mixedAHAT_PE` and `modPastDefinable_subset_plAHAT_PE` — every language
  definable in modular-counting Past-LTL (`PastLTLMod.ModPastDefinable`) lies in `InMixedAHAT_PE`
  and `InPLAHAT_PE`.
- **Corollary 4 (`main.tex:670-673`)**:
  `regular_inter_TC0_subset_mixedAHAT_PE_of_TC0_ssubset_NC1` and
  `regular_inter_TC0_subset_plAHAT_PE_of_TC0_ssubset_NC1` — assuming `TC⁰ ⊊ NC¹`, every regular
  language over `Bool` in `TC⁰` is recognized by an AHAT with position embeddings.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PiecewiseLinear

/-! ### Temporal `since` and `until` gadgets on `AHATBaseStack` -/

private theorem append_since {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r)
    (P Q : (w : List α) → Fin (w.length + 1) → Prop)
    (cP cQ : Fin r)
    (hcP : ∀ w i, S.out w i cP = ahatBoolReal (P w i))
    (hcQ : ∀ w i, S.out w i cQ = ahatBoolReal (Q w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cSince : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cSince = ahatBoolReal
        (∃ j : Fin (w.length + 1), j < i ∧ Q w j ∧
          ∀ k : Fin (w.length + 1), j < k → k < i → P w k)) := by
  classical
  -- Step 1: Compute `¬P` via pure PL (`1 - cP`).
  let fNotP : PiecewiseLinear r 1 :=
    (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add ((PiecewiseLinear.proj cP).smul (-1))
  let S1 := S.appendPL fNotP
  have hS1_notP : ∀ w i, S1.out w i (Fin.natAdd r 0) = ahatBoolReal (¬ P w i) := fun w i => by
    rw [S.out_appendPL_new]
    simp only [fNotP, eval_add, eval_const, eval_smul, eval_proj, neg_one_mul, hcP]
    by_cases h : P w i
    · rw [ahatBoolReal_pos h, ahatBoolReal_neg (not_not.mpr h)]; ring
    · rw [ahatBoolReal_neg h, ahatBoolReal_pos h]; ring
  -- Step 2: Compute `bad(i) := #{j < i | ¬ P w j}` via `append_leftCount_lookup`.
  obtain ⟨r2, S2, e2, cBad, _, _, hS2_old, hS2_bad, _, _⟩ :=
    append_leftCount_lookup S1 (fun w i => ¬ P w i) (Fin.natAdd r 0) hS1_notP
  -- Step 3: Append `scoreCoord(j) := 2 * (bad(j) + ¬P(j)) + Q(j)` via pure PL.
  let cNotP2 : Fin r2 := e2 (Fin.natAdd r 0)
  let cQ2 : Fin r2 := e2 (Fin.castAdd 1 cQ)
  let fSc : PiecewiseLinear r2 1 :=
    (((PiecewiseLinear.proj cBad).add (PiecewiseLinear.proj cNotP2)).smul 2).add
      (PiecewiseLinear.proj cQ2)
  let S3 := S2.appendPL fSc
  let r3 := r2 + 1
  let idxOne3 : Fin r3 := S3.baseIdx ⟨0, by omega⟩
  let cBad3 : Fin r3 := Fin.castAdd 1 cBad
  let cSc3 : Fin r3 := Fin.natAdd r2 0
  -- Step 4: Future-masked layer maximizing `scoreCoord(j)` over `j < i`;
  -- output `ReLU(avg_sc - 2 * bad(i))`.
  let A4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 ∧ col = idxOne3 then 1 else 0
  let B4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 ∧ col = cSc3 then 1 else 0
  let C4 : PiecewiseLinear (r3 + r3) 1 :=
    (((PiecewiseLinear.proj cSc3).comp (PiecewiseLinear.snd r3 r3)).add
      (((PiecewiseLinear.proj cBad3).comp (PiecewiseLinear.fst r3 r3)).smul (-2))).reluAll
  let S4 := S3.appendAttn .futureMasked A4 B4 C4
  let r4 := r3 + 1
  let eOld : Fin r → Fin r4 := fun c =>
    Fin.castAdd 1 (Fin.castAdd 1 (e2 (Fin.castAdd 1 c)))
  refine ⟨r4, S4, eOld, Fin.natAdd r3 0, ?_, ?_⟩
  · intro w i c
    rw [S3.out_appendAttn_old, S2.out_appendPL_old, hS2_old, S.out_appendPL_old]
  · intro w i
    let bad (j : Fin (w.length + 1)) : ℕ :=
      (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k).card
    have hbad3 : ∀ j, S3.out w j cBad3 = (bad j : ℝ) := fun j => by
      dsimp only [cBad3]; rw [S2.out_appendPL_old, hS2_bad]
      congr 2; ext k; simp
    have hsc3 : ∀ j, S3.out w j cSc3 =
        (2 * (bad j + if ¬ P w j then 1 else 0) + if Q w j then 1 else 0 : ℕ) := by
      intro j
      dsimp only [cSc3]; rw [S2.out_appendPL_new]
      simp only [fSc, eval_add, eval_smul, eval_proj, cNotP2, cQ2, hS2_bad, hS2_old, hS1_notP]
      dsimp only [S1]
      rw [S.out_appendPL_old, hcQ]
      simp only [ahatBoolReal_eq_ite]
      have hbc : ∀ (inst : DecidablePred (fun j_1 : Fin (w.length + 1) => j_1 < j ∧ ¬ P w j_1)),
          (@Finset.filter _ _ inst Finset.univ).card = bad j := fun _ => by
        dsimp only [bad]; congr 1; ext k; simp
      rw [hbc]
      by_cases hp : P w j <;> by_cases hq : Q w j <;> simp [hp, hq]
    have hbad_le : ∀ j : Fin (w.length + 1), j < i →
        bad j + (if ¬ P w j then 1 else 0) ≤ bad i := by
      intro j hji
      have hsub : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k) ⊆
          Finset.univ.filter (fun k : Fin (w.length + 1) => k < i ∧ ¬ P w k) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨lt_of_le_of_lt hk.1 hji, hk.2⟩
      have hsplit : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k).card =
          bad j + (if ¬ P w j then 1 else 0) := by
        have hu : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k) =
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k) ∪
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨hle, hp⟩
            rcases lt_or_eq_of_le hle with hlt | rfl
            · exact Or.inl ⟨hlt, hp⟩
            · exact Or.inr ⟨rfl, hp⟩
          · rintro (⟨hlt, hp⟩ | ⟨rfl, hp⟩)
            · exact ⟨le_of_lt hlt, hp⟩
            · exact ⟨le_rfl, hp⟩
        have hd : Disjoint
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k)
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          have h1 := (Finset.mem_filter.mp hk1).2.1
          rw [(Finset.mem_filter.mp hk2).2.1] at h1; exact lt_irrefl _ h1
        rw [hu, Finset.card_union_of_disjoint hd]
        congr 1
        by_cases hp : ¬ P w j
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) = {j} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          simp [heq, hp]
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact hp
          simp [heq, hp]
      rw [← hsplit]; exact Finset.card_le_card hsub
    have hbad_eq_iff : ∀ j : Fin (w.length + 1), j < i →
        (bad j + (if ¬ P w j then 1 else 0) = bad i ↔
          ∀ k : Fin (w.length + 1), j < k → k < i → P w k) := by
      intro j hji
      have hsub : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k) ⊆
          Finset.univ.filter (fun k : Fin (w.length + 1) => k < i ∧ ¬ P w k) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨lt_of_le_of_lt hk.1 hji, hk.2⟩
      have hsplit : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k).card =
          bad j + (if ¬ P w j then 1 else 0) := by
        have hu : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ j ∧ ¬ P w k) =
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k) ∪
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun ⟨hle, hp⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨h, hp⟩) (fun h => ⟨h, hp⟩),
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩)
              (fun ⟨h1, h2⟩ => ⟨le_of_eq h1, h2⟩)⟩
        have hd : Disjoint
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k)
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [(Finset.mem_filter.mp hk2).2.1] at hk1
          exact lt_irrefl _ (Finset.mem_filter.mp hk1).2.1
        rw [hu, Finset.card_union_of_disjoint hd]
        congr 1
        by_cases hp : ¬ P w j
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) = {j} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          simp [heq, hp]
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = j ∧ ¬ P w k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact hp
          simp [heq, hp]
      rw [← hsplit]
      constructor
      · intro heq k hjk hki
        by_contra hnp
        have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
        have hmem : k ∈ Finset.univ.filter fun k : Fin (w.length + 1) => k < i ∧ ¬ P w k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hnp⟩
        rw [← hset_eq] at hmem
        exact not_le_of_gt hjk (Finset.mem_filter.mp hmem).2.1
      · intro hall
        congr 1
        apply Finset.Subset.antisymm hsub
        intro k hk
        obtain ⟨hki, hnp⟩ := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, hnp⟩
        by_contra hgt
        exact hnp (hall k (not_le.mp hgt) hki)
    let sc4 (j : Fin i.val) : ℝ :=
      dot (A4.eval (S3.out w i)) (B4.eval (S3.out w ⟨j.val, j.isLt.trans i.isLt⟩))
    have hsc4_eq : ∀ j : Fin i.val, sc4 j = S3.out w ⟨j.val, j.isLt.trans i.isLt⟩ cSc3 := by
      intro j
      dsimp only [sc4, dot_eq_sum]
      have hr3_pos : 0 < r3 := by have := S3.hdim; omega
      rw [Finset.sum_eq_single (⟨0, hr3_pos⟩ : Fin r3)]
      · have hA : A4.eval (S3.out w i) ⟨0, hr3_pos⟩ = 1 := by
          have h0 := S3.out_baseIdx w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h0
          simpa [A4, eval_ofLinear, idxOne3] using h0
        have hB : B4.eval (S3.out w ⟨j.val, j.isLt.trans i.isLt⟩) ⟨0, hr3_pos⟩ =
            S3.out w ⟨j.val, j.isLt.trans i.isLt⟩ cSc3 := by
          simp [B4, eval_ofLinear]
        rw [hA, hB, one_mul]
      · intro t _ ht
        have hA0 : A4.eval (S3.out w i) t = 0 := by
          have hv : t.val ≠ 0 := fun h => ht (Fin.ext h)
          simp only [A4, eval_ofLinear, hv, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        rw [hA0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [S3.out_appendAttn_futureMasked_new]
    change (C4.eval (appendVec (S3.out w i)
      (fun c => ∑ j : Fin i.val, aha sc4 j * S3.out w ⟨j.val, j.isLt.trans i.isLt⟩ c))) 0 = _
    simp only [C4, eval_reluAll, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, hbad3]
    by_cases hi0 : i.val = 0
    · have hbad0 : bad i = 0 := by
        dsimp only [bad]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk; have := Fin.lt_def.mp hk.1; omega
      have hsum0 : (∑ j : Fin i.val,
          aha sc4 j * S3.out w ⟨j.val, j.isLt.trans i.isLt⟩ cSc3) = 0 :=
        Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      have hnot : ¬ ∃ j : Fin (w.length + 1), j < i ∧ Q w j ∧
          ∀ k : Fin (w.length + 1), j < k → k < i → P w k := by
        rintro ⟨j, hji, _⟩; have := Fin.lt_def.mp hji; omega
      rw [ahatBoolReal_neg hnot]; simp [hsum0, hbad0]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hne : (Finset.univ : Finset (Fin i.val)).Nonempty := ⟨⟨0, hipos⟩, Finset.mem_univ _⟩
      obtain ⟨jmax, _, hjmax⟩ := Finset.univ.exists_max_image sc4 hne
      have hsum_eq_max : (∑ j : Fin i.val,
          aha sc4 j * S3.out w ⟨j.val, j.isLt.trans i.isLt⟩ cSc3) = sc4 jmax := by
        simp_rw [← hsc4_eq]
        simp only [aha_eq_ite, ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        let Pmax := Finset.univ.filter fun j : Fin i.val => ∀ k : Fin i.val, sc4 k ≤ sc4 j
        have hPne : Pmax.Nonempty :=
          ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hjmax k (Finset.mem_univ _)⟩⟩
        have hPpos : (0 : ℝ) < (Pmax.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
        have hval : ∀ j ∈ Pmax, sc4 j = sc4 jmax := fun j hj =>
          le_antisymm (hjmax j (Finset.mem_univ _)) ((Finset.mem_filter.mp hj).2 jmax)
        have hset : (Finset.univ.filter fun a : Fin i.val =>
            a ∈ Finset.univ.filter fun j : Fin i.val => ∀ k : Fin i.val, sc4 k ≤ sc4 j) = Pmax := by
          ext j; simp [Pmax]
        rw [hset, Finset.sum_congr rfl fun j hj => by rw [hval j hj]]
        simp [Pmax, ne_of_gt hPpos]
      rw [hsum_eq_max]
      by_cases hsince : ∃ j : Fin (w.length + 1), j < i ∧ Q w j ∧
          ∀ k : Fin (w.length + 1), j < k → k < i → P w k
      · rw [ahatBoolReal_pos hsince]
        obtain ⟨j0, hj0_lt, hj0_Q, hj0_P⟩ := hsince
        have hj0_val : sc4 ⟨j0.val, Fin.lt_def.mp hj0_lt⟩ = 2 * (bad i : ℝ) + 1 := by
          rw [hsc4_eq, hsc3]
          have heq := (hbad_eq_iff j0 hj0_lt).mpr hj0_P
          have hfin : (⟨j0.val, (Fin.lt_def.mp hj0_lt).trans i.isLt⟩ : Fin (w.length + 1)) = j0 :=
            Fin.ext rfl
          rw [hfin, heq]; simp [hj0_Q]
        have hjmax_le : sc4 jmax ≤ 2 * (bad i : ℝ) + 1 := by
          rw [hsc4_eq, hsc3]
          have hle := hbad_le ⟨jmax.val, jmax.isLt.trans i.isLt⟩ (Fin.lt_def.mpr jmax.isLt)
          have hqle : (if Q w ⟨jmax.val, jmax.isLt.trans i.isLt⟩ then 1 else 0) ≤ 1 := by
            split_ifs <;> omega
          have hnat : 2 * (bad ⟨jmax.val, jmax.isLt.trans i.isLt⟩ +
              if ¬ P w ⟨jmax.val, jmax.isLt.trans i.isLt⟩ then 1 else 0) +
              (if Q w ⟨jmax.val, jmax.isLt.trans i.isLt⟩ then 1 else 0) ≤ 2 * bad i + 1 := by omega
          exact_mod_cast hnat
        have hge := hjmax ⟨j0.val, Fin.lt_def.mp hj0_lt⟩ (Finset.mem_univ _)
        have heq_max : sc4 jmax = 2 * (bad i : ℝ) + 1 := le_antisymm hjmax_le (hj0_val ▸ hge)
        rw [heq_max]; norm_num
      · rw [ahatBoolReal_neg hsince]
        have hjmax_le : sc4 jmax ≤ 2 * (bad i : ℝ) := by
          rw [hsc4_eq, hsc3]
          let j' : Fin (w.length + 1) := ⟨jmax.val, jmax.isLt.trans i.isLt⟩
          have hj'lt : j' < i := Fin.lt_def.mpr jmax.isLt
          have hle := hbad_le j' hj'lt
          have hnat : 2 * (bad j' + if ¬ P w j' then 1 else 0) + (if Q w j' then 1 else 0) ≤
              2 * bad i := by
            by_cases heq : bad j' + (if ¬ P w j' then 1 else 0) = bad i
            · have hnq : ¬ Q w j' := fun hq =>
                hsince ⟨j', hj'lt, hq, (hbad_eq_iff j' hj'lt).mp heq⟩
              rw [heq]; simp [hnq]
            · have hqle : (if Q w j' then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega
          exact_mod_cast hnat
        exact max_eq_left (by linarith)

private theorem append_until {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r)
    (P Q : (w : List α) → Fin (w.length + 1) → Prop)
    (cP cQ : Fin r)
    (hcP : ∀ w i, S.out w i cP = ahatBoolReal (P w i))
    (hcQ : ∀ w i, S.out w i cQ = ahatBoolReal (Q w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cUntil : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cUntil = ahatBoolReal
        (∃ j : Fin (w.length + 1), i < j ∧ Q w j ∧
          ∀ k : Fin (w.length + 1), i < k → k < j → P w k)) := by
  classical
  -- Step 1: Compute `¬P` via pure PL.
  let fNotP : PiecewiseLinear r 1 :=
    (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add ((PiecewiseLinear.proj cP).smul (-1))
  let S1 := S.appendPL fNotP
  have hS1_notP : ∀ w i, S1.out w i (Fin.natAdd r 0) = ahatBoolReal (¬ P w i) := fun w i => by
    rw [S.out_appendPL_new]
    simp only [fNotP, eval_add, eval_const, eval_smul, eval_proj, neg_one_mul, hcP]
    by_cases h : P w i
    · rw [ahatBoolReal_pos h, ahatBoolReal_neg (not_not.mpr h)]; ring
    · rw [ahatBoolReal_neg h, ahatBoolReal_pos h]; ring
  -- Step 2: Compute `bad(j) = #{k < j | ¬P k}` and `-(bad(j)^2)`.
  obtain ⟨r2, S2, e2, cBad, cBadSq, _, hS2_old, hS2_bad, hS2_badSq, _⟩ :=
    append_leftCount_lookup S1 (fun w i => ¬ P w i) (Fin.natAdd r 0) hS1_notP
  -- Step 3: Compute `target(i) := bad(i) + ¬P(i)` via pure PL.
  let cNotP2 : Fin r2 := e2 (Fin.natAdd r 0)
  let cQ2 : Fin r2 := e2 (Fin.castAdd 1 cQ)
  let fTgt : PiecewiseLinear r2 1 := (PiecewiseLinear.proj cBad).add (PiecewiseLinear.proj cNotP2)
  let S3 := S2.appendPL fTgt
  let r3 := r2 + 1
  let idxOne3 : Fin r3 := S3.baseIdx ⟨0, by omega⟩
  let idxPos3 : Fin r3 := S3.baseIdx ⟨1, by omega⟩
  let idxPosSc3 : Fin r3 := S3.baseIdx ⟨6, by omega⟩
  let cBad3 : Fin r3 := Fin.castAdd 1 cBad
  let cBadSq3 : Fin r3 := Fin.castAdd 1 cBadSq
  let cQ3 : Fin r3 := Fin.castAdd 1 cQ2
  let cTgt3 : Fin r3 := Fin.natAdd r2 0
  -- Step 4: Unmasked layer with score
  -- `2 * target(i) * bad(j) - bad(j)^2 + (1/2) * Q(j) + j / (4*(n+1))`.
  let A4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 then (if col = cTgt3 then 2 else 0)
    else if row.val = 1 then (if col = idxOne3 then 1 else 0)
    else if row.val = 2 then (if col = idxOne3 then (1 / 2 : ℝ) else 0)
    else if row.val = 3 then (if col = idxOne3 then 1 else 0)
    else 0
  let B4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 then (if col = cBad3 then 1 else 0)
    else if row.val = 1 then (if col = cBadSq3 then 1 else 0)
    else if row.val = 2 then (if col = cQ3 then 1 else 0)
    else if row.val = 3 then (if col = idxPosSc3 then 1 else 0)
    else 0
  let vBad := (PiecewiseLinear.proj cBad3).comp (PiecewiseLinear.snd r3 r3)
  let vQ := (PiecewiseLinear.proj cQ3).comp (PiecewiseLinear.snd r3 r3)
  let vPos := (PiecewiseLinear.proj idxPos3).comp (PiecewiseLinear.snd r3 r3)
  let xTgt := (PiecewiseLinear.proj cTgt3).comp (PiecewiseLinear.fst r3 r3)
  let xPos := (PiecewiseLinear.proj idxPos3).comp (PiecewiseLinear.fst r3 r3)
  let absDiff := ((vBad.add (xTgt.smul (-1))).reluAll).add ((xTgt.add (vBad.smul (-1))).reluAll)
  let notQ := (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add (vQ.smul (-1))
  let notGt := ((xPos.add (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ)))).add
    (vPos.smul (-1))).reluAll
  let C4 : PiecewiseLinear (r3 + r3) 1 :=
    ((PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add
      ((absDiff.add (notQ.add notGt)).smul (-1))).reluAll
  let S4 := S3.appendAttn .unmasked A4 B4 C4
  let r4 := r3 + 1
  let eOld : Fin r → Fin r4 := fun c =>
    Fin.castAdd 1 (Fin.castAdd 1 (e2 (Fin.castAdd 1 c)))
  refine ⟨r4, S4, eOld, Fin.natAdd r3 0, ?_, ?_⟩
  · intro w i c
    rw [S3.out_appendAttn_old, S2.out_appendPL_old, hS2_old, S.out_appendPL_old]
  · intro w i
    let bad (j : Fin (w.length + 1)) : ℕ :=
      (Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k).card
    let tgt : ℕ := bad i + if ¬ P w i then 1 else 0
    have hbad3 : ∀ j, S3.out w j cBad3 = (bad j : ℝ) := fun j => by
      dsimp only [cBad3]; rw [S2.out_appendPL_old, hS2_bad]; congr 2; ext k; simp
    have hbadSq3 : ∀ j, S3.out w j cBadSq3 = -((bad j : ℝ) ^ 2) := fun j => by
      dsimp only [cBadSq3]; rw [S2.out_appendPL_old, hS2_badSq]; congr 4; ext k; simp
    have hQ3 : ∀ j, S3.out w j cQ3 = if Q w j then 1 else 0 := fun j => by
      dsimp only [cQ3, cQ2]
      rw [S2.out_appendPL_old, hS2_old, S.out_appendPL_old, hcQ, ahatBoolReal_eq_ite]
    have hTgt3 : S3.out w i cTgt3 = (tgt : ℝ) := by
      dsimp only [cTgt3]; rw [S2.out_appendPL_new]
      simp only [fTgt, eval_add, eval_proj, cNotP2, hS2_bad, hS2_old, hS1_notP, tgt,
        ahatBoolReal_eq_ite]
      have hbc : ∀ (inst : DecidablePred (fun j_1 : Fin (w.length + 1) => j_1 < i ∧ ¬ P w j_1)),
          (@Finset.filter _ _ inst Finset.univ).card = bad i := fun _ => by
        dsimp only [bad]; congr 1; ext k; simp
      rw [hbc]
      by_cases hp : P w i <;> simp [hp]
    have hbad_eq_tgt : ∀ j : Fin (w.length + 1), i < j →
        (bad j = tgt ↔ ∀ k : Fin (w.length + 1), i < k → k < j → P w k) := by
      intro j hij
      have hsub : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ i ∧ ¬ P w k) ⊆
          Finset.univ.filter (fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨lt_of_le_of_lt hk.1 hij, hk.2⟩
      have hsplit : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ i ∧ ¬ P w k).card =
          tgt := by
        have hu : (Finset.univ.filter fun k : Fin (w.length + 1) => k ≤ i ∧ ¬ P w k) =
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < i ∧ ¬ P w k) ∪
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = i ∧ ¬ P w k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun ⟨hle, hp⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨h, hp⟩) (fun h => ⟨h, hp⟩),
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩)
              (fun ⟨h1, h2⟩ => ⟨le_of_eq h1, h2⟩)⟩
        have hd : Disjoint
            (Finset.univ.filter fun k : Fin (w.length + 1) => k < i ∧ ¬ P w k)
            (Finset.univ.filter fun k : Fin (w.length + 1) => k = i ∧ ¬ P w k) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [(Finset.mem_filter.mp hk2).2.1] at hk1
          exact lt_irrefl _ (Finset.mem_filter.mp hk1).2.1
        rw [hu, Finset.card_union_of_disjoint hd]
        dsimp only [tgt]; congr 1
        by_cases hp : ¬ P w i
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = i ∧ ¬ P w k) = {i} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          simp [heq, hp]
        · have heq : (Finset.univ.filter fun k : Fin (w.length + 1) => k = i ∧ ¬ P w k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact hp
          simp [heq, hp]
      rw [← hsplit]
      constructor
      · intro heq k hik hkj
        by_contra hnp
        have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq)
        have hmem : k ∈ Finset.univ.filter fun k : Fin (w.length + 1) => k < j ∧ ¬ P w k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj, hnp⟩
        rw [← hset_eq] at hmem
        exact not_le_of_gt hik (Finset.mem_filter.mp hmem).2.1
      · intro hall
        dsimp only [bad]
        congr 1
        apply Finset.Subset.antisymm _ hsub
        intro k hk
        obtain ⟨hkj, hnp⟩ := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, hnp⟩
        by_contra hgt
        exact hnp (hall k (not_le.mp hgt) hkj)
    let sc4 (j : Fin (w.length + 1)) : ℝ := dot (A4.eval (S3.out w i)) (B4.eval (S3.out w j))
    have hsc4 : ∀ j : Fin (w.length + 1),
        sc4 j = (tgt : ℝ) ^ 2 - ((bad j : ℝ) - (tgt : ℝ)) ^ 2 +
          (1 / 2 : ℝ) * (if Q w j then 1 else 0) +
          (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by
      intro j
      dsimp only [sc4, dot_eq_sum]
      have hr3_ge4 : 4 ≤ r3 := by have := S3.hdim; omega
      let s4 : Finset (Fin r3) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ s4) (fun t _ ht => by
        simp only [s4, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have hv0 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
        have hv1 : t.val ≠ 1 := fun h => ht.2.1 (Fin.ext h)
        have hv2 : t.val ≠ 2 := fun h => ht.2.2.1 (Fin.ext h)
        have hv3 : t.val ≠ 3 := fun h => ht.2.2.2 (Fin.ext h)
        have hA0 : A4.eval (S3.out w i) t = 0 := by
          simp only [A4, eval_ofLinear, hv0, hv1, hv2, hv3, ↓reduceIte, zero_mul,
            Finset.sum_const_zero]
        rw [hA0, zero_mul])]
      have h01 : (⟨0, by omega⟩ : Fin r3) ∉
          ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin r3)) := by
        simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin r3) ∉
          ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin r3)) := by
        simp [Fin.ext_iff]
      have h23 : (⟨2, by omega⟩ : Fin r3) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
      have hOne : S3.out w i idxOne3 = 1 := by
        have h := S3.out_baseIdx w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h; exact h
      have hSc : S3.out w j idxPosSc3 = (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by
        have h := S3.out_baseIdx w j ⟨6, by omega⟩; rw [ahatBaseSeq_c6] at h; exact h
      have hA0 : A4.eval (S3.out w i) ⟨0, by omega⟩ = 2 * (tgt : ℝ) := by
        simp [A4, eval_ofLinear, hTgt3]
      have hA1 : A4.eval (S3.out w i) ⟨1, by omega⟩ = 1 := by simp [A4, eval_ofLinear, hOne]
      have hA2 : A4.eval (S3.out w i) ⟨2, by omega⟩ = 1 / 2 := by simp [A4, eval_ofLinear, hOne]
      have hA3 : A4.eval (S3.out w i) ⟨3, by omega⟩ = 1 := by simp [A4, eval_ofLinear, hOne]
      have hB0 : B4.eval (S3.out w j) ⟨0, by omega⟩ = (bad j : ℝ) := by
        simp [B4, eval_ofLinear, hbad3]
      have hB1 : B4.eval (S3.out w j) ⟨1, by omega⟩ = -((bad j : ℝ) ^ 2) := by
        simp [B4, eval_ofLinear, hbadSq3]
      have hB2 : B4.eval (S3.out w j) ⟨2, by omega⟩ = if Q w j then 1 else 0 := by
        simp [B4, eval_ofLinear, hQ3]
      have hB3 : B4.eval (S3.out w j) ⟨3, by omega⟩ =
          (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by
        simp [B4, eval_ofLinear, hSc]
      rw [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]; ring
    have hsc_inj : ∀ j₁ j₂ : Fin (w.length + 1), j₁ ≠ j₂ → sc4 j₁ ≠ sc4 j₂ := by
      intro j₁ j₂ hne heq
      rw [hsc4 j₁, hsc4 j₂] at heq
      have hden : (0 : ℝ) < 4 * ((w.length + 1 : ℕ) : ℝ) := by positivity
      have hfrac_lt : ∀ j : Fin (w.length + 1),
          (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) < 1 / 4 := by
        intro j
        rw [div_lt_div_iff₀ hden (by norm_num)]
        have hj : (j.val : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
        linarith
      have hfrac_nn : ∀ j : Fin (w.length + 1),
          0 ≤ (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) :=
        fun j => div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
      let h1 : ℤ := -2 * ((bad j₁ : ℤ) - (tgt : ℤ)) ^ 2 + (if Q w j₁ then 1 else 0)
      let h2 : ℤ := -2 * ((bad j₂ : ℤ) - (tgt : ℤ)) ^ 2 + (if Q w j₂ then 1 else 0)
      have hmul2 : (h1 : ℝ) + 2 * ((j₁.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ))) =
          (h2 : ℝ) + 2 * ((j₂.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ))) := by
        dsimp only [h1, h2]
        push_cast at heq ⊢
        linarith
      have hdiff_lt : |(h1 : ℝ) - (h2 : ℝ)| < 1 := by
        have h1' := hfrac_lt j₁; have h2' := hfrac_lt j₂
        have hn1 := hfrac_nn j₁; have hn2 := hfrac_nn j₂
        rw [abs_lt]; constructor <;> linarith
      have hh_eq : h1 = h2 := by
        have hlt1 : |h1 - h2| < 1 := by
          have : ((|h1 - h2| : ℤ) : ℝ) < (1 : ℝ) := by
            simpa [Int.cast_abs, Int.cast_sub] using hdiff_lt
          exact_mod_cast this
        rcases lt_trichotomy (h1 - h2) 0 with h | h | h
        · rw [abs_of_neg h] at hlt1; omega
        · omega
        · rw [abs_of_pos h] at hlt1; omega
      have hj_eq : (j₁.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) =
          (j₂.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by
        rw [hh_eq] at hmul2; linarith
      have hval_eq : (j₁.val : ℝ) = (j₂.val : ℝ) :=
        (div_left_inj₀ (ne_of_gt hden)).mp hj_eq
      exact hne (Fin.ext (by exact_mod_cast hval_eq))
    have hne_u : (Finset.univ : Finset (Fin (w.length + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    obtain ⟨jStar, _, hjStar_max⟩ := Finset.univ.exists_max_image sc4 hne_u
    have huniq : ∀ j : Fin (w.length + 1), j ≠ jStar → sc4 j < sc4 jStar := fun j hj =>
      lt_of_le_of_ne (hjStar_max j (Finset.mem_univ _)) (hsc_inj j jStar hj)
    rw [S3.out_appendAttn_unmasked_new]
    change (C4.eval (appendVec (S3.out w i) (fun c => ∑ j, aha sc4 j * S3.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc4 (S3.out w) jStar huniq]
    have hpos_i : S3.out w i idxPos3 = (i.val : ℝ) := by
      have h := S3.out_baseIdx w i ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h; exact h
    have hpos_s : S3.out w jStar idxPos3 = (jStar.val : ℝ) := by
      have h := S3.out_baseIdx w jStar ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h; exact h
    have hC4_eval : (C4.eval (appendVec (S3.out w i) (S3.out w jStar))) 0 =
        max (0 : ℝ) (1 - (max 0 ((bad jStar : ℝ) - (tgt : ℝ)) +
            max 0 ((tgt : ℝ) - (bad jStar : ℝ)) +
            (1 - (if Q w jStar then (1 : ℝ) else 0)) +
            max 0 ((i.val : ℝ) + 1 - (jStar.val : ℝ)))) := by
      simp only [C4, absDiff, notQ, notGt, vBad, vQ, vPos, xTgt, xPos, eval_reluAll, eval_add,
        eval_smul, eval_const, eval_comp, eval_proj, eval_fst, eval_snd, fstVec_appendVec,
        sndVec_appendVec, neg_one_mul, hbad3, hQ3, hTgt3, hpos_i, hpos_s]
      ring_nf
    rw [hC4_eval]
    by_cases hunt : ∃ j : Fin (w.length + 1), i < j ∧ Q w j ∧
        ∀ k : Fin (w.length + 1), i < k → k < j → P w k
    · rw [ahatBoolReal_pos hunt]
      obtain ⟨j0, hj0_gt, hj0_Q, hj0_P⟩ := hunt
      have hj0_bad : bad j0 = tgt := (hbad_eq_tgt j0 hj0_gt).mpr hj0_P
      have hge := hjStar_max j0 (Finset.mem_univ _)
      rw [hsc4 j0, hsc4 jStar, hj0_bad] at hge
      simp only [hj0_Q, ↓reduceIte] at hge
      have hden : (0 : ℝ) < 4 * ((w.length + 1 : ℕ) : ℝ) := by positivity
      have hfrac_lt : ∀ j : Fin (w.length + 1),
          (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) < 1 / 4 := by
        intro j; rw [div_lt_div_iff₀ hden (by norm_num)]
        have hj : (j.val : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
        linarith
      have hfrac_nn : ∀ j : Fin (w.length + 1),
          0 ≤ (j.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) :=
        fun j => div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
      have hjS_bad : bad jStar = tgt := by
        by_contra hne
        have hsq : (1 : ℝ) ≤ ((bad jStar : ℝ) - (tgt : ℝ)) ^ 2 := by
          have hz : (1 : ℤ) ≤ ((bad jStar : ℤ) - (tgt : ℤ)) ^ 2 := by
            have hneZ : (bad jStar : ℤ) - (tgt : ℤ) ≠ 0 := by omega
            have hpos := sq_pos_of_ne_zero hneZ; omega
          exact_mod_cast hz
        have hqle : (if Q w jStar then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith [hfrac_lt jStar, hfrac_nn j0]
      have hjS_Q : Q w jStar := by
        by_contra hnq
        simp only [hjS_bad, sub_self, sq, mul_zero, sub_zero, hnq, ↓reduceIte, add_zero] at hge
        linarith [hfrac_lt jStar, hfrac_nn j0]
      have hjS_gt : i < jStar := by
        simp only [hjS_bad, sub_self, sq, mul_zero, sub_zero, hjS_Q, ↓reduceIte, mul_one] at hge
        have hj0_le : (j0.val : ℝ) ≤ (jStar.val : ℝ) := by
          have : (j0.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) ≤
              (jStar.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by linarith
          exact (div_le_div_iff_of_pos_right hden).mp this
        have hj0_leN : j0.val ≤ jStar.val := by exact_mod_cast hj0_le
        exact lt_of_lt_of_le hj0_gt (Fin.le_def.mpr hj0_leN)
      have hjS_ge : (i.val : ℝ) + 1 ≤ (jStar.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Fin.lt_def.mp hjS_gt))
      simp [hjS_bad, hjS_Q, max_eq_left (by linarith : (i.val : ℝ) + 1 - (jStar.val : ℝ) ≤ 0)]
    · rw [ahatBoolReal_neg hunt]
      have hbad_or : bad jStar ≠ tgt ∨ ¬ Q w jStar ∨ ¬ i < jStar := by
        by_contra h
        push Not at h
        obtain ⟨hb, hq, hgt⟩ := h
        exact hunt ⟨jStar, hgt, hq, (hbad_eq_tgt jStar hgt).mp hb⟩
      have hpen : (1 : ℝ) ≤ max 0 ((bad jStar : ℝ) - (tgt : ℝ)) +
          max 0 ((tgt : ℝ) - (bad jStar : ℝ)) +
          (1 - (if Q w jStar then (1 : ℝ) else 0)) +
          max 0 ((i.val : ℝ) + 1 - (jStar.val : ℝ)) := by
        have hnn1 : 0 ≤ max (0 : ℝ) ((bad jStar : ℝ) - (tgt : ℝ)) := le_max_left _ _
        have hnn2 : 0 ≤ max (0 : ℝ) ((tgt : ℝ) - (bad jStar : ℝ)) := le_max_left _ _
        have hnn3 : 0 ≤ 1 - (if Q w jStar then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnn4 : 0 ≤ max (0 : ℝ) ((i.val : ℝ) + 1 - (jStar.val : ℝ)) := le_max_left _ _
        rcases hbad_or with hne | hnq | hngt
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (1 : ℝ) ≤ (tgt : ℝ) - (bad jStar : ℝ) := by
              have : (bad jStar : ℝ) + 1 ≤ (tgt : ℝ) := by exact_mod_cast hlt
              linarith
            linarith [le_max_right (0 : ℝ) ((tgt : ℝ) - (bad jStar : ℝ))]
          · have h1 : (1 : ℝ) ≤ (bad jStar : ℝ) - (tgt : ℝ) := by
              have : (tgt : ℝ) + 1 ≤ (bad jStar : ℝ) := by exact_mod_cast hgt
              linarith
            linarith [le_max_right (0 : ℝ) ((bad jStar : ℝ) - (tgt : ℝ))]
        · simp only [hnq, ↓reduceIte, sub_zero]; linarith
        · have hle : jStar.val ≤ i.val := not_lt.mp (fun h => hngt (Fin.lt_def.mpr h))
          have h1 : (1 : ℝ) ≤ (i.val : ℝ) + 1 - (jStar.val : ℝ) := by
            have : (jStar.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
            linarith
          linarith [le_max_right (0 : ℝ) ((i.val : ℝ) + 1 - (jStar.val : ℝ))]
      exact max_eq_left (by linarith)

/-! ### Theorem 4a (`main.tex:658-659`): Counting LTL with unary predicates in AHAT with PEs -/

mutual
private def countingFormulaMons {α : Type*} : CountingFormula α → List (Set ℕ)
  | .letter _ => []
  | .mon U => [U]
  | .falsum => []
  | .imp φ ψ => countingFormulaMons φ ++ countingFormulaMons ψ
  | .prev φ => countingFormulaMons φ
  | .next φ => countingFormulaMons φ
  | .since φ ψ => countingFormulaMons φ ++ countingFormulaMons ψ
  | .until φ ψ => countingFormulaMons φ ++ countingFormulaMons ψ
  | .le t₁ t₂ => countingTermMons t₁ ++ countingTermMons t₂

private def countingTermMons {α : Type*} : CountingTerm α → List (Set ℕ)
  | .const _ => []
  | .leftCount φ => countingFormulaMons φ
  | .rightCount φ => countingFormulaMons φ
  | .add t₁ t₂ => countingTermMons t₁ ++ countingTermMons t₂
  | .sub t₁ t₂ => countingTermMons t₁ ++ countingTermMons t₂
end

private theorem compile_counting {α : Type*} [Fintype α] (Us : List (Set ℕ)) :
    (∀ (φ : CountingFormula α), (∀ U ∈ countingFormulaMons φ, U ∈ Us) →
      ∀ {r : ℕ} (S : AHATBaseStack (α := α) Us r),
        ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cOut : Fin r'),
          (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
          (∀ w i, S'.out w i cOut = ahatBoolReal (φ.eval w i))) ∧
    (∀ (t : CountingTerm α), (∀ U ∈ countingTermMons t, U ∈ Us) →
      ∀ {r : ℕ} (S : AHATBaseStack (α := α) Us r),
        ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cOut : Fin r'),
          (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
          (∀ w i, S'.out w i cOut = (t.eval w i : ℝ))) := by
  let e := Fintype.equivFin α
  suffices hboth : ∀ (n : ℕ),
      (∀ (φ : CountingFormula α), sizeOf φ ≤ n → (∀ U ∈ countingFormulaMons φ, U ∈ Us) →
        ∀ {r : ℕ} (S : AHATBaseStack (α := α) Us r),
          ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cOut : Fin r'),
            (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
            (∀ w i, S'.out w i cOut = ahatBoolReal (φ.eval w i))) ∧
      (∀ (t : CountingTerm α), sizeOf t ≤ n → (∀ U ∈ countingTermMons t, U ∈ Us) →
        ∀ {r : ℕ} (S : AHATBaseStack (α := α) Us r),
          ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cOut : Fin r'),
            (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
            (∀ w i, S'.out w i cOut = (t.eval w i : ℝ))) by
    exact ⟨fun φ hU {r} S => (hboth (sizeOf φ)).1 φ le_rfl hU S,
      fun t hU {r} S => (hboth (sizeOf t)).2 t le_rfl hU S⟩
  intro n
  induction n with
  | zero =>
    constructor
    · intro φ hsz; cases φ <;> simp at hsz
    · intro t hsz; cases t <;> simp at hsz
  | succ n ih =>
    constructor
    · intro φ hsz hU r S
      cases φ with
      | letter a =>
        refine ⟨r, S, id, S.baseIdx ⟨7 + (e a).val, by omega⟩, fun _ _ _ => rfl, fun w i => ?_⟩
        rw [S.out_baseIdx, ahatBaseSeq_letter]; rfl
      | mon U =>
        have hmem : U ∈ Us := hU U (by simp [countingFormulaMons])
        obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hmem
        refine ⟨r, S, id, S.baseIdx ⟨7 + Fintype.card α + m, by omega⟩,
          fun _ _ _ => rfl, fun w i => ?_⟩
        rw [S.out_baseIdx, ahatBaseSeq_mon Us w i ⟨m, hm⟩]
        apply ahatBoolReal_congr
        simp [CountingFormula.eval_mon, hget]
      | falsum =>
        refine ⟨r + 1, S.appendPL (PiecewiseLinear.zero r 1), Fin.castAdd 1, Fin.natAdd r 0,
          fun w i c => S.out_appendPL_old _ w i c, fun w i => by
            rw [S.out_appendPL_new, eval_zero, Pi.zero_apply]
            exact (ahatBoolReal_neg (by simp [CountingFormula.eval_falsum])).symm⟩
      | imp φ₁ φ₂ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf φ₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.1 φ₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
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
        by_cases hp1 : φ₁.eval w i <;> by_cases hp2 : φ₂.eval w i
        · rw [ahatBoolReal_pos hp1, ahatBoolReal_pos hp2, ahatBoolReal_pos (fun _ => hp2)]; norm_num
        · rw [ahatBoolReal_pos hp1, ahatBoolReal_neg hp2,
            ahatBoolReal_neg (fun h => hp2 (h hp1))]; norm_num
        · rw [ahatBoolReal_neg hp1, ahatBoolReal_pos hp2, ahatBoolReal_pos (fun _ => hp2)]; norm_num
        · rw [ahatBoolReal_neg hp1, ahatBoolReal_neg hp2,
            ahatBoolReal_pos (fun h => absurd h hp1)]; norm_num
      | prev φ₁ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hU S
        obtain ⟨r2, S2, e2, cOut, hS2_old, hS2_out⟩ :=
          append_prev S1 (fun w i => φ₁.eval w i) c1 hS1_out
        exact ⟨r2, S2, fun c => e2 (e1 c), cOut,
          fun w i c => (hS2_old w i (e1 c)).trans (hS1_old w i c), hS2_out⟩
      | next φ₁ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hU S
        obtain ⟨r2, S2, e2, cOut, hS2_old, hS2_out⟩ :=
          append_next S1 (fun w i => φ₁.eval w i) c1 hS1_out
        exact ⟨r2, S2, fun c => e2 (e1 c), cOut,
          fun w i c => (hS2_old w i (e1 c)).trans (hS1_old w i c), hS2_out⟩
      | since φ₁ φ₂ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf φ₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.1 φ₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
        obtain ⟨r3, S3, e3, cOut, hS3_old, hS3_out⟩ := append_since S2 (fun w i => φ₁.eval w i)
          (fun w i => φ₂.eval w i) (e2 c1) c2
          (fun w i => (hS2_old w i c1).trans (hS1_out w i)) hS2_out
        exact ⟨r3, S3, fun c => e3 (e2 (e1 c)), cOut,
          fun w i c => (hS3_old w i _).trans ((hS2_old w i _).trans (hS1_old w i c)), hS3_out⟩
      | «until» φ₁ φ₂ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf φ₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.1 φ₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
        obtain ⟨r3, S3, e3, cOut, hS3_old, hS3_out⟩ := append_until S2 (fun w i => φ₁.eval w i)
          (fun w i => φ₂.eval w i) (e2 c1) c2
          (fun w i => (hS2_old w i c1).trans (hS1_out w i)) hS2_out
        exact ⟨r3, S3, fun c => e3 (e2 (e1 c)), cOut,
          fun w i c => (hS3_old w i _).trans ((hS2_old w i _).trans (hS1_old w i c)), hS3_out⟩
      | le t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
        let diff := (PiecewiseLinear.proj c2).add ((PiecewiseLinear.proj (e2 c1)).smul (-1))
        let fLe : PiecewiseLinear r2 1 :=
          ((diff.add (PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ)))).reluAll).add
            ((diff.reluAll).smul (-1))
        refine ⟨r2 + 1, S2.appendPL fLe, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
        rw [S2.out_appendPL_new]
        simp only [fLe, diff, eval_add, eval_smul, eval_reluAll, eval_const, eval_proj,
          neg_one_mul, hS2_old, hS1_out, hS2_out, CountingFormula.eval_le]
        by_cases hle : t₁.eval w i ≤ t₂.eval w i
        · have hR : (0 : ℝ) ≤ (t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) := by
            have : (t₁.eval w i : ℝ) ≤ (t₂.eval w i : ℝ) := by exact_mod_cast hle
            linarith
          rw [ahatBoolReal_pos hle, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · have hR : (t₂.eval w i : ℝ) - (t₁.eval w i : ℝ) ≤ -1 := by
            have hlt : t₂.eval w i + 1 ≤ t₁.eval w i := by omega
            have : (t₂.eval w i : ℝ) + 1 ≤ (t₁.eval w i : ℝ) := by exact_mod_cast hlt
            linarith
          rw [ahatBoolReal_neg hle, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · intro t hsz hU r S
      cases t with
      | const c =>
        refine ⟨r + 1, S.appendPL (PiecewiseLinear.const (fun _ : Fin 1 => (c : ℝ))),
          Fin.castAdd 1, Fin.natAdd r 0,
          fun w i c' => S.out_appendPL_old _ w i c', fun w i => by
            rw [S.out_appendPL_new]; simp [CountingTerm.eval_const]⟩
      | leftCount φ₁ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hU S
        obtain ⟨r2, S2, e2, cCnt, _, _, hS2_old, hS2_cnt, _, _⟩ :=
          append_leftCount_lookup S1 (fun w i => φ₁.eval w i) c1 hS1_out
        refine ⟨r2, S2, fun c => e2 (e1 c), cCnt,
          fun w i c => (hS2_old w i (e1 c)).trans (hS1_old w i c), fun w i => ?_⟩
        simpa [CountingTerm.eval_leftCount] using hS2_cnt w i
      | rightCount φ₁ =>
        have h1 : sizeOf φ₁ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.1 φ₁ h1 hU S
        obtain ⟨r2, S2, e2, cRCnt, hS2_old, hS2_cnt⟩ :=
          append_rightCount S1 (fun w i => φ₁.eval w i) c1 hS1_out
        refine ⟨r2, S2, fun c => e2 (e1 c), cRCnt,
          fun w i c => (hS2_old w i (e1 c)).trans (hS1_old w i c), fun w i => ?_⟩
        simpa [CountingTerm.eval_rightCount] using hS2_cnt w i
      | add t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
        let fAdd : PiecewiseLinear r2 1 :=
          (PiecewiseLinear.proj (e2 c1)).add (PiecewiseLinear.proj c2)
        refine ⟨r2 + 1, S2.appendPL fAdd, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => by
            rw [S2.out_appendPL_new]
            simp [fAdd, hS2_old, hS1_out, hS2_out, CountingTerm.eval_add]⟩
      | sub t₁ t₂ =>
        have h1 : sizeOf t₁ ≤ n := by simp at hsz; omega
        have h2 : sizeOf t₂ ≤ n := by simp at hsz; omega
        obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih.2 t₁ h1
          (fun U h => hU U (List.mem_append_left _ h)) S
        obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ := ih.2 t₂ h2
          (fun U h => hU U (List.mem_append_right _ h)) S1
        let fSub : PiecewiseLinear r2 1 :=
          (PiecewiseLinear.proj (e2 c1)).add ((PiecewiseLinear.proj c2).smul (-1))
        refine ⟨r2 + 1, S2.appendPL fSub, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
          fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => by
            rw [S2.out_appendPL_new]
            simp [fSub, hS2_old, hS1_out, hS2_out, CountingTerm.eval_sub]; ring⟩

/-- **Theorem 4 (`main.tex:658-659`), Counting LTL part**: every language over a finite alphabet
definable in Counting LTL with unary numerical predicates is recognized by a mixed-masking AHAT
with position embeddings. -/
theorem countingLTLMon_subset_mixedAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : CountingLTLMonDefinable L) : InMixedAHAT_PE L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨φ, rfl⟩ := h
  let Us := countingFormulaMons φ
  let d0 := 7 + Fintype.card α + Us.length
  obtain ⟨rS, S, _, cOut, _, hOut⟩ :=
    (compile_counting Us).1 φ (fun _ h => h) (AHATBaseStack.init Us)
  let T : Transformer α d0 rS :=
    { layers := S.stack
      tokenEm := ahatBaseEm Us
      pe := ahatBasePE α Us
      acceptVec := fun c => if c = cOut then 1 else 0 }
  refine ⟨d0, rS, T, ?_⟩
  ext w
  change 0 < dot T.acceptVec (T.layers.eval aha (T.inputSeq w) (Fin.last w.length)) ↔
    φ.eval w (Fin.last w.length)
  have hin : T.inputSeq w = ahatBaseSeq Us w := ahatBaseSeq_eq_inputSeq Us T rfl rfl w
  rw [hin]
  have hdot : dot T.acceptVec (S.stack.eval aha (ahatBaseSeq Us w) (Fin.last w.length)) =
      S.out w (Fin.last w.length) cOut := by
    rw [S.out_eq_eval]; simp [dot_eq_sum, T]
  rw [hdot, hOut w (Fin.last w.length)]
  by_cases hp : φ.eval w (Fin.last w.length)
  · rw [ahatBoolReal_pos hp]; simp [hp]
  · rw [ahatBoolReal_neg hp]; simp [hp]

/-- **Theorem 4 (`main.tex:658-659`), unmasked `PLAHAT_PE` form**: every language definable in
Counting LTL with unary numerical predicates is recognized by an unmasked piecewise-linear-score
AHAT with position embeddings. -/
theorem countingLTLMon_subset_plAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : CountingLTLMonDefinable L) : InPLAHAT_PE L :=
  mixedAHAT_PE_subset_plAHAT_PE (countingLTLMon_subset_mixedAHAT_PE h)

/-! ### Modular Past-LTL (`ModPastDefinable`) in AHAT with PEs & Corollary 4 (`main.tex:670-673`) -/

private def pastLTLModMons {α : Type*} : PastLTLMod α → List (Set ℕ)
  | .letter _ => []
  | .mon U => [U]
  | .falsum => []
  | .imp φ ψ => pastLTLModMons φ ++ pastLTLModMons ψ
  | .prev φ => pastLTLModMons φ
  | .since φ ψ => pastLTLModMons φ ++ pastLTLModMons ψ
  | .modCount p r φ => { m : ℕ | m % p = r % p } :: pastLTLModMons φ

private theorem compile_pastLTLMod {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (φ : PastLTLMod α) (hU : ∀ U ∈ pastLTLModMons φ, U ∈ Us) {r : ℕ}
    (S : AHATBaseStack (α := α) Us r) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cOut : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ (w : List α) (i : Fin (w.length + 1)),
        S'.out w i cOut =
          ahatBoolReal (∃ hi : i.val < w.length, PastLTLMod.eval w φ ⟨i.val, hi⟩)) := by
  let e := Fintype.equivFin α
  induction φ generalizing r S with
  | letter a =>
    refine ⟨r, S, id, S.baseIdx ⟨7 + (e a).val, by omega⟩, fun _ _ _ => rfl, fun w i => ?_⟩
    rw [S.out_baseIdx, ahatBaseSeq_letter]; rfl
  | mon U =>
    have hmem : U ∈ Us := hU U (by simp [pastLTLModMons])
    obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hmem
    let idxMon : Fin r := S.baseIdx ⟨7 + Fintype.card α + m, by omega⟩
    let idxEOS : Fin r := S.baseIdx ⟨4, by omega⟩
    let fMon : PiecewiseLinear r 1 :=
      ((PiecewiseLinear.proj idxMon).add ((PiecewiseLinear.proj idxEOS).smul (-1))).reluAll
    refine ⟨r + 1, S.appendPL fMon, Fin.castAdd 1, Fin.natAdd r 0,
      fun w i c => S.out_appendPL_old _ w i c, fun w i => ?_⟩
    rw [S.out_appendPL_new]
    have h1' : S.out w i idxMon = ahatBoolReal (i.val ∈ U) := by
      dsimp only [idxMon]
      rw [S.out_baseIdx, ahatBaseSeq_mon Us w i ⟨m, hm⟩]
      apply ahatBoolReal_congr; simp [hget]
    have h4 : S.out w i idxEOS = if i.val = w.length then 1 else 0 := by
      dsimp only [idxEOS]; rw [S.out_baseIdx, ahatBaseSeq_c4]
    simp only [fMon, eval_reluAll, eval_add, eval_smul, eval_proj, neg_one_mul, h1', h4,
      PastLTLMod.eval_mon]
    by_cases hi : i.val < w.length
    · have hne : i.val ≠ w.length := ne_of_lt hi
      by_cases hU' : i.val ∈ U
      · rw [ahatBoolReal_pos hU', ahatBoolReal_pos ⟨hi, hU'⟩]; simp [hne]
      · rw [ahatBoolReal_neg hU', ahatBoolReal_neg (fun ⟨_, h⟩ => hU' h)]; simp [hne]
    · have heq : i.val = w.length := by omega
      have hR0 : ahatBoolReal (∃ _ : i.val < w.length, i.val ∈ U) = 0 :=
        ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)
      rw [hR0]
      by_cases hU' : i.val ∈ U
      · rw [ahatBoolReal_pos hU']; simp [heq]
      · rw [ahatBoolReal_neg hU']; simp [heq]
  | falsum =>
    refine ⟨r + 1, S.appendPL (PiecewiseLinear.zero r 1), Fin.castAdd 1, Fin.natAdd r 0,
      fun w i c => S.out_appendPL_old _ w i c, fun w i => by
        rw [S.out_appendPL_new, eval_zero, Pi.zero_apply]
        exact (ahatBoolReal_neg (by simp [PastLTLMod.eval_falsum])).symm⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ :=
      ih₁ (fun U h => hU U (List.mem_append_left _ h)) S
    obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ :=
      ih₂ (fun U h => hU U (List.mem_append_right _ h)) S1
    let idxEOS2 : Fin r2 := S2.baseIdx ⟨4, by omega⟩
    let p1 := PiecewiseLinear.proj (e2 c1)
    let p2 := PiecewiseLinear.proj c2
    let pEOS := PiecewiseLinear.proj idxEOS2
    let impRaw := ((PiecewiseLinear.const (fun _ : Fin 1 => (1 : ℝ))).add (p1.smul (-1))).add
      ((p1.add (p2.add (PiecewiseLinear.const (fun _ : Fin 1 => (-1 : ℝ))))).reluAll)
    let fImp : PiecewiseLinear r2 1 := (impRaw.add (pEOS.smul (-1))).reluAll
    refine ⟨r2 + 1, S2.appendPL fImp, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
      fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
    rw [S2.out_appendPL_new]
    have h4 : S2.out w i idxEOS2 = if i.val = w.length then 1 else 0 := by
      dsimp only [idxEOS2]; rw [S2.out_baseIdx, ahatBaseSeq_c4]
    simp only [fImp, impRaw, p1, p2, pEOS, eval_reluAll, eval_add, eval_const, eval_smul,
      eval_proj, neg_one_mul, hS2_old, hS1_out, hS2_out, h4, PastLTLMod.eval_imp]
    by_cases hi : i.val < w.length
    · have hne : i.val ≠ w.length := ne_of_lt hi
      by_cases hp1 : PastLTLMod.eval w φ₁ ⟨i.val, hi⟩ <;>
        by_cases hp2 : PastLTLMod.eval w φ₂ ⟨i.val, hi⟩
      · rw [ahatBoolReal_pos ⟨hi, hp1⟩, ahatBoolReal_pos ⟨hi, hp2⟩,
          ahatBoolReal_pos ⟨hi, fun _ => hp2⟩]; simp [hne]
      · rw [ahatBoolReal_pos ⟨hi, hp1⟩, ahatBoolReal_neg (fun ⟨_, h⟩ => hp2 h),
          ahatBoolReal_neg (fun ⟨_, h⟩ => hp2 (h hp1))]; simp [hne]
      · rw [ahatBoolReal_neg (fun ⟨_, h⟩ => hp1 h), ahatBoolReal_pos ⟨hi, hp2⟩,
          ahatBoolReal_pos ⟨hi, fun _ => hp2⟩]; simp [hne]
      · rw [ahatBoolReal_neg (fun ⟨_, h⟩ => hp1 h), ahatBoolReal_neg (fun ⟨_, h⟩ => hp2 h),
          ahatBoolReal_pos ⟨hi, fun h => absurd h hp1⟩]; simp [hne]
    · have heq : i.val = w.length := by omega
      rw [ahatBoolReal_neg (fun ⟨h, _⟩ => hi h), ahatBoolReal_neg (fun ⟨h, _⟩ => hi h),
        ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)]
      simp [heq]
  | prev φ₁ ih₁ =>
    obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ := ih₁ hU S
    obtain ⟨r2, S2, e2, cPrev, hS2_old, hS2_out⟩ := append_prev S1
      (fun w i => ∃ hi : i.val < w.length, PastLTLMod.eval w φ₁ ⟨i.val, hi⟩) c1 hS1_out
    let idxEOS2 : Fin r2 := S2.baseIdx ⟨4, by omega⟩
    let fMask : PiecewiseLinear r2 1 :=
      ((PiecewiseLinear.proj cPrev).add ((PiecewiseLinear.proj idxEOS2).smul (-1))).reluAll
    refine ⟨r2 + 1, S2.appendPL fMask, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
      fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
    rw [S2.out_appendPL_new]
    have h4 : S2.out w i idxEOS2 = if i.val = w.length then 1 else 0 := by
      dsimp only [idxEOS2]; rw [S2.out_baseIdx, ahatBaseSeq_c4]
    simp only [fMask, eval_reluAll, eval_add, eval_smul, eval_proj, neg_one_mul, hS2_out, h4,
      PastLTLMod.eval_prev]
    by_cases hi : i.val < w.length
    · have hne : i.val ≠ w.length := ne_of_lt hi
      have hiff : (∃ h : 0 < i.val, ∃ hi' : i.val - 1 < w.length,
            PastLTLMod.eval w φ₁ ⟨i.val - 1, hi'⟩) ↔
          (∃ _ : i.val < w.length, ∃ h : 0 < i.val, PastLTLMod.eval w φ₁ ⟨i.val - 1, by omega⟩) :=
        ⟨fun ⟨h0, _, hp⟩ => ⟨hi, h0, hp⟩, fun ⟨_, h0, hp⟩ => ⟨h0, by omega, hp⟩⟩
      rw [ahatBoolReal_congr hiff]
      by_cases hp : ∃ _ : i.val < w.length, ∃ h : 0 < i.val,
          PastLTLMod.eval w φ₁ ⟨i.val - 1, by omega⟩
      · rw [ahatBoolReal_pos hp]; simp [hne]
      · rw [ahatBoolReal_neg hp]; simp [hne]
    · have heq : i.val = w.length := by omega
      have hR0 : ahatBoolReal (∃ hi : i.val < w.length, ∃ h : 0 < i.val,
          PastLTLMod.eval w φ₁ ⟨i.val - 1, by omega⟩) = 0 :=
        ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)
      rw [hR0]
      by_cases h1 : ∃ h : 0 < i.val, ∃ hi' : i.val - 1 < w.length,
          PastLTLMod.eval w φ₁ ⟨i.val - 1, hi'⟩
      · rw [ahatBoolReal_pos h1]; simp [heq]
      · rw [ahatBoolReal_neg h1]; simp [heq]
  | since φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ :=
      ih₁ (fun U h => hU U (List.mem_append_left _ h)) S
    obtain ⟨r2, S2, e2, c2, hS2_old, hS2_out⟩ :=
      ih₂ (fun U h => hU U (List.mem_append_right _ h)) S1
    obtain ⟨r3, S3, e3, cSin, hS3_old, hS3_out⟩ := append_since S2
      (fun w i => ∃ hi : i.val < w.length, PastLTLMod.eval w φ₁ ⟨i.val, hi⟩)
      (fun w i => ∃ hi : i.val < w.length, PastLTLMod.eval w φ₂ ⟨i.val, hi⟩)
      (e2 c1) c2 (fun w i => (hS2_old w i c1).trans (hS1_out w i)) hS2_out
    let idxEOS3 : Fin r3 := S3.baseIdx ⟨4, by omega⟩
    let fMask : PiecewiseLinear r3 1 :=
      ((PiecewiseLinear.proj cSin).add ((PiecewiseLinear.proj idxEOS3).smul (-1))).reluAll
    refine ⟨r3 + 1, S3.appendPL fMask, fun c => Fin.castAdd 1 (e3 (e2 (e1 c))), Fin.natAdd r3 0,
      fun w i c => by rw [S3.out_appendPL_old, hS3_old, hS2_old, hS1_old], fun w i => ?_⟩
    rw [S3.out_appendPL_new]
    have h4 : S3.out w i idxEOS3 = if i.val = w.length then 1 else 0 := by
      dsimp only [idxEOS3]; rw [S3.out_baseIdx, ahatBaseSeq_c4]
    simp only [fMask, eval_reluAll, eval_add, eval_smul, eval_proj, neg_one_mul, hS3_out, h4,
      PastLTLMod.eval_since]
    by_cases hi : i.val < w.length
    · have hne : i.val ≠ w.length := ne_of_lt hi
      have hiff : (∃ j : Fin (w.length + 1), j < i ∧
            (∃ hj : j.val < w.length, PastLTLMod.eval w φ₂ ⟨j.val, hj⟩) ∧
            ∀ k : Fin (w.length + 1), j < k → k < i →
              ∃ hk : k.val < w.length, PastLTLMod.eval w φ₁ ⟨k.val, hk⟩) ↔
          (∃ _ : i.val < w.length, ∃ j : Fin w.length, j < ⟨i.val, hi⟩ ∧ PastLTLMod.eval w φ₂ j ∧
            ∀ k : Fin w.length, j < k → k < ⟨i.val, hi⟩ → PastLTLMod.eval w φ₁ k) := by
        constructor
        · rintro ⟨j, hji, ⟨hj, h2⟩, h1⟩
          refine ⟨hi, ⟨j.val, hj⟩, Fin.lt_def.mpr (Fin.lt_def.mp hji), h2, fun k hjk hki => ?_⟩
          exact (h1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hjk))
            (Fin.lt_def.mpr (Fin.lt_def.mp hki))).2
        · rintro ⟨_, j, hji, h2, h1⟩
          refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, Fin.lt_def.mpr (Fin.lt_def.mp hji),
            ⟨j.isLt, h2⟩, fun k hjk hki => ?_⟩
          have hk : k.val < w.length := lt_trans (Fin.lt_def.mp hki) hi
          exact ⟨hk, h1 ⟨k.val, hk⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hjk))
            (Fin.lt_def.mpr (Fin.lt_def.mp hki))⟩
      rw [ahatBoolReal_congr hiff]
      by_cases hcond : ∃ _ : i.val < w.length, ∃ j : Fin w.length, j < ⟨i.val, hi⟩ ∧
          PastLTLMod.eval w φ₂ j ∧
          ∀ k : Fin w.length, j < k → k < ⟨i.val, hi⟩ → PastLTLMod.eval w φ₁ k
      · rw [ahatBoolReal_pos hcond]; simp [hne]
      · rw [ahatBoolReal_neg hcond]; simp [hne]
    · have heq : i.val = w.length := by omega
      have hR0 : ahatBoolReal (∃ hi : i.val < w.length, ∃ j : Fin w.length,
          j < ⟨i.val, hi⟩ ∧ PastLTLMod.eval w φ₂ j ∧
          ∀ k : Fin w.length, j < k → k < ⟨i.val, hi⟩ → PastLTLMod.eval w φ₁ k) = 0 :=
        ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)
      rw [hR0]
      by_cases h1 : ∃ j : Fin (w.length + 1), j < i ∧
          (∃ hj : j.val < w.length, PastLTLMod.eval w φ₂ ⟨j.val, hj⟩) ∧
          ∀ k : Fin (w.length + 1), j < k → k < i →
            ∃ hk : k.val < w.length, PastLTLMod.eval w φ₁ ⟨k.val, hk⟩
      · rw [ahatBoolReal_pos h1]; simp [heq]
      · rw [ahatBoolReal_neg h1]; simp [heq]
  | modCount p rem φ₁ ih₁ =>
    classical
    have hmem : { m : ℕ | m % p = rem % p } ∈ Us := hU _ (by simp [pastLTLModMons])
    obtain ⟨mIdx, hmIdx, hget⟩ := List.getElem_of_mem hmem
    obtain ⟨r1, S1, e1, c1, hS1_old, hS1_out⟩ :=
      ih₁ (fun U h => hU U (List.mem_cons_of_mem _ h)) S
    obtain ⟨r2, S2, e2, _, _, cMonCnt, hS2_old, _, _, hS2_mon⟩ :=
      append_leftCount_lookup S1
        (fun w i => ∃ hi : i.val < w.length, PastLTLMod.eval w φ₁ ⟨i.val, hi⟩) c1 hS1_out
    let idxEOS2 : Fin r2 := S2.baseIdx ⟨4, by omega⟩
    let fMask : PiecewiseLinear r2 1 :=
      ((PiecewiseLinear.proj (cMonCnt ⟨mIdx, hmIdx⟩)).add
        ((PiecewiseLinear.proj idxEOS2).smul (-1))).reluAll
    refine ⟨r2 + 1, S2.appendPL fMask, fun c => Fin.castAdd 1 (e2 (e1 c)), Fin.natAdd r2 0,
      fun w i c => by rw [S2.out_appendPL_old, hS2_old, hS1_old], fun w i => ?_⟩
    rw [S2.out_appendPL_new]
    have h4 : S2.out w i idxEOS2 = if i.val = w.length then 1 else 0 := by
      dsimp only [idxEOS2]; rw [S2.out_baseIdx, ahatBaseSeq_c4]
    have hm_out := hS2_mon w i ⟨mIdx, hmIdx⟩
    simp only [fMask, eval_reluAll, eval_add, eval_smul, eval_proj, neg_one_mul, hm_out, h4,
      PastLTLMod.eval_modCount]
    by_cases hi : i.val < w.length
    · have hne : i.val ≠ w.length := ne_of_lt hi
      have hcard_eq : ∀ (inst : DecidablePred (fun j : Fin (w.length + 1) =>
            j < i ∧ ∃ hj : j.val < w.length, PastLTLMod.eval w φ₁ ⟨j.val, hj⟩)),
          (@Finset.filter _ _ inst Finset.univ).card =
          (Finset.univ.filter fun j : Fin w.length =>
            j < ⟨i.val, hi⟩ ∧ PastLTLMod.eval w φ₁ j).card := fun _ => by
        refine Finset.card_bij
          (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.2.1⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2.1),
            (Finset.mem_filter.mp hj).2.2.2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := w.length)) h))
          (fun j hj => ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2.1),
              ⟨j.isLt, (Finset.mem_filter.mp hj).2.2⟩⟩, rfl⟩)
      have hget' : Us[(⟨mIdx, hmIdx⟩ : Fin Us.length)] = { m : ℕ | m % p = rem % p } := hget
      rw [ahatBoolReal_eq_ite, ahatBoolReal_eq_ite]
      simp only [hne, ↓reduceIte, neg_zero, add_zero, hget', Set.mem_ofPred_eq, hcard_eq]
      by_cases hmod : (Finset.univ.filter fun j : Fin w.length =>
          j < ⟨i.val, hi⟩ ∧ PastLTLMod.eval w φ₁ j).card % p = rem % p
      · simp [hmod, hi]
      · simp [hmod, hi]
    · have heq : i.val = w.length := by omega
      have hR0 : ahatBoolReal (∃ hi : i.val < w.length,
          (Finset.univ.filter fun j : Fin w.length =>
            j < ⟨i.val, hi⟩ ∧ PastLTLMod.eval w φ₁ j).card % p = rem % p) = 0 :=
        ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)
      rw [hR0, ahatBoolReal_eq_ite]
      split_ifs <;> norm_num

/-- Every language over a finite alphabet definable in modular-counting Past-LTL
(`PastLTLMod.ModPastDefinable`) is recognized by a mixed-masking AHAT with position embeddings. -/
theorem modPastDefinable_subset_mixedAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : PastLTLMod.ModPastDefinable L) : InMixedAHAT_PE L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨b, φ, _, rfl⟩ := h
  let Us := pastLTLModMons φ
  let d0 := 7 + Fintype.card α + Us.length
  obtain ⟨r1, S1, _, cPhi, _, hPhi⟩ :=
    compile_pastLTLMod Us φ (fun _ h => h) (AHATBaseStack.init Us)
  obtain ⟨r2, S2, _, cPrev, _, hPrev⟩ := append_prev S1
    (fun w i => ∃ hi : i.val < w.length, PastLTLMod.eval w φ ⟨i.val, hi⟩) cPhi hPhi
  -- Combine `cPrev + (if b then isZero else 0)` in 1 PL layer so readout is a single coordinate.
  let idxZero2 : Fin r2 := S2.baseIdx ⟨5, by omega⟩
  let fOut : PiecewiseLinear r2 1 :=
    (PiecewiseLinear.proj cPrev).add
      ((PiecewiseLinear.proj idxZero2).smul (if b then 1 else 0))
  let S3 := S2.appendPL fOut
  let cOut : Fin (r2 + 1) := Fin.natAdd r2 0
  let T : Transformer α d0 (r2 + 1) :=
    { layers := S3.stack
      tokenEm := ahatBaseEm Us
      pe := ahatBasePE α Us
      acceptVec := fun c => if c = cOut then 1 else 0 }
  refine ⟨d0, r2 + 1, T, ?_⟩
  ext w
  change 0 < dot T.acceptVec (T.layers.eval aha (T.inputSeq w) (Fin.last w.length)) ↔
    if h0 : w.length = 0 then b = true else PastLTLMod.eval w φ ⟨w.length - 1, by omega⟩
  have hin : T.inputSeq w = ahatBaseSeq Us w := ahatBaseSeq_eq_inputSeq Us T rfl rfl w
  rw [hin]
  have hdot : dot T.acceptVec (S3.stack.eval aha (ahatBaseSeq Us w) (Fin.last w.length)) =
      S3.out w (Fin.last w.length) cOut := by
    rw [S3.out_eq_eval]; simp [dot_eq_sum, T]
  rw [hdot]
  dsimp only [cOut]
  rw [S2.out_appendPL_new]
  simp only [fOut, eval_add, eval_smul, eval_proj, hPrev]
  have hzr : S2.out w (Fin.last w.length) idxZero2 = if w.length = 0 then 1 else 0 := by
    dsimp only [idxZero2]; rw [S2.out_baseIdx, ahatBaseSeq_c5]; rfl
  rw [hzr]
  by_cases h0 : w.length = 0
  · have hnot : ¬ ∃ h : 0 < (Fin.last w.length).val,
        ∃ hi : (Fin.last w.length).val - 1 < w.length,
          PastLTLMod.eval w φ ⟨(Fin.last w.length).val - 1, hi⟩ := by
      rintro ⟨h, _⟩; simp [h0] at h
    rw [ahatBoolReal_neg hnot]
    simp only [h0, ↓reduceDIte, ↓reduceIte, zero_add, mul_one]
    cases b <;> norm_num
  · simp only [h0, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
    have hpos : 0 < (Fin.last w.length).val := Nat.pos_of_ne_zero h0
    have hiff : (∃ _ : 0 < (Fin.last w.length).val,
          ∃ hi : (Fin.last w.length).val - 1 < w.length,
            PastLTLMod.eval w φ ⟨(Fin.last w.length).val - 1, hi⟩) ↔
        PastLTLMod.eval w φ ⟨w.length - 1, by omega⟩ :=
      ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨hpos, by simp; omega, hp⟩⟩
    rw [ahatBoolReal_congr hiff]
    by_cases hp : PastLTLMod.eval w φ ⟨w.length - 1, by omega⟩
    · rw [ahatBoolReal_pos hp]; simp [hp]
    · rw [ahatBoolReal_neg hp]; simp [hp]

/-- Every language definable in modular-counting Past-LTL is recognized by an unmasked
piecewise-linear-score AHAT with position embeddings. -/
theorem modPastDefinable_subset_plAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : PastLTLMod.ModPastDefinable L) : InPLAHAT_PE L :=
  mixedAHAT_PE_subset_plAHAT_PE (modPastDefinable_subset_mixedAHAT_PE h)

/-- **Corollary 4 (`main.tex:670-673`)**: assuming `TC⁰ ⊊ NC¹`, every regular language over `Bool`
in `TC⁰` is recognized by an AHAT with position embeddings (`InMixedAHAT_PE`). -/
theorem regular_inter_TC0_subset_mixedAHAT_PE_of_TC0_ssubset_NC1
    (hsep : TC0 ⊂ NC 1) {L : Language Bool} (hreg : L.IsRegular) (htc0 : L ∈ TC0) :
    InMixedAHAT_PE L :=
  modPastDefinable_subset_mixedAHAT_PE
    (regular_inter_TC0_subset_modPastDefinable_of_TC0_ssubset_NC1 hsep hreg htc0)

/-- **Corollary 4 (`main.tex:670-673`), unmasked `PLAHAT_PE` form**: assuming `TC⁰ ⊊ NC¹`, every
regular language over `Bool` in `TC⁰` is recognized by an unmasked piecewise-linear-score AHAT with
position embeddings. -/
theorem regular_inter_TC0_subset_plAHAT_PE_of_TC0_ssubset_NC1
    (hsep : TC0 ⊂ NC 1) {L : Language Bool} (hreg : L.IsRegular) (htc0 : L ∈ TC0) :
    InPLAHAT_PE L :=
  mixedAHAT_PE_subset_plAHAT_PE
    (regular_inter_TC0_subset_mixedAHAT_PE_of_TC0_ssubset_NC1 hsep hreg htc0)

end Papers.arxiv_2509_24024
