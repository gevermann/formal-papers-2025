module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.OVEncoding
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Correctness and Isomorphism of the Binary-Encoded OV Reduction

This module proves that the two-pass streaming reduction `ovToEncDFA` defined in `OVEncoding.lean`
faithfully realizes the minimum trimmed partial DFA `ovDFA p` of Lemma 9 (`OVLemma9.lean`):

* `ovToEncDFA_isValid`: every emitted `EncDFA` satisfies `EncDFA.IsValid`.
* `ovToEncDFA_iso`: `PDFA.Iso (ovDFA p) (ovToEncDFA p).toPDFA`.
* `ovToEncDFA_isMinimalTrimmed`: `(ovToEncDFA p).toPDFA.IsMinimalTrimmed`.
* `ovToEncDFA_mem_uwMinDFA_iff`: `p ∈ OV ↔ ovToEncDFA p ∉ UWMinDFA`.
* `ovToEncDFA_yes_witness`, `ovToEncDFA_no_witness`: concrete non-vacuity witnesses.

## Main results

* `Papers.arxiv_2504_19537.ovToEncDFA_isValid`
* `Papers.arxiv_2504_19537.ovToEncDFA_iso`
* `Papers.arxiv_2504_19537.ovToEncDFA_isMinimalTrimmed`
* `Papers.arxiv_2504_19537.ovToEncDFA_mem_uwMinDFA_iff`
* `Papers.arxiv_2504_19537.ovToEncDFA_yes_witness`
* `Papers.arxiv_2504_19537.ovToEncDFA_no_witness`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Exact state and transition correspondence with `ovCoreDFA` -/

private theorem ovToEncDFA_empty_case (p : List (List Bool) × List (List Bool))
    (h : ¬ (0 < p.1.length ∧ 0 < p.2.length)) :
    ovToEncDFA p = ⟨[0], some 0, [], [0]⟩ := by
  have hp : ¬ (0 < (ovScanParams (encOV p)).1.1.1 ∧ 0 < (ovScanParams (encOV p)).1.1.2) := by
    rw [ovScanParams_encOV]; exact h
  have hov : ∀ {β : Type} (f : ℕ → ℕ → Bool → List β) (g : ℕ → ℕ → List β)
      (hf : ∀ k i b, f k i b = []) (hg : ∀ k r, g k r = []) (k : ℕ) (vs : List (List Bool)),
      ovVecsOut f g k vs = [] := by
    intro β f g hf hg k vs
    induction vs generalizing k with
    | nil => rfl
    | cons v vs ih =>
      have hb : ∀ i (w : List Bool), OV.bitsOut (f k) i w = [] := by
        intro i w
        induction w generalizing i with
        | nil => rfl
        | cons b w ihw => simp [OV.bitsOut, hf, ihw]
      simp [hb, hg, ih]
  ext1
  · rw [ovToEncDFA_states,
      hov _ _ (fun _ _ _ => ovStateBit_of_not_pos hp _ _ _ _)
        (fun _ _ => ovStateEnd_of_not_pos hp _ _ _),
      hov _ _ (fun _ _ _ => ovStateBit_of_not_pos hp _ _ _ _)
        (fun _ _ => ovStateEnd_of_not_pos hp _ _ _)]
    simp [ovStateFin_of_not_pos hp]
  · rfl
  · rw [ovToEncDFA_transitions,
      hov _ _ (fun _ _ _ => ovTransBit_of_not_pos hp _ _ _ _)
        (fun _ _ => ovTransEnd_of_not_pos hp _ _ _),
      hov _ _ (fun _ _ _ => ovTransBit_of_not_pos hp _ _ _ _)
        (fun _ _ => ovTransEnd_of_not_pos hp _ _ _)]
    simp [ovTransFin_of_not_pos hp]
  · rw [ovToEncDFA_accepts, ovAcceptsOfParams_of_not_pos hp]

private theorem ovToEncDFA_states_mem_iff (p : List (List Bool) × List (List Bool))
    (hA : 0 < p.1.length) (hB : 0 < p.2.length) (q : ℕ) :
    q ∈ (ovToEncDFA p).states ↔
      ∃ s : OVState p.1.length p.2.length (OV.dim p) (ovK p.1.length p.2.length), s.toNat = q := by
  let n₁ := p.1.length
  let n₂ := p.2.length
  let d := OV.dim p
  let k := ovK p.1.length p.2.length
  rw [ovToEncDFA_states, ovScanParams_encOV]
  simp only [List.mem_append, mem_ovVecsOut, Nat.zero_add,
    ovStateBit_of_pos_false hA hB, ovStateBit_of_pos_true hA hB,
    ovStateEnd_of_pos_false hA hB, ovStateEnd_of_pos_true hA hB,
    ovStateFin_of_pos hA hB, Nat.add_sub_cancel_left]
  constructor
  · rintro ((⟨i, hi, ⟨r, hr, hq⟩ | hq⟩ | ⟨j, hj, ⟨r, hr, hq⟩ | hq⟩) | hq)
    · simp only [List.mem_singleton] at hq
      have hrd : r < d := lt_of_lt_of_le hr
        (le_listMax (List.mem_append_left _ (List.getElem_mem hi)))
      exact ⟨.vecA ⟨i, hi⟩ ⟨r, by omega⟩, hq.symm⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        beq_iff_eq] at hq
      rcases hq with ((((⟨r', ⟨hr', _⟩, rfl⟩ | hq) | ⟨t, ht, rfl⟩) |
        ⟨len, ⟨hlen, hmod⟩, hq⟩) | ⟨h, ⟨hh, hlt⟩, rfl⟩)
      · exact ⟨.vecA ⟨i, hi⟩ ⟨r', by omega⟩, rfl⟩
      · rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.vecA ⟨i, hi⟩ ⟨d, Nat.lt_succ_self d⟩, rfl⟩
        · exact ⟨.entALeaf ⟨i, hi⟩, rfl⟩
        · exact ⟨.entAP ⟨i, hi⟩, rfl⟩
        · exact ⟨.entAQ ⟨i, hi⟩, rfl⟩
        · exact ⟨.entAZ ⟨i, hi⟩, rfl⟩
      · exact ⟨.tailA ⟨i, hi⟩ ⟨t, ht⟩, rfl⟩
      · have hval : i / 2 ^ (k - len) * 2 ^ (k - len) < n₁ := by
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hi
        rcases hq with rfl | rfl
        · exact ⟨.entA len (i / 2 ^ (k - len)) hlen hval, rfl⟩
        · exact ⟨.fwdA len (i / 2 ^ (k - len)) hlen hval, rfl⟩
      · exact ⟨.revA h i (by omega) hi hlt, rfl⟩
    · simp only [List.mem_singleton] at hq
      have hrd : r < d := lt_of_lt_of_le hr
        (le_listMax (List.mem_append_right _ (List.getElem_mem hj)))
      exact ⟨.vecB ⟨j, hj⟩ ⟨r, by omega⟩, hq.symm⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        beq_iff_eq] at hq
      rcases hq with (((((⟨r', ⟨hr', _⟩, rfl⟩ | hq) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
        ⟨len, ⟨hlen, hmod⟩, hq⟩) | ⟨h, ⟨hh, hlt⟩, rfl⟩)
      · exact ⟨.vecB ⟨j, hj⟩ ⟨r', by omega⟩, rfl⟩
      · rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨.vecB ⟨j, hj⟩ ⟨d, Nat.lt_succ_self d⟩, rfl⟩
        · exact ⟨.entBLeaf ⟨j, hj⟩, rfl⟩
        · exact ⟨.entBP ⟨j, hj⟩, rfl⟩
        · exact ⟨.entBZ ⟨j, hj⟩, rfl⟩
      · exact ⟨.midB ⟨j, hj⟩ ⟨t, ht⟩, rfl⟩
      · exact ⟨.sepB5 ⟨j, hj⟩ ⟨t, ht⟩, rfl⟩
      · have hval : j / 2 ^ (k - len) * 2 ^ (k - len) < n₂ := by
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hj
        rcases hq with rfl | rfl
        · exact ⟨.entB len (j / 2 ^ (k - len)) hlen hval, rfl⟩
        · exact ⟨.fwdB len (j / 2 ^ (k - len)) hlen hval, rfl⟩
      · exact ⟨.revB h j (by omega) hj hlt, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.start, rfl⟩
      · exact ⟨.sepA2, rfl⟩
      · exact ⟨.sepB4 ⟨0, by omega⟩, rfl⟩
      · exact ⟨.sepB4 ⟨1, by omega⟩, rfl⟩
      · exact ⟨.sepB4 ⟨2, by omega⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s with
    | start => right; simp
    | sepA2 => right; simp
    | sepB4 t =>
      right
      rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 by omega) with h | h | h <;>
        simp [h]
    | entA len val hlen hval =>
      left; left
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inl ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; rfl
    | entALeaf i =>
      left; left; refine ⟨i.1, i.2, Or.inr ?_⟩
      simp
    | entAP i =>
      left; left; refine ⟨i.1, i.2, Or.inr ?_⟩
      simp
    | entAQ i =>
      left; left; refine ⟨i.1, i.2, Or.inr ?_⟩
      simp
    | entAZ i =>
      left; left; refine ⟨i.1, i.2, Or.inr ?_⟩
      simp
    | vecA i r =>
      left; left
      refine ⟨i.1, i.2, ?_⟩
      by_cases hr : r.1 < p.1[i.1].length
      · exact Or.inl ⟨r.1, hr, by simp⟩
      · right
        by_cases hrd : r.1 < d
        · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
          left; left; left; left
          exact ⟨r.1, ⟨hrd, by omega⟩, rfl⟩
        · have hreq : r.1 = d := by omega
          simp [hreq, d]
    | revA h val hh hv1 hv2 =>
      left; left
      refine ⟨val, hv1, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      right
      exact ⟨h, ⟨by omega, hv2⟩, rfl⟩
    | fwdA len val hlen hval =>
      left; left
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inr ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; rfl
    | tailA i t =>
      left; left
      refine ⟨i.1, i.2, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_range]
      left; left; right
      exact ⟨t.1, t.2, rfl⟩
    | entB len val hlen hval =>
      left; right
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inl ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; rfl
    | entBLeaf j =>
      left; right; refine ⟨j.1, j.2, Or.inr ?_⟩
      simp
    | entBP j =>
      left; right; refine ⟨j.1, j.2, Or.inr ?_⟩
      simp
    | entBZ j =>
      left; right; refine ⟨j.1, j.2, Or.inr ?_⟩
      simp
    | vecB j r =>
      left; right
      refine ⟨j.1, j.2, ?_⟩
      by_cases hr : r.1 < p.2[j.1].length
      · exact Or.inl ⟨r.1, hr, by simp⟩
      · right
        by_cases hrd : r.1 < d
        · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
          left; left; left; left; left
          exact ⟨r.1, ⟨hrd, by omega⟩, rfl⟩
        · have hreq : r.1 = d := by omega
          simp [hreq, d]
    | midB j t =>
      left; right
      refine ⟨j.1, j.2, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_range]
      left; left; left; right
      exact ⟨t.1, t.2, rfl⟩
    | revB h val hh hv1 hv2 =>
      left; right
      refine ⟨val, hv1, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      right
      exact ⟨h, ⟨by omega, hv2⟩, rfl⟩
    | fwdB len val hlen hval =>
      left; right
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inr ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; rfl
    | sepB5 j t =>
      left; right
      refine ⟨j.1, j.2, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_range]
      left; left; right
      exact ⟨t.1, t.2, rfl⟩

private theorem ovToEncDFA_transitions_mem_iff (p : List (List Bool) × List (List Bool))
    (hA : 0 < p.1.length) (hB : 0 < p.2.length) (q : ℕ) (c : OVAlpha) (q' : ℕ) :
    ((q, c), q') ∈ (ovToEncDFA p).transitions ↔
      ∃ s s' : OVState p.1.length p.2.length (OV.dim p) (ovK p.1.length p.2.length),
        s.toNat = q ∧ s'.toNat = q' ∧ (ovCoreDFA p.1 p.2 hA hB).step s c = some s' := by
  let n₁ := p.1.length
  let n₂ := p.2.length
  let d := OV.dim p
  let k := ovK p.1.length p.2.length
  rw [ovToEncDFA_transitions, ovScanParams_encOV]
  simp only [List.mem_append, mem_ovVecsOut, Nat.zero_add,
    ovTransBit_of_pos_false hA hB, ovTransBit_of_pos_true hA hB,
    ovTransEnd_of_pos_false hA hB, ovTransEnd_of_pos_true hA hB,
    ovTransFin_of_pos hA hB, Nat.add_sub_cancel_left]
  constructor
  · rintro ((⟨i, hi, ⟨r, hr, ht⟩ | ht⟩ | ⟨j, hj, ⟨r, hr, ht⟩ | ht⟩) | ht)
    · have hrd : r < d := lt_of_lt_of_le hr
        (le_listMax (List.mem_append_left _ (List.getElem_mem hi)))
      simp only [List.mem_cons] at ht
      rcases ht with ht | ht
      · simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨.vecA ⟨i, hi⟩ ⟨r, by omega⟩, .vecA ⟨i, hi⟩ ⟨r + 1, by omega⟩, rfl, rfl, ?_⟩
        simp [hrd, d]
      · split_ifs at ht with hb
        · simp only [List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          refine ⟨.vecA ⟨i, hi⟩ ⟨r, by omega⟩, .vecA ⟨i, hi⟩ ⟨r + 1, by omega⟩, rfl, rfl, ?_⟩
          simp [hrd, d, List.getElem?_eq_getElem hr]
          simpa using hb
        · cases ht
    · simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, beq_iff_eq] at ht
      rcases ht with ((((⟨r', ⟨hr', hge⟩, ht⟩ | ht) | ⟨t, ht_lt, ht⟩) |
        ⟨len, ⟨hlen, hmod⟩, ht⟩) | ⟨h, ⟨hh, hlt⟩, ht⟩)
      · have hget : (p.1[i]'hi).getD r' false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · refine ⟨.vecA ⟨i, hi⟩ ⟨r', by omega⟩, .vecA ⟨i, hi⟩ ⟨r' + 1, by omega⟩, rfl, rfl, ?_⟩
          simp [hr']
        · refine ⟨.vecA ⟨i, hi⟩ ⟨r', by omega⟩, .vecA ⟨i, hi⟩ ⟨r' + 1, by omega⟩, rfl, rfl, ?_⟩
          simp only [ovCoreDFA_step, ovCoreStep_vecA, hr', hget, ↓reduceDIte, ↓reduceIte]
      · simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
          ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact ⟨.vecA ⟨i, hi⟩ ⟨d, Nat.lt_succ_self d⟩,
            .revA k i le_rfl hi (lt_two_pow_ovK_left hi), rfl, rfl,
            by simp [d, k]⟩
        · exact ⟨.entALeaf ⟨i, hi⟩, .entAP ⟨i, hi⟩, rfl, rfl, rfl⟩
        · exact ⟨.entALeaf ⟨i, hi⟩, .entAQ ⟨i, hi⟩, rfl, rfl, rfl⟩
        · exact ⟨.entAP ⟨i, hi⟩, .entAZ ⟨i, hi⟩, rfl, rfl, rfl⟩
        · exact ⟨.entAQ ⟨i, hi⟩, .entAZ ⟨i, hi⟩, rfl, rfl, rfl⟩
        · exact ⟨.entAZ ⟨i, hi⟩, .vecA ⟨i, hi⟩ ⟨0, Nat.zero_lt_succ d⟩, rfl, rfl, rfl⟩
      · cases hth : tailAIsHash k t <;> rw [hth] at ht
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
          · by_cases htn : t + 1 < 2 * k + 12
            · refine ⟨.tailA ⟨i, hi⟩ ⟨t, ht_lt⟩, .tailA ⟨i, hi⟩ ⟨t + 1, htn⟩, rfl, ?_, ?_⟩
              · simp [htn, k]
              · simp [hth, htn, k]
            · refine ⟨.tailA ⟨i, hi⟩ ⟨t, ht_lt⟩, .vecA ⟨i, hi⟩ ⟨0, Nat.zero_lt_succ d⟩,
                rfl, ?_, ?_⟩
              · simp [htn, k]
              · simp [hth, htn, k]
        · simp only [↓reduceIte, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          by_cases htn : t + 1 < 2 * k + 12
          · refine ⟨.tailA ⟨i, hi⟩ ⟨t, ht_lt⟩, .tailA ⟨i, hi⟩ ⟨t + 1, htn⟩, rfl, ?_, ?_⟩
            · simp [htn, k]
            · simp [hth, htn, k]
          · refine ⟨.tailA ⟨i, hi⟩ ⟨t, ht_lt⟩, .vecA ⟨i, hi⟩ ⟨0, Nat.zero_lt_succ d⟩, rfl, ?_, ?_⟩
            · simp [htn, k]
            · simp [hth, htn, k]
      · have hval : i / 2 ^ (k - len) * 2 ^ (k - len) < n₁ := by
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hi
        simp only [mem_ovTrieNodeTrans_iff, Bool.false_eq_true, ↓reduceIte] at ht
        rcases ht with ⟨rfl, (⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ |
            ⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩)⟩ |
          ⟨rfl, (⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ | ⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩)⟩
        · exact ⟨.entA len _ hlen hval, .entA (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entA len _ hlen hval, .entALeaf ⟨_, h2⟩, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entA len _ hlen hval, .entA (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entA len _ hlen hval, .entALeaf ⟨_, h2⟩, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdA len _ hlen hval, .fwdA (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdA len _ hlen hval, .tailA ⟨_, h2⟩ ⟨0, by omega⟩, rfl, by simp,
            by simp [h1, h2, k]⟩
        · exact ⟨.fwdA len _ hlen hval, .fwdA (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdA len _ hlen hval, .tailA ⟨_, h2⟩ ⟨0, by omega⟩, rfl, by simp,
            by simp [h1, h2, k]⟩
      · cases h with
        | zero =>
          have hi0 : i = 0 := by simp at hlt; omega
          subst hi0
          simp only [ovRevNodeTrans_zero, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨.revA 0 0 (Nat.zero_le _) hi hlt, .sepA2, rfl, rfl, rfl⟩
        | succ h' =>
          simp only [ovRevNodeTrans_succ, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨.revA (h' + 1) i (by omega) hi hlt,
            .revA h' (i % 2 ^ h') (by omega) (lt_of_le_of_lt (Nat.mod_le _ _) hi)
              (Nat.mod_lt _ (Nat.two_pow_pos h')), rfl, rfl, by simp⟩
    · have hrd : r < d := lt_of_lt_of_le hr
        (le_listMax (List.mem_append_right _ (List.getElem_mem hj)))
      simp only [List.mem_cons] at ht
      rcases ht with ht | ht
      · simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨.vecB ⟨j, hj⟩ ⟨r, by omega⟩, .vecB ⟨j, hj⟩ ⟨r + 1, by omega⟩, rfl, rfl, ?_⟩
        simp [hrd, d]
      · split_ifs at ht with hb
        · simp only [List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          refine ⟨.vecB ⟨j, hj⟩ ⟨r, by omega⟩, .vecB ⟨j, hj⟩ ⟨r + 1, by omega⟩, rfl, rfl, ?_⟩
          simp [hrd, d, List.getElem?_eq_getElem hr]
          simpa using hb
        · cases ht
    · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, beq_iff_eq] at ht
      rcases ht with (((((⟨r', ⟨hr', hge⟩, ht⟩ | ht) | ⟨t, ht_lt, ht⟩) | ⟨t, ht_lt, ht⟩) |
        ⟨len, ⟨hlen, hmod⟩, ht⟩) | ⟨h, ⟨hh, hlt⟩, ht⟩)
      · have hget : (p.2[j]'hj).getD r' false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · refine ⟨.vecB ⟨j, hj⟩ ⟨r', by omega⟩, .vecB ⟨j, hj⟩ ⟨r' + 1, by omega⟩, rfl, rfl, ?_⟩
          simp [hr']
        · refine ⟨.vecB ⟨j, hj⟩ ⟨r', by omega⟩, .vecB ⟨j, hj⟩ ⟨r' + 1, by omega⟩, rfl, rfl, ?_⟩
          simp only [ovCoreDFA_step, ovCoreStep_vecB, hr', hget, ↓reduceDIte, ↓reduceIte]
      · simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
          ⟨⟨rfl, rfl⟩, rfl⟩
        · exact ⟨.vecB ⟨j, hj⟩ ⟨d, Nat.lt_succ_self d⟩, .midB ⟨j, hj⟩ ⟨0, by omega⟩, rfl, rfl,
            by simp [d]⟩
        · exact ⟨.entBLeaf ⟨j, hj⟩, .entBP ⟨j, hj⟩, rfl, rfl, rfl⟩
        · exact ⟨.entBP ⟨j, hj⟩, .entBZ ⟨j, hj⟩, rfl, rfl, rfl⟩
        · exact ⟨.entBZ ⟨j, hj⟩, .vecB ⟨j, hj⟩ ⟨0, Nat.zero_lt_succ d⟩, rfl, rfl, rfl⟩
      · cases hth : midBIsHash k t <;> rw [hth] at ht
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
          · by_cases htn : t + 1 < 2 * k + 5
            · refine ⟨.midB ⟨j, hj⟩ ⟨t, ht_lt⟩, .midB ⟨j, hj⟩ ⟨t + 1, htn⟩, rfl, ?_, ?_⟩
              · simp [htn, k]
              · simp [hth, htn, k]
            · refine ⟨.midB ⟨j, hj⟩ ⟨t, ht_lt⟩, .revB k j le_rfl hj (lt_two_pow_ovK_right hj),
                rfl, ?_, ?_⟩
              · simp [htn, k]
              · simp [hth, htn, k]
        · simp only [↓reduceIte, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          by_cases htn : t + 1 < 2 * k + 5
          · refine ⟨.midB ⟨j, hj⟩ ⟨t, ht_lt⟩, .midB ⟨j, hj⟩ ⟨t + 1, htn⟩, rfl, ?_, ?_⟩
            · simp [htn, k]
            · simp [hth, htn, k]
          · refine ⟨.midB ⟨j, hj⟩ ⟨t, ht_lt⟩, .revB k j le_rfl hj (lt_two_pow_ovK_right hj),
              rfl, ?_, ?_⟩
            · simp [htn, k]
            · simp [hth, htn, k]
      · simp only [Prod.mk.injEq] at ht
        rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
        by_cases htn : t + 1 < 5
        · refine ⟨.sepB5 ⟨j, hj⟩ ⟨t, ht_lt⟩, .sepB5 ⟨j, hj⟩ ⟨t + 1, htn⟩, rfl, ?_, ?_⟩
          · simp [htn]
          · simp [htn]
        · refine ⟨.sepB5 ⟨j, hj⟩ ⟨t, ht_lt⟩, .vecB ⟨j, hj⟩ ⟨0, Nat.zero_lt_succ d⟩, rfl, ?_, ?_⟩
          · simp [htn]
          · simp [htn]
      · have hval : j / 2 ^ (k - len) * 2 ^ (k - len) < n₂ := by
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hj
        simp only [mem_ovTrieNodeTrans_iff, Bool.false_eq_true, ↓reduceIte] at ht
        rcases ht with ⟨rfl, (⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ |
            ⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩)⟩ |
          ⟨rfl, (⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ | ⟨rfl, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩)⟩
        · exact ⟨.entB len _ hlen hval, .entB (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entB len _ hlen hval, .entBLeaf ⟨_, h2⟩, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entB len _ hlen hval, .entB (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.entB len _ hlen hval, .entBLeaf ⟨_, h2⟩, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdB len _ hlen hval, .fwdB (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdB len _ hlen hval, .sepB5 ⟨_, h2⟩ ⟨0, by omega⟩, rfl, by simp,
            by simp [h1, h2, k]⟩
        · exact ⟨.fwdB len _ hlen hval, .fwdB (len + 1) _ h1 h2, rfl, rfl, by simp [h1, h2, k]⟩
        · exact ⟨.fwdB len _ hlen hval, .sepB5 ⟨_, h2⟩ ⟨0, by omega⟩, rfl, by simp,
            by simp [h1, h2, k]⟩
      · cases h with
        | zero =>
          have hj0 : j = 0 := by simp at hlt; omega
          subst hj0
          simp only [ovRevNodeTrans_zero, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨.revB 0 0 (Nat.zero_le _) hj hlt, .sepB4 ⟨0, by omega⟩, rfl, rfl, rfl⟩
        | succ h' =>
          simp only [ovRevNodeTrans_succ, List.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨.revB (h' + 1) j (by omega) hj hlt,
            .revB h' (j % 2 ^ h') (by omega) (lt_of_le_of_lt (Nat.mod_le _ _) hj)
              (Nat.mod_lt _ (Nat.two_pow_pos h')), rfl, rfl, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨.start, .entA 0 0 (ovK_pos _ _) (by simpa using hA), rfl, rfl, rfl⟩
      · exact ⟨.start, .entB 0 0 (ovK_pos _ _) (by simpa using hB), rfl, rfl, rfl⟩
      · exact ⟨.sepA2, .fwdA 0 0 (ovK_pos _ _) (by simpa using hA), rfl, rfl, rfl⟩
      · exact ⟨.sepB4 ⟨0, by omega⟩, .sepB4 ⟨1, by omega⟩, rfl, rfl, rfl⟩
      · exact ⟨.sepB4 ⟨1, by omega⟩, .sepB4 ⟨2, by omega⟩, rfl, rfl, rfl⟩
      · exact ⟨.sepB4 ⟨2, by omega⟩, .fwdB 0 0 (ovK_pos _ _) (by simpa using hB), rfl, rfl, rfl⟩
  · rintro ⟨s, s', rfl, rfl, hstep⟩
    cases s with
    | start =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_start, Option.some.injEq, reduceCtorEq] at hstep <;>
        subst hstep <;> right <;> simp
    | sepA2 =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_sepA2, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; right; simp
    | sepB4 t =>
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB4] at hstep
      · split_ifs at hstep with ht <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
        · right
          rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 by omega) with h | h | h <;>
            first | omega | simp [h]
      · cases hstep
      · cases hstep
    | entA len val hlen hval =>
      left; left
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        beq_iff_eq, mem_ovTrieNodeTrans_iff, Bool.false_eq_true, ↓reduceIte]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inl ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entA] at hstep
      · cases hstep
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
    | entALeaf i =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entALeaf, Option.some.injEq,
          reduceCtorEq] at hstep <;>
        subst hstep <;>
      · left; left; refine ⟨i.1, i.2, Or.inr ?_⟩; simp
    | entAP i =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entAP, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; left; refine ⟨i.1, i.2, Or.inr ?_⟩; simp
    | entAQ i =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entAQ, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; left; refine ⟨i.1, i.2, Or.inr ?_⟩; simp
    | entAZ i =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entAZ, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; left; refine ⟨i.1, i.2, Or.inr ?_⟩; simp
    | vecA i r =>
      left; left
      refine ⟨i.1, i.2, ?_⟩
      simp only [ovCoreDFA_step, ovCoreStep_vecA] at hstep
      by_cases hrd : r.1 < OV.dim p
      · simp only [hrd, ↓reduceDIte] at hstep
        by_cases hr : r.1 < p.1[i.1].length
        · left
          refine ⟨r.1, hr, ?_⟩
          cases c with
          | hash => cases hstep
          | zero =>
            simp only [Option.some.injEq] at hstep; subst hstep; simp
          | one =>
            split_ifs at hstep with hget
            simp only [Option.some.injEq] at hstep; subst hstep
            rw [List.getD_eq_getElem _ _ hr] at hget
            simp [hget]
        · right
          simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          left; left; left; left
          refine ⟨r.1, ⟨hrd, by omega⟩, ?_⟩
          cases c with
          | hash => cases hstep
          | zero =>
            simp only [Option.some.injEq] at hstep; subst hstep; simp
          | one =>
            split_ifs at hstep
            simp only [Option.some.injEq] at hstep; subst hstep; simp
      · simp only [hrd, ↓reduceDIte] at hstep
        cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hstep
        subst hstep
        have hreq : r.1 = OV.dim p := by omega
        right; simp [hreq]
    | revA h val hh hv1 hv2 =>
      left; left
      refine ⟨val, hv1, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      right
      refine ⟨h, ⟨by omega, hv2⟩, ?_⟩
      cases h with
      | zero =>
        cases c <;>
          simp only [ovCoreDFA_step, ovCoreStep_revA_zero, Option.some.injEq, reduceCtorEq] at hstep
        subst hstep; simp
      | succ h' =>
        simp only [ovCoreDFA_step, ovCoreStep_revA_succ] at hstep
        split_ifs at hstep with hc
        simp only [Option.some.injEq] at hstep; subst hstep; subst hc
        simp
    | fwdA len val hlen hval =>
      left; left
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        beq_iff_eq, mem_ovTrieNodeTrans_iff, ↓reduceIte]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inr ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdA] at hstep
      · cases hstep
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨h1, h3, by simp⟩⟩⟩
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨h1, h3, by simp⟩⟩⟩
    | tailA i t =>
      left; left
      refine ⟨i.1, i.2, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right
      refine ⟨t.1, t.2, ?_⟩
      simp only [ovCoreDFA_step, ovCoreStep_tailA] at hstep
      cases hth : tailAIsHash (ovK p.1.length p.2.length) t.1
      · simp only [hth, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases c <;> simp only [reduceCtorEq] at hstep
        · split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
            simp [htn]
        · split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
            simp [htn]
      · simp only [hth, ↓reduceIte] at hstep ⊢
        cases c <;> simp only [reduceCtorEq] at hstep
        split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
          simp [htn]
    | entB len val hlen hval =>
      left; right
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        beq_iff_eq, mem_ovTrieNodeTrans_iff, Bool.false_eq_true, ↓reduceIte]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inl ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entB] at hstep
      · cases hstep
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨h1, h3, rfl⟩⟩⟩
    | entBLeaf j =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entBLeaf, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; right; refine ⟨j.1, j.2, Or.inr ?_⟩; simp
    | entBP j =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entBP, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; right; refine ⟨j.1, j.2, Or.inr ?_⟩; simp
    | entBZ j =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_entBZ, Option.some.injEq, reduceCtorEq] at hstep
      subst hstep; left; right; refine ⟨j.1, j.2, Or.inr ?_⟩; simp
    | vecB j r =>
      left; right
      refine ⟨j.1, j.2, ?_⟩
      simp only [ovCoreDFA_step, ovCoreStep_vecB] at hstep
      by_cases hrd : r.1 < OV.dim p
      · simp only [hrd, ↓reduceDIte] at hstep
        by_cases hr : r.1 < p.2[j.1].length
        · left
          refine ⟨r.1, hr, ?_⟩
          cases c with
          | hash => cases hstep
          | one =>
            simp only [Option.some.injEq] at hstep; subst hstep; simp
          | zero =>
            split_ifs at hstep with hget
            simp only [Option.some.injEq] at hstep; subst hstep
            rw [List.getD_eq_getElem _ _ hr] at hget
            simp [hget]
        · right
          simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          left; left; left; left; left
          refine ⟨r.1, ⟨hrd, by omega⟩, ?_⟩
          cases c with
          | hash => cases hstep
          | one =>
            simp only [Option.some.injEq] at hstep; subst hstep; simp
          | zero =>
            split_ifs at hstep
            simp only [Option.some.injEq] at hstep; subst hstep; simp
      · simp only [hrd, ↓reduceDIte] at hstep
        cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hstep
        subst hstep
        have hreq : r.1 = OV.dim p := by omega
        right; simp [hreq]
    | midB j t =>
      left; right
      refine ⟨j.1, j.2, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right
      refine ⟨t.1, t.2, ?_⟩
      simp only [ovCoreDFA_step, ovCoreStep_midB] at hstep
      cases hth : midBIsHash (ovK p.1.length p.2.length) t.1
      · simp only [hth, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases c <;> simp only [reduceCtorEq] at hstep
        · split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
            simp [htn]
        · split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
            simp [htn]
      · simp only [hth, ↓reduceIte] at hstep ⊢
        cases c <;> simp only [reduceCtorEq] at hstep
        split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
          simp [htn]
    | revB h val hh hv1 hv2 =>
      left; right
      refine ⟨val, hv1, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      right
      refine ⟨h, ⟨by omega, hv2⟩, ?_⟩
      cases h with
      | zero =>
        cases c <;>
          simp only [ovCoreDFA_step, ovCoreStep_revB_zero, Option.some.injEq, reduceCtorEq] at hstep
        subst hstep; simp
      | succ h' =>
        simp only [ovCoreDFA_step, ovCoreStep_revB_succ] at hstep
        split_ifs at hstep with hc
        simp only [Option.some.injEq] at hstep; subst hstep; subst hc
        simp
    | fwdB len val hlen hval =>
      left; right
      refine ⟨val * 2 ^ (k - len), hval, Or.inr ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
        beq_iff_eq, mem_ovTrieNodeTrans_iff, ↓reduceIte]
      left; right
      refine ⟨len, ⟨hlen, Nat.mul_mod_left _ _⟩, Or.inr ?_⟩
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdB] at hstep
      · cases hstep
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨h1, h3, by simp⟩⟩⟩
      · split_ifs at hstep with h1 h2 h3 <;> simp only [Option.some.injEq] at hstep <;>
          subst hstep
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨h1, h2, rfl⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨h1, h3, by simp⟩⟩⟩
    | sepB5 j t =>
      left; right
      refine ⟨j.1, j.2, Or.inr ?_⟩
      simp only [List.mem_map, List.mem_range]
      left; left; right
      refine ⟨t.1, t.2, ?_⟩
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB5] at hstep
      · split_ifs at hstep with htn <;> simp only [Option.some.injEq] at hstep <;> subst hstep <;>
          simp [htn]
      · cases hstep
      · cases hstep

/-! ### Validity, isomorphism to `ovDFA`, and `UWMinDFA` characterization -/

/-- For every OV instance `p`, `ovToEncDFA p` is a valid binary-encoded partial DFA. -/
theorem ovToEncDFA_isValid (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).IsValid := by
  by_cases h : 0 < p.1.length ∧ 0 < p.2.length
  · rcases h with ⟨hA, hB⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hq0 : q = 0 := by simpa using hq.symm
      subst hq0
      exact (ovToEncDFA_states_mem_iff p hA hB 0).mpr ⟨.start, rfl⟩
    · intro q c q' hmem
      rcases (ovToEncDFA_transitions_mem_iff p hA hB q c q').mp hmem with ⟨s, _, rfl, _, _⟩
      exact (ovToEncDFA_states_mem_iff p hA hB s.toNat).mpr ⟨s, rfl⟩
    · intro q c q' hmem
      rcases (ovToEncDFA_transitions_mem_iff p hA hB q c q').mp hmem with ⟨_, s', _, rfl, _⟩
      exact (ovToEncDFA_states_mem_iff p hA hB s'.toNat).mpr ⟨s', rfl⟩
    · intro q c q₁ q₂ h1 h2
      rcases (ovToEncDFA_transitions_mem_iff p hA hB q c q₁).mp h1 with ⟨s₁, t₁, hs₁, rfl, hst₁⟩
      rcases (ovToEncDFA_transitions_mem_iff p hA hB q c q₂).mp h2 with ⟨s₂, t₂, hs₂, rfl, hst₂⟩
      have hs : s₁ = s₂ := OVState.toNat_injective (hs₁.trans hs₂.symm)
      subst hs
      have ht : t₁ = t₂ := Option.some.inj (hst₁.symm.trans hst₂)
      subst ht; rfl
    · intro q hq
      rw [ovToEncDFA_accepts, ovScanParams_encOV, ovAcceptsOfParams_of_pos hA hB] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (ovToEncDFA_states_mem_iff p hA hB 11).mpr ⟨ovHA hA, by simp [ovHA_eq_revA]⟩
      · exact (ovToEncDFA_states_mem_iff p hA hB 17).mpr ⟨ovHB hB, by simp [ovHB_eq_revB]⟩
  · rw [ovToEncDFA_empty_case p h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq; cases hq; simp
    · intro q c q' hm; cases hm
    · intro q c q' hm; cases hm
    · intro q c q₁ q₂ hm; cases hm
    · intro q hq; simpa using hq

private theorem ovCoreAccept_iff_toNat_mem {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) :
    ovCoreAccept s ↔ s.toNat ∈ ([11, 17] : List ℕ) := by
  rw [ovCoreAccept_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hS : 16 ≤ ovStride d k := by rw [ovStride_eq_add]; omega
  cases s with
  | revA h val hh hv1 hv2 =>
    cases h with
    | zero =>
      have hv0 : val = 0 := by simp at hv2; omega
      subst hv0; simp [hv1]
    | succ h' =>
      simp only [OVState.toNat_revA, OVState.revA.injEq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, false_and, exists_false, reduceCtorEq, or_self, false_iff]
      rintro (h1 | h2) <;> omega
  | revB h val hh hv1 hv2 =>
    cases h with
    | zero =>
      have hv0 : val = 0 := by simp at hv2; omega
      subst hv0; simp [hv1]
    | succ h' =>
      simp only [OVState.toNat_revB, OVState.revB.injEq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, false_and, exists_false, reduceCtorEq, or_self, false_iff]
      rintro (h1 | h2) <;> omega
  | start | sepA2 => simp
  | entA _ _ _ _ | entALeaf _ | entAP _ | entAQ _ | entAZ _ => simp; omega
  | entB _ _ _ _ | entBLeaf _ | entBP _ | entBZ _ | vecA _ _ => simp; omega
  | fwdA _ _ _ _ | tailA _ _ | vecB _ _ | midB _ _ | sepB4 _ | fwdB _ _ _ _ | sepB5 _ _ =>
    simp; omega

/-- For every OV instance `p`, the streaming binary-encoded DFA `(ovToEncDFA p).toPDFA` is
isomorphic to the minimum trimmed partial DFA `ovDFA p` of Lemma 9. -/
noncomputable def ovToEncDFA_iso (p : List (List Bool) × List (List Bool)) :
    PDFA.Iso (ovDFA p) (ovToEncDFA p).toPDFA := by
  by_cases h : 0 < p.1.length ∧ 0 < p.2.length
  · rcases h with ⟨hA, hB⟩
    have hV := ovToEncDFA_isValid p
    let f : OVFullState p → {q : ℕ // q ∈ (ovToEncDFA p).states} := fun q =>
      match q with
      | .core _ _ s => ⟨s.toNat, (ovToEncDFA_states_mem_iff p hA hB s.toNat).mpr ⟨s, rfl⟩⟩
      | .empty he => absurd ⟨hA, hB⟩ he
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        cases a with
        | empty he => exact absurd ⟨hA, hB⟩ he
        | core _ _ s₁ =>
          cases b with
          | empty he => exact absurd ⟨hA, hB⟩ he
          | core _ _ s₂ =>
            have hval : s₁.toNat = s₂.toNat := congrArg Subtype.val hab
            exact congrArg (OVFullState.core hA hB) (OVState.toNat_injective hval)
      · rintro ⟨q, hq⟩
        rcases (ovToEncDFA_states_mem_iff p hA hB q).mp hq with ⟨s, rfl⟩
        exact ⟨.core hA hB s, rfl⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_, ?_⟩
    · have h0 : 0 ∈ (ovToEncDFA p).states :=
        (ovToEncDFA_states_mem_iff p hA hB 0).mpr ⟨.start, rfl⟩
      simp only [ovDFA_start, hA, hB, and_self, ↓reduceDIte, Option.map_some,
        Equiv.ofBijective_apply, EncDFA.toPDFA_start_of_some (ovToEncDFA_start p) h0]
      rfl
    · intro q c
      cases q with
      | empty he => exact absurd ⟨hA, hB⟩ he
      | core _ _ s =>
        simp only [Equiv.ofBijective_apply, f]
        cases hs : (ovCoreDFA p.1 p.2 hA hB).step s c with
        | none =>
          have hStep : (ovDFA p).step (.core hA hB s) c = none := by rw [ovDFA_step_core, hs]; rfl
          rw [hStep, Option.map_none]
          cases ht : (ovToEncDFA p).toPDFA.step ⟨s.toNat, _⟩ c with
          | none => rfl
          | some t =>
            have hmem := (EncDFA.toPDFA_step_eq_some_iff hV _ t c).mp ht
            rcases (ovToEncDFA_transitions_mem_iff p hA hB s.toNat c t.1).mp hmem with
              ⟨s₁, _, hs₁, _, hst₁⟩
            have hEq : s₁ = s := OVState.toNat_injective hs₁
            subst hEq
            rw [hs] at hst₁; cases hst₁
        | some s' =>
          have hStep : (ovDFA p).step (.core hA hB s) c = some (.core hA hB s') := by
            rw [ovDFA_step_core, hs]; rfl
          rw [hStep, Option.map_some]
          symm
          exact (EncDFA.toPDFA_step_eq_some_iff hV _ _ c).mpr
            ((ovToEncDFA_transitions_mem_iff p hA hB s.toNat c s'.toNat).mpr
              ⟨s, s', rfl, rfl, hs⟩)
    · intro q
      cases q with
      | empty he => exact absurd ⟨hA, hB⟩ he
      | core _ _ s =>
        have hacc : (ovToEncDFA p).accepts = [11, 17] := by
          rw [ovToEncDFA_accepts, ovScanParams_encOV, ovAcceptsOfParams_of_pos hA hB]
        simp only [Equiv.ofBijective_apply, f, mem_ovDFA_accept_core, ovCoreDFA_accept,
          Set.mem_ofPred_eq, EncDFA.mem_toPDFA_accept_iff, hacc]
        exact ovCoreAccept_iff_toNat_mem s
  · have hemp := ovToEncDFA_empty_case p h
    let f : OVFullState p → {q : ℕ // q ∈ (ovToEncDFA p).states} := fun q =>
      match q with
      | .core hA hB _ => absurd ⟨hA, hB⟩ h
      | .empty _ => ⟨0, by rw [hemp]; simp⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b _
        cases a with
        | core hA hB _ => exact absurd ⟨hA, hB⟩ h
        | empty _ =>
          cases b with
          | core hA hB _ => exact absurd ⟨hA, hB⟩ h
          | empty _ => rfl
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by rw [hemp] at hq; simpa using hq
        subst hq0
        exact ⟨.empty h, rfl⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_, ?_⟩
    · have h0 : 0 ∈ (ovToEncDFA p).states := by rw [hemp]; simp
      simp only [ovDFA_start, h, ↓reduceDIte, Option.map_some, Equiv.ofBijective_apply,
        EncDFA.toPDFA_start_of_some (ovToEncDFA_start p) h0]
      rfl
    · intro q c
      cases q with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty _ =>
        rw [ovDFA_step_empty, Option.map_none,
          EncDFA.toPDFA_step_of_transitions_nil (by rw [hemp])]
    · intro q
      cases q with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty _ =>
        simp only [Equiv.ofBijective_apply, f, mem_ovDFA_accept_empty,
          EncDFA.mem_toPDFA_accept_iff]
        rw [hemp]; simp

/-- For every OV instance `p`, `(ovToEncDFA p).toPDFA` is a minimum trimmed partial DFA. -/
theorem ovToEncDFA_isMinimalTrimmed (p : List (List Bool) × List (List Bool)) :
    (ovToEncDFA p).toPDFA.IsMinimalTrimmed :=
  (ovToEncDFA_iso p).isMinimalTrimmed (ovDFA_isMinimalTrimmed p)

/-- **Faithfulness of the binary-encoded OV reduction**: `p ∈ OV` if and only if
`ovToEncDFA p ∉ UWMinDFA`. -/
theorem ovToEncDFA_mem_uwMinDFA_iff (p : List (List Bool) × List (List Bool)) :
    p ∈ OV ↔ ovToEncDFA p ∉ UWMinDFA := by
  have hV := ovToEncDFA_isValid p
  have hM := ovToEncDFA_isMinimalTrimmed p
  have hL : (ovToEncDFA p).toPDFA.accepts = (ovDFA p).accepts := (ovToEncDFA_iso p).accepts_eq.symm
  rw [ov_iff_not_isUniversallyWheeler p]
  simp only [mem_uwMinDFA_iff, hV, hM, hL, true_and]

/-! ### Non-vacuity YES and NO witnesses for `ovToEncDFA` and `UWMinDFA` -/

/-- Concrete YES-instance witness: `ovToEncDFA ([[1, 0]], [[0, 1]])` is valid, minimal trimmed,
and outside `UWMinDFA`. -/
theorem ovToEncDFA_yes_witness :
    let p : List (List Bool) × List (List Bool) := ([[true, false]], [[false, true]])
    p ∈ OV ∧ (ovToEncDFA p).IsValid ∧ (ovToEncDFA p).toPDFA.IsMinimalTrimmed ∧
      ovToEncDFA p ∉ UWMinDFA := by
  let p : List (List Bool) × List (List Bool) := ([[true, false]], [[false, true]])
  have hmem : p ∈ OV := ovDFA_yes_witness.1
  exact ⟨hmem, ovToEncDFA_isValid p, ovToEncDFA_isMinimalTrimmed p,
    (ovToEncDFA_mem_uwMinDFA_iff p).mp hmem⟩

/-- Concrete NO-instance witness: `ovToEncDFA ([[1]], [[1]])` is valid, minimal trimmed, and inside
`UWMinDFA`. -/
theorem ovToEncDFA_no_witness :
    let p : List (List Bool) × List (List Bool) := ([[true]], [[true]])
    p ∉ OV ∧ (ovToEncDFA p).IsValid ∧ (ovToEncDFA p).toPDFA.IsMinimalTrimmed ∧
      ovToEncDFA p ∈ UWMinDFA := by
  let p : List (List Bool) × List (List Bool) := ([[true]], [[true]])
  have hnot : p ∉ OV := ovDFA_no_witness.1
  have hmem : ovToEncDFA p ∈ UWMinDFA := by
    by_contra h
    exact hnot ((ovToEncDFA_mem_uwMinDFA_iff p).mpr h)
  exact ⟨hnot, ovToEncDFA_isValid p, ovToEncDFA_isMinimalTrimmed p, hmem⟩

end Papers.arxiv_2504_19537
