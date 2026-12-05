module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Toffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix-Controlled Unary Transfer (`Lemma 6`)

This module formalizes **Lemma 6** (`lemma:encodeunary`, `main.tex:393-402`, proof
`main.tex:563-596`) of Luo–Li–Li (`arXiv:2506.16964`):

* `encodeUnaryOn`: wire-parametric 6-step circuit (`t1`–`t6`) on disjoint registers `pref` (`p`
  qubits), `src` (`k` qubits), `dst` (`k` qubits), and `tag` (`k` clean ancillas), borrowing
  `dst[0]` as the clean ancilla for `toffoliOneAncillaOn` in step `t1`.
* `encodeUnaryOn_props` & `eval_encodeUnaryOn_match` / `eval_encodeUnaryOn_other`: exact
  complexity (`≤ 5004 p + 97 k + 2430` size, `≤ 5402 ⌈log₂(p+1)⌉ + 6 ⌈log₂ k⌉ + 2894` depth) and
  basis-state semantics.
* `encodeUnary_exists`: standalone **Lemma 6** statement for `ℓ_n, ℓ_k, k = 2^{ℓ_k}` and prefix
  `j < 2^{ℓ_n - ℓ_k}` using `k` ancillary qubits.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem blockEmb_val_eu {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

private theorem circuitSize_flatten_map_eu {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (B : ℕ) (hB : ∀ a ∈ L, circuitSize (f a) ≤ B) :
    circuitSize (L.map f).flatten ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.length_cons,
      Nat.add_mul, one_mul]
    have := hB a (by simp)
    have := ih fun x hx => hB x (by simp [hx])
    omega

/-! ### Parallel single-qubit `X` layer on a nodup wire list -/

private noncomputable def notLayer {N : ℕ} (ws : List (Fin N)) : Circuit N :=
  ws.map notGate

private theorem notLayer_props {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    IsElementary (notLayer ws) ∧
    (∀ w, CircuitTouches (notLayer ws) w ↔ w ∈ ws) ∧
    circuitSize (notLayer ws) = ws.length ∧
    circuitDepth (notLayer ws) ≤ 1 ∧
    ActsClassically (notLayer ws) (fun x w => if w ∈ ws then !x w else x w) := by
  induction ws with
  | nil =>
    refine ⟨isElementary_nil, fun w => by simp [notLayer], by simp [notLayer],
      by simp [notLayer], ?_⟩
    rw [actsClassically_iff]; intro x; simp [notLayer]
  | cons a l ih =>
    have ha_not : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl_nd : l.Nodup := (List.nodup_cons.mp hnd).2
    have hL := ih hl_nd
    have hsplit : notLayer (a :: l) = [notGate a] ++ notLayer l := rfl
    have hdisj : DisjointWires [notGate a] (notLayer l) := by
      rw [disjointWires_iff]; intro w ⟨h1, h2⟩
      rw [circuitTouches_notGate_iff] at h1; subst h1
      exact ha_not ((hL.2.1 w).mp h2)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit]; exact isElementary_append.mpr ⟨isElementary_notGate a, hL.1⟩
    · intro w; rw [hsplit, circuitTouches_append, circuitTouches_notGate_iff, hL.2.1]
      simp [eq_comm]
    · rw [hsplit, circuitSize_append, circuitSize_cons, circuitSize_nil, hL.2.2.1]
      simp; omega
    · rw [hsplit]
      exact le_trans (circuitDepth_append_of_disjointWires hdisj)
        (max_le (circuitDepth_singleton_le _) hL.2.2.2.1)
    · rw [actsClassically_iff]; intro x
      rw [hsplit, Circuit.eval_append, actsClassically_apply (actsClassically_notGate a),
        actsClassically_apply hL.2.2.2.2]
      congr 1; funext w
      by_cases hwa : w = a
      · subst hwa; simp [ha_not]
      · by_cases hwl : w ∈ l <;> simp [hwa, hwl]

/-! ### Wire-parametric 6-step circuit (`encodeUnaryOn`) -/

private theorem nodup_t1_wires {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (tag dst : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) :
    (tag ⟨0, hk⟩ :: dst ⟨0, hk⟩ :: (List.finRange p).map pref).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    (List.nodup_finRange p).map pref.injective⟩⟩
  · simp only [List.mem_cons, List.mem_map, not_or]
    refine ⟨h_td _ _, ?_⟩
    rintro ⟨i, _, hi⟩; exact h_pt i ⟨0, hk⟩ hi
  · rintro hm
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    exact h_pd i ⟨0, hk⟩ hi

private theorem nodup_t2_wires {N k : ℕ} (hk : 1 ≤ k) (tag : Fin k ↪ Fin N) :
    (tag ⟨0, hk⟩ :: ((List.finRange k).tail).map tag).Nodup := by
  have hfr : (List.finRange k).Nodup := List.nodup_finRange k
  have hcons : (⟨0, hk⟩ : Fin k) :: (List.finRange k).tail = List.finRange k := by
    cases k with
    | zero => omega
    | succ m =>
      rw [List.finRange_succ]; rfl
  have hnd : ((⟨0, hk⟩ : Fin k) :: (List.finRange k).tail).Nodup := hcons ▸ hfr
  simpa [List.map_cons] using hnd.map tag.injective

private theorem nodup_t3_wires {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (tag : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (j : ℕ) :
    (tag ⟨0, hk⟩ ::
      ((List.finRange p).filter fun idx => natToBitString p j idx).map pref).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,
    ((List.nodup_finRange p).filter _).map pref.injective⟩
  intro hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  exact h_pt i ⟨0, hk⟩ hi

private theorem nodup_t4_ccx {N k : ℕ} (src tag dst : Fin k ↪ Fin N)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (r : Fin k) :
    [dst r, src r, tag r].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨(h_sd r r).symm, (h_td r r).symm⟩, h_st r r, not_false⟩

private theorem nodup_t6_wires {N k : ℕ} (hk : 1 ≤ k) (tag dst : Fin k ↪ Fin N)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) :
    (tag ⟨0, hk⟩ :: (List.finRange k).map dst).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange k).map dst.injective⟩
  intro hm
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  exact h_td ⟨0, hk⟩ r hr.symm

/-- Wire-parametric 6-step circuit (`t1`–`t6`) for **Lemma 6** (`lemma:encodeunary`,
`main.tex:393-402, 563-596`). Transfers `|e_i⟩` from `src` to `dst` while uncomputing `pref` from
`|j⟩` to `|0⟩` and returning `src` and `tag` to `|0⟩`, leaving all non-matching prefixes untouched.
Uses `dst[0]` as the clean ancilla for the multi-controlled Toffoli in step `t1`. -/
noncomputable def encodeUnaryOn {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (src tag dst : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (j : ℕ) : Circuit N :=
  let prefList := (List.finRange p).map pref
  let zeroPos := ((List.finRange p).filter fun idx => !(natToBitString p j idx)).map pref
  let onePos := ((List.finRange p).filter fun idx => natToBitString p j idx).map pref
  let xLayer := notLayer zeroPos
  let t1 := xLayer ++
    toffoliOneAncillaOn prefList (dst ⟨0, hk⟩) (tag ⟨0, hk⟩)
      (nodup_t1_wires hk pref tag dst h_pt h_pd h_td) ++
    xLayer
  let t2 := fanoutCircuit (tag ⟨0, hk⟩) (((List.finRange k).tail).map tag) (nodup_t2_wires hk tag)
  let t3 := fanoutCircuit (tag ⟨0, hk⟩) onePos (nodup_t3_wires hk pref tag h_pt j)
  let t4 := ((List.finRange k).map fun r =>
    ccxCircuit (src r) (tag r) (dst r) (nodup_t4_ccx src tag dst h_st h_sd h_td r)).flatten
  let t5a := (List.finRange k).map fun r => cnotGate (dst r) (src r) (h_sd r r).symm
  let t5b := dagger t2
  let t6 := parallelCnotCircuit ((List.finRange k).map dst) (tag ⟨0, hk⟩)
    (nodup_t6_wires hk tag dst h_td)
  t1 ++ t2 ++ t3 ++ t4 ++ t5a ++ t5b ++ t6

theorem encodeUnaryOn_props {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (src tag dst : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (j : ℕ) :
    IsElementary (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) ∧
    (∀ w, CircuitTouches (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) w →
      (∃ i, pref i = w) ∨ (∃ r, src r = w) ∨ (∃ r, tag r = w) ∨ (∃ r, dst r = w)) ∧
    circuitSize (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) ≤
      5004 * p + 97 * k + 2430 ∧
    circuitDepth (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) ≤
      5402 * Nat.clog 2 (p + 1) + 6 * Nat.clog 2 k + 2895 := by
  set prefList := (List.finRange p).map pref
  set zeroPos := ((List.finRange p).filter fun idx => !(natToBitString p j idx)).map pref
  set onePos := ((List.finRange p).filter fun idx => natToBitString p j idx).map pref
  set xLayer := notLayer zeroPos
  set tof := toffoliOneAncillaOn prefList (dst ⟨0, hk⟩) (tag ⟨0, hk⟩)
    (nodup_t1_wires hk pref tag dst h_pt h_pd h_td)
  set t1 := xLayer ++ tof ++ xLayer
  set tagTail := ((List.finRange k).tail).map tag
  set t2 := fanoutCircuit (tag ⟨0, hk⟩) tagTail (nodup_t2_wires hk tag)
  set t3 := fanoutCircuit (tag ⟨0, hk⟩) onePos (nodup_t3_wires hk pref tag h_pt j)
  set t4 := ((List.finRange k).map fun r =>
    ccxCircuit (src r) (tag r) (dst r) (nodup_t4_ccx src tag dst h_st h_sd h_td r)).flatten
  set t5a := (List.finRange k).map fun r => cnotGate (dst r) (src r) (h_sd r r).symm
  set t5b := dagger t2
  set t6 := parallelCnotCircuit ((List.finRange k).map dst) (tag ⟨0, hk⟩)
    (nodup_t6_wires hk tag dst h_td)
  have hdef : encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j =
      t1 ++ t2 ++ t3 ++ t4 ++ t5a ++ t5b ++ t6 := rfl
  rw [hdef]
  have hzero_nd : zeroPos.Nodup := ((List.nodup_finRange p).filter _).map pref.injective
  have hzero_len : zeroPos.length ≤ p := by
    simp only [zeroPos, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hone_len : onePos.length ≤ p := by
    simp only [onePos, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have htagTail_len : tagTail.length ≤ k := by
    simp only [tagTail, List.length_map, List.length_tail, List.length_finRange]; omega
  have hx := notLayer_props zeroPos hzero_nd
  have htof := toffoliOneAncillaOn_props prefList (dst ⟨0, hk⟩) (tag ⟨0, hk⟩)
    (nodup_t1_wires hk pref tag dst h_pt h_pd h_td)
  have hpref_len : prefList.length = p := by simp [prefList]
  have ht5a_flat : t5a = ((List.finRange k).map fun r =>
      [cnotGate (dst r) (src r) (h_sd r r).symm]).flatten := by
    have hmap : ∀ (L : List (Fin k)) (f : Fin k → PlacedGate N),
        L.map f = (L.map fun a => [f a]).flatten := by
      intro L f; induction L with | nil => rfl | cons a l ih => simp [ih]
    exact hmap _ _
  have ht1_el : IsElementary t1 :=
    isElementary_append.mpr ⟨isElementary_append.mpr ⟨hx.1, htof.1⟩, hx.1⟩
  have ht2_el : IsElementary t2 := isElementary_fanoutCircuit _ _ _
  have ht3_el : IsElementary t3 := isElementary_fanoutCircuit _ _ _
  have ht4_el : IsElementary t4 := isElementary_flatten.mpr fun B hB => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_ccxCircuit _ _ _ _
  have ht5a_el : IsElementary t5a := by
    rw [ht5a_flat, isElementary_flatten]; intro B hB
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_cnotGate _ _ _
  have ht5b_el : IsElementary t5b := isElementary_dagger ht2_el
  have ht6_el : IsElementary t6 := isElementary_parallelCnotCircuit _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨ht1_el, ht2_el⟩, ht3_el⟩, ht4_el⟩, ht5a_el⟩, ht5b_el⟩, ht6_el⟩
  · intro w hw
    have hx_t : ∀ w, CircuitTouches xLayer w → ∃ i, pref i = w := fun w hw' => by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp ((hx.2.1 w).mp hw'); exact ⟨i, hi⟩
    have htof_t : ∀ w, CircuitTouches tof w →
        (∃ i, pref i = w) ∨ (∃ r, tag r = w) ∨ (∃ r, dst r = w) := fun w hw' => by
      have hm := htof.2.1 w hw'
      simp only [List.mem_cons, prefList, List.mem_map] at hm
      rcases hm with rfl | rfl | ⟨i, _, hi⟩
      · exact Or.inr (Or.inl ⟨⟨0, hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨0, hk⟩, rfl⟩)
      · exact Or.inl ⟨i, hi⟩
    have ht2_t : ∀ w, CircuitTouches t2 w → ∃ r, tag r = w := fun w hw' => by
      rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w hw') with rfl | htl
      · exact ⟨⟨0, hk⟩, rfl⟩
      · obtain ⟨r, _, hr⟩ := List.mem_map.mp htl; exact ⟨r, hr⟩
    have ht3_t : ∀ w, CircuitTouches t3 w → (∃ i, pref i = w) ∨ (∃ r, tag r = w) := fun w hw' => by
      rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w hw') with rfl | htl
      · exact Or.inr ⟨⟨0, hk⟩, rfl⟩
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp htl; exact Or.inl ⟨i, hi⟩
    have ht4_t : ∀ w, CircuitTouches t4 w →
        (∃ r, src r = w) ∨ (∃ r, tag r = w) ∨ (∃ r, dst r = w) := fun w hw' => by
      obtain ⟨B, hB, hwB⟩ := (circuitTouches_flatten _ w).mp hw'
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB
      rcases circuitTouches_ccxCircuit _ _ _ _ w hwB with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨r, rfl⟩)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr (Or.inl ⟨r, rfl⟩)
    have ht5a_t : ∀ w, CircuitTouches t5a w → (∃ r, src r = w) ∨ (∃ r, dst r = w) := fun w hw' => by
      rw [ht5a_flat] at hw'
      obtain ⟨B, hB, hwB⟩ := (circuitTouches_flatten _ w).mp hw'
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB
      rcases (circuitTouches_cnotGate_iff _ _ _ w).mp hwB with rfl | rfl
      · exact Or.inr ⟨r, rfl⟩
      · exact Or.inl ⟨r, rfl⟩
    have ht6_t : ∀ w, CircuitTouches t6 w → (∃ r, tag r = w) ∨ (∃ r, dst r = w) := fun w hw' => by
      rcases List.mem_cons.mp (circuitTouches_parallelCnotCircuit _ _ _ w hw') with rfl | htl
      · exact Or.inl ⟨⟨0, hk⟩, rfl⟩
      · obtain ⟨r, _, hr⟩ := List.mem_map.mp htl; exact Or.inr ⟨r, hr⟩
    rcases (circuitTouches_append _ _ w).mp hw with h16 | h7
    · rcases (circuitTouches_append _ _ w).mp h16 with h15 | h6
      · rcases (circuitTouches_append _ _ w).mp h15 with h14 | h5
        · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
          · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
            · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
              · rcases (circuitTouches_append _ _ w).mp h1 with h1a | h1c
                · rcases (circuitTouches_append _ _ w).mp h1a with ha | hb
                  · exact Or.inl (hx_t w ha)
                  · rcases htof_t w hb with h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inl (hx_t w h1c)
              · exact Or.inr (Or.inr (Or.inl (ht2_t w h2)))
            · rcases ht3_t w h3 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
          · rcases ht4_t w h4 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        · rcases ht5a_t w h5 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      · rw [circuitTouches_dagger] at h6
        exact Or.inr (Or.inr (Or.inl (ht2_t w h6)))
    · rcases ht6_t w h7 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · -- Size
    have hx_sz : circuitSize xLayer ≤ p := by rw [hx.2.2.1]; exact hzero_len
    have htof_sz : circuitSize tof ≤ 5000 * p + 2430 := by simpa [hpref_len] using htof.2.2.1
    have ht1_sz : circuitSize t1 ≤ 5002 * p + 2430 := by
      simp only [t1, circuitSize_append]; omega
    have ht2_sz : circuitSize t2 ≤ 2 * k :=
      le_trans (circuitSize_fanoutCircuit_le _ _ _) (by omega)
    have ht3_sz : circuitSize t3 ≤ 2 * p :=
      le_trans (circuitSize_fanoutCircuit_le _ _ _) (by omega)
    have ht4_sz : circuitSize t4 ≤ 90 * k := by
      have h := circuitSize_flatten_map_eu (List.finRange k)
        (fun r => ccxCircuit (src r) (tag r) (dst r) (nodup_t4_ccx src tag dst h_st h_sd h_td r))
        90 (fun r _ => circuitSize_ccxCircuit_le _ _ _ _)
      simp only [List.length_finRange] at h; dsimp only [t4]; omega
    have ht5a_sz : circuitSize t5a ≤ k := by
      rw [ht5a_flat]
      have h := circuitSize_flatten_map_eu (List.finRange k)
        (fun r => [cnotGate (dst r) (src r) (h_sd r r).symm]) 1 (fun _ _ => by simp)
      simp only [List.length_finRange, mul_one] at h; exact h
    have ht5b_sz : circuitSize t5b ≤ 2 * k := by rw [circuitSize_dagger]; exact ht2_sz
    have ht6_sz : circuitSize t6 ≤ 2 * k := by
      simpa using circuitSize_parallelCnotCircuit_le ((List.finRange k).map dst) (tag ⟨0, hk⟩)
        (nodup_t6_wires hk tag dst h_td)
    simp only [circuitSize_append]; omega
  · -- Depth
    have hx_dp : circuitDepth xLayer ≤ 1 := hx.2.2.2.1
    have htof_dp : circuitDepth tof ≤ 5400 * Nat.clog 2 (p + 1) + 2798 := by
      simpa [hpref_len] using htof.2.2.2
    have ht1_dp : circuitDepth t1 ≤ 5400 * Nat.clog 2 (p + 1) + 2800 := by
      have d1 : circuitDepth t1 ≤ circuitDepth (xLayer ++ tof) + circuitDepth xLayer :=
        circuitDepth_append_le _ _
      have d2 := circuitDepth_append_le xLayer tof
      omega
    have ht2_dp : circuitDepth t2 ≤ 2 * Nat.clog 2 k + 1 :=
      le_trans (circuitDepth_fanoutCircuit_le _ _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 htagTail_len)) 1)
    have ht3_dp : circuitDepth t3 ≤ 2 * Nat.clog 2 (p + 1) + 1 :=
      le_trans (circuitDepth_fanoutCircuit_le _ _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (by omega))) 1)
    have ht4_dp : circuitDepth t4 ≤ 90 := by
      refine circuitDepth_flatten_le_of_pairwise _ 90 ?_ ?_
      · rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {r1 r2} hne => ?_) (List.nodup_finRange k)
        rw [disjointWires_iff]; intro w ⟨h1, h2⟩
        rcases circuitTouches_ccxCircuit _ _ _ _ w h1 with hw1 | hw1 | hw1 <;>
          rcases circuitTouches_ccxCircuit _ _ _ _ w h2 with hw2 | hw2 | hw2
        · exact hne (dst.injective (hw1.symm.trans hw2))
        · exact h_sd r2 r1 (hw2.symm.trans hw1)
        · exact h_td r2 r1 (hw2.symm.trans hw1)
        · exact h_sd r1 r2 (hw1.symm.trans hw2)
        · exact hne (src.injective (hw1.symm.trans hw2))
        · exact h_st r1 r2 (hw1.symm.trans hw2)
        · exact h_td r1 r2 (hw1.symm.trans hw2)
        · exact h_st r2 r1 (hw2.symm.trans hw1)
        · exact hne (tag.injective (hw1.symm.trans hw2))
      · intro B hB; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB
        exact le_trans (circuitDepth_le_circuitSize _) (circuitSize_ccxCircuit_le _ _ _ _)
    have ht5a_dp : circuitDepth t5a ≤ 1 := by
      rw [ht5a_flat]
      refine circuitDepth_flatten_le_of_pairwise _ 1 ?_ ?_
      · rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {r1 r2} hne => ?_) (List.nodup_finRange k)
        rw [disjointWires_iff]; intro w ⟨h1, h2⟩
        rcases (circuitTouches_cnotGate_iff _ _ _ w).mp h1 with hw1 | hw1 <;>
          rcases (circuitTouches_cnotGate_iff _ _ _ w).mp h2 with hw2 | hw2
        · exact hne (dst.injective (hw1.symm.trans hw2))
        · exact h_sd r2 r1 (hw2.symm.trans hw1)
        · exact h_sd r1 r2 (hw1.symm.trans hw2)
        · exact hne (src.injective (hw1.symm.trans hw2))
      · intro B hB; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hB
        exact circuitDepth_singleton_le _
    have ht5b_dp : circuitDepth t5b ≤ 2 * Nat.clog 2 k + 1 := by
      rw [circuitDepth_dagger]; exact ht2_dp
    have ht6_dp : circuitDepth t6 ≤ 2 * Nat.clog 2 k + 1 := by
      simpa using circuitDepth_parallelCnotCircuit_le ((List.finRange k).map dst) (tag ⟨0, hk⟩)
        (nodup_t6_wires hk tag dst h_td)
    have d1 := circuitDepth_append_le (t1 ++ t2 ++ t3 ++ t4 ++ t5a ++ t5b) t6
    have d2 := circuitDepth_append_le (t1 ++ t2 ++ t3 ++ t4 ++ t5a) t5b
    have d3 := circuitDepth_append_le (t1 ++ t2 ++ t3 ++ t4) t5a
    have d4 := circuitDepth_append_le (t1 ++ t2 ++ t3) t4
    have d5 := circuitDepth_append_le (t1 ++ t2) t3
    have d6 := circuitDepth_append_le t1 t2
    omega

/-! ### Exact basis-state evaluation of `encodeUnaryOn` -/

private theorem eval_t4_ccx {N k : ℕ} (src tag dst : Fin k ↪ Fin N)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) :
    ActsClassically
      (((List.finRange k).map fun r =>
        ccxCircuit (src r) (tag r) (dst r) (nodup_t4_ccx src tag dst h_st h_sd h_td r)).flatten)
      (fun x w =>
        if h : ∃ r : Fin k, dst r = w then
          x w ^^ (x (src (Classical.choose h)) && x (tag (Classical.choose h)))
        else x w) := by
  rw [actsClassically_iff]; intro x
  have hgen : ∀ (rs : List (Fin k)), rs.Nodup →
      Circuit.eval (rs.map fun r =>
          ccxCircuit (src r) (tag r) (dst r) (nodup_t4_ccx src tag dst h_st h_sd h_td r)).flatten
        (ket x) =
        ket (fun w =>
          if h : ∃ r ∈ rs, dst r = w then
            x w ^^ (x (src (Classical.choose h)) && x (tag (Classical.choose h)))
          else x w) := by
    intro rs hnd
    induction rs using List.reverseRecOn with
    | nil => simp
    | append_singleton rs r ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hr_not : r ∉ rs := fun hm => (List.nodup_append.mp hnd).2.2 r hm r (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd', actsClassically_apply (actsClassically_ccxCircuit _ _ _ _)]
      congr 1; funext w
      have hnoS : ¬∃ r' ∈ rs, dst r' = src r := fun ⟨r', _, h⟩ => h_sd r r' h.symm
      have hnoT : ¬∃ r' ∈ rs, dst r' = tag r := fun ⟨r', _, h⟩ => h_td r r' h.symm
      by_cases hwr : w = dst r
      · subst hwr
        have hno_rs : ¬∃ r' ∈ rs, dst r' = dst r := fun ⟨r', hr', h⟩ =>
          hr_not (dst.injective h ▸ hr')
        have hex : ∃ r' ∈ rs ++ [r], dst r' = dst r := ⟨r, by simp, rfl⟩
        have hch : Classical.choose hex = r := dst.injective (Classical.choose_spec hex).2
        simp only [Function.update_self, hno_rs, hnoS, hnoT, ↓reduceDIte, hex, hch]
      · rw [Function.update_of_ne hwr]
        have hiff : (∃ r' ∈ rs, dst r' = w) ↔ (∃ r' ∈ rs ++ [r], dst r' = w) := by
          constructor
          · rintro ⟨r', hr', h⟩; exact ⟨r', List.mem_append_left _ hr', h⟩
          · rintro ⟨r', hr', h⟩
            rcases List.mem_append.mp hr' with h1 | h2
            · exact ⟨r', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwr
        by_cases h1 : ∃ r' ∈ rs, dst r' = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            dst.injective ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
          rw [heq]
        · have h2 : ¬∃ r' ∈ rs ++ [r], dst r' = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  rw [hgen (List.finRange k) (List.nodup_finRange k)]
  congr 1; funext w
  by_cases h1 : ∃ r : Fin k, dst r = w
  · obtain ⟨r, rfl⟩ := h1
    have ha : ∃ r' ∈ List.finRange k, dst r' = dst r := ⟨r, by simp, rfl⟩
    have hb : ∃ r' : Fin k, dst r' = dst r := ⟨r, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : Classical.choose ha = r := dst.injective (Classical.choose_spec ha).2
    have hc2 : Classical.choose hb = r := dst.injective (Classical.choose_spec hb)
    rw [hc1, hc2]
  · have ha : ¬∃ r' ∈ List.finRange k, dst r' = w := fun ⟨r', _, h⟩ => h1 ⟨r', h⟩
    simp only [ha, h1, ↓reduceDIte]

private theorem eval_t5a_cnot {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (h_sd : ∀ r1 r2, src r1 ≠ dst r2) :
    ActsClassically
      ((List.finRange k).map fun r => cnotGate (dst r) (src r) (h_sd r r).symm)
      (fun x w =>
        if h : ∃ r : Fin k, src r = w then
          x w ^^ x (dst (Classical.choose h))
        else x w) := by
  rw [actsClassically_iff]; intro x
  have hgen : ∀ (rs : List (Fin k)), rs.Nodup →
      Circuit.eval (rs.map fun r => cnotGate (dst r) (src r) (h_sd r r).symm) (ket x) =
        ket (fun w =>
          if h : ∃ r ∈ rs, src r = w then x w ^^ x (dst (Classical.choose h)) else x w) := by
    intro rs hnd
    induction rs using List.reverseRecOn with
    | nil => simp
    | append_singleton rs r ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hr_not : r ∉ rs := fun hm => (List.nodup_append.mp hnd).2.2 r hm r (by simp) rfl
      rw [List.map_append, List.map_singleton, Circuit.eval_append, ih hnd',
        actsClassically_apply (actsClassically_cnotGate _ _ _)]
      congr 1; funext w
      have hnoD : ¬∃ r' ∈ rs, src r' = dst r := fun ⟨r', _, h⟩ => h_sd r' r h
      by_cases hwr : w = src r
      · subst hwr
        have hno_rs : ¬∃ r' ∈ rs, src r' = src r := fun ⟨r', hr', h⟩ =>
          hr_not (src.injective h ▸ hr')
        have hex : ∃ r' ∈ rs ++ [r], src r' = src r := ⟨r, by simp, rfl⟩
        have hch : Classical.choose hex = r := src.injective (Classical.choose_spec hex).2
        simp only [Function.update_self, hno_rs, hnoD, ↓reduceDIte, hex, hch]
      · rw [Function.update_of_ne hwr]
        have hiff : (∃ r' ∈ rs, src r' = w) ↔ (∃ r' ∈ rs ++ [r], src r' = w) := by
          constructor
          · rintro ⟨r', hr', h⟩; exact ⟨r', List.mem_append_left _ hr', h⟩
          · rintro ⟨r', hr', h⟩
            rcases List.mem_append.mp hr' with h1 | h2
            · exact ⟨r', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwr
        by_cases h1 : ∃ r' ∈ rs, src r' = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            src.injective ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
          rw [heq]
        · have h2 : ¬∃ r' ∈ rs ++ [r], src r' = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  rw [hgen (List.finRange k) (List.nodup_finRange k)]
  congr 1; funext w
  by_cases h1 : ∃ r : Fin k, src r = w
  · obtain ⟨r, rfl⟩ := h1
    have ha : ∃ r' ∈ List.finRange k, src r' = src r := ⟨r, by simp, rfl⟩
    have hb : ∃ r' : Fin k, src r' = src r := ⟨r, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : Classical.choose ha = r := src.injective (Classical.choose_spec ha).2
    have hc2 : Classical.choose hb = r := src.injective (Classical.choose_spec hb)
    rw [hc1, hc2]
  · have ha : ¬∃ r' ∈ List.finRange k, src r' = w := fun ⟨r', _, h⟩ => h1 ⟨r', h⟩
    simp only [ha, h1, ↓reduceDIte]

private theorem listXor_map_decide {N k : ℕ} (dst : Fin k ↪ Fin N)
    (i : Fin k) (y : Fin N → Bool) (hy : ∀ r : Fin k, y (dst r) = decide (r = i)) :
    listXor ((List.finRange k).map dst) y = true := by
  have hgen : ∀ (rs : List (Fin k)), rs.Nodup →
      listXor (rs.map dst) y = decide (i ∈ rs) := by
    intro rs hnd
    induction rs with
    | nil => simp [listXor_nil]
    | cons r rs ih =>
      rw [List.map_cons, listXor_cons, ih (List.nodup_cons.mp hnd).2, hy r]
      by_cases hri : r = i
      · subst hri
        have hnot : r ∉ rs := (List.nodup_cons.mp hnd).1
        simp [hnot]
      · have hir : i ≠ r := Ne.symm hri
        simp [hri, hir]
  simpa using hgen (List.finRange k) (List.nodup_finRange k)

private theorem listXor_map_false {N k : ℕ} (dst : Fin k ↪ Fin N)
    (y : Fin N → Bool) (hy : ∀ r : Fin k, y (dst r) = false) :
    listXor ((List.finRange k).map dst) y = false := by
  have hgen : ∀ (rs : List (Fin k)), listXor (rs.map dst) y = false := by
    intro rs
    induction rs with
    | nil => simp [listXor_nil]
    | cons r rs ih => rw [List.map_cons, listXor_cons, hy r, ih]; rfl
  exact hgen (List.finRange k)

private theorem eval_encodeUnaryOn_t1 {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (tag dst : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (j : ℕ)
    (x : Fin N → Bool) (hdst0 : x (dst ⟨0, hk⟩) = false) :
    Circuit.eval
      (notLayer (((List.finRange p).filter fun idx => !(natToBitString p j idx)).map pref) ++
        toffoliOneAncillaOn ((List.finRange p).map pref) (dst ⟨0, hk⟩) (tag ⟨0, hk⟩)
          (nodup_t1_wires hk pref tag dst h_pt h_pd h_td) ++
        notLayer (((List.finRange p).filter fun idx => !(natToBitString p j idx)).map pref))
      (ket x) =
      ket (Function.update x (tag ⟨0, hk⟩)
        (x (tag ⟨0, hk⟩) ^^ decide (∀ idx : Fin p, x (pref idx) = natToBitString p j idx))) := by
  set zeroPos := ((List.finRange p).filter fun idx => !(natToBitString p j idx)).map pref
  have hzero_nd : zeroPos.Nodup := ((List.nodup_finRange p).filter _).map pref.injective
  have hxcl := (notLayer_props zeroPos hzero_nd).2.2.2.2
  have hdst0_not : dst ⟨0, hk⟩ ∉ zeroPos := fun hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_pd idx ⟨0, hk⟩ hi
  have htag0_not : tag ⟨0, hk⟩ ∉ zeroPos := fun hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_pt idx ⟨0, hk⟩ hi
  rw [Circuit.eval_append, Circuit.eval_append, actsClassically_apply hxcl x]
  set x1 : Fin N → Bool := fun w => if w ∈ zeroPos then !x w else x w
  have hx1_dst : x1 (dst ⟨0, hk⟩) = false := by simp [x1, hdst0_not, hdst0]
  rw [eval_toffoliOneAncillaOn _ _ _ _ x1 hx1_dst, actsClassically_apply hxcl]
  have hall_eq : ((List.finRange p).map pref).all x1 =
      decide (∀ idx : Fin p, x (pref idx) = natToBitString p j idx) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
    refine forall_congr' fun idx => ?_
    have hmem_iff : pref idx ∈ zeroPos ↔ natToBitString p j idx = false := by
      simp only [zeroPos, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true']
      constructor
      · rintro ⟨idx', hidx', heq⟩; rw [← pref.injective heq]; exact hidx'
      · intro h; exact ⟨idx, h, rfl⟩
    dsimp only [x1]
    cases hb : natToBitString p j idx
    · have hm : pref idx ∈ zeroPos := hmem_iff.mpr hb
      simp [hm]
    · have hm : pref idx ∉ zeroPos := fun h => by
        have := hmem_iff.mp h; rw [hb] at this; exact absurd this (by decide)
      simp [hm]
  rw [hall_eq]
  congr 1; funext w
  by_cases hwt : w = tag ⟨0, hk⟩
  · subst hwt; simp [htag0_not, x1]
  · by_cases hwz : w ∈ zeroPos <;> simp [hwz, Function.update_of_ne hwt, x1]

/-- Matching-prefix evaluation of `encodeUnaryOn` (**Lemma 6**, `Eq. (equ:tounary)`):
when `pref` encodes `j`, `src` holds unary `|e_i⟩`, and `tag = dst = 0`, `encodeUnaryOn` clears
`pref` and `src` to `0`, restores `tag` to `0`, writes `|e_i⟩` into `dst`, and preserves all
other wires. -/
theorem eval_encodeUnaryOn_match {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (src tag dst : Fin k ↪ Fin N)
    (h_ps : ∀ i r, pref i ≠ src r)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (j : ℕ)
    (x : Fin N → Bool) (i : Fin k)
    (hpref : ∀ idx : Fin p, x (pref idx) = natToBitString p j idx)
    (hsrc : ∀ r : Fin k, x (src r) = decide (r = i))
    (htag : ∀ r : Fin k, x (tag r) = false)
    (hdst : ∀ r : Fin k, x (dst r) = false) :
    Circuit.eval (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) (ket x) =
      ket (fun w =>
        if ∃ idx : Fin p, pref idx = w then false
        else if ∃ r : Fin k, src r = w then false
        else if h : ∃ r : Fin k, dst r = w then decide (Classical.choose h = i)
        else x w) := by
  set tagTail := ((List.finRange k).tail).map tag
  set onePos := ((List.finRange p).filter fun idx => natToBitString p j idx).map pref
  have ht2_cl := actsClassically_fanoutCircuit (tag ⟨0, hk⟩) tagTail (nodup_t2_wires hk tag)
  have ht2_inv : Function.Involutive
      (fun (y : Fin N → Bool) w => if w ∈ tagTail then y w ^^ y (tag ⟨0, hk⟩) else y w) :=
    fun y => by
      funext w
      have h0_not : tag ⟨0, hk⟩ ∉ tagTail := (List.nodup_cons.mp (nodup_t2_wires hk tag)).1
      by_cases hw : w ∈ tagTail <;> simp [hw, h0_not]
  have ht5b_cl := actsClassically_dagger_of_involutive ht2_cl ht2_inv
  have ht3_cl := actsClassically_fanoutCircuit (tag ⟨0, hk⟩) onePos
    (nodup_t3_wires hk pref tag h_pt j)
  have ht4_cl := eval_t4_ccx src tag dst h_st h_sd h_td
  have ht5a_cl := eval_t5a_cnot src dst h_sd
  have ht6_cl := actsClassically_parallelCnotCircuit ((List.finRange k).map dst) (tag ⟨0, hk⟩)
    (nodup_t6_wires hk tag dst h_td)
  dsimp only [encodeUnaryOn]
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_append]
  rw [eval_encodeUnaryOn_t1 hk pref tag dst h_pt h_pd h_td j x (hdst ⟨0, hk⟩)]
  have hdec : decide (∀ idx : Fin p, x (pref idx) = natToBitString p j idx) = true :=
    decide_eq_true hpref
  rw [hdec, htag, Bool.false_xor]
  rw [actsClassically_apply ht2_cl, actsClassically_apply ht3_cl, actsClassically_apply ht4_cl,
    actsClassically_apply ht5a_cl, actsClassically_apply ht5b_cl, actsClassically_apply ht6_cl]
  have htag_tail_mem : ∀ r : Fin k, tag r ∈ tagTail ↔ r.val ≠ 0 := fun r => by
    have hcons : (⟨0, hk⟩ : Fin k) :: (List.finRange k).tail = List.finRange k := by
      cases k with | zero => omega | succ m => rw [List.finRange_succ]; rfl
    have hmem_fr : r ∈ (⟨0, hk⟩ : Fin k) :: (List.finRange k).tail := by rw [hcons]; simp
    have h0_not_tl : (⟨0, hk⟩ : Fin k) ∉ (List.finRange k).tail := by
      have hnd : ((⟨0, hk⟩ : Fin k) :: (List.finRange k).tail).Nodup :=
        hcons ▸ List.nodup_finRange k
      exact (List.nodup_cons.mp hnd).1
    simp only [tagTail, List.mem_map]
    constructor
    · rintro ⟨r', hr', heq⟩
      have hrr := tag.injective heq; subst hrr
      intro h0; exact h0_not_tl ((Fin.ext h0 : r' = ⟨0, hk⟩) ▸ hr')
    · intro hne
      rcases List.mem_cons.mp hmem_fr with h0 | htl
      · exact absurd (congrArg Fin.val h0) hne
      · exact ⟨r, htl, rfl⟩
  have h1_not_in_tail : tag ⟨0, hk⟩ ∉ tagTail := (List.nodup_cons.mp (nodup_t2_wires hk tag)).1
  have htag0_not_one : tag ⟨0, hk⟩ ∉ onePos := fun hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_pt idx ⟨0, hk⟩ hi
  have hsrc_not_one : ∀ r, src r ∉ onePos := fun r hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_ps idx r hi
  have hdst_not_one : ∀ r, dst r ∉ onePos := fun r hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_pd idx r hi
  have htag_not_one : ∀ r, tag r ∉ onePos := fun r hm => by
    obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact h_pt idx r hi
  have hsrc_not_tail : ∀ r, src r ∉ tagTail := fun r hm => by
    obtain ⟨r', _, hr'⟩ := List.mem_map.mp hm; exact h_st r r' hr'.symm
  have hdst_not_tail : ∀ r, dst r ∉ tagTail := fun r hm => by
    obtain ⟨r', _, hr'⟩ := List.mem_map.mp hm; exact h_td r' r hr'
  have hpref_not_tail : ∀ idx, pref idx ∉ tagTail := fun idx hm => by
    obtain ⟨r', _, hr'⟩ := List.mem_map.mp hm; exact h_pt idx r' hr'.symm
  let y1 : Fin N → Bool := Function.update x (tag ⟨0, hk⟩) true
  let y2 : Fin N → Bool := fun w => if w ∈ tagTail then y1 w ^^ y1 (tag ⟨0, hk⟩) else y1 w
  let y3 : Fin N → Bool := fun w => if w ∈ onePos then y2 w ^^ y2 (tag ⟨0, hk⟩) else y2 w
  let y4 : Fin N → Bool := fun w =>
    if h : ∃ r : Fin k, dst r = w then
      y3 w ^^ (y3 (src (Classical.choose h)) && y3 (tag (Classical.choose h)))
    else y3 w
  let y5a : Fin N → Bool := fun w =>
    if h : ∃ r : Fin k, src r = w then y4 w ^^ y4 (dst (Classical.choose h)) else y4 w
  let y5 : Fin N → Bool := fun w => if w ∈ tagTail then y5a w ^^ y5a (tag ⟨0, hk⟩) else y5a w
  change ket (Function.update y5 (tag ⟨0, hk⟩)
      (y5 (tag ⟨0, hk⟩) ^^ listXor ((List.finRange k).map dst) y5)) = _
  have hy2_tag : ∀ r : Fin k, y2 (tag r) = true := fun r => by
    dsimp only [y2, y1]
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, hk⟩ := Fin.ext hr0
      subst hreq; simp [h1_not_in_tail]
    · have hmt : tag r ∈ tagTail := (htag_tail_mem r).mpr hr0
      have hne : tag r ≠ tag ⟨0, hk⟩ := fun h => hr0 (congrArg Fin.val (tag.injective h))
      simp [hmt, Function.update_of_ne hne, htag r]
  have hy3_tag : ∀ r : Fin k, y3 (tag r) = true := fun r => by
    dsimp only [y3]; simp [htag_not_one r, hy2_tag r]
  have hy3_src : ∀ r : Fin k, y3 (src r) = decide (r = i) := fun r => by
    dsimp only [y3, y2, y1]
    simp [hsrc_not_one r, hsrc_not_tail r, Function.update_of_ne (h_st r ⟨0, hk⟩), hsrc r]
  have hy3_dst : ∀ r : Fin k, y3 (dst r) = false := fun r => by
    dsimp only [y3, y2, y1]
    simp [hdst_not_one r, hdst_not_tail r, Function.update_of_ne (h_td ⟨0, hk⟩ r).symm, hdst r]
  have hy4_dst : ∀ r : Fin k, y4 (dst r) = decide (r = i) := fun r => by
    have hexD : ∃ r', dst r' = dst r := ⟨r, rfl⟩
    have hchD : Classical.choose hexD = r := dst.injective (Classical.choose_spec hexD)
    dsimp only [y4]
    simp only [hexD, ↓reduceDIte, hchD, hy3_dst r, hy3_src r, hy3_tag r, Bool.and_true,
      Bool.false_xor]
  have hy4_src : ∀ r : Fin k, y4 (src r) = decide (r = i) := fun r => by
    have hnoD : ¬∃ r', dst r' = src r := fun ⟨r', h⟩ => h_sd r r' h.symm
    dsimp only [y4]; simp [hnoD, hy3_src r]
  have hy4_tag : ∀ r : Fin k, y4 (tag r) = true := fun r => by
    have hnoD : ¬∃ r', dst r' = tag r := fun ⟨r', h⟩ => h_td r r' h.symm
    dsimp only [y4]; simp [hnoD, hy3_tag r]
  have hy5a_dst : ∀ r : Fin k, y5a (dst r) = decide (r = i) := fun r => by
    have hnoS : ¬∃ r', src r' = dst r := fun ⟨r', h⟩ => h_sd r' r h
    dsimp only [y5a]; simp [hnoS, hy4_dst r]
  have hy5a_src : ∀ r : Fin k, y5a (src r) = false := fun r => by
    have hexS : ∃ r', src r' = src r := ⟨r, rfl⟩
    have hchS : Classical.choose hexS = r := src.injective (Classical.choose_spec hexS)
    dsimp only [y5a]; simp only [hexS, ↓reduceDIte, hchS, hy4_src r, hy4_dst r, Bool.xor_self]
  have hy5a_tag : ∀ r : Fin k, y5a (tag r) = true := fun r => by
    have hnoS : ¬∃ r', src r' = tag r := fun ⟨r', h⟩ => h_st r' r h
    dsimp only [y5a]; simp [hnoS, hy4_tag r]
  have hy5_dst : ∀ r : Fin k, y5 (dst r) = decide (r = i) := fun r => by
    dsimp only [y5]; simp [hdst_not_tail r, hy5a_dst r]
  have hxor_t6 : listXor ((List.finRange k).map dst) y5 = true :=
    listXor_map_decide dst i y5 hy5_dst
  rw [hxor_t6]
  congr 1; funext w
  by_cases hwt0 : w = tag ⟨0, hk⟩
  · subst hwt0
    have hnoP : ¬∃ idx, pref idx = tag ⟨0, hk⟩ := fun ⟨idx, h⟩ => h_pt idx ⟨0, hk⟩ h
    have hnoS : ¬∃ r, src r = tag ⟨0, hk⟩ := fun ⟨r, h⟩ => h_st r ⟨0, hk⟩ h
    have hnoD : ¬∃ r, dst r = tag ⟨0, hk⟩ := fun ⟨r, h⟩ => h_td ⟨0, hk⟩ r h.symm
    simp only [Function.update_self, hnoP, hnoS, ↓reduceIte, hnoD, ↓reduceDIte, htag]
    dsimp only [y5]
    simp [h1_not_in_tail, hy5a_tag ⟨0, hk⟩]
  · rw [Function.update_of_ne hwt0]
    by_cases hwP : ∃ idx : Fin p, pref idx = w
    · obtain ⟨idx, rfl⟩ := hwP
      have hnoS : ¬∃ r, src r = pref idx := fun ⟨r, h⟩ => h_ps idx r h.symm
      have hnoD : ¬∃ r, dst r = pref idx := fun ⟨r, h⟩ => h_pd idx r h.symm
      have hm_one : pref idx ∈ onePos ↔ natToBitString p j idx = true := by
        simp only [onePos, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨fun ⟨idx', h1, h2⟩ => pref.injective h2 ▸ h1, fun h => ⟨idx, h, rfl⟩⟩
      have hexP : ∃ idx' : Fin p, pref idx' = pref idx := ⟨idx, rfl⟩
      simp only [hexP, ↓reduceIte]
      dsimp only [y5, y5a, y4, y3]
      simp only [hpref_not_tail idx, hnoS, hnoD, ↓reduceIte, ↓reduceDIte, hy2_tag ⟨0, hk⟩]
      have hy2_p : y2 (pref idx) = natToBitString p j idx := by
        dsimp only [y2, y1]
        simp [hpref_not_tail idx, Function.update_of_ne (h_pt idx ⟨0, hk⟩), hpref idx]
      rw [hy2_p]
      cases hb : natToBitString p j idx
      · have hno : pref idx ∉ onePos := fun h => by
          have := hm_one.mp h; rw [hb] at this; exact Bool.false_ne_true this
        simp [hno]
      · have hyes : pref idx ∈ onePos := hm_one.mpr hb
        simp [hyes]
    · simp only [hwP, ↓reduceIte]
      by_cases hwS : ∃ r : Fin k, src r = w
      · obtain ⟨r, rfl⟩ := hwS
        have hexS : ∃ r', src r' = src r := ⟨r, rfl⟩
        simp only [hexS, ↓reduceIte]
        dsimp only [y5]; simp [hsrc_not_tail r, hy5a_src r]
      · simp only [hwS, ↓reduceIte]
        by_cases hwD : ∃ r : Fin k, dst r = w
        · obtain ⟨r, rfl⟩ := hwD
          have hexD : ∃ r', dst r' = dst r := ⟨r, rfl⟩
          have hchD : Classical.choose hexD = r := dst.injective (Classical.choose_spec hexD)
          simp only [hexD, ↓reduceDIte, hchD]
          exact hy5_dst r
        · simp only [hwD, ↓reduceDIte]
          have hw_not_one : w ∉ onePos := fun hm => by
            obtain ⟨idx, _, hi⟩ := List.mem_map.mp hm; exact hwP ⟨idx, hi⟩
          by_cases hwT : w ∈ tagTail
          · obtain ⟨r, hr_tl, rfl⟩ := List.mem_map.mp hwT
            dsimp only [y5]
            simp [hwT, hy5a_tag r, hy5a_tag ⟨0, hk⟩, htag r]
          · dsimp only [y5, y5a, y4, y3, y2, y1]
            simp [hwT, hwS, hwD, hw_not_one, Function.update_of_ne hwt0]

/-- Non-matching-prefix evaluation of `encodeUnaryOn` (**Lemma 6**): whenever `pref` does NOT
encode `j` (for arbitrary `src` contents) and `tag = dst = 0`, `encodeUnaryOn` acts as the exact
identity on `ket x`. -/
theorem eval_encodeUnaryOn_other {N p k : ℕ} (hk : 1 ≤ k)
    (pref : Fin p ↪ Fin N) (src tag dst : Fin k ↪ Fin N)
    (h_pt : ∀ i r, pref i ≠ tag r) (h_pd : ∀ i r, pref i ≠ dst r)
    (h_st : ∀ r1 r2, src r1 ≠ tag r2) (h_sd : ∀ r1 r2, src r1 ≠ dst r2)
    (h_td : ∀ r1 r2, tag r1 ≠ dst r2) (j : ℕ)
    (x : Fin N → Bool)
    (hne : ¬∀ idx : Fin p, x (pref idx) = natToBitString p j idx)
    (htag : ∀ r : Fin k, x (tag r) = false)
    (hdst : ∀ r : Fin k, x (dst r) = false) :
    Circuit.eval (encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j) (ket x) =
      ket x := by
  set tagTail := ((List.finRange k).tail).map tag
  set onePos := ((List.finRange p).filter fun idx => natToBitString p j idx).map pref
  have ht2_cl := actsClassically_fanoutCircuit (tag ⟨0, hk⟩) tagTail (nodup_t2_wires hk tag)
  have ht2_inv : Function.Involutive
      (fun (y : Fin N → Bool) w => if w ∈ tagTail then y w ^^ y (tag ⟨0, hk⟩) else y w) :=
    fun y => by
      funext w
      have h0_not : tag ⟨0, hk⟩ ∉ tagTail := (List.nodup_cons.mp (nodup_t2_wires hk tag)).1
      by_cases hw : w ∈ tagTail <;> simp [hw, h0_not]
  have ht5b_cl := actsClassically_dagger_of_involutive ht2_cl ht2_inv
  have ht3_cl := actsClassically_fanoutCircuit (tag ⟨0, hk⟩) onePos
    (nodup_t3_wires hk pref tag h_pt j)
  have ht4_cl := eval_t4_ccx src tag dst h_st h_sd h_td
  have ht5a_cl := eval_t5a_cnot src dst h_sd
  have ht6_cl := actsClassically_parallelCnotCircuit ((List.finRange k).map dst) (tag ⟨0, hk⟩)
    (nodup_t6_wires hk tag dst h_td)
  dsimp only [encodeUnaryOn]
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_append]
  rw [eval_encodeUnaryOn_t1 hk pref tag dst h_pt h_pd h_td j x (hdst ⟨0, hk⟩)]
  have hdec : decide (∀ idx : Fin p, x (pref idx) = natToBitString p j idx) = false :=
    decide_eq_false hne
  have hup_id : Function.update x (tag ⟨0, hk⟩) (x (tag ⟨0, hk⟩) ^^ false) = x := by
    funext w; by_cases hw : w = tag ⟨0, hk⟩
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  rw [hdec, hup_id]
  have hf2 : (fun w => if w ∈ tagTail then x w ^^ x (tag ⟨0, hk⟩) else x w) = x := by
    funext w; simp [htag]
  have hf3 : (fun w => if w ∈ onePos then x w ^^ x (tag ⟨0, hk⟩) else x w) = x := by
    funext w; simp [htag]
  have hf4 : (fun w => if h : ∃ r : Fin k, dst r = w then
      x w ^^ (x (src (Classical.choose h)) && x (tag (Classical.choose h))) else x w) = x := by
    funext w; split_ifs with h
    · simp [htag]
    · rfl
  have hf5a : (fun w => if h : ∃ r : Fin k, src r = w then
      x w ^^ x (dst (Classical.choose h)) else x w) = x := by
    funext w; split_ifs with h
    · simp [hdst]
    · rfl
  rw [actsClassically_apply ht2_cl, hf2, actsClassically_apply ht3_cl, hf3,
    actsClassically_apply ht4_cl, hf4, actsClassically_apply ht5a_cl, hf5a,
    actsClassically_apply ht5b_cl, hf2, actsClassically_apply ht6_cl,
    listXor_map_false dst x hdst, hup_id]

/-- **Lemma 6** (`lemma:encodeunary`, `main.tex:393-402`): in the `j`-th iteration (`k = 2^{ℓ_k}`,
`ℓ_k ≤ ℓ_n`, `j < 2^{ℓ_n - ℓ_k}`), there exists an elementary quantum circuit `C` on
`(ℓ_n + 2 k) + k` qubits (using `k` additional tag ancillas) of size `O(ℓ_n - ℓ_k + k)` and depth
`O(log(ℓ_n - ℓ_k) + log k)` mapping `|j⟩_{ℓ_n-ℓ_k}|0⟩_{ℓ_k}|e_i⟩_k|0⟩_k|0⟩_k ↦
|0⟩_{ℓ_n}|0⟩_k|e_i⟩_k|0⟩_k` for all `0 ≤ i < k`, while fixing all basis states with prefix
`j' ≠ j`. -/
theorem encodeUnary_exists (ℓ_n ℓ_k j : ℕ) (hℓ : ℓ_k ≤ ℓ_n) (hj : j < 2 ^ (ℓ_n - ℓ_k)) :
    let k := 2 ^ ℓ_k
    let p := ℓ_n - ℓ_k
    ∃ C : Circuit (ℓ_n + 2 * k + k),
      IsElementary C ∧
      circuitSize C ≤ 5004 * p + 97 * k + 2430 ∧
      circuitDepth C ≤ 5402 * Nat.clog 2 (p + 1) + 6 * ℓ_k + 2895 ∧
      (∀ i : Fin k,
        Circuit.eval C (ket (fun q : Fin (ℓ_n + 2 * k + k) =>
            if h1 : q.val < p then natToBitString p j ⟨q.val, h1⟩
            else if ℓ_n ≤ q.val ∧ q.val < ℓ_n + k then decide (q.val - ℓ_n = i.val)
            else false)) =
          ket (fun q : Fin (ℓ_n + 2 * k + k) =>
            if ℓ_n + k ≤ q.val ∧ q.val < ℓ_n + 2 * k then decide (q.val - (ℓ_n + k) = i.val)
            else false)) ∧
      (∀ (j' : ℕ) (_ : j' < 2 ^ p) (_ : j' ≠ j) (y : Fin ℓ_k → Bool) (u : Fin k → Bool),
        let x : Fin (ℓ_n + 2 * k + k) → Bool := fun q =>
          if h1 : q.val < p then natToBitString p j' ⟨q.val, h1⟩
          else if h2 : q.val < ℓ_n then y ⟨q.val - p, by omega⟩
          else if h3 : q.val < ℓ_n + k then u ⟨q.val - ℓ_n, by omega⟩
          else false
        Circuit.eval C (ket x) = ket x) := by
  intro k p
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  let N := ℓ_n + 2 * k + k
  let pref : Fin p ↪ Fin N := blockEmb 0 (by omega)
  let src : Fin k ↪ Fin N := blockEmb ℓ_n (by omega)
  let dst : Fin k ↪ Fin N := blockEmb (ℓ_n + k) (by omega)
  let tag : Fin k ↪ Fin N := blockEmb (ℓ_n + 2 * k) (by omega)
  have h_ps : ∀ i r, pref i ≠ src r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have h_pt : ∀ i r, pref i ≠ tag r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have h_pd : ∀ i r, pref i ≠ dst r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have h_st : ∀ r1 r2, src r1 ≠ tag r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have h_sd : ∀ r1 r2, src r1 ≠ dst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have h_td : ∀ r1 r2, tag r1 ≠ dst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_eu, blockEmb_val_eu] at this; omega
  have hprops := encodeUnaryOn_props hk pref src tag dst h_pt h_pd h_st h_sd h_td j
  have hclog_k : Nat.clog 2 k = ℓ_k := Nat.clog_pow 2 ℓ_k (by omega)
  refine ⟨encodeUnaryOn hk pref src tag dst h_pt h_pd h_st h_sd h_td j,
    hprops.1, hprops.2.2.1, by rw [← hclog_k]; exact hprops.2.2.2, ?_, ?_⟩
  · intro i
    rw [eval_encodeUnaryOn_match hk pref src tag dst h_ps h_pt h_pd h_st h_sd h_td j _ i]
    · congr 1; funext q
      by_cases hqP : q.val < p
      · have hex : ∃ idx : Fin p, pref idx = q :=
          ⟨⟨q.val, hqP⟩, Fin.ext (by rw [blockEmb_val_eu]; simp)⟩
        have hnotD : ¬(ℓ_n + k ≤ q.val ∧ q.val < ℓ_n + 2 * k) := by omega
        simp [hex, hnotD]
      · have hnoP : ¬∃ idx : Fin p, pref idx = q := fun ⟨idx, hi⟩ => by
          have := congrArg Fin.val hi; rw [blockEmb_val_eu] at this; omega
        simp only [hnoP, ↓reduceIte]
        by_cases hqS : ℓ_n ≤ q.val ∧ q.val < ℓ_n + k
        · have hex : ∃ r : Fin k, src r = q :=
            ⟨⟨q.val - ℓ_n, by omega⟩, Fin.ext (by rw [blockEmb_val_eu]; dsimp; omega)⟩
          have hnotD : ¬(ℓ_n + k ≤ q.val ∧ q.val < ℓ_n + 2 * k) := by omega
          simp [hex, hnotD]
        · have hnoS : ¬∃ r : Fin k, src r = q := fun ⟨r, hr⟩ => by
            have := congrArg Fin.val hr; rw [blockEmb_val_eu] at this; exact hqS ⟨by omega,
              by omega⟩
          simp only [hnoS, ↓reduceIte]
          by_cases hqD : ℓ_n + k ≤ q.val ∧ q.val < ℓ_n + 2 * k
          · have hex : ∃ r : Fin k, dst r = q :=
              ⟨⟨q.val - (ℓ_n + k), by omega⟩, Fin.ext (by rw [blockEmb_val_eu]; dsimp; omega)⟩
            have hch : Classical.choose hex = ⟨q.val - (ℓ_n + k), by omega⟩ := Fin.ext (by
              have := congrArg Fin.val (Classical.choose_spec hex)
              rw [blockEmb_val_eu] at this; dsimp at this ⊢; omega)
            simp only [hex, ↓reduceDIte, hch, hqD, and_self, ↓reduceIte]
            simp [Fin.ext_iff]
          · have hnoD : ¬∃ r : Fin k, dst r = q := fun ⟨r, hr⟩ => by
              have := congrArg Fin.val hr; rw [blockEmb_val_eu] at this
              exact hqD ⟨by omega, by omega⟩
            simp [hnoD, hqD, hqP, hqS]
    · intro idx
      have hlt : (pref idx).val < p := by rw [blockEmb_val_eu]; simp [idx.isLt]
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨(pref idx).val, hlt⟩ : Fin p) = idx :=
        Fin.ext (by rw [blockEmb_val_eu]; simp)
      rw [hidx]
    · intro r
      have hge : ¬(src r).val < p := by rw [blockEmb_val_eu]; omega
      have hS : ℓ_n ≤ (src r).val ∧ (src r).val < ℓ_n + k := by
        rw [blockEmb_val_eu]; omega
      simp only [hge, ↓reduceDIte, hS, and_self]
      rw [blockEmb_val_eu, Nat.add_sub_cancel]; simp [Fin.ext_iff]
    · intro r
      have hge : ¬(tag r).val < p := by rw [blockEmb_val_eu]; omega
      have hnoS : ¬(ℓ_n ≤ (tag r).val ∧ (tag r).val < ℓ_n + k) := by rw [blockEmb_val_eu]; omega
      simp [hge, hnoS]
    · intro r
      have hge : ¬(dst r).val < p := by rw [blockEmb_val_eu]; omega
      have hnoS : ¬(ℓ_n ≤ (dst r).val ∧ (dst r).val < ℓ_n + k) := by rw [blockEmb_val_eu]; omega
      simp [hge, hnoS]
  · intro j' hj' hne y u x
    refine eval_encodeUnaryOn_other hk pref src tag dst h_pt h_pd h_st h_sd h_td j x ?_ ?_ ?_
    · intro hmatch
      have heq_bs : natToBitString p j' = natToBitString p j := by
        funext idx
        have hm := hmatch idx
        have hlt : (pref idx).val < p := by rw [blockEmb_val_eu]; simp [idx.isLt]
        dsimp only [x] at hm
        simp only [hlt, ↓reduceDIte] at hm
        have hidx : (⟨(pref idx).val, hlt⟩ : Fin p) = idx :=
          Fin.ext (by rw [blockEmb_val_eu]; simp)
        rwa [hidx] at hm
      have hval : j' = j := by
        rw [← bitStringToNat_natToBitString hj', heq_bs, bitStringToNat_natToBitString hj]
      exact hne hval
    · intro r
      have h1 : ¬(tag r).val < p := by rw [blockEmb_val_eu]; omega
      have h2 : ¬(tag r).val < ℓ_n := by rw [blockEmb_val_eu]; omega
      have h3 : ¬(tag r).val < ℓ_n + k := by rw [blockEmb_val_eu]; omega
      simp [x, h1, h2, h3]
    · intro r
      have h1 : ¬(dst r).val < p := by rw [blockEmb_val_eu]; omega
      have h2 : ¬(dst r).val < ℓ_n := by rw [blockEmb_val_eu]; omega
      have h3 : ¬(dst r).val < ℓ_n + k := by rw [blockEmb_val_eu]; omega
      simp [x, h1, h2, h3]

end Papers.arxiv_2506_16964
