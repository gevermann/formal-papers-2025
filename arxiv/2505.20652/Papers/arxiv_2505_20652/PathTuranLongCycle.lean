module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2505_20652.PathTuranArith
public import Papers.arxiv_2505_20652.PathTuranBase
public import Papers.arxiv_2505_20652.PathTuranCycles

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Longest-Cycle Path-Endpoint Disjointness and Residual-Core Turán Bounds

This module proves under standard Lean axioms the longest-cycle path-endpoint neighborhood
disjointness bound and the corresponding twice-edge upper bound
`2 * G.edgeFinset.card ≤ pathTuranTwice k n` when `G` admits a cycle of length at least
`k - (n % (k - 1))`.

## Main declarations

- `Papers.arxiv_2505_20652.two_mul_edgeFinset_le_of_longest_cycle_ge`: twice-edge Turán bound for
  connected `P_k`-free graphs with minimum degree at least `n % (k - 1)` and longest cycle length
  at least `k - n % (k - 1)`.

## Source correspondence

Internal graph-theoretic helpers supporting
`Papers.arxiv_2505_20652.two_mul_extremalNumber_pathGraph` for Section 2.1,
`\label{Kopylov 1977}` (lines 265–268) of `main.tex`
(`arXiv:2505.20652v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_20652

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]; omega

private lemma walk_getVert_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length = 0) (r : ℕ) : w.getVert r = u := by
  cases w with
  | nil => simp
  | cons _ _ => simp at hw

private lemma walk_mem_support_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length = 0) {z : V} (hz : z ∈ w.support) : z = u := by
  cases w with
  | nil => simpa using hz
  | cons _ _ => simp at hw

private lemma getVert_take_of_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n r : ℕ) (hr : r ≤ n) :
    (p.take n).getVert r = p.getVert r := by
  induction p generalizing n r with
  | nil => exact walk_getVert_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) r
  | cons hadj p ih =>
    cases n with
    | zero =>
      obtain rfl : r = 0 := by omega
      exact SimpleGraph.Walk.getVert_zero _
    | succ n =>
      cases r with
      | zero => exact SimpleGraph.Walk.getVert_zero _
      | succ r =>
        simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.getVert_cons_succ]
        exact ih n r (by omega)

private lemma getVert_drop_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n r : ℕ) :
    (p.drop n).getVert r = p.getVert (n + r) := by
  induction p generalizing n r with
  | nil => exact walk_getVert_of_length_zero _ (by rw [SimpleGraph.Walk.drop_length]; simp) r
  | cons hadj p ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [SimpleGraph.Walk.drop, Nat.succ_add, SimpleGraph.Walk.getVert_cons_succ]
      exact ih n r

private lemma support_take_subset_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n : ℕ) {z : V} (hz : z ∈ (p.take n).support) :
    z ∈ p.support := by
  induction p generalizing n with
  | nil =>
    have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) hz
    subst hzu; simp
  | cons hadj p ih =>
    cases n with
    | zero =>
      have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) hz
      subst hzu; simp
    | succ n =>
      simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr (ih n hz')

private lemma support_drop_subset_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n : ℕ) {z : V} (hz : z ∈ (p.drop n).support) :
    z ∈ p.support := by
  induction p generalizing n with
  | nil =>
    have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.drop_length]; simp) hz
    subst hzu; simp
  | cons hadj p ih =>
    cases n with
    | zero => simpa using hz
    | succ n =>
      simp only [SimpleGraph.Walk.drop] at hz
      exact List.mem_cons_of_mem _ (ih n hz)

private lemma getVert_idxOf_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {w : V} (hw : w ∈ p.support) :
    p.getVert (p.support.idxOf w) = w := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw; simp
  | @cons a b c hadj p ih =>
    rw [SimpleGraph.Walk.support_cons] at hw ⊢
    by_cases hwa : w = a
    · subst hwa; simp
    · have hw' : w ∈ p.support := (List.mem_cons.mp hw).resolve_left hwa
      rw [List.idxOf_cons_ne _ (Ne.symm hwa), SimpleGraph.Walk.getVert_cons_succ]
      exact ih hw'

private lemma longest_isCycle_path_endpoint_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    {v₀ w z : Fin n} (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hmax : ∀ (a : Fin n) (c' : G.Walk a a), c'.IsCycle → c'.length ≤ c.length)
    (q : G.Walk w z) (hq : q.IsPath) (hq_len : 1 ≤ q.length)
    (hq_disj : ∀ u ∈ q.support, u ∉ c.support.toFinset) :
    2 * (c.support.toFinset.filter (G.Adj w)).card +
        (c.support.toFinset.filter (G.Adj z)).card ≤ c.length ∧
      (1 ≤ (c.support.toFinset.filter (G.Adj w)).card → 2 ≤ q.length → 5 ≤ c.length →
        ∀ b ∈ c.support.toFinset.filter (G.Adj z),
          2 * (c.support.toFinset.filter (G.Adj w)).card + 3 ≤ c.length) := by
  classical
  let L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  have hL_pos : 0 < L := by omega
  let cVert : ℕ → Fin n := fun r ↦ c.getVert (r % L)
  have hcVert_mem : ∀ r : ℕ, cVert r ∈ c.support.toFinset := fun r ↦
    List.mem_toFinset.mpr (c.getVert_mem_support (r % L))
  have hcVert_adj : ∀ r : ℕ, G.Adj (cVert r) (cVert (r + 1)) := by
    intro r
    dsimp only [cVert]
    have hq_lt : r % L < L := Nat.mod_lt r hL_pos
    have hadj := c.adj_getVert_succ (by omega : r % L < c.length)
    by_cases hlast : r % L + 1 = L
    · have hmod0 : (r + 1) % L = 0 := by
        have h1 : (r + 1) % L = (r % L + 1 % L) % L := Nat.add_mod r 1 L
        rw [h1, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
      rw [hmod0, SimpleGraph.Walk.getVert_zero]
      rw [hlast, show L = c.length from rfl, c.getVert_length] at hadj
      exact hadj
    · have hmod1 : (r + 1) % L = r % L + 1 := by
        have h1 : (r + 1) % L = (r % L + 1 % L) % L := Nat.add_mod r 1 L
        rw [h1, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega)]
      rw [hmod1]
      exact hadj
  have hcVert_inj : ∀ i j : ℕ, i < L → j < L → cVert i = cVert j → i = j := by
    intro i j hi hj heq
    have hp₀ : (c.take (L - 1)).IsPath := by
      have h1 := (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
      simpa [SimpleGraph.Walk.dropLast, L] using h1
    have hi_eq : (c.take (L - 1)).getVert i = cVert i := by
      rw [getVert_take_of_le c (L - 1) i (by omega)]
      simp [cVert, Nat.mod_eq_of_lt hi]
    have hj_eq : (c.take (L - 1)).getVert j = cVert j := by
      rw [getVert_take_of_le c (L - 1) j (by omega)]
      simp [cVert, Nat.mod_eq_of_lt hj]
    have hlen_t : (c.take (L - 1)).length = L - 1 := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]
    exact hp₀.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
      (hi_eq.trans (heq.trans hj_eq.symm))
  have hcVert_surj : ∀ u ∈ c.support.toFinset, ∃ i : ℕ, i < L ∧ cVert i = u := by
    intro u hu
    obtain ⟨r, hr_eq, _⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hu)
    by_cases hr_lt : r < L
    · exact ⟨r, hr_lt, by simp [cVert, Nat.mod_eq_of_lt hr_lt, hr_eq]⟩
    · have hrL : r = L := by omega
      subst hrL
      refine ⟨0, hL_pos, ?_⟩
      dsimp only [cVert]
      rw [Nat.zero_mod, SimpleGraph.Walk.getVert_zero, ← c.getVert_length, hr_eq]
  have hex_cSeg : ∀ (a d : ℕ), d < L →
      ∃ p : G.Walk (cVert a) (cVert (a + d)),
        p.IsPath ∧ p.length = d ∧ ∀ s ∈ p.support, ∃ m ≤ d, s = cVert (a + m) := by
    intro a d
    induction d with
    | zero =>
      intro _
      refine ⟨.nil, .nil, rfl, fun s hs ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hs
      exact ⟨0, le_rfl, hs⟩
    | succ d ih =>
      intro hdL
      obtain ⟨p, hp, hplen, hpsupp⟩ := ih (by omega)
      have hadj_end : G.Adj (cVert (a + d)) (cVert (a + (d + 1))) := by
        rw [show a + (d + 1) = (a + d) + 1 by omega]
        exact hcVert_adj (a + d)
      have hnot_mem : cVert (a + (d + 1)) ∉ p.support := by
        intro hmem
        obtain ⟨m, hm_le, hm_eq⟩ := hpsupp _ hmem
        have hmod : (a + (d + 1)) % L = (a + m) % L := by
          apply hcVert_inj ((a + (d + 1)) % L) ((a + m) % L)
            (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos)
          dsimp only [cVert] at hm_eq ⊢
          rw [Nat.mod_mod, Nat.mod_mod]
          exact hm_eq
        have hsub_eq : (a + (d + 1) - (a + m)) % L = 0 := by
          have hmeq : a + m ≡ a + (d + 1) [MOD L] := hmod.symm
          rw [Nat.modEq_iff_dvd' (by omega)] at hmeq
          exact Nat.mod_eq_zero_of_dvd hmeq
        have hdiff : a + (d + 1) - (a + m) = d + 1 - m := by omega
        rw [hdiff, Nat.mod_eq_of_lt (by omega)] at hsub_eq
        omega
      refine ⟨p.append (.cons hadj_end .nil), ?_, by simp [hplen], fun s hs ↦ ?_⟩
      · exact (SimpleGraph.Walk.isPath_append p (.cons hadj_end .nil)).mpr
          ⟨hp, .nil, fun u hu₁ hu₂ ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.mem_singleton] at hu₂
            subst hu₂
            exact hnot_mem hu₁⟩
      · rcases (SimpleGraph.Walk.mem_support_append_iff p (.cons hadj_end .nil)).mp hs with
          hs1 | hs2
        · obtain ⟨m, hm_le, hm_eq⟩ := hpsupp s hs1
          exact ⟨m, by omega, hm_eq⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hs2
          rcases hs2 with rfl | rfl
          · exact ⟨d, by omega, rfl⟩
          · exact ⟨d + 1, le_rfl, rfl⟩
  have hL3_L : 3 ≤ L := hL3
  let idxOf : Fin n → ℕ := fun u ↦
    if hu : u ∈ c.support.toFinset then Classical.choose (hcVert_surj u hu) else 0
  have hidx_spec : ∀ u ∈ c.support.toFinset, idxOf u < L ∧ cVert (idxOf u) = u := by
    intro u hu
    simp only [idxOf, hu, ↓reduceDIte]
    exact Classical.choose_spec (hcVert_surj u hu)
  have hidx_inj : Set.InjOn idxOf (c.support.toFinset : Set (Fin n)) := by
    intro u hu v hv heq
    rw [← (hidx_spec u hu).2, ← (hidx_spec v hv).2, heq]
  let N_w := c.support.toFinset.filter (G.Adj w)
  let N_z := c.support.toFinset.filter (G.Adj z)
  let I_w : Finset ℕ := N_w.image idxOf
  let I_w1 : Finset ℕ := N_w.image (fun u ↦ (idxOf u + 1) % L)
  have hIw_card : I_w.card = N_w.card :=
    Finset.card_image_of_injOn (hidx_inj.mono (Finset.filter_subset _ _))
  have hIw1_card : I_w1.card = N_w.card := by
    refine Finset.card_image_of_injOn fun u hu v hv heq ↦ ?_
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hv_mem := (Finset.mem_filter.mp hv).1
    obtain ⟨hiu, hcu⟩ := hidx_spec u hu_mem
    obtain ⟨hiv, hcv⟩ := hidx_spec v hv_mem
    have hidx_eq : idxOf u = idxOf v := by
      by_cases hiu1 : idxOf u + 1 = L
      · have h0 : (idxOf u + 1) % L = 0 := by rw [hiu1, Nat.mod_self]
        rw [h0] at heq
        by_cases hiv1 : idxOf v + 1 = L
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq
        by_cases hiv1 : idxOf v + 1 = L
        · rw [hiv1, Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    rw [← hcu, ← hcv, hidx_eq]
  have hclose_contra : ∀ {w' z' : Fin n} (q' : G.Walk w' z'),
      q'.IsPath → 1 ≤ q'.length → (∀ u ∈ q'.support, u ∉ c.support.toFinset) →
      ∀ (a b : Fin n) (d : ℕ),
      a ∈ c.support.toFinset → b ∈ c.support.toFinset →
      G.Adj w' a → G.Adj z' b → d + 1 < L →
      cVert (idxOf b + 1 + d) = a → L + 1 ≤ q'.length + 3 + d → False := by
    intro w' z' q' hq' _ hq'_disj a b d ha_mem hb_mem hadj_wa hadj_zb hdL hend hlen_big
    obtain ⟨hib, hcb⟩ := hidx_spec b hb_mem
    obtain ⟨p_seg, hp_seg, hp_seg_len, hp_seg_supp⟩ := hex_cSeg (idxOf b + 1) d (by omega)
    have hadj_end_w : G.Adj (cVert (idxOf b + 1 + d)) w' := by
      rw [hend]; exact hadj_wa.symm
    have hadj_b_succ : G.Adj b (cVert (idxOf b + 1)) := by
      have h1 := hcVert_adj (idxOf b)
      rwa [(hidx_spec b hb_mem).2] at h1
    let p₂ : G.Walk (cVert (idxOf b + 1)) w' := p_seg.append (.cons hadj_end_w .nil)
    have hp₂ : p₂.IsPath :=
      (SimpleGraph.Walk.isPath_append p_seg (.cons hadj_end_w .nil)).mpr
        ⟨hp_seg, .nil, fun s hs1 hs2 ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at hs2
          rw [hs2] at hs1
          obtain ⟨m, _, hms⟩ := hp_seg_supp w' hs1
          exact hq'_disj w' q'.start_mem_support (hms ▸ hcVert_mem _)⟩
    have hb_not_p2 : b ∉ p₂.support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rintro (hb1 | hb2)
      · obtain ⟨m, hm_le, hms⟩ := hp_seg_supp b hb1
        have hms' : cVert (idxOf b + 1 + m) = cVert (idxOf b) := hms.symm.trans hcb.symm
        have hmod : (idxOf b + 1 + m) % L = idxOf b := by
          apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hib
          dsimp only [cVert] at hms' ⊢; rw [Nat.mod_mod]; exact hms'
        by_cases hwrap : idxOf b + 1 + m < L
        · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
        · have hsubL : idxOf b + 1 + m - L < L := by omega
          have hmod' : (idxOf b + 1 + m) % L = idxOf b + 1 + m - L := by
            have h1 : idxOf b + 1 + m = (idxOf b + 1 + m - L) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hsubL]
          rw [hmod'] at hmod; omega
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hb2
        rcases hb2 with hbc | hbw
        · have hbc' : cVert (idxOf b + 1 + d) = cVert (idxOf b) := hbc.symm.trans hcb.symm
          have hmod : (idxOf b + 1 + d) % L = idxOf b := by
            apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hib
            dsimp only [cVert] at hbc' ⊢; rw [Nat.mod_mod]; exact hbc'
          by_cases hibd : idxOf b + 1 + d < L
          · rw [Nat.mod_eq_of_lt hibd] at hmod; omega
          · have hsubL : idxOf b + 1 + d - L < L := by omega
            have hmod' : (idxOf b + 1 + d) % L = idxOf b + 1 + d - L := by
              have h1 : idxOf b + 1 + d = (idxOf b + 1 + d - L) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hsubL]
            rw [hmod'] at hmod; omega
        · exact hq'_disj w' q'.start_mem_support (hbw ▸ hb_mem)
    have he_ne : s(b, z') ≠ s(b, cVert (idxOf b + 1)) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hzc⟩ | ⟨_, hzb⟩
      · exact hq'_disj z' q'.end_mem_support (hzc.symm ▸ hcVert_mem _)
      · exact hq'_disj z' q'.end_mem_support (hzb.symm ▸ hb_mem)
    have hp2q : (p₂.append q').IsPath :=
      (SimpleGraph.Walk.isPath_append p₂ q').mpr
        ⟨hp₂, hq'.tail, fun s hs1 hs2 ↦ by
          rcases (SimpleGraph.Walk.mem_support_append_iff p_seg (.cons hadj_end_w .nil)).mp hs1 with
            hs1a | hs1b
          · obtain ⟨m, _, hms⟩ := hp_seg_supp s hs1a
            exact hq'_disj s (List.mem_of_mem_tail hs2) (hms ▸ hcVert_mem _)
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hs1b
            rcases hs1b with hse1 | hse2
            · rw [hse1] at hs2
              exact hq'_disj _ (List.mem_of_mem_tail hs2) (hcVert_mem _)
            · exact hq'.start_notMem_tail_support (hse2 ▸ hs2)⟩
    have hb_not_p2q : b ∉ (p₂.append q').support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rintro (hb1 | hb2)
      · exact hb_not_p2 hb1
      · exact hq'_disj b hb2 hb_mem
    let P_cycle : G.Walk b z' := .cons hadj_b_succ (p₂.append q')
    have hP_cycle : P_cycle.IsPath := hp2q.cons hb_not_p2q
    let c' : G.Walk b b := .cons hadj_zb.symm P_cycle.reverse
    have hc' : c'.IsCycle := by
      refine (SimpleGraph.Walk.cons_isCycle_iff P_cycle.reverse hadj_zb.symm).mpr
        ⟨hP_cycle.reverse, fun hedge ↦ ?_⟩
      simp only [P_cycle, SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_cons,
        List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hedge
      rcases hedge with h1 | h2
      · exact hb_not_p2q (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h1)
      · exact he_ne h2
    have hle := hmax b c' hc'
    simp only [c', P_cycle, p₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_nil, hp_seg_len] at hle
    omega
  have hdisj_w : Disjoint I_w I_w1 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨b, hbN, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨a, haN, heq⟩ := Finset.mem_image.mp hr2
    obtain ⟨hb_mem, hadj_wb⟩ := Finset.mem_filter.mp hbN
    obtain ⟨ha_mem, hadj_wa⟩ := Finset.mem_filter.mp haN
    obtain ⟨hia, hca⟩ := hidx_spec a ha_mem
    obtain ⟨hib, hcb⟩ := hidx_spec b hb_mem
    have hca' : c.getVert (idxOf a) = a := by
      dsimp only [cVert] at hca; rwa [Nat.mod_eq_of_lt hia] at hca
    have hend : cVert (idxOf b + 1 + (L - 2)) = a := by
      have hmod1 : (idxOf b + 1 + (L - 2)) % L = idxOf a := by
        calc (idxOf b + 1 + (L - 2)) % L
            = ((idxOf b % L) + (1 + (L - 2)) % L) % L := by
                rw [add_assoc (idxOf b), Nat.add_mod]
          _ = ((idxOf a + 1) % L + (1 + (L - 2)) % L) % L := by
                rw [Nat.mod_eq_of_lt hib, ← heq]
          _ = (idxOf a + 1 + 1 + (L - 2)) % L := by
                rw [← Nat.add_mod, ← add_assoc]
          _ = (idxOf a + L) % L := by
                rw [show idxOf a + 1 + 1 + (L - 2) = idxOf a + L by omega]
          _ = idxOf a := by
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hia]
      dsimp only [cVert]; rw [hmod1]; exact hca'
    obtain ⟨p_seg, hp_seg, hp_seg_len, hp_seg_supp⟩ := hex_cSeg (idxOf b + 1) (L - 2) (by omega)
    have hadj_end_w : G.Adj (cVert (idxOf b + 1 + (L - 2))) w := by
      rw [hend]; exact hadj_wa.symm
    have hadj_b_succ : G.Adj b (cVert (idxOf b + 1)) := by
      have h1 := hcVert_adj (idxOf b)
      rwa [(hidx_spec b hb_mem).2] at h1
    let p₂ : G.Walk (cVert (idxOf b + 1)) w := p_seg.append (.cons hadj_end_w .nil)
    have hp₂ : p₂.IsPath :=
      (SimpleGraph.Walk.isPath_append p_seg (.cons hadj_end_w .nil)).mpr
        ⟨hp_seg, .nil, fun s hs1 hs2 ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at hs2
          rw [hs2] at hs1
          obtain ⟨m, _, hms⟩ := hp_seg_supp w hs1
          exact hq_disj w q.start_mem_support (hms ▸ hcVert_mem _)⟩
    have hb_not_p2 : b ∉ p₂.support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rintro (hb1 | hb2)
      · obtain ⟨m, hm_le, hms⟩ := hp_seg_supp b hb1
        have hms' : cVert (idxOf b + 1 + m) = cVert (idxOf b) := hms.symm.trans hcb.symm
        have hmod : (idxOf b + 1 + m) % L = idxOf b := by
          apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hib
          dsimp only [cVert] at hms' ⊢; rw [Nat.mod_mod]; exact hms'
        by_cases hwrap : idxOf b + 1 + m < L
        · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
        · have hsubL : idxOf b + 1 + m - L < L := by omega
          have hmod' : (idxOf b + 1 + m) % L = idxOf b + 1 + m - L := by
            have h1 : idxOf b + 1 + m = (idxOf b + 1 + m - L) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hsubL]
          rw [hmod'] at hmod; omega
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hb2
        rcases hb2 with hbc | hbw
        · have hbc' : cVert (idxOf b + 1 + (L - 2)) = cVert (idxOf b) := hbc.symm.trans hcb.symm
          have hmod : (idxOf b + 1 + (L - 2)) % L = idxOf b := by
            apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hib
            dsimp only [cVert] at hbc' ⊢; rw [Nat.mod_mod]; exact hbc'
          by_cases hibd : idxOf b + 1 + (L - 2) < L
          · rw [Nat.mod_eq_of_lt hibd] at hmod; omega
          · have hsubL : idxOf b + 1 + (L - 2) - L < L := by omega
            have hmod' : (idxOf b + 1 + (L - 2)) % L = idxOf b + 1 + (L - 2) - L := by
              have h1 : idxOf b + 1 + (L - 2) = (idxOf b + 1 + (L - 2) - L) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hsubL]
            rw [hmod'] at hmod; omega
        · exact hq_disj w q.start_mem_support (hbw ▸ hb_mem)
    have he_ne : s(w, b) ≠ s(b, cVert (idxOf b + 1)) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hwb, _⟩ | ⟨hwc, _⟩
      · exact hq_disj w q.start_mem_support (hwb.symm ▸ hb_mem)
      · exact hq_disj w q.start_mem_support (hwc.symm ▸ hcVert_mem _)
    let P_cycle : G.Walk b w := .cons hadj_b_succ p₂
    have hP_cycle : P_cycle.IsPath := hp₂.cons hb_not_p2
    let c' : G.Walk w w := .cons hadj_wb P_cycle
    have hc' : c'.IsCycle := by
      refine (SimpleGraph.Walk.cons_isCycle_iff P_cycle hadj_wb).mpr ⟨hP_cycle, fun hedge ↦ ?_⟩
      simp only [P_cycle, SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge
      rcases hedge with h1 | h2
      · exact he_ne h1
      · exact hb_not_p2 (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h2)
    have hle := hmax w c' hc'
    simp only [c', P_cycle, p₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_nil, hp_seg_len] at hle
    omega
  have hpred_disj : ∀ (b : Fin n) (t : ℕ), b ∈ c.support.toFinset → G.Adj z b →
      t < q.length → t + 3 ≤ L →
      (idxOf b + L - 1 - t) % L ∉ I_w ∧ (idxOf b + L - 1 - t) % L ∉ I_w1 := by
    intro b t hb_mem hadj_zb ht_lt ht3_le
    obtain ⟨hib, hcb⟩ := hidx_spec b hb_mem
    have hL3' : 3 ≤ c.length := hL3
    dsimp only [L] at hib ht3_le ⊢
    constructor
    · intro hmem
      obtain ⟨a, haN, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨ha_mem, hadj_wa⟩ := Finset.mem_filter.mp haN
      obtain ⟨hia, hca⟩ := hidx_spec a ha_mem
      dsimp only [L] at hia heq
      have hca' : c.getVert (idxOf a) = a := by
        dsimp only [cVert, L] at hca; rwa [Nat.mod_eq_of_lt hia] at hca
      have hmod : (idxOf b + 1 + (c.length - 2 - t)) % c.length = idxOf a := by
        have h1 : idxOf b + 1 + (c.length - 2 - t) = idxOf b + c.length - 1 - t := by omega
        rw [h1, ← heq]
      have hend : cVert (idxOf b + 1 + (c.length - 2 - t)) = a := by
        dsimp only [cVert, L]; rw [hmod]; exact hca'
      exact hclose_contra q hq hq_len hq_disj a b (c.length - 2 - t) ha_mem hb_mem hadj_wa hadj_zb
        (by dsimp only [L]; omega) hend (by dsimp only [L]; omega)
    · intro hmem
      obtain ⟨a, haN, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨ha_mem, hadj_wa⟩ := Finset.mem_filter.mp haN
      obtain ⟨hia, hca⟩ := hidx_spec a ha_mem
      dsimp only [L] at hia heq
      have hca' : c.getVert (idxOf a) = a := by
        dsimp only [cVert, L] at hca; rwa [Nat.mod_eq_of_lt hia] at hca
      have hmod : (idxOf b + 1 + (c.length - 3 - t)) % c.length = idxOf a := by
        have h1 : idxOf b + 1 + (c.length - 3 - t) + 1 = idxOf b + c.length - 1 - t := by omega
        have hmod_step :
            ((idxOf b + 1 + (c.length - 3 - t)) % c.length + 1) % c.length =
              (idxOf a + 1) % c.length := by
          have h2 : ((idxOf b + 1 + (c.length - 3 - t)) + 1) % c.length =
              ((idxOf b + 1 + (c.length - 3 - t)) % c.length + 1 % c.length) % c.length :=
            Nat.add_mod _ 1 c.length
          rw [Nat.mod_eq_of_lt (by omega : 1 < c.length)] at h2
          rw [← h2, h1, ← heq]
        have hlt_mod := Nat.mod_lt (idxOf b + 1 + (c.length - 3 - t)) (by omega : 0 < c.length)
        have hL_mod :
            ((idxOf b + 1 + (c.length - 3 - t)) % c.length + 1) % c.length =
              if (idxOf b + 1 + (c.length - 3 - t)) % c.length + 1 = c.length then 0
              else (idxOf b + 1 + (c.length - 3 - t)) % c.length + 1 := by
          split_ifs with hlt1
          · rw [hlt1, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have hR_mod :
            (idxOf a + 1) % c.length =
              if idxOf a + 1 = c.length then 0 else idxOf a + 1 := by
          split_ifs with hia1
          · rw [hia1, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hL_mod, hR_mod] at hmod_step
        split_ifs at hmod_step <;> omega
      have hend : cVert (idxOf b + 1 + (c.length - 3 - t)) = a := by
        dsimp only [cVert, L]; rw [hmod]; exact hca'
      exact hclose_contra q hq hq_len hq_disj a b (c.length - 3 - t) ha_mem hb_mem hadj_wa hadj_zb
        (by dsimp only [L]; omega) hend (by dsimp only [L]; omega)
  have hIw_sub : I_w ⊆ Finset.range L := fun r hr ↦ by
    obtain ⟨u, huN, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (hidx_spec u (Finset.mem_filter.mp huN).1).1
  have hIw1_sub : I_w1 ⊆ Finset.range L := fun r hr ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)
  constructor
  · let K_z : Finset ℕ := N_z.image (fun b ↦ (idxOf b + L - 1) % L)
    have hKz_card : K_z.card = N_z.card := by
      refine Finset.card_image_of_injOn fun u hu v hv heq ↦ ?_
      have hu_mem := (Finset.mem_filter.mp hu).1
      have hv_mem := (Finset.mem_filter.mp hv).1
      obtain ⟨hiu, hcu⟩ := hidx_spec u hu_mem
      obtain ⟨hiv, hcv⟩ := hidx_spec v hv_mem
      have hidx_eq : idxOf u = idxOf v := by
        by_cases hiu0 : idxOf u = 0
        · rw [hiu0, zero_add] at heq
          by_cases hiv0 : idxOf v = 0
          · omega
          · have hmod_v : (idxOf v + L - 1) % L = idxOf v - 1 := by
              have h1 : idxOf v + L - 1 = (idxOf v - 1) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt (by omega), hmod_v] at heq; omega
        · have hmod_u : (idxOf u + L - 1) % L = idxOf u - 1 := by
            have h1 : idxOf u + L - 1 = (idxOf u - 1) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_u] at heq
          by_cases hiv0 : idxOf v = 0
          · rw [hiv0, zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · have hmod_v : (idxOf v + L - 1) % L = idxOf v - 1 := by
              have h1 : idxOf v + L - 1 = (idxOf v - 1) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_v] at heq; omega
      rw [← hcu, ← hcv, hidx_eq]
    have hKz_sub : K_z ⊆ Finset.range L := fun r hr ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)
    have hdisj_Kz : Disjoint (I_w ∪ I_w1) K_z := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨b, hbN, rfl⟩ := Finset.mem_image.mp hr2
      obtain ⟨hb_mem, hadj_zb⟩ := Finset.mem_filter.mp hbN
      have hd := hpred_disj b 0 hb_mem hadj_zb hq_len (by omega)
      simp only [Nat.sub_zero] at hd
      rcases Finset.mem_union.mp hr1 with h1 | h2
      · exact hd.1 h1
      · exact hd.2 h2
    have hunion_sub : (I_w ∪ I_w1) ∪ K_z ⊆ Finset.range L :=
      Finset.union_subset (Finset.union_subset hIw_sub hIw1_sub) hKz_sub
    have hcard_le := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_Kz, Finset.card_union_of_disjoint hdisj_w,
      hIw_card, hIw1_card, hKz_card, Finset.card_range] at hcard_le
    dsimp only [L, N_w, N_z] at hcard_le
    omega
  · intro hNw1 hq2 hL5 b hbN
    obtain ⟨hb_mem, hadj_zb⟩ := Finset.mem_filter.mp hbN
    obtain ⟨hib, hcb⟩ := hidx_spec b hb_mem
    have hL4_L : 4 ≤ L := by omega
    let x₀ := (idxOf b + L - 1) % L
    let x₁ := (idxOf b + L - 2) % L
    have hx_ne : x₀ ≠ x₁ := by
      dsimp only [x₀, x₁]
      intro heq
      have hmod_eq : (idxOf b + L - 2 + 1) % L = (idxOf b + L - 2) % L := by
        rw [show idxOf b + L - 2 + 1 = idxOf b + L - 1 by omega]; exact heq
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)] at hmod_eq
      have hlt_m := Nat.mod_lt (idxOf b + L - 2) hL_pos
      by_cases hlast : (idxOf b + L - 2) % L + 1 = L
      · rw [hlast, Nat.mod_self] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    let T_b : Finset ℕ := {x₀, x₁}
    have hTb_card : T_b.card = 2 := Finset.card_pair hx_ne
    have hTb_sub : T_b ⊆ Finset.range L := by
      intro r hr
      simp only [T_b, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)
    have hdisj_Tb : Disjoint (I_w ∪ I_w1) T_b := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [T_b, Finset.mem_insert, Finset.mem_singleton] at hr2
      rcases hr2 with rfl | rfl
      · have hd := hpred_disj b 0 hb_mem hadj_zb (by omega) (by omega)
        simp only [Nat.sub_zero] at hd
        rcases Finset.mem_union.mp hr1 with h1 | h2
        · exact hd.1 h1
        · exact hd.2 h2
      · have hd := hpred_disj b 1 hb_mem hadj_zb (by omega) (by omega)
        rcases Finset.mem_union.mp hr1 with h1 | h2
        · exact hd.1 h1
        · exact hd.2 h2
    have hunion_sub : (I_w ∪ I_w1) ∪ T_b ⊆ Finset.range L :=
      Finset.union_subset (Finset.union_subset hIw_sub hIw1_sub) hTb_sub
    have hcard_le := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_Tb, Finset.card_union_of_disjoint hdisj_w,
      hIw_card, hIw1_card, hTb_card, Finset.card_range] at hcard_le
    by_contra hlt_three; push Not at hlt_three
    have hcard_eq : ((I_w ∪ I_w1) ∪ T_b).card = (Finset.range L).card := by
      rw [Finset.card_union_of_disjoint hdisj_Tb, Finset.card_union_of_disjoint hdisj_w,
        hIw_card, hIw1_card, hTb_card, Finset.card_range]
      dsimp only [L, N_w] at hcard_le hlt_three ⊢
      omega
    have hunion_eq : (I_w ∪ I_w1) ∪ T_b = Finset.range L :=
      Finset.eq_of_subset_of_card_le hunion_sub (by omega)
    have hib_not_Tb : idxOf b ∉ T_b := by
      simp only [T_b, x₀, x₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro heq
      · by_cases hb0 : idxOf b = 0
        · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [show idxOf b + L - 1 = (idxOf b - 1) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · by_cases hb2 : idxOf b < 2
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [show idxOf b + L - 2 = (idxOf b - 2) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hib_in_Iw : idxOf b ∈ I_w := by
      have hmem : idxOf b ∈ (I_w ∪ I_w1) ∪ T_b :=
        hunion_eq ▸ Finset.mem_range.mpr hib
      rcases Finset.mem_union.mp hmem with h12 | hTb
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨u, huN, heq⟩ := Finset.mem_image.mp h2
          have hiu := (hidx_spec u (Finset.mem_filter.mp huN).1).1
          have hxu : idxOf u = x₀ := by
            dsimp only [x₀]
            by_cases hu1 : idxOf u + 1 = L
            · rw [hu1, Nat.mod_self] at heq
              rw [← heq, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at heq
              rw [← heq, show idxOf u + 1 + L - 1 = idxOf u + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hiu]
          exact Finset.disjoint_left.mp hdisj_Tb
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huN, hxu⟩))
            (by simp [T_b])
      · exact (hib_not_Tb hTb).elim
    have hb2_not_Tb : (idxOf b + 2) % L ∉ T_b := by
      simp only [T_b, x₀, x₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro heq
      · have h1 : (idxOf b + 2 + 1) % L = (idxOf b + L - 1 + 1) % L := by
          rw [Nat.add_mod (idxOf b + 2), heq, ← Nat.add_mod]
        rw [show idxOf b + L - 1 + 1 = idxOf b + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hib] at h1
        by_cases hb3 : idxOf b + 3 < L
        · rw [show idxOf b + 2 + 1 = idxOf b + 3 by omega, Nat.mod_eq_of_lt hb3] at h1; omega
        · rw [show idxOf b + 2 + 1 = (idxOf b + 3 - L) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have h1 : (idxOf b + 2 + 2) % L = (idxOf b + L - 2 + 2) % L := by
          rw [Nat.add_mod (idxOf b + 2) 2 L, heq, ← Nat.add_mod (idxOf b + L - 2) 2 L]
        rw [show idxOf b + L - 2 + 2 = idxOf b + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hib] at h1
        by_cases hb4 : idxOf b + 4 < L
        · rw [show idxOf b + 2 + 2 = idxOf b + 4 by omega, Nat.mod_eq_of_lt hb4] at h1; omega
        · have hb4_lt : idxOf b + 4 - L < L := by dsimp only [L] at hib hL5 ⊢; omega
          rw [show idxOf b + 2 + 2 = (idxOf b + 4 - L) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb4_lt] at h1
          dsimp only [L] at hib hL5 h1
          omega
    have hb2_in_Iw : (idxOf b + 2) % L ∈ I_w := by
      have hmem : (idxOf b + 2) % L ∈ (I_w ∪ I_w1) ∪ T_b :=
        hunion_eq ▸ Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)
      rcases Finset.mem_union.mp hmem with h12 | hTb
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨u, huN, heq⟩ := Finset.mem_image.mp h2
          have hiu := (hidx_spec u (Finset.mem_filter.mp huN).1).1
          have hmod_step : ((idxOf u + 1) + (L - 1)) % L = ((idxOf b + 2) + (L - 1)) % L := by
            rw [Nat.add_mod (idxOf u + 1), heq, ← Nat.add_mod]
          rw [show idxOf u + 1 + (L - 1) = idxOf u + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hiu, show idxOf b + 2 + (L - 1) = (idxOf b + 1) + L by omega,
            Nat.add_mod_right] at hmod_step
          have hb1_Iw : (idxOf b + 1) % L ∈ I_w :=
            Finset.mem_image.mpr ⟨u, huN, hmod_step⟩
          obtain ⟨w₀, hw₀N, hw₀_eq⟩ := Finset.mem_image.mp hib_in_Iw
          have hb1_Iw1 : (idxOf b + 1) % L ∈ I_w1 := by
            refine Finset.mem_image.mpr ⟨w₀, hw₀N, ?_⟩
            rw [hw₀_eq]
          exact Finset.disjoint_left.mp hdisj_w hb1_Iw hb1_Iw1
      · exact (hb2_not_Tb hTb).elim
    obtain ⟨a, haN, heq⟩ := Finset.mem_image.mp hb2_in_Iw
    obtain ⟨ha_mem, hadj_wa⟩ := Finset.mem_filter.mp haN
    obtain ⟨hia, hca⟩ := hidx_spec a ha_mem
    have hcb' : c.getVert (idxOf b) = b := by
      dsimp only [cVert] at hcb; rwa [Nat.mod_eq_of_lt hib] at hcb
    have hmod_rev : (idxOf a + 1 + (L - 3)) % L = idxOf b := by
      calc (idxOf a + 1 + (L - 3)) % L
          = ((idxOf a % L) + (1 + (L - 3)) % L) % L := by
              rw [add_assoc (idxOf a), Nat.add_mod]
        _ = ((idxOf b + 2) % L + (1 + (L - 3)) % L) % L := by
              rw [Nat.mod_eq_of_lt hia, ← heq]
        _ = (idxOf b + 2 + 1 + (L - 3)) % L := by
              rw [← Nat.add_mod, ← add_assoc]
        _ = (idxOf b + L) % L := by
              rw [show idxOf b + 2 + 1 + (L - 3) = idxOf b + L by omega]
        _ = idxOf b := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hib]
    have hend_rev : cVert (idxOf a + 1 + (L - 3)) = b := by
      dsimp only [cVert]; rw [hmod_rev]; exact hcb'
    exact hclose_contra q.reverse hq.reverse (by simpa using hq_len)
      (fun u hu ↦ hq_disj u (by simpa using hu)) b a (L - 3) hb_mem ha_mem hadj_zb hadj_wa
      (by omega) hend_rev (by simpa using (by omega : L + 1 ≤ q.length + 3 + (L - 3)))

/-- If a connected `P_k`-free graph `G` on `Fin n` (`10 ≤ k < n`, `4 ≤ n % (k - 1) < k / 2`) has
minimum degree at least `n % (k - 1)` and a longest cycle `c` of length at least
`k - n % (k - 1)`, then `2 * G.edgeFinset.card ≤ pathTuranTwice k n`. -/
lemma two_mul_edgeFinset_le_of_longest_cycle_ge {k n : ℕ} (hk : 10 ≤ k) (hn : k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G)
    (hp4 : 4 ≤ n % (k - 1)) (hp_lt : n % (k - 1) < k / 2)
    (hdeg_ge : ∀ v : Fin n, n % (k - 1) ≤ G.degree v)
    {v₀ : Fin n} (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hmax : ∀ (a : Fin n) (c' : G.Walk a a), c'.IsCycle → c'.length ≤ c.length)
    (hc_ge : k - n % (k - 1) ≤ c.length) :
    2 * G.edgeFinset.card ≤ pathTuranTwice k n := by
  classical
  set p := n % (k - 1)
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  let V_c : Finset (Fin n) := c.support.toFinset
  have hVc_card : V_c.card = L := by
    obtain ⟨w_c, p_c, hp_c, hp_c_len, hp_c_supp⟩ :=
      hc.exists_isPath_from_mem_support c.start_mem_support
    have heq_set : V_c = p_c.support.toFinset := by
      ext z; simp [V_c, hp_c_supp z]
    rw [heq_set, List.toFinset_card_of_nodup hp_c.support_nodup,
      SimpleGraph.Walk.length_support, hp_c_len]
    omega
  have hL_le : L ≤ k - 2 := by
    have hL_le1 : L ≤ k - 1 := by
      by_contra hgt1; push Not at hgt1
      obtain ⟨w_c, p_c, hp_c, hp_c_len, _⟩ :=
        hc.exists_isPath_from_mem_support c.start_mem_support
      have hge1 : k - 1 ≤ p_c.length := by omega
      have htake1 : (p_c.take (k - 1)).length + 1 = k := by
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge1]; omega
      exact hfree (isPath_pathGraph_isContained_eq (hp_c.take (k - 1)) htake1)
    by_contra hgt; push Not at hgt
    have hLeq : L = k - 1 := by omega
    obtain ⟨x, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show V_c.card < (Finset.univ : Finset (Fin n)).card by
        rw [Finset.card_univ, Fintype.card_fin, hVc_card]; omega)
    obtain ⟨R, hR⟩ := (hconn.preconnected x v₀).exists_isPath
    obtain ⟨y, R₁, _, hR₁_eq, hy_mem, hR₁_disj, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support V_c R
        ⟨v₀, R.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
    have hR₁ : R₁.IsPath := (hR₁_eq ▸ hR).of_append_left
    have hR₁_pos : 1 ≤ R₁.length := by
      cases R₁ with
      | nil => exact (hx_not.2 hy_mem).elim
      | cons _ _ => simp
    obtain ⟨w_y, p_y, hp_y, hp_y_len, hp_y_supp⟩ :=
      hc.exists_isPath_from_mem_support (List.mem_toFinset.mp hy_mem)
    have hfull : (R₁.append p_y).IsPath :=
      (SimpleGraph.Walk.isPath_append R₁ p_y).mpr
        ⟨hR₁, hp_y.tail, fun z hz1 hz2 ↦ by
          have hzVc : z ∈ V_c := List.mem_toFinset.mpr
            ((hp_y_supp z).mp (List.mem_of_mem_tail hz2))
          exact hp_y.start_notMem_tail_support
            ((by_contra fun hzy ↦ hR₁_disj z hz1 hzy hzVc) ▸ hz2)⟩
    have hge_k : k - 1 ≤ (R₁.append p_y).length := by
      rw [SimpleGraph.Walk.length_append, hp_y_len]; omega
    have htake_len : ((R₁.append p_y).take (k - 1)).length + 1 = k := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge_k]; omega
    exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) htake_len)
  let R_c : Finset (Fin n) := Finset.univ \ V_c
  have hRc_card : R_c.card = n - L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V_c),
      Finset.card_univ, Fintype.card_fin, hVc_card]
  have hRc_ne : R_c.Nonempty := Finset.card_pos.mp (by omega)
  let G_R := G.induce (R_c : Set (Fin n))
  let embR : G_R ↪g G := SimpleGraph.Embedding.induce (R_c : Set (Fin n))
  have : Nonempty (R_c : Set (Fin n)) := ⟨⟨hRc_ne.choose, hRc_ne.choose_spec⟩⟩
  obtain ⟨x₁, x₂, Q_R, hQ_R, hQ_R_max⟩ := exists_longest_isPath G_R
  set m_R := Q_R.length
  by_cases hm_big : k - 1 - L ≤ m_R
  · exfalso
    let S_Q : Finset (Fin n) := Q_R.support.toFinset.image embR.toHom
    have hx₁_SQ : embR.toHom x₁ ∈ S_Q :=
      Finset.mem_image.mpr ⟨x₁, List.mem_toFinset.mpr Q_R.start_mem_support, rfl⟩
    obtain ⟨P₀, hP₀⟩ := (hconn.preconnected v₀ (embR.toHom x₁)).exists_isPath
    obtain ⟨y_Q_G, P₁, _, hP₁_eq, hy_SQ, hP₁_disj, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support S_Q P₀
        ⟨embR.toHom x₁, P₀.end_mem_support, hx₁_SQ⟩
    have hP₁ : P₁.IsPath := (hP₁_eq ▸ hP₀).of_append_left
    obtain ⟨a_c, R_rev, _, hR_rev_eq, ha_Vc, hR_rev_disj, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support V_c P₁.reverse
        ⟨v₀, by simp [P₁.start_mem_support], List.mem_toFinset.mpr c.start_mem_support⟩
    let W : G.Walk a_c y_Q_G := R_rev.reverse
    have hW : W.IsPath := ((hR_rev_eq ▸ hP₁.reverse).of_append_left).reverse
    obtain ⟨y_Q, hy_Q_supp, hy_Q_eq⟩ := Finset.mem_image.mp hy_SQ
    rw [List.mem_toFinset] at hy_Q_supp
    have hW_pos : 1 ≤ W.length := by
      cases W with
      | nil =>
        have hy_Vc : embR.toHom y_Q ∈ V_c := hy_Q_eq.symm ▸ ha_Vc
        exact False.elim ((Finset.mem_sdiff.mp y_Q.2).2 hy_Vc)
      | cons _ _ => simp
    have hW_no_Vc : ∀ z ∈ W.support, z ≠ a_c → z ∉ V_c := fun z hz hza ↦ by
      have hz_rev : z ∈ R_rev.support := by simpa [W] using hz
      exact fun hzVc ↦ hR_rev_disj z hz_rev hza hzVc
    have hW_no_SQ : ∀ z ∈ W.support, z ≠ y_Q_G → z ∉ S_Q := fun z hz hzy ↦ by
      have hz_rev : z ∈ R_rev.support := by simpa [W] using hz
      have hz_P1 : z ∈ P₁.support := by
        have h1 := hR_rev_eq ▸ SimpleGraph.Walk.support_subset_support_append_left _ _ hz_rev
        simpa using h1
      exact fun hzSQ ↦ hP₁_disj z hz_P1 hzy hzSQ
    obtain ⟨w_c, p_c, hp_c, hp_c_len, hp_c_supp⟩ :=
      hc.exists_isPath_from_mem_support (List.mem_toFinset.mp ha_Vc)
    have hglue : ∀ {z_end : (R_c : Set (Fin n))} (P_seg : G_R.Walk y_Q z_end),
        P_seg.IsPath → (∀ u ∈ P_seg.support, u ∈ Q_R.support) →
        L + P_seg.length ≤ k - 2 := by
      intro z_end P_seg hP_seg hP_seg_sub
      let P_G : G.Walk y_Q_G (embR.toHom z_end) :=
        (P_seg.map embR.toHom).copy hy_Q_eq rfl
      have hP_G : P_G.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hP_seg.map embR.injective)
      have hP_G_len : P_G.length = P_seg.length :=
        (SimpleGraph.Walk.length_copy _ _ _).trans (SimpleGraph.Walk.length_map _ _)
      have hP_G_supp : ∀ z ∈ P_G.support, z ∈ S_Q := by
        intro z hz
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr (hP_seg_sub u hu), rfl⟩
      have hWP : (W.append P_G).IsPath :=
        (SimpleGraph.Walk.isPath_append W P_G).mpr
          ⟨hW, hP_G.tail, fun z hz1 hz2 ↦ by
            have hzSQ : z ∈ S_Q := hP_G_supp z (List.mem_of_mem_tail hz2)
            exact hP_G.start_notMem_tail_support
              ((by_contra fun hzy ↦ hW_no_SQ z hz1 hzy hzSQ) ▸ hz2)⟩
      have hWP_supp : ∀ z ∈ (W.append P_G).support, z ≠ a_c → z ∉ V_c := by
        intro z hz hza
        rcases (SimpleGraph.Walk.mem_support_append_iff W P_G).mp hz with hz1 | hz2
        · exact hW_no_Vc z hz1 hza
        · have hzSQ := hP_G_supp z hz2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hzSQ
          exact (Finset.mem_sdiff.mp u.2).2
      have hfull : (p_c.reverse.append (W.append P_G)).IsPath :=
        (SimpleGraph.Walk.isPath_append p_c.reverse (W.append P_G)).mpr
          ⟨hp_c.reverse, hWP.tail, fun z hz1 hz2 ↦ by
            have hzVc : z ∈ V_c := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
              exact List.mem_toFinset.mpr ((hp_c_supp z).mp hz1)
            exact hWP.start_notMem_tail_support
              ((by_contra fun hza ↦ hWP_supp z (List.mem_of_mem_tail hz2) hza hzVc) ▸ hz2)⟩
      have hlt_k1 : (p_c.reverse.append (W.append P_G)).length < k - 1 := by
        by_contra hge; push Not at hge
        have htake_len : ((p_c.reverse.append (W.append P_G)).take (k - 1)).length + 1 = k := by
          rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge]; omega
        exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) htake_len)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_append, hp_c_len, hP_G_len] at hlt_k1
      omega
    let idx_Q := Q_R.support.idxOf y_Q
    have hidx_lt : idx_Q < Q_R.support.length := List.idxOf_lt_length_iff.mpr hy_Q_supp
    rw [SimpleGraph.Walk.length_support] at hidx_lt
    have hget_yQ : Q_R.getVert idx_Q = y_Q := by
      dsimp only [idx_Q]; convert getVert_idxOf_eq Q_R hy_Q_supp
    let Q_left : G_R.Walk y_Q x₁ := (Q_R.take idx_Q).reverse.copy hget_yQ rfl
    have hQ_left : Q_left.IsPath :=
      (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hQ_R.take idx_Q).reverse
    have hQ_left_len : Q_left.length = idx_Q := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]
    have hQ_left_supp : ∀ u ∈ Q_left.support, u ∈ Q_R.support := fun u hu ↦ by
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
      exact support_take_subset_support Q_R idx_Q hu
    let Q_right : G_R.Walk y_Q x₂ := (Q_R.drop idx_Q).copy hget_yQ rfl
    have hQ_right : Q_right.IsPath :=
      (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hQ_R.drop idx_Q)
    have hQ_right_len : Q_right.length = m_R - idx_Q := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
    have hQ_right_supp : ∀ u ∈ Q_right.support, u ∈ Q_R.support := fun u hu ↦ by
      rw [SimpleGraph.Walk.support_copy] at hu
      exact support_drop_subset_support Q_R idx_Q hu
    have hleft_le := hglue Q_left hQ_left hQ_left_supp
    have hright_le := hglue Q_right hQ_right hQ_right_supp
    rw [hQ_left_len] at hleft_le
    rw [hQ_right_len] at hright_le
    have hm_lt_2p : m_R < 2 * p := by omega
    have hno_adj_Vc : ∀ (x : ↑(R_c : Set (Fin n))) (P_x : G_R.Walk x (if x = x₁ then x₂ else x₁)),
        P_x.IsPath → P_x.length = m_R → ∀ u ∈ V_c, ¬ G.Adj (embR.toHom x) u := by
      intro x P_x hP_x hP_x_len u huVc hadj_xu
      obtain ⟨w_u, p_u, hp_u, hp_u_len, hp_u_supp⟩ :=
        hc.exists_isPath_from_mem_support (List.mem_toFinset.mp huVc)
      let q_ext : G.Walk u (embR.toHom (if x = x₁ then x₂ else x₁)) :=
        .cons hadj_xu.symm (P_x.map embR.toHom)
      have hq_ext : q_ext.IsPath := (hP_x.map embR.injective).cons fun hmem ↦ by
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
        obtain ⟨z, _, hz_eq⟩ := hmem
        have hz_val : z.1 = u := hz_eq
        exact (Finset.mem_sdiff.mp z.2).2 (hz_val ▸ huVc)
      have hfull : (p_u.reverse.append q_ext).IsPath :=
        (SimpleGraph.Walk.isPath_append p_u.reverse q_ext).mpr
          ⟨hp_u.reverse, hq_ext.tail, fun z hz1 hz2 ↦ by
            have hzVc : z ∈ V_c := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
              exact List.mem_toFinset.mpr ((hp_u_supp z).mp hz1)
            have hz_map : z ∈ (P_x.map embR.toHom).support := hz2
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz_map
            obtain ⟨w, _, rfl⟩ := hz_map
            exact (Finset.mem_sdiff.mp w.2).2 hzVc⟩
      have hlt_k1 : (p_u.reverse.append q_ext).length < k - 1 := by
        by_contra hge; push Not at hge
        have htake_len : ((p_u.reverse.append q_ext).take (k - 1)).length + 1 = k := by
          rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge]; omega
        exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) htake_len)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp_u_len] at hlt_k1
      simp only [q_ext, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map,
        hP_x_len] at hlt_k1
      omega
    have hx₁₂_ne : x₁ ≠ x₂ := fun heq ↦ by
      have h0 : m_R = 0 := by
        subst heq
        cases Q_R with
        | nil => rfl
        | cons _ p =>
          exact absurd (SimpleGraph.Walk.end_mem_support p)
            (List.nodup_cons.mp hQ_R.support_nodup).1
      omega
    have hdeg_R_ge : ∀ (x : ↑(R_c : Set (Fin n))),
        (∀ u ∈ V_c, ¬ G.Adj (embR.toHom x) u) → p ≤ G_R.degree x := by
      intro x hno
      let dflt : ↑(R_c : Set (Fin n)) := Classical.arbitrary _
      let injR : Fin n → ↑(R_c : Set (Fin n)) :=
        fun w ↦ if hw : w ∈ R_c then ⟨w, hw⟩ else dflt
      have hbij : (G.neighborFinset (embR.toHom x)).card ≤ (G_R.neighborFinset x).card := by
        refine Finset.card_le_card_of_injOn injR (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
        · have hwRc : w ∈ R_c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwVc ↦
            hno w hwVc ((SimpleGraph.mem_neighborFinset G _ w).mp hw)⟩
          simp only [injR, hwRc, ↓reduceDIte]
          exact (SimpleGraph.mem_neighborFinset G_R x _).mpr
            ((SimpleGraph.mem_neighborFinset G _ w).mp hw)
        · have hw₁Rc : w₁ ∈ R_c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwVc ↦
            hno w₁ hwVc ((SimpleGraph.mem_neighborFinset G _ w₁).mp hw₁)⟩
          have hw₂Rc : w₂ ∈ R_c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwVc ↦
            hno w₂ hwVc ((SimpleGraph.mem_neighborFinset G _ w₂).mp hw₂)⟩
          simp only [injR, hw₁Rc, hw₂Rc, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hbij
      have := hdeg_ge (embR.toHom x)
      omega
    let P_x1 : G_R.Walk x₁ (if x₁ = x₁ then x₂ else x₁) := Q_R.copy rfl (by simp)
    have hdeg_x1 : p ≤ G_R.degree x₁ := hdeg_R_ge x₁
      (hno_adj_Vc x₁ P_x1 ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hQ_R)
        ((SimpleGraph.Walk.length_copy _ _ _).trans rfl))
    let P_x2 : G_R.Walk x₂ (if x₂ = x₁ then x₂ else x₁) :=
      Q_R.reverse.copy rfl (by simp [hx₁₂_ne.symm])
    have hdeg_x2 : p ≤ G_R.degree x₂ := hdeg_R_ge x₂
      (hno_adj_Vc x₂ P_x2 ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hQ_R.reverse)
        ((SimpleGraph.Walk.length_copy _ _ _).trans (SimpleGraph.Walk.length_reverse Q_R)))
    have hx1_mem : ∀ w ∈ G_R.neighborFinset x₁, w ∈ Q_R.support := fun w hw ↦ by
      by_contra hnot
      have hadj : G_R.Adj w x₁ := ((SimpleGraph.mem_neighborFinset G_R x₁ w).mp hw).symm
      have hle := hQ_R_max w x₂ (Q_R.cons hadj) (hQ_R.cons hnot)
      simp [m_R] at hle
    have hx2_mem : ∀ w ∈ G_R.neighborFinset x₂, w ∈ Q_R.support := fun w hw ↦ by
      by_contra hnot
      have hadj : G_R.Adj x₂ w := (SimpleGraph.mem_neighborFinset G_R x₂ w).mp hw
      have hnot_rev : w ∉ Q_R.reverse.support := by simpa using hnot
      have hle := hQ_R_max x₁ w (Q_R.reverse.cons hadj.symm).reverse
        (hQ_R.reverse.cons hnot_rev).reverse
      simp [m_R] at hle
    let A : Finset ℕ := (Finset.Icc 1 m_R).filter fun i ↦ G_R.Adj x₁ (Q_R.getVert i)
    let B : Finset ℕ := (Finset.Icc 1 m_R).filter fun i ↦ G_R.Adj x₂ (Q_R.getVert (i - 1))
    let idxQ : ↑(R_c : Set (Fin n)) → ℕ := fun w ↦ Q_R.support.idxOf w
    have hA_card : G_R.degree x₁ ≤ A.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn idxQ (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      · have hws := hx1_mem w hw
        have hidx : idxQ w < Q_R.support.length := List.idxOf_lt_length_iff.mpr hws
        have hget : Q_R.getVert (idxQ w) = w := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R hws
        have hne0 : idxQ w ≠ 0 := fun h0 ↦ by
          have hwu : w = x₁ := by rw [← hget, h0, SimpleGraph.Walk.getVert_zero]
          exact ((SimpleGraph.mem_neighborFinset G_R x₁ w).mp hw).ne hwu.symm
        rw [SimpleGraph.Walk.length_support] at hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, by omega⟩,
          hget.symm ▸ (SimpleGraph.mem_neighborFinset G_R x₁ w).mp hw⟩
      · have h1 : Q_R.getVert (idxQ w₁) = w₁ := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R (hx1_mem w₁ hw₁)
        have h2 : Q_R.getVert (idxQ w₂) = w₂ := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R (hx1_mem w₂ hw₂)
        exact h1.symm.trans ((congrArg Q_R.getVert heq).trans h2)
    have hB_card : G_R.degree x₂ ≤ B.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun w ↦ idxQ w + 1) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      · have hws := hx2_mem w hw
        have hidx : idxQ w < Q_R.support.length := List.idxOf_lt_length_iff.mpr hws
        have hget : Q_R.getVert (idxQ w) = w := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R hws
        have hnem : idxQ w ≠ m_R := fun hm_eq ↦ by
          have hwv : w = x₂ := by rw [← hget, hm_eq]; exact Q_R.getVert_length
          exact ((SimpleGraph.mem_neighborFinset G_R x₂ w).mp hw).ne hwv.symm
        rw [SimpleGraph.Walk.length_support] at hidx
        have hsub : idxQ w + 1 - 1 = idxQ w := by omega
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩,
          by rw [hsub, hget]; exact (SimpleGraph.mem_neighborFinset G_R x₂ w).mp hw⟩
      · have h1 : Q_R.getVert (idxQ w₁) = w₁ := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R (hx2_mem w₁ hw₁)
        have h2 : Q_R.getVert (idxQ w₂) = w₂ := by
          dsimp only [idxQ]; convert getVert_idxOf_eq Q_R (hx2_mem w₂ hw₂)
        have hidx_eq : idxQ w₁ = idxQ w₂ := by
          have hsucc : idxQ w₁ + 1 = idxQ w₂ + 1 := heq
          omega
        exact h1.symm.trans ((congrArg Q_R.getVert hidx_eq).trans h2)
    have hnot_disj : ¬ Disjoint A B := by
      intro hdisj
      have hunion : A ∪ B ⊆ Finset.Icc 1 m_R :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc_le := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion)
      rw [Nat.card_Icc] at hc_le
      omega
    have hm4 : 4 ≤ m_R := by
      have hA_le : A.card ≤ m_R :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨i_cross, hiA, hiB⟩ := hnot_disj
    obtain ⟨hi_icc, hadj_x1⟩ := Finset.mem_filter.mp hiA
    obtain ⟨-, hadj_x2⟩ := Finset.mem_filter.mp hiB
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi_icc
    let p₁ := Q_R.take (i_cross - 1)
    let p₂ := Q_R.drop i_cross
    have hp₁ : p₁.IsPath := hQ_R.take (i_cross - 1)
    have hp₂ : p₂.IsPath := hQ_R.drop i_cross
    have hdisj_p₁₂ : p₁.support.Disjoint p₂.support := by
      rw [List.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨r₁, hr₁_eq, hr₁_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu₁
      obtain ⟨r₂, hr₂_eq, hr₂_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu₂
      dsimp only [p₁] at hr₁_le
      dsimp only [p₂] at hr₂_le
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)] at hr₁_le
      rw [SimpleGraph.Walk.drop_length] at hr₂_le
      rw [getVert_take_of_le Q_R (i_cross - 1) r₁ hr₁_le] at hr₁_eq
      rw [getVert_drop_eq Q_R i_cross r₂] at hr₂_eq
      have := hQ_R.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
        (hr₁_eq.trans hr₂_eq.symm)
      omega
    have he_ne : s(x₁, Q_R.getVert i_cross) ≠ s(x₂, Q_R.getVert (i_cross - 1)) := by
      have hget_end : Q_R.getVert m_R = x₂ := Q_R.getVert_length
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hx12, _⟩ | ⟨h1, h2⟩
      · exact hx₁₂_ne hx12
      · have h0_eq := hQ_R.getVert_injOn (Set.mem_Iic.mpr (Nat.zero_le m_R))
          (Set.mem_Iic.mpr (by omega)) (Q_R.getVert_zero.trans h1)
        have hm_eq := hQ_R.getVert_injOn (Set.mem_Iic.mpr him)
          (Set.mem_Iic.mpr le_rfl) (h2.trans hget_end.symm)
        omega
    let c_R : G_R.Walk x₁ x₁ := .cons hadj_x1 (p₂.append (.cons hadj_x2 p₁.reverse))
    have hc_R : c_R.IsCycle :=
      hp₁.isCycle_cons_append_cons_reverse hp₂ hdisj_p₁₂ hadj_x1 hadj_x2 he_ne
    have hc_R_len : c_R.length = m_R + 1 := by
      simp only [c_R, p₁, p₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      omega
    have hc_R_supp : ∀ u ∈ Q_R.support, u ∈ c_R.support := fun u hu ↦ by
      obtain ⟨r, hr_eq, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
      rw [← hr_eq]
      by_cases hr_lt : r ≤ i_cross - 1
      · have hmem1 : Q_R.getVert r ∈ p₁.support := by
          rw [← getVert_take_of_le Q_R (i_cross - 1) r hr_lt]
          exact SimpleGraph.Walk.getVert_mem_support _ _
        simp only [c_R, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
          List.tail_cons, List.mem_cons, List.mem_append, SimpleGraph.Walk.support_reverse,
          List.mem_reverse]
        exact Or.inr (Or.inr (by simpa using hmem1))
      · have hmem2 : Q_R.getVert r ∈ p₂.support := by
          have heq_r : i_cross + (r - i_cross) = r := by omega
          rw [← heq_r, ← getVert_drop_eq]
          exact SimpleGraph.Walk.getVert_mem_support _ _
        simp only [c_R, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hmem2)
    obtain ⟨z_end, P_R_full, hP_R_full, hP_R_full_len, hP_R_full_supp⟩ :=
      hc_R.exists_isPath_from_mem_support (hc_R_supp y_Q hy_Q_supp)
    have hP_R_sub : ∀ u ∈ P_R_full.support, u ∈ Q_R.support := by
      intro u hu
      have hu_cR := (hP_R_full_supp u).mp hu
      by_contra hnot
      have hcard_lt : (insert u Q_R.support.toFinset).card ≤ c_R.support.toFinset.card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hzQ
        · exact List.mem_toFinset.mpr hu_cR
        · exact List.mem_toFinset.mpr (hc_R_supp z (List.mem_toFinset.mp hzQ))
      rw [Finset.card_insert_of_notMem (by simpa using hnot),
        List.toFinset_card_of_nodup hQ_R.support_nodup, SimpleGraph.Walk.length_support] at hcard_lt
      have hcR_card : c_R.support.toFinset.card ≤ m_R + 1 := by
        rw [← SimpleGraph.Walk.cons_tail_support c_R, List.toFinset_cons,
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr (by simp [c_R])),
          List.toFinset_card_of_nodup hc_R.support_nodup, List.length_tail,
          SimpleGraph.Walk.length_support, hc_R_len]
        omega
      omega
    have hfull_le := hglue P_R_full hP_R_full hP_R_sub
    rw [hP_R_full_len, hc_R_len] at hfull_le
    simp only [Nat.add_sub_cancel] at hfull_le
    omega
  have hm_le : m_R ≤ k - 2 - L := by
    have := not_le.mp hm_big; omega
  let d_V : Fin n → ℕ := fun w ↦ (V_c.filter (G.Adj w)).card
  have hedge_split : ∀ (T : Finset (Fin n)), Disjoint V_c T →
      2 * (G.induce ((V_c ∪ T : Finset (Fin n)) : Set (Fin n))).edgeFinset.card ≤
        2 * (G.induce (V_c : Set (Fin n))).edgeFinset.card +
          2 * (∑ w ∈ T, d_V w) +
          2 * (G.induce (T : Set (Fin n))).edgeFinset.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have hem : (V_c ∪ (∅ : Finset (Fin n))) = V_c := Finset.union_empty V_c
      rw [hem]
      omega
    | @insert w T' hw_not ih_T =>
      intro hdisj
      have hdisj' : Disjoint V_c T' := hdisj.mono_right (Finset.subset_insert w T')
      have hw_not_Vc : w ∉ V_c := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self w T')
      have h1 := card_edgeFinset_induce_erase G (V_c ∪ insert w T') w
        (Finset.mem_union_right _ (Finset.mem_insert_self w T'))
      have herase1 : (V_c ∪ insert w T').erase w = V_c ∪ T' := by
        ext z; by_cases hzw : z = w <;> simp [hzw, hw_not, hw_not_Vc]
      have hf1 : (V_c ∪ insert w T').filter (G.Adj w) = (V_c ∪ T').filter (G.Adj w) := by
        ext z; by_cases hzw : z = w <;> simp [hzw]
      rw [herase1, hf1] at h1
      have h2 := card_edgeFinset_induce_erase G (insert w T') w (Finset.mem_insert_self w T')
      have herase2 : (insert w T').erase w = T' := Finset.erase_insert hw_not
      have hf2 : (insert w T').filter (G.Adj w) = T'.filter (G.Adj w) := by
        ext z; by_cases hzw : z = w <;> simp [hzw]
      rw [herase2, hf2] at h2
      have hfilt : ((V_c ∪ T').filter (G.Adj w)).card = d_V w + (T'.filter (G.Adj w)).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hsum_ins : ∑ u ∈ insert w T', d_V u = d_V w + ∑ u ∈ T', d_V u :=
        Finset.sum_insert hw_not
      have hih := ih_T hdisj'
      linarith
  have huniv_eq : (G.induce ((V_c ∪ R_c : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card := by
    have hu : V_c ∪ R_c = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ V_c)
    rw [hu]
    let e0 : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃ Fin n :=
      { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let iso0 : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g G :=
      { toEquiv := e0, map_rel_iff' := Iff.rfl }
    exact iso0.card_edgeFinset_eq
  have hsplit_all := hedge_split R_c disjoint_sdiff_self_right
  rw [huniv_eq] at hsplit_all
  obtain ⟨w_star, hw_star_Rc, hw_star_max⟩ := Finset.exists_max_image R_c d_V hRc_ne
  set D := d_V w_star
  have hw_star_not_Vc : w_star ∉ V_c := (Finset.mem_sdiff.mp hw_star_Rc).2
  obtain ⟨A_plus, hA_sub, hA_card, hA_indep, hA_noadj⟩ :=
    exists_indep_succ_of_longest_isCycle G c hc hmax hw_star_not_Vc
  have hA_card' : A_plus.card = D := hA_card
  let H_c := G.induce (V_c : Set (Fin n))
  have hHc_card : Fintype.card (V_c : Set (Fin n)) = L := by simp [hVc_card]
  have hdeg_Hc_le : ∀ u : (V_c : Set (Fin n)), H_c.degree u ≤ L - 1 := fun u ↦ by
    have := H_c.degree_lt_card_verts u; omega
  let A_sub : Finset (V_c : Set (Fin n)) := Finset.univ.filter fun u ↦ u.1 ∈ A_plus
  have hA_sub_card : A_sub.card = D := by
    rw [← hA_card']
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro y hy; exact ⟨⟨y, hA_sub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hdeg_A_le : ∀ u ∈ A_sub, H_c.degree u ≤ L - D := fun u hu ↦ by
    have huA : u.1 ∈ A_plus := (Finset.mem_filter.mp hu).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb_sub : H_c.neighborFinset u ⊆ Finset.univ \ A_sub := fun v hv ↦ by
      have hadj : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset H_c u v).mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvA ↦
        hA_indep u.1 huA v.1 (Finset.mem_filter.mp hvA).2 hadj⟩
    have hc_le := Finset.card_le_card hnb_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A_sub),
      Finset.card_univ, hHc_card, hA_sub_card] at hc_le
    exact hc_le
  have h2D_L : 2 * D ≤ L := by
    have hdisj_AN : Disjoint A_plus (V_c.filter (G.Adj w_star)) :=
      Finset.disjoint_left.mpr fun u huA huN ↦ hA_noadj u huA (Finset.mem_filter.mp huN).2
    have hunion_Vc : A_plus ∪ V_c.filter (G.Adj w_star) ⊆ V_c :=
      Finset.union_subset hA_sub (Finset.filter_subset _ _)
    have hle := (Finset.card_union_of_disjoint hdisj_AN).symm.trans_le
      (Finset.card_le_card hunion_Vc)
    have hd_eq : (V_c.filter (G.Adj w_star)).card = D := rfl
    rw [hA_card', hd_eq, hVc_card] at hle
    omega
  have hHc_edges : 2 * H_c.edgeFinset.card ≤ L * (L - 1) - D * (D - 1) := by
    have hsum_miss : ∑ u : (V_c : Set (Fin n)), (L - 1 - H_c.degree u) =
        L * (L - 1) - 2 * H_c.edgeFinset.card := by
      have h1 : ∑ u : (V_c : Set (Fin n)), ((L - 1 - H_c.degree u) + H_c.degree u) =
          ∑ _u : (V_c : Set (Fin n)), (L - 1) :=
        Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_Hc_le u)
      rw [Finset.sum_add_distrib, H_c.sum_degrees_eq_twice_card_edges, Finset.sum_const,
        Finset.card_univ, hHc_card, smul_eq_mul] at h1
      omega
    have hA_miss : D * (D - 1) ≤ ∑ u : (V_c : Set (Fin n)), (L - 1 - H_c.degree u) := by
      calc D * (D - 1) = ∑ _u ∈ A_sub, (D - 1) := by
            rw [Finset.sum_const, hA_sub_card, smul_eq_mul]
        _ ≤ ∑ u ∈ A_sub, (L - 1 - H_c.degree u) :=
            Finset.sum_le_sum fun u hu ↦ by have := hdeg_A_le u hu; omega
        _ ≤ ∑ u : (V_c : Set (Fin n)), (L - 1 - H_c.degree u) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hub_Hc : 2 * H_c.edgeFinset.card ≤ L * (L - 1) := by
      have := Nat.mul_le_mul_left 2 H_c.card_edgeFinset_le_card_choose_two
      rw [hHc_card, two_mul_choose_two] at this
      exact this
    omega
  have hsum_dV : ∑ w ∈ R_c, d_V w ≤ D * (n - L) := by
    calc ∑ w ∈ R_c, d_V w ≤ ∑ _w ∈ R_c, D := Finset.sum_le_sum hw_star_max
      _ = D * (n - L) := by rw [Finset.sum_const, hRc_card, smul_eq_mul, mul_comm]
  have hGR_pf : G_R.IsPathGraphFree (m_R + 1) := by
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, q, hq, hlen⟩
    have := hQ_R_max a b q hq
    omega
  have hGR_edges : 2 * G_R.edgeFinset.card ≤ (min m_R L) * (n - L) := by
    have h1 := hGR_pf.two_mul_card_edgeFinset_le (by omega : 1 ≤ m_R + 1)
    have hcardRc : Fintype.card (R_c : Set (Fin n)) = n - L := (Fintype.card_coe R_c).trans hRc_card
    rw [hcardRc, Nat.add_sub_cancel] at h1
    have hmin_eq : min m_R L = m_R := Nat.min_eq_left (by omega)
    rw [hmin_eq]; exact h1
  have hdeg_split_R : ∀ (w : (R_c : Set (Fin n))), G.degree w.1 = d_V w.1 + G_R.degree w := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := G.neighborFinset w.1) (p := (· ∈ V_c))
    have h1 : (G.neighborFinset w.1).filter (· ∈ V_c) = V_c.filter (G.Adj w.1) := by
      ext z; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; tauto
    have h2 :
        ((G.neighborFinset w.1).filter (fun z ↦ z ∉ V_c)).card = (G_R.neighborFinset w).card := by
      refine Finset.card_bij
        (fun z hz ↦ ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩⟩)
        (fun z hz ↦ (SimpleGraph.mem_neighborFinset G_R w _).mpr
          ((SimpleGraph.mem_neighborFinset G w.1 z).mp (Finset.mem_filter.mp hz).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      intro z hz
      exact ⟨z.1, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G w.1 z.1).mpr
          ((SimpleGraph.mem_neighborFinset G_R w z).mp hz),
          (Finset.mem_sdiff.mp z.2).2⟩, rfl⟩
    rw [h1, h2] at hpart
    exact hpart.symm
  have hD_props : p ≤ m_R + D ∧
      (p ≤ D ∨ (2 * D + p ≤ L + m_R ∧ (m_R = p - 2 → 2 * D + p + 1 ≤ L + m_R))) := by
    let w₀ : (R_c : Set (Fin n)) := ⟨w_star, hw_star_Rc⟩
    by_cases hdeg0 : G_R.degree w₀ = 0
    · have h1 := hdeg_ge w_star
      have h2 := hdeg_split_R w₀
      rw [hdeg0] at h2
      dsimp only [D, w₀] at h2 ⊢
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hdeg_pos : 1 ≤ G_R.degree w₀ := Nat.pos_of_ne_zero hdeg0
      let Pw_prop : ℕ → Prop := fun ℓ ↦
        ∀ (z : (R_c : Set (Fin n))) (q : G_R.Walk w₀ z), q.IsPath → q.length ≤ ℓ
      have hex_Pw : ∃ ℓ, Pw_prop ℓ := ⟨m_R, fun z q hq ↦ hQ_R_max w₀ z q hq⟩
      let ℓ := Nat.find hex_Pw
      have hℓ_spec : Pw_prop ℓ := Nat.find_spec hex_Pw
      have hℓ_le_mR : ℓ ≤ m_R := Nat.find_min' hex_Pw (fun z q hq ↦ hQ_R_max w₀ z q hq)
      have hℓ_pos : 1 ≤ ℓ := by
        by_contra h0; push Not at h0
        obtain ⟨y₀, hy₀_nb⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
            0 < (G_R.neighborFinset w₀).card)
        have hadj : G_R.Adj w₀ y₀ := (SimpleGraph.mem_neighborFinset G_R w₀ y₀).mp hy₀_nb
        have h1 :=
          hℓ_spec y₀ (.cons hadj .nil) (SimpleGraph.Walk.IsPath.mk' (by simp [hadj.ne]))
        simp at h1; omega
      have hnot_pred : ¬ Pw_prop (ℓ - 1) := Nat.find_min hex_Pw (by omega)
      unfold Pw_prop at hnot_pred; push Not at hnot_pred
      obtain ⟨z_end, P_w, hP_w, hP_w_gt⟩ := hnot_pred
      have hP_w_len : P_w.length = ℓ := by
        have := hℓ_spec z_end P_w hP_w; omega
      have hz_deg_le : G_R.degree z_end ≤ ℓ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb_sub : G_R.neighborFinset z_end ⊆ P_w.support.toFinset.erase z_end := by
          intro u hu
          have hadj : G_R.Adj z_end u := (SimpleGraph.mem_neighborFinset G_R z_end u).mp hu
          refine Finset.mem_erase.mpr ⟨hadj.ne.symm, List.mem_toFinset.mpr ?_⟩
          by_contra hnot
          have hnot_rev : u ∉ P_w.reverse.support := by simpa using hnot
          have hle := hℓ_spec u (P_w.reverse.cons hadj.symm).reverse
            (hP_w.reverse.cons hnot_rev).reverse
          simp [hP_w_len] at hle
        have hc_le := Finset.card_le_card hnb_sub
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr P_w.end_mem_support),
          List.toFinset_card_of_nodup hP_w.support_nodup,
          SimpleGraph.Walk.length_support, hP_w_len] at hc_le
        omega
      have hdz_ge : p - ℓ ≤ d_V z_end.1 := by
        have h1 := hdeg_ge z_end.1
        have h2 := hdeg_split_R z_end
        omega
      let P_w_G : G.Walk w_star z_end.1 := P_w.map embR.toHom
      have hP_w_G : P_w_G.IsPath := hP_w.map embR.injective
      have hP_w_G_len : P_w_G.length = ℓ := (SimpleGraph.Walk.length_map _ _).trans hP_w_len
      have hP_w_G_disj : ∀ u ∈ P_w_G.support, u ∉ V_c := fun u hu ↦ by
        change u ∈ (P_w.map embR.toHom).support at hu
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        obtain ⟨y, _, rfl⟩ := hu
        exact (Finset.mem_sdiff.mp y.2).2
      obtain ⟨hb1, hb2⟩ := longest_isCycle_path_endpoint_bounds G c hc hmax
        P_w_G hP_w_G (by omega) hP_w_G_disj
      have hd_w : (c.support.toFinset.filter (G.Adj w_star)).card = D := rfl
      have hd_z : (c.support.toFinset.filter (G.Adj z_end.1)).card = d_V z_end.1 := rfl
      rw [hd_w, hd_z] at hb1
      rw [hd_w] at hb2
      have hdz_le_D : d_V z_end.1 ≤ D := hw_star_max z_end.1 z_end.2
      have hchain0 : 2 * D + p ≤ L + m_R := by omega
      refine ⟨by omega, Or.inr ⟨hchain0, fun hm_eq ↦ ?_⟩⟩
      by_cases hℓ1 : ℓ = 1
      · omega
      · have hℓ2 : 2 ≤ ℓ := by omega
        have hdz_pos : 1 ≤ d_V z_end.1 := by
          have : 2 ≤ p - ℓ := by omega
          omega
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hdz_pos
        have h2D3 := hb2 (by omega) (by omega) (by omega) b₀ hb₀
        omega
  have h2G_bound : 2 * G.edgeFinset.card ≤
      L * (L - 1) - D * (D - 1) + (min m_R L + 2 * D) * (n - L) := by
    have hmul_D : 2 * (D * (n - L)) = (2 * D) * (n - L) := by ring
    have hdistrib : (min m_R L + 2 * D) * (n - L) =
        (min m_R L) * (n - L) + (2 * D) * (n - L) := by ring
    change 2 * G.edgeFinset.card ≤
      2 * H_c.edgeFinset.card + 2 * ∑ w ∈ R_c, d_V w + 2 * G_R.edgeFinset.card at hsplit_all
    omega
  by_cases hn_small : n ≤ 2 * k - 2
  · have hdm := Nat.div_add_mod n (k - 1)
    have hdiv : n / (k - 1) = 1 := by
      have h1 : 1 ≤ n / (k - 1) := Nat.div_pos (by omega) (by omega)
      have hp4' : 4 ≤ n % (k - 1) := hp4
      have hne2k : n ≠ (k - 1) * 2 := fun h ↦ by
        have : n % (k - 1) = 0 := by rw [h]; exact Nat.mul_mod_right (k - 1) 2
        omega
      have hlt2k : n < (k - 1) * 2 := by
        have : 2 * k - 2 = (k - 1) * 2 := by omega
        omega
      have h2 : n / (k - 1) < 2 := Nat.div_lt_of_lt_mul hlt2k
      omega
    have hn_eq : n = k - 1 + p := by
      rw [hdiv, mul_one] at hdm
      exact hdm.symm
    have hnL_eq : n - L = p + 1 + (k - 2 - L) := by
      have hLn : L ≤ n := by omega
      omega
    rw [hnL_eq] at h2G_bound
    have hpt_eq : pathTuranTwice k n = (k - 1) * (k - 2) + p * (p - 1) := by
      rw [pathTuranTwice_eq_div_mod (by omega) n, hdiv]
      simp only [mul_one]; rfl
    rw [hpt_eq]
    exact h2G_bound.trans
      (cycle_R_core_arith hk hp4 hp_lt hc_ge hL_le hm_le hD_props.1 h2D_L hD_props.2)
  · have hn_large : 2 * k - 1 ≤ n := by omega
    have hD_alt_or : p ≤ D ∨ 2 * D + p ≤ L + m_R := by
      rcases hD_props.2 with h1 | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    rw [pathTuranTwice_def]
    exact h2G_bound.trans
      (cycle_R_large_n_arith hk hn_large hp4 hp_lt hc_ge hL_le hm_le h2D_L hD_alt_or)

end Papers.arxiv_2505_20652
