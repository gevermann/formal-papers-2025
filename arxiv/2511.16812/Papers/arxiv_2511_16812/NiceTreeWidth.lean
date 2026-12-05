module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import Papers.arxiv_2511_16812.LinkTypes
public import Papers.arxiv_2511_16812.Planarity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Width-2 Nice Tree Decomposition for Plane One-Page Graphs

Constructively proves the outerplanar treewidth bound used in Section 5 of `arXiv:2511.16812`
using `CslibFrontier`'s canonical `SimpleGraph.NiceTree` and `SimpleGraph.NiceTreeDecomposition`:

- `noncrossingNiceTree`: given any plane one-page book embedding `H` on `Fin n` via decreasing
  right-neighbor lists `revR`, recursively decomposes intervals `[lo, hi]` along the outermost
  chord from `lo` inside `(lo, hi)` in `O(n)` time (`≤ 7 n + 1` ticks).
- `noncrossingNiceTree_decomp`, `noncrossingNiceTree_width_le`, `noncrossingNiceTree_size_le`,
  `noncrossingNiceTree_time_le`: constructs a valid `H.NiceTreeDecomposition` of width `≤ 2`
  (`maxBagCard ≤ 3`) and size `≤ 7 n + 1`.
- `LinkedBarChart.dependentNiceTree`: applies `noncrossingNiceTree` to `G.dependentGraph` using an
  `AugmentedChart G`, running in `O(n + m)` time and yielding a width-2 nice tree decomposition of
  `G.dependentGraph`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Interval Decomposition of Noncrossing One-Page Graphs -/

private def dropHeadGe {n : ℕ} (hi : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => if hi ≤ x then xs else x :: xs

private lemma dropHeadGe_spec {n : ℕ} {hi : Fin n} {l : List (Fin n)}
    (hdec : l.Pairwise (· > ·)) (hle : ∀ x ∈ l, x ≤ hi) :
    (dropHeadGe hi l).Pairwise (· > ·) ∧
    ∀ x, x ∈ dropHeadGe hi l ↔ x ∈ l ∧ x < hi := by
  cases l with
  | nil => simp [dropHeadGe]
  | cons a rest =>
    obtain ⟨ha_gt, hrest_dec⟩ := List.pairwise_cons.1 hdec
    have ha_le : a ≤ hi := hle a List.mem_cons_self
    unfold dropHeadGe
    dsimp only
    by_cases hhi : hi ≤ a
    · rw [ite_eq_left hhi]
      have ha_eq : a = hi := le_antisymm ha_le hhi
      refine ⟨hrest_dec, fun x => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, ha_eq ▸ ha_gt x hx⟩
      · rintro ⟨rfl | hx, hlt⟩
        · exact (lt_irrefl _ (ha_eq ▸ hlt)).elim
        · exact hx
    · rw [ite_eq_right hhi]
      have ha_lt : a < hi := lt_of_not_ge hhi
      refine ⟨hdec, fun x => ?_⟩
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxr
        · exact ha_lt
        · exact (ha_gt x hxr).trans ha_lt
      · exact fun h => h.1

/-- Closed interval `{v : Fin n | lo ≤ v ∧ v ≤ hi}` as a `Finset (Fin n)`. -/
def closedInterval {n : ℕ} (lo hi : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => lo ≤ v ∧ v ≤ hi

private lemma mem_closedInterval {n : ℕ} {lo hi v : Fin n} :
    v ∈ closedInterval lo hi ↔ lo ≤ v ∧ v ≤ hi := by
  simp [closedInterval]

private def buildInterval {n : ℕ} (revR : Fin n → List (Fin n)) :
    (d : ℕ) → (lo hi : Fin n) → lo < hi → hi.val - lo.val ≤ d → List (Fin n) →
    TimeM ℕ (SimpleGraph.NiceTree (Fin n))
  | 0, lo, hi, hlt, hd, _ => by
    exfalso; have : lo.val < hi.val := hlt; omega
  | d + 1, lo, hi, hlt, hd, rem =>
    if h1 : lo.val + 1 = hi.val then do
      TimeM.tick 1
      pure (.introduce lo (.introduce hi .leaf))
    else
      match rem with
      | r :: rest =>
        if hr : lo < r ∧ r < hi then do
          TimeM.tick 4
          let t1 ← buildInterval revR d lo r hr.1
            (by have : r.val < hi.val := hr.2; omega) rest
          let t2 ← buildInterval revR d r hi hr.2
            (by have : lo.val < r.val := hr.1; omega) (dropHeadGe hi (revR r))
          pure (.forget r (.join (.introduce hi t1) (.introduce lo t2)))
        else do
          let lo' : Fin n := ⟨lo.val + 1, by have := hi.isLt; omega⟩
          TimeM.tick 2
          let t2 ← buildInterval revR d lo' hi (by change lo.val + 1 < hi.val; omega)
            (by change hi.val - (lo.val + 1) ≤ d; omega) (dropHeadGe hi (revR lo'))
          pure (.forget lo' (.introduce lo t2))
      | [] => do
        let lo' : Fin n := ⟨lo.val + 1, by have := hi.isLt; omega⟩
        TimeM.tick 2
        let t2 ← buildInterval revR d lo' hi (by change lo.val + 1 < hi.val; omega)
          (by change hi.val - (lo.val + 1) ≤ d; omega) (dropHeadGe hi (revR lo'))
        pure (.forget lo' (.introduce lo t2))

private lemma buildInterval_spec {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnc : IsPlaneOnePageEmbedding H) {revR : Fin n → List (Fin n)}
    (hrev : ∀ u, (revR u).Pairwise (· > ·) ∧ ∀ v, v ∈ revR u ↔ u < v ∧ H.Adj u v) :
    ∀ (d : ℕ) (lo hi : Fin n) (hlt : lo < hi) (hd : hi.val - lo.val ≤ d) (rem : List (Fin n)),
      (∀ x, lo < x → x < hi → ∀ y, H.Adj x y → lo ≤ y ∧ y ≤ hi) →
      rem.Pairwise (· > ·) →
      (∀ v, v ∈ rem ↔ lo < v ∧ v < hi ∧ H.Adj lo v) →
      let T := (buildInterval revR d lo hi hlt hd rem).ret
      T.LocalValid ∧
      T.bag = {lo, hi} ∧
      T.subtreeVerts = closedInterval lo hi ∧
      T.maxBagCard ≤ 3 ∧
      T.size ≤ 7 * (hi.val - lo.val) - 4 ∧
      (buildInterval revR d lo hi hlt hd rem).time ≤ 7 * (hi.val - lo.val) - 4 ∧
      ∀ u v : Fin n, H.Adj u v → lo ≤ u → u ≤ hi → lo ≤ v → v ≤ hi →
        T.CoversFinset {u, v} := by
  intro d
  induction d with
  | zero =>
    intro lo hi hlt hd
    exfalso; have : lo.val < hi.val := hlt; omega
  | succ d ih =>
    intro lo hi hlt hd rem hbar hrem_dec hrem_mem
    have hlt_v : lo.val < hi.val := hlt
    have hne : lo ≠ hi := ne_of_lt hlt
    by_cases h1 : lo.val + 1 = hi.val
    · simp only [buildInterval, dite_eq_left h1, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hsub : ({lo, hi} : Finset (Fin n)) = closedInterval lo hi := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton, mem_closedInterval, Fin.le_def]
        constructor
        · rintro (rfl | rfl) <;> omega
        · intro ⟨hlo, hhi⟩
          by_cases hvl : v.val = lo.val
          · exact Or.inl (Fin.ext hvl)
          · exact Or.inr (Fin.ext (by omega))
      have hcard2 : ({lo, hi} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      refine ⟨⟨by simp [NiceTree.subtreeVerts, hne],
        by simp [NiceTree.subtreeVerts], trivial⟩,
        by simp [NiceTree.bag], by simpa [NiceTree.subtreeVerts] using hsub, ?_, ?_, ?_, ?_⟩
      · simp only [NiceTree.maxBagCard, NiceTree.bag]
        have hc1 : (insert hi ∅ : Finset (Fin n)).card = 1 := Finset.card_singleton hi
        have hc2 : (insert lo (insert hi ∅) : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      · simp only [NiceTree.size_introduce, NiceTree.size_leaf]; omega
      · omega
      · intro u v huv hlo_u hu_hi hlo_v hv_hi
        have huv_ne : u ≠ v := H.ne_of_adj huv
        have hsub_pair : ({u, v} : Finset (Fin n)) ⊆ {lo, hi} := by
          intro x hx
          rw [hsub, mem_closedInterval]
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact ⟨hlo_u, hu_hi⟩
          · rw [Finset.mem_singleton.1 hx']; exact ⟨hlo_v, hv_hi⟩
        exact NiceTree.coversFinset_of_subset_bag (by simpa [NiceTree.bag] using hsub_pair)
    · cases rem with
      | nil =>
        let lo' : Fin n := ⟨lo.val + 1, by have := hi.isLt; omega⟩
        have hlo'_lt : lo' < hi := by change lo.val + 1 < hi.val; omega
        have hlo_lt_lo' : lo < lo' := by change lo.val < lo.val + 1; omega
        have hno_lo : ∀ v, lo < v → v < hi → ¬ H.Adj lo v := fun v hv1 hv2 hadj => by
          have := (hrem_mem v).2 ⟨hv1, hv2, hadj⟩; simp at this
        have hbar2 : ∀ x, lo' < x → x < hi → ∀ y, H.Adj x y → lo' ≤ y ∧ y ≤ hi := by
          intro x hx1 hx2 y hxy
          have hlo_x : lo < x := hlo_lt_lo'.trans hx1
          obtain ⟨hly, hyh⟩ := hbar x hlo_x hx2 y hxy
          refine ⟨?_, hyh⟩
          change lo.val + 1 ≤ y.val
          by_contra hlt_y
          have hy_eq : y = lo := Fin.ext (by have : lo.val ≤ y.val := hly; omega)
          exact hno_lo x hlo_x hx2 (hy_eq ▸ hxy.symm)
        have hrev_lo'_le : ∀ y ∈ revR lo', y ≤ hi := fun y hy =>
          (hbar lo' hlo_lt_lo' hlo'_lt y ((hrev lo').2 y |>.1 hy).2).2
        have hdrop := dropHeadGe_spec (hrev lo').1 hrev_lo'_le
        have hrem2_mem : ∀ v,
            v ∈ dropHeadGe hi (revR lo') ↔ lo' < v ∧ v < hi ∧ H.Adj lo' v := by
          intro v
          rw [hdrop.2, (hrev lo').2]
          tauto
        have hih := ih lo' hi hlo'_lt (by change hi.val - (lo.val + 1) ≤ d; omega)
          (dropHeadGe hi (revR lo')) hbar2 hdrop.1 hrem2_mem
        obtain ⟨hval2, hbag2, hsub2, hcard2, hsize2, htime2, hcov2⟩ := hih
        set T2 := (buildInterval revR d lo' hi hlo'_lt
          (by change hi.val - (lo.val + 1) ≤ d; omega) (dropHeadGe hi (revR lo'))).ret
        simp only [buildInterval, dite_eq_right h1, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hlo_not_sub2 : lo ∉ T2.subtreeVerts := by
          rw [hsub2, mem_closedInterval]; intro ⟨h, _⟩
          have : lo.val + 1 ≤ lo.val := h; omega
        have hlo'_mem : lo' ∈ insert lo T2.bag := by
          rw [hbag2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hlo_ne_lo' : lo ≠ lo' := ne_of_lt hlo_lt_lo'
        have hhi_ne_lo' : hi ≠ lo' := (ne_of_lt hlo'_lt).symm
        have hbag_new : (insert lo T2.bag).erase lo' = {lo, hi} := by
          rw [hbag2]
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne', rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact (hne' rfl).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hlo_ne_lo', Or.inl rfl⟩
            · exact ⟨hhi_ne_lo', Or.inr (Or.inr rfl)⟩
        have hsub_new : insert lo T2.subtreeVerts = closedInterval lo hi := by
          rw [hsub2]
          ext x
          simp only [Finset.mem_insert, mem_closedInterval, Fin.le_def]
          constructor
          · rintro (rfl | ⟨h1', h2'⟩)
            · exact ⟨le_rfl, hlt.le⟩
            · exact ⟨by change lo.val + 1 ≤ x.val at h1'; omega, h2'⟩
          · intro ⟨h1', h2'⟩
            by_cases hxlo : x.val = lo.val
            · exact Or.inl (Fin.ext hxlo)
            · exact Or.inr ⟨by change lo.val + 1 ≤ x.val; omega, h2'⟩
        have hcard_ins : (insert lo T2.bag).card ≤ 3 := by
          rw [hbag2]
          calc
            (insert lo {lo', hi} : Finset (Fin n)).card ≤ ({lo', hi} : Finset (Fin n)).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        have hcard_er : ((insert lo T2.bag).erase lo').card ≤ 3 :=
          (Finset.card_erase_le).trans hcard_ins
        refine ⟨⟨hlo'_mem, hlo_not_sub2, hval2⟩, hbag_new, hsub_new, ?_, ?_, ?_, ?_⟩
        · change max ((insert lo T2.bag).erase lo').card
              (max (insert lo T2.bag).card T2.maxBagCard) ≤ 3
          omega
        · simp only [NiceTree.size_forget, NiceTree.size_introduce]
          change T2.size + 1 + 1 ≤ _
          have : hi.val - lo'.val = hi.val - lo.val - 1 := by
            change hi.val - (lo.val + 1) = _; omega
          omega
        · change 2 + (buildInterval revR d lo' hi hlo'_lt
              (by change hi.val - (lo.val + 1) ≤ d; omega) (dropHeadGe hi (revR lo'))).time ≤ _
          have : hi.val - lo'.val = hi.val - lo.val - 1 := by
            change hi.val - (lo.val + 1) = _; omega
          omega
        · intro u v huv hlo_u hu_hi hlo_v hv_hi
          by_cases hu_lo : u = lo
          · subst hu_lo
            by_cases hv_hi' : v = hi
            · subst hv_hi'
              refine NiceTree.coversFinset_of_subset_bag ?_
              change ({u, v} : Finset (Fin n)) ⊆ (insert u T2.bag).erase lo'
              rw [hbag_new]
            · have hv_gt : u < v := lt_of_le_of_ne hlo_v (H.ne_of_adj huv)
              have hv_lt : v < hi := lt_of_le_of_ne hv_hi hv_hi'
              exact (hno_lo v hv_gt hv_lt huv).elim
          · by_cases hv_lo : v = lo
            · subst hv_lo
              by_cases hu_hi' : u = hi
              · subst hu_hi'
                refine NiceTree.coversFinset_of_subset_bag ?_
                change ({u, v} : Finset (Fin n)) ⊆ (insert v T2.bag).erase lo'
                rw [hbag_new, Finset.pair_comm]
              · have hu_gt : v < u := lt_of_le_of_ne hlo_u (H.ne_of_adj huv).symm
                have hu_lt : u < hi := lt_of_le_of_ne hu_hi hu_hi'
                exact (hno_lo u hu_gt hu_lt huv.symm).elim
            · have hu' : lo' ≤ u := by
                have : lo.val ≤ u.val := hlo_u
                have : u.val ≠ lo.val := fun h => hu_lo (Fin.ext h)
                change lo.val + 1 ≤ u.val; omega
              have hv' : lo' ≤ v := by
                have : lo.val ≤ v.val := hlo_v
                have : v.val ≠ lo.val := fun h => hv_lo (Fin.ext h)
                change lo.val + 1 ≤ v.val; omega
              exact Or.inr (Or.inr (hcov2 u v huv hu' hu_hi hv' hv_hi))
      | cons r rest =>
        obtain ⟨hr_gt_rest, hrest_dec⟩ := List.pairwise_cons.1 hrem_dec
        obtain ⟨hlo_r, hr_hi, hadj_lor⟩ := (hrem_mem r).1 List.mem_cons_self
        have hr_pair : lo < r ∧ r < hi := ⟨hlo_r, hr_hi⟩
        have hbar1 : ∀ x, lo < x → x < r → ∀ y, H.Adj x y → lo ≤ y ∧ y ≤ r := by
          intro x hx1 hx2 y hxy
          obtain ⟨hly, hyh⟩ := hbar x hx1 (hx2.trans hr_hi) y hxy
          refine ⟨hly, ?_⟩
          by_contra hgt
          exact hnc.not_adj_of_chord hadj_lor (Or.inr (lt_of_not_ge hgt)) ⟨hx1, hx2⟩ hxy.symm
        have hrem1_mem : ∀ v, v ∈ rest ↔ lo < v ∧ v < r ∧ H.Adj lo v := by
          intro v
          constructor
          · intro hv
            have h1' := (hrem_mem v).1 (List.mem_cons_of_mem _ hv)
            exact ⟨h1'.1, hr_gt_rest v hv, h1'.2.2⟩
          · rintro ⟨hv1, hv2, hadj⟩
            rcases List.mem_cons.1 ((hrem_mem v).2 ⟨hv1, hv2.trans hr_hi, hadj⟩) with rfl | hvr
            · exact (lt_irrefl _ hv2).elim
            · exact hvr
        have hbar2 : ∀ x, r < x → x < hi → ∀ y, H.Adj x y → r ≤ y ∧ y ≤ hi := by
          intro x hx1 hx2 y hxy
          obtain ⟨hly, hyh⟩ := hbar x (hlo_r.trans hx1) hx2 y hxy
          refine ⟨?_, hyh⟩
          by_contra hlt_y
          have hy_lt_r : y < r := lt_of_not_ge hlt_y
          by_cases hy_lo : y = lo
          · subst hy_lo
            have hx_mem := (hrem_mem x).2 ⟨hlo_r.trans hx1, hx2, hxy.symm⟩
            rcases List.mem_cons.1 hx_mem with rfl | hxr
            · exact lt_irrefl _ hx1
            · exact lt_asymm hx1 (hr_gt_rest x hxr)
          · have hlo_lt_y : lo < y := lt_of_le_of_ne hly (Ne.symm hy_lo)
            exact hnc.not_adj_of_chord hadj_lor (Or.inr hx1) ⟨hlo_lt_y, hy_lt_r⟩ hxy
        have hrev_r_le : ∀ y ∈ revR r, y ≤ hi := fun y hy =>
          (hbar r hlo_r hr_hi y ((hrev r).2 y |>.1 hy).2).2
        have hdrop := dropHeadGe_spec (hrev r).1 hrev_r_le
        have hrem2_mem : ∀ v,
            v ∈ dropHeadGe hi (revR r) ↔ r < v ∧ v < hi ∧ H.Adj r v := by
          intro v; rw [hdrop.2, (hrev r).2]; tauto
        have hih1 := ih lo r hlo_r (by have : r.val < hi.val := hr_hi; omega)
          rest hbar1 hrest_dec hrem1_mem
        have hih2 := ih r hi hr_hi (by have : lo.val < r.val := hlo_r; omega)
          (dropHeadGe hi (revR r)) hbar2 hdrop.1 hrem2_mem
        obtain ⟨hval1, hbag1, hsub1, hcard1, hsize1, htime1, hcov1⟩ := hih1
        obtain ⟨hval2, hbag2, hsub2, hcard2, hsize2, htime2, hcov2⟩ := hih2
        set T1 := (buildInterval revR d lo r hlo_r (by have : r.val < hi.val := hr_hi; omega)
          rest).ret
        set T2 := (buildInterval revR d r hi hr_hi (by have : lo.val < r.val := hlo_r; omega)
          (dropHeadGe hi (revR r))).ret
        simp only [buildInterval, dite_eq_right h1, dite_eq_left hr_pair, TimeM.ret_bind,
          TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hhi_not1 : hi ∉ T1.subtreeVerts := by
          rw [hsub1, mem_closedInterval]; intro ⟨_, h⟩; exact not_le_of_gt hr_hi h
        have hlo_not2 : lo ∉ T2.subtreeVerts := by
          rw [hsub2, mem_closedInterval]; intro ⟨h, _⟩; exact not_le_of_gt hlo_r h
        have hbag_eq : insert hi T1.bag = insert lo T2.bag := by
          rw [hbag1, hbag2]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hdisj : Disjoint (insert hi T1.subtreeVerts \ insert hi T1.bag)
            (insert lo T2.subtreeVerts) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_sdiff, hsub1, hbag1, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_insert, Finset.mem_singleton, mem_closedInterval] at hx1
          rw [hsub2, Finset.mem_insert, mem_closedInterval] at hx2
          rcases hx1.1 with rfl | ⟨hlo_x, hx_r⟩
          · exact hx1.2 (Or.inl rfl)
          · rcases hx2 with rfl | ⟨hr_x, _⟩
            · exact hx1.2 (Or.inr (Or.inl rfl))
            · exact hx1.2 (Or.inr (Or.inr (le_antisymm hx_r hr_x)))
        have hr_mem_bag : r ∈ insert hi T1.bag := by
          rw [hbag1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self r))
        have hbag_new : (insert hi T1.bag).erase r = {lo, hi} := by
          rw [hbag1]
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxr, rfl | rfl | rfl⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact (hxr rfl).elim
          · rintro (rfl | rfl)
            · exact ⟨ne_of_lt hlo_r, Or.inr (Or.inl rfl)⟩
            · exact ⟨(ne_of_lt hr_hi).symm, Or.inl rfl⟩
        have hsub_new : insert hi T1.subtreeVerts ∪ insert lo T2.subtreeVerts =
            closedInterval lo hi := by
          rw [hsub1, hsub2]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, mem_closedInterval]
          constructor
          · rintro ((rfl | ⟨h1', h2'⟩) | (rfl | ⟨h1', h2'⟩))
            · exact ⟨hlt.le, le_rfl⟩
            · exact ⟨h1', h2'.trans hr_hi.le⟩
            · exact ⟨le_rfl, hlt.le⟩
            · exact ⟨hlo_r.le.trans h1', h2'⟩
          · intro ⟨h1', h2'⟩
            rcases le_total x r with hxr | hrx
            · exact Or.inl (Or.inr ⟨h1', hxr⟩)
            · exact Or.inr (Or.inr ⟨hrx, h2'⟩)
        have hcard_ins1 : (insert hi T1.bag).card ≤ 3 := by
          rw [hbag1]
          calc
            (insert hi {lo, r} : Finset (Fin n)).card ≤ ({lo, r} : Finset (Fin n)).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        have hcard_ins2 : (insert lo T2.bag).card ≤ 3 := hbag_eq ▸ hcard_ins1
        have hcard_er : ((insert hi T1.bag).erase r).card ≤ 3 :=
          (Finset.card_erase_le).trans hcard_ins1
        refine ⟨⟨hr_mem_bag, hbag_eq, hdisj, ⟨hhi_not1, hval1⟩, ⟨hlo_not2, hval2⟩⟩,
          hbag_new, hsub_new, ?_, ?_, ?_, ?_⟩
        · change max ((insert hi T1.bag).erase r).card
              (max (insert hi T1.bag).card
                (max (max (insert hi T1.bag).card T1.maxBagCard)
                  (max (insert lo T2.bag).card T2.maxBagCard))) ≤ 3
          omega
        · simp only [NiceTree.size_forget, NiceTree.size_join, NiceTree.size_introduce]
          change T1.size + 1 + (T2.size + 1) + 1 + 1 ≤ _
          have hr_v : lo.val < r.val := hlo_r
          have hr_v2 : r.val < hi.val := hr_hi
          omega
        · have hr_v : lo.val < r.val := hlo_r
          have hr_v2 : r.val < hi.val := hr_hi
          omega
        · intro u v huv hlo_u hu_hi hlo_v hv_hi
          have hpair_cov : ∀ a b : Fin n, H.Adj a b → a < b → lo ≤ a → b ≤ hi →
              (NiceTree.forget r (NiceTree.join (NiceTree.introduce hi T1)
                (NiceTree.introduce lo T2))).CoversFinset {a, b} := by
            intro a b hab hlt_ab hlo_a hb_hi
            by_cases h12 : a = lo ∧ b = hi
            · rw [h12.1, h12.2]
              exact NiceTree.coversFinset_of_subset_bag (by simp [NiceTree.bag, hbag_new])
            · by_cases hbr : b ≤ r
              · exact Or.inr (Or.inr (Or.inl (Or.inr
                  (hcov1 a b hab hlo_a (hlt_ab.le.trans hbr) (hlo_a.trans hlt_ab.le) hbr))))
              · have hr_lt_b : r < b := lt_of_not_ge hbr
                by_cases hra : r ≤ a
                · exact Or.inr (Or.inr (Or.inr (Or.inr
                    (hcov2 a b hab hra (hlt_ab.le.trans hb_hi) hr_lt_b.le hb_hi))))
                · have ha_lt_r : a < r := lt_of_not_ge hra
                  by_cases ha_lo : a = lo
                  · subst ha_lo
                    have hb_lt_hi : b < hi := lt_of_le_of_ne hb_hi (fun h => h12 ⟨rfl, h⟩)
                    rcases List.mem_cons.1 ((hrem_mem b).2 ⟨hlt_ab, hb_lt_hi, hab⟩) with
                      rfl | hbr'
                    · exact (lt_irrefl _ hr_lt_b).elim
                    · exact (lt_asymm hr_lt_b (hr_gt_rest b hbr')).elim
                  · exact (hnc.not_adj_of_chord hadj_lor (Or.inr hr_lt_b)
                      ⟨lt_of_le_of_ne hlo_a (Ne.symm ha_lo), ha_lt_r⟩ hab.symm).elim
          rcases lt_trichotomy u v with hlt_uv | heq | hgt_uv
          · exact hpair_cov u v huv hlt_uv hlo_u hv_hi
          · exact (H.ne_of_adj huv heq).elim
          · rw [Finset.pair_comm]
            exact hpair_cov v u huv.symm hgt_uv hlo_v hu_hi

/-- Constructs a width-2 nice tree decomposition tree of size `≤ 7 n + 1` in `O(n)` time for any
plane one-page book embedding on `Fin n` given its decreasing right-neighbor lists `revR`. -/
def noncrossingNiceTree {n : ℕ} (revR : Fin n → List (Fin n)) :
    TimeM ℕ (SimpleGraph.NiceTree (Fin n)) :=
  match n with
  | 0 => do
    TimeM.tick 1
    pure .leaf
  | 1 => do
    TimeM.tick 2
    pure (.forget ⟨0, Nat.zero_lt_one⟩ (.introduce ⟨0, Nat.zero_lt_one⟩ .leaf))
  | m + 2 => do
    let lo : Fin (m + 2) := ⟨0, by omega⟩
    let hi : Fin (m + 2) := ⟨m + 1, by omega⟩
    let t0 ← buildInterval revR (m + 1) lo hi (by change 0 < m + 1; omega)
      (by change m + 1 - 0 ≤ m + 1; omega) (dropHeadGe hi (revR lo))
    TimeM.tick 2
    pure (.forget hi (.forget lo t0))

/-- Full specification of `noncrossingNiceTree`: yields a valid `H.NiceTreeDecomposition` of
width `≤ 2` (`maxBagCard ≤ 3`), size `≤ 7 n + 1`, and running time `≤ 7 n + 1`. -/
theorem noncrossingNiceTree_spec {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnc : IsPlaneOnePageEmbedding H) {revR : Fin n → List (Fin n)}
    (hrev : ∀ u, (revR u).Pairwise (· > ·) ∧ ∀ v, v ∈ revR u ↔ u < v ∧ H.Adj u v) :
    ∃ N : H.NiceTreeDecomposition,
      N.tree = (noncrossingNiceTree revR).ret ∧
      N.width ≤ 2 ∧
      N.tree.maxBagCard ≤ 3 ∧
      N.size ≤ 7 * n + 1 ∧
      (noncrossingNiceTree revR).time ≤ 7 * n + 1 := by
  cases n with
  | zero =>
    refine ⟨⟨.leaf, trivial, rfl, fun v => Fin.elim0 v, fun u _ _ => Fin.elim0 u⟩,
      rfl, by simp [NiceTreeDecomposition.width, NiceTree.width, NiceTree.maxBagCard],
      by simp [NiceTree.maxBagCard], by simp [NiceTreeDecomposition.size],
      by simp [noncrossingNiceTree]⟩
  | succ m =>
    cases m with
    | zero =>
      let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      let T : SimpleGraph.NiceTree (Fin 1) := .forget z (.introduce z .leaf)
      refine ⟨⟨T, ⟨by simp [NiceTree.bag], by simp [NiceTree.subtreeVerts], trivial⟩,
        by simp [T, NiceTree.bag], fun v => by
          have hv : v = z := Fin.ext (by omega)
          simp [T, NiceTree.subtreeVerts, hv],
        fun u v huv => (H.ne_of_adj huv (Fin.ext (by omega))).elim⟩,
        rfl,
        by simp [NiceTreeDecomposition.width, NiceTree.width, T, NiceTree.maxBagCard, NiceTree.bag],
        by simp [T, NiceTree.maxBagCard, NiceTree.bag],
        by simp [NiceTreeDecomposition.size, T],
        by simp [noncrossingNiceTree]⟩
    | succ m =>
      let lo : Fin (m + 2) := ⟨0, by omega⟩
      let hi : Fin (m + 2) := ⟨m + 1, by omega⟩
      have hbar0 : ∀ x : Fin (m + 2), lo < x → x < hi → ∀ y,
          H.Adj x y → lo ≤ y ∧ y ≤ hi :=
        fun _ _ _ y _ => ⟨Nat.zero_le _, Nat.le_of_lt_succ y.isLt⟩
      have hrev0_le : ∀ y ∈ revR lo, y ≤ hi := fun y _ => Nat.le_of_lt_succ y.isLt
      have hdrop0 := dropHeadGe_spec (hrev lo).1 hrev0_le
      have hrem0_mem : ∀ v,
          v ∈ dropHeadGe hi (revR lo) ↔ lo < v ∧ v < hi ∧ H.Adj lo v := by
        intro v; rw [hdrop0.2, (hrev lo).2]; tauto
      have hspec := buildInterval_spec hnc hrev (m + 1) lo hi (by change 0 < m + 1; omega)
        (by change m + 1 - 0 ≤ m + 1; omega) (dropHeadGe hi (revR lo)) hbar0 hdrop0.1 hrem0_mem
      obtain ⟨hval0, hbag0, hsub0, hcard0, hsize0, htime0, hcov0⟩ := hspec
      set t0 := (buildInterval revR (m + 1) lo hi (by change 0 < m + 1; omega)
        (by change m + 1 - 0 ≤ m + 1; omega) (dropHeadGe hi (revR lo))).ret
      let T : SimpleGraph.NiceTree (Fin (m + 2)) := .forget hi (.forget lo t0)
      have hlo_ne_hi : lo ≠ hi := by intro h; have := congrArg Fin.val h; simp [lo, hi] at this
      have hbag_er1 : t0.bag.erase lo = {hi} := by
        rw [hbag0]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxl, rfl | rfl⟩
          · exact (hxl rfl).elim
          · rfl
        · rintro rfl; exact ⟨hlo_ne_hi.symm, Or.inr rfl⟩
      have hbag_root : T.bag = ∅ := by
        simp [T, NiceTree.bag, hbag_er1]
      have hval : T.LocalValid := by
        refine ⟨by simp [NiceTree.bag, hbag_er1], ?_, hval0⟩
        rw [hbag0]; exact Finset.mem_insert_self _ _
      have hsub_all : ∀ v : Fin (m + 2), v ∈ T.subtreeVerts := fun v => by
        simp only [T, NiceTree.subtreeVerts, hsub0, mem_closedInterval, Fin.le_def, lo, hi]
        omega
      have hcov_all : ∀ ⦃u v : Fin (m + 2)⦄, H.Adj u v → T.CoversFinset {u, v} :=
        fun u v huv =>
        Or.inr (Or.inr (hcov0 u v huv (Nat.zero_le _) (Nat.le_of_lt_succ u.isLt)
          (Nat.zero_le _) (Nat.le_of_lt_succ v.isLt)))
      have hcard : T.maxBagCard ≤ 3 := by
        simp only [T, NiceTree.maxBagCard, NiceTree.bag, hbag_er1, Finset.erase_singleton,
          Finset.card_empty, Finset.card_singleton]
        omega
      have hsize : T.size ≤ 7 * (m + 2) + 1 := by
        simp only [T, NiceTree.size_forget]
        have : hi.val - lo.val = m + 1 := by simp [lo, hi]
        omega
      have htime : (noncrossingNiceTree revR).time ≤ 7 * (m + 2) + 1 := by
        change (buildInterval revR (m + 1) lo hi (by change 0 < m + 1; omega)
          (by change m + 1 - 0 ≤ m + 1; omega) (dropHeadGe hi (revR lo))).time + 2 ≤ _
        have : hi.val - lo.val = m + 1 := by simp [lo, hi]
        omega
      refine ⟨⟨T, hval, hbag_root, hsub_all, hcov_all⟩, rfl,
        (NiceTreeDecomposition.width_le_iff _).2 hcard, hcard, hsize, htime⟩

/-! ### 2. Linear-Time Construction on `G.dependentGraph` -/

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

private def filterDepRightRev [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) : List (Fin n) → List (Fin n) → TimeM ℕ (List (Fin n))
  | [], acc => pure acc
  | w :: rest, acc => do
    let isInd ← G.lookupLinkType aug u w
    if !isInd then
      filterDepRightRev aug u rest (w :: acc)
    else
      filterDepRightRev aug u rest acc

private lemma filterDepRightRev_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) (l acc : List (Fin n)) :
    (filterDepRightRev G aug u l acc).time = l.length := by
  induction l generalizing acc with
  | nil => simp [filterDepRightRev]
  | cons w rest ih =>
    simp only [filterDepRightRev, TimeM.time_bind, G.lookupLinkType_time, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private lemma filterDepRightRev_spec [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) (l acc : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hacc : acc.Pairwise (· > ·))
    (hsep : ∀ a ∈ acc, ∀ x ∈ l, a < x) :
    (filterDepRightRev G aug u l acc).ret.Pairwise (· > ·) ∧
    ∀ v, v ∈ (filterDepRightRev G aug u l acc).ret ↔
      v ∈ acc ∨ (v ∈ l ∧ (G.lookupLinkType aug u v).ret = false) := by
  induction l generalizing acc with
  | nil => simp [filterDepRightRev, hacc]
  | cons w rest ih =>
    obtain ⟨hw_lt, hrest_inc⟩ := List.pairwise_cons.1 hl
    have hsep_rest : ∀ a ∈ acc, ∀ x ∈ rest, a < x :=
      fun a ha x hx => hsep a ha x (List.mem_cons_of_mem _ hx)
    simp only [filterDepRightRev, TimeM.ret_bind]
    by_cases hdep : (!(G.lookupLinkType aug u w).ret) = true
    · rw [ite_eq_left hdep]
      have hw_false : (G.lookupLinkType aug u w).ret = false := by
        cases h : (G.lookupLinkType aug u w).ret
        · rfl
        · rw [h] at hdep; simp at hdep
      have hacc' : (w :: acc).Pairwise (· > ·) :=
        List.pairwise_cons.2 ⟨fun a ha => hsep a ha w List.mem_cons_self, hacc⟩
      have hsep' : ∀ a ∈ w :: acc, ∀ x ∈ rest, a < x := fun a ha x hx => by
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact hw_lt x hx
        · exact hsep_rest a ha' x hx
      obtain ⟨hdec, hmem⟩ := ih (w :: acc) hrest_inc hacc' hsep'
      refine ⟨hdec, fun v => ?_⟩
      rw [hmem]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | ha) | ⟨hr, hf⟩)
        · exact Or.inr ⟨Or.inl rfl, hw_false⟩
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hr, hf⟩
      · rintro (ha | ⟨rfl | hr, hf⟩)
        · exact Or.inl (Or.inr ha)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hr, hf⟩
    · rw [ite_eq_right hdep]
      have hw_true : (G.lookupLinkType aug u w).ret ≠ false := fun h => hdep (by simp [h])
      obtain ⟨hdec, hmem⟩ := ih acc hrest_inc hacc hsep_rest
      refine ⟨hdec, fun v => ?_⟩
      rw [hmem]
      simp only [List.mem_cons]
      constructor
      · rintro (ha | ⟨hr, hf⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hr, hf⟩
      · rintro (ha | ⟨rfl | hr, hf⟩)
        · exact Or.inl ha
        · exact (hw_true hf).elim
        · exact Or.inr ⟨hr, hf⟩

private def buildRevDepRightLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (k : ℕ) → k ≤ n → TimeM ℕ (Fin n → List (Fin n))
  | 0, _ => pure fun _ => []
  | k + 1, hk => do
    let prev ← buildRevDepRightLoop aug k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    let u : Fin n := ⟨k, hk⟩
    let rev ← G.filterDepRightRev aug u (G.rightNeighbors u) []
    pure fun x => if x = u then rev else prev x

/-- Builds the strictly decreasing right-neighbor lists of `G.dependentGraph` from an augmented
chart `aug` in `≤ n + 2 m` ticks. -/
def buildRevDepRight [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    TimeM ℕ (Fin n → List (Fin n)) :=
  G.buildRevDepRightLoop aug n le_rfl

/-- Time bound for `buildRevDepRight`: `≤ n + 2 * G.numEdges`. -/
lemma buildRevDepRight_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (G.buildRevDepRight aug).time ≤ n + 2 * G.numEdges := by
  have haux : ∀ k hk, (G.buildRevDepRightLoop aug k hk).time =
      k + ∑ j : Fin k, (G.rightNeighbors ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).length := by
    intro k
    induction k with
    | zero => intro _; simp [buildRevDepRightLoop]
    | succ k ih =>
      intro hk
      simp only [buildRevDepRightLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        G.filterDepRightRev_time, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]
      omega
  unfold buildRevDepRight
  rw [haux n le_rfl]
  have hsum : ∑ j : Fin n, (G.rightNeighbors ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).length ≤
      2 * G.numEdges := by
    calc
      ∑ j : Fin n, (G.rightNeighbors ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).length
          ≤ ∑ j : Fin n, G.graph.degree j :=
        Finset.sum_le_sum fun j _ => by
          have := G.length_left_add_right j; simpa using (by omega : (G.rightNeighbors j).length ≤
            G.graph.degree j)
      _ = 2 * G.numEdges := G.sum_degrees_eq_two_mul_numEdges
  omega

/-- Correctness of `buildRevDepRight`: produces strictly decreasing dependent right-neighbor lists.
-/
lemma buildRevDepRight_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (u : Fin n) :
    ((G.buildRevDepRight aug).ret u).Pairwise (· > ·) ∧
    ∀ v, v ∈ (G.buildRevDepRight aug).ret u ↔ u < v ∧ G.dependentGraph.Adj u v := by
  have hloop : ∀ k hk (x : Fin n), x.val < k →
      (G.buildRevDepRightLoop aug k hk).ret x =
        (G.filterDepRightRev aug x (G.rightNeighbors x) []).ret := by
    intro k
    induction k with
    | zero => intro _ _ hx; omega
    | succ k ih =>
      intro hk x hx
      simp only [buildRevDepRightLoop, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hxk : x = ⟨k, hk⟩
      · subst hxk; rw [ite_eq_left rfl]
      · rw [ite_eq_right hxk]
        have hx' : x.val < k := by
          have : x.val ≠ k := fun h => hxk (Fin.ext h); omega
        exact ih (Nat.le_of_succ_le hk) x hx'
  unfold buildRevDepRight
  rw [hloop n le_rfl u u.isLt]
  obtain ⟨hdec, hmem⟩ := G.filterDepRightRev_spec aug u (G.rightNeighbors u) []
    (G.pairwise_lt_rightNeighbors u) List.Pairwise.nil (fun _ h => by simp at h)
  refine ⟨hdec, fun v => ?_⟩
  rw [hmem]
  simp only [List.not_mem_nil, false_or, G.mem_rightNeighbors]
  constructor
  · rintro ⟨⟨huv, hadj⟩, hfalse⟩
    refine ⟨huv, (G.dependentGraph_adj_iff_not_indep huv).2 ⟨hadj, fun hind => ?_⟩⟩
    have htr := ((G.lookup_correct_and_const_time hc).1 u v huv hadj).1.2 hind
    rw [htr] at hfalse; cases hfalse
  · rintro ⟨huv, hdep⟩
    have hadj := G.dependentGraph_le hdep
    have hni := ((G.dependentGraph_adj_iff_not_indep huv).1 hdep).2
    refine ⟨⟨huv, hadj⟩, ?_⟩
    cases h : (G.lookupLinkType aug u v).ret
    · rfl
    · exact (hni (((G.lookup_correct_and_const_time hc).1 u v huv hadj).1.1 h)).elim

/-- Builds a width-2 nice tree decomposition tree of `G.dependentGraph` from an augmented chart
`aug` in `O(n + m)` time. -/
def dependentNiceTree [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    TimeM ℕ (SimpleGraph.NiceTree (Fin n)) := do
  let revR ← G.buildRevDepRight aug
  noncrossingNiceTree revR

/-- Existence and quantitative bounds of the width-2 nice tree decomposition built by
`dependentNiceTree`: width `≤ 2`, `maxBagCard ≤ 3`, size `≤ 7 n + 1`, and running time
`≤ 8 n + 2 m + 1`. -/
theorem dependentNiceTree_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) :
    ∃ N : G.dependentGraph.NiceTreeDecomposition,
      N.tree = (G.dependentNiceTree aug).ret ∧
      N.width ≤ 2 ∧
      N.tree.maxBagCard ≤ 3 ∧
      N.size ≤ 7 * n + 1 ∧
      (G.dependentNiceTree aug).time ≤ 8 * n + 2 * G.numEdges + 1 := by
  obtain ⟨N, htree, hw, hcard, hsize, htime⟩ :=
    noncrossingNiceTree_spec G.dependentGraph_isPlaneOnePageEmbedding (G.buildRevDepRight_spec hc)
  refine ⟨N, ?_, hw, hcard, hsize, ?_⟩
  · simpa [dependentNiceTree] using htree
  · simp only [dependentNiceTree, TimeM.time_bind]
    have hb := G.buildRevDepRight_time_le aug
    omega

end LinkedBarChart

end Papers.arxiv_2511_16812
