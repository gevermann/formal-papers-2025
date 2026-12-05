module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.LowDepthDiagCase1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Layer, Fanout, Stride-Loop, and Summation Lemmas for Case 3

This module provides reusable parallel `SUM_d` / `quditMul` layer builders, disjoint parallel
fanout trees, the `R`-iteration stride-and-undo loop, and projective-representative summation
identities used by Case 3 of low-depth diagonal unitary synthesis in `LowDepthDiag.lean`.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Parallel `SUM_d` and `quditMul` layer builders -/

private theorem foldl_update_apply_ld {α β : Type*} [DecidableEq α] :
    ∀ (L : List (α × β)) (f : α → β),
      (L.map Prod.fst).Nodup →
      ∀ (w : α),
        L.foldl (fun g p ↦ Function.update g p.1 p.2) f w =
          match L.find? (fun p ↦ decide (p.1 = w)) with
          | some p => p.2
          | none => f w
  | [], _, _, _ => by simp
  | (a, b) :: l, f, hnd, w => by
    have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    rw [List.foldl_cons, foldl_update_apply_ld l (Function.update f a b) hnd'.2 w]
    by_cases hwa : a = w
    · subst hwa
      have hnone : l.find? (fun p ↦ decide (p.1 = a)) = none := by
        rw [List.find?_eq_none]
        intro p hp; simp only [decide_eq_true_eq]
        intro hpa; exact hnd'.1 (List.mem_map.mpr ⟨p, hp, hpa⟩)
      simp [hnone]
    · simp [hwa, Ne.symm hwa]

private theorem foldl_sum_disjoint_ld {d n m : ℕ}
    (pairs : List (Fin (n + m) × Fin (n + m)))
    (hdisj : pairs.Pairwise fun p q ↦
      Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2})
    (st : Fin (n + m) → Fin n → ZMod d) :
    pairs.foldl (fun s p ↦ Function.update s p.2 (s p.2 + s p.1)) st =
      pairs.foldl (fun s p ↦ Function.update s p.2 (st p.2 + st p.1)) st := by
  induction pairs generalizing st with
  | nil => rfl
  | cons p ps ih =>
    have hpw := List.pairwise_cons.mp hdisj
    rw [List.foldl_cons, List.foldl_cons, ih hpw.2]
    have hcongr : ∀ (l : List (Fin (n + m) × Fin (n + m)))
        (s₁ s₂ init : Fin (n + m) → Fin n → ZMod d),
        (∀ q ∈ l, s₁ q.1 = s₂ q.1 ∧ s₁ q.2 = s₂ q.2) →
        l.foldl (fun s q ↦ Function.update s q.2 (s₁ q.2 + s₁ q.1)) init =
        l.foldl (fun s q ↦ Function.update s q.2 (s₂ q.2 + s₂ q.1)) init := by
      intro l; induction l with
      | nil => intro _ _ _ _; rfl
      | cons q qs ihq =>
        intro s₁ s₂ init hq
        have hq0 := hq q List.mem_cons_self
        rw [List.foldl_cons, List.foldl_cons, hq0.1, hq0.2]
        exact ihq s₁ s₂ _ fun r hr ↦ hq r (List.mem_cons_of_mem _ hr)
    refine hcongr ps _ st _ fun q hq ↦ ?_
    have hd := hpw.1 q hq
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton] at hd
    exact ⟨Function.update_of_ne (fun h ↦ hd (Or.inr rfl) (Or.inl h.symm)) _ _,
      Function.update_of_ne (fun h ↦ hd (Or.inr rfl) (Or.inr h.symm)) _ _⟩

private theorem foldl_sum_map_ld {α β : Type*} [DecidableEq α] [Add β]
    (l : List (α × α)) (ref init : α → β) :
    l.foldl (fun s p ↦ Function.update s p.2 (ref p.2 + ref p.1)) init =
      (l.map fun p ↦ (p.2, ref p.2 + ref p.1)).foldl
        (fun s q ↦ Function.update s q.1 q.2) init := by
  induction l generalizing init with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldl_cons]; exact ih _

/-- Parallel layer of `SUM_d` gates on a pairwise-disjoint list of `(ctrl, tgt)` wire pairs. -/
def sumLayerPairs {d N : ℕ} [NeZero d] (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise fun p q ↦ Disjoint ({p.1, p.2} : Finset (Fin N)) {q.1, q.2}) :
    QuditLayer d N :=
  ⟨pairs.attach.map fun ⟨p, hp⟩ ↦ QuditGate.sum p.1 p.2 (hne p hp), by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hdisj
    intro i j hi hj hij
    simpa only [List.getElem_attach, QuditGate.support_sum] using
      hdisj i j (by simpa using hi) (by simpa using hj) hij⟩

theorem size_sumLayerPairs {d N : ℕ} [NeZero d] (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise fun p q ↦ Disjoint ({p.1, p.2} : Finset (Fin N)) {q.1, q.2}) :
    QuditCircuit.size [sumLayerPairs (d := d) pairs hne hdisj] = pairs.length := by
  simp [sumLayerPairs]

theorem tracks_sumLayerPairs {d n m : ℕ} [NeZero d]
    (st : Fin (n + m) → Fin n → ZMod d)
    (pairs : List (Fin (n + m) × Fin (n + m)))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise fun p q ↦
      Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2}) :
    Tracks [sumLayerPairs pairs hne hdisj] st
      (fun w ↦ if h : ∃ p ∈ pairs, p.2 = w then st w + st h.choose.1 else st w) 0 := by
  classical
  have htr := tracks_sumLayer st pairs hne hdisj
  refine tracks_congr htr ?_ rfl
  rw [foldl_sum_disjoint_ld pairs hdisj st, foldl_sum_map_ld pairs st st]
  have hsnd_nd : (pairs.map Prod.snd).Nodup := by
    have hnd_p : pairs.Nodup :=
      hdisj.imp fun {p q} hdj heq ↦ by
        subst heq
        exact (Finset.disjoint_left.mp hdj) (Finset.mem_insert_self p.1 {p.2})
          (Finset.mem_insert_self p.1 {p.2})
    rw [List.nodup_map_iff_inj_on hnd_p]
    intro p hp q hq heq
    by_contra hne_pq
    have hpw := List.pairwise_iff_getElem.mp hdisj
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hne_pq (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (Finset.disjoint_left.mp (hpw i j hi hj hlt))
        (show pairs[j].2 ∈ ({pairs[i].1, pairs[i].2} : Finset _) by simp [heq]) (by simp)
    · exact (Finset.disjoint_left.mp (hpw j i hj hi hgt))
        (show pairs[j].2 ∈ ({pairs[j].1, pairs[j].2} : Finset _) by simp) (by simp [heq])
  have hfst_nd : ((pairs.map fun p ↦ (p.2, st p.2 + st p.1)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact hsnd_nd
  ext w j
  rw [foldl_update_apply_ld _ st hfst_nd w]
  cases hfind : (pairs.map fun p ↦ (p.2, st p.2 + st p.1)).find?
      (fun q ↦ decide (q.1 = w)) with
  | some q =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hqw : q.1 = w := by simpa using List.find?_some hfind
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    dsimp only at hqw ⊢; subst hqw
    have hex : ∃ p' ∈ pairs, p'.2 = p.2 := ⟨p, hp, rfl⟩
    have huniq : hex.choose = p := by
      have hp' := hex.choose_spec
      by_contra hne_p
      rcases List.getElem_of_mem hp'.1 with ⟨i, hi, hi_eq⟩
      rcases List.getElem_of_mem hp with ⟨k, hk, hk_eq⟩
      have hik : i ≠ k := fun h ↦ hne_p (by subst h; rw [← hi_eq, hk_eq])
      have hpw := List.pairwise_iff_getElem.mp hdisj
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · exact (Finset.disjoint_left.mp (hpw i k hi hk hlt))
          (show p.2 ∈ ({pairs[i].1, pairs[i].2} : Finset _) by simp [hi_eq, hp'.2])
          (by simp [hk_eq])
      · exact (Finset.disjoint_left.mp (hpw k i hk hi hgt))
          (show p.2 ∈ ({pairs[k].1, pairs[k].2} : Finset _) by simp [hk_eq])
          (by simp [hi_eq, hp'.2])
    simp only [hex, ↓reduceDIte, huniq]
  | none =>
    have hnot : ¬ ∃ p ∈ pairs, p.2 = w := by
      rintro ⟨p, hp, rfl⟩
      have hmem : (p.2, st p.2 + st p.1) ∈ pairs.map (fun q ↦ (q.2, st q.2 + st q.1)) :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      have hfalse := List.find?_eq_none.mp hfind _ hmem
      simp at hfalse
    simp only [hnot, ↓reduceDIte]

/-- Parallel layer of `quditMul` gates on a duplicate-free list of wires. -/
noncomputable def mulLayerWires {d N : ℕ} [NeZero d] (ws : List (Fin N)) (hnd : ws.Nodup)
    (c : Fin N → (ZMod d)ˣ) : QuditLayer d N :=
  ⟨ws.map fun w ↦ QuditGate.single w (quditMul (c w)), by
    rw [List.pairwise_map]; exact hnd.imp fun h ↦ by simp [h]⟩

theorem size_mulLayerWires {d N : ℕ} [NeZero d] (ws : List (Fin N)) (hnd : ws.Nodup)
    (c : Fin N → (ZMod d)ˣ) :
    QuditCircuit.size [mulLayerWires (d := d) ws hnd c] = ws.length := by
  simp [mulLayerWires]

theorem tracks_mulLayerWires {d n m : ℕ} [NeZero d]
    (st : Fin (n + m) → Fin n → ZMod d) (ws : List (Fin (n + m))) (hnd : ws.Nodup)
    (c : Fin (n + m) → (ZMod d)ˣ) :
    Tracks [mulLayerWires ws hnd c] st
      (fun w ↦ if w ∈ ws then (c w : ZMod d) • st w else st w) 0 := by
  have htr := tracks_mulLayer st ws hnd c
  refine tracks_congr htr ?_ rfl
  have hfold : ∀ (l : List (Fin (n + m))) (hl : l.Nodup) (s : Fin (n + m) → Fin n → ZMod d),
      l.foldl (fun g w ↦ Function.update g w ((c w : ZMod d) • g w)) s =
        fun w ↦ if w ∈ l then (c w : ZMod d) • s w else s w := by
    intro l; induction l with
    | nil => intro _ s; ext w j; simp
    | cons a as ih =>
      intro hl s
      have hl' := List.nodup_cons.mp hl
      rw [List.foldl_cons, ih hl'.2]
      ext w j
      by_cases hwa : w = a
      · subst hwa; simp [hl'.1]
      · simp [hwa]
  exact hfold ws hnd st

/-- Parallel combination of disjoint `fanoutTree`s over a finite index type `ι`. -/
theorem exists_parallel_fanout {ι : Type*} [Fintype ι]
    {d n m : ℕ} [NeZero d] (src : ι → Fin (n + m)) (dsts : ι → List (Fin (n + m)))
    (hsrc : ∀ i, src i ∉ dsts i) (hnd : ∀ i, (dsts i).Nodup)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (insert (src i) (dsts i).toFinset) (insert (src j) (dsts j).toFinset))
    (D : ℕ) (hD : ∀ i, Nat.clog 2 ((dsts i).length + 1) ≤ D) :
    ∃ C : QuditCircuit d (n + m),
      QuditCircuit.depth C ≤ D ∧
      QuditCircuit.size C = ∑ i : ι, (dsts i).length ∧
      ∀ st : Fin (n + m) → Fin n → ZMod d,
        (∀ i, ∀ w ∈ dsts i, st w = 0) →
        Tracks C st (fun w ↦ if h : ∃ i : ι, w ∈ dsts i then st (src h.choose) else st w) 0 := by
  classical
  let L : List ι := (Finset.univ : Finset ι).toList
  have hLnd : L.Nodup := Finset.nodup_toList _
  let S : ι → Finset (Fin (n + m)) := fun i ↦ insert (src i) (dsts i).toFinset
  let Cfun : ι → QuditCircuit d (n + m) := fun i ↦ fanoutTree (src i) (dsts i) (hsrc i) (hnd i)
  have hsupp : ∀ i ∈ L, SupportIn (S i) (Cfun i) := fun i _ ↦
    supportIn_fanoutTree (src i) (dsts i) (hsrc i) (hnd i)
  have hpw : L.Pairwise fun i j ↦ Disjoint (S i) (S j) := hLnd.imp fun hne ↦ hdisj _ _ hne
  let C := (parallelCombineWithSupp L S Cfun hsupp hpw).1
  refine ⟨C, ?_, ?_, ?_⟩
  · exact depth_parallelCombineWithSupp_le L S Cfun hsupp hpw D fun i _ ↦
      le_trans (depth_fanoutTree_le _ _ _ _) (hD i)
  · rw [size_parallelCombineWithSupp]
    have hmap : L.map (fun i ↦ QuditCircuit.size (Cfun i)) = L.map (fun i ↦ (dsts i).length) :=
      List.map_congr_left fun i _ ↦ size_fanoutTree _ _ _ _
    rw [hmap, ← List.sum_toFinset _ hLnd]
    have hto : L.toFinset = Finset.univ := by ext i; simp [L]
    rw [hto]
  · intro st hzero
    have hseq : ∀ (l : List ι) (hl : l.Nodup) (s : Fin (n + m) → Fin n → ZMod d),
        (∀ i ∈ l, s (src i) = st (src i) ∧ ∀ w ∈ dsts i, s w = 0) →
        Tracks (l.flatMap Cfun) s
          (fun w ↦ if h : ∃ i ∈ l, w ∈ dsts i then st (src h.choose) else s w) 0 := by
      intro l; induction l with
      | nil =>
        intro _ s _
        refine tracks_congr (tracks_nil s) ?_ rfl
        ext w j; simp
      | cons a as ih =>
        intro hl s hs
        have hl' := List.nodup_cons.mp hl
        have ha := hs a List.mem_cons_self
        rw [List.flatMap_cons]
        have hstep := tracks_fanoutTree (src a) (dsts a) (hsrc a) (hnd a) s ha.2
        let s1 := fun w ↦ if w ∈ dsts a then s (src a) else s w
        have hs1 : ∀ i ∈ as, s1 (src i) = st (src i) ∧ ∀ w ∈ dsts i, s1 w = 0 := fun i hi ↦ by
          have hia : i ≠ a := fun h ↦ hl'.1 (h ▸ hi)
          have hdj := Finset.disjoint_left.mp (hdisj i a hia)
          have hsrc_not : src i ∉ dsts a := fun hm ↦
            hdj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm))
          have hi_st := hs i (List.mem_cons_of_mem _ hi)
          refine ⟨by simp [s1, hsrc_not, hi_st.1], fun w hw ↦ ?_⟩
          have hw_not : w ∉ dsts a := fun hm ↦
            hdj (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw))
              (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm))
          simp [s1, hw_not, hi_st.2 w hw]
        refine tracks_congr (tracks_append hstep (ih hl'.2 s1 hs1)) ?_ (by simp)
        ext w j
        by_cases h1 : ∃ i ∈ as, w ∈ dsts i
        · have h2 : ∃ i ∈ a :: as, w ∈ dsts i :=
            ⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec.1, h1.choose_spec.2⟩
          have hch : h2.choose = h1.choose := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj _ _ hne)
              (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2.choose_spec.2))
              (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1.choose_spec.2))
          simp only [h1, h2, ↓reduceDIte, hch]
        · by_cases ha_w : w ∈ dsts a
          · have h2 : ∃ i ∈ a :: as, w ∈ dsts i := ⟨a, List.mem_cons_self, ha_w⟩
            have hch : h2.choose = a := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj _ _ hne)
                (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2.choose_spec.2))
                (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha_w))
            simp only [h1, h2, ↓reduceDIte, s1, ha_w, ↓reduceIte, ha.1, hch]
          · have h2 : ¬ ∃ i ∈ a :: as, w ∈ dsts i := by
              rintro ⟨i, hi, hw⟩
              rcases List.mem_cons.mp hi with rfl | hi'
              · exact ha_w hw
              · exact h1 ⟨i, hi', hw⟩
            simp only [h1, h2, ↓reduceDIte, s1, ha_w, ↓reduceIte]
    have htr := tracks_of_eval_eq (eval_parallelCombineWithSupp_eq_flatMap L S Cfun hsupp hpw).symm
      (hseq L hLnd st fun i _ ↦ ⟨rfl, hzero i⟩)
    refine tracks_congr htr ?_ rfl
    ext w j
    have heq : (∃ i ∈ L, w ∈ dsts i) ↔ (∃ i : ι, w ∈ dsts i) :=
      ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), hi⟩⟩
    by_cases h1 : ∃ i ∈ L, w ∈ dsts i
    · have h2 := heq.mp h1
      have hch : h1.choose = h2.choose := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj _ _ hne)
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1.choose_spec.2))
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2.choose_spec))
      simp only [h1, h2, ↓reduceDIte, hch]
    · have h2 : ¬ ∃ i : ι, w ∈ dsts i := fun h ↦ h1 (heq.mpr h)
      simp only [h1, h2, ↓reduceDIte]

/-! ### 2. Modular stride, `ZMod d` summation, and 3-block vector identities -/

theorem zmod_natCast_ne_zero {d a : ℕ} (ha1 : 1 ≤ a) (had : a < d) :
    (a : ZMod d) ≠ 0 := by
  intro h
  have hdvd : d ∣ a := (ZMod.natCast_eq_zero_iff a d).mp h
  have hle : d ≤ a := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Stride summation over `Fin R × Fin q` covering `0..d-1` (`1 ≤ q`, `d ≤ R * q`). -/
theorem sum_tj_lt_eq {d q R : ℕ} [NeZero d] (hq : 1 ≤ q) (hRq : d ≤ R * q) (F : ZMod d → ℝ) :
    (∑ t : Fin R, ∑ j : Fin q,
      if t.1 * q + j.1 < d then F ((t.1 * q + j.1 : ℕ) : ZMod d) else 0) =
      ∑ a : ZMod d, F a := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ ((p.1.1 * q + p.2.1 : ℕ) : ZMod d))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 : p₁.1.1 * q + p₁.2.1 < d := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1.1 * q + p₂.2.1 < d := (Finset.mem_filter.mp hp₂).2
    have hv : p₁.1.1 * q + p₁.2.1 = p₂.1.1 * q + p₂.2.1 := by
      have hval := congr_arg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    have hq_eq : p₁.1.1 = p₂.1.1 := by
      have hdiv1 : (p₁.1.1 * q + p₁.2.1) / q = p₁.1.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt p₁.2.2, zero_add]
      have hdiv2 : (p₂.1.1 * q + p₂.2.1) / q = p₂.1.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt p₂.2.2, zero_add]
      rw [← hdiv1, hv, hdiv2]
    exact Prod.ext (Fin.ext hq_eq) (Fin.ext (by nlinarith))
  · intro a _
    have ha : a.val < d := a.val_lt
    have ht_lt : a.val / q < R := by
      by_contra hge; push Not at hge
      have h1 : R * q ≤ (a.val / q) * q := Nat.mul_le_mul_right q hge
      have h2 : (a.val / q) * q ≤ a.val := Nat.div_mul_le_self _ _
      omega
    refine ⟨(⟨a.val / q, ht_lt⟩, ⟨a.val % q, Nat.mod_lt _ (by omega)⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; rw [mul_comm, Nat.div_add_mod]; exact ha⟩, ?_⟩
    dsimp only; rw [mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Singleton stride summation picking out `t * q + j = 1` (`1 ≤ q`, `2 ≤ R * q`). -/
theorem sum_tj_eq_one {q R : ℕ} (hq : 1 ≤ q) (hRq : 2 ≤ R * q) (F : ℝ) :
    (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 = 1 then F else 0) = F := by
  have ht1 : 1 / q < R := by
    by_contra hge; push Not at hge
    have h1 : R * q ≤ (1 / q) * q := Nat.mul_le_mul_right q hge
    have h2 : (1 / q) * q ≤ 1 := Nat.div_mul_le_self _ _
    omega
  rw [← Finset.sum_product']
  rw [Finset.sum_eq_single ((⟨1 / q, ht1⟩ : Fin R), (⟨1 % q, Nat.mod_lt 1 (by omega)⟩ : Fin q))]
  · simp only [show 1 / q * q + 1 % q = 1 by rw [mul_comm, Nat.div_add_mod], ↓reduceIte]
  · intro p _ hp
    have hne : p.1.1 * q + p.2.1 ≠ 1 := fun h1 ↦ hp (by
      have hdiv : (p.1.1 * q + p.2.1) / q = p.1.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt p.2.2, zero_add]
      have hmod : (p.1.1 * q + p.2.1) % q = p.2.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2]
      exact Prod.ext (Fin.ext (by rw [← hdiv, h1])) (Fin.ext (by rw [← hmod, h1])))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Combine prefix `c : Fin k₀ → ZMod d`, middle digit `a : ZMod d`, and block `u : Fin s → ZMod d`
(`k₀ + 1 + s = n - 1`, leaving coordinate `n - 1` equal to `0`). -/
def case3VecMid {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n)
    (c : Fin k₀ → ZMod d) (a : ZMod d) (u : Fin s → ZMod d) : Fin n → ZMod d :=
  padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c a) +
    ∑ i : Fin s, u i • Pi.single ⟨k₀ + 1 + i.1, by omega⟩ 1

/-- Same as `case3VecMid` with `1` in coordinate `n - 1`. -/
def case3VecHi {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n)
    (c : Fin k₀ → ZMod d) (a : ZMod d) (u : Fin s → ZMod d) : Fin n → ZMod d :=
  case3VecMid hks hn c a u + Pi.single ⟨n - 1, by omega⟩ 1

theorem case3VecMid_eq {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n)
    (c : Fin k₀ → ZMod d) (a : ZMod d) (u : Fin s → ZMod d) :
    case3VecMid hks hn c a u =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c a) +
        ∑ i : Fin s, u i • Pi.single ⟨k₀ + 1 + i.1, by omega⟩ 1 := by
  simp only [case3VecMid]

theorem case3VecHi_eq {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n)
    (c : Fin k₀ → ZMod d) (a : ZMod d) (u : Fin s → ZMod d) :
    case3VecHi hks hn c a u =
      case3VecMid hks hn c a u + Pi.single ⟨n - 1, by omega⟩ 1 := by
  simp only [case3VecHi]

theorem case3VecMid_apply {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n)
    (c : Fin k₀ → ZMod d) (a : ZMod d) (u : Fin s → ZMod d) (j : Fin n) :
    case3VecMid hks hn c a u j =
      if h1 : j.1 < k₀ then c ⟨j.1, h1⟩
      else if _h0 : j.1 = k₀ then a
      else if h2 : j.1 < n - 1 then u ⟨j.1 - (k₀ + 1), by omega⟩
      else 0 := by
  simp only [case3VecMid, Pi.add_apply, padPrefix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hj1 : j.1 < k₀
  · have hsum0 : ∑ i : Fin s, u i * (if j = ⟨k₀ + 1 + i.1, by omega⟩ then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : j ≠ ⟨k₀ + 1 + i.1, by omega⟩ := fun h ↦ by
          have hv := congr_arg Fin.val h; dsimp only at hv; omega
        simp [hne]
    simp only [hj1, show j.1 < k₀ + 1 by omega, ↓reduceDIte, hsum0, add_zero]
    rw [show (⟨j.1, by omega⟩ : Fin (k₀ + 1)) = (⟨j.1, hj1⟩ : Fin k₀).castSucc from rfl,
      Fin.snoc_castSucc]
  · by_cases hje : j.1 = k₀
    · have hsum0 : ∑ i : Fin s, u i * (if j = ⟨k₀ + 1 + i.1, by omega⟩ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : j ≠ ⟨k₀ + 1 + i.1, by omega⟩ := fun h ↦ by
            have hv := congr_arg Fin.val h; dsimp only at hv; omega
          simp [hne]
      simp only [hje, lt_add_one, lt_self_iff_false, ↓reduceDIte, hsum0, add_zero]
      exact Fin.snoc_last (α := fun _ ↦ ZMod d) a c
    · by_cases hj2 : j.1 < n - 1
      · simp only [hj1, hje, hj2, show ¬ j.1 < k₀ + 1 by omega, ↓reduceDIte, zero_add]
        let i0 : Fin s := ⟨j.1 - (k₀ + 1), by omega⟩
        rw [Finset.sum_eq_single i0]
        · have heq : j = ⟨k₀ + 1 + i0.1, by omega⟩ := Fin.ext (by dsimp [i0]; omega)
          simp [heq]
        · intro i _ hi
          have hne : j ≠ ⟨k₀ + 1 + i.1, by omega⟩ := fun h ↦ hi (Fin.ext (by
            have hv := congr_arg Fin.val h; dsimp [i0] at hv ⊢; omega))
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hj1, hje, hj2, show ¬ j.1 < k₀ + 1 by omega, ↓reduceDIte, zero_add]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : j ≠ ⟨k₀ + 1 + i.1, by omega⟩ := fun h ↦ by
            have hv := congr_arg Fin.val h; dsimp only at hv; omega
          simp [hne]

theorem case3VecMid_injective {d n k₀ s : ℕ} (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n) :
    Function.Injective
      (fun p : ((Fin k₀ → ZMod d) × ZMod d) × (Fin s → ZMod d) ↦
        case3VecMid hks hn p.1.1 p.1.2 p.2) := by
  rintro ⟨⟨c₁, a₁⟩, u₁⟩ ⟨⟨c₂, a₂⟩, u₂⟩ h
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) (funext fun i ↦ ?_)
  · have hi := congr_fun h ⟨i.1, by omega⟩
    simpa [case3VecMid_apply, i.2] using hi
  · have hk := congr_fun h ⟨k₀, by omega⟩
    simpa [case3VecMid_apply] using hk
  · have hi := congr_fun h ⟨k₀ + 1 + i.1, by omega⟩
    simp only [case3VecMid_apply, show ¬ k₀ + 1 + i.1 < k₀ by omega,
      show k₀ + 1 + i.1 ≠ k₀ by omega, show k₀ + 1 + i.1 < n - 1 by omega, ↓reduceDIte] at hi
    have hidx : (⟨k₀ + 1 + i.1 - (k₀ + 1), by omega⟩ : Fin s) = i :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at hi

/-- Summation bijection covering `projRepsAt d n (k₀ + 1 + r)` (`r : Fin s`) via `case3VecMid`. -/
theorem sum_case3VecMid_projReps {d n k₀ s : ℕ} [NeZero d] (hd : 1 < d)
    (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n) (F : (Fin n → ZMod d) → ℝ) :
    (∑ c : Fin k₀ → ZMod d, ∑ a : ZMod d, ∑ u ∈ projReps d s, F (case3VecMid hks hn c a u)) =
      ∑ r : Fin s, ∑ v ∈ projRepsAt d n ⟨k₀ + 1 + r.1, by omega⟩, F v := by
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  rw [projReps_eq_biUnion_projRepsAt d s,
    Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d s hd)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun (p : (Fin s → ZMod d) × ((Fin k₀ → ZMod d) × ZMod d)) _ ↦
      case3VecMid hks hn p.2.1 p.2.2 p.1)
    (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ by
      have hEq := case3VecMid_injective hks hn (a₁ := (p₁.2, p₁.1)) (a₂ := (p₂.2, p₂.1)) h
      exact Prod.ext (congr_arg Prod.snd hEq) (congr_arg Prod.fst hEq))
    (fun v hv ↦ ?_)
    (fun _ _ ↦ rfl)
  · rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
    rw [mem_projRepsAt] at hp1 ⊢
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [case3VecMid_apply, show ¬ k₀ + 1 + r.1 < k₀ by omega,
        show k₀ + 1 + r.1 ≠ k₀ by omega, show k₀ + 1 + r.1 < n - 1 by omega, ↓reduceDIte]
      have hidx : (⟨k₀ + 1 + r.1 - (k₀ + 1), by omega⟩ : Fin s) = r :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hp1.1
    · have hgt : k₀ + 1 + r.1 < j.1 := hj
      simp only [case3VecMid_apply, show ¬ j.1 < k₀ by omega, show j.1 ≠ k₀ by omega, ↓reduceDIte]
      split_ifs with hlt
      · exact hp1.2 ⟨j.1 - (k₀ + 1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      · rfl
  · rw [mem_projRepsAt] at hv
    let c : Fin k₀ → ZMod d := fun i ↦ v ⟨i.1, by omega⟩
    let a : ZMod d := v ⟨k₀, by omega⟩
    let u : Fin s → ZMod d := fun i ↦ v ⟨k₀ + 1 + i.1, by omega⟩
    refine ⟨(u, (c, a)), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · rw [mem_projRepsAt]
      exact ⟨hv.1, fun j hj ↦ hv.2 ⟨k₀ + 1 + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by
        have : r.1 < j.1 := hj; omega))⟩
    · ext j; rw [case3VecMid_apply]
      by_cases h1 : j.1 < k₀
      · simp only [h1, ↓reduceDIte, c]
      · by_cases h2 : j.1 = k₀
        · have hj_eq : (⟨k₀, by omega⟩ : Fin n) = j := Fin.ext h2.symm
          simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte, a, hj_eq]
        · by_cases h3 : j.1 < n - 1
          · simp only [h1, h2, h3, ↓reduceDIte, u]; congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, h3, ↓reduceDIte]
            exact (hv.2 j (Fin.mk_lt_mk.mpr (by omega))).symm

/-- Summation bijection covering `projRepsAt d n (n - 1)` via `case3VecHi`. -/
theorem sum_case3VecHi_all {d n k₀ s : ℕ} [NeZero d]
    (hks : k₀ + 1 + s = n - 1) (hn : 2 ≤ n) (F : (Fin n → ZMod d) → ℝ) :
    (∑ c : Fin k₀ → ZMod d, ∑ a : ZMod d, ∑ u : Fin s → ZMod d, F (case3VecHi hks hn c a u)) =
      ∑ v ∈ projRepsAt d n ⟨n - 1, by omega⟩, F v := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_bij
    (fun (p : ((Fin k₀ → ZMod d) × ZMod d) × (Fin s → ZMod d)) _ ↦
      case3VecHi hks hn p.1.1 p.1.2 p.2)
    (fun p _ ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ case3VecMid_injective hks hn (add_right_cancel h))
    (fun v hv ↦ ?_)
    (fun _ _ ↦ rfl)
  · rw [mem_projRepsAt]
    refine ⟨?_, fun j hj ↦ absurd hj (not_lt.mpr (Nat.le_sub_one_of_lt j.2))⟩
    simp only [case3VecHi, Pi.add_apply, case3VecMid_apply, show ¬ n - 1 < k₀ by omega,
      show n - 1 ≠ k₀ by omega, show ¬ n - 1 < n - 1 by omega, ↓reduceDIte,
      Pi.single_eq_same, zero_add]
  · rw [mem_projRepsAt] at hv
    let c : Fin k₀ → ZMod d := fun i ↦ v ⟨i.1, by omega⟩
    let a : ZMod d := v ⟨k₀, by omega⟩
    let u : Fin s → ZMod d := fun i ↦ v ⟨k₀ + 1 + i.1, by omega⟩
    refine ⟨((c, a), u), Finset.mem_univ _, ?_⟩
    ext j
    simp only [case3VecHi, Pi.add_apply, case3VecMid_apply, Pi.single_apply]
    by_cases h1 : j.1 < k₀
    · have hne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have hv' := congr_arg Fin.val h; dsimp only at hv'; omega
      simp only [h1, ↓reduceDIte, hne, ↓reduceIte, add_zero, c]
    · by_cases h2 : j.1 = k₀
      · have hne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have hv' := congr_arg Fin.val h; dsimp only at hv'; omega
        have hj_eq : (⟨k₀, by omega⟩ : Fin n) = j := Fin.ext h2.symm
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte, hne, ↓reduceIte, add_zero, a, hj_eq]
      · by_cases h3 : j.1 < n - 1
        · have hne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
            have hv' := congr_arg Fin.val h; dsimp only at hv'; omega
          simp only [h1, h2, h3, ↓reduceDIte, hne, ↓reduceIte, add_zero, u]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hje : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [h1, h2, h3, ↓reduceDIte]
          simp only [hje, ↓reduceIte, zero_add, hv.1]

/-! ### 3. Generic `R`-iteration stride-and-undo loop for Case 3 -/

/-- Run `R` iterations of a strided body circuit `Cbody t`, stepping `tgtWire p` by `+ q • e_{k₀}`
after each iteration and undoing the net `+ (R * q) • e_{k₀}` shift in `≤ 3` layers (`≤ 3 * P`
gates). -/
theorem exists_case3_stride_loop {d n m k₀ q P R : ℕ} [Fact (Nat.Prime d)]
    (hk₀ : k₀ + 1 ≤ n)
    (eIdx : ((Fin k₀ → ZMod d) × Fin q) ≃ Fin P)
    (copyK0 tgtWire : ((Fin k₀ → ZMod d) × Fin q) → Fin (n + m))
    (hcopyK0_inj : Function.Injective copyK0)
    (htgt_inj : Function.Injective tgtWire)
    (hdisj_kt : ∀ p₁ p₂, copyK0 p₁ ≠ tgtWire p₂)
    (stB : Fin (n + m) → Fin n → ZMod d)
    (hB_tgt : ∀ p, stB (tgtWire p) =
      padPrefix hk₀ (Fin.snoc p.1 (p.2.1 : ZMod d)))
    (hB_k0 : ∀ p, stB (copyK0 p) = (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1)
    (Dbody Zbody : ℕ)
    (Cbody : Fin R → QuditCircuit d (n + m))
    (phBody : Fin R → (Fin n → ZMod d) → ℝ)
    (hDb : ∀ t : Fin R, QuditCircuit.depth (Cbody t) ≤ Dbody)
    (hZb : ∀ t : Fin R, QuditCircuit.size (Cbody t) ≤ Zbody)
    (hTb : ∀ t : Fin R,
      let stAt : ℕ → Fin (n + m) → Fin n → ZMod d := fun s w ↦
        if h : ∃ p, tgtWire p = w then
          padPrefix hk₀ (Fin.snoc h.choose.1 ((s * q + h.choose.2.1 : ℕ) : ZMod d))
        else stB w
      Tracks (Cbody t) (stAt t.1) (stAt t.1) (phBody t)) :
    ∃ Cloop : QuditCircuit d (n + m),
      QuditCircuit.depth Cloop ≤ R * (Dbody + 1) + 3 ∧
      QuditCircuit.size Cloop ≤ R * (Zbody + P) + 3 * P ∧
      Tracks Cloop stB stB (fun x ↦ ∑ t : Fin R, phBody t x) := by
  classical
  let Idx := (Fin k₀ → ZMod d) × Fin q
  have hcardIdx : Fintype.card Idx = P := by
    rw [Fintype.card_congr eIdx, Fintype.card_fin]
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  have hidx_nd : idxList.Nodup := Finset.nodup_toList _
  have hlen_idx : idxList.length = P := by
    rw [Finset.length_toList, Finset.card_univ, hcardIdx]
  let copyK0Wires : List (Fin (n + m)) := idxList.map copyK0
  have hcopyK0_nd : copyK0Wires.Nodup := hidx_nd.map hcopyK0_inj
  let stepPairs : List (Fin (n + m) × Fin (n + m)) := idxList.map fun p ↦ (copyK0 p, tgtWire p)
  have hstep_ne : ∀ pq ∈ stepPairs, pq.1 ≠ pq.2 := fun pq hpq ↦ by
    rcases List.mem_map.mp hpq with ⟨p, _, rfl⟩; exact hdisj_kt p p
  have hstep_disj : stepPairs.Pairwise fun p₁ p₂ ↦
      Disjoint ({p₁.1, p₁.2} : Finset (Fin (n + m))) {p₂.1, p₂.2} := by
    rw [List.pairwise_map]
    refine hidx_nd.imp fun {p₁ p₂} hne ↦ ?_
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hne (hcopyK0_inj (h1.symm.trans h2))
    · exact hdisj_kt p₁ p₂ (h1.symm.trans h2)
    · exact hdisj_kt p₂ p₁ (h2.symm.trans h1)
    · exact hne (htgt_inj (h1.symm.trans h2))
  let Lstep := sumLayerPairs (d := d) stepPairs hstep_ne hstep_disj
  have hLstep_size : QuditCircuit.size [Lstep] = P := by
    rw [size_sumLayerPairs]; simp [stepPairs, hlen_idx]
  let stAt : ℕ → Fin (n + m) → Fin n → ZMod d := fun s w ↦
    if h : ∃ p : Idx, tgtWire p = w then
      padPrefix hk₀ (Fin.snoc h.choose.1 ((s * q + h.choose.2.1 : ℕ) : ZMod d))
    else stB w
  have hst0 : stAt 0 = stB := by
    ext w j; simp only [stAt]
    by_cases h : ∃ p : Idx, tgtWire p = w
    · rcases h with ⟨p, rfl⟩
      have hex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
      have hch : hex.choose = p := htgt_inj hex.choose_spec
      simp only [hex, ↓reduceDIte, hch, zero_mul, zero_add, hB_tgt]
    · simp only [h, ↓reduceDIte]
  have hLstep_tr : ∀ t : ℕ, Tracks [Lstep] (stAt t) (stAt (t + 1)) 0 := fun t ↦ by
    refine tracks_congr (tracks_sumLayerPairs (stAt t) stepPairs hstep_ne hstep_disj) ?_ rfl
    ext w j
    by_cases h : ∃ p : Idx, tgtWire p = w
    · rcases h with ⟨p, rfl⟩
      have htg : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
      have htg_ch : htg.choose = p := htgt_inj htg.choose_spec
      have hp_ex : ∃ pq ∈ stepPairs, pq.2 = tgtWire p :=
        ⟨(copyK0 p, tgtWire p), List.mem_map.mpr ⟨p,
          Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
      have hp_ch : hp_ex.choose = (copyK0 p, tgtWire p) := by
        rcases List.mem_map.mp hp_ex.choose_spec.1 with ⟨p', _, hp'_eq⟩
        have hpeq : p' = p := htgt_inj (by
          have h2 := congr_arg Prod.snd hp'_eq; exact h2.trans hp_ex.choose_spec.2)
        rw [← hp'_eq, hpeq]
      have hcp_not_tg : ¬ ∃ p' : Idx, tgtWire p' = copyK0 p := by
        rintro ⟨p', heq⟩; exact hdisj_kt p p' heq.symm
      simp only [hp_ex, ↓reduceDIte, hp_ch, stAt, htg, htg_ch, hcp_not_tg, hB_k0, padPrefix_snoc,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
      have hcast : (((t + 1) * q + p.2.1 : ℕ) : ZMod d) =
          ((t * q + p.2.1 : ℕ) : ZMod d) + (q : ZMod d) := by push_cast; ring
      rw [hcast, add_mul]
    · have hnot_p : ¬ ∃ pq ∈ stepPairs, pq.2 = w := by
        rintro ⟨pq, hpq, h2eq⟩; rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact h ⟨p', h2eq⟩
      simp only [hnot_p, ↓reduceDIte, stAt, h]
  have hiter : ∀ r : ℕ, (hr : r ≤ R) →
      ∃ Cr : QuditCircuit d (n + m),
        QuditCircuit.depth Cr ≤ r * (Dbody + 1) ∧
        QuditCircuit.size Cr ≤ r * (Zbody + P) ∧
        Tracks Cr (stAt 0) (stAt r) (fun x ↦ ∑ t : Fin r, phBody ⟨t.1, by omega⟩ x) := by
    intro r; induction r with
    | zero =>
      intro _; exact ⟨[], by simp, by simp, tracks_congr (tracks_nil _) rfl (by ext x; simp)⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨Cprev, hDp, hZp, hTp⟩
      let tR : Fin R := ⟨r, by omega⟩
      refine ⟨Cprev ++ Cbody tR ++ [Lstep], ?_, ?_, ?_⟩
      · simp only [QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
        have := hDb tR
        have hmul : (r + 1) * (Dbody + 1) = r * (Dbody + 1) + Dbody + 1 := by ring
        omega
      · simp only [QuditCircuit.size_append, hLstep_size]
        have := hZb tR
        have hmul : (r + 1) * (Zbody + P) = r * (Zbody + P) + Zbody + P := by ring
        omega
      · refine tracks_congr (tracks_append (tracks_append hTp (hTb tR)) (hLstep_tr r)) rfl ?_
        ext x
        simp only [Pi.add_apply, Pi.zero_apply, add_zero, Fin.sum_univ_castSucc]; rfl
  rcases hiter R le_rfl with ⟨Csteps, hDsteps, hZsteps, hTsteps⟩
  have hundo : ∃ Cundo : QuditCircuit d (n + m),
      QuditCircuit.depth Cundo ≤ 3 ∧
      QuditCircuit.size Cundo ≤ 3 * P ∧
      Tracks Cundo (stAt R) stB 0 := by
    by_cases hR0 : (R : ZMod d) = 0
    · refine ⟨[], by simp, by simp, tracks_congr (tracks_nil _) ?_ rfl⟩
      ext w j
      by_cases h : ∃ p : Idx, tgtWire p = w
      · rcases h with ⟨p, rfl⟩
        have hex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have hch : hex.choose = p := htgt_inj hex.choose_spec
        simp only [stAt, hex, ↓reduceDIte, hch, hB_tgt, Nat.cast_add, Nat.cast_mul, hR0, zero_mul,
          zero_add]
      · simp only [stAt, h, ↓reduceDIte]
    · let uNegR : (ZMod d)ˣ := Units.mk0 (-(R : ZMod d)) (neg_ne_zero.mpr hR0)
      let L1 := mulLayerWires copyK0Wires hcopyK0_nd fun _ ↦ uNegR
      let L3 := mulLayerWires copyK0Wires hcopyK0_nd fun _ ↦ uNegR⁻¹
      refine ⟨[L1, Lstep, L3], by simp, ?_, ?_⟩
      · have h1z : QuditCircuit.size [L1] = P := by
          rw [size_mulLayerWires]; simp [copyK0Wires, hlen_idx]
        have h3z : QuditCircuit.size [L3] = P := by
          rw [size_mulLayerWires]; simp [copyK0Wires, hlen_idx]
        have hsz : QuditCircuit.size [L1, Lstep, L3] =
            QuditCircuit.size [L1] + QuditCircuit.size [Lstep] + QuditCircuit.size [L3] := by
          simp [QuditCircuit.size_cons, QuditCircuit.size_nil, add_assoc]
        omega
      · have h1 := tracks_mulLayerWires (stAt R) copyK0Wires hcopyK0_nd fun _ ↦ uNegR
        let s1 := fun w ↦ if w ∈ copyK0Wires then (uNegR : ZMod d) • stAt R w else stAt R w
        have h2 := tracks_sumLayerPairs s1 stepPairs hstep_ne hstep_disj
        let s2 := fun w ↦ if h : ∃ pq ∈ stepPairs, pq.2 = w then s1 w + s1 h.choose.1 else s1 w
        have h3 := tracks_mulLayerWires s2 copyK0Wires hcopyK0_nd fun _ ↦ uNegR⁻¹
        refine tracks_congr (tracks_append (tracks_append h1 h2) h3) ?_ (by simp)
        ext w j
        by_cases htg : ∃ p : Idx, tgtWire p = w
        · rcases htg with ⟨p, rfl⟩
          have htg_ex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
          have htg_ch : htg_ex.choose = p := htgt_inj htg_ex.choose_spec
          have hnot_k0 : tgtWire p ∉ copyK0Wires := fun hm ↦ by
            rcases List.mem_map.mp hm with ⟨p', _, heq⟩; exact hdisj_kt p' p heq
          have hp_ex : ∃ pq ∈ stepPairs, pq.2 = tgtWire p :=
            ⟨(copyK0 p, tgtWire p), List.mem_map.mpr ⟨p,
              Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
          have hp_ch : hp_ex.choose = (copyK0 p, tgtWire p) := by
            rcases List.mem_map.mp hp_ex.choose_spec.1 with ⟨p', _, hp'_eq⟩
            have hpeq : p' = p := htgt_inj (by
              have h2 := congr_arg Prod.snd hp'_eq; exact h2.trans hp_ex.choose_spec.2)
            rw [← hp'_eq, hpeq]
          have hcp_k0 : copyK0 p ∈ copyK0Wires :=
            List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
          have hcp_not_tg : ¬ ∃ p' : Idx, tgtWire p' = copyK0 p := by
            rintro ⟨p', heq⟩; exact hdisj_kt p p' heq.symm
          simp only [hnot_k0, ↓reduceIte, s2, hp_ex, ↓reduceDIte, hp_ch, s1, hcp_k0, stAt,
            htg_ex, htg_ch, hcp_not_tg, hB_k0, hB_tgt, padPrefix_snoc, uNegR, Units.val_mk0,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
          ring
        · by_cases hk0 : w ∈ copyK0Wires
          · have hnot_p : ¬ ∃ pq ∈ stepPairs, pq.2 = w := by
              rintro ⟨pq, hpq, h2eq⟩
              rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact htg ⟨p', h2eq⟩
            simp only [hk0, ↓reduceIte, s2, hnot_p, ↓reduceDIte, s1, stAt, htg, smul_smul,
              ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          · have hnot_p : ¬ ∃ pq ∈ stepPairs, pq.2 = w := by
              rintro ⟨pq, hpq, h2eq⟩
              rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact htg ⟨p', h2eq⟩
            simp only [hk0, ↓reduceIte, s2, hnot_p, ↓reduceDIte, s1, stAt, htg]
  rcases hundo with ⟨Cundo, hDu, hZu, hTu⟩
  rw [hst0] at hTsteps
  refine ⟨Csteps ++ Cundo, by simp only [QuditCircuit.depth_append]; omega,
    by simp only [QuditCircuit.size_append]; omega,
    tracks_congr (tracks_append hTsteps hTu) rfl (by simp)⟩

/-- Subcase 3a (`k₀ = n - 2`) of Case 3 diagonal unitary synthesis: sweeps the remaining two
prefix levels `k₀` and `k₀ + 1 = n - 1` using the striding loop and one parallel `SUM_d` layer
for the final wire. -/
theorem case3_subcaseA {d n m k₀ q P R : ℕ} [Fact (Nat.Prime d)]
    (hn : 2 ≤ n) (hk_eq : k₀ = n - 2) (hq1 : 1 ≤ q)
    (hnm_le_28P : n + m ≤ 28 * P) (hP_lt_dn1 : P < d ^ (n - 1))
    (hd_le_Rq : d ≤ R * q) (hRP_le : R * P ≤ 2 * d ^ (k₀ + 1))
    (eIdx : ((Fin k₀ → ZMod d) × Fin q) ≃ Fin P)
    (copyK0 tgtWire copyLast : ((Fin k₀ → ZMod d) × Fin q) → Fin (n + m))
    (hcopyK0_inj : Function.Injective copyK0)
    (htgt_inj : Function.Injective tgtWire)
    (hcopyLast_inj : Function.Injective copyLast)
    (hdisj_kt : ∀ p₁ p₂, copyK0 p₁ ≠ tgtWire p₂)
    (hdisj_lt : ∀ p₁ p₂, copyLast p₁ ≠ tgtWire p₂)
    (stTree stBase0 : Fin (n + m) → Fin n → ZMod d)
    (Csetup0 : QuditCircuit d (n + m))
    (hDsetup0 : QuditCircuit.depth Csetup0 ≤ 3 * n * max 1 (Nat.clog 2 d) + 6)
    (hZsetup0 : QuditCircuit.size Csetup0 ≤ 7 * P)
    (hTsetup0 : Tracks Csetup0 stTree stBase0 0)
    (hB_tgt : ∀ p, stBase0 (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 (p.2.1 : ZMod d)))
    (hB_k0 : ∀ p, stBase0 (copyK0 p) = (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1)
    (hB_last : ∀ p, stBase0 (copyLast p) = Pi.single ⟨n - 1, by omega⟩ 1)
    (θ' : (Fin n → ZMod d) → ZMod d → ℝ) :
    ∃ Ctail : QuditCircuit d (n + m),
      QuditCircuit.depth Ctail ≤
        520 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size Ctail ≤ 60 * d ^ (n - 1) ∧
      Tracks Ctail stTree stTree
        (fun x ↦ ∑ r : Fin (n - k₀),
          ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩, θ' v (dotProduct v x)) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  let Idx := (Fin k₀ → ZMod d) × Fin q
  have hcardIdx : Fintype.card Idx = P := by rw [Fintype.card_congr eIdx, Fintype.card_fin]
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  have hidx_nd : idxList.Nodup := Finset.nodup_toList _
  have hlen_idx : idxList.length = P := by
    rw [Finset.length_toList, Finset.card_univ, hcardIdx]
  let lastPairs : List (Fin (n + m) × Fin (n + m)) := idxList.map fun p ↦ (copyLast p, tgtWire p)
  have hlast_ne : ∀ pq ∈ lastPairs, pq.1 ≠ pq.2 := fun pq hpq ↦ by
    rcases List.mem_map.mp hpq with ⟨p, _, rfl⟩; exact hdisj_lt p p
  have hlast_disj : lastPairs.Pairwise fun p₁ p₂ ↦
      Disjoint ({p₁.1, p₁.2} : Finset (Fin (n + m))) {p₂.1, p₂.2} := by
    rw [List.pairwise_map]
    refine hidx_nd.imp fun {p₁ p₂} hne ↦ ?_
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hne (hcopyLast_inj (h1.symm.trans h2))
    · exact hdisj_lt p₁ p₂ (h1.symm.trans h2)
    · exact hdisj_lt p₂ p₁ (h2.symm.trans h1)
    · exact hne (htgt_inj (h1.symm.trans h2))
  let LaddLast := sumLayerPairs (d := d) lastPairs hlast_ne hlast_disj
  have hLaddLast_size : QuditCircuit.size [LaddLast] = P := by
    rw [size_sumLayerPairs]; simp [lastPairs, hlen_idx]
  let stAt : ℕ → Fin (n + m) → Fin n → ZMod d := fun t w ↦
    if h : ∃ p : Idx, tgtWire p = w then
      padPrefix (by omega : k₀ + 1 ≤ n)
        (Fin.snoc h.choose.1 ((t * q + h.choose.2.1 : ℕ) : ZMod d))
    else stBase0 w
  let tgtWires : List (Fin (n + m)) := idxList.map tgtWire
  have htgtW_nd : tgtWires.Nodup := hidx_nd.map htgt_inj
  let Lmid : Fin R → QuditLayer d (n + m) := fun t ↦
    ⟨tgtWires.map fun w ↦ QuditGate.single w (phaseGate fun z ↦
      if h : ∃ p : Idx, tgtWire p = w then
        if t.1 * q + h.choose.2.1 = 1 then
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc h.choose.1 1)) z
        else 0
      else 0), by
      rw [List.pairwise_map]; exact htgtW_nd.imp fun h ↦ by simp [h]⟩
  let Lhi : Fin R → QuditLayer d (n + m) := fun t ↦
    ⟨tgtWires.map fun w ↦ QuditGate.single w (phaseGate fun z ↦
      if h : ∃ p : Idx, tgtWire p = w then
        if t.1 * q + h.choose.2.1 < d then
          θ' (padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
            (Fin.snoc (Fin.snoc h.choose.1 ((t.1 * q + h.choose.2.1 : ℕ) : ZMod d)) 1)) z
        else 0
      else 0), by
      rw [List.pairwise_map]; exact htgtW_nd.imp fun h ↦ by simp [h]⟩
  let Cbody : Fin R → QuditCircuit d (n + m) := fun t ↦
    [Lmid t] ++ [LaddLast] ++ [Lhi t] ++ QuditCircuit.adjoint [LaddLast]
  let phBody : Fin R → (Fin n → ZMod d) → ℝ := fun t x ↦
    (∑ p : Idx, if t.1 * q + p.2.1 = 1 then
      θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
        (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) +
    (∑ p : Idx, if t.1 * q + p.2.1 < d then
      let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
        (Fin.snoc (Fin.snoc p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d)) 1)
      θ' v (dotProduct v x) else 0)
  have hDb : ∀ t : Fin R, QuditCircuit.depth (Cbody t) ≤ 6 := fun t ↦ by
    have hda := QuditCircuit.depth_adjoint [LaddLast]
    simp only [Cbody, QuditCircuit.depth_append, QuditCircuit.depth_cons,
      QuditCircuit.depth_nil] at hda ⊢
    omega
  have hZb : ∀ t : Fin R, QuditCircuit.size (Cbody t) ≤ 6 * P := fun t ↦ by
    have hza := QuditCircuit.size_adjoint_le [LaddLast]
    have hlen : tgtWires.length = P := by simp [tgtWires, hlen_idx]
    have hls : QuditCircuit.size [LaddLast] = P := hLaddLast_size
    simp only [Cbody, QuditCircuit.size_append, hls] at hza ⊢
    have hm1 : QuditCircuit.size [Lmid t] = P := by simp [Lmid, hlen]
    have hm2 : QuditCircuit.size [Lhi t] = P := by simp [Lhi, hlen]
    omega
  have hTb : ∀ t : Fin R, Tracks (Cbody t) (stAt t.1) (stAt t.1) (phBody t) := fun t ↦ by
    have h1 : Tracks [Lmid t] (stAt t.1) (stAt t.1) (fun x ↦
        ∑ p : Idx, if t.1 * q + p.2.1 = 1 then
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
            (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) := by
      refine tracks_congr (tracks_phaseLayer (stAt t.1) tgtWires htgtW_nd _) rfl ?_
      ext x
      rw [List.map_map]
      have hmap : idxList.map ((fun w ↦ (if h : ∃ p : Idx, tgtWire p = w then
            if t.1 * q + h.choose.2.1 = 1 then
              θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc h.choose.1 1))
                (dotProduct (stAt t.1 w) x) else 0
            else 0)) ∘ tgtWire) =
          idxList.map (fun p : Idx ↦ if t.1 * q + p.2.1 = 1 then
            θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
              (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) := by
        refine List.map_congr_left fun p _ ↦ ?_
        have hex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have hch : hex.choose = p := htgt_inj hex.choose_spec
        simp only [Function.comp_apply, hex, ↓reduceDIte, hch, stAt]
        split_ifs with h1e
        · simp [h1e]
        · rfl
      rw [hmap, ← List.sum_toFinset _ hidx_nd]
      have hto : idxList.toFinset = Finset.univ := by ext p; simp [idxList]
      rw [hto]
    let stPlus : Fin (n + m) → Fin n → ZMod d := fun w ↦
      if h : ∃ p : Idx, tgtWire p = w then
        padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
          (Fin.snoc (Fin.snoc h.choose.1 ((t.1 * q + h.choose.2.1 : ℕ) : ZMod d)) 1)
      else stBase0 w
    have h2 : Tracks [LaddLast] (stAt t.1) stPlus 0 := by
      refine tracks_congr (tracks_sumLayerPairs (stAt t.1) lastPairs hlast_ne hlast_disj) ?_ rfl
      ext w j
      by_cases h : ∃ p : Idx, tgtWire p = w
      · rcases h with ⟨p, rfl⟩
        have htg : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have htg_ch : htg.choose = p := htgt_inj htg.choose_spec
        have hp_ex : ∃ pq ∈ lastPairs, pq.2 = tgtWire p :=
          ⟨(copyLast p, tgtWire p), List.mem_map.mpr ⟨p,
            Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
        have hp_ch : hp_ex.choose = (copyLast p, tgtWire p) := by
          rcases List.mem_map.mp hp_ex.choose_spec.1 with ⟨p', _, hp'_eq⟩
          have hpeq : p' = p := htgt_inj (by
            have h2 := congr_arg Prod.snd hp'_eq; exact h2.trans hp_ex.choose_spec.2)
          rw [← hp'_eq, hpeq]
        have hcl_nt : ¬ ∃ p' : Idx, tgtWire p' = copyLast p := by
          rintro ⟨p', heq⟩; exact hdisj_lt p p' heq.symm
        simp only [hp_ex, ↓reduceDIte, hp_ch, stAt, stPlus, htg, htg_ch, hcl_nt, hB_last,
          padPrefix_snoc, one_smul]
        have hk_eq' : (⟨k₀ + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hk_eq']
      · have hnot_p : ¬ ∃ pq ∈ lastPairs, pq.2 = w := by
          rintro ⟨pq, hpq, h2eq⟩; rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact h ⟨p', h2eq⟩
        simp only [hnot_p, ↓reduceDIte, stAt, stPlus, h]
    have h3 : Tracks [Lhi t] stPlus stPlus (fun x ↦
        ∑ p : Idx, if t.1 * q + p.2.1 < d then
          let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
            (Fin.snoc (Fin.snoc p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d)) 1)
          θ' v (dotProduct v x) else 0) := by
      refine tracks_congr (tracks_phaseLayer stPlus tgtWires htgtW_nd _) rfl ?_
      ext x
      rw [List.map_map]
      have hmap : idxList.map ((fun w ↦ if h : ∃ p : Idx, tgtWire p = w then
            if t.1 * q + h.choose.2.1 < d then
              θ' (padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
                (Fin.snoc (Fin.snoc h.choose.1 ((t.1 * q + h.choose.2.1 : ℕ) : ZMod d)) 1))
                (dotProduct (stPlus w) x) else 0
            else 0) ∘ tgtWire) =
          idxList.map (fun p : Idx ↦ if t.1 * q + p.2.1 < d then
            let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
              (Fin.snoc (Fin.snoc p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d)) 1)
            θ' v (dotProduct v x) else 0) := by
        refine List.map_congr_left fun p _ ↦ ?_
        have hex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have hch : hex.choose = p := htgt_inj hex.choose_spec
        simp only [Function.comp_apply, hex, ↓reduceDIte, hch, stPlus]
      rw [hmap, ← List.sum_toFinset _ hidx_nd]
      have hto : idxList.toFinset = Finset.univ := by ext p; simp [idxList]
      rw [hto]
    have h4 := tracks_adjoint h2
    refine tracks_congr (tracks_append (tracks_append (tracks_append h1 h2) h3) h4) rfl ?_
    ext x; simp [phBody]
  rcases exists_case3_stride_loop (by omega) eIdx copyK0 tgtWire hcopyK0_inj htgt_inj hdisj_kt
      stBase0 hB_tgt hB_k0 6 (6 * P) Cbody phBody hDb hZb hTb with
    ⟨Cloop, hDloop, hZloop, hTloop⟩
  let Ctail := Csetup0 ++ Cloop ++ Csetup0.adjoint
  refine ⟨Ctail, ?_, ?_, ?_⟩
  · have hRP_dn1 : R * P ≤ 2 * d ^ (n - 1) := by
      simpa [show k₀ + 1 = n - 1 by omega] using hRP_le
    have hR_div : R ≤ 56 * (d ^ (n - 1) / (n + m) + 1) := by
      have hmul : (n + m) * R ≤ 56 * d ^ (n - 1) := by
        calc (n + m) * R ≤ (28 * P) * R := Nat.mul_le_mul_right R hnm_le_28P
          _ = 28 * (R * P) := by ring
          _ ≤ 28 * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left 28 hRP_dn1
          _ = 56 * d ^ (n - 1) := by ring
      have hdm := Nat.div_add_mod (d ^ (n - 1)) (n + m)
      have hmod := Nat.mod_lt (d ^ (n - 1)) (by omega : 0 < n + m)
      have hlt : d ^ (n - 1) < (n + m) * (d ^ (n - 1) / (n + m) + 1) := by
        rw [mul_add, mul_one]; omega
      have hmlt : (n + m) * R < (n + m) * (56 * (d ^ (n - 1) / (n + m) + 1)) := by
        calc (n + m) * R ≤ 56 * d ^ (n - 1) := hmul
          _ < 56 * ((n + m) * (d ^ (n - 1) / (n + m) + 1)) :=
                Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = (n + m) * (56 * (d ^ (n - 1) / (n + m) + 1)) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmlt)
    have hda := QuditCircuit.depth_adjoint Csetup0
    have h3n : 3 * n * max 1 (Nat.clog 2 d) = 3 * (n * max 1 (Nat.clog 2 d)) := by ring
    have hnlog : 1 ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_pos (by omega) (by omega)
    have hdiv0 : 0 ≤ d ^ (n - 1) / (n + m) := Nat.zero_le _
    simp only [Ctail, QuditCircuit.depth_append]
    omega
  · have hRP_dn1 : R * P ≤ 2 * d ^ (n - 1) := by
      simpa [show k₀ + 1 = n - 1 by omega] using hRP_le
    have hza := QuditCircuit.size_adjoint_le Csetup0
    have h7RP : R * (6 * P + P) = 7 * (R * P) := by ring
    simp only [Ctail, QuditCircuit.size_append]
    omega
  · refine tracks_congr (tracks_append (tracks_append hTsetup0 hTloop)
      (tracks_adjoint hTsetup0)) rfl ?_
    ext x
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero, phBody, Finset.sum_add_distrib]
    have h2f : n - k₀ = 2 := by omega
    have hsum_r : ∑ r : Fin (n - k₀), ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
        θ' v (dotProduct v x) =
        (∑ v ∈ projRepsAt d n ⟨k₀, by omega⟩, θ' v (dotProduct v x)) +
        (∑ v ∈ projRepsAt d n ⟨k₀ + 1, by omega⟩, θ' v (dotProduct v x)) := by
      have := Fintype.sum_equiv (finCongr h2f)
        (fun r : Fin (n - k₀) ↦ ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
          θ' v (dotProduct v x))
        (fun r : Fin 2 ↦ ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
          θ' v (dotProduct v x)) (fun r ↦ by simp)
      rw [this, Fin.sum_univ_two]; rfl
    rw [hsum_r]
    congr 1
    · dsimp only [Idx]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have hc_eq : ∀ c : Fin k₀ → ZMod d,
          (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 = 1 then
            θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1))
              (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1)) x) else 0) =
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1))
            (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1)) x) := fun c ↦
        sum_tj_eq_one hq1 (by omega) _
      simp_rw [hc_eq]
      let eb : (Fin k₀ → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨k₀, by omega⟩} :=
        Equiv.ofBijective _ (padPrefix_snoc_one_bijective (d := d) ⟨k₀, by omega⟩)
      rw [← Finset.sum_attach (projRepsAt d n ⟨k₀, by omega⟩)]
      exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
    · dsimp only [Idx]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have hc_eq : ∀ c : Fin k₀ → ZMod d,
          (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 < d then
            let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n)
              (Fin.snoc (Fin.snoc c ((t.1 * q + j.1 : ℕ) : ZMod d)) 1)
            θ' v (dotProduct v x) else 0) =
          ∑ a : ZMod d,
            let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n) (Fin.snoc (Fin.snoc c a) 1)
            θ' v (dotProduct v x) := fun c ↦
        sum_tj_lt_eq hq1 hd_le_Rq (fun a : ZMod d ↦
          let v := padPrefix (by omega : (k₀ + 1) + 1 ≤ n) (Fin.snoc (Fin.snoc c a) 1)
          θ' v (dotProduct v x))
      simp_rw [hc_eq, ← Fintype.sum_prod_type']
      let snocEquiv : ((Fin k₀ → ZMod d) × ZMod d) ≃ (Fin (k₀ + 1) → ZMod d) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last k₀))
          left_inv := fun ⟨c, a⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp)
            (fun j ↦ by simp) i }
      let eb : (Fin (k₀ + 1) → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨k₀ + 1, by omega⟩} :=
        Equiv.ofBijective _ (padPrefix_snoc_one_bijective (d := d) ⟨k₀ + 1, by omega⟩)
      rw [← Finset.sum_attach (projRepsAt d n ⟨k₀ + 1, by omega⟩)]
      exact Equiv.sum_comp (snocEquiv.trans eb) fun v ↦ θ' v.1 (dotProduct v.1 x)

end

end Papers.arxiv_2504_12710
