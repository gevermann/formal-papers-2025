module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2506_06934.AdjPermCycles

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Ring

/-!
# Schwenk's Characteristic Polynomial Recurrence

This module formalizes Schwenk's vertex- and cycle-deletion recurrence for the adjacency
characteristic polynomial of a finite simple graph over any commutative ring $R$ under standard Lean
axioms, via the 2-to-1 correspondence between directed cycles of length at least $3$ in adjacency
permutations and unoriented simple cycles `SimpleCycle G`.

## Main declarations

- `Papers.arxiv_2506_06934.charpoly_adjMatrix_schwenk`
- `Papers.arxiv_2506_06934.charpoly_adjMatrix_schwenk_incidence`
- `Papers.arxiv_2506_06934.charpoly_adjMatrix_of_isLeaf`

## Source correspondence

- `double_star_DS.tex` (`arXiv:2506.06934v1`):
  - `\label{thm: schwenk_charpoly}` (Theorem 2.2): `charpoly_adjMatrix_schwenk`,
    `charpoly_adjMatrix_schwenk_incidence`, `charpoly_adjMatrix_of_isLeaf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Directed Cycles and the 2-to-1 Bridge to `SimpleCycle` -/

private def permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    ∀ (k : ℕ) (x : V), x ∈ c.support → G.Walk x ((c ^ k) x)
  | 0, _, _ => Walk.nil
  | k + 1, x, hx => Walk.cons (hadj x hx)
      ((permWalk hadj k (c x) (Equiv.Perm.apply_mem_support.mpr hx)).copy rfl
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ]))

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private lemma length_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [permWalk, Walk.length_cons, Walk.length_copy, ih]

private lemma support_tail_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).support.tail = (List.range k).map (fun i ↦ (c ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.support_cons, List.tail_cons, Walk.support_copy,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    rw [walk_support_eq_cons, ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (c x :: ·) <|
      List.map_congr_left fun i _ ↦ by rw [← Equiv.Perm.mul_apply, ← pow_succ]

private lemma edges_permWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).edges =
      (List.range k).map (fun i ↦ s((c ^ i) x, (c ^ (i + 1)) x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.edges_cons, Walk.edges_copy, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (s(x, c x) :: ·) <|
      List.map_congr_left fun i _ ↦ by simp only [← Equiv.Perm.mul_apply, ← pow_succ]

private noncomputable def simpleCycleOfDicycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V} (hc : c.IsCycle) (h3 : 3 ≤ #c.support)
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    {Z : SimpleCycle G // Z.edges = dicycleEdges c} := by
  classical
  have hpos : 0 < #c.support := by omega
  let u : V := (Finset.card_pos.mp hpos).choose
  have hu : u ∈ c.support := (Finset.card_pos.mp hpos).choose_spec
  have hord : orderOf c = #c.support := hc.orderOf
  have hend : (c ^ #c.support) u = u := by
    rw [← hord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  let w : G.Walk u u := (permWalk hadj #c.support u hu).copy rfl hend
  have hsub : ∀ a b, a ≤ b → b < #c.support → (c ^ a) u = (c ^ b) u → a = b := by
    intro a b hab hb hEq
    have hba : (c ^ (b - a)) u = u := (c ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
    have hdvd : #c.support ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
      ((hc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr hba)
    have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hinj : ∀ i < #c.support, ∀ j < #c.support, (c ^ i) u = (c ^ j) u → i = j :=
    fun i hi j hj hij ↦ (le_total i j).elim (fun h ↦ hsub i j h hj hij)
      (fun h ↦ (hsub j i h hi hij.symm).symm)
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun hnil ↦ by
      have : w.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_copy, length_permWalk] at this; omega, ?_⟩
    · rw [Walk.edges_copy, edges_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj i hi j hj h1
      · have h1' : (c ^ i) u = c ((c ^ j) u) := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h1
        have h2' : c ((c ^ i) u) = (c ^ j) u := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h2
        exact (apply_apply_ne_self_of_three_le hc h3
          (Equiv.Perm.pow_apply_mem_support.mpr hu) (h1' ▸ h2')).elim
    · rw [Walk.support_copy, support_tail_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      exact hinj i hi j hj (c.injective (by
        simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using heq))
  have hsup_eq : ((List.range #c.support).map (fun i ↦ (c ^ i) u)).toFinset = c.support := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact Equiv.Perm.pow_apply_mem_support.mpr hu
    · rw [List.toFinset_card_of_nodup]
      · simp
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        exact fun i hi j hj heq ↦ hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) heq
  refine ⟨SimpleCycle.ofWalk w hw_cyc, ?_⟩
  ext e
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_copy, edges_permWalk]
  simp only [dicycleEdges_def, Finset.mem_image, List.mem_map, List.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨(c ^ i) u, Equiv.Perm.pow_apply_mem_support.mpr hu,
      by simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hsup_eq, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, List.mem_range.mp hi,
      by simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]⟩

private lemma mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {k : ℕ} (hk : k < w.length) :
    s(w.getVert k, w.getVert (k + 1)) ∈ w.edges := by
  induction w generalizing k with
  | nil => simp at hk
  | cons hadj q ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [Walk.getVert_cons_succ, Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih hk)

private lemma exists_mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ k < w.length, e = s(w.getVert k, w.getVert (k + 1)) := by
  induction w with
  | nil => simp at he
  | cons hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih heq
      exact ⟨k + 1, by simp [hk], by simp⟩

private lemma exists_dicycle_of_simpleCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (Z : SimpleCycle G) :
    ∃ c : Equiv.Perm V, c.IsCycle ∧ 3 ≤ #c.support ∧
      (∀ x ∈ c.support, G.Adj x (c x)) ∧ dicycleEdges c = Z.edges := by
  obtain ⟨u, w, hw, rfl⟩ := Z.exists_ofWalk_eq
  let L : List V := w.support.tail
  have hnodup : L.Nodup := hw.support_nodup
  have hlen : L.length = w.length := by simp [L, Walk.length_support]
  have h3 : 3 ≤ L.length := hlen ▸ hw.three_le_length
  have hL_ne : ∀ x : V, L ≠ [x] := fun x hx ↦ by have : L.length = 1 := hx ▸ rfl; omega
  have hcard : #L.formPerm.support = L.length := by
    rw [List.support_formPerm_of_nodup L hnodup hL_ne, List.toFinset_card_of_nodup hnodup]
  have hL_get : ∀ i (hi : i < L.length), L[i]'hi = w.getVert (i + 1) := by
    intro i hi
    have hws : w.support = u :: L := walk_support_eq_cons w
    have h1 : w.support[i + 1]'(by rw [Walk.length_support]; omega) = L[i]'hi := by simp [hws]
    rw [← h1, Walk.support_getElem_eq_getVert]
  have hstep : ∀ i (hi : i < L.length),
      G.Adj (L[i]'hi) (L.formPerm (L[i]'hi)) ∧
        s(L[i]'hi, L.formPerm (L[i]'hi)) ∈ w.edges := by
    intro i hi
    rw [List.formPerm_apply_getElem L hnodup i hi]
    by_cases hlt : i + 1 < L.length
    · have hmod : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt := by
        congr 1; exact Nat.mod_eq_of_lt hlt
      rw [hmod, hL_get i hi, hL_get (i + 1) hlt]
      exact ⟨w.adj_getVert_succ (by omega), mem_edges_getVert_succ w (by omega)⟩
    · have hmod : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
        congr 1; rw [show i + 1 = L.length by omega, Nat.mod_self]
      have h0 : L[i]'hi = w.getVert 0 := by
        rw [hL_get i hi, show i + 1 = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
      rw [hmod, h0, hL_get 0 (by omega)]
      exact ⟨w.adj_getVert_succ (by omega), mem_edges_getVert_succ w (by omega)⟩
  refine ⟨L.formPerm, List.isCycle_formPerm hnodup (by omega), hcard ▸ h3, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ :=
      List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_support.mp hx))
    exact (hstep i hi).1
  · ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff]
    simp only [dicycleEdges_def, Finset.mem_image]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ :=
        List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_support.mp hx))
      exact (hstep i hi).2
    · obtain ⟨k, hk, rfl⟩ := exists_mem_edges_getVert_succ w he
      cases k with
      | zero =>
        have hi : w.length - 1 < L.length := by omega
        have hlast : L[w.length - 1]'hi = w.getVert 0 := by
          rw [hL_get _ hi, show w.length - 1 + 1 = w.length by omega, Walk.getVert_length,
            Walk.getVert_zero]
        have hidx : L[(w.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[0]'(by omega) := by
          congr 1; rw [show w.length - 1 + 1 = L.length by omega, Nat.mod_self]
        have hfp : L.formPerm (L[w.length - 1]'hi) = w.getVert (0 + 1) := by
          rw [List.formPerm_apply_getElem L hnodup _ hi, hidx, hL_get 0 (by omega)]
        refine ⟨L[w.length - 1]'hi, ?_, by rw [hfp, hlast]⟩
        rw [List.support_formPerm_of_nodup L hnodup hL_ne]
        exact List.mem_toFinset.mpr (List.getElem_mem _)
      | succ k =>
        have hi : k < L.length := by omega
        have hidx : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[k + 1]'(by omega) := by
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        have hfp : L.formPerm (L[k]'hi) = w.getVert (k + 1 + 1) := by
          rw [List.formPerm_apply_getElem L hnodup k hi, hidx, hL_get (k + 1) (by omega)]
        refine ⟨L[k]'hi, ?_, by rw [hfp, hL_get k hi]⟩
        rw [List.support_formPerm_of_nodup L hnodup hL_ne]
        exact List.mem_toFinset.mpr (List.getElem_mem _)

/-! ### 2. Schwenk's Characteristic Polynomial Recurrence -/

private noncomputable def cyclesPermThrough {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset (Equiv.Perm V) :=
  @Finset.filter _
    (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ ∀ x ∈ c.support, G.Adj x (c x))
    (Classical.decPred _) Finset.univ

private lemma mem_cyclesPermThrough_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : Equiv.Perm V} :
    c ∈ cyclesPermThrough G v ↔
      c.IsCycle ∧ v ∈ c.support ∧ ∀ x ∈ c.support, G.Adj x (c x) := by
  simp [cyclesPermThrough]

private lemma sum_adjPerms_cycleOf_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {c : Equiv.Perm V}
    (hc : c ∈ cyclesPermThrough G v) :
    ∑ σ ∈ (adjPerms G).filter (fun σ ↦ v ∈ σ.support ∧ σ.cycleOf v = c),
        Polynomial.C (permSignWeight σ) * Polynomial.X ^ (Fintype.card V - #σ.support) =
      -((G.induce ((c.support : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly := by
  obtain ⟨hc_cyc, hv_c, hadjc⟩ := mem_cyclesPermThrough_iff.mp hc
  rw [charpoly_induce_compl_int_eq_sum_disjoint, ← Finset.sum_neg_distrib]
  refine (Finset.sum_nbij (fun σ' : Equiv.Perm V ↦ c * σ') ?_ ?_ ?_ ?_).symm
  · intro σ' hσ'
    obtain ⟨hadj', hdisj'⟩ := Finset.mem_filter.mp hσ'
    have hdisj_perm : Equiv.Perm.Disjoint c σ' :=
      Equiv.Perm.disjoint_iff_disjoint_support.mpr hdisj'.symm
    have hsup : (c * σ').support = c.support ∪ σ'.support := hdisj_perm.support_mul
    have hv_fix : σ' v = v :=
      Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj' hv_c)
    refine Finset.mem_filter.mpr ⟨mem_adjPerms_iff.mpr fun w hw ↦ ?_,
      hsup ▸ Finset.mem_union_left _ hv_c, ?_⟩
    · rw [hsup, Finset.mem_union] at hw
      rcases hw with hwc | hws
      · rw [Equiv.Perm.mul_apply,
          Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj' hwc)]
        exact hadjc w hwc
      · have hsw_s : σ' w ∈ σ'.support := Equiv.Perm.apply_mem_support.mpr hws
        rw [Equiv.Perm.mul_apply,
          Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj' hsw_s)]
        exact (mem_adjPerms_iff.mp hadj') w hws
    · rw [hdisj_perm.cycleOf_mul_distrib v, hc_cyc.cycleOf_eq (Equiv.Perm.mem_support.mp hv_c),
        (Equiv.Perm.cycleOf_eq_one_iff σ').mpr hv_fix, mul_one]
  · intro σ₁ _ σ₂ _ hEq
    exact mul_left_cancel hEq
  · intro σ hσ
    obtain ⟨hadjσ, hv_sup, rfl⟩ := Finset.mem_filter.mp hσ
    have hc_mem_cf : σ.cycleOf v ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hv_sup
    let σ' := (σ.cycleOf v)⁻¹ * σ
    have hdisj' : Disjoint σ'.support (σ.cycleOf v).support := by
      rw [Finset.disjoint_right]; intro x hx; rw [Equiv.Perm.notMem_support]
      have hσx := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem_cf).2 x hx
      simp [σ', ← hσx]
    refine ⟨σ', Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_adjPerms_iff.mpr fun w hw ↦ ?_, hdisj'⟩), by simp [σ']⟩
    have hw_notc : w ∉ (σ.cycleOf v).support := Finset.disjoint_left.mp hdisj' hw
    have hcinv_w : (σ.cycleOf v)⁻¹ w = w :=
      Equiv.Perm.notMem_support.mp (by rwa [Equiv.Perm.support_inv])
    have hw_sup : w ∈ σ.support := by
      rw [Equiv.Perm.mem_support] at hw ⊢
      intro hfix; apply hw; change (σ.cycleOf v)⁻¹ (σ w) = w; rw [hfix, hcinv_w]
    have hsw_notc : σ w ∉ (σ.cycleOf v).support := fun hm ↦ hw_notc <| by
      have hcinv_sw : (σ.cycleOf v)⁻¹ (σ w) ∈ (σ.cycleOf v).support := by
        rw [← Equiv.Perm.support_inv]
        exact Equiv.Perm.apply_mem_support.mpr (by simpa using hm)
      have h1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem_cf).2 _ hcinv_sw
      have h2 : σ ((σ.cycleOf v)⁻¹ (σ w)) = σ w := by
        rw [← h1]; exact (σ.cycleOf v).apply_symm_apply (σ w)
      rwa [σ.injective h2] at hcinv_sw
    have hσ'w : σ' w = σ w := by
      change (σ.cycleOf v)⁻¹ (σ w) = σ w
      exact Equiv.Perm.notMem_support.mp (by rwa [Equiv.Perm.support_inv])
    rw [hσ'w]
    exact (mem_adjPerms_iff.mp hadjσ) w hw_sup
  · intro σ' hσ'
    have hdisj_perm : Equiv.Perm.Disjoint c σ' :=
      Equiv.Perm.disjoint_iff_disjoint_support.mpr (Finset.mem_filter.mp hσ').2.symm
    have hwt : permSignWeight (c * σ') = -permSignWeight σ' := by
      rw [permSignWeight_mul_of_disjoint hdisj_perm, permSignWeight_isCycle hc_cyc, neg_one_mul]
    rw [hwt, hdisj_perm.card_support_mul, map_neg, neg_mul, Nat.sub_sub]

private lemma cycleVerts_eq_support_of_dicycleEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Z : SimpleCycle G} {c : Equiv.Perm V} (h : dicycleEdges c = Z.edges) :
    cycleVerts Z = c.support := by
  ext x
  rw [mem_cycleVerts_iff, ← h, ← mem_support_iff_exists_mem_dicycleEdges]

private lemma card_cyclesPermThrough_three_le_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {Z : SimpleCycle G} (hZ : Z ∈ cyclesContaining G v) :
    #(((cyclesPermThrough G v).filter (fun c ↦ 3 ≤ #c.support)).filter
      (fun c ↦ dicycleEdges c = Z.edges)) = 2 := by
  obtain ⟨c₀, hc₀, h3, hadj₀, heq₀⟩ := exists_dicycle_of_simpleCycle Z
  have hv₀ : v ∈ c₀.support := by
    rwa [← cycleVerts_eq_support_of_dicycleEdges_eq heq₀, ← mem_cyclesContaining_iff]
  have hfib : ((cyclesPermThrough G v).filter (fun c ↦ 3 ≤ #c.support)).filter
      (fun c ↦ dicycleEdges c = Z.edges) = {c₀, c₀⁻¹} := by
    ext c
    simp only [Finset.mem_filter, mem_cyclesPermThrough_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨hc, _, _⟩, _⟩, heq⟩ ↦
      eq_or_eq_inv_of_dicycleEdges_eq hc₀ hc h3 (heq₀.trans heq.symm), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨⟨hc₀, hv₀, hadj₀⟩, h3⟩, heq₀⟩
    · refine ⟨⟨⟨hc₀.inv, by simpa using hv₀, fun x hx ↦ ?_⟩, by simpa using h3⟩,
        (dicycleEdges_inv c₀).trans heq₀⟩
      have hcx : c₀⁻¹ x ∈ c₀.support := by
        rw [← Equiv.Perm.support_inv]; exact Equiv.Perm.apply_mem_support.mpr hx
      have h1 := hadj₀ (c₀⁻¹ x) hcx
      have h2 : c₀ (c₀⁻¹ x) = x := c₀.apply_symm_apply x
      rw [h2] at h1
      exact h1.symm
  rw [hfib, Finset.card_pair (inv_ne_self_of_three_le hc₀ h3).symm]

/-- **Schwenk's characteristic polynomial recurrence**: for any vertex $v$ in a finite simple
graph $G$ and any commutative ring $R$, the characteristic polynomial of the adjacency matrix of
$G$ decomposes by deleting $v$, each incident edge $\{v, u\}$, and each cycle $Z$ through $v$. -/
theorem charpoly_adjMatrix_schwenk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (v : V) :
    (G.adjMatrix R).charpoly =
      Polynomial.X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly -
        (∑ u ∈ G.neighborFinset v,
          ((G.induce ({v, u}ᶜ : Set V)).adjMatrix R).charpoly) -
        2 * ∑ Z ∈ cyclesContaining G v,
          ((G.induce ((cycleVerts Z : Set V)ᶜ)).adjMatrix R).charpoly := by
  suffices hint : (G.adjMatrix ℤ).charpoly =
      Polynomial.X * ((G.induce ({v}ᶜ : Set V)).adjMatrix ℤ).charpoly -
        (∑ u ∈ G.neighborFinset v,
          ((G.induce ({v, u}ᶜ : Set V)).adjMatrix ℤ).charpoly) -
        2 * ∑ Z ∈ cyclesContaining G v,
          ((G.induce ((cycleVerts Z : Set V)ᶜ)).adjMatrix ℤ).charpoly by
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
    simp only [← charpoly_adjMatrix_eq_map_intCast, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_sum] at hmap
    exact hmap
  let term : Equiv.Perm V → ℤ[X] := fun σ ↦
    Polynomial.C (permSignWeight σ) * Polynomial.X ^ (Fintype.card V - #σ.support)
  rw [charpoly_adjMatrix_int_eq_sum_adjPerms,
    ← Finset.sum_filter_add_sum_filter_not (adjPerms G) (fun σ ↦ v ∉ σ.support)]
  -- Fixed-at-v contribution
  have hsum1 : ∑ σ ∈ (adjPerms G).filter (fun σ ↦ v ∉ σ.support), term σ =
      Polynomial.X * ((G.induce ({v}ᶜ : Set V)).adjMatrix ℤ).charpoly := by
    have hc1 : ((G.induce ({v}ᶜ : Set V)).adjMatrix ℤ).charpoly =
        ((G.induce ((({v} : Finset V) : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly :=
      charpoly_induce_congr G (by simp)
    rw [hc1, charpoly_induce_compl_int_eq_sum_disjoint, Finset.mul_sum, Finset.card_singleton]
    have hset : (adjPerms G).filter (fun σ ↦ v ∉ σ.support) =
        (adjPerms G).filter (fun σ ↦ Disjoint σ.support {v}) := by ext σ; simp
    rw [hset]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hv_not : v ∉ σ.support :=
      Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hσ).2
    have hle : #σ.support + 1 ≤ Fintype.card V := by
      have := Finset.card_le_card (Finset.subset_univ (insert v σ.support))
      rwa [Finset.card_insert_of_notMem hv_not, Finset.card_univ] at this
    have hexp : Fintype.card V - #σ.support = (Fintype.card V - 1 - #σ.support) + 1 := by omega
    simp only [term, hexp, pow_succ]; ring
  -- Moved-at-v contribution grouped by σ.cycleOf v ∈ cyclesPermThrough G v
  have hmov_eq : (adjPerms G).filter (fun σ ↦ ¬ v ∉ σ.support) =
      (adjPerms G).filter (fun σ ↦ v ∈ σ.support) := by ext σ; simp
  have hmaps_cyc : ∀ σ ∈ (adjPerms G).filter (fun σ ↦ v ∈ σ.support),
      σ.cycleOf v ∈ cyclesPermThrough G v := fun σ hσ ↦ by
    obtain ⟨hadjσ, hv_sup⟩ := Finset.mem_filter.mp hσ
    have hcf := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hv_sup
    exact mem_cyclesPermThrough_iff.mpr
      ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).1,
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hv_sup⟩, fun x hx ↦ by
          rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 x hx]
          exact (mem_adjPerms_iff.mp hadjσ) x
            (Equiv.Perm.mem_cycleFactorsFinset_support_le hcf hx)⟩
  rw [hmov_eq, hsum1, ← Finset.sum_fiberwise_of_maps_to hmaps_cyc]
  have hfib_cyc : ∀ c ∈ cyclesPermThrough G v,
      ∑ σ ∈ ((adjPerms G).filter (fun σ ↦ v ∈ σ.support)).filter (fun σ ↦ σ.cycleOf v = c),
        term σ = -((G.induce ((c.support : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly := by
    intro c hc
    have hf : ((adjPerms G).filter (fun σ ↦ v ∈ σ.support)).filter (fun σ ↦ σ.cycleOf v = c) =
        (adjPerms G).filter (fun σ ↦ v ∈ σ.support ∧ σ.cycleOf v = c) := by
      ext σ; simp [and_assoc]
    rw [hf]
    exact sum_adjPerms_cycleOf_eq G v hc
  rw [Finset.sum_congr rfl hfib_cyc,
    ← Finset.sum_filter_add_sum_filter_not (cyclesPermThrough G v) (fun c ↦ #c.support = 2)]
  -- 2-cycles match G.neighborFinset v
  have hsum2 : ∑ c ∈ (cyclesPermThrough G v).filter (fun c ↦ #c.support = 2),
      -((G.induce ((c.support : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly =
      - ∑ u ∈ G.neighborFinset v, ((G.induce ({v, u}ᶜ : Set V)).adjMatrix ℤ).charpoly := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_nbij (fun u : V ↦ Equiv.swap v u) ?_ ?_ ?_ ?_).symm
    · intro u hu
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have hvu : v ≠ u := G.ne_of_adj hadj
      refine Finset.mem_filter.mpr ⟨mem_cyclesPermThrough_iff.mpr
        ⟨Equiv.Perm.isCycle_swap hvu, by simp [Equiv.Perm.support_swap hvu], fun x hx ↦ ?_⟩,
        by rw [Equiv.Perm.support_swap hvu, Finset.card_pair hvu]⟩
      rw [Equiv.Perm.support_swap hvu] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxu
      · simpa using hadj
      · rw [Finset.mem_singleton.mp hxu]; simpa using hadj.symm
    · intro u₁ _ u₂ _ hEq
      simpa using congrFun (congrArg DFunLike.coe hEq) v
    · intro c hc
      obtain ⟨hc_pt, h2⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc_cyc, hv_c, hadjc⟩ := mem_cyclesPermThrough_iff.mp hc_pt
      have hsq : c ^ 2 = 1 := by rw [← h2, ← hc_cyc.orderOf, pow_orderOf_eq_one]
      have hswap : c = Equiv.swap v (c v) := hc_cyc.eq_swap_of_apply_apply_eq_self
        (Equiv.Perm.mem_support.mp hv_c)
        (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) v)
      exact ⟨c v, Finset.mem_coe.mpr ((G.mem_neighborFinset v (c v)).mpr (hadjc v hv_c)),
        hswap.symm⟩
    · intro u hu
      have hvu : v ≠ u := G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)
      exact neg_inj.mpr (charpoly_induce_congr G (by simp [Equiv.Perm.support_swap hvu]))
  -- (≥ 3)-cycles are 2-to-1 over cyclesContaining G v
  have hflt3 : (cyclesPermThrough G v).filter (fun c ↦ ¬ #c.support = 2) =
      (cyclesPermThrough G v).filter (fun c ↦ 3 ≤ #c.support) := by
    ext c
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hc
    have h2 := (mem_cyclesPermThrough_iff.mp hc).1.two_le_card_support
    omega
  have hsum3 : ∑ c ∈ (cyclesPermThrough G v).filter (fun c ↦ 3 ≤ #c.support),
      -((G.induce ((c.support : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly =
      -(2 * ∑ Z ∈ cyclesContaining G v,
        ((G.induce ((cycleVerts Z : Set V)ᶜ)).adjMatrix ℤ).charpoly) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    let C₃ := (cyclesPermThrough G v).filter (fun c ↦ 3 ≤ #c.support)
    have hmaps : ∀ c (hc : c ∈ C₃),
        (simpleCycleOfDicycle (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).1
          (Finset.mem_filter.mp hc).2
          (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).2.2).1 ∈
          cyclesContaining G v := by
      intro c hc
      let sc := simpleCycleOfDicycle (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).1
        (Finset.mem_filter.mp hc).2
        (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).2.2
      rw [mem_cyclesContaining_iff, cycleVerts_eq_support_of_dicycleEdges_eq sc.2.symm]
      exact (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).2.1
    by_cases hne : (cyclesContaining G v).Nonempty
    · obtain ⟨Z₀, _⟩ := hne
      let f : Equiv.Perm V → SimpleCycle G := fun c ↦
        if hc : c ∈ C₃ then
          (simpleCycleOfDicycle (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).1
            (Finset.mem_filter.mp hc).2
            (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).2.2).1
        else Z₀
      have hfm : ∀ c ∈ C₃, f c ∈ cyclesContaining G v := fun c hc ↦ by
        simp only [f, hc, ↓reduceDIte]; exact hmaps c hc
      rw [← Finset.sum_fiberwise_of_maps_to hfm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z hZ ↦ ?_
      have hfib_eq : C₃.filter (fun c ↦ f c = Z) =
          C₃.filter (fun c ↦ dicycleEdges c = Z.edges) := by
        ext c
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hc
        let sc := simpleCycleOfDicycle
          (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).1
          (Finset.mem_filter.mp hc).2
          (mem_cyclesPermThrough_iff.mp (Finset.mem_filter.mp hc).1).2.2
        simp only [f, hc, ↓reduceDIte]
        rw [SimpleCycle.ext_iff, sc.2]
      rw [hfib_eq]
      have hcongr_Z : ∀ c ∈ C₃.filter (fun c ↦ dicycleEdges c = Z.edges),
          ((G.induce ((c.support : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly =
            ((G.induce ((cycleVerts Z : Set V)ᶜ)).adjMatrix ℤ).charpoly := by
        intro c hc
        exact charpoly_induce_congr G
          (by rw [cycleVerts_eq_support_of_dicycleEdges_eq (Finset.mem_filter.mp hc).2])
      rw [Finset.sum_congr rfl hcongr_Z, Finset.sum_const,
        card_cyclesPermThrough_three_le_fiber G v hZ, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hc3_empty : C₃ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc; have hm := hmaps c hc; rw [hne] at hm; exact Finset.notMem_empty _ hm
      change ∑ c ∈ C₃, _ = _
      rw [hc3_empty, hne]
      simp
  rw [hflt3, hsum2, hsum3]
  ring

/-- Incidence-edge formulation of **Schwenk's characteristic polynomial recurrence**, indexing the
edge-deletion sum directly over incident edges $e \in G.\mathrm{incidenceFinset}(v)$. -/
theorem charpoly_adjMatrix_schwenk_incidence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (v : V) :
    (G.adjMatrix R).charpoly =
      Polynomial.X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly -
        (∑ e ∈ G.incidenceFinset v,
          ((G.induce ((e.toFinset : Set V)ᶜ)).adjMatrix R).charpoly) -
        2 * ∑ Z ∈ cyclesContaining G v,
          ((G.induce ((cycleVerts Z : Set V)ᶜ)).adjMatrix R).charpoly := by
  rw [charpoly_adjMatrix_schwenk G R v]
  congr 2
  refine Finset.sum_nbij (fun u ↦ s(v, u))
    (fun u hu ↦ mem_incidenceFinset.mpr ((G.mem_incidenceSet v u).mpr
      ((G.mem_neighborFinset v u).mp hu)))
    (fun u₁ _ u₂ _ hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl)
    (fun e he ↦ by
      have he_inc : e ∈ G.incidenceSet v := mem_incidenceFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp he_inc.2 with hva | hvb
        · subst hva
          have hadj : G.Adj v b := (G.mem_incidenceSet v b).mp he_inc
          exact ⟨b, Finset.mem_coe.mpr ((G.mem_neighborFinset v b).mpr hadj), rfl⟩
        · subst hvb
          rw [Sym2.eq_swap] at he_inc ⊢
          have hadj : G.Adj v a := (G.mem_incidenceSet v a).mp he_inc
          exact ⟨a, Finset.mem_coe.mpr ((G.mem_neighborFinset v a).mpr hadj), rfl⟩)
    (fun u _ ↦ charpoly_induce_congr G (by ext x; simp [Sym2.toFinset_mk_eq]))

/-- Pendant-vertex specialization of **Schwenk's recurrence**: if $v$ is a leaf of $G$ with unique
neighbor $u$, then $\phi(G) = X \phi(G \setminus \{v\}) - \phi(G \setminus \{v, u\})$. -/
theorem charpoly_adjMatrix_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] {v u : V}
    (hv : G.IsLeaf v) (hvu : G.Adj v u) :
    (G.adjMatrix R).charpoly =
      Polynomial.X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly -
        ((G.induce ({v, u}ᶜ : Set V)).adjMatrix R).charpoly := by
  have hnb : G.neighborFinset v = {u} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hw ↦ hv.eq_of_adj hw hvu, fun h ↦ h ▸ hvu⟩
  have hcyc : cyclesContaining G v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Z hZ
    have hinc : (Z.edges.filter fun e ↦ v ∈ e) ⊆ G.incidenceFinset v := fun e he ↦ by
      obtain ⟨heZ, hve⟩ := Finset.mem_filter.mp he
      exact mem_incidenceFinset.mpr ⟨Z.edges_subset_edgeSet heZ, hve⟩
    have h2 : #(Z.edges.filter fun e ↦ v ∈ e) = 2 :=
      Z.card_edges_incident_of_mem (mem_cycleVerts_iff.mp (mem_cyclesContaining_iff.mp hZ))
    have hle := Finset.card_le_card hinc
    rw [h2, card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
      Finset.card_singleton] at hle
    omega
  rw [charpoly_adjMatrix_schwenk G R v, hnb, hcyc, Finset.sum_singleton, Finset.sum_empty,
    mul_zero, sub_zero]

end Papers.arxiv_2506_06934
