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
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2505_20652.PathTuranArith
public import Papers.arxiv_2505_20652.PathTuranBase

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Hamiltonian Path, Cycle, and Subgraph Helpers for the Path Turán Induction

This module proves under standard Lean axioms the opaque-vertex-type Chvátal Hamiltonicity,
Hamiltonian-path, and longest-cycle helpers used in `Papers.arxiv_2505_20652.PathTuran` and
`Papers.arxiv_2505_20652.PathTuranLongCycle`.

## Main declarations

- `Papers.arxiv_2505_20652.exists_hamiltonian_path_from`
- `Papers.arxiv_2505_20652.isHamiltonian_of_WB_one`
- `Papers.arxiv_2505_20652.exists_hamiltonian_path_between_WB_two`
- `Papers.arxiv_2505_20652.isHamiltonian_of_WB_ge3`
- `Papers.arxiv_2505_20652.exists_longest_isCycle`
- `Papers.arxiv_2505_20652.exists_indep_succ_of_longest_isCycle`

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

/-- Every Hamiltonian graph `H` on at least `3` vertices admits a Hamiltonian path starting at any
prescribed vertex `v₀`. -/
lemma exists_hamiltonian_path_from {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hHam : H.IsHamiltonian) (h3 : 3 ≤ Fintype.card V) (v₀ : V) :
    ∃ (z₀ : V) (p : H.Walk v₀ z₀), p.IsPath ∧ p.length + 1 = Fintype.card V := by
  classical
  obtain ⟨a₀, c, hc⟩ := hHam (by omega)
  have hv₀_mem : v₀ ∈ c.support := by
    have hsub : c.support.tail.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, hc.length_eq]
      omega
    exact List.mem_of_mem_tail (List.mem_toFinset.mp (hsub ▸ Finset.mem_univ _))
  obtain ⟨P₁, P₂, hc_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hv₀_mem
  let c' : H.Walk v₀ v₀ := P₂.append P₁
  have hc_app : (P₁.append P₂).IsCycle := hc_eq ▸ hc.isCycle
  have hc'_len : c'.length = Fintype.card V := by
    have h1 := congrArg SimpleGraph.Walk.length hc_eq
    simp only [SimpleGraph.Walk.length_append] at h1
    rw [hc.length_eq] at h1
    dsimp [c']; rw [SimpleGraph.Walk.length_append]; omega
  have hc' : c'.IsCycle := by
    by_cases hP1 : P₁.Nil
    · cases hP1; simpa [c'] using hc_app
    · by_cases hP2 : P₂.Nil
      · cases hP2; simpa [c'] using hc_app
      · have hnod := hc_app.support_nodup
        rw [SimpleGraph.Walk.tail_support_append, List.nodup_append'] at hnod
        exact (hc_app.isPath_of_append_right hP1).isCycle_append
          (hc_app.isPath_of_append_left hP2) hnod.2.2.symm
          (by dsimp [c'] at hc'_len; rw [SimpleGraph.Walk.length_append] at hc'_len; omega)
  rcases h_eq : c' with _ | ⟨hadj_v₀z, c_rest⟩
  · simp [h_eq] at hc'_len; omega
  · rename_i z₀
    rw [h_eq] at hc'
    refine ⟨z₀, c_rest.reverse, ((SimpleGraph.Walk.cons_isCycle_iff _ _).mp hc').1.reverse, ?_⟩
    have h1 := congrArg SimpleGraph.Walk.length h_eq
    simp only [SimpleGraph.Walk.length_cons] at h1
    simp only [SimpleGraph.Walk.length_reverse]; omega

private lemma exists_hamiltonian_path_between_of_chvatal {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card V)
    (hchv : ∀ r : ℕ, 1 ≤ r → 2 * r < Fintype.card V + 1 →
      r ≤ (Finset.univ.filter fun v : V ↦ H.degree v ≤ r).card + (if r = 1 then 0 else 1) →
      False)
    (a b : V) (hab : a ≠ b) :
    ∃ q : H.Walk a b, q.IsPath ∧ q.length + 1 = Fintype.card V := by
  classical
  let Hext : SimpleGraph (Option V) :=
    { Adj := fun x y ↦ match x, y with
        | none, none => False
        | none, some v => v = a ∨ v = b
        | some v, none => v = a ∨ v = b
        | some x, some y => H.Adj x y
      symm := ⟨fun x y h ↦ match x, y, h with
        | none, none, h => h | none, some _, h => h
        | some _, none, h => h | some _, some _, h => h.symm⟩
      loopless := ⟨fun x h ↦ match x, h with
        | none, h => h | some x, h => H.loopless.irrefl x h⟩ }
  have hcardOpt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hdeg_none : Hext.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : Hext.neighborFinset none = {some a, some b} := by
      ext x
      cases x with
      | none => simp [SimpleGraph.mem_neighborFinset, Hext]
      | some v => simp [SimpleGraph.mem_neighborFinset, Hext]
    rw [hnb, Finset.card_pair fun h ↦ hab (Option.some.inj h)]
  have hHext_ham : Hext.IsHamiltonian := by
    refine isHamiltonian_of_card_degree_le_lt Hext (by omega) ?_
    intro r hr1 hr2
    by_contra hVr; push Not at hVr
    let Vr := Finset.univ.filter fun x : Option V ↦ Hext.degree x ≤ r
    let VrW := Finset.univ.filter fun v : V ↦ H.degree v ≤ r
    have hVrW_eq : VrW.card = (Finset.univ.filter fun v : V ↦ H.degree v ≤ r).card := rfl
    rcases eq_or_ne r 1 with rfl | hr_ne1
    · have hsub1 : Vr ⊆ VrW.image some := by
        intro x hx
        have hxd := (Finset.mem_filter.mp hx).2
        cases x with
        | none => omega
        | some v =>
          refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hle : H.degree v ≤ Hext.degree (some v) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn some
              (fun z hz ↦ by simpa [SimpleGraph.mem_neighborFinset, Hext] using hz)
              (fun _ _ _ _ h ↦ Option.some_injective _ h)
          exact hle.trans hxd
      have hc := (Finset.card_le_card hsub1).trans
        (Finset.card_image_le.trans (le_of_eq hVrW_eq))
      dsimp only [Vr] at hc
      have h1 := hchv 1 le_rfl (by omega)
      simp only [↓reduceIte, add_zero] at h1
      exact h1 (by omega)
    · have hsub : Vr ⊆ insert none (VrW.image some) := by
        intro x hx
        have hxd := (Finset.mem_filter.mp hx).2
        cases x with
        | none => exact Finset.mem_insert_self _ _
        | some v =>
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hle : H.degree v ≤ Hext.degree (some v) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn some
              (fun z hz ↦ by simpa [SimpleGraph.mem_neighborFinset, Hext] using hz)
              (fun _ _ _ _ h ↦ Option.some_injective _ h)
          exact hle.trans hxd
      have hc := Finset.card_le_card hsub
      have hc2 : (insert none (VrW.image some)).card ≤ VrW.card + 1 :=
        (Finset.card_insert_le _ _).trans
          (by rw [Finset.card_image_of_injective _ (Option.some_injective _)])
      rw [hVrW_eq] at hc2
      dsimp only [Vr] at hc
      exact hchv r hr1 (by omega) (by simp [hr_ne1]; omega)
  obtain ⟨a_e, c_e, hc_e⟩ := hHext_ham (by omega)
  have hc_e_len : c_e.length = Fintype.card V + 1 := by rw [hc_e.length_eq, hcardOpt]
  have hnone_mem : (none : Option V) ∈ c_e.support := by
    have hsub : c_e.support.tail.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hc_e.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, hc_e_len, hcardOpt]; omega
    exact List.mem_of_mem_tail (List.mem_toFinset.mp (hsub ▸ Finset.mem_univ _))
  obtain ⟨R₁, R₂, hc_e_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hnone_mem
  let c_none : Hext.Walk none none := R₂.append R₁
  have hc_app : (R₁.append R₂).IsCycle := hc_e_eq ▸ hc_e.isCycle
  have hc_none_len : c_none.length = Fintype.card V + 1 := by
    have h1 := congrArg SimpleGraph.Walk.length hc_e_eq
    simp only [SimpleGraph.Walk.length_append] at h1
    change c_e.length = R₁.length + R₂.length at h1
    dsimp [c_none]; rw [SimpleGraph.Walk.length_append]; omega
  have hc_none : c_none.IsCycle := by
    by_cases hR1 : R₁.Nil
    · cases hR1; simpa [c_none] using hc_app
    · by_cases hR2 : R₂.Nil
      · cases hR2; simpa [c_none] using hc_app
      · have hnod := hc_app.support_nodup
        rw [SimpleGraph.Walk.tail_support_append, List.nodup_append'] at hnod
        exact (hc_app.isPath_of_append_right hR1).isCycle_append
          (hc_app.isPath_of_append_left hR2) hnod.2.2.symm
          (by
            dsimp [c_none] at hc_none_len
            rw [SimpleGraph.Walk.length_append] at hc_none_len
            omega)
  have hex_mid : ∀ {u v : Option V} (w : Hext.Walk u v) (hu : u = none) (hv : v = none),
      w.length = Fintype.card V + 1 → (hu ▸ hv ▸ w).IsCycle →
      ∃ (x₁ x₂ : Option V) (p_mid : Hext.Walk x₁ x₂),
        Hext.Adj none x₁ ∧ Hext.Adj none x₂ ∧
        p_mid.IsPath ∧ p_mid.length + 1 = Fintype.card V ∧ ∀ z ∈ p_mid.support, z ≠ none := by
    intro u v w hu hv hw_len hw_cyc
    subst hu hv
    rcases w with _ | ⟨hadj_1, c_tail⟩
    · simp at hw_len
    · rename_i x₁
      have hc_tail : c_tail.IsPath := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hw_cyc |>.1
      have hc_tail_len : c_tail.length = Fintype.card V := by simp at hw_len; omega
      have hrev_isPath : c_tail.reverse.IsPath := hc_tail.reverse
      rcases hrev_eq : c_tail.reverse with _ | ⟨hadj_2, p_mid_rev⟩
      · have h1 := congrArg SimpleGraph.Walk.length hrev_eq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at h1
        exact absurd (h1.symm.trans hc_tail_len) (by omega)
      · rename_i x₂
        rw [hrev_eq] at hrev_isPath
        have hp_mid_rev : p_mid_rev.IsPath := hrev_isPath.of_cons
        have hp_mid_rev_len : p_mid_rev.length + 1 = Fintype.card V := by
          have h1 := congrArg SimpleGraph.Walk.length hrev_eq
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1; omega
        have hno_none_rev : ∀ z ∈ p_mid_rev.support, z ≠ none := fun z hz hzn ↦ by
          subst hzn
          exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hrev_isPath).2 hz
        refine ⟨x₁, x₂, p_mid_rev.reverse, hadj_1, hadj_2, hp_mid_rev.reverse,
          by simp [hp_mid_rev_len], fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        exact hno_none_rev z hz
  obtain ⟨x₁, x₂, p_mid, hadj_1, hadj_2, hp_mid, hp_mid_len, hno_none⟩ :=
    hex_mid c_none rfl rfl hc_none_len hc_none
  have hx₁_ab : x₁ = some a ∨ x₁ = some b := by
    cases x₁ with
    | none => exact (Hext.loopless.irrefl none hadj_1).elim
    | some w => simp only [Hext] at hadj_1; rcases hadj_1 with rfl | rfl <;> simp
  have hx₂_ab : x₂ = some a ∨ x₂ = some b := by
    cases x₂ with
    | none => exact (Hext.loopless.irrefl none hadj_2).elim
    | some w => simp only [Hext] at hadj_2; rcases hadj_2 with rfl | rfl <;> simp
  have hlift : ∀ {u v : Option V} (w : Hext.Walk u v) (hp : w.IsPath) (a₀ b₀ : V),
      u = some a₀ → v = some b₀ → (∀ z ∈ w.support, z ≠ none) →
      ∃ q : H.Walk a₀ b₀, q.IsPath ∧ q.length = w.length ∧ ∀ z ∈ q.support, some z ∈ w.support := by
    intro u v w
    induction w with
    | nil =>
      intro _ a₀ b₀ hu hv _
      obtain rfl : a₀ = b₀ := Option.some.inj (hu.symm.trans hv)
      exact ⟨.nil, .nil, rfl, fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz
        simp [hu]⟩
    | @cons u c v hadj_uc w' ih_w =>
      intro hp a₀ b₀ hu hv hall
      cases u with
      | none => exact absurd hu (by simp)
      | some u₀ =>
        obtain rfl := Option.some.inj hu
        rcases c with _ | wc
        · exact (hall none (List.mem_cons_of_mem _ w'.start_mem_support) rfl).elim
        · have hp_cons := (SimpleGraph.Walk.cons_isPath_iff hadj_uc w').mp hp
          obtain ⟨q', hq', hq'_len, hq'_supp⟩ :=
            ih_w hp_cons.1 wc b₀ rfl hv fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
          have hadj' : H.Adj u₀ wc := hadj_uc
          refine ⟨.cons hadj' q', hq'.cons fun hmem ↦ hp_cons.2 (hq'_supp u₀ hmem),
            by simp [hq'_len], ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hq'_supp z hz')
  have hne_end : x₁ ≠ x₂ := by
    intro heq; subst heq
    cases p_mid with
    | nil => simp at hp_mid_len; omega
    | cons _ _ => simp at hp_mid
  rcases hx₁_ab with rfl | rfl <;> rcases hx₂_ab with rfl | rfl
  · exact (hne_end rfl).elim
  · obtain ⟨q_mid, hq_mid, hq_mid_len, _⟩ := hlift p_mid hp_mid a b rfl rfl hno_none
    exact ⟨q_mid, hq_mid, by omega⟩
  · obtain ⟨q_mid, hq_mid, hq_mid_len, _⟩ := hlift p_mid hp_mid b a rfl rfl hno_none
    exact ⟨q_mid.reverse, hq_mid.reverse, by simp [hq_mid_len, hp_mid_len]⟩
  · exact (hne_end rfl).elim

/-- Chvátal degree-sum Hamiltonicity for a graph `H` on `k - 2` vertices (`|B| = 1`) with minimum
degree at least `p - 1` and strictly more edges than the path-Turán residual bound. -/
lemma isHamiltonian_of_WB_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k p : ℕ} (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hcard : Fintype.card V = k - 2) (hmin : ∀ v : V, p - 1 ≤ H.degree v)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (p - 1) < 2 * H.edgeFinset.card) :
    H.IsHamiltonian := by
  classical
  refine isHamiltonian_of_card_degree_le_lt H (by omega) ?_
  intro j hj1 hj2
  by_contra hVj; push Not at hVj
  let Vj := Finset.univ.filter fun u : V ↦ H.degree u ≤ j
  have hVj' : j ≤ Vj.card := by convert hVj
  have hj_ge : p - 1 ≤ j := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Vj.card)
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := hmin u
    omega
  have hdeg_le : ∀ u : V, H.degree u ≤ k - 3 := fun u ↦ by
    have := H.degree_lt_card_verts u; omega
  have hmiss : ∑ u : V, (k - 3 - H.degree u) = (k - 2) * (k - 3) - 2 * H.edgeFinset.card := by
    have h1 : ∑ u : V, ((k - 3 - H.degree u) + H.degree u) = ∑ _u : V, (k - 3) :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_le u)
    rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, hcard, smul_eq_mul] at h1
    exact Nat.eq_sub_of_add_eq h1
  have hVj_sum : j * (k - 3 - j) ≤ ∑ u : V, (k - 3 - H.degree u) := by
    calc j * (k - 3 - j) ≤ Vj.card * (k - 3 - j) := Nat.mul_le_mul_right _ hVj'
      _ = ∑ _u ∈ Vj, (k - 3 - j) := by simp
      _ ≤ ∑ u ∈ Vj, (k - 3 - H.degree u) :=
          Finset.sum_le_sum fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
      _ ≤ ∑ u : V, (k - 3 - H.degree u) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hub : 2 * H.edgeFinset.card ≤ (k - 2) * (k - 3) := by
    have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
    rw [hcard, two_mul_choose_two, show k - 2 - 1 = k - 3 by omega] at this
    exact this
  exact chvatal_HB_one_contradiction hk hp2 hp_lt (by omega) hj_ge hgt hub (hmiss ▸ hVj_sum)

/-- Chvátal degree-sum Hamiltonian-path existence between any two distinct vertices of a graph `H`
on `k - 3` vertices (`|B| = 2`) with minimum degree at least `p - 2` and strictly more edges than
the path-Turán residual bound. -/
lemma exists_hamiltonian_path_between_WB_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k p : ℕ} (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hcard : Fintype.card V = k - 3) (hmin : ∀ v : V, p - 2 ≤ H.degree v)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 4 * (p - 1) < 2 * H.edgeFinset.card)
    (a b : V) (hab : a ≠ b) :
    ∃ q : H.Walk a b, q.IsPath ∧ q.length = k - 4 := by
  obtain ⟨q, hq, hq_len⟩ := exists_hamiltonian_path_between_of_chvatal H (by omega)
    (fun r hr1 hr2 hVr ↦ by
      have hVr_pos : 0 < (Finset.univ.filter fun v : V ↦ H.degree v ≤ r).card := by
        split_ifs at hVr <;> omega
      have hr_ge : p - 2 ≤ r := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hVr_pos
        have h1 := (Finset.mem_filter.mp hu).2
        have h2 := hmin u
        omega
      have hdeg_le : ∀ v : V, H.degree v ≤ k - 4 := fun v ↦ by
        have := H.degree_lt_card_verts v; omega
      have hmiss : ∑ v : V, (k - 4 - H.degree v) = (k - 3) * (k - 4) - 2 * H.edgeFinset.card := by
        have h1 : ∑ v : V, ((k - 4 - H.degree v) + H.degree v) = ∑ _v : V, (k - 4) :=
          Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg_le v)
        rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
          Finset.card_univ, hcard, smul_eq_mul] at h1
        exact Nat.eq_sub_of_add_eq h1
      have hVr_sum : (r - 1) * (k - 4 - r) ≤ ∑ v : V, (k - 4 - H.degree v) := by
        rcases eq_or_ne r 1 with rfl | hr_ne1
        · simp
        · calc (r - 1) * (k - 4 - r) ≤
                (Finset.univ.filter fun v : V ↦ H.degree v ≤ r).card * (k - 4 - r) :=
              Nat.mul_le_mul_right _ (by simp [hr_ne1] at hVr; omega)
            _ = ∑ _v ∈ Finset.univ.filter fun v : V ↦ H.degree v ≤ r, (k - 4 - r) := by simp
            _ ≤ ∑ v ∈ Finset.univ.filter fun v : V ↦ H.degree v ≤ r, (k - 4 - H.degree v) :=
                Finset.sum_le_sum fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
            _ ≤ ∑ v : V, (k - 4 - H.degree v) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hub : 2 * H.edgeFinset.card ≤ (k - 3) * (k - 4) := by
        have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
        rw [hcard, two_mul_choose_two, show k - 3 - 1 = k - 4 by omega] at this
        exact this
      exact chvatal_HB_two_contradiction hk hp2 hp_lt hr1 (by omega) hr_ge hgt hub
        (hmiss ▸ hVr_sum))
    a b hab
  exact ⟨q, hq, by omega⟩

/-- Chvátal degree-sum Hamiltonicity for a graph `H` on `k - 1 - b` vertices (`3 ≤ b ≤ p - 1`) with
minimum degree at least `p - b` and strictly more edges than the path-Turán residual bound. -/
lemma isHamiltonian_of_WB_ge3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k p b : ℕ} (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hb3 : 3 ≤ b) (hb_lt : b ≤ p - 1)
    (hcard : Fintype.card V = k - 1 - b) (hmin : ∀ v : V, p - b ≤ H.degree v)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (b * (p - 1)) < 2 * H.edgeFinset.card) :
    H.IsHamiltonian := by
  classical
  refine isHamiltonian_of_card_degree_le_lt H (by omega) ?_
  intro j hj1 hj2
  by_contra hVj; push Not at hVj
  let Vj := Finset.univ.filter fun u : V ↦ H.degree u ≤ j
  have hVj' : j ≤ Vj.card := by convert hVj
  have hj_ge : p - b ≤ j := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Vj.card)
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := hmin u
    omega
  have hdeg_le : ∀ u : V, H.degree u ≤ k - 2 - b := fun u ↦ by
    have := H.degree_lt_card_verts u; omega
  have hmiss : ∑ u : V, (k - 2 - b - H.degree u) =
      (k - 1 - b) * (k - 2 - b) - 2 * H.edgeFinset.card := by
    have h1 : ∑ u : V, ((k - 2 - b - H.degree u) + H.degree u) = ∑ _u : V, (k - 2 - b) :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_le u)
    rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, hcard, smul_eq_mul] at h1
    exact Nat.eq_sub_of_add_eq h1
  have hVj_sum : j * (k - 2 - b - j) ≤ ∑ u : V, (k - 2 - b - H.degree u) := by
    calc j * (k - 2 - b - j) ≤ Vj.card * (k - 2 - b - j) := Nat.mul_le_mul_right _ hVj'
      _ = ∑ _u ∈ Vj, (k - 2 - b - j) := by simp
      _ ≤ ∑ u ∈ Vj, (k - 2 - b - H.degree u) :=
          Finset.sum_le_sum fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
      _ ≤ ∑ u : V, (k - 2 - b - H.degree u) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hub : 2 * H.edgeFinset.card ≤ (k - 1 - b) * (k - 2 - b) := by
    have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
    rw [hcard, two_mul_choose_two, show k - 1 - b - 1 = k - 2 - b by omega] at this
    exact this
  exact chvatal_HB_contradiction hk hp2 hp_lt hb3 hb_lt hj1 (by omega) hj_ge hgt hub
    (hmiss ▸ hVj_sum)

/-- Every finite simple graph admitting at least one cycle possesses a cycle of maximum length. -/
lemma exists_longest_isCycle {W : Type*} [Finite W] (H : SimpleGraph W)
    (hex : ∃ (a : W) (c : H.Walk a a), c.IsCycle) :
    ∃ (a : W) (c : H.Walk a a), c.IsCycle ∧
      ∀ (b : W) (c' : H.Walk b b), c'.IsCycle → c'.length ≤ c.length := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let P : ℕ → Prop := fun m ↦ ∀ (b : W) (c' : H.Walk b b), c'.IsCycle → c'.length ≤ m
  have hP : ∃ m, P m := ⟨Fintype.card W, fun b c' hc' ↦ by
    have hnod := hc'.support_nodup
    have hlen : c'.support.tail.length = c'.length := by
      have h1 := SimpleGraph.Walk.length_support c'
      rw [← SimpleGraph.Walk.cons_tail_support c', List.length_cons] at h1; omega
    rw [← hlen]
    exact hnod.length_le_card⟩
  let m₀ := Nat.find hP
  have hm₀ : P m₀ := Nat.find_spec hP
  have hm₀_pos : 1 ≤ m₀ := by
    obtain ⟨a₀, c₀, hc₀⟩ := hex
    have h3 := hc₀.three_le_length
    have hle := hm₀ a₀ c₀ hc₀
    omega
  have hnot : ¬ P (m₀ - 1) := Nat.find_min hP (by omega)
  unfold P at hnot
  push Not at hnot
  obtain ⟨a, c, hc, hgt⟩ := hnot
  exact ⟨a, c, hc, fun b c' hc' ↦ by have := hm₀ b c' hc'; omega⟩

private lemma getVert_take_of_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (m i : ℕ) (him : i ≤ m) :
    (p.take m).getVert i = p.getVert i := by
  induction p generalizing m i with
  | nil => cases m <;> simp [SimpleGraph.Walk.take]
  | cons hadj p ih =>
    cases m with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact SimpleGraph.Walk.getVert_zero _
    | succ m =>
      cases i with
      | zero => exact SimpleGraph.Walk.getVert_zero _
      | succ i =>
        simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.getVert_cons_succ]
        exact ih m i (by omega)

/-- For any longest cycle `c` in `G` and any vertex `x` outside `c`, the cyclic successors along `c`
of the neighbors of `x` on `c` form an independent set `A_plus` of cardinality equal to the number
of neighbors of `x` on `c`, with no vertex of `A_plus` adjacent to `x`. -/
lemma exists_indep_succ_of_longest_isCycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v₀ x : Fin n} (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hmax : ∀ (a : Fin n) (c' : G.Walk a a), c'.IsCycle → c'.length ≤ c.length)
    (hx_not : x ∉ c.support.toFinset) :
    ∃ A_plus : Finset (Fin n),
      A_plus ⊆ c.support.toFinset ∧
      A_plus.card = (c.support.toFinset.filter (G.Adj x)).card ∧
      (∀ u ∈ A_plus, ∀ v ∈ A_plus, ¬ G.Adj u v) ∧
      (∀ u ∈ A_plus, ¬ G.Adj x u) := by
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
    obtain ⟨r, hr_eq, hr_le⟩ :=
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
        p.IsPath ∧ p.length = d ∧ ∀ z ∈ p.support, ∃ m ≤ d, z = cVert (a + m) := by
    intro a d
    induction d with
    | zero =>
      intro _
      refine ⟨.nil, .nil, rfl, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨0, le_rfl, hz⟩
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
          have h1 := hcVert_inj ((a + (d + 1)) % L) ((a + m) % L)
            (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos)
          apply h1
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
      refine ⟨p.append (.cons hadj_end .nil), ?_, by simp [hplen], fun z hz ↦ ?_⟩
      · exact (SimpleGraph.Walk.isPath_append p (.cons hadj_end .nil)).mpr
          ⟨hp, .nil, fun w hw₁ hw₂ ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.mem_singleton] at hw₂
            subst hw₂
            exact hnot_mem hw₁⟩
      · rcases (SimpleGraph.Walk.mem_support_append_iff p (.cons hadj_end .nil)).mp hz with
          hz1 | hz2
        · obtain ⟨m, hm_le, hm_eq⟩ := hpsupp z hz1
          exact ⟨m, by omega, hm_eq⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl
          · exact ⟨d, by omega, rfl⟩
          · exact ⟨d + 1, le_rfl, rfl⟩
  let N_c := c.support.toFinset.filter (G.Adj x)
  let idxOf : Fin n → ℕ := fun u ↦
    if hu : u ∈ c.support.toFinset then Classical.choose (hcVert_surj u hu) else 0
  have hidx_spec : ∀ u ∈ c.support.toFinset, idxOf u < L ∧ cVert (idxOf u) = u := by
    intro u hu
    simp only [idxOf, hu, ↓reduceDIte]
    exact Classical.choose_spec (hcVert_surj u hu)
  let succVert : Fin n → Fin n := fun u ↦ cVert (idxOf u + 1)
  let A_plus : Finset (Fin n) := N_c.image succVert
  have hsucc_inj : Set.InjOn succVert (N_c : Set (Fin n)) := by
    intro u hu v hv heq
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hv_mem := (Finset.mem_filter.mp hv).1
    obtain ⟨hiu, hcu⟩ := hidx_spec u hu_mem
    obtain ⟨hiv, hcv⟩ := hidx_spec v hv_mem
    have hmod : (idxOf u + 1) % L = (idxOf v + 1) % L := by
      apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos)
      dsimp only [succVert, cVert] at heq ⊢
      rw [Nat.mod_mod, Nat.mod_mod]
      exact heq
    have hidx_eq : idxOf u = idxOf v := by
      by_cases hiu1 : idxOf u + 1 = L
      · have h0 : (idxOf u + 1) % L = 0 := by rw [hiu1, Nat.mod_self]
        rw [h0] at hmod
        by_cases hiv1 : idxOf v + 1 = L
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod
        by_cases hiv1 : idxOf v + 1 = L
        · rw [hiv1, Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    rw [← hcu, ← hcv, hidx_eq]
  have hno_adj_x : ∀ u ∈ A_plus, ¬ G.Adj x u := by
    intro u hu hadj_xu
    obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hw_mem, hadj_xw⟩ := Finset.mem_filter.mp hwN
    obtain ⟨hiw, hcw⟩ := hidx_spec w hw_mem
    obtain ⟨p_seg, hp_seg, hp_seg_len, hp_seg_supp⟩ := hex_cSeg (idxOf w + 1) (L - 1) (by omega)
    have hend_eq : cVert (idxOf w + 1 + (L - 1)) = w := by
      nth_rw 2 [← hcw]
      rw [show idxOf w + 1 + (L - 1) = idxOf w + L by omega]
      dsimp only [cVert]
      rw [Nat.add_mod_right]
    have hadj_end_x : G.Adj (cVert (idxOf w + 1 + (L - 1))) x := by
      rw [hend_eq]; exact hadj_xw.symm
    have hdisj : (SimpleGraph.Walk.nil : G.Walk x x).support.Disjoint p_seg.support := by
      rw [List.disjoint_left]
      intro z hz1 hz2
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz1
      subst hz1
      obtain ⟨m, _, hmx⟩ := hp_seg_supp z hz2
      exact hx_not (hmx ▸ hcVert_mem _)
    have he_ne : s(x, cVert (idxOf w + 1)) ≠ s(cVert (idxOf w + 1 + (L - 1)), x) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, h2⟩
      · exact hx_not (hx_eq ▸ hcVert_mem _)
      · rw [hend_eq] at h2
        nth_rw 2 [← hcw] at h2
        have hmod : (idxOf w + 1) % L = idxOf w := by
          apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hiw
          dsimp only [cVert] at h2 ⊢
          rw [Nat.mod_mod]; exact h2
        by_cases hiw1 : idxOf w + 1 = L
        · rw [hiw1, Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    let c' : G.Walk x x :=
      .cons hadj_xu (p_seg.append (.cons hadj_end_x SimpleGraph.Walk.nil))
    have hc' : c'.IsCycle :=
      SimpleGraph.Walk.IsPath.nil.isCycle_cons_append_cons_reverse
        hp_seg hdisj hadj_xu hadj_end_x he_ne
    have hle := hmax x c' hc'
    simp only [c', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_nil, hp_seg_len] at hle
    omega
  refine ⟨A_plus, fun u hu ↦ ?_, Finset.card_image_of_injOn hsucc_inj,
    fun u₁ hu₁ u₂ hu₂ hadj12 ↦ ?_, hno_adj_x⟩
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
    exact hcVert_mem _
  · obtain ⟨w₁, hw₁N, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨w₂, hw₂N, rfl⟩ := Finset.mem_image.mp hu₂
    obtain ⟨hw₁_mem, hadj_xw₁⟩ := Finset.mem_filter.mp hw₁N
    obtain ⟨hw₂_mem, hadj_xw₂⟩ := Finset.mem_filter.mp hw₂N
    obtain ⟨hi₁, hcw₁⟩ := hidx_spec w₁ hw₁_mem
    obtain ⟨hi₂, hcw₂⟩ := hidx_spec w₂ hw₂_mem
    have hne12 : idxOf w₁ ≠ idxOf w₂ := fun heq ↦ by
      have : succVert w₁ = succVert w₂ := by simp [succVert, heq]
      rw [this] at hadj12
      exact G.loopless.irrefl _ hadj12
    have h_ordered : ∀ (a b : Fin n), a ∈ c.support.toFinset → b ∈ c.support.toFinset →
        G.Adj x a → G.Adj x b → idxOf a < idxOf b →
        ¬ G.Adj (succVert a) (succVert b) := by
      intro a b ha_mem hb_mem hadj_xa hadj_xb hlt hadj_ab
      obtain ⟨hia, hca⟩ := hidx_spec a ha_mem
      obtain ⟨hib, hcb⟩ := hidx_spec b hb_mem
      have hne_succ : idxOf a + 1 ≠ idxOf b := fun heq ↦ by
        apply hno_adj_x (succVert a) (Finset.mem_image.mpr ⟨a,
          Finset.mem_filter.mpr ⟨ha_mem, hadj_xa⟩, rfl⟩)
        dsimp only [succVert]
        rw [heq, hcb]
        exact hadj_xb
      let d₁ := idxOf b - (idxOf a + 1)
      let d₂ := L - 2 - d₁
      obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := hex_cSeg (idxOf a + 1) d₁ (by omega)
      obtain ⟨p₂_raw, hp₂_raw, hp₂_raw_len, hp₂_raw_supp⟩ := hex_cSeg (idxOf b + 1) d₂ (by omega)
      have hp₁_end : cVert (idxOf a + 1 + d₁) = b := by
        rw [show idxOf a + 1 + d₁ = idxOf b by omega, hcb]
      have hp₂_end : cVert (idxOf b + 1 + d₂) = a := by
        have h1 : cVert (idxOf b + 1 + d₂) = cVert (idxOf a) := by
          rw [show idxOf b + 1 + d₂ = idxOf a + L by omega]
          dsimp only [cVert]; rw [Nat.add_mod_right]
        exact h1.trans hca
      have hadj_p₂_x : G.Adj (cVert (idxOf b + 1 + d₂)) x := by
        rw [hp₂_end]; exact hadj_xa.symm
      have hadj_p₁_x : G.Adj x (cVert (idxOf a + 1 + d₁)) := by
        rw [hp₁_end]; exact hadj_xb
      let p₂ : G.Walk (succVert b) x := p₂_raw.append (.cons hadj_p₂_x .nil)
      have hp₂ : p₂.IsPath :=
        (SimpleGraph.Walk.isPath_append p₂_raw (.cons hadj_p₂_x .nil)).mpr
          ⟨hp₂_raw, .nil, fun z hz1 hz2 ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.mem_singleton] at hz2
            obtain ⟨m, _, hmz⟩ := hp₂_raw_supp z hz1
            rw [hz2] at hmz
            exact hx_not (hmz ▸ hcVert_mem _)⟩
      have hdisj12 : p₁.support.Disjoint p₂.support := by
        rw [List.disjoint_left]
        intro z hz1 hz2
        obtain ⟨m₁, hm₁_le, hz1_eq⟩ := hp₁_supp z hz1
        rcases (SimpleGraph.Walk.mem_support_append_iff p₂_raw (.cons hadj_p₂_x .nil)).mp hz2 with
          hz2a | hz2b
        · obtain ⟨m₂, hm₂_le, hm₂_eq⟩ := hp₂_raw_supp z hz2a
          rw [hz1_eq] at hm₂_eq
          have hmod : (idxOf a + 1 + m₁) % L = (idxOf b + 1 + m₂) % L := by
            apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos)
            dsimp only [cVert] at hm₂_eq ⊢
            rw [Nat.mod_mod, Nat.mod_mod]
            exact hm₂_eq
          by_cases hwrap : idxOf b + 1 + m₂ < L
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hwrap] at hmod; omega
          · have hsubL : idxOf b + 1 + m₂ - L < L := by omega
            have hmod' : (idxOf b + 1 + m₂) % L = idxOf b + 1 + m₂ - L := by
              have h1 : idxOf b + 1 + m₂ = (idxOf b + 1 + m₂ - L) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hsubL]
            rw [Nat.mod_eq_of_lt (by omega), hmod'] at hmod; omega
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz2b
          rcases hz2b with hz2_eq | hz2_eq
          · rw [hz1_eq, hp₂_end] at hz2_eq
            nth_rw 2 [← hca] at hz2_eq
            have hmod : (idxOf a + 1 + m₁) % L = idxOf a := by
              apply hcVert_inj _ _ (Nat.mod_lt _ hL_pos) hia
              dsimp only [cVert] at hz2_eq ⊢
              rw [Nat.mod_mod]; exact hz2_eq
            rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [hz2_eq] at hz1_eq
            exact hx_not (hz1_eq ▸ hcVert_mem _)
      have he_ne : s(cVert (idxOf a + 1), succVert b) ≠ s(x, cVert (idxOf a + 1 + d₁)) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, h2⟩
        · exact hx_not (hx_eq ▸ hcVert_mem _)
        · exact hx_not (h2 ▸ hcVert_mem _)
      let c' : G.Walk (succVert a) (succVert a) :=
        .cons hadj_ab (p₂.append (.cons hadj_p₁_x p₁.reverse))
      have hc' : c'.IsCycle :=
        hp₁.isCycle_cons_append_cons_reverse hp₂ hdisj12 hadj_ab hadj_p₁_x he_ne
      have hle := hmax (succVert a) c' hc'
      simp only [c', p₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil, hp₁_len, hp₂_raw_len] at hle
      omega
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · exact h_ordered w₁ w₂ hw₁_mem hw₂_mem hadj_xw₁ hadj_xw₂ hlt hadj12
    · exact h_ordered w₂ w₁ hw₂_mem hw₁_mem hadj_xw₂ hadj_xw₁ hgt hadj12.symm


end Papers.arxiv_2505_20652
