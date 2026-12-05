module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_17114.HypergraphColorings

/-!
# Generalized Crown Bound Helpers and the `k = 3` Case

This module provides the shared definitions and combinatorial machinery for
`Proposition \ref{prop:crown-bound}` (`[ZBW24]`):

* `crownHighDegVertices`: vertices of degree at least `(k - 1)^2 + 2`.
* `exists_kCrown_of_degree_sequence`: greedy `k`-crown construction from an edge whose vertices
  satisfy `deg(v_i) ≥ i * (k - 1) + 2`.
* `exists_pair_of_card_three_mem`: extraction of the two other vertices of a `3`-edge.
* `crown_bound_three`: the `k = 3` case `2 * #H.edges ≤ 3 * (|V| - s)` proved unconditionally via
  a rich-degree-5 discharging argument on `3`-crown-free linear `3`-uniform hypergraphs.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti TauCeti.UniformHypergraph

/-- The set of high-degree vertices of a `k`-uniform hypergraph with degree at least
`(k - 1)^2 + 2`. -/
def crownHighDegVertices {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) : Finset V :=
  univ.filter fun v => (k - 1) ^ 2 + 2 ≤ H.degree v

/-- Membership characterization for `crownHighDegVertices`. -/
theorem mem_crownHighDegVertices_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {v : V} :
    v ∈ crownHighDegVertices H ↔ (k - 1) ^ 2 + 2 ≤ H.degree v := by
  simp [crownHighDegVertices]

/-- **Greedy `k`-crown lemma**: if an edge `e₀ ∈ H.edges` of a linear `k`-uniform hypergraph admits
an enumeration `v : Fin k ≃ e₀` such that `H.degree (v i) ≥ i.val * (k - 1) + 2` for every
`i : Fin k`, then `H` contains a `k`-crown with base `e₀`. -/
theorem exists_kCrown_of_degree_sequence {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {e₀ : Finset V} (he₀ : e₀ ∈ H.edges)
    (v : Fin k ≃ e₀) (hdeg : ∀ i : Fin k, i.val * (k - 1) + 2 ≤ H.degree (v i).1) :
    Nonempty (KCrown H) := by
  classical
  have hbuild : ∀ t (ht : t ≤ k),
      ∃ p : Fin t → Finset V,
        (∀ i : Fin t, p i ∈ H.edges ∧ p i ≠ e₀ ∧
          (v ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).1 ∈ p i) ∧
        Pairwise fun i j : Fin t => Disjoint (p i) (p j) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hdisj⟩ := ih (Nat.le_of_succ_le ht)
      let wt : V := (v ⟨t, ht⟩).1
      have hwt_e0 : wt ∈ e₀ := (v ⟨t, ht⟩).2
      let U : Finset V :=
        univ.biUnion fun i : Fin t =>
          (p i).erase (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).1
      have hU_card : #U ≤ t * (k - 1) := by
        calc #U
            ≤ ∑ i : Fin t,
                #((p i).erase (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).1) :=
              card_biUnion_le
          _ = ∑ _i : Fin t, (k - 1) := by
              refine sum_congr rfl fun i _ => ?_
              rw [card_erase_of_mem (hp i).2.2, H.edge_card _ (hp i).1]
          _ = t * (k - 1) := by simp
      let bad : Finset (Finset V) := (H.incEdges wt).filter fun e => e ≠ e₀ ∧ (e ∩ U).Nonempty
      have hbad_le : #bad ≤ #U := by
        have hch : ∀ e ∈ bad, ∃ u ∈ U, u ∈ e ∧ u ≠ wt := by
          intro e he
          obtain ⟨he_inc, he_ne, u, hu⟩ := mem_filter.mp he
          obtain ⟨hue, huU⟩ := mem_inter.mp hu
          refine ⟨u, huU, hue, ?_⟩
          intro huw
          subst huw
          obtain ⟨i, -, hui⟩ := mem_biUnion.mp huU
          have hmem_pi : wt ∈ p i := mem_of_mem_erase hui
          have hne_vi :
              wt ≠ (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).1 :=
            ne_of_mem_erase hui
          have heq := hlin.eq_of_mem_of_ne hne_vi (hp i).1 he₀ hmem_pi (hp i).2.2 hwt_e0
            (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).2
          exact (hp i).2.1 heq
        refine card_le_card_of_injOn
          (fun e => if h : e ∈ bad then (hch e h).choose else wt) ?_ ?_
        · intro e he
          rw [mem_coe] at he ⊢
          dsimp only
          simp only [he, ↓reduceDIte]
          exact (hch e he).choose_spec.1
        · intro e₁ he₁ e₂ he₂ heq
          rw [mem_coe] at he₁ he₂
          dsimp only at heq
          simp only [he₁, he₂, ↓reduceDIte] at heq
          set u := (hch e₁ he₁).choose
          have hu1 := (hch e₁ he₁).choose_spec.2
          have hu2 := (hch e₂ he₂).choose_spec.2
          rw [← heq] at hu2
          have hi1 := mem_incEdges_iff.mp (mem_filter.mp he₁).1
          have hi2 := mem_incEdges_iff.mp (mem_filter.mp he₂).1
          exact hlin.eq_of_mem_of_ne hu1.2 hi1.1 hi2.1 hu1.1 hi1.2 hu2.1 hi2.2
      have hgood_pos : 0 < #((H.incEdges wt).erase e₀ \ bad) := by
        have he0_inc : e₀ ∈ H.incEdges wt := mem_incEdges_iff.mpr ⟨he₀, hwt_e0⟩
        have hbad_sub : bad ⊆ (H.incEdges wt).erase e₀ := fun e he =>
          mem_erase.mpr ⟨(mem_filter.mp he).2.1, (mem_filter.mp he).1⟩
        rw [card_sdiff_of_subset hbad_sub, card_erase_of_mem he0_inc]
        have hd := hdeg ⟨t, ht⟩
        rw [degree_def] at hd
        dsimp only [wt] at hd ⊢
        omega
      obtain ⟨e_new, he_new⟩ := card_pos.mp hgood_pos
      obtain ⟨he_er, he_nbad⟩ := mem_sdiff.mp he_new
      obtain ⟨he_ne0, he_inc⟩ := mem_erase.mp he_er
      obtain ⟨he_mem, hwt_mem⟩ := mem_incEdges_iff.mp he_inc
      have he_disj_U : Disjoint e_new U := by
        rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
        intro u hu
        exact he_nbad (mem_filter.mpr ⟨he_inc, he_ne0, ⟨u, hu⟩⟩)
      have he_disj_prev : ∀ i : Fin t, Disjoint e_new (p i) := by
        intro i
        rw [disjoint_left]
        intro u hu_new hu_pi
        by_cases hu_vi :
            u = (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).1
        · subst hu_vi
          have hne_wt :
              (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).1 ≠ wt := by
            intro h
            have hfin := v.injective (Subtype.ext h)
            have : i.val = t := congrArg Fin.val hfin
            omega
          exact he_ne0 (hlin.eq_of_mem_of_ne hne_wt he_mem he₀ hu_new hwt_mem
            (v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩).2 hwt_e0)
        · exact disjoint_left.mp he_disj_U hu_new
            (mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr ⟨hu_vi, hu_pi⟩⟩)
      let p' : Fin (t + 1) → Finset V := fun i =>
        if h : i.val < t then p ⟨i.val, h⟩ else e_new
      refine ⟨p', fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [p']
        split_ifs with h
        · exact hp ⟨i.val, h⟩
        · have hi : i.val = t := by omega
          refine ⟨he_mem, he_ne0, ?_⟩
          have hfin : (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin k) = ⟨t, ht⟩ := Fin.ext hi
          simpa only [hfin] using hwt_mem
      · dsimp only [p']
        by_cases hi : i.val < t <;> by_cases hj : j.val < t
        · simp only [hi, hj, ↓reduceDIte]
          exact hdisj fun h => hij (Fin.ext (congrArg (fun x : Fin t => x.val) h))
        · simp only [hi, hj, ↓reduceDIte]
          exact (he_disj_prev ⟨i.val, hi⟩).symm
        · simp only [hi, hj, ↓reduceDIte]
          exact he_disj_prev ⟨j.val, hj⟩
        · exact absurd (Fin.ext (by omega)) hij
  obtain ⟨petals, hpet, hdisj⟩ := hbuild k le_rfl
  exact ⟨{
    e0 := e₀
    petals := petals
    attach := fun i => (v i).1
    he0_mem := he₀
    hpetals_mem := fun i => (hpet i).1
    hpetals_ne_e0 := fun i => (hpet i).2.1
    hpetals_disj := hdisj
    hattach_inj := fun i j h => v.injective (Subtype.ext h)
    hattach_mem_e0 := fun i => (v i).2
    hattach_mem_petal := fun i => (hpet i).2.2
  }⟩

/-- Extract the two other vertices of a `3`-element finset `e` containing `v`. -/
theorem exists_pair_of_card_three_mem {V : Type*} [DecidableEq V] {e : Finset V}
    (hc : #e = 3) {v : V} (hv : v ∈ e) :
    ∃ a b : V, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ e = {v, a, b} := by
  have hc2 : #(e.erase v) = 2 := by rw [card_erase_of_mem hv, hc]
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc2
  have ha : a ∈ e.erase v := by rw [heq]; simp
  have hb : b ∈ e.erase v := by rw [heq]; simp
  refine ⟨a, b, hab, ne_of_mem_erase ha, ne_of_mem_erase hb, ?_⟩
  rw [← insert_erase hv, heq]

/-- Helper for `k = 3`: build a `KCrown H` explicitly from a base edge `{v₁, v₂, v₃}` and three
pairwise disjoint petals `p₁, p₂, p₃` distinct from the base edge. -/
private theorem mk_three_crown {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {e₀ p₁ p₂ p₃ : Finset V} (he₀ : e₀ ∈ H.edges) (he₀_eq : e₀ = {v₁, v₂, v₃})
    (hp₁ : p₁ ∈ H.edges) (hp₂ : p₂ ∈ H.edges) (hp₃ : p₃ ∈ H.edges)
    (hne₁ : p₁ ≠ e₀) (hne₂ : p₂ ≠ e₀) (hne₃ : p₃ ≠ e₀)
    (hm₁ : v₁ ∈ p₁) (hm₂ : v₂ ∈ p₂) (hm₃ : v₃ ∈ p₃)
    (hd12 : Disjoint p₁ p₂) (hd13 : Disjoint p₁ p₃) (hd23 : Disjoint p₂ p₃) :
    Nonempty (KCrown H) := by
  refine ⟨{
    e0 := e₀
    petals := ![p₁, p₂, p₃]
    attach := ![v₁, v₂, v₃]
    he0_mem := he₀
    hpetals_mem := fun i => by fin_cases i <;> assumption
    hpetals_ne_e0 := fun i => by fin_cases i <;> assumption
    hpetals_disj := fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
    hattach_inj := fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all
    hattach_mem_e0 := fun i => by subst he₀_eq; fin_cases i <;> simp
    hattach_mem_petal := fun i => by fin_cases i <;> assumption
  }⟩

/-- Key structural lemma for `k = 3`: in a `3`-crown-free linear `3`-uniform hypergraph `H`, if an
edge `e₀ = {v₁, v₂, v₃}` satisfies `H.degree v₁ ≥ 4`, `H.degree v₂ = 5`, `H.degree v₃ = 5`, then
both `v₂` and `v₃` are *rich* — each lies in at least `2` hyperedges whose other two vertices both
have degree at most `3`. -/
private theorem deg5_rich_of_heavy_edge {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnocrown : IsEmpty (KCrown H))
    {e₀ : Finset V} (he₀ : e₀ ∈ H.edges) {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (he₀_eq : e₀ = {v₁, v₂, v₃})
    (hd1 : 4 ≤ H.degree v₁) (hd2 : H.degree v₂ = 5) (hd3 : H.degree v₃ = 5) :
    2 ≤ #((H.incEdges v₂).filter fun e => ∀ u ∈ e.erase v₂, H.degree u ≤ 3) ∧
      2 ≤ #((H.incEdges v₃).filter fun e => ∀ u ∈ e.erase v₃, H.degree u ≤ 3) := by
  classical
  have hv1 : v₁ ∈ e₀ := by rw [he₀_eq]; simp
  have hv2 : v₂ ∈ e₀ := by rw [he₀_eq]; simp
  have hv3 : v₃ ∈ e₀ := by rw [he₀_eq]; simp
  let E₁ := (H.incEdges v₁).erase e₀
  let E₂ := (H.incEdges v₂).erase e₀
  let E₃ := (H.incEdges v₃).erase e₀
  have hE1_card : 3 ≤ #E₁ := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, hv1⟩), ← degree_def]; omega
  have hE2_card : #E₂ = 4 := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, hv2⟩), ← degree_def]; omega
  have hE3_card : #E₃ = 4 := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₀, hv3⟩), ← degree_def]; omega
  have hnot_v1_E2 : ∀ f ∈ E₂, v₁ ∉ f := fun f hf h =>
    (mem_erase.mp hf).1 (hlin.eq_of_mem_of_ne h12 (mem_incEdges_iff.mp (mem_erase.mp hf).2).1 he₀
      h (mem_incEdges_iff.mp (mem_erase.mp hf).2).2 hv1 hv2)
  have hnot_v3_E2 : ∀ f ∈ E₂, v₃ ∉ f := fun f hf h =>
    (mem_erase.mp hf).1 (hlin.eq_of_mem_of_ne h23.symm (mem_incEdges_iff.mp (mem_erase.mp hf).2).1
      he₀ h (mem_incEdges_iff.mp (mem_erase.mp hf).2).2 hv3 hv2)
  have hnot_v1_E3 : ∀ g ∈ E₃, v₁ ∉ g := fun g hg h =>
    (mem_erase.mp hg).1 (hlin.eq_of_mem_of_ne h13 (mem_incEdges_iff.mp (mem_erase.mp hg).2).1 he₀
      h (mem_incEdges_iff.mp (mem_erase.mp hg).2).2 hv1 hv3)
  have hnot_v2_E3 : ∀ g ∈ E₃, v₂ ∉ g := fun g hg h =>
    (mem_erase.mp hg).1 (hlin.eq_of_mem_of_ne h23 (mem_incEdges_iff.mp (mem_erase.mp hg).2).1 he₀
      h (mem_incEdges_iff.mp (mem_erase.mp hg).2).2 hv2 hv3)
  have hnot_v2_E1 : ∀ e ∈ E₁, v₂ ∉ e := fun e he h =>
    (mem_erase.mp he).1 (hlin.eq_of_mem_of_ne h12.symm (mem_incEdges_iff.mp (mem_erase.mp he).2).1
      he₀ h (mem_incEdges_iff.mp (mem_erase.mp he).2).2 hv2 hv1)
  have hnot_v3_E1 : ∀ e ∈ E₁, v₃ ∉ e := fun e he h =>
    (mem_erase.mp he).1 (hlin.eq_of_mem_of_ne h13.symm (mem_incEdges_iff.mp (mem_erase.mp he).2).1
      he₀ h (mem_incEdges_iff.mp (mem_erase.mp he).2).2 hv3 hv1)
  have hE2_uniq : ∀ {w : V} {f₁ f₂ : Finset V}, w ≠ v₂ → f₁ ∈ E₂ → f₂ ∈ E₂ → w ∈ f₁ → w ∈ f₂ →
      f₁ = f₂ := fun hw hf1 hf2 h1 h2 =>
    hlin.eq_of_mem_of_ne hw (mem_incEdges_iff.mp (mem_erase.mp hf1).2).1
      (mem_incEdges_iff.mp (mem_erase.mp hf2).2).1 h1
      (mem_incEdges_iff.mp (mem_erase.mp hf1).2).2 h2
      (mem_incEdges_iff.mp (mem_erase.mp hf2).2).2
  have hE3_uniq : ∀ {w : V} {g₁ g₂ : Finset V}, w ≠ v₃ → g₁ ∈ E₃ → g₂ ∈ E₃ → w ∈ g₁ → w ∈ g₂ →
      g₁ = g₂ := fun hw hg1 hg2 h1 h2 =>
    hlin.eq_of_mem_of_ne hw (mem_incEdges_iff.mp (mem_erase.mp hg1).2).1
      (mem_incEdges_iff.mp (mem_erase.mp hg2).2).1 h1
      (mem_incEdges_iff.mp (mem_erase.mp hg1).2).2 h2
      (mem_incEdges_iff.mp (mem_erase.mp hg2).2).2
  let F₂ (e : Finset V) := E₂.filter fun f => Disjoint f e
  let F₃ (e : Finset V) := E₃.filter fun g => Disjoint g e
  have hstep1 : ∀ e ∈ E₁, #(F₂ e) = 2 ∧ #(F₃ e) = 2 ∧
      ((F₂ e).biUnion fun f => f.erase v₂) = (F₃ e).biUnion fun g => g.erase v₃ := by
    intro e he
    have he_mem : e ∈ H.edges := (mem_incEdges_iff.mp (mem_erase.mp he).2).1
    have hv1_e : v₁ ∈ e := (mem_incEdges_iff.mp (mem_erase.mp he).2).2
    have hhit2 : #(E₂.filter fun f => ¬Disjoint f e) ≤ 2 := by
      have hcard_er : #(e.erase v₁) = 2 := by rw [card_erase_of_mem hv1_e, H.edge_card e he_mem]
      rw [← hcard_er]
      have hex : ∀ f ∈ E₂.filter (fun f => ¬Disjoint f e), ∃ u ∈ e.erase v₁, u ∈ f := by
        intro f hf
        obtain ⟨hfE2, hnd⟩ := mem_filter.mp hf
        obtain ⟨u, huf, hue⟩ := not_disjoint_iff.mp hnd
        exact ⟨u, mem_erase.mpr ⟨fun h => hnot_v1_E2 f hfE2 (h ▸ huf), hue⟩, huf⟩
      refine card_le_card_of_injOn
        (fun f => if h : f ∈ E₂.filter (fun f => ¬Disjoint f e) then (hex f h).choose else v₁)
        ?_ ?_
      · intro f hf
        rw [mem_coe] at hf ⊢
        dsimp only
        simp only [hf, ↓reduceDIte]
        exact (hex f hf).choose_spec.1
      · intro f₁ hf1 f₂ hf2 heq
        rw [mem_coe] at hf1 hf2
        dsimp only at heq
        simp only [hf1, hf2, ↓reduceDIte] at heq
        set u := (hex f₁ hf1).choose
        have hu1 := (hex f₁ hf1).choose_spec
        have hu2 := (hex f₂ hf2).choose_spec
        rw [← heq] at hu2
        have huv2 : u ≠ v₂ := fun h => hnot_v2_E1 e he (h ▸ mem_of_mem_erase hu1.1)
        exact hE2_uniq huv2 (mem_filter.mp hf1).1 (mem_filter.mp hf2).1 hu1.2 hu2.2
    have hhit3 : #(E₃.filter fun g => ¬Disjoint g e) ≤ 2 := by
      have hcard_er : #(e.erase v₁) = 2 := by rw [card_erase_of_mem hv1_e, H.edge_card e he_mem]
      rw [← hcard_er]
      have hex : ∀ g ∈ E₃.filter (fun g => ¬Disjoint g e), ∃ u ∈ e.erase v₁, u ∈ g := by
        intro g hg
        obtain ⟨hgE3, hnd⟩ := mem_filter.mp hg
        obtain ⟨u, hug, hue⟩ := not_disjoint_iff.mp hnd
        exact ⟨u, mem_erase.mpr ⟨fun h => hnot_v1_E3 g hgE3 (h ▸ hug), hue⟩, hug⟩
      refine card_le_card_of_injOn
        (fun g => if h : g ∈ E₃.filter (fun g => ¬Disjoint g e) then (hex g h).choose else v₁)
        ?_ ?_
      · intro g hg
        rw [mem_coe] at hg ⊢
        dsimp only
        simp only [hg, ↓reduceDIte]
        exact (hex g hg).choose_spec.1
      · intro g₁ hg1 g₂ hg2 heq
        rw [mem_coe] at hg1 hg2
        dsimp only at heq
        simp only [hg1, hg2, ↓reduceDIte] at heq
        set u := (hex g₁ hg1).choose
        have hu1 := (hex g₁ hg1).choose_spec
        have hu2 := (hex g₂ hg2).choose_spec
        rw [← heq] at hu2
        have huv3 : u ≠ v₃ := fun h => hnot_v3_E1 e he (h ▸ mem_of_mem_erase hu1.1)
        exact hE3_uniq huv3 (mem_filter.mp hg1).1 (mem_filter.mp hg2).1 hu1.2 hu2.2
    have hF2_ge : 2 ≤ #(F₂ e) := by
      have hsp := card_filter_add_card_filter_not (s := E₂) (p := fun f => Disjoint f e)
      dsimp only [F₂]
      omega
    have hF3_ge : 2 ≤ #(F₃ e) := by
      have hsp := card_filter_add_card_filter_not (s := E₃) (p := fun g => Disjoint g e)
      dsimp only [F₃]
      omega
    have hmeet : ∀ f ∈ F₂ e, ∀ g ∈ F₃ e, ¬Disjoint f g := by
      intro f hf g hg hd
      exact hnocrown.false (Classical.choice (mk_three_crown h12 h13 h23 he₀ he₀_eq
        he_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).1
        (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).1
        (mem_erase.mp he).1 (mem_erase.mp (mem_filter.mp hf).1).1
        (mem_erase.mp (mem_filter.mp hg).1).1 hv1_e
        (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).2
        (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).2
        (mem_filter.mp hf).2.symm (mem_filter.mp hg).2.symm hd))
    obtain ⟨f₀, hf₀⟩ := card_pos.mp (by omega : 0 < #(F₂ e))
    have hF3_le : #(F₃ e) ≤ 2 := by
      have hf0_er : #(f₀.erase v₂) = 2 := by
        rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf₀).1).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf₀).1).2).1]
      rw [← hf0_er]
      have hex : ∀ g ∈ F₃ e, ∃ u ∈ f₀.erase v₂, u ∈ g := by
        intro g hg
        obtain ⟨u, huf, hug⟩ := not_disjoint_iff.mp (hmeet f₀ hf₀ g hg)
        exact ⟨u, mem_erase.mpr ⟨fun h => hnot_v2_E3 g (mem_filter.mp hg).1 (h ▸ hug), huf⟩, hug⟩
      refine card_le_card_of_injOn (fun g => if h : g ∈ F₃ e then (hex g h).choose else v₂) ?_ ?_
      · intro g hg
        rw [mem_coe] at hg ⊢
        dsimp only
        simp only [hg, ↓reduceDIte]
        exact (hex g hg).choose_spec.1
      · intro g₁ hg1 g₂ hg2 heq
        rw [mem_coe] at hg1 hg2
        dsimp only at heq
        simp only [hg1, hg2, ↓reduceDIte] at heq
        set u := (hex g₁ hg1).choose
        have hu1 := (hex g₁ hg1).choose_spec
        have hu2 := (hex g₂ hg2).choose_spec
        rw [← heq] at hu2
        have huv3 : u ≠ v₃ := fun h =>
          hnot_v3_E2 f₀ (mem_filter.mp hf₀).1 (h ▸ mem_of_mem_erase hu1.1)
        exact hE3_uniq huv3 (mem_filter.mp hg1).1 (mem_filter.mp hg2).1 hu1.2 hu2.2
    obtain ⟨g₀, hg₀⟩ := card_pos.mp (by omega : 0 < #(F₃ e))
    have hF2_le : #(F₂ e) ≤ 2 := by
      have hg0_er : #(g₀.erase v₃) = 2 := by
        rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg₀).1).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg₀).1).2).1]
      rw [← hg0_er]
      have hex : ∀ f ∈ F₂ e, ∃ u ∈ g₀.erase v₃, u ∈ f := by
        intro f hf
        obtain ⟨u, huf, hug⟩ := not_disjoint_iff.mp (hmeet f hf g₀ hg₀)
        exact ⟨u, mem_erase.mpr ⟨fun h => hnot_v3_E2 f (mem_filter.mp hf).1 (h ▸ huf), hug⟩, huf⟩
      refine card_le_card_of_injOn (fun f => if h : f ∈ F₂ e then (hex f h).choose else v₃) ?_ ?_
      · intro f hf
        rw [mem_coe] at hf ⊢
        dsimp only
        simp only [hf, ↓reduceDIte]
        exact (hex f hf).choose_spec.1
      · intro f₁ hf1 f₂ hf2 heq
        rw [mem_coe] at hf1 hf2
        dsimp only at heq
        simp only [hf1, hf2, ↓reduceDIte] at heq
        set u := (hex f₁ hf1).choose
        have hu1 := (hex f₁ hf1).choose_spec
        have hu2 := (hex f₂ hf2).choose_spec
        rw [← heq] at hu2
        have huv2 : u ≠ v₂ := fun h =>
          hnot_v2_E3 g₀ (mem_filter.mp hg₀).1 (h ▸ mem_of_mem_erase hu1.1)
        exact hE2_uniq huv2 (mem_filter.mp hf1).1 (mem_filter.mp hf2).1 hu1.2 hu2.2
    have hF2_eq : #(F₂ e) = 2 := by omega
    have hF3_eq : #(F₃ e) = 2 := by omega
    refine ⟨hF2_eq, hF3_eq, ?_⟩
    have hsub : ((F₂ e).biUnion fun f => f.erase v₂) ⊆ (F₃ e).biUnion fun g => g.erase v₃ := by
      intro u hu
      obtain ⟨f, hf, huf⟩ := mem_biUnion.mp hu
      have hfu_card : #(f.erase v₂) = 2 := by
        rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).1]
      obtain ⟨g₁, g₂, hg12, hF3_pair⟩ := card_eq_two.mp hF3_eq
      have hg1 : g₁ ∈ F₃ e := by rw [hF3_pair]; simp
      have hg2 : g₂ ∈ F₃ e := by rw [hF3_pair]; simp
      obtain ⟨u₁, hu1f, hu1g⟩ := not_disjoint_iff.mp (hmeet f hf g₁ hg1)
      obtain ⟨u₂, hu2f, hu2g⟩ := not_disjoint_iff.mp (hmeet f hf g₂ hg2)
      have hu1_er : u₁ ∈ f.erase v₂ :=
        mem_erase.mpr ⟨fun h => hnot_v2_E3 g₁ (mem_filter.mp hg1).1 (h ▸ hu1g), hu1f⟩
      have hu2_er : u₂ ∈ f.erase v₂ :=
        mem_erase.mpr ⟨fun h => hnot_v2_E3 g₂ (mem_filter.mp hg2).1 (h ▸ hu2g), hu2f⟩
      have hu12 : u₁ ≠ u₂ := fun h => hg12 (hE3_uniq
        (fun h' => hnot_v3_E2 f (mem_filter.mp hf).1 (h' ▸ hu1f))
        (mem_filter.mp hg1).1 (mem_filter.mp hg2).1 hu1g (h ▸ hu2g))
      have hf_eq : f.erase v₂ = {u₁, u₂} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [card_pair hu12, hfu_card]
      rw [hf_eq, mem_insert, mem_singleton] at huf
      rcases huf with rfl | rfl
      · exact mem_biUnion.mpr ⟨g₁, hg1, mem_erase.mpr
          ⟨fun h => hnot_v3_E2 f (mem_filter.mp hf).1 (h ▸ hu1f), hu1g⟩⟩
      · exact mem_biUnion.mpr ⟨g₂, hg2, mem_erase.mpr
          ⟨fun h => hnot_v3_E2 f (mem_filter.mp hf).1 (h ▸ hu2f), hu2g⟩⟩
    have hcard_L : #((F₂ e).biUnion fun f => f.erase v₂) = 4 := by
      rw [card_biUnion]
      · calc ∑ f ∈ F₂ e, #(f.erase v₂) = ∑ _f ∈ F₂ e, 2 := sum_congr rfl fun f hf => by
              rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).2,
                H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).1]
          _ = 4 := by rw [sum_const, hF2_eq]; rfl
      · intro f₁ hf1 f₂ hf2 hne
        change Disjoint (f₁.erase v₂) (f₂.erase v₂)
        rw [disjoint_left]; intro u hu1 hu2
        exact hne (hE2_uniq (ne_of_mem_erase hu1) (mem_filter.mp hf1).1 (mem_filter.mp hf2).1
          (mem_of_mem_erase hu1) (mem_of_mem_erase hu2))
    have hcard_R : #((F₃ e).biUnion fun g => g.erase v₃) = 4 := by
      rw [card_biUnion]
      · calc ∑ g ∈ F₃ e, #(g.erase v₃) = ∑ _g ∈ F₃ e, 2 := sum_congr rfl fun g hg => by
              rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).2,
                H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).1]
          _ = 4 := by rw [sum_const, hF3_eq]; rfl
      · intro g₁ hg1 g₂ hg2 hne
        change Disjoint (g₁.erase v₃) (g₂.erase v₃)
        rw [disjoint_left]; intro u hu1 hu2
        exact hne (hE3_uniq (ne_of_mem_erase hu1) (mem_filter.mp hg1).1 (mem_filter.mp hg2).1
          (mem_of_mem_erase hu1) (mem_of_mem_erase hu2))
    exact eq_of_subset_of_card_le hsub (by omega)
  have hE1_in_N2 : ∀ e ∈ E₁, e.erase v₁ ⊆ E₂.biUnion fun f => f.erase v₂ := by
    intro e he u hu
    have hF2 := (hstep1 e he).1
    have hhit_card : #(E₂.filter fun f => ¬Disjoint f e) = 2 := by
      have := card_filter_add_card_filter_not (s := E₂) (p := fun f => Disjoint f e)
      dsimp only [F₂] at hF2
      omega
    obtain ⟨f₁, f₂, hf12, hpair⟩ := card_eq_two.mp hhit_card
    have hf1 : f₁ ∈ E₂.filter (fun f => ¬Disjoint f e) := by rw [hpair]; simp
    have hf2 : f₂ ∈ E₂.filter (fun f => ¬Disjoint f e) := by rw [hpair]; simp
    obtain ⟨u₁, hu1f, hu1e⟩ := not_disjoint_iff.mp (mem_filter.mp hf1).2
    obtain ⟨u₂, hu2f, hu2e⟩ := not_disjoint_iff.mp (mem_filter.mp hf2).2
    have hu1_er : u₁ ∈ e.erase v₁ :=
      mem_erase.mpr ⟨fun h => hnot_v1_E2 f₁ (mem_filter.mp hf1).1 (h ▸ hu1f), hu1e⟩
    have hu2_er : u₂ ∈ e.erase v₁ :=
      mem_erase.mpr ⟨fun h => hnot_v1_E2 f₂ (mem_filter.mp hf2).1 (h ▸ hu2f), hu2e⟩
    have hu12 : u₁ ≠ u₂ := fun h => hf12 (hE2_uniq
      (fun h' => hnot_v2_E1 e he (h' ▸ hu1e))
      (mem_filter.mp hf1).1 (mem_filter.mp hf2).1 hu1f (h ▸ hu2f))
    have he_eq : e.erase v₁ = {u₁, u₂} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [card_pair hu12,
          card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he).2).1]
    rw [he_eq, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_biUnion.mpr ⟨f₁, (mem_filter.mp hf1).1,
        mem_erase.mpr ⟨fun h => hnot_v2_E1 e he (h ▸ hu1e), hu1f⟩⟩
    · exact mem_biUnion.mpr ⟨f₂, (mem_filter.mp hf2).1,
        mem_erase.mpr ⟨fun h => hnot_v2_E1 e he (h ▸ hu2e), hu2f⟩⟩
  obtain ⟨e₁, he₁⟩ := card_pos.mp (by omega : 0 < #E₁)
  let H₂ := E₂.filter fun f => ¬Disjoint f e₁
  let B₁ := H₂.biUnion fun f => f.erase v₂
  let B₂ := (F₂ e₁).biUnion fun f => f.erase v₂
  have hB12_disj : Disjoint B₁ B₂ := by
    rw [disjoint_left]; intro u hu1 hu2
    obtain ⟨f₁, hf1, huf1⟩ := mem_biUnion.mp hu1
    obtain ⟨f₂, hf2, huf2⟩ := mem_biUnion.mp hu2
    have heq := hE2_uniq (ne_of_mem_erase huf1) (mem_filter.mp hf1).1 (mem_filter.mp hf2).1
      (mem_of_mem_erase huf1) (mem_of_mem_erase huf2)
    subst heq
    exact (mem_filter.mp hf1).2 (mem_filter.mp hf2).2
  have hB12_union : B₁ ∪ B₂ = E₂.biUnion fun f => f.erase v₂ := by
    ext u; simp only [B₁, B₂, H₂, F₂, mem_union, mem_biUnion, mem_filter]
    constructor
    · rintro (⟨f, ⟨hf, _⟩, hu⟩ | ⟨f, ⟨hf, _⟩, hu⟩) <;> exact ⟨f, hf, hu⟩
    · rintro ⟨f, hf, hu⟩
      by_cases hd : Disjoint f e₁
      · exact Or.inr ⟨f, ⟨hf, hd⟩, hu⟩
      · exact Or.inl ⟨f, ⟨hf, hd⟩, hu⟩
  have hno_split : ∀ e ∈ E₁, ¬((e.erase v₁ ∩ B₁).Nonempty ∧ (e.erase v₁ ∩ B₂).Nonempty) := by
    rintro e he ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨hxe, hxB1⟩ := mem_inter.mp hx
    obtain ⟨hye, hyB2⟩ := mem_inter.mp hy
    have hyB2' : y ∈ (F₃ e₁).biUnion fun g => g.erase v₃ := by
      dsimp only [B₂] at hyB2; rwa [← (hstep1 e₁ he₁).2.2]
    obtain ⟨g, hg, hyg⟩ := mem_biUnion.mp hyB2'
    have hg_er : #(g.erase v₃) = 2 := by
      rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).2,
        H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).1]
    obtain ⟨y', hy'g, hy'ne⟩ : ∃ y' ∈ g.erase v₃, y' ≠ y := by
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hg_er
      rw [heq] at hyg
      simp only [mem_insert, mem_singleton] at hyg
      rcases hyg with rfl | rfl
      · exact ⟨b, by rw [heq]; simp, hab.symm⟩
      · exact ⟨a, by rw [heq]; simp, hab⟩
    have hy'B2 : y' ∈ B₂ := by
      dsimp only [B₂]
      rw [(hstep1 e₁ he₁).2.2]
      exact mem_biUnion.mpr ⟨g, hg, hy'g⟩
    obtain ⟨f', hf', hy'f'⟩ := mem_biUnion.mp hy'B2
    have hy_nf' : y ∉ f' := fun hyf' => by
      have hg_eq : g = f' := hlin.eq_of_mem_of_ne hy'ne
        (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).1
        (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf').1).2).1
        (mem_of_mem_erase hy'g) (mem_of_mem_erase hyg) (mem_of_mem_erase hy'f') hyf'
      exact hnot_v3_E2 f' (mem_filter.mp hf').1
        (hg_eq ▸ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2).2)
    have hx_nf' : x ∉ f' := fun hxf' =>
      disjoint_left.mp hB12_disj hxB1
        (mem_biUnion.mpr ⟨f', hf', mem_erase.mpr
          ⟨fun h => hnot_v2_E1 e he (h ▸ mem_of_mem_erase hxe), hxf'⟩⟩)
    have hxy : x ≠ y := fun h => disjoint_left.mp hB12_disj hxB1 (h ▸ hyB2)
    have he_er_eq : e.erase v₁ = {x, y} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [card_pair hxy, card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he).2).1]
    have hf'_F2e : f' ∈ F₂ e := by
      refine mem_filter.mpr ⟨(mem_filter.mp hf').1, disjoint_left.mpr fun z hzf hze => ?_⟩
      by_cases hzv1 : z = v₁
      · exact hnot_v1_E2 f' (mem_filter.mp hf').1 (hzv1 ▸ hzf)
      · have hzer : z ∈ e.erase v₁ := mem_erase.mpr ⟨hzv1, hze⟩
        rw [he_er_eq, mem_insert, mem_singleton] at hzer
        rcases hzer with rfl | rfl
        · exact hx_nf' hzf
        · exact hy_nf' hzf
    have hy'F3e : y' ∈ (F₃ e).biUnion fun g' => g'.erase v₃ := by
      rw [← (hstep1 e he).2.2]
      exact mem_biUnion.mpr ⟨f', hf'_F2e, hy'f'⟩
    obtain ⟨g', hg', hy'g'⟩ := mem_biUnion.mp hy'F3e
    have hg_eq : g' = g := hE3_uniq (ne_of_mem_erase hy'g') (mem_filter.mp hg').1
      (mem_filter.mp hg).1 (mem_of_mem_erase hy'g') (mem_of_mem_erase hy'g)
    subst hg_eq
    exact disjoint_left.mp (mem_filter.mp hg').2 (mem_of_mem_erase hyg) (mem_of_mem_erase hye)
  have hB1_card : #B₁ = 4 := by
    have hH2_card : #H₂ = 2 := by
      have := card_filter_add_card_filter_not (s := E₂) (p := fun f => Disjoint f e₁)
      have h2 := (hstep1 e₁ he₁).1
      dsimp only [H₂, F₂] at h2 ⊢
      omega
    rw [card_biUnion]
    · calc ∑ f ∈ H₂, #(f.erase v₂) = ∑ _f ∈ H₂, 2 := sum_congr rfl fun f hf => by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hf).1).2).1]
        _ = 4 := by rw [sum_const, hH2_card]; rfl
    · intro f₁ hf1 f₂ hf2 hne
      change Disjoint (f₁.erase v₂) (f₂.erase v₂)
      rw [disjoint_left]; intro u hu1 hu2
      exact hne (hE2_uniq (ne_of_mem_erase hu1) (mem_filter.mp hf1).1 (mem_filter.mp hf2).1
        (mem_of_mem_erase hu1) (mem_of_mem_erase hu2))
  have hE1_each : ∀ e ∈ E₁, e.erase v₁ ⊆ B₁ ∨ e.erase v₁ ⊆ B₂ := by
    intro e he
    have hsub : e.erase v₁ ⊆ B₁ ∪ B₂ := hB12_union ▸ hE1_in_N2 e he
    by_cases h1 : (e.erase v₁ ∩ B₁).Nonempty
    · left
      intro u hu
      rcases mem_union.mp (hsub hu) with hB1 | hB2
      · exact hB1
      · exact (hno_split e he ⟨h1, ⟨u, mem_inter.mpr ⟨hu, hB2⟩⟩⟩).elim
    · right
      intro u hu
      rcases mem_union.mp (hsub hu) with hB1 | hB2
      · exact (h1 ⟨u, mem_inter.mpr ⟨hu, hB1⟩⟩).elim
      · exact hB2
  have hE1_disj : (E₁ : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v₁) := by
    intro a ha b hb hne
    change Disjoint (a.erase v₁) (b.erase v₁)
    rw [disjoint_left]; intro u hua hub
    exact hne (hlin.eq_of_mem_of_ne (ne_of_mem_erase hua)
      (mem_incEdges_iff.mp (mem_erase.mp ha).2).1
      (mem_incEdges_iff.mp (mem_erase.mp hb).2).1
      (mem_of_mem_erase hua) (mem_incEdges_iff.mp (mem_erase.mp ha).2).2
      (mem_of_mem_erase hub) (mem_incEdges_iff.mp (mem_erase.mp hb).2).2)
  have hE1_B2_nonempty : (E₁.filter fun e => e.erase v₁ ⊆ B₂).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hallB1 : E₁.biUnion (fun e => e.erase v₁) ⊆ B₁ := by
      intro u hu
      obtain ⟨e, he, hue⟩ := mem_biUnion.mp hu
      rcases hE1_each e he with h1 | h2
      · exact h1 hue
      · exfalso
        have : e ∈ E₁.filter (fun e => e.erase v₁ ⊆ B₂) := mem_filter.mpr ⟨he, h2⟩
        rw [hemp] at this; simp at this
    have hcard6 : 6 ≤ #(E₁.biUnion fun e => e.erase v₁) := by
      rw [card_biUnion hE1_disj]
      calc 6 ≤ 2 * #E₁ := by omega
        _ = ∑ _e ∈ E₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ e ∈ E₁, #(e.erase v₁) := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he).2).1]
    have hle := card_le_card hallB1
    omega
  obtain ⟨e₁'', he1''_f⟩ := hE1_B2_nonempty
  obtain ⟨he1'', he1''_B2⟩ := mem_filter.mp he1''_f
  have hH2_eq_F2'' : H₂ = F₂ e₁'' := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      refine mem_filter.mpr ⟨(mem_filter.mp hf).1, disjoint_left.mpr fun u huf hue'' => ?_⟩
      by_cases huv1 : u = v₁
      · exact hnot_v1_E2 f (mem_filter.mp hf).1 (huv1 ▸ huf)
      · have huB2 : u ∈ B₂ := he1''_B2 (mem_erase.mpr ⟨huv1, hue''⟩)
        have huv2 : u ≠ v₂ := fun h => hnot_v2_E1 e₁'' he1'' (h ▸ hue'')
        exact disjoint_left.mp hB12_disj (mem_biUnion.mpr ⟨f, hf, mem_erase.mpr ⟨huv2, huf⟩⟩) huB2
    · rw [(hstep1 e₁'' he1'').1]
      have := card_filter_add_card_filter_not (s := E₂) (p := fun f => Disjoint f e₁)
      have h2 := (hstep1 e₁ he₁).1
      dsimp only [H₂, F₂] at h2 ⊢
      omega
  have hB1_eq_F3 : B₁ = (F₃ e₁'').biUnion fun g => g.erase v₃ := by
    dsimp only [B₁]; rw [hH2_eq_F2'', (hstep1 e₁'' he1'').2.2]
  have he1_B1 : e₁.erase v₁ ⊆ B₁ := by
    rcases hE1_each e₁ he₁ with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨u, hu⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he₁).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he₁).2).1]; omega :
          0 < #(e₁.erase v₁))
      obtain ⟨f, hf, huf⟩ := mem_biUnion.mp (h2 hu)
      exact disjoint_left.mp (mem_filter.mp hf).2 (mem_of_mem_erase huf) (mem_of_mem_erase hu)
  have hhas_block : ∃ (Bstar Bcomp : Finset V) (F2star F2comp F3star F3comp : Finset (Finset V))
      (eA eB eC : Finset V),
      eA ∈ E₁ ∧ eB ∈ E₁ ∧ eC ∈ E₁ ∧ eA ≠ eB ∧
      F2star ⊆ E₂ ∧ F2comp ⊆ E₂ ∧ #F2star = 2 ∧ #F2comp = 2 ∧ Disjoint F2star F2comp ∧
      F3star ⊆ E₃ ∧ F3comp ⊆ E₃ ∧ #F3star = 2 ∧ #F3comp = 2 ∧ Disjoint F3star F3comp ∧
      Bstar = F2star.biUnion (fun f => f.erase v₂) ∧
      Bstar = F3star.biUnion (fun g => g.erase v₃) ∧
      Bcomp = F2comp.biUnion (fun f => f.erase v₂) ∧
      Bcomp = F3comp.biUnion (fun g => g.erase v₃) ∧
      Disjoint Bstar Bcomp ∧
      eA.erase v₁ ⊆ Bstar ∧ eB.erase v₁ ⊆ Bstar ∧ eC.erase v₁ ⊆ Bcomp := by
    let E1_B1 := E₁.filter fun e => e.erase v₁ ⊆ B₁
    let E1_B2 := E₁.filter fun e => e.erase v₁ ⊆ B₂
    have hunionE1 : E1_B1 ∪ E1_B2 = E₁ := by
      ext e; simp only [E1_B1, E1_B2, mem_union, mem_filter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
        fun h => (hE1_each e h).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
    have hsumE1 : 3 ≤ #E1_B1 + #E1_B2 := by
      have := card_union_le E1_B1 E1_B2
      rw [hunionE1] at this; omega
    have hdisjF2 : Disjoint H₂ (F₂ e₁) := by
      rw [disjoint_left]; intro f h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hdisjF3 : Disjoint (F₃ e₁'') (F₃ e₁) := by
      rw [disjoint_left]; intro g h1 h2
      obtain ⟨u, hu⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp h1).1).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp h1).1).2).1]; omega :
          0 < #(g.erase v₃))
      have hu1 : u ∈ B₁ := by rw [hB1_eq_F3]; exact mem_biUnion.mpr ⟨g, h1, hu⟩
      have hu2 : u ∈ B₂ := by
        dsimp only [B₂]; rw [(hstep1 e₁ he₁).2.2]; exact mem_biUnion.mpr ⟨g, h2, hu⟩
      exact disjoint_left.mp hB12_disj hu1 hu2
    have hH2_card : #H₂ = 2 := by rw [hH2_eq_F2'']; exact (hstep1 e₁'' he1'').1
    by_cases h2B1 : 2 ≤ #E1_B1
    · obtain ⟨eA, heA, eB, heB, hAB⟩ := one_lt_card.mp (by omega : 1 < #E1_B1)
      refine ⟨B₁, B₂, H₂, F₂ e₁, F₃ e₁'', F₃ e₁, eA, eB, e₁'',
        (mem_filter.mp heA).1, (mem_filter.mp heB).1, he1'', hAB,
        filter_subset _ _, filter_subset _ _, hH2_card, (hstep1 e₁ he₁).1, hdisjF2,
        filter_subset _ _, filter_subset _ _, (hstep1 e₁'' he1'').2.1, (hstep1 e₁ he₁).2.1,
        hdisjF3, rfl, hB1_eq_F3, rfl, (hstep1 e₁ he₁).2.2, hB12_disj,
        (mem_filter.mp heA).2, (mem_filter.mp heB).2, he1''_B2⟩
    · have h2B2 : 2 ≤ #E1_B2 := by omega
      obtain ⟨eA, heA, eB, heB, hAB⟩ := one_lt_card.mp (by omega : 1 < #E1_B2)
      refine ⟨B₂, B₁, F₂ e₁, H₂, F₃ e₁, F₃ e₁'', eA, eB, e₁,
        (mem_filter.mp heA).1, (mem_filter.mp heB).1, he₁, hAB,
        filter_subset _ _, filter_subset _ _, (hstep1 e₁ he₁).1, hH2_card, hdisjF2.symm,
        filter_subset _ _, filter_subset _ _, (hstep1 e₁ he₁).2.1, (hstep1 e₁'' he1'').2.1,
        hdisjF3.symm, rfl, (hstep1 e₁ he₁).2.2, rfl, hB1_eq_F3, hB12_disj.symm,
        (mem_filter.mp heA).2, (mem_filter.mp heB).2, he1_B1⟩
  obtain ⟨Bstar, Bcomp, F2s, F2c, F3s, F3c, eA, eB, eC, heA, heB, heC, hAB,
    hF2s_sub, hF2c_sub, hF2s_card, hF2c_card, hF2_disj,
    hF3s_sub, hF3c_sub, hF3s_card, hF3c_card, hF3_disj,
    hBs_F2, hBs_F3, hBc_F2, hBc_F3, hBsc_disj, heA_sub, heB_sub, heC_sub⟩ := hhas_block
  have hBs_card : #Bstar = 4 := by
    rw [hBs_F2, card_biUnion]
    · calc ∑ f ∈ F2s, #(f.erase v₂) = ∑ _f ∈ F2s, 2 := sum_congr rfl fun f hf => by
            have hf2 := hF2s_sub hf
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hf2).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hf2).2).1]
        _ = 4 := by rw [sum_const, hF2s_card]; rfl
    · intro f₁ hf1 f₂ hf2 hne
      change Disjoint (f₁.erase v₂) (f₂.erase v₂)
      rw [disjoint_left]; intro x hx1 hx2
      exact hne (hE2_uniq (ne_of_mem_erase hx1) (hF2s_sub hf1) (hF2s_sub hf2)
        (mem_of_mem_erase hx1) (mem_of_mem_erase hx2))
  have hdeg_Bstar : ∀ u ∈ Bstar, H.degree u ≤ 3 := by
    intro u hu
    have hu_in_eAB : u ∈ eA ∨ u ∈ eB := by
      have hcard_eAB : #(eA.erase v₁ ∪ eB.erase v₁) = 4 := by
        rw [card_union_of_disjoint (hE1_disj heA heB hAB),
          card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp heA).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp heA).2).1,
          card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp heB).2).2,
          H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp heB).2).1]
      have heq := eq_of_subset_of_card_le (union_subset heA_sub heB_sub) (by omega)
      rw [← heq, mem_union] at hu
      exact hu.elim (fun h => Or.inl (mem_of_mem_erase h)) (fun h => Or.inr (mem_of_mem_erase h))
    obtain ⟨e1, he1_E1, hu_e1, he1_sub⟩ : ∃ e1 ∈ E₁, u ∈ e1 ∧ e1.erase v₁ ⊆ Bstar :=
      hu_in_eAB.elim (fun h => ⟨eA, heA, h, heA_sub⟩) (fun h => ⟨eB, heB, h, heB_sub⟩)
    obtain ⟨f1, hf1, huf1⟩ := mem_biUnion.mp (hBs_F2 ▸ hu)
    obtain ⟨g1, hg1, hug1⟩ := mem_biUnion.mp (hBs_F3 ▸ hu)
    have hf1_E2 : f1 ∈ E₂ := hF2s_sub hf1
    have hg1_E3 : g1 ∈ E₃ := hF3s_sub hg1
    have huv1 : u ≠ v₁ := fun h => hnot_v1_E2 f1 hf1_E2 (h ▸ mem_of_mem_erase huf1)
    obtain ⟨f2, hf2, hf12⟩ : ∃ f2 ∈ F2s, f2 ≠ f1 := by
      obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hF2s_card
      rw [hpair] at hf1; simp only [mem_insert, mem_singleton] at hf1
      rcases hf1 with rfl | rfl
      · exact ⟨b, by rw [hpair]; simp, hab.symm⟩
      · exact ⟨a, by rw [hpair]; simp, hab⟩
    obtain ⟨g2, hg2, hg12⟩ : ∃ g2 ∈ F3s, g2 ≠ g1 := by
      obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hF3s_card
      rw [hpair] at hg1; simp only [mem_insert, mem_singleton] at hg1
      rcases hg1 with rfl | rfl
      · exact ⟨b, by rw [hpair]; simp, hab.symm⟩
      · exact ⟨a, by rw [hpair]; simp, hab⟩
    have hf2_E2 : f2 ∈ E₂ := hF2s_sub hf2
    have hg2_E3 : g2 ∈ E₃ := hF3s_sub hg2
    have hsub3 : H.incEdges u ⊆ {e1, f1, g1} := by
      intro h hh
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      obtain ⟨hh_mem, huh⟩ := mem_incEdges_iff.mp hh
      have hv1_nh : v₁ ∉ h := fun hv1h => hnot.1 (hlin.eq_of_mem_of_ne huv1
        hh_mem (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1 huh hv1h hu_e1
        (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2)
      have hv2_nh : v₂ ∉ h := fun hv2h => hnot.2.1 (hlin.eq_of_mem_of_ne (ne_of_mem_erase huf1)
        hh_mem (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1 huh hv2h (mem_of_mem_erase huf1)
        (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2)
      have hv3_nh : v₃ ∉ h := fun hv3h => hnot.2.2 (hlin.eq_of_mem_of_ne (ne_of_mem_erase hug1)
        hh_mem (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1 huh hv3h (mem_of_mem_erase hug1)
        (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2)
      have hdisj_Bstar : ∀ w ∈ Bstar, w ≠ u → w ∉ h := by
        intro w hwB hwu hwh
        have he1_f1 : e1 ≠ f1 := fun h => hnot_v1_E2 f1 hf1_E2
          (h ▸ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2)
        have he1_g1 : e1 ≠ g1 := fun h => hnot_v1_E3 g1 hg1_E3
          (h ▸ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2)
        have hf1_g1 : f1 ≠ g1 := fun h => hnot_v2_E3 g1 hg1_E3
          (h ▸ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2)
        obtain ⟨xe, hxe_er, hxe_ne⟩ : ∃ x ∈ e1.erase v₁, x ≠ u := by
          have hc : #(e1.erase v₁) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          have hu_er : u ∈ e1.erase v₁ := mem_erase.mpr ⟨huv1, hu_e1⟩
          rw [heq] at hu_er; simp only [mem_insert, mem_singleton] at hu_er
          rcases hu_er with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        obtain ⟨xf, hxf_er, hxf_ne⟩ : ∃ x ∈ f1.erase v₂, x ≠ u := by
          have hc : #(f1.erase v₂) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          rw [heq] at huf1; simp only [mem_insert, mem_singleton] at huf1
          rcases huf1 with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        obtain ⟨xg, hxg_er, hxg_ne⟩ : ∃ x ∈ g1.erase v₃, x ≠ u := by
          have hc : #(g1.erase v₃) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          rw [heq] at hug1; simp only [mem_insert, mem_singleton] at hug1
          rcases hug1 with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        have hxe_xf : xe ≠ xf := fun h => he1_f1 (hlin.eq_of_mem_of_ne hxe_ne
          (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1
          (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1
          (mem_of_mem_erase hxe_er) hu_e1 (h ▸ mem_of_mem_erase hxf_er) (mem_of_mem_erase huf1))
        have hxe_xg : xe ≠ xg := fun h => he1_g1 (hlin.eq_of_mem_of_ne hxe_ne
          (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1
          (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1
          (mem_of_mem_erase hxe_er) hu_e1 (h ▸ mem_of_mem_erase hxg_er) (mem_of_mem_erase hug1))
        have hxf_xg : xf ≠ xg := fun h => hf1_g1 (hlin.eq_of_mem_of_ne hxf_ne
          (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1
          (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1
          (mem_of_mem_erase hxf_er) (mem_of_mem_erase huf1)
          (h ▸ mem_of_mem_erase hxg_er) (mem_of_mem_erase hug1))
        have h4eq : ({u, xe, xf, xg} : Finset V) = Bstar := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact hu
            · exact he1_sub hxe_er
            · rw [hBs_F2]; exact mem_biUnion.mpr ⟨f1, hf1, hxf_er⟩
            · rw [hBs_F3]; exact mem_biUnion.mpr ⟨g1, hg1, hxg_er⟩
          · rw [card_insert_of_notMem (by simp [hxe_ne.symm, hxf_ne.symm, hxg_ne.symm]),
              card_insert_of_notMem (by simp [hxe_xf, hxe_xg]),
              card_pair hxf_xg, hBs_card]
        rw [← h4eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hwB
        rcases hwB with rfl | rfl | rfl | rfl
        · exact hwu rfl
        · exact hnot.1 (hlin.eq_of_mem_of_ne hxe_ne hh_mem
            (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1 hwh huh (mem_of_mem_erase hxe_er) hu_e1)
        · exact hnot.2.1 (hlin.eq_of_mem_of_ne hxf_ne hh_mem
            (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1 hwh huh (mem_of_mem_erase hxf_er)
            (mem_of_mem_erase huf1))
        · exact hnot.2.2 (hlin.eq_of_mem_of_ne hxg_ne hh_mem
            (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1 hwh huh (mem_of_mem_erase hxg_er)
            (mem_of_mem_erase hug1))
      have hh_disj_g2 : Disjoint h g2 := by
        rw [disjoint_left]; intro w hwh hwg2
        by_cases hwv3 : w = v₃
        · exact hv3_nh (hwv3 ▸ hwh)
        · have hwB : w ∈ Bstar := by
            rw [hBs_F3]; exact mem_biUnion.mpr ⟨g2, hg2, mem_erase.mpr ⟨hwv3, hwg2⟩⟩
          have hwu : w ≠ u := fun h' => hg12 (hE3_uniq hwv3 hg2_E3 hg1_E3 hwg2
            (h' ▸ mem_of_mem_erase hug1))
          exact hdisj_Bstar w hwB hwu hwh
      have hh_disj_f2 : Disjoint h f2 := by
        rw [disjoint_left]; intro w hwh hwf2
        by_cases hwv2 : w = v₂
        · exact hv2_nh (hwv2 ▸ hwh)
        · have hwB : w ∈ Bstar := by
            rw [hBs_F2]; exact mem_biUnion.mpr ⟨f2, hf2, mem_erase.mpr ⟨hwv2, hwf2⟩⟩
          have hwu : w ≠ u := fun h' => hf12 (hE2_uniq hwv2 hf2_E2 hf1_E2 hwf2
            (h' ▸ mem_of_mem_erase huf1))
          exact hdisj_Bstar w hwB hwu hwh
      have hh_meet_F2c : ∀ f ∈ F2c, ¬Disjoint h f := by
        intro f hf hd
        have hf_E2 := hF2c_sub hf
        have hf_ne_f1 : f ≠ f1 := fun heq => disjoint_left.mp hF2_disj hf1 (heq ▸ hf)
        obtain ⟨xf, hxf_er, hxf_ne⟩ : ∃ x ∈ f1.erase v₂, x ≠ u := by
          have hc : #(f1.erase v₂) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          rw [heq] at huf1; simp only [mem_insert, mem_singleton] at huf1
          rcases huf1 with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        have hxf_g2 : xf ∈ g2 := by
          have hxf_Bs : xf ∈ Bstar := by rw [hBs_F2]; exact mem_biUnion.mpr ⟨f1, hf1, hxf_er⟩
          rw [hBs_F3] at hxf_Bs
          obtain ⟨g', hg', hxg'⟩ := mem_biUnion.mp hxf_Bs
          have hg'_ne_g1 : g' ≠ g1 := fun heq =>
            (fun hfg : f1 = g1 => hnot_v2_E3 g1 hg1_E3
              (hfg ▸ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2))
              (hlin.eq_of_mem_of_ne hxf_ne
                (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1
                (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1
                (mem_of_mem_erase hxf_er) (mem_of_mem_erase huf1)
                (heq ▸ mem_of_mem_erase hxg') (mem_of_mem_erase hug1))
          have hpair : F3s = {g1, g2} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hg12.symm, hF3s_card]
          rw [hpair, mem_insert, mem_singleton] at hg'
          rcases hg' with rfl | rfl
          · exact (hg'_ne_g1 rfl).elim
          · exact mem_of_mem_erase hxg'
        have hf1_eq : f1 = {v₂, u, xf} := by
          have hc : #(f1.erase v₂) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1]
          have her : f1.erase v₂ = {u, xf} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hxf_ne.symm, hc]
          rw [← insert_erase (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2, her]
        have hg2_disj_f : Disjoint g2 f := by
          rw [disjoint_left]; intro w hwg hwf
          by_cases hwv2 : w = v₂
          · exact hnot_v2_E3 g2 hg2_E3 (hwv2 ▸ hwg)
          · by_cases hwv3 : w = v₃
            · exact hnot_v3_E2 f hf_E2 (hwv3 ▸ hwf)
            · have hw1 : w ∈ Bstar := by
                rw [hBs_F3]; exact mem_biUnion.mpr ⟨g2, hg2, mem_erase.mpr ⟨hwv3, hwg⟩⟩
              have hw2 : w ∈ Bcomp := by
                rw [hBc_F2]; exact mem_biUnion.mpr ⟨f, hf, mem_erase.mpr ⟨hwv2, hwf⟩⟩
              exact disjoint_left.mp hBsc_disj hw1 hw2
        exact hnocrown.false (Classical.choice (mk_three_crown
          (ne_of_mem_erase huf1).symm (ne_of_mem_erase hxf_er).symm hxf_ne.symm
          (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1 hf1_eq
          (mem_incEdges_iff.mp (mem_erase.mp hf_E2).2).1 hh_mem
          (mem_incEdges_iff.mp (mem_erase.mp hg2_E3).2).1
          hf_ne_f1 hnot.2.1 (fun heq => hnot_v2_E3 g2 hg2_E3
            (heq ▸ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2))
          (mem_incEdges_iff.mp (mem_erase.mp hf_E2).2).2 huh hxf_g2
          hd.symm hg2_disj_f.symm hh_disj_g2))
      have hh_meet_F3c : ∀ g ∈ F3c, ¬Disjoint h g := by
        intro g hg hd
        have hg_E3 := hF3c_sub hg
        have hg_ne_g1 : g ≠ g1 := fun heq => disjoint_left.mp hF3_disj hg1 (heq ▸ hg)
        obtain ⟨xg, hxg_er, hxg_ne⟩ : ∃ x ∈ g1.erase v₃, x ≠ u := by
          have hc : #(g1.erase v₃) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          rw [heq] at hug1; simp only [mem_insert, mem_singleton] at hug1
          rcases hug1 with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        have hxg_f2 : xg ∈ f2 := by
          have hxg_Bs : xg ∈ Bstar := by rw [hBs_F3]; exact mem_biUnion.mpr ⟨g1, hg1, hxg_er⟩
          rw [hBs_F2] at hxg_Bs
          obtain ⟨f', hf', hxf'⟩ := mem_biUnion.mp hxg_Bs
          have hf'_ne_f1 : f' ≠ f1 := fun heq =>
            (fun hgf : g1 = f1 => hnot_v2_E3 g1 hg1_E3
              (hgf ▸ (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).2))
              (hlin.eq_of_mem_of_ne hxg_ne
                (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1
                (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1
                (mem_of_mem_erase hxg_er) (mem_of_mem_erase hug1)
                (heq ▸ mem_of_mem_erase hxf') (mem_of_mem_erase huf1))
          have hpair : F2s = {f1, f2} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hf12.symm, hF2s_card]
          rw [hpair, mem_insert, mem_singleton] at hf'
          rcases hf' with rfl | rfl
          · exact (hf'_ne_f1 rfl).elim
          · exact mem_of_mem_erase hxf'
        have hg1_eq : g1 = {v₃, u, xg} := by
          have hc : #(g1.erase v₃) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1]
          have her : g1.erase v₃ = {u, xg} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hxg_ne.symm, hc]
          rw [← insert_erase (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2, her]
        have hf2_disj_g : Disjoint f2 g := by
          rw [disjoint_left]; intro w hwf hwg
          by_cases hwv2 : w = v₂
          · exact hnot_v2_E3 g hg_E3 (hwv2 ▸ hwg)
          · by_cases hwv3 : w = v₃
            · exact hnot_v3_E2 f2 hf2_E2 (hwv3 ▸ hwf)
            · have hw1 : w ∈ Bstar := by
                rw [hBs_F2]; exact mem_biUnion.mpr ⟨f2, hf2, mem_erase.mpr ⟨hwv2, hwf⟩⟩
              have hw2 : w ∈ Bcomp := by
                rw [hBc_F3]; exact mem_biUnion.mpr ⟨g, hg, mem_erase.mpr ⟨hwv3, hwg⟩⟩
              exact disjoint_left.mp hBsc_disj hw1 hw2
        exact hnocrown.false (Classical.choice (mk_three_crown
          (ne_of_mem_erase hug1).symm (ne_of_mem_erase hxg_er).symm hxg_ne.symm
          (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).1 hg1_eq
          (mem_incEdges_iff.mp (mem_erase.mp hg_E3).2).1 hh_mem
          (mem_incEdges_iff.mp (mem_erase.mp hf2_E2).2).1
          hg_ne_g1 hnot.2.2 (fun heq => hnot_v3_E2 f2 hf2_E2
            (heq ▸ (mem_incEdges_iff.mp (mem_erase.mp hg1_E3).2).2))
          (mem_incEdges_iff.mp (mem_erase.mp hg_E3).2).2 huh hxg_f2
          hd.symm hf2_disj_g.symm hh_disj_f2))
      have hh_meet_eC : ¬Disjoint h eC := by
        intro hd
        obtain ⟨xe, hxe_er, hxe_ne⟩ : ∃ x ∈ e1.erase v₁, x ≠ u := by
          have hc : #(e1.erase v₁) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1]
          obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
          have hu_er : u ∈ e1.erase v₁ := mem_erase.mpr ⟨huv1, hu_e1⟩
          rw [heq] at hu_er; simp only [mem_insert, mem_singleton] at hu_er
          rcases hu_er with rfl | rfl
          · exact ⟨b, by rw [heq]; simp, hab.symm⟩
          · exact ⟨a, by rw [heq]; simp, hab⟩
        have hxe_f2 : xe ∈ f2 := by
          have hxe_Bs : xe ∈ Bstar := he1_sub hxe_er
          rw [hBs_F2] at hxe_Bs
          obtain ⟨f', hf', hxf'⟩ := mem_biUnion.mp hxe_Bs
          have hf'_ne_f1 : f' ≠ f1 := fun heq =>
            (fun hef : e1 = f1 => hnot_v1_E2 f1 hf1_E2
              (hef ▸ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2))
              (hlin.eq_of_mem_of_ne hxe_ne
                (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1
                (mem_incEdges_iff.mp (mem_erase.mp hf1_E2).2).1
                (mem_of_mem_erase hxe_er) hu_e1
                (heq ▸ mem_of_mem_erase hxf') (mem_of_mem_erase huf1))
          have hpair : F2s = {f1, f2} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hf12.symm, hF2s_card]
          rw [hpair, mem_insert, mem_singleton] at hf'
          rcases hf' with rfl | rfl
          · exact (hf'_ne_f1 rfl).elim
          · exact mem_of_mem_erase hxf'
        have he1_eq : e1 = {v₁, u, xe} := by
          have hc : #(e1.erase v₁) = 2 := by
            rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2,
              H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1]
          have hu_er : u ∈ e1.erase v₁ := mem_erase.mpr ⟨huv1, hu_e1⟩
          have her : e1.erase v₁ = {u, xe} := by
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [card_pair hxe_ne.symm, hc]
          rw [← insert_erase (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2, her]
        have hf2_disj_eC : Disjoint f2 eC := by
          rw [disjoint_left]; intro w hwf hweC
          by_cases hwv1 : w = v₁
          · exact hnot_v1_E2 f2 hf2_E2 (hwv1 ▸ hwf)
          · by_cases hwv2 : w = v₂
            · exact hnot_v2_E1 eC heC (hwv2 ▸ hweC)
            · have hw1 : w ∈ Bstar := by
                rw [hBs_F2]; exact mem_biUnion.mpr ⟨f2, hf2, mem_erase.mpr ⟨hwv2, hwf⟩⟩
              exact disjoint_left.mp hBsc_disj hw1 (heC_sub (mem_erase.mpr ⟨hwv1, hweC⟩))
        have heC_ne_e1 : eC ≠ e1 := fun heq => by
          subst heq
          exact disjoint_left.mp hBsc_disj (he1_sub hxe_er) (heC_sub hxe_er)
        exact hnocrown.false (Classical.choice (mk_three_crown
          huv1.symm (ne_of_mem_erase hxe_er).symm hxe_ne.symm
          (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).1 he1_eq
          (mem_incEdges_iff.mp (mem_erase.mp heC).2).1 hh_mem
          (mem_incEdges_iff.mp (mem_erase.mp hf2_E2).2).1
          heC_ne_e1 hnot.1 (fun heq => hnot_v1_E2 f2 hf2_E2
            (heq ▸ (mem_incEdges_iff.mp (mem_erase.mp he1_E1).2).2))
          (mem_incEdges_iff.mp (mem_erase.mp heC).2).2 huh hxe_f2
          hd.symm hf2_disj_eC.symm hh_disj_f2))
      obtain ⟨fa, fb, hfab, hF2c_pair⟩ := card_eq_two.mp hF2c_card
      obtain ⟨ga, gb, hgab, hF3c_pair⟩ := card_eq_two.mp hF3c_card
      have hfa : fa ∈ F2c := by rw [hF2c_pair]; simp
      have hfb : fb ∈ F2c := by rw [hF2c_pair]; simp
      have hga : ga ∈ F3c := by rw [hF3c_pair]; simp
      have hgb : gb ∈ F3c := by rw [hF3c_pair]; simp
      obtain ⟨x, hx_h, hx_fa⟩ := not_disjoint_iff.mp (hh_meet_F2c fa hfa)
      obtain ⟨y, hy_h, hy_fb⟩ := not_disjoint_iff.mp (hh_meet_F2c fb hfb)
      have hx_ne_v2 : x ≠ v₂ := fun h' => hv2_nh (h' ▸ hx_h)
      have hy_ne_v2 : y ≠ v₂ := fun h' => hv2_nh (h' ▸ hy_h)
      have hx_Bc : x ∈ Bcomp := by
        rw [hBc_F2]; exact mem_biUnion.mpr ⟨fa, hfa, mem_erase.mpr ⟨hx_ne_v2, hx_fa⟩⟩
      have hy_Bc : y ∈ Bcomp := by
        rw [hBc_F2]; exact mem_biUnion.mpr ⟨fb, hfb, mem_erase.mpr ⟨hy_ne_v2, hy_fb⟩⟩
      have hx_ne_u : x ≠ u := fun h' => disjoint_left.mp hBsc_disj hu (h' ▸ hx_Bc)
      have hy_ne_u : y ≠ u := fun h' => disjoint_left.mp hBsc_disj hu (h' ▸ hy_Bc)
      have hxy : x ≠ y := fun h' => hfab (hE2_uniq hx_ne_v2 (hF2c_sub hfa) (hF2c_sub hfb)
        hx_fa (h' ▸ hy_fb))
      have hh_eq : h = {u, x, y} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [card_insert_of_notMem (by simp [hx_ne_u.symm, hy_ne_u.symm]),
            card_pair hxy, H.edge_card h hh_mem]
      obtain ⟨z, hzh, hzeC⟩ := not_disjoint_iff.mp hh_meet_eC
      have hz_ne_v1 : z ≠ v₁ := fun h' => hv1_nh (h' ▸ hzh)
      have hz_ne_u : z ≠ u := fun h' => disjoint_left.mp hBsc_disj hu
        (h' ▸ heC_sub (mem_erase.mpr ⟨hz_ne_v1, hzeC⟩))
      have hz_xy : z = x ∨ z = y := by
        rw [hh_eq, mem_insert, mem_insert, mem_singleton] at hzh
        rcases hzh with rfl | rfl | rfl
        · exact (hz_ne_u rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hu_nga : u ∉ ga := fun h' => disjoint_left.mp hBsc_disj hu
        (by rw [hBc_F3]; exact mem_biUnion.mpr ⟨ga, hga, mem_erase.mpr
          ⟨fun h'' => hv3_nh (h'' ▸ huh), h'⟩⟩)
      have hu_ngb : u ∉ gb := fun h' => disjoint_left.mp hBsc_disj hu
        (by rw [hBc_F3]; exact mem_biUnion.mpr ⟨gb, hgb, mem_erase.mpr
          ⟨fun h'' => hv3_nh (h'' ▸ huh), h'⟩⟩)
      obtain ⟨xa, hxa_h, hxa_ga⟩ := not_disjoint_iff.mp (hh_meet_F3c ga hga)
      obtain ⟨xb, hxb_h, hxb_gb⟩ := not_disjoint_iff.mp (hh_meet_F3c gb hgb)
      have hxa_xy : xa = x ∨ xa = y := by
        rw [hh_eq, mem_insert, mem_insert, mem_singleton] at hxa_h
        rcases hxa_h with rfl | rfl | rfl
        · exact (hu_nga hxa_ga).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hxb_xy : xb = x ∨ xb = y := by
        rw [hh_eq, mem_insert, mem_insert, mem_singleton] at hxb_h
        rcases hxb_h with rfl | rfl | rfl
        · exact (hu_ngb hxb_gb).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hxab : xa ≠ xb := fun h' => hgab (hE3_uniq (fun h'' => hv3_nh (h'' ▸ hxa_h))
        (hF3c_sub hga) (hF3c_sub hgb) hxa_ga (h' ▸ hxb_gb))
      obtain ⟨z', hz'_er, hz'_ne⟩ : ∃ z' ∈ eC.erase v₁, z' ≠ z := by
        have hc : #(eC.erase v₁) = 2 := by
          rw [card_erase_of_mem (mem_incEdges_iff.mp (mem_erase.mp heC).2).2,
            H.edge_card _ (mem_incEdges_iff.mp (mem_erase.mp heC).2).1]
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc
        have hzer : z ∈ eC.erase v₁ := mem_erase.mpr ⟨hz_ne_v1, hzeC⟩
        rw [heq] at hzer; simp only [mem_insert, mem_singleton] at hzer
        rcases hzer with rfl | rfl
        · exact ⟨b, by rw [heq]; simp, hab.symm⟩
        · exact ⟨a, by rw [heq]; simp, hab⟩
      have hz'_Bc : z' ∈ Bcomp := heC_sub hz'_er
      have huniq_fg : ∀ (f g : Finset V), f ∈ E₂ → g ∈ E₃ →
          ∀ p q : V, p ∈ f → p ∈ g → q ∈ f → q ∈ g → p = q := by
        intro f g hf hg p q hpf hpg hqf hqg
        by_contra hpq
        have heq := hlin.eq_of_mem_of_ne hpq
          (mem_incEdges_iff.mp (mem_erase.mp hf).2).1
          (mem_incEdges_iff.mp (mem_erase.mp hg).2).1 hpf hqf hpg hqg
        exact hnot_v2_E3 g hg (heq ▸ (mem_incEdges_iff.mp (mem_erase.mp hf).2).2)
      have hz'_in_h : z' ∈ h := by
        obtain ⟨fz', hfz', hz'fz'⟩ := mem_biUnion.mp (hBc_F2 ▸ hz'_Bc)
        obtain ⟨gz', hgz', hz'gz'⟩ := mem_biUnion.mp (hBc_F3 ▸ hz'_Bc)
        rw [hF2c_pair, mem_insert, mem_singleton] at hfz'
        rw [hF3c_pair, mem_insert, mem_singleton] at hgz'
        have hz'_nfa : z ∈ fa → z' ∉ fa := fun hzfa hz'fa =>
          hnot_v1_E2 fa (hF2c_sub hfa) (hlin.eq_of_mem_of_ne hz'_ne.symm
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).1
            (mem_incEdges_iff.mp (mem_erase.mp (hF2c_sub hfa)).2).1
            hzeC (mem_of_mem_erase hz'_er) hzfa hz'fa ▸
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).2)
        have hz'_nfb : z ∈ fb → z' ∉ fb := fun hzfb hz'fb =>
          hnot_v1_E2 fb (hF2c_sub hfb) (hlin.eq_of_mem_of_ne hz'_ne.symm
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).1
            (mem_incEdges_iff.mp (mem_erase.mp (hF2c_sub hfb)).2).1
            hzeC (mem_of_mem_erase hz'_er) hzfb hz'fb ▸
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).2)
        have hz'_nga : z ∈ ga → z' ∉ ga := fun hzga hz'ga =>
          hnot_v1_E3 ga (hF3c_sub hga) (hlin.eq_of_mem_of_ne hz'_ne.symm
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).1
            (mem_incEdges_iff.mp (mem_erase.mp (hF3c_sub hga)).2).1
            hzeC (mem_of_mem_erase hz'_er) hzga hz'ga ▸
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).2)
        have hz'_ngb : z ∈ gb → z' ∉ gb := fun hzgb hz'gb =>
          hnot_v1_E3 gb (hF3c_sub hgb) (hlin.eq_of_mem_of_ne hz'_ne.symm
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).1
            (mem_incEdges_iff.mp (mem_erase.mp (hF3c_sub hgb)).2).1
            hzeC (mem_of_mem_erase hz'_er) hzgb hz'gb ▸
            (mem_incEdges_iff.mp (mem_erase.mp heC).2).2)
        have hz'f : z' ∈ fz' := mem_of_mem_erase hz'fz'
        have hz'g : z' ∈ gz' := mem_of_mem_erase hz'gz'
        rcases hz_xy with hzx | hzy <;> rcases hxa_xy with hxax | hxay <;>
          rcases hxb_xy with hxbx | hxby
        · exact (hxab (hxax.trans hxbx.symm)).elim
        · rcases hfz' with hfa' | hfb'
          · exact (hz'_nfa (hzx ▸ hx_fa) (hfa' ▸ hz'f)).elim
          · rcases hgz' with hga' | hgb'
            · exact (hz'_nga (hzx ▸ hxax ▸ hxa_ga) (hga' ▸ hz'g)).elim
            · exact (huniq_fg fb gb (hF2c_sub hfb) (hF3c_sub hgb) z' y
                (hfb' ▸ hz'f) (hgb' ▸ hz'g) hy_fb (hxby ▸ hxb_gb)) ▸ hy_h
        · rcases hfz' with hfa' | hfb'
          · exact (hz'_nfa (hzx ▸ hx_fa) (hfa' ▸ hz'f)).elim
          · rcases hgz' with hga' | hgb'
            · exact (huniq_fg fb ga (hF2c_sub hfb) (hF3c_sub hga) z' y
                (hfb' ▸ hz'f) (hga' ▸ hz'g) hy_fb (hxay ▸ hxa_ga)) ▸ hy_h
            · exact (hz'_ngb (hzx ▸ hxbx ▸ hxb_gb) (hgb' ▸ hz'g)).elim
        · exact (hxab (hxay.trans hxby.symm)).elim
        · exact (hxab (hxax.trans hxbx.symm)).elim
        · rcases hfz' with hfa' | hfb'
          · rcases hgz' with hga' | hgb'
            · exact (huniq_fg fa ga (hF2c_sub hfa) (hF3c_sub hga) z' x
                (hfa' ▸ hz'f) (hga' ▸ hz'g) hx_fa (hxax ▸ hxa_ga)) ▸ hx_h
            · exact (hz'_ngb (hzy ▸ hxby ▸ hxb_gb) (hgb' ▸ hz'g)).elim
          · exact (hz'_nfb (hzy ▸ hy_fb) (hfb' ▸ hz'f)).elim
        · rcases hfz' with hfa' | hfb'
          · rcases hgz' with hga' | hgb'
            · exact (hz'_nga (hzy ▸ hxay ▸ hxa_ga) (hga' ▸ hz'g)).elim
            · exact (huniq_fg fa gb (hF2c_sub hfa) (hF3c_sub hgb) z' x
                (hfa' ▸ hz'f) (hgb' ▸ hz'g) hx_fa (hxbx ▸ hxb_gb)) ▸ hx_h
          · exact (hz'_nfb (hzy ▸ hy_fb) (hfb' ▸ hz'f)).elim
        · exact (hxab (hxay.trans hxby.symm)).elim
      have heq := hlin.eq_of_mem_of_ne hz'_ne.symm hh_mem
        (mem_incEdges_iff.mp (mem_erase.mp heC).2).1 hzh hz'_in_h hzeC (mem_of_mem_erase hz'_er)
      exact hv1_nh (heq ▸ (mem_incEdges_iff.mp (mem_erase.mp heC).2).2)
    rw [degree_def]
    exact (card_le_card hsub3).trans (by
      calc #({e1, f1, g1} : Finset (Finset V))
          ≤ #({f1, g1} : Finset (Finset V)) + 1 := card_insert_le _ _
        _ ≤ #({g1} : Finset (Finset V)) + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
        _ = 3 := by simp)
  constructor
  · rw [← hF2s_card]
    refine card_le_card fun f hf => mem_filter.mpr ⟨mem_of_mem_erase (hF2s_sub hf), fun u hu => ?_⟩
    exact hdeg_Bstar u (by rw [hBs_F2]; exact mem_biUnion.mpr ⟨f, hf, hu⟩)
  · rw [← hF3s_card]
    refine card_le_card fun g hg => mem_filter.mpr ⟨mem_of_mem_erase (hF3s_sub hg), fun u hu => ?_⟩
    exact hdeg_Bstar u (by rw [hBs_F3]; exact mem_biUnion.mpr ⟨g, hg, hu⟩)

/-- Case `k = 3` of `prop_crown_bound`: in any `3`-crown-free linear `3`-uniform hypergraph,
`2 * #H.edges ≤ 3 * (Fintype.card V - #(crownHighDegVertices H))`. -/
theorem crown_bound_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnocrown : IsEmpty (KCrown H)) :
    2 * #H.edges ≤ 3 * (Fintype.card V - #(crownHighDegVertices H)) := by
  classical
  let L : Finset V := univ \ crownHighDegVertices H
  have hL_card : #L = Fintype.card V - #(crownHighDegVertices H) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  let isRich (v : V) : Prop :=
    2 ≤ #((H.incEdges v).filter fun e => ∀ u ∈ e.erase v, H.degree u ≤ 3)
  let wAux (e : Finset V) (v : V) : ℕ → ℝ
    | 1 => 1
    | 2 => 3 / 4
    | 3 => 1 / 2
    | 4 => 3 / 8
    | 5 => if isRich v then (if ∀ u ∈ e.erase v, H.degree u ≤ 3 then 0 else 1 / 2) else 3 / 10
    | _ => 0
  let w (e : Finset V) (v : V) : ℝ := wAux e v (H.degree v)
  have hw_d1 : ∀ e v, H.degree v = 1 → w e v = 1 := fun e v h => by dsimp only [w]; rw [h]; rfl
  have hw_d2 : ∀ e v, H.degree v = 2 → w e v = 3 / 4 := fun e v h => by
    dsimp only [w]; rw [h]; rfl
  have hw_d3 : ∀ e v, H.degree v = 3 → w e v = 1 / 2 := fun e v h => by
    dsimp only [w]; rw [h]; rfl
  have hw_d4 : ∀ e v, H.degree v = 4 → w e v = 3 / 8 := fun e v h => by
    dsimp only [w]; rw [h]; rfl
  have hw_d5_rich_yes : ∀ e v, H.degree v = 5 → isRich v →
      (∀ u ∈ e.erase v, H.degree u ≤ 3) → w e v = 0 := fun e v h5 hr hc => by
    dsimp only [w]; rw [h5]; change (if isRich v then _ else _) = 0
    rw [ite_eq_left hr, ite_eq_left hc]
  have hw_d5_rich_no : ∀ e v, H.degree v = 5 → isRich v →
      ¬(∀ u ∈ e.erase v, H.degree u ≤ 3) → w e v = 1 / 2 := fun e v h5 hr hc => by
    dsimp only [w]; rw [h5]; change (if isRich v then _ else _) = 1 / 2
    rw [ite_eq_left hr, ite_eq_right hc]
  have hw_d5_unrich : ∀ e v, H.degree v = 5 → ¬isRich v → w e v = 3 / 10 := fun e v h5 hr => by
    dsimp only [w]; rw [h5]; change (if isRich v then _ else _) = 3 / 10
    rw [ite_eq_right hr]
  have hw_dge6 : ∀ e v, 6 ≤ H.degree v → w e v = 0 := fun e v h => by
    obtain ⟨m, hm⟩ : ∃ m, H.degree v = m + 6 := ⟨H.degree v - 6, by omega⟩
    dsimp only [w]; rw [hm]; rfl
  have hw_vert : ∀ v : V, ∑ e ∈ H.incEdges v, w e v ≤ if v ∈ L then (3 / 2 : ℝ) else 0 := by
    intro v
    by_cases hvL : v ∈ L
    · simp only [hvL, ↓reduceIte]
      have hd_le5 : H.degree v ≤ 5 := by
        have hn : ¬(6 ≤ H.degree v) := fun h =>
          (mem_sdiff.mp hvL).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      by_cases h0 : H.degree v = 0
      · have hemp : H.incEdges v = ∅ := card_eq_zero.mp (by rw [← degree_def]; exact h0)
        simp only [hemp, sum_empty]
        norm_num
      · by_cases h1 : H.degree v = 1
        · have hc : #(H.incEdges v) = 1 := by rw [← degree_def]; exact h1
          rw [sum_congr rfl fun e _ => hw_d1 e v h1, sum_const, hc]; norm_num
        · by_cases h2 : H.degree v = 2
          · have hc : #(H.incEdges v) = 2 := by rw [← degree_def]; exact h2
            rw [sum_congr rfl fun e _ => hw_d2 e v h2, sum_const, hc]; norm_num
          · by_cases h3 : H.degree v = 3
            · have hc : #(H.incEdges v) = 3 := by rw [← degree_def]; exact h3
              rw [sum_congr rfl fun e _ => hw_d3 e v h3, sum_const, hc]; norm_num
            · by_cases h4 : H.degree v = 4
              · have hc : #(H.incEdges v) = 4 := by rw [← degree_def]; exact h4
                rw [sum_congr rfl fun e _ => hw_d4 e v h4, sum_const, hc]; norm_num
              · have h5 : H.degree v = 5 := by omega
                have hc : #(H.incEdges v) = 5 := by rw [← degree_def]; exact h5
                by_cases hrich : isRich v
                · let R := (H.incEdges v).filter fun e => ∀ u ∈ e.erase v, H.degree u ≤ 3
                  have hR_ge : 2 ≤ #R := hrich
                  have hsum : ∑ e ∈ H.incEdges v, w e v =
                      (#((H.incEdges v) \ R) : ℝ) * (1 / 2) := by
                    have hsplit : H.incEdges v = R ∪ ((H.incEdges v) \ R) :=
                      (union_sdiff_of_subset (filter_subset _ _)).symm
                    conv_lhs => rw [hsplit]
                    rw [sum_union disjoint_sdiff_self_right]
                    have hR0 : ∑ e ∈ R, w e v = 0 := sum_eq_zero fun e he =>
                      hw_d5_rich_yes e v h5 hrich (mem_filter.mp he).2
                    have hNR : ∑ e ∈ (H.incEdges v) \ R, w e v =
                        (#((H.incEdges v) \ R) : ℝ) * (1 / 2) := by
                      have hterm : ∀ e ∈ (H.incEdges v) \ R, w e v = 1 / 2 := fun e he =>
                        hw_d5_rich_no e v h5 hrich fun h =>
                          (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, h⟩)
                      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
                    rw [hR0, zero_add, hNR]
                  rw [hsum]
                  have hcard_le : #((H.incEdges v) \ R) ≤ 3 := by
                    rw [card_sdiff_of_subset (filter_subset _ _), hc]; omega
                  have hreal : (#((H.incEdges v) \ R) : ℝ) ≤ 3 := by exact_mod_cast hcard_le
                  linarith
                · rw [sum_congr rfl fun e _ => hw_d5_unrich e v h5 hrich, sum_const, hc]; norm_num
    · simp only [hvL, ↓reduceIte]
      have hd_ge6 : 6 ≤ H.degree v := by
        have hmem : v ∈ crownHighDegVertices H := by
          by_contra h; exact hvL (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        exact (mem_filter.mp hmem).2
      rw [sum_eq_zero fun e _ => hw_dge6 e v hd_ge6]
  have hw_edge : ∀ e ∈ H.edges, (1 : ℝ) ≤ ∑ v ∈ e, w e v := by
    intro e he
    have hc3 : #e = 3 := H.edge_card e he
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #e)
    obtain ⟨b, c, hbc, hba, hca, he_eq⟩ := exists_pair_of_card_three_mem hc3 ha
    have hab : a ≠ b := hba.symm
    have hac : a ≠ c := hca.symm
    have hsum3 : ∑ v ∈ e, w e v = w e a + w e b + w e c := by
      rw [he_eq, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
      ring
    rw [hsum3]
    have hw_nn : ∀ v, 0 ≤ w e v := fun v => by
      dsimp only [w]
      generalize H.degree v = d
      match d with
      | 0 => norm_num [wAux]
      | 1 => norm_num [wAux]
      | 2 => norm_num [wAux]
      | 3 => norm_num [wAux]
      | 4 => norm_num [wAux]
      | 5 => dsimp only [wAux]; split_ifs <;> norm_num
      | _ + 6 => norm_num [wAux]
    have hw_le3 : ∀ v, 1 ≤ H.degree v → H.degree v ≤ 3 → (1 / 2 : ℝ) ≤ w e v := fun v h1 h3 => by
      have : H.degree v = 1 ∨ H.degree v = 2 ∨ H.degree v = 3 := by omega
      rcases this with h | h | h
      · rw [hw_d1 e v h]; norm_num
      · rw [hw_d2 e v h]; norm_num
      · rw [hw_d3 e v h]
    have hw_45 : ∀ v, 4 ≤ H.degree v → H.degree v ≤ 5 → ¬(∀ u ∈ e.erase v, H.degree u ≤ 3) →
        (3 / 10 : ℝ) ≤ w e v := fun v h4 h5 hnot => by
      have : H.degree v = 4 ∨ H.degree v = 5 := by omega
      rcases this with h | h
      · rw [hw_d4 e v h]; norm_num
      · by_cases hr : isRich v
        · rw [hw_d5_rich_no e v h hr hnot]; norm_num
        · rw [hw_d5_unrich e v h hr]
    suffices hsorted : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → e = {x, y, z} →
        H.degree x ≤ H.degree y → H.degree y ≤ H.degree z →
        (1 : ℝ) ≤ w e x + w e y + w e z by
      rcases le_total (H.degree a) (H.degree b) with h1 | h1
      · rcases le_total (H.degree b) (H.degree c) with h2 | h2
        · exact hsorted a b c hab hac hbc he_eq h1 h2
        · rcases le_total (H.degree a) (H.degree c) with h3 | h3
          · have he' : e = {a, c, b} := by rw [he_eq]; ext u; simp; tauto
            linarith [hsorted a c b hac hab hbc.symm he' h3 h2]
          · have he' : e = {c, a, b} := by rw [he_eq]; ext u; simp; tauto
            linarith [hsorted c a b hca hbc.symm hab he' h3 h1]
      · rcases le_total (H.degree a) (H.degree c) with h2 | h2
        · have he' : e = {b, a, c} := by rw [he_eq]; ext u; simp; tauto
          linarith [hsorted b a c hba hbc hac he' h1 h2]
        · rcases le_total (H.degree b) (H.degree c) with h3 | h3
          · have he' : e = {b, c, a} := by rw [he_eq]; ext u; simp; tauto
            linarith [hsorted b c a hbc hba hca he' h3 h2]
          · have he' : e = {c, b, a} := by rw [he_eq]; ext u; simp; tauto
            linarith [hsorted c b a hbc.symm hca hba he' h3 h1]
    intro x y z hxy hxz hyz heq hdx_y hdy_z
    have hx_pos : 1 ≤ H.degree x := by
      rw [degree_def]; exact card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, by rw [heq]; simp⟩⟩
    by_cases hx1 : H.degree x = 1
    · have hwx : w e x = 1 := hw_d1 e x hx1
      linarith [hw_nn y, hw_nn z]
    · by_cases hy3 : H.degree y ≤ 3
      · have hwx : (1 / 2 : ℝ) ≤ w e x := hw_le3 x hx_pos (by omega)
        have hwy : (1 / 2 : ℝ) ≤ w e y := hw_le3 y (by omega) hy3
        linarith [hw_nn z]
      · have hz5 : H.degree z ≤ 5 := by
          by_contra hz6
          have hbij : Bijective (fun i : Fin 3 => (⟨(![x, y, z] : Fin 3 → V) i, by
              rw [heq]; fin_cases i <;> simp⟩ : e)) := by
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ?_, ?_⟩
            · have hv : (![x, y, z] : Fin 3 → V) i = ![x, y, z] j := congrArg Subtype.val h
              fin_cases i <;> fin_cases j <;>
                first
                | rfl
                | exact absurd hv hxy
                | exact absurd hv hxz
                | exact absurd hv hxy.symm
                | exact absurd hv hyz
                | exact absurd hv hxz.symm
                | exact absurd hv hyz.symm
            · rw [Fintype.card_fin, Fintype.card_coe, hc3]
          exact hnocrown.false (Classical.choice (exists_kCrown_of_degree_sequence hlin he
            (Equiv.ofBijective _ hbij) (fun i => by
              fin_cases i <;> dsimp [Equiv.ofBijective] <;> omega)))
        have hnot_z : ¬(∀ u ∈ e.erase z, H.degree u ≤ 3) := fun h => by
          have := h y (mem_erase.mpr ⟨hyz, by rw [heq]; simp⟩); omega
        have hnot_y : ¬(∀ u ∈ e.erase y, H.degree u ≤ 3) := fun h => by
          have := h z (mem_erase.mpr ⟨hyz.symm, by rw [heq]; simp⟩); omega
        by_cases hx3 : H.degree x ≤ 3
        · have hwx : (1 / 2 : ℝ) ≤ w e x := hw_le3 x hx_pos hx3
          have hwy : (3 / 10 : ℝ) ≤ w e y := hw_45 y (by omega) (by omega) hnot_y
          have hwz : (3 / 10 : ℝ) ≤ w e z := hw_45 z (by omega) hz5 hnot_z
          linarith
        · by_cases hy4 : H.degree y = 4
          · have hx4 : H.degree x = 4 := by omega
            have hwx : w e x = 3 / 8 := hw_d4 e x hx4
            have hwy : w e y = 3 / 8 := hw_d4 e y hy4
            have hwz : (3 / 10 : ℝ) ≤ w e z := hw_45 z (by omega) hz5 hnot_z
            linarith
          · have hy5 : H.degree y = 5 := by omega
            have hz5' : H.degree z = 5 := by omega
            have ⟨hrich_y, hrich_z⟩ := deg5_rich_of_heavy_edge hlin hnocrown he hxy hxz hyz heq
              (by omega) hy5 hz5'
            have hwy : w e y = 1 / 2 :=
              hw_d5_rich_no e y hy5 (by dsimp only [isRich]; convert hrich_y) hnot_y
            have hwz : w e z = 1 / 2 :=
              hw_d5_rich_no e z hz5' (by dsimp only [isRich]; convert hrich_z) hnot_z
            linarith [hw_nn x]
  have hdouble : (#H.edges : ℝ) ≤ (3 / 2 : ℝ) * (#L : ℝ) := by
    have h1 : (#H.edges : ℝ) ≤ ∑ e ∈ H.edges, ∑ v ∈ e, w e v := by
      calc (#H.edges : ℝ) = ∑ _e ∈ H.edges, (1 : ℝ) := by simp
        _ ≤ ∑ e ∈ H.edges, ∑ v ∈ e, w e v := sum_le_sum hw_edge
    have h2 : (∑ e ∈ H.edges, ∑ v ∈ e, w e v) = ∑ v : V, ∑ e ∈ H.incEdges v, w e v := by
      have hL : (∑ e ∈ H.edges, ∑ v ∈ e, w e v) =
          ∑ e ∈ H.edges, ∑ v : V, if v ∈ e then w e v else 0 :=
        sum_congr rfl fun e _ => by rw [← sum_filter]; congr 1; ext v; simp
      have hR : (∑ v : V, ∑ e ∈ H.incEdges v, w e v) =
          ∑ v : V, ∑ e ∈ H.edges, if v ∈ e then w e v else 0 :=
        sum_congr rfl fun v _ => by
          rw [← sum_filter]; congr 1; ext e; simp [mem_incEdges_iff]
      rw [hL, hR, sum_comm]
    have h3 : (∑ v : V, ∑ e ∈ H.incEdges v, w e v) ≤ (3 / 2 : ℝ) * (#L : ℝ) := by
      calc ∑ v : V, ∑ e ∈ H.incEdges v, w e v
          ≤ ∑ v : V, if v ∈ L then (3 / 2 : ℝ) else 0 := sum_le_sum fun v _ => hw_vert v
        _ = (3 / 2 : ℝ) * (#L : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; simp
    linarith
  rw [← hL_card]
  have hreal : (2 : ℝ) * (#H.edges : ℝ) ≤ 3 * (#L : ℝ) := by linarith
  exact_mod_cast hreal

end Papers.arxiv_2503_17114
