module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_26410.Defs

/-!
# Property P and Inverse-Clique Edge Lower Bounds (`arXiv:2510.26410`)

Formalization of Property P (`HasExternalCliqueNeighbor`), the Property P inverse-clique bound
(`Lem:Property-P`), and the general inverse-clique lower bounds (`thm:lowerbound-c(e)`) from
Liu and Ning, *A new spectral Turán theorem for weighted graphs and consequences*
(`arXiv:2510.26410`).

## Main declarations

- `Papers.arxiv_2510_26410.HasExternalCliqueNeighbor`,
  `Papers.arxiv_2510_26410.hasExternalCliqueNeighbor_def`,
  `Papers.arxiv_2510_26410.hasExternalCliqueNeighbor_iff`,
  `Papers.arxiv_2510_26410.hasExternalCliqueNeighbor_iff_of_iso`,
  `Papers.arxiv_2510_26410.not_hasExternalCliqueNeighbor_bot`,
  `Papers.arxiv_2510_26410.edgeCliqueNum_le_degree_of_hasExternalCliqueNeighbor`.
- `Papers.arxiv_2510_26410.lem_property_p` (`Lem:Property-P`):
  inverse-clique edge sum bound for isolated-vertex-free graphs with Property P.
- `Papers.arxiv_2510_26410.thm_lowerbound_ce_connected_minor`,
  `Papers.arxiv_2510_26410.thm_lowerbound_ce_connected`,
  `Papers.arxiv_2510_26410.thm_lowerbound_ce_minor`,
  `Papers.arxiv_2510_26410.thm_lowerbound_ce_components`,
  `Papers.arxiv_2510_26410.thm_lowerbound_ce` (`thm:lowerbound-c(e)`):
  inverse-clique lower bounds in terms of order and connected components.

## Source correspondence

Corresponds to Theorem 1.2 (`thm:lowerbound-c(e)`) in Section 1 and Lemma 5.1 (`Lem:Property-P`)
plus the proof of Theorem 1.2 in Section 5 of `arXiv:2510.26410`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26410

open SimpleGraph
open scoped Finset

private lemma sym2_mem_iff_endpoints {V : Type*} (u v x : V) :
    x ∈ s(u, v) ↔ x = u ∨ x = v :=
  Sym2.mem_iff

private lemma cast_choose_two_real {k : ℕ} (hk : 1 ≤ k) :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hk_mul : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel k.even_mul_pred_self.two_dvd
  have hreal : ((k.choose 2 : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hk_mul
  rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at hreal
  linarith

/-! ### 1. External Clique Neighbors (Property P) -/

section PropertyP

variable {V W : Type*}

/-- A simple graph `G` has **external clique neighbors** (Property P) if every vertex of every
maximal clique in `G` has at least one neighbor outside that clique. -/
@[nolint defsWithUnderscore]
def HasExternalCliqueNeighbor (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, Maximal G.IsClique s → ∀ v ∈ s, ∃ w : V, w ∉ s ∧ G.Adj v w

theorem hasExternalCliqueNeighbor_def (G : SimpleGraph V) :
    HasExternalCliqueNeighbor G =
      (∀ s : Set V, Maximal G.IsClique s → ∀ v ∈ s, ∃ w : V, w ∉ s ∧ G.Adj v w) := by
  rw [HasExternalCliqueNeighbor]

@[grind =]
theorem hasExternalCliqueNeighbor_iff (G : SimpleGraph V) :
    HasExternalCliqueNeighbor G ↔
      ∀ s : Set V, Maximal G.IsClique s → ∀ v ∈ s, ∃ w : V, w ∉ s ∧ G.Adj v w := by
  rw [HasExternalCliqueNeighbor]

private lemma hasExternalCliqueNeighbor_iso_mp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : HasExternalCliqueNeighbor G) : HasExternalCliqueNeighbor H := by
  intro t ⟨ht, htmax⟩ y hy
  let s : Set V := e.symm '' t
  have hsmax : Maximal G.IsClique s := by
    refine ⟨fun a ⟨y₁, hy₁, ha⟩ b ⟨y₂, hy₂, hb⟩ hab ↦ ?_, fun u hu hsu b hbu ↦ ?_⟩
    · subst ha hb
      exact e.symm.map_rel_iff.mpr (ht hy₁ hy₂ (fun h ↦ hab (congrArg e.symm h)))
    · have het : t ⊆ e '' u := fun z hz ↦ ⟨e.symm z, hsu ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩
      have heu : H.IsClique (e '' u) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact e.map_rel_iff.mpr (hu ha hb (fun h ↦ hab (congrArg e h)))
      have hebm : e b ∈ t := htmax heu het (Set.mem_image_of_mem e hbu)
      exact ⟨e b, hebm, e.symm_apply_apply b⟩
  obtain ⟨w, hws, hvw⟩ := hG s hsmax (e.symm y) ⟨y, hy, rfl⟩
  refine ⟨e w, fun hwt ↦ hws ⟨e w, hwt, e.symm_apply_apply w⟩, ?_⟩
  simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hvw

/-- Graph isomorphisms preserve Property P (`HasExternalCliqueNeighbor`). -/
theorem hasExternalCliqueNeighbor_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    HasExternalCliqueNeighbor G ↔ HasExternalCliqueNeighbor H :=
  ⟨hasExternalCliqueNeighbor_iso_mp e, hasExternalCliqueNeighbor_iso_mp e.symm⟩

@[simp]
theorem not_hasExternalCliqueNeighbor_bot [Nonempty V] :
    ¬ HasExternalCliqueNeighbor (⊥ : SimpleGraph V) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h
  have hmax : Maximal (⊥ : SimpleGraph V).IsClique ({v₀} : Set V) := by
    refine ⟨isClique_singleton v₀, fun t ht hsub a hat ↦ ?_⟩
    exact (ht.subsingleton (hsub (Set.mem_singleton v₀)) hat).symm ▸ Set.mem_singleton v₀
  obtain ⟨w, _, hadj⟩ := h {v₀} hmax v₀ (Set.mem_singleton v₀)
  exact hadj

private lemma exists_maximal_isClique_of_finset [Finite V] (G : SimpleGraph V)
    {s : Finset V} (hs : G.IsClique (s : Set V)) :
    ∃ M : Finset V, Maximal G.IsClique (M : Set V) ∧ s ⊆ M := by
  classical
  have := Fintype.ofFinite V
  let cands : Finset (Finset V) := Finset.univ.filter fun t ↦ G.IsClique (t : Set V) ∧ s ⊆ t
  have hne : cands.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image cands Finset.card hne
  have hM_props := (Finset.mem_filter.mp hM).2
  refine ⟨M, ⟨hM_props.1, fun t ht hMt x hxt ↦ ?_⟩, hM_props.2⟩
  by_contra hxM
  let tf : Finset V := Finset.univ.filter (· ∈ t)
  have htf_mem : tf ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun a ha b hb hab ↦ ht (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab,
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMt (hM_props.2 hz)⟩⟩
  have hlt : #M < #tf := Finset.card_lt_card
    ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMt hz⟩,
      Finset.not_subset.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩, hxM⟩⟩
  exact Nat.not_lt.mpr (hMmax tf htf_mem) hlt

/-- If `G` satisfies Property P, then for every edge `uv`,
`G.edgeCliqueNum s(u, v) ≤ G.degree u`. -/
theorem edgeCliqueNum_le_degree_of_hasExternalCliqueNeighbor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hP : HasExternalCliqueNeighbor G) {u v : V} (h : G.Adj u v) :
    G.edgeCliqueNum s(u, v) ≤ G.degree u := by
  classical
  obtain ⟨K, hK, huK, _⟩ := exists_isNClique_edgeCliqueNum h
  obtain ⟨M, hMmax, hKM⟩ := exists_maximal_isClique_of_finset G hK.isClique
  obtain ⟨w, hwM, huw⟩ := hP (M : Set V) hMmax u (hKM huK)
  have hwK : w ∉ K := fun hw ↦ hwM (hKM hw)
  have hsub : insert w (K.erase u) ⊆ G.neighborFinset u := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (G.mem_neighborFinset u _).mpr huw
    · obtain ⟨hzu, hzK⟩ := Finset.mem_erase.mp hz'
      exact (G.mem_neighborFinset u z).mpr (hK.isClique huK hzK hzu.symm)
  have hcard : #(insert w (K.erase u)) = G.edgeCliqueNum s(u, v) := by
    rw [Finset.card_insert_of_notMem (fun hw ↦ hwK (Finset.erase_subset _ _ hw)),
      Finset.card_erase_add_one huK, hK.card_eq]
  exact hcard ▸ (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree u)

/-- **Property P inverse-clique lower bound** (`Lem:Property-P`): if `G` is finite with no
isolated vertices and satisfies Property P, then `∑ e ∈ G.edgeFinset, 1 / cl_G(e) ≥ |V| / 2`. -/
theorem lem_property_p [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices)
    (hP : HasExternalCliqueNeighbor G) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ) := by
  have hterm : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ (1 : ℝ) / (G.degree u : ℝ) + 1 / (G.degree v : ℝ),
        fun _ _ ↦ add_comm _ _⟩ e ≤ 2 * (1 / (G.edgeCliqueNum e : ℝ)) := by
    intro e he
    induction e using Sym2.ind with | _ u v => ?_
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hcu : 0 < (G.edgeCliqueNum s(u, v) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_edgeCliqueNum_of_adj huv))
    have hdu : (G.edgeCliqueNum s(u, v) : ℝ) ≤ G.degree u :=
      Nat.cast_le.mpr (edgeCliqueNum_le_degree_of_hasExternalCliqueNeighbor hP huv)
    have hdv : (G.edgeCliqueNum s(u, v) : ℝ) ≤ G.degree v := by
      rw [Sym2.eq_swap]
      exact Nat.cast_le.mpr (edgeCliqueNum_le_degree_of_hasExternalCliqueNeighbor hP huv.symm)
    have h1 : (1 : ℝ) / (G.degree u : ℝ) ≤ 1 / (G.edgeCliqueNum s(u, v) : ℝ) :=
      one_div_le_one_div_of_le hcu hdu
    have h2 : (1 : ℝ) / (G.degree v : ℝ) ≤ 1 / (G.edgeCliqueNum s(u, v) : ℝ) :=
      one_div_le_one_div_of_le hcu hdv
    simp only [Sym2.lift_mk]
    linarith
  have hsum_le :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (1 : ℝ) / (G.degree u : ℝ) + 1 / (G.degree v : ℝ),
        fun _ _ ↦ add_comm _ _⟩ e ≤ 2 * ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hdeg_pos : ∀ v : V, (G.degree v : ℝ) ≠ 0 := fun v ↦ by
    obtain ⟨w, hvw⟩ := hnoiso v
    have hd : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩
    exact Nat.cast_ne_zero.mpr hd.ne'
  have hlhs :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (1 : ℝ) / (G.degree u : ℝ) + 1 / (G.degree v : ℝ),
        fun _ _ ↦ add_comm _ _⟩ e = (Fintype.card V : ℝ) := by
    rw [sum_edgeFinset_lift_add]
    have h1 : ∀ v : V, (G.degree v : ℝ) * ((1 : ℝ) / (G.degree v : ℝ)) = 1 := fun v ↦
      mul_one_div_cancel (hdeg_pos v)
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

end PropertyP

/-! ### 2. Inverse-Clique Lower Bounds (`thm:lowerbound-c(e)`) -/

section InverseCliqueBounds

private lemma connected_induce_compl_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Nat.card V) {S : Finset V} (hS : G.IsClique (S : Set V))
    {w : V} (hwS : w ∈ S) (hNw : ∀ u, G.Adj w u → u ∈ S) :
    (G.induce ({w}ᶜ : Set V)).Connected := by
  classical
  have := Fintype.ofFinite V
  have hne : Nonempty ({w}ᶜ : Set V) := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    have hle1 : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ]
      refine Finset.card_le_one.mpr fun a _ b _ ↦ ?_
      have ha : a = w := by by_contra hne; exact False.elim (hem.false ⟨a, hne⟩)
      have hb : b = w := by by_contra hne; exact False.elim (hem.false ⟨b, hne⟩)
      exact ha.trans hb.symm
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hG.preconnected x y).exists_isPath
  by_cases hw_mem : w ∈ p.support
  · let p₁ := p.takeUntil w hw_mem
    let p₂ := p.dropUntil w hw_mem
    have hp₁_ne : x ≠ w := hx
    have hp₂_ne : w ≠ y := Ne.symm hy
    cases hp₂_eq : p₂ with
    | nil => exact absurd rfl hp₂_ne
    | @cons _ b _ hwb q₂ =>
      cases hp₁_rev : p₁.reverse with
      | nil => exact absurd rfl hp₁_ne
      | @cons _ a _ hwa q₁ =>
        have hp_app : p = p₁.append p₂ := (Walk.take_spec p hw_mem).symm
        have hp₁_eq : p₁ = q₁.reverse.concat hwa.symm := by
          have := congrArg Walk.reverse hp₁_rev
          simpa [Walk.reverse_cons, ← Walk.concat_eq_append] using this
        have hsupp_eq : p.support = q₁.reverse.support ++ (w :: q₂.support) := by
          rw [hp_app, Walk.support_append, hp₁_eq, Walk.support_concat, hp₂_eq,
            Walk.support_cons, List.tail_cons, List.append_assoc]
          rfl
        have ha_mem : a ∈ q₁.reverse.support := by simp
        have hb_mem : b ∈ q₂.support := by simp
        have hp_nodup := hp.support_nodup
        rw [hsupp_eq, List.nodup_append] at hp_nodup
        have hw_not_q₁ : w ∉ q₁.reverse.support :=
          fun h ↦ hp_nodup.2.2 w h w List.mem_cons_self rfl
        have hw_not_q₂ : w ∉ q₂.support := (List.nodup_cons.mp hp_nodup.2.1).1
        have hab_ne : a ≠ b := fun h ↦
          hp_nodup.2.2 a ha_mem b (List.mem_cons_of_mem w hb_mem) h
        have hab : G.Adj a b := hS (hNw a hwa) (hNw b hwb) hab_ne
        let q : G.Walk x y := q₁.reverse.append (Walk.cons hab q₂)
        have hq_avoid : ∀ z ∈ q.support, z ∈ ({w}ᶜ : Set V) := fun z hz hzw ↦ by
          subst hzw
          rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hw_not_q₁ hz1
          · exact hw_not_q₂ hz2
        exact ⟨q.induce ({w}ᶜ) hq_avoid⟩
  · exact ⟨p.induce ({w}ᶜ) fun z hz hzw ↦ hw_mem (hzw ▸ hz)⟩

private lemma exists_clique_neighbor_subset_of_not_propertyP {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnoP : ¬ HasExternalCliqueNeighbor G) :
    ∃ (S : Finset V) (w : V), G.IsClique (S : Set V) ∧ w ∈ S ∧ ∀ u, G.Adj w u → u ∈ S := by
  classical
  have := Fintype.ofFinite V
  simp only [HasExternalCliqueNeighbor, not_forall, not_exists, not_and] at hnoP
  obtain ⟨s, hsmax, w, hws, hNw⟩ := hnoP
  let S : Finset V := Finset.univ.filter (· ∈ s)
  have hS_cliq : G.IsClique (S : Set V) := fun a ha b hb hab ↦
    hsmax.1 (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 hab
  refine ⟨S, w, hS_cliq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩, fun u hwu ↦ ?_⟩
  by_contra huS
  exact hNw u (fun hus ↦ huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus⟩)) hwu

private lemma edgeFinset_partition_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {w : V} (hS : G.IsClique (S : Set V))
    (hwS : w ∈ S) (hNw : ∀ u, G.Adj w u → u ∈ S) :
    let G' := G.induce ({w}ᶜ : Set V)
    let ι : Sym2 ({w}ᶜ : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let j : V ↪ Sym2 V :=
      ⟨fun v ↦ s(w, v), fun a b hab ↦ by
        rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1⟩
    Disjoint (G'.edgeFinset.map ι) ((S.erase w).map j) ∧
      G.edgeFinset = G'.edgeFinset.map ι ∪ (S.erase w).map j := by
  classical
  intro G' ι j
  refine ⟨Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_, Finset.ext fun e ↦ ?_⟩
  · simp only [Finset.mem_map] at he1 he2
    rcases he1 with ⟨e', _, heq1⟩
    rcases he2 with ⟨v, _, heq2⟩
    have hmem : w ∈ e := by rw [← heq2]; exact Sym2.mem_mk_left w v
    rw [← heq1] at hmem
    rcases Sym2.mem_map.mp hmem with ⟨x, _, hxw⟩
    exact x.2 hxw
  · induction e using Sym2.ind with | _ a b => ?_
    simp only [Finset.mem_union, Finset.mem_map, G.mem_edgeFinset, G'.mem_edgeFinset]
    constructor
    · intro hab
      by_cases ha : a = w
      · subst ha
        right
        exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne.symm, hNw b hab⟩, rfl⟩
      · by_cases hb : b = w
        · subst hb
          right
          refine ⟨a, Finset.mem_erase.mpr ⟨hab.ne, hNw a hab.symm⟩, ?_⟩
          exact Sym2.eq_swap
        · left
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    · rintro (⟨e', he', heq⟩ | ⟨v, hv, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
        change Sym2.map Subtype.val s(x, y) = s(a, b) at heq
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · exact he'.symm
      · change s(w, v) = s(a, b) at heq
        obtain ⟨hvw, hvS⟩ := Finset.mem_erase.mp hv
        have hwv : G.Adj w v := hS hwS hvS hvw.symm
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwv
        · exact hwv.symm

private lemma clique_subset_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {S K : Finset V}
    {w : V} (hwS : w ∈ S) (hNw : ∀ u, G.Adj w u → u ∈ S)
    (hK : G.IsClique (K : Set V)) (hwK : w ∈ K) : K ⊆ S := by
  intro z hz
  by_cases hzw : z = w
  · exact hzw ▸ hwS
  · exact hNw z (hK hwK hz (Ne.symm hzw))

private lemma edgeCliqueNum_incident_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} {w v : V} (hS : G.IsClique (S : Set V)) (hwS : w ∈ S)
    (hNw : ∀ u, G.Adj w u → u ∈ S) (hvS : v ∈ S) (hvw : v ≠ w) :
    G.edgeCliqueNum s(w, v) = #S := by
  have hwv : G.Adj w v := hS hwS hvS hvw.symm
  refine le_antisymm ?_ (hS.card_le_edgeCliqueNum fun z hz ↦ by
    rcases (sym2_mem_iff_endpoints w v z).mp hz with rfl | rfl <;> assumption)
  obtain ⟨K, hK, hwK, _⟩ := exists_isNClique_edgeCliqueNum hwv
  exact hK.card_eq ▸ Finset.card_le_card (clique_subset_of_neighbor_subset hwS hNw hK.isClique hwK)

private lemma connected_inv_edgeCliqueNum_bounds_aux (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → 2 ≤ n →
        ((n : ℝ) / 2 ≤ ∑ e ∈ H.edgeFinset, 1 / ((H.edgeCliqueNum e : ℝ) - 1)) ∧
          (((n : ℝ) - 1) / 2 ≤ ∑ e ∈ H.edgeFinset, 1 / (H.edgeCliqueNum e : ℝ)) := by
  classical
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro W _ H _ hWcard hHconn hm2
    by_cases hP : HasExternalCliqueNeighbor H
    · have hnoiso : H.HasNoIsolatedVertices := fun v ↦ by
        have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact hHconn.preconnected.exists_adj_of_nontrivial v
      have hbd := lem_property_p H hnoiso hP
      rw [hWcard] at hbd
      have hminor :
          ∑ e ∈ H.edgeFinset, 1 / (H.edgeCliqueNum e : ℝ) ≤
            ∑ e ∈ H.edgeFinset, 1 / ((H.edgeCliqueNum e : ℝ) - 1) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have h2 : (2 : ℝ) ≤ H.edgeCliqueNum e :=
          Nat.cast_le.mpr (H.two_le_edgeCliqueNum_of_mem_edgeFinset he)
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      refine ⟨hbd.trans hminor, le_trans ?_ hbd⟩
      linarith
    · rcases eq_or_lt_of_le hm2 with hm_eq2 | hm_gt2
      · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u⟩ := hHconn.nonempty
        obtain ⟨v, huv⟩ := hHconn.preconnected.exists_adj_of_nontrivial u
        have hW2 : Fintype.card W = 2 := by omega
        have hcl_eq2 : H.edgeCliqueNum s(u, v) = 2 := by
          refine le_antisymm ?_ (two_le_edgeCliqueNum_of_adj huv)
          obtain ⟨K, hK, _, _⟩ := exists_isNClique_edgeCliqueNum huv
          exact hK.card_eq ▸ (Finset.card_le_univ K).trans_eq hW2
        have he_mem : s(u, v) ∈ H.edgeFinset := H.mem_edgeFinset.mpr huv
        have hterm1 : (1 : ℝ) / ((H.edgeCliqueNum s(u, v) : ℝ) - 1) = 1 := by
          rw [hcl_eq2]; norm_num
        have hterm2 : (1 : ℝ) / (H.edgeCliqueNum s(u, v) : ℝ) = 1 / 2 := by
          rw [hcl_eq2]; norm_num
        have hs1 : (1 : ℝ) ≤ ∑ e ∈ H.edgeFinset, 1 / ((H.edgeCliqueNum e : ℝ) - 1) := by
          have hle := Finset.single_le_sum (f := fun e ↦ (1 : ℝ) / ((H.edgeCliqueNum e : ℝ) - 1))
            (fun e he ↦ by
              have h2 : (2 : ℝ) ≤ H.edgeCliqueNum e :=
                Nat.cast_le.mpr (H.two_le_edgeCliqueNum_of_mem_edgeFinset he)
              have : (0 : ℝ) < (H.edgeCliqueNum e : ℝ) - 1 := by linarith
              positivity)
            he_mem
          linarith
        have hs2 : (1 : ℝ) / 2 ≤ ∑ e ∈ H.edgeFinset, 1 / (H.edgeCliqueNum e : ℝ) := by
          have hle := Finset.single_le_sum (f := fun e ↦ (1 : ℝ) / (H.edgeCliqueNum e : ℝ))
            (fun _ _ ↦ by positivity) he_mem
          linarith
        have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [← hm_eq2, htwo]
        exact ⟨le_trans (by norm_num) hs1, le_trans (by norm_num) hs2⟩
      · have hm2' : 2 ≤ m := by omega
        obtain ⟨S, w, hS, hwS, hNw⟩ := exists_clique_neighbor_subset_of_not_propertyP hP
        let H' := H.induce ({w}ᶜ : Set W)
        have hcard_W' : Fintype.card ({w}ᶜ : Set W) = m := by
          let eC : ({w}ᶜ : Set W) ≃ {v : W // v ∈ Finset.univ.erase w} :=
            { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
              invFun := fun ⟨v, hv⟩ ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [Fintype.card_congr eC, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hWcard,
            Nat.add_sub_cancel]
        have hH'conn : H'.Connected :=
          connected_induce_compl_singleton hHconn (by rw [Nat.card_eq_fintype_card]; omega)
            hS hwS hNw
        obtain ⟨ih1, ih2⟩ := ih H' hcard_W' hH'conn hm2'
        obtain ⟨hdisj, heq_edges⟩ := edgeFinset_partition_vertex H hS hwS hNw
        let ι : Sym2 ({w}ᶜ : Set W) ↪ Sym2 W :=
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        let j : W ↪ Sym2 W :=
          ⟨fun v ↦ s(w, v), fun a b hab ↦ by
            rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1⟩
        have hSplit : ∀ f : Sym2 W → ℝ,
            ∑ e ∈ H.edgeFinset, f e =
              ∑ e' ∈ H'.edgeFinset, f (ι e') + ∑ v ∈ S.erase w, f (j v) := fun f ↦ by
          rw [heq_edges, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        have hS2 : 2 ≤ #S := by
          have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨u, hwu⟩ := hHconn.preconnected.exists_adj_of_nontrivial w
          exact Finset.one_lt_card.mpr ⟨w, hwS, u, hNw u hwu, hwu.ne⟩
        have hinc_cl : ∀ v ∈ S.erase w, H.edgeCliqueNum (j v) = #S := fun v hv ↦
          edgeCliqueNum_incident_eq hS hwS hNw (Finset.mem_of_mem_erase hv)
            (Finset.ne_of_mem_erase hv)
        let bad : Finset (Sym2 ({w}ᶜ : Set W)) :=
          H'.edgeFinset.filter fun e' ↦
            ∀ K : Finset W, H.IsNClique (H.edgeCliqueNum (ι e')) K → (∀ x ∈ e', x.1 ∈ K) → w ∈ K
        have hbad_memS : ∀ e' ∈ bad, ∀ x ∈ e', x.1 ∈ S := by
          intro e' he' x hx
          have hmem' := (Finset.mem_filter.mp he').1
          have hdrop := (Finset.mem_filter.mp he').2
          induction e' using Sym2.ind with | _ a b =>
          have hab : H.Adj a.1 b.1 := H'.mem_edgeFinset.mp hmem'
          obtain ⟨K, hK, haK, hbK⟩ := exists_isNClique_edgeCliqueNum hab
          have hwK : w ∈ K := hdrop K hK fun z hz ↦ by
            rcases (sym2_mem_iff_endpoints a b z).mp hz with rfl | rfl <;> assumption
          have hKsub : K ⊆ S := clique_subset_of_neighbor_subset hwS hNw hK.isClique hwK
          rcases (sym2_mem_iff_endpoints a b x).mp hx with hxa | hxb
          · rw [hxa]; exact hKsub haK
          · rw [hxb]; exact hKsub hbK
        have hbad_card : (#bad : ℝ) ≤ ((#S : ℝ) - 1) * ((#S : ℝ) - 2) / 2 := by
          let T := ({x : ({w}ᶜ : Set W) | x.1 ∈ S} : Set ({w}ᶜ : Set W))
          let eT : T ≃ {v : W // v ∈ S.erase w} :=
            { toFun := fun ⟨⟨v, hv⟩, hvs⟩ ↦ ⟨v, Finset.mem_erase.mpr ⟨hv, hvs⟩⟩
              invFun := fun ⟨v, hv⟩ ↦
                ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, (Finset.mem_erase.mp hv).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have hTcard : Fintype.card T = #S - 1 := by
            rw [Fintype.card_congr eT, Fintype.card_coe, Finset.card_erase_of_mem hwS]
          let ιT : Sym2 T ↪ Sym2 ({w}ᶜ : Set W) :=
            ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
          have hbad_sub : bad ⊆ (H'.induce T).edgeFinset.map ιT := fun e' he' ↦ by
            have he'_edge := (Finset.mem_filter.mp he').1
            have he'T := hbad_memS e' he'
            induction e' using Sym2.ind with | _ a b =>
            refine Finset.mem_map.mpr ⟨s(⟨a, he'T a (Sym2.mem_mk_left a b)⟩,
              ⟨b, he'T b (Sym2.mem_mk_right a b)⟩), ?_, rfl⟩
            exact (H'.induce T).mem_edgeFinset.mpr (H'.mem_edgeFinset.mp he'_edge)
          have hbad_nat : #bad ≤ (#S - 1).choose 2 :=
            (Finset.card_le_card hbad_sub).trans <|
              (Finset.card_map ιT).le.trans <|
                ((H'.induce T).card_edgeFinset_le_card_choose_two).trans_eq (by rw [hTcard])
          have hchoose :
              ((#S - 1).choose 2 : ℝ) = ((#S - 1 : ℕ) : ℝ) * (((#S - 1 : ℕ) : ℝ) - 1) / 2 :=
            cast_choose_two_real (by omega)
          have hsub_real : ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub_real] at hchoose
          calc (#bad : ℝ) ≤ ((#S - 1).choose 2 : ℝ) := Nat.cast_le.mpr hbad_nat
            _ = ((#S : ℝ) - 1) * ((#S : ℝ) - 2) / 2 := by rw [hchoose]; ring
        have hcomp_edge : ∀ e' ∈ H'.edgeFinset,
            (e' ∉ bad → H'.edgeCliqueNum e' = H.edgeCliqueNum (ι e')) ∧
            (e' ∈ bad → H.edgeCliqueNum (ι e') = #S ∧ #S - 1 ≤ H'.edgeCliqueNum e' ∧ 3 ≤ #S) := by
          intro e' he'
          induction e' using Sym2.ind with | _ a b =>
          have hab : H.Adj a.1 b.1 := H'.mem_edgeFinset.mp he'
          constructor
          · intro hnbad
            refine le_antisymm (H.edgeCliqueNum_induce_le _ s(a, b)) ?_
            have hnot_all : ¬ ∀ K : Finset W, H.IsNClique (H.edgeCliqueNum (ι s(a, b))) K →
                (∀ x ∈ s(a, b), x.1 ∈ K) → w ∈ K :=
              fun h ↦ hnbad (Finset.mem_filter.mpr ⟨he', h⟩)
            push Not at hnot_all
            obtain ⟨K, hK, hxK, hwK⟩ := hnot_all
            have hmem' : ∀ z ∈ K, z ∈ ({w}ᶜ : Set W) := fun z hz hzw ↦ hwK (hzw ▸ hz)
            let K' : Finset ({w}ᶜ : Set W) := K.subtype (· ∈ ({w}ᶜ : Set W))
            have hmap : K'.map (.subtype _) = K := Finset.subtype_map_of_mem hmem'
            have hK' : H'.IsNClique (H.edgeCliqueNum (ι s(a, b))) K' :=
              (isNClique_induce_iff _ K' _).mpr (hmap.symm ▸ hK)
            exact hK'.le_edgeCliqueNum fun z hz ↦ Finset.mem_subtype.mpr (hxK z hz)
          · intro hbad
            have haS : a.1 ∈ S := hbad_memS s(a, b) hbad a (Sym2.mem_mk_left a b)
            have hbS : b.1 ∈ S := hbad_memS s(a, b) hbad b (Sym2.mem_mk_right a b)
            have hab_ne : a.1 ≠ b.1 := hab.ne
            have hS3 : 3 ≤ #S := by
              have hsub3 : ({w, a.1, b.1} : Finset W) ⊆ S := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have hcard3 : #({w, a.1, b.1} : Finset W) = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [Ne.symm a.2, Ne.symm b.2]),
                  Finset.card_pair hab_ne]
              exact hcard3 ▸ Finset.card_le_card hsub3
            obtain ⟨K, hK, _, _⟩ := exists_isNClique_edgeCliqueNum hab
            have hwK : w ∈ K := (Finset.mem_filter.mp hbad).2 K hK fun z hz ↦ by
              rcases (sym2_mem_iff_endpoints a b z).mp hz with rfl | rfl <;> assumption
            have hcleq : H.edgeCliqueNum (ι s(a, b)) = #S := by
              refine le_antisymm ?_ (hS.card_le_edgeCliqueNum fun z hz ↦ by
                change z ∈ Sym2.map Subtype.val s(a, b) at hz
                rcases Sym2.mem_map.mp hz with ⟨x, hx, rfl⟩
                rcases (sym2_mem_iff_endpoints a b x).mp hx with hxa | hxb
                · rw [hxa]; exact haS
                · rw [hxb]; exact hbS)
              exact hK.card_eq ▸ Finset.card_le_card
                (clique_subset_of_neighbor_subset hwS hNw hK.isClique hwK)
            have hS_erase_sub : ∀ z ∈ S.erase w, z ∈ ({w}ᶜ : Set W) := fun z hz hzw ↦
              (Finset.mem_erase.mp hz).1 hzw
            let S' : Finset ({w}ᶜ : Set W) := (S.erase w).subtype (· ∈ ({w}ᶜ : Set W))
            have hS'map : S'.map (.subtype _) = S.erase w :=
              Finset.subtype_map_of_mem hS_erase_sub
            have hS'cliq : H'.IsClique (S' : Set ({w}ᶜ : Set W)) := by
              rintro ⟨x, _⟩ hx ⟨y, _⟩ hy hxy
              exact hS (Finset.erase_subset w S (Finset.mem_subtype.mp hx))
                (Finset.erase_subset w S (Finset.mem_subtype.mp hy))
                fun h ↦ hxy (Subtype.ext h)
            have hS'card : #S' = #S - 1 := by
              simpa [Finset.card_erase_of_mem hwS] using
                (Finset.card_map (⟨Subtype.val, Subtype.val_injective⟩ : ({w}ᶜ : Set W) ↪ W)
                  (s := S')).symm.trans (congrArg Finset.card hS'map)
            have hle_ind : #S - 1 ≤ H'.edgeCliqueNum s(a, b) := by
              rw [← hS'card]
              refine hS'cliq.card_le_edgeCliqueNum fun z hz ↦ Finset.mem_subtype.mpr ?_
              rcases (sym2_mem_iff_endpoints a b z).mp hz with hza | hzb
              · rw [hza]; exact Finset.mem_erase.mpr ⟨a.2, haS⟩
              · rw [hzb]; exact Finset.mem_erase.mpr ⟨b.2, hbS⟩
            exact ⟨hcleq, hle_ind, hS3⟩
        have hS1 : (1 : ℕ) ≤ #S := by omega
        have hk_real2 : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS2
        have hinc_card : (#(S.erase w) : ℝ) = (#S : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hwS, Nat.cast_sub hS1, Nat.cast_one]
        have hS_sub1_ne : (#S : ℝ) - 1 ≠ 0 := by linarith
        have hS_ne : (#S : ℝ) ≠ 0 := by linarith
        constructor
        · let g₁ : Sym2 W → ℝ := fun e ↦ 1 / ((H.edgeCliqueNum e : ℝ) - 1)
          let g₁' : Sym2 ({w}ᶜ : Set W) → ℝ := fun e' ↦ 1 / ((H'.edgeCliqueNum e' : ℝ) - 1)
          have hinc1 : ∑ v ∈ S.erase w, g₁ (j v) = 1 := by
            have hcon : ∑ v ∈ S.erase w, g₁ (j v) = ∑ _v ∈ S.erase w, (1 / ((#S : ℝ) - 1)) :=
              Finset.sum_congr rfl fun v hv ↦ by simp only [g₁, hinc_cl v hv]
            rw [hcon, Finset.sum_const, nsmul_eq_mul, hinc_card, mul_one_div_cancel hS_sub1_ne]
          have hdiff1 : ∑ e' ∈ H'.edgeFinset, (g₁ (ι e') - g₁' e') ≥
              ∑ e' ∈ bad, (-1 / (((#S : ℝ) - 1) * ((#S : ℝ) - 2))) := by
            have hbad_sub_H' : bad ⊆ H'.edgeFinset := Finset.filter_subset _ _
            have hsum_on_bad :
                ∑ e' ∈ H'.edgeFinset, (g₁ (ι e') - g₁' e') =
                  ∑ e' ∈ bad, (g₁ (ι e') - g₁' e') := by
              rw [← Finset.sum_subset hbad_sub_H']
              intro e' he' hnbad
              rw [sub_eq_zero]
              simp only [g₁, g₁', (hcomp_edge e' he').1 hnbad]
            rw [hsum_on_bad]
            refine Finset.sum_le_sum fun e' he' ↦ ?_
            obtain ⟨hcl, hle_ind, hS3⟩ := (hcomp_edge e' (hbad_sub_H' he')).2 he'
            have hk3 : (3 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS3
            have hle_ind_r : (#S : ℝ) - 1 ≤ (H'.edgeCliqueNum e' : ℝ) := by
              have : ((#S - 1 : ℕ) : ℝ) ≤ (H'.edgeCliqueNum e' : ℝ) := Nat.cast_le.mpr hle_ind
              rwa [Nat.cast_sub hS1, Nat.cast_one] at this
            have hrec : g₁' e' ≤ 1 / ((#S : ℝ) - 2) := by
              dsimp only [g₁']
              exact one_div_le_one_div_of_le (by linarith) (by linarith)
            have hid : 1 / ((#S : ℝ) - 1) - 1 / ((#S : ℝ) - 2) =
                -1 / (((#S : ℝ) - 1) * ((#S : ℝ) - 2)) := by
              have h1 : (#S : ℝ) - 1 ≠ 0 := by linarith
              have h2 : (#S : ℝ) - 2 ≠ 0 := by linarith
              field_simp [h1, h2]
              ring
            have hg₁ : g₁ (ι e') = 1 / ((#S : ℝ) - 1) := by simp only [g₁, hcl]
            linarith
          have hbad_bd1 : -((1 : ℝ) / 2) ≤
              ∑ e' ∈ bad, (-1 / (((#S : ℝ) - 1) * ((#S : ℝ) - 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            by_cases hbad_em : bad = ∅
            · rw [hbad_em]; simp
            · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbad_em
              obtain ⟨_, _, hS3⟩ := (hcomp_edge e₀ (Finset.filter_subset _ _ he₀)).2 he₀
              have hk3 : (3 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS3
              have hden_pos : (0 : ℝ) < ((#S : ℝ) - 1) * ((#S : ℝ) - 2) := by nlinarith
              have hm := mul_le_mul_of_nonpos_right hbad_card
                (show (-1 / (((#S : ℝ) - 1) * ((#S : ℝ) - 2))) ≤ 0 by
                  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
              have hsimp : (((#S : ℝ) - 1) * ((#S : ℝ) - 2) / 2) *
                  (-1 / (((#S : ℝ) - 1) * ((#S : ℝ) - 2))) = -(1 / 2) := by
                have h1 : (#S : ℝ) - 1 ≠ 0 := by linarith
                have h2 : (#S : ℝ) - 2 ≠ 0 := by linarith
                field_simp [h1, h2]
              linarith
          have hsplit1 : ∑ e ∈ H.edgeFinset, g₁ e =
              ∑ e' ∈ H'.edgeFinset, g₁' e' + ∑ e' ∈ H'.edgeFinset, (g₁ (ι e') - g₁' e') +
                ∑ v ∈ S.erase w, g₁ (j v) := by
            rw [hSplit g₁, ← Finset.sum_add_distrib]
            have heq' : ∑ e' ∈ H'.edgeFinset, (g₁' e' + (g₁ (ι e') - g₁' e')) =
                ∑ e' ∈ H'.edgeFinset, g₁ (ι e') :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [heq']
          change (↑(m + 1) : ℝ) / 2 ≤ ∑ e ∈ H.edgeFinset, g₁ e
          push_cast
          linarith
        · let g₂ : Sym2 W → ℝ := fun e ↦ 1 / (H.edgeCliqueNum e : ℝ)
          let g₂' : Sym2 ({w}ᶜ : Set W) → ℝ := fun e' ↦ 1 / (H'.edgeCliqueNum e' : ℝ)
          have hinc2 : ∑ v ∈ S.erase w, g₂ (j v) = ((#S : ℝ) - 1) / (#S : ℝ) := by
            have hcon : ∑ v ∈ S.erase w, g₂ (j v) = ∑ _v ∈ S.erase w, (1 / (#S : ℝ)) :=
              Finset.sum_congr rfl fun v hv ↦ by simp only [g₂, hinc_cl v hv]
            rw [hcon, Finset.sum_const, nsmul_eq_mul, hinc_card]
            ring
          have hdiff2 : ∑ e' ∈ H'.edgeFinset, (g₂ (ι e') - g₂' e') ≥
              ∑ e' ∈ bad, (-1 / ((#S : ℝ) * ((#S : ℝ) - 1))) := by
            have hbad_sub_H' : bad ⊆ H'.edgeFinset := Finset.filter_subset _ _
            have hsum_on_bad :
                ∑ e' ∈ H'.edgeFinset, (g₂ (ι e') - g₂' e') =
                  ∑ e' ∈ bad, (g₂ (ι e') - g₂' e') := by
              rw [← Finset.sum_subset hbad_sub_H']
              intro e' he' hnbad
              rw [sub_eq_zero]
              simp only [g₂, g₂', (hcomp_edge e' he').1 hnbad]
            rw [hsum_on_bad]
            refine Finset.sum_le_sum fun e' he' ↦ ?_
            obtain ⟨hcl, hle_ind, hS3⟩ := (hcomp_edge e' (hbad_sub_H' he')).2 he'
            have hk3 : (3 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS3
            have hle_ind_r : (#S : ℝ) - 1 ≤ (H'.edgeCliqueNum e' : ℝ) := by
              have : ((#S - 1 : ℕ) : ℝ) ≤ (H'.edgeCliqueNum e' : ℝ) := Nat.cast_le.mpr hle_ind
              rwa [Nat.cast_sub hS1, Nat.cast_one] at this
            have hrec : g₂' e' ≤ 1 / ((#S : ℝ) - 1) := by
              dsimp only [g₂']
              exact one_div_le_one_div_of_le (by linarith) hle_ind_r
            have hid : 1 / (#S : ℝ) - 1 / ((#S : ℝ) - 1) =
                -1 / ((#S : ℝ) * ((#S : ℝ) - 1)) := by
              field_simp [hS_ne, hS_sub1_ne]
              ring
            have hg₂ : g₂ (ι e') = 1 / (#S : ℝ) := by simp only [g₂, hcl]
            linarith
          have hbad_bd2 : -(((#S : ℝ) - 2) / (2 * (#S : ℝ))) ≤
              ∑ e' ∈ bad, (-1 / ((#S : ℝ) * ((#S : ℝ) - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hden_pos : (0 : ℝ) < (#S : ℝ) * ((#S : ℝ) - 1) := by nlinarith
            have hm := mul_le_mul_of_nonpos_right hbad_card
              (show (-1 / ((#S : ℝ) * ((#S : ℝ) - 1))) ≤ 0 by
                exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
            have hsimp : (((#S : ℝ) - 1) * ((#S : ℝ) - 2) / 2) *
                (-1 / ((#S : ℝ) * ((#S : ℝ) - 1))) = -(((#S : ℝ) - 2) / (2 * (#S : ℝ))) := by
              field_simp [hS_ne, hS_sub1_ne]
            linarith
          have hcombine :
              ((#S : ℝ) - 1) / (#S : ℝ) - ((#S : ℝ) - 2) / (2 * (#S : ℝ)) = 1 / 2 := by
            field_simp [hS_ne]
            ring
          have hsplit2 : ∑ e ∈ H.edgeFinset, g₂ e =
              ∑ e' ∈ H'.edgeFinset, g₂' e' + ∑ e' ∈ H'.edgeFinset, (g₂ (ι e') - g₂' e') +
                ∑ v ∈ S.erase w, g₂ (j v) := by
            rw [hSplit g₂, ← Finset.sum_add_distrib]
            have heq' : ∑ e' ∈ H'.edgeFinset, (g₂' e' + (g₂ (ι e') - g₂' e')) =
                ∑ e' ∈ H'.edgeFinset, g₂ (ι e') :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [heq']
          change (↑(m + 1) - 1 : ℝ) / 2 ≤ ∑ e ∈ H.edgeFinset, g₂ e
          push_cast
          linarith

private lemma connected_inv_edgeCliqueNum_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / ((G.edgeCliqueNum e : ℝ) - 1)) ∧
      (((Fintype.card V : ℝ) - 1) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ)) :=
  connected_inv_edgeCliqueNum_bounds_aux (Fintype.card V) G rfl hG hcard

/-- For a connected finite graph `G` with `2 ≤ |V|`,
`∑ e ∈ G.edgeFinset, 1 / (cl_G(e) - 1) ≥ |V| / 2`. -/
theorem thm_lowerbound_ce_connected_minor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / ((G.edgeCliqueNum e : ℝ) - 1) :=
  (connected_inv_edgeCliqueNum_bounds hG hcard).1

/-- For a connected finite graph `G`, `∑ e ∈ G.edgeFinset, 1 / cl_G(e) ≥ (|V| - 1) / 2`. -/
theorem thm_lowerbound_ce_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ((Fintype.card V : ℝ) - 1) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ) := by
  by_cases hcard : 2 ≤ Fintype.card V
  · exact (connected_inv_edgeCliqueNum_bounds hG hcard).2
  · have hpos : 0 < Fintype.card V :=
      have : Nonempty V := hG.nonempty
      Fintype.card_pos
    have h1 : Fintype.card V = 1 := by omega
    rw [h1]
    norm_num
    exact Finset.sum_nonneg fun e _ ↦ by positivity

private lemma component_two_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : G.HasNoIsolatedVertices) (c : G.ConnectedComponent) : 2 ≤ Nat.card c := by
  classical
  have : Fintype c := Fintype.ofFinite c
  obtain ⟨u, hu⟩ := c.nonempty_supp
  obtain ⟨w, huw⟩ := hnoiso u
  have hw : w ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huw
  have hne : (⟨u, hu⟩ : c) ≠ ⟨w, hw⟩ := fun h ↦ huw.ne (congrArg Subtype.val h)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨⟨u, hu⟩, ⟨w, hw⟩, hne⟩

private lemma sum_edgeFinset_eq_sum_edgeSet {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (g : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, g e = ∑ e : G.edgeSet, g e.1 :=
  Finset.sum_bij (fun e he ↦ (⟨e, G.mem_edgeFinset.mp he⟩ : G.edgeSet))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨e, he⟩ _ ↦ ⟨e, G.mem_edgeFinset.mpr he, rfl⟩) fun _ _ ↦ rfl

private lemma sum_edgeFinset_components {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet] (f : ℕ → ℝ) :
    ∑ e ∈ G.edgeFinset, f (G.edgeCliqueNum e) =
      ∑ c : G.ConnectedComponent,
        ∑ e' ∈ c.toSimpleGraph.edgeFinset, f (c.toSimpleGraph.edgeCliqueNum e') := by
  rw [sum_edgeFinset_eq_sum_edgeSet G (fun e ↦ f (G.edgeCliqueNum e))]
  have hR : ∀ c : G.ConnectedComponent,
      ∑ e' ∈ c.toSimpleGraph.edgeFinset, f (c.toSimpleGraph.edgeCliqueNum e') =
        ∑ e' : c.toSimpleGraph.edgeSet, f (c.toSimpleGraph.edgeCliqueNum e'.1) := fun c ↦
    sum_edgeFinset_eq_sum_edgeSet c.toSimpleGraph (fun e' ↦ f (c.toSimpleGraph.edgeCliqueNum e'))
  simp_rw [hR]
  rw [Fintype.sum_equiv G.edgeSetEquivSigmaConnectedComponent _
      (fun p ↦ f (p.1.toSimpleGraph.edgeCliqueNum p.2.1)) fun e ↦ ?_,
    Fintype.sum_sigma]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  let c := G.connectedComponentMk u
  have hu : u ∈ c.supp := rfl
  have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huv
  have heq_cl := (G.isCompClosed_supp c).edgeCliqueNum_induce (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
  have h2eq : (G.edgeSetEquivSigmaConnectedComponent ⟨s(u, v), he⟩).2.1 = s(⟨u, hu⟩, ⟨v, hv⟩) :=
    rfl
  change f (G.edgeCliqueNum s(u, v)) = f ((G.connectedComponentMk u).toSimpleGraph.edgeCliqueNum
    (G.edgeSetEquivSigmaConnectedComponent ⟨s(u, v), he⟩).2.1)
  rw [h2eq]
  exact congrArg f heq_cl.symm

/-- **Inverse-clique lower bound (shorter denominator)**: for any finite graph `G` with no isolated
vertices, `∑ e ∈ G.edgeFinset, 1 / (cl_G(e) - 1) ≥ |V| / 2`. -/
theorem thm_lowerbound_ce_minor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / ((G.edgeCliqueNum e : ℝ) - 1) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite _
  have hcard_sum : (Fintype.card V : ℝ) = ∑ c : G.ConnectedComponent, (Fintype.card c : ℝ) := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma,
      Nat.cast_sum]
  rw [sum_edgeFinset_components G fun k ↦ 1 / ((k : ℝ) - 1), hcard_sum, div_eq_mul_inv,
    Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc2 : 2 ≤ Fintype.card c := by
    simpa [Nat.card_eq_fintype_card] using component_two_le_card hnoiso c
  exact thm_lowerbound_ce_connected_minor c.connected_toSimpleGraph hc2

/-- **Inverse-clique lower bound**: for any finite graph `G`,
`∑ e ∈ G.edgeFinset, 1 / cl_G(e) ≥ (|V| - Nat.card G.ConnectedComponent) / 2`. -/
theorem thm_lowerbound_ce_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) - (Nat.card G.ConnectedComponent : ℝ)) / 2 ≤
      ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite _
  have hcard_sum : (Fintype.card V : ℝ) - (Nat.card G.ConnectedComponent : ℝ) =
      ∑ c : G.ConnectedComponent, ((Fintype.card c : ℝ) - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr G.verticesEquivSigmaConnectedComponent,
      Fintype.card_sigma, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [sum_edgeFinset_components G fun k ↦ 1 / (k : ℝ), hcard_sum, div_eq_mul_inv,
    Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  exact Finset.sum_le_sum fun c _ ↦
    thm_lowerbound_ce_connected c.connected_toSimpleGraph


/-- **Inverse-clique lower bounds** (`thm:lowerbound-c(e)`): for any finite graph `G` without
isolated vertices, both `|V| / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / (cl_G(e) - 1)` and
`(|V| - c(G)) / 2 ≤ ∑ e ∈ G.edgeFinset, 1 / cl_G(e)` hold. -/
theorem thm_lowerbound_ce {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : G.HasNoIsolatedVertices) :
    ((Fintype.card V : ℝ) / 2 ≤
        ∑ e ∈ G.edgeFinset, 1 / ((G.edgeCliqueNum e : ℝ) - 1)) ∧
      (((Fintype.card V : ℝ) - (Nat.card G.ConnectedComponent : ℝ)) / 2 ≤
        ∑ e ∈ G.edgeFinset, 1 / (G.edgeCliqueNum e : ℝ)) :=
  ⟨thm_lowerbound_ce_minor G hnoiso, thm_lowerbound_ce_components G⟩

end InverseCliqueBounds

end Papers.arxiv_2510_26410
