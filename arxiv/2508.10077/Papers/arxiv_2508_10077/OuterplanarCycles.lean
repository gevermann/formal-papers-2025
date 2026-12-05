module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.Defs
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outerplanar Hamiltonian Cycles, Non-Crossing Orderings, and Maximal Outerplanar Chordality

Formalizes Theorem 3.1 of `arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with
bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu) together with structural
non-crossing, connectivity, and chordality properties of outerplanar and maximal outerplanar
graphs, proved under standard Lean axioms.

## Main declarations

- **Non-crossing cycle structure and separation**:
  `hasNoncrossingEdges_mem_Ioo_of_walk`, `hasNoncrossingEdges_not_reachable_compl_pair`,
  `eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph`, `isNoncrossingInterval_cycleGraph_le`,
  `hasNoncrossingEdges_comap_orderEmb_spanningCoe_of_isCycle`,
  `hasNoncrossingEdges_comap_orderEmb_eq_cycleGraph_of_isCycle_isChordless`,
  `hasNoncrossingEdges_not_exists_mem_Ioo_and_outside_of_isChordless`.
- **Theorem 3.1 (unique Hamiltonian cycle in 2-connected outerplanar graphs)**:
  `IsHamiltonian.isVertexConnected_two`, `isHamiltonian_iff_isVertexConnected_two`,
  `existsUnique_spanning_cycleGraph_of_isOuterplanar_isVertexConnected`,
  `toSubgraph_eq_of_isHamiltonianCycle`.
- **General outerplanar non-crossing embeddings and maximal outerplanarity**:
  `IsOuterplanar.exists_hasNoncrossingEdges_equiv`,
  `IsMaximalOuterplanar.isVertexConnected_two`, `IsMaximalOuterplanar.isChordal`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Non-crossing cycle structure and separation -/

section NoncrossingCycles

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt hk

private lemma cycleGraph_induce_compl_adj_preconnected {k : ℕ} (hk : 3 ≤ k)
    {u v : Fin k} (huv : (cycleGraph k).Adj u v) :
    ((cycleGraph k).induce ({u, v}ᶜ : Set (Fin k))).Preconnected := by
  have : NeZero k := ⟨by omega⟩
  have h1k : (1 : Fin k).val = 1 := fin_val_one (by omega)
  wlog hv : v = u + 1 generalizing u v
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
    · exact absurd h hv
    · have heq : ({u, v}ᶜ : Set (Fin k)) = ({v, u}ᶜ : Set (Fin k)) := by
        ext x; simp [or_comm]
      rw [heq]
      exact this huv.symm h
  subst hv
  have hnot_mem : ∀ (d : ℕ) (hd : d < k - 2),
      u + ⟨2 + d, by omega⟩ ∉ ({u, u + 1} : Set (Fin k)) := by
    intro d hd hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1
    · have h0' : u + ⟨2 + d, by omega⟩ = u + 0 := h0.trans (add_zero u).symm
      have h0'' := congrArg Fin.val (add_left_cancel h0')
      rw [Fin.val_zero] at h0''
      dsimp at h0''
      omega
    · have h1' := congrArg Fin.val (add_left_cancel h1)
      rw [h1k] at h1'
      dsimp at h1'
      omega
  let base : ↑({u, u + 1}ᶜ : Set (Fin k)) := ⟨u + ⟨2, by omega⟩, hnot_mem 0 (by omega)⟩
  have hreach_base : ∀ d (hd : d < k - 2),
      ((cycleGraph k).induce ({u, u + 1}ᶜ : Set (Fin k))).Reachable base
        ⟨u + ⟨2 + d, by omega⟩, hnot_mem d hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact Reachable.refl base
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (Adj.reachable ?_)
      change (cycleGraph k).Adj (u + ⟨2 + d, by omega⟩) (u + ⟨2 + (d + 1), by omega⟩)
      have hsucc : u + ⟨2 + (d + 1), by omega⟩ = (u + ⟨2 + d, by omega⟩) + 1 := by
        rw [add_assoc]
        congr 1
        apply Fin.ext
        rw [Fin.val_add, h1k]
        dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsucc]
      exact TauCeti.cycleGraph_adj_add_one hk _
  intro a b
  have hsub_reach : ∀ x : ↑({u, u + 1}ᶜ : Set (Fin k)),
      ((cycleGraph k).induce ({u, u + 1}ᶜ : Set (Fin k))).Reachable base x := by
    intro x
    have hx := x.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hne0 : (x.1 - u).val ≠ 0 := by
      intro h0
      apply hx.1
      rw [← sub_eq_zero]
      exact Fin.ext h0
    have hne1 : (x.1 - u).val ≠ 1 := by
      intro h1
      apply hx.2
      rw [← sub_eq_iff_eq_add']
      exact Fin.ext (h1.trans h1k.symm)
    have hge2 : 2 ≤ (x.1 - u).val := by omega
    have hlt : (x.1 - u).val < k := (x.1 - u).isLt
    have hx_eq : x = ⟨u + ⟨2 + ((x.1 - u).val - 2), by omega⟩, hnot_mem _ (by omega)⟩ := by
      apply Subtype.ext
      apply Fin.ext
      change x.1.val = (u.val + (2 + ((x.1 - u).val - 2))) % k
      have : 2 + ((x.1 - u).val - 2) = (x.1 - u).val := by omega
      rw [this]
      by_cases hux : u.val ≤ x.1.val
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hux)]
        rw [show u.val + (x.1.val - u.val) = x.1.val by omega, Nat.mod_eq_of_lt x.1.isLt]
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
        have := u.isLt
        rw [show u.val + (k + x.1.val - u.val) = x.1.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.1.isLt]
    rw [hx_eq]
    exact hreach_base ((x.1 - u).val - 2) (by omega)
  exact (hsub_reach a).symm.trans (hsub_reach b)

/-- Along any walk in a non-crossing graph on `Fin m` avoiding both endpoints of an edge `p ~ q`
(`p < q`), membership in the open interval `(p, q)` is invariant. -/
theorem hasNoncrossingEdges_mem_Ioo_of_walk {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {p q : Fin m} (hpq : p < q) (hadj : H.Adj p q)
    {x y : Fin m} (W : H.Walk x y) (hp : p ∉ W.support) (hq : q ∉ W.support) :
    (p < x ∧ x < q) ↔ (p < y ∧ y < q) := by
  induction W with
  | nil => rfl
  | @cons a b c hab p' ih =>
    have ha_ne_p : a ≠ p := fun h ↦ hp (h ▸ Walk.start_mem_support _)
    have ha_ne_q : a ≠ q := fun h ↦ hq (h ▸ Walk.start_mem_support _)
    have hb_ne_p : b ≠ p := fun h ↦
      hp (Walk.support_cons hab p' ▸ List.mem_cons_of_mem a (h ▸ p'.start_mem_support))
    have hb_ne_q : b ≠ q := fun h ↦
      hq (Walk.support_cons hab p' ▸ List.mem_cons_of_mem a (h ▸ p'.start_mem_support))
    have hp' : p ∉ p'.support := fun h ↦ hp (Walk.support_cons hab p' ▸ List.mem_cons_of_mem a h)
    have hq' : q ∉ p'.support := fun h ↦ hq (Walk.support_cons hab p' ▸ List.mem_cons_of_mem a h)
    have step : (p < a ∧ a < q) ↔ (p < b ∧ b < q) := by
      refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
      · rcases lt_trichotomy b p with hbp | rfl | hpb
        · exact False.elim (hH.not_adj_of_chord hadj (Or.inl hbp) ha hab.symm)
        · exact False.elim (hb_ne_p rfl)
        · rcases lt_trichotomy b q with hbq | rfl | hqb
          · exact ⟨hpb, hbq⟩
          · exact False.elim (hb_ne_q rfl)
          · exact False.elim (hH.not_adj_of_chord hadj (Or.inr hqb) ha hab.symm)
      · rcases lt_trichotomy a p with hap | rfl | hpa
        · exact False.elim (hH.not_adj_of_chord hadj (Or.inl hap) hb hab)
        · exact False.elim (ha_ne_p rfl)
        · rcases lt_trichotomy a q with haq | rfl | hqa
          · exact ⟨hpa, haq⟩
          · exact False.elim (ha_ne_q rfl)
          · exact False.elim (hH.not_adj_of_chord hadj (Or.inr hqa) hb hab)
    exact step.trans (ih hp' hq')

/-- Deleting both endpoints of an edge `p ~ q` (`p < q`) in a non-crossing graph on `Fin m`
disconnects `(p, q)` from the complement `[p, q]ᶜ`. -/
theorem hasNoncrossingEdges_not_reachable_compl_pair {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {p q x y : Fin m} (hpq : p < q) (hadj : H.Adj p q)
    (hx : x < p ∨ q < x) (hy : p < y ∧ y < q) :
    ¬ (H.induce ({p, q}ᶜ : Set (Fin m))).Reachable
      ⟨x, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
             exact ⟨Or.elim hx (fun h ↦ h.ne) (fun h ↦ (hpq.trans h).ne'),
                    Or.elim hx (fun h ↦ (h.trans hpq).ne) (fun h ↦ h.ne')⟩⟩
      ⟨y, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
             exact ⟨hy.1.ne', hy.2.ne⟩⟩ := by
  rintro ⟨W⟩
  let W' := W.map (Embedding.induce ({p, q}ᶜ : Set (Fin m))).toHom
  have hpW : p ∉ W'.support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩
    have hz' := z.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
    exact hz'.1 hz
  have hqW : q ∉ W'.support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩
    have hz' := z.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
    exact hz'.2 hz
  have hx' : p < x ∧ x < q :=
    (hasNoncrossingEdges_mem_Ioo_of_walk hH hpq hadj W' hpW hqW).mpr hy
  rcases hx with h | h
  · exact absurd (h.trans hx'.1) (lt_irrefl x)
  · exact absurd (hx'.2.trans h) (lt_irrefl x)

/-- Any graph on `Fin k` that has non-crossing edges and is isomorphic to `cycleGraph k` is
equal to `cycleGraph k`. -/
theorem eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph {k : ℕ}
    {K : SimpleGraph (Fin k)} (hNC : K.HasNoncrossingEdges)
    (hiso : Nonempty (K ≃g cycleGraph k)) : K = cycleGraph k := by
  obtain ⟨e⟩ := hiso
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · ext u; exact u.elim0
    · ext u v; simp [Subsingleton.elim u v]
    · rw [cycleGraph_two_eq_top]
      ext u v
      simp only [top_adj, ne_eq]
      refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      have htop : (⊤ : SimpleGraph (Fin 2)).Adj (e u) (e v) :=
        (top_adj (e u) (e v)).mpr (e.injective.ne hne)
      rw [← cycleGraph_two_eq_top] at htop
      exact e.map_rel_iff.mp htop
  · have hch : K.IsChordlessInterval := by
      intro p q hpq hnot hadj
      have hp_lt_q : p < q := Fin.lt_def.mpr (by omega)
      let y : Fin k := ⟨p.val + 1, by omega⟩
      have hy : p < y ∧ y < q :=
        ⟨Fin.lt_def.mpr (by simp [y]), Fin.lt_def.mpr (by simp [y]; omega)⟩
      have hx_ex : ∃ x : Fin k, x < p ∨ q < x := by
        by_cases hp0 : 0 < p.val
        · exact ⟨⟨0, by omega⟩, Or.inl (Fin.lt_def.mpr hp0)⟩
        · have hqk : q.val + 1 < k := by omega
          exact ⟨⟨q.val + 1, hqk⟩, Or.inr (Fin.lt_def.mpr (by dsimp; omega))⟩
      obtain ⟨x, hx⟩ := hx_ex
      have he_adj : (cycleGraph k).Adj (e p) (e q) := e.map_rel_iff.mpr hadj
      have hpre := cycleGraph_induce_compl_adj_preconnected hk3 he_adj
      have hx_mem : e x ∈ ({e p, e q}ᶜ : Set (Fin k)) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases hx with h' | h'
          · exact h'.ne (e.injective h)
          · exact (hp_lt_q.trans h').ne' (e.injective h)
        · rcases hx with h' | h'
          · exact (h'.trans hp_lt_q).ne (e.injective h)
          · exact h'.ne' (e.injective h)
      have hy_mem : e y ∈ ({e p, e q}ᶜ : Set (Fin k)) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hy.1.ne' (e.injective h), fun h ↦ hy.2.ne (e.injective h)⟩
      obtain ⟨W⟩ := hpre ⟨e x, hx_mem⟩ ⟨e y, hy_mem⟩
      let f : ((cycleGraph k).induce ({e p, e q}ᶜ : Set (Fin k))) →g
          (K.induce ({p, q}ᶜ : Set (Fin k))) :=
        { toFun := fun z ↦ ⟨e.symm z.1, by
            have hz := z.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              at hz ⊢
            exact ⟨fun h ↦ hz.1 ((e.apply_symm_apply z.1).symm.trans (congrArg e h)),
                   fun h ↦ hz.2 ((e.apply_symm_apply z.1).symm.trans (congrArg e h))⟩⟩
          map_rel' := fun {a b} hab ↦ e.symm.map_rel_iff.mpr hab }
      let x' : ↑({p, q}ᶜ : Set (Fin k)) :=
        ⟨x, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
               rcases hx with h | h
               · exact ⟨h.ne, (h.trans hp_lt_q).ne⟩
               · exact ⟨(hp_lt_q.trans h).ne', h.ne'⟩⟩
      let y' : ↑({p, q}ᶜ : Set (Fin k)) :=
        ⟨y, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
               exact ⟨hy.1.ne', hy.2.ne⟩⟩
      have hreach_K : (K.induce ({p, q}ᶜ : Set (Fin k))).Reachable x' y' := by
        have hx_eq : f ⟨e x, hx_mem⟩ = x' := Subtype.ext (e.symm_apply_apply x)
        have hy_eq : f ⟨e y, hy_mem⟩ = y' := Subtype.ext (e.symm_apply_apply y)
        rw [← hx_eq, ← hy_eq]
        exact ⟨W.map f⟩
      exact hasNoncrossingEdges_not_reachable_compl_pair hNC hp_lt_q hadj hx hy hreach_K
    have hle : K ≤ cycleGraph k := by
      have : NeZero k := ⟨by omega⟩
      have sym : ∀ u v : Fin k, u < v → K.Adj u v → (cycleGraph k).Adj u v := by
        intro u v huv hadj
        rw [Fin.lt_def] at huv
        by_cases h1 : v.val = u.val + 1
        · have heq : v = u + 1 := Fin.ext <| by
            rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
            exact h1
          rw [heq]
          exact TauCeti.cycleGraph_adj_add_one hk3 u
        · by_cases h0k : u.val = 0 ∧ v.val + 1 = k
          · have hu : u = 0 := Fin.ext (by rw [h0k.1, Fin.val_zero])
            have hv1 : u = v + 1 := Fin.ext <| by
              rw [hu, Fin.val_zero, Fin.val_add, fin_val_one (by omega),
                show v.val + 1 = k from h0k.2, Nat.mod_self]
            rw [hv1]
            exact (TauCeti.cycleGraph_adj_add_one hk3 v).symm
          · exact False.elim (hch u v (by omega) h0k hadj)
      intro u v hadj
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact sym u v huv hadj
      · exact False.elim (K.loopless.irrefl u hadj)
      · exact (sym v u hvu hadj.symm).symm
    classical
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hdegK : ∀ u : Fin (m + 3), K.degree u = 2 := fun u ↦ by
      rw [← e.degree_eq u, cycleGraph_degree_three_le]
    have hnf : ∀ u : Fin (m + 3), K.neighborFinset u = (cycleGraph (m + 3)).neighborFinset u :=
      fun u ↦ Finset.eq_of_subset_of_card_le
        (fun v hv ↦ by
          rw [mem_neighborFinset] at hv ⊢
          exact hle hv)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree,
                SimpleGraph.card_neighborFinset_eq_degree, hdegK, cycleGraph_degree_three_le])
    ext u v
    rw [← mem_neighborFinset, hnf u, mem_neighborFinset]

/-- Every non-crossing interval graph on `Fin m` (`3 ≤ m`) containing the closing edge
`0 ~ m - 1` contains `cycleGraph m` as a spanning subgraph. -/
theorem isNoncrossingInterval_cycleGraph_le {m : ℕ} {H : SimpleGraph (Fin m)}
    (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) : cycleGraph m ≤ H := by
  have : NeZero m := ⟨by omega⟩
  have h1m : (1 : Fin m).val = 1 := fin_val_one (by omega)
  have hadj_succ : ∀ u : Fin m, H.Adj u (u + 1) := fun u ↦ by
    by_cases hu : u.val + 1 < m
    · have heq : u + 1 = ⟨u.val + 1, hu⟩ := Fin.ext <| by
        rw [Fin.val_add, h1m, Nat.mod_eq_of_lt hu]
      rw [heq]
      exact hNI.adj_succ u hu
    · have := u.isLt
      have hu_last : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hu1 : u + 1 = ⟨0, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, h1m, show u.val + 1 = m by omega, Nat.mod_self]
      rw [hu1]
      exact (congrArg (fun x ↦ H.Adj x ⟨0, by omega⟩) hu_last).mpr hclose.symm
  intro u v huv
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact hadj_succ u
  · exact (hadj_succ v).symm

/-- For any cycle `c` in `G` of length `k`, `c.toSubgraph.coe` is isomorphic to `cycleGraph k`. -/
private noncomputable def cycleToSubgraphCoeIsoCycleGraph {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.toSubgraph.coe ≃g cycleGraph c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have h1c : (1 : Fin c.length).val = 1 := fin_val_one (by omega)
  let f : Fin c.length → c.toSubgraph.verts :=
    fun i ↦ ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    hc.getVert_injOn' (by simp; omega) (by simp; omega) (congrArg Subtype.val hij)
  have hf_surj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    obtain ⟨n, hgn, hn⟩ := Walk.mem_support_iff_exists_getVert.mp (c.mem_verts_toSubgraph.mp hz)
    by_cases hne : n = c.length
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      change c.getVert 0 = z
      rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hne, hgn]
    · exact ⟨⟨n, lt_of_le_of_ne hn hne⟩, Subtype.ext hgn⟩
  let eqv : Fin c.length ≃ c.toSubgraph.verts := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hadj_succ : ∀ a b : Fin c.length, (b - a).val = 1 →
      c.toSubgraph.Adj (c.getVert a.val) (c.getVert b.val) := by
    intro a b hab
    rcases Nat.lt_or_ge b.val a.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
      rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
      simpa [show c.length - 1 + 1 = c.length by omega] using
        c.toSubgraph_adj_getVert (by omega : c.length - 1 < c.length)
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
      rw [show b.val = a.val + 1 by omega]
      exact c.toSubgraph_adj_getVert a.isLt
  refine
    { toEquiv := eqv.symm
      map_rel_iff' := fun {x y} ↦ ?_ }
  rw [← eqv.apply_symm_apply x, ← eqv.apply_symm_apply y, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  set i := eqv.symm x
  set j := eqv.symm y
  change (cycleGraph c.length).Adj i j ↔ c.toSubgraph.coe.Adj (f i) (f j)
  refine ⟨fun hcg ↦ ?_, fun hadj ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with h | h
    · rw [h]
      exact hadj_succ i (i + 1) (by rw [add_sub_cancel_left]; exact h1c)
    · rw [h]
      exact (hadj_succ j (j + 1) (by rw [add_sub_cancel_left]; exact h1c)).symm
  · change c.toSubgraph.Adj (c.getVert i.val) (c.getVert j.val) at hadj
    obtain ⟨m, hm, heq⟩ := c.mk_mem_edges_iff_exists.mp (c.adj_toSubgraph_iff_mem_edges.mp hadj)
    have step : ∀ {a b : Fin c.length}, c.getVert m = c.getVert a.val →
        c.getVert (m + 1) = c.getVert b.val → (b - a).val = 1 := by
      intro a b ha hb
      have hma : m = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hma] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
        omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
        omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ Or.inr (step hi hj))
      (fun ⟨hj, hi⟩ ↦ Or.inl (step hj hi)))

/-- For any cycle `c`, the cardinality of `c.support.toFinset` equals `c.length`. -/
theorem isCycle_card_toFinset_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.support.toFinset.card = c.length := by
  have hdrop : c.support.toFinset = c.support.dropLast.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    conv_lhs =>
      rw [← Walk.support_dropLast_concat hc.not_nil, Walk.support_dropLast hc.not_nil,
        List.mem_append, List.mem_singleton]
    refine ⟨fun h ↦ h.elim id fun hzu ↦ ?_, fun h ↦ Or.inl h⟩
    have h0 : 0 < c.support.dropLast.length := by
      rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
      exact Nat.lt_of_lt_of_le (by omega) hc.three_le_length
    have hmem := List.getElem_mem h0
    have heq : c.support.dropLast[0]'h0 = u := by
      rw [List.getElem_dropLast h0, ← Walk.getVert_eq_support_getElem _ (Nat.zero_le _),
        Walk.getVert_zero]
    rw [hzu.trans heq.symm]
    exact hmem
  rw [hdrop, List.toFinset_card_of_nodup hc.nodup_dropLast_support,
    List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]

/-- Pulling back the subgraph of any cycle `c` in a non-crossing graph `H` along the sorted
order embedding of its vertex set yields `cycleGraph c.length`. -/
theorem hasNoncrossingEdges_comap_orderEmb_spanningCoe_of_isCycle {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.HasNoncrossingEdges) {u : Fin m} {c : H.Walk u u}
    (hc : c.IsCycle) [DecidableEq (Fin m)] (hcard : c.support.toFinset.card = c.length) :
    (c.toSubgraph.spanningCoe).comap
      (c.support.toFinset.orderEmbOfFin hcard).toEmbedding = cycleGraph c.length := by
  classical
  let a := c.support.toFinset.orderEmbOfFin hcard
  let K : SimpleGraph (Fin c.length) := c.toSubgraph.spanningCoe.comap a.toEmbedding
  have hK_le : K ≤ H.comap a.toEmbedding := fun _ _ h ↦ c.toSubgraph.adj_sub h
  have hNC : K.HasNoncrossingEdges := (hH.comap_orderEmb a).mono hK_le
  let eqv : Fin c.length ≃ c.toSubgraph.verts :=
    (c.support.toFinset.orderIsoOfFin hcard).toEquiv.trans
      (Equiv.subtypeEquivRight fun x ↦ by rw [Walk.mem_verts_toSubgraph, List.mem_toFinset])
  let eqvK : K ≃g c.toSubgraph.coe :=
    { toEquiv := eqv
      map_rel_iff' := fun {i j} ↦ by
        change c.toSubgraph.Adj (eqv i).1 (eqv j).1 ↔ c.toSubgraph.Adj (a i) (a j)
        rw [show (eqv i).1 = a i from Finset.coe_orderIsoOfFin_apply _ hcard i,
            show (eqv j).1 = a j from Finset.coe_orderIsoOfFin_apply _ hcard j] }
  exact eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph hNC
    ⟨eqvK.trans (cycleToSubgraphCoeIsoCycleGraph hc)⟩

/-- Pulling back a non-crossing graph `H` along the sorted order embedding of any chordless cycle
`c` yields `cycleGraph c.length`. -/
theorem hasNoncrossingEdges_comap_orderEmb_eq_cycleGraph_of_isCycle_isChordless {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.HasNoncrossingEdges) {u : Fin m} {c : H.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) [DecidableEq (Fin m)]
    (hcard : c.support.toFinset.card = c.length) :
    H.comap (c.support.toFinset.orderEmbOfFin hcard).toEmbedding = cycleGraph c.length := by
  let a := c.support.toFinset.orderEmbOfFin hcard
  have hsub := hasNoncrossingEdges_comap_orderEmb_spanningCoe_of_isCycle hH hc hcard
  have hind : c.toSubgraph.IsInduced := Walk.isInduced_toSubgraph.mpr hcl
  have heq : H.comap a.toEmbedding = c.toSubgraph.spanningCoe.comap a.toEmbedding := by
    ext i j
    refine ⟨fun hij ↦ ?_, fun hij ↦ c.toSubgraph.adj_sub hij⟩
    have hi : a i ∈ c.toSubgraph.verts := by
      rw [Walk.mem_verts_toSubgraph, ← List.mem_toFinset]
      exact Finset.orderEmbOfFin_mem _ hcard i
    have hj : a j ∈ c.toSubgraph.verts := by
      rw [Walk.mem_verts_toSubgraph, ← List.mem_toFinset]
      exact Finset.orderEmbOfFin_mem _ hcard j
    exact hind hi hj hij
  rw [heq, hsub]

/-- In a non-crossing graph `H`, no edge crosses the chord `(a 0, a 2)` of an induced cycle
ordered by `a : Fin k ↪o Fin m` (`4 ≤ k`). -/
theorem hasNoncrossingEdges_not_adj_crossing_cycle_chord {m k : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) (hk : 4 ≤ k) (a : Fin k ↪o Fin m)
    (hcyc : H.comap a.toEmbedding = cycleGraph k) {u v : Fin m}
    (hu0 : a ⟨0, by omega⟩ < u) (hu2 : u < a ⟨2, by omega⟩)
    (hv : v < a ⟨0, by omega⟩ ∨ a ⟨2, by omega⟩ < v) : ¬ H.Adj u v := by
  intro huv
  have : NeZero k := ⟨by omega⟩
  have hadj_cyc : ∀ i : Fin k, H.Adj (a i) (a (i + 1)) := fun i ↦ by
    change (H.comap a.toEmbedding).Adj i (i + 1)
    rw [hcyc]
    exact TauCeti.cycleGraph_adj_add_one (by omega) i
  have h0_last : H.Adj (a ⟨0, by omega⟩) (a ⟨k - 1, by omega⟩) := by
    change (H.comap a.toEmbedding).Adj ⟨0, by omega⟩ ⟨k - 1, by omega⟩
    rw [hcyc]
    have hwrap : (⟨0, by omega⟩ : Fin k) = (⟨k - 1, by omega⟩ : Fin k) + 1 := Fin.ext <| by
      rw [Fin.val_add, fin_val_one (by omega), show k - 1 + 1 = k by omega, Nat.mod_self]
    rw [hwrap]
    exact (TauCeti.cycleGraph_adj_add_one (by omega) _).symm
  by_cases hv_range : ∃ j : Fin k, a j = v
  · obtain ⟨j, rfl⟩ := hv_range
    have hj3 : 3 ≤ j.val := by
      rcases hv with hlt | hgt
      · exact absurd hlt (not_lt.mpr (a.monotone (Fin.zero_le j)))
      · have hj2 : (⟨2, by omega⟩ : Fin k) < j := a.lt_iff_lt.mp hgt
        rw [Fin.lt_def] at hj2
        dsimp at hj2
        omega
    rcases lt_trichotomy u (a ⟨1, by omega⟩) with hu1 | hu1 | hu1
    · have h01 : (⟨0, by omega⟩ : Fin k) + 1 = ⟨1, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, fin_val_one (by omega)]
        dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
      have hadj01 : H.Adj (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) := by
        rw [← h01]; exact hadj_cyc ⟨0, by omega⟩
      exact hH.not_adj_of_lt hu0 hu1 (a.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
        hadj01 huv
    · rw [hu1] at huv
      have h1j : (cycleGraph k).Adj ⟨1, by omega⟩ j := by
        rw [← hcyc]
        exact huv
      rw [cycleGraph_adj'] at h1j
      have hj_gt1 : (⟨1, by omega⟩ : Fin k) < j := Fin.lt_def.mpr (by dsimp; omega)
      have hsub1 : (j - ⟨1, by omega⟩).val = j.val - 1 :=
        Fin.sub_val_of_le (Fin.le_def.mpr hj_gt1.le)
      have hsub2 : (⟨1, by omega⟩ - j).val = k + 1 - j.val :=
        Fin.coe_sub_iff_lt.mpr hj_gt1
      rw [hsub1, hsub2] at h1j
      omega
    · have h12 : (⟨1, by omega⟩ : Fin k) + 1 = ⟨2, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, fin_val_one (by omega)]
        dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
      have hadj12 : H.Adj (a ⟨1, by omega⟩) (a ⟨2, by omega⟩) := by
        rw [← h12]; exact hadj_cyc ⟨1, by omega⟩
      exact hH.not_adj_of_lt hu1 hu2 (a.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
        hadj12 huv
  · rcases hv with hv0 | hv2
    · exact hH.not_adj_of_lt hv0 hu0
        (hu2.trans (a.strictMono (Fin.lt_def.mpr (by dsimp; omega)))) huv.symm h0_last
    · by_cases hvk : a ⟨k - 1, by omega⟩ < v
      · exact hH.not_adj_of_lt hu0 (hu2.trans (a.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
          hvk h0_last huv
      · have hvk_le : v ≤ a ⟨k - 1, by omega⟩ := not_lt.mp hvk
        have hv_ne : v ≠ a ⟨k - 1, by omega⟩ :=
          fun h ↦ hv_range ⟨⟨k - 1, by omega⟩, h.symm⟩
        have hvk_lt : v < a ⟨k - 1, by omega⟩ := lt_of_le_of_ne hvk_le hv_ne
        let S : Finset (Fin k) := Finset.univ.filter fun i ↦ a i < v
        have h2S : (⟨2, by omega⟩ : Fin k) ∈ S := by simp [S, hv2]
        let i : Fin k := S.max' ⟨_, h2S⟩
        have hi_mem : i ∈ S := S.max'_mem ⟨_, h2S⟩
        have hi2 : 2 ≤ i.val := Fin.le_def.mp (S.le_max' _ h2S)
        have hai_lt : a i < v := (Finset.mem_filter.mp hi_mem).2
        have hik : i.val + 1 < k := by
          by_contra hge
          have := i.isLt
          have hilast : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hilast] at hai_lt
          exact lt_asymm hai_lt hvk_lt
        let i1 : Fin k := ⟨i.val + 1, hik⟩
        have hi1_nmem : i1 ∉ S := fun h ↦ by
          have hle := Fin.le_def.mp (S.le_max' i1 h)
          dsimp [i1] at hle
          omega
        have hv_le_ai1 : v ≤ a i1 := by
          simpa [S, not_lt] using hi1_nmem
        have hv_ne_ai1 : v ≠ a i1 := fun h ↦ hv_range ⟨i1, h.symm⟩
        have hv_lt_ai1 : v < a i1 := lt_of_le_of_ne hv_le_ai1 hv_ne_ai1
        have hu_lt_ai : u < a i := by
          rcases eq_or_lt_of_le (show (⟨2, by omega⟩ : Fin k) ≤ i from Fin.le_def.mpr hi2)
              with h | h
          · exact h ▸ hu2
          · exact hu2.trans (a.strictMono h)
        have hi1_eq : i + 1 = i1 := Fin.ext <| by
          rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hik]
        exact hH.not_adj_of_lt hu_lt_ai hai_lt hv_lt_ai1 huv (hi1_eq ▸ hadj_cyc i)

/-- Adding an edge `s(p, q)` (`p < q`) that crosses no edge of `H` preserves `HasNoncrossingEdges`.
-/
theorem hasNoncrossingEdges_sup_edge_of_not_adj_crossing {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {p q : Fin m} (hpq : p < q)
    (hno : ∀ u v : Fin m, p < u → u < q → (v < p ∨ q < v) → ¬ H.Adj u v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hik hjl
  rcases hik with hik | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · rcases hjl with hjl | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hH.not_adj_of_lt hij hjk hkl hik hjl
    · exact hno k i hjk hkl (Or.inl hij) hik.symm
    · exact absurd hpq (not_lt.mpr (hjk.trans hkl).le)
  · rcases hjl with hjl | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · exact hno j l hij hjk (Or.inr hkl) hjl
    · exact absurd h1 hij.ne'
    · exact absurd h1 hjk.ne
  · exact absurd hpq (not_lt.mpr (hij.trans hjk).le)

/-- In a non-crossing graph `H`, any chordless cycle avoids separating across an edge `p ~ q`:
it cannot contain both a vertex strictly in `(p, q)` and a vertex strictly outside `[p, q]`. -/
theorem hasNoncrossingEdges_not_exists_mem_Ioo_and_outside_of_isChordless {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.HasNoncrossingEdges) {p q : Fin m}
    (hpq : p < q) (hadj : H.Adj p q) {u : Fin m} {c : H.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless)
    {x y : Fin m} (hx : x ∈ c.support) (hy : y ∈ c.support)
    (hx_out : x < p ∨ q < x) (hy_in : p < y ∧ y < q) : False := by
  classical
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  have hcl' : (c.rotate x hx).IsChordless := by
    rw [← Walk.isInduced_toSubgraph, Walk.toSubgraph_rotate, Walk.isInduced_toSubgraph]
    exact hcl
  have hy' : y ∈ (c.rotate x hx).support := by
    rw [← Walk.mem_verts_toSubgraph, c.toSubgraph_rotate hx, Walk.mem_verts_toSubgraph]
    exact hy
  have hxy : x ≠ y := by
    rintro rfl
    rcases hx_out with h | h
    · exact lt_asymm h hy_in.1
    · exact lt_asymm h hy_in.2
  set r := c.rotate x hx
  have ⟨P, Q, hPr, hQr, hPQ_disj⟩ :
      ∃ (P : H.Walk x y) (Q : H.Walk y x),
        (∀ z ∈ P.support, z ∈ r.support) ∧
        (∀ z ∈ Q.support, z ∈ r.support) ∧
        (∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y) := by
    cases hr : r with
    | nil => exact (hc'.not_nil (hr ▸ Walk.Nil.nil)).elim
    | @cons _ w _ hxw rest =>
      have hrest : rest.IsPath := ((Walk.cons_isCycle_iff rest hxw).mp (hr ▸ hc')).1
      have hy_rest : y ∈ rest.support := by
        rw [hr, Walk.support_cons, List.mem_cons] at hy'
        exact hy'.resolve_left hxy.symm
      obtain ⟨P₀, Q, -, -, hPQ⟩ := hrest.mem_support_iff_exists_append.mp hy_rest
      refine ⟨Walk.cons hxw P₀, Q, ?_, ?_, ?_⟩
      · intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · refine Or.inr ?_
          rw [hPQ, Walk.mem_support_append_iff]
          exact Or.inl hz
      · intro z hz
        rw [Walk.support_cons, List.mem_cons]
        refine Or.inr ?_
        rw [hPQ, Walk.mem_support_append_iff]
        exact Or.inr hz
      · intro z hzP hzQ
        rw [Walk.support_cons, List.mem_cons] at hzP
        rcases hzP with rfl | hzP₀
        · exact Or.inl rfl
        · right
          by_contra hzy
          exact (hPQ ▸ hrest).ne_of_mem_support_of_append hzy hzP₀ hzQ rfl
  have hnot_reach := hasNoncrossingEdges_not_reachable_compl_pair hH hpq hadj hx_out hy_in
  have walk_hits : ∀ {a b : Fin m} (W : H.Walk a b),
      (a = x ∧ b = y ∨ a = y ∧ b = x) → p ∈ W.support ∨ q ∈ W.support := by
    intro a b W hab
    by_contra hnone
    push Not at hnone
    let W' := W.induce ({p, q}ᶜ : Set (Fin m)) fun z hz hmem ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact hnone.1 hz
      · exact hnone.2 hz
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_reach ⟨W'⟩
    · exact hnot_reach ⟨W'.reverse⟩
  have hx_ne_p : x ≠ p := Or.elim hx_out (fun h ↦ h.ne) (fun h ↦ (hpq.trans h).ne')
  have hx_ne_q : x ≠ q := Or.elim hx_out (fun h ↦ (h.trans hpq).ne) (fun h ↦ h.ne')
  have hy_ne_p : y ≠ p := hy_in.1.ne'
  have hy_ne_q : y ≠ q := hy_in.2.ne
  have hp_supp : p ∈ r.support := by
    rcases walk_hits P (Or.inl ⟨rfl, rfl⟩) with hpP | hqP
    · exact hPr _ hpP
    · rcases walk_hits Q (Or.inr ⟨rfl, rfl⟩) with hpQ | hqQ
      · exact hQr _ hpQ
      · rcases hPQ_disj q hqP hqQ with h | h
        · exact False.elim (hx_ne_q h.symm)
        · exact False.elim (hy_ne_q h.symm)
  have hq_supp : q ∈ r.support := by
    rcases walk_hits P (Or.inl ⟨rfl, rfl⟩) with hpP | hqP
    · rcases walk_hits Q (Or.inr ⟨rfl, rfl⟩) with hpQ | hqQ
      · rcases hPQ_disj p hpP hpQ with h | h
        · exact False.elim (hx_ne_p h.symm)
        · exact False.elim (hy_ne_p h.symm)
      · exact hQr _ hqQ
    · exact hPr _ hqP
  have hcard : r.support.toFinset.card = r.length := isCycle_card_toFinset_support hc'
  let a := r.support.toFinset.orderEmbOfFin hcard
  have hcyc := hasNoncrossingEdges_comap_orderEmb_eq_cycleGraph_of_isCycle_isChordless
    hH hc' hcl' hcard
  have hmem_range : ∀ z ∈ r.support, ∃ i : Fin r.length, a i = z := fun z hz ↦ by
    let f : Fin r.length → r.support.toFinset :=
      fun i ↦ ⟨a i, Finset.orderEmbOfFin_mem _ hcard i⟩
    have hf_inj : Function.Injective f := fun i j hij ↦
      a.injective (congrArg Subtype.val hij)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    obtain ⟨i, hi⟩ := hf_bij.surjective ⟨z, List.mem_toFinset.mpr hz⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨ip, rfl⟩ := hmem_range p hp_supp
  obtain ⟨iq, rfl⟩ := hmem_range q hq_supp
  obtain ⟨ix, hix⟩ := hmem_range x r.start_mem_support
  obtain ⟨iy, hiy⟩ := hmem_range y hy'
  have hadj_pq : (cycleGraph r.length).Adj ip iq := by
    rw [← hcyc]
    exact hadj
  have hip_lt_iq : ip < iq := a.lt_iff_lt.mp hpq
  have h3 : 3 ≤ r.length := hc'.three_le_length
  have : NeZero r.length := ⟨by omega⟩
  rw [cycleGraph_adj'] at hadj_pq
  rcases hadj_pq with h | h
  · have hsub : (ip - iq).val = r.length + ip.val - iq.val := by
      rw [Fin.coe_sub_iff_lt.mpr hip_lt_iq]
    rw [hsub] at h
    have hip0 : ip.val = 0 := by omega
    have hiq_last : iq.val = r.length - 1 := by omega
    have hx_out' : a ix < a ip ∨ a iq < a ix := hix.symm ▸ hx_out
    rcases hx_out' with hlt | hgt
    · have := a.lt_iff_lt.mp hlt
      rw [Fin.lt_def, hip0] at this
      omega
    · have := a.lt_iff_lt.mp hgt
      rw [Fin.lt_def, hiq_last] at this
      have := ix.isLt
      omega
  · have hsub : (iq - ip).val = iq.val - ip.val := by
      rw [Fin.sub_val_of_le hip_lt_iq.le]
    rw [hsub] at h
    have hy_in' : a ip < a iy ∧ a iy < a iq := hiy.symm ▸ hy_in
    have hlt1 : ip < iy := a.lt_iff_lt.mp hy_in'.1
    have hlt2 : iy < iq := a.lt_iff_lt.mp hy_in'.2
    rw [Fin.lt_def] at hlt1 hlt2
    omega

end NoncrossingCycles

/-! ### Theorem 3.1: Hamiltonian cycle equivalence and uniqueness -/

section Theorem3_1

private lemma exists_noncrossingInterval_finCard {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) (hcard : 3 ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      (G.comap e.toEmbedding).IsNoncrossingInterval ∧
      (G.comap e.toEmbedding).Adj ⟨0, by omega⟩ ⟨Fintype.card V - 1, by omega⟩ := by
  obtain ⟨v₀⟩ := h2.nonempty
  obtain ⟨e₀, _, hNI₀, hclose₀⟩ := hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 v₀
  have hcard_eq : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  let e : Fin (Fintype.card V) ≃ V := (finCongr hcard_eq.symm).trans e₀
  let f : Fin (Fintype.card V) ↪o Fin (Nat.card V) :=
    OrderEmbedding.ofStrictMono (fun i ↦ finCongr hcard_eq.symm i) (fun i j hij ↦ by
      rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]
      exact Fin.lt_def.mp hij)
  refine ⟨e, ⟨by omega, hNI₀.hasNoncrossingEdges.comap_orderEmb f, fun i hi ↦ ?_⟩, ?_⟩
  · change G.Adj (e₀ (finCongr hcard_eq.symm i))
      (e₀ (finCongr hcard_eq.symm ⟨i.val + 1, hi⟩))
    have hlt : (finCongr hcard_eq.symm i).val + 1 < Nat.card V := by
      rw [finCongr_apply_coe]; omega
    have heq : finCongr hcard_eq.symm ⟨i.val + 1, hi⟩ =
        ⟨(finCongr hcard_eq.symm i).val + 1, hlt⟩ :=
      Fin.ext (by simp)
    rw [heq]
    exact hNI₀.adj_succ _ hlt
  · change G.Adj (e₀ (finCongr hcard_eq.symm ⟨0, by omega⟩))
      (e₀ (finCongr hcard_eq.symm ⟨Fintype.card V - 1, by omega⟩))
    have h0 : finCongr hcard_eq.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by simp)
    have hl : finCongr hcard_eq.symm ⟨Fintype.card V - 1, by omega⟩ =
        ⟨Nat.card V - 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [h0, hl]
    exact hclose₀

/-- Every Hamiltonian graph on at least `3` vertices is `2`-vertex-connected. -/
theorem IsHamiltonian.isVertexConnected_two {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hH : G.IsHamiltonian) :
    G.IsVertexConnected 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle v₀
  have h2_coe : c.toSubgraph.coe.IsVertexConnected 2 := hc.isCycle.isVertexConnected_two_toSubgraph
  have hspan : c.toSubgraph.IsSpanning := fun v ↦ c.mem_verts_toSubgraph.mpr (hc.mem_support v)
  have hiso : c.toSubgraph.spanningCoe ≃g c.toSubgraph.coe :=
    c.toSubgraph.spanningCoeEquivCoeOfSpanning hspan
  have h2_span : c.toSubgraph.spanningCoe.IsVertexConnected 2 :=
    (Iso.isVertexConnected_iff hiso).mp h2_coe
  exact h2_span.mono c.toSubgraph.spanningCoe_le

/-- **Theorem 3.1 (Hamiltonian characterization)**: a finite outerplanar graph on at least `3`
vertices is Hamiltonian if and only if it is `2`-vertex-connected. -/
theorem isHamiltonian_iff_isVertexConnected_two {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hO : G.IsOuterplanar) :
    G.IsHamiltonian ↔ G.IsVertexConnected 2 := by
  refine ⟨IsHamiltonian.isVertexConnected_two hcard, fun h2 ↦ ?_⟩
  obtain ⟨e, hNI, hclose⟩ := exists_noncrossingInterval_finCard hO h2 hcard
  have hle : cycleGraph (Fintype.card V) ≤ G.comap e.toEmbedding :=
    isNoncrossingInterval_cycleGraph_le hcard hNI hclose
  exact (isHamiltonian_iff_cycleGraph_isContained hcard).mpr
    ⟨⟨⟨e, fun {i j} hij ↦ hle hij⟩, e.injective⟩⟩

/-- **Theorem 3.1 (unique spanning cycle subgraph)**: every finite `2`-vertex-connected outerplanar
graph has a unique spanning subgraph isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem existsUnique_spanning_cycleGraph_of_isOuterplanar_isVertexConnected
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    ∃! C : SimpleGraph V, C ≤ G ∧ Nonempty (C ≃g cycleGraph (Fintype.card V)) := by
  have hcard : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨e, hNI, hclose⟩ := exists_noncrossingInterval_finCard hO h2 hcard
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.toEmbedding
  have hNC : H.HasNoncrossingEdges := hNI.hasNoncrossingEdges
  have hle : cycleGraph (Fintype.card V) ≤ H :=
    isNoncrossingInterval_cycleGraph_le hcard hNI hclose
  let C₀ : SimpleGraph V := (cycleGraph (Fintype.card V)).comap e.symm.toEmbedding
  have hC₀_le : C₀ ≤ G := fun u v huv ↦ by
    have hHuv := hle huv
    change G.Adj (e (e.symm u)) (e (e.symm v)) at hHuv
    simpa using hHuv
  have hC₀_iso : Nonempty (C₀ ≃g cycleGraph (Fintype.card V)) :=
    ⟨{ toEquiv := e.symm, map_rel_iff' := Iff.rfl }⟩
  refine ⟨C₀, ⟨hC₀_le, hC₀_iso⟩, fun C ⟨hCG, ⟨isoC⟩⟩ ↦ ?_⟩
  let K : SimpleGraph (Fin (Fintype.card V)) := C.comap e.toEmbedding
  have hK_le : K ≤ H := fun i j hij ↦ hCG hij
  have hK_NC : K.HasNoncrossingEdges := hNC.mono hK_le
  have hK_iso : K ≃g cycleGraph (Fintype.card V) :=
    { toEquiv := e.trans isoC.toEquiv
      map_rel_iff' := fun {i j} ↦ isoC.map_rel_iff }
  have hK_eq : K = cycleGraph (Fintype.card V) :=
    eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph hK_NC ⟨hK_iso⟩
  ext u v
  have hC_eq : C.Adj u v ↔ K.Adj (e.symm u) (e.symm v) := by
    simp [K]
  rw [hC_eq, hK_eq]
  rfl

private def cycleGraphIsoOfEq {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h
  exact Iso.refl

/-- **Theorem 3.1 (walk form)**: in a finite `2`-vertex-connected outerplanar graph, any two
Hamiltonian cycles trace the exact same subgraph. -/
theorem toSubgraph_eq_of_isHamiltonianCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2)
    {v₁ v₂ : V} {c₁ : G.Walk v₁ v₁} {c₂ : G.Walk v₂ v₂}
    (hc₁ : c₁.IsHamiltonianCycle) (hc₂ : c₂.IsHamiltonianCycle) :
    c₁.toSubgraph = c₂.toSubgraph := by
  have := hc₁.finite
  let _ := Fintype.ofFinite V
  obtain ⟨C, _, huniq⟩ := existsUnique_spanning_cycleGraph_of_isOuterplanar_isVertexConnected hO h2
  have span_prop : ∀ {v : V} {c : G.Walk v v}, c.IsHamiltonianCycle →
      c.toSubgraph.spanningCoe = C := fun {v} {c} hc ↦ by
    refine huniq c.toSubgraph.spanningCoe ⟨c.toSubgraph.spanningCoe_le, ?_⟩
    have hspan : c.toSubgraph.IsSpanning := fun x ↦ c.mem_verts_toSubgraph.mpr (hc.mem_support x)
    have hlen : c.length = Fintype.card V := hc.length_eq
    let hiso₁ := c.toSubgraph.spanningCoeEquivCoeOfSpanning hspan
    let hiso₂ := cycleToSubgraphCoeIsoCycleGraph hc.isCycle
    let hiso₃ : cycleGraph c.length ≃g cycleGraph (Fintype.card V) :=
      cycleGraphIsoOfEq hlen
    exact ⟨(hiso₁.trans hiso₂).trans hiso₃⟩
  have hspan_eq : c₁.toSubgraph.spanningCoe = c₂.toSubgraph.spanningCoe :=
    (span_prop hc₁).trans (span_prop hc₂).symm
  have hadj_eq : c₁.toSubgraph.Adj = c₂.toSubgraph.Adj := Subgraph.spanningCoe_inj.mp hspan_eq
  have hverts_eq : c₁.toSubgraph.verts = c₂.toSubgraph.verts := by
    ext x
    simp only [Walk.mem_verts_toSubgraph]
    exact ⟨fun _ ↦ hc₂.mem_support x, fun _ ↦ hc₁.mem_support x⟩
  exact Subgraph.ext hverts_eq hadj_eq

end Theorem3_1

/-! ### Non-crossing vertex orderings of general outerplanar graphs -/

section GeneralOuterplanar

private theorem exists_hasNoncrossingEdges_equiv_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsOuterplanar →
      ∃ e : Fin n ≃ V, (G.comap e.toEmbedding).HasNoncrossingEdges := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hO
    by_cases hn3 : n ≤ 3
    · refine ⟨(Fintype.equivFinOfCardEq hcard).symm, ?_⟩
      rintro ⟨i, j, k, l, hij, hjk, hkl, _, _⟩
      rw [Fin.lt_def] at hij hjk hkl
      have := l.isLt
      omega
    · have hn4 : 4 ≤ n := by omega
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases hconn : G.Connected
      · by_cases hcut : ∃ v : V, G.IsCutVertex v
        · obtain ⟨v, hv⟩ := hcut
          obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hno_cross, _⟩ := hv.exists_vertex_cut_union
          classical
          have hv₁ : v ∈ S₁ := ((Set.ext_iff.mp hint v).mpr rfl).1
          have hv₂ : v ∈ S₂ := ((Set.ext_iff.mp hint v).mpr rfl).2
          let m₁ : ℕ := Fintype.card S₁
          let m₂ : ℕ := Fintype.card S₂
          have hm₁_ge : 2 ≤ m₁ := by
            obtain ⟨x, hx⟩ := hne₁
            have hne_vx : (⟨v, hv₁⟩ : S₁) ≠ ⟨x, hx.1⟩ := fun h ↦ hx.2 (congrArg Subtype.val h).symm
            exact Fintype.one_lt_card_iff.mpr ⟨⟨v, hv₁⟩, ⟨x, hx.1⟩, hne_vx⟩
          have hm₂_ge : 2 ≤ m₂ := by
            obtain ⟨y, hy⟩ := hne₂
            have hne_vy : (⟨v, hv₂⟩ : S₂) ≠ ⟨y, hy.1⟩ := fun h ↦ hy.2 (congrArg Subtype.val h).symm
            exact Fintype.one_lt_card_iff.mpr ⟨⟨v, hv₂⟩, ⟨y, hy.1⟩, hne_vy⟩
          have hcard_sum : m₁ + m₂ = n + 1 := by
            have hm₁_eq : S₁.toFinset.card = m₁ := Set.toFinset_card S₁
            have hm₂_eq : S₂.toFinset.card = m₂ := Set.toFinset_card S₂
            have hU_eq : S₁.toFinset ∪ S₂.toFinset = Finset.univ := by
              ext x
              simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ]
              have h := Set.ext_iff.mp hcov x
              simp only [Set.mem_union, Set.mem_univ] at h
              exact h
            have hI_eq : S₁.toFinset ∩ S₂.toFinset = {v} := by
              ext x
              simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_singleton]
              have h := Set.ext_iff.mp hint x
              simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at h
              exact h
            have hU : (S₁.toFinset ∪ S₂.toFinset).card = n := by
              rw [hU_eq, Finset.card_univ, hcard]
            have hI : (S₁.toFinset ∩ S₂.toFinset).card = 1 := by
              rw [hI_eq, Finset.card_singleton]
            have h := Finset.card_union_add_card_inter S₁.toFinset S₂.toFinset
            omega
          have hm₁_lt : m₁ < n := by omega
          have hm₂_lt : m₂ < n := by omega
          obtain ⟨e₁', he₁'⟩ := ih m₁ hm₁_lt rfl (hO.induce S₁)
          obtain ⟨e₂', he₂'⟩ := ih m₂ hm₂_lt rfl (hO.induce S₂)
          let s₁ : Fin m₁ := e₁'.symm ⟨v, hv₁⟩
          let s₂ : Fin m₂ := e₂'.symm ⟨v, hv₂⟩
          let e₁ : Fin m₁ ≃ S₁ := (finCycle s₁).trans e₁'
          let e₂ : Fin m₂ ≃ S₂ := (finCycle s₂).trans e₂'
          have he₁_0 : e₁ ⟨0, by omega⟩ = ⟨v, hv₁⟩ := by
            change e₁' (finCycle s₁ ⟨0, by omega⟩) = ⟨v, hv₁⟩
            have h0 : finCycle s₁ ⟨0, by omega⟩ = s₁ := by
              have : NeZero m₁ := ⟨by omega⟩
              simp [finCycle]
            rw [h0]
            exact e₁'.apply_symm_apply _
          have he₂_0 : e₂ ⟨0, by omega⟩ = ⟨v, hv₂⟩ := by
            change e₂' (finCycle s₂ ⟨0, by omega⟩) = ⟨v, hv₂⟩
            have h0 : finCycle s₂ ⟨0, by omega⟩ = s₂ := by
              have : NeZero m₂ := ⟨by omega⟩
              simp [finCycle]
            rw [h0]
            exact e₂'.apply_symm_apply _
          have hNC₁ : ((G.induce S₁).comap e₁.toEmbedding).HasNoncrossingEdges := by
            have heq : (G.induce S₁).comap e₁.toEmbedding =
                ((G.induce S₁).comap e₁'.toEmbedding).comap (finCycle s₁).toEmbedding := rfl
            rw [heq]
            exact he₁'.comap_finCycle s₁
          have hNC₂ : ((G.induce S₂).comap e₂.toEmbedding).HasNoncrossingEdges := by
            have heq : (G.induce S₂).comap e₂.toEmbedding =
                ((G.induce S₂).comap e₂'.toEmbedding).comap (finCycle s₂).toEmbedding := rfl
            rw [heq]
            exact he₂'.comap_finCycle s₂
          let eFun : Fin n → V := fun i ↦
            if h1 : i.val = 0 then v
            else if h2 : i.val < m₁ then (e₁ ⟨i.val, h2⟩).1
            else (e₂ ⟨i.val - (m₁ - 1), by omega⟩).1
          have heFun_0 : eFun ⟨0, by omega⟩ = v := by simp [eFun]
          have heFun_1 : ∀ (i : Fin n) (hi0 : 0 < i.val) (hi1 : i.val < m₁),
              eFun i ∈ S₁ \ {v} := fun i hi0 hi1 ↦ by
            simp only [eFun, Nat.ne_of_gt hi0, ↓reduceDIte, hi1]
            refine ⟨(e₁ ⟨i.val, hi1⟩).2, fun hv_eq ↦ ?_⟩
            have heq : e₁ ⟨i.val, hi1⟩ = e₁ ⟨0, by omega⟩ := by
              rw [he₁_0]; exact Subtype.ext hv_eq
            have hval := congrArg Fin.val (e₁.injective heq)
            dsimp at hval
            omega
          have heFun_2 : ∀ (i : Fin n) (hi : m₁ ≤ i.val),
              eFun i ∈ S₂ \ {v} := fun i hi ↦ by
            have hi0 : i.val ≠ 0 := by omega
            have hi1 : ¬ i.val < m₁ := by omega
            simp only [eFun, hi0, ↓reduceDIte, hi1]
            refine ⟨(e₂ ⟨i.val - (m₁ - 1), by omega⟩).2, fun hv_eq ↦ ?_⟩
            have heq : e₂ ⟨i.val - (m₁ - 1), by omega⟩ = e₂ ⟨0, by omega⟩ := by
              rw [he₂_0]; exact Subtype.ext hv_eq
            have hval := congrArg Fin.val (e₂.injective heq)
            dsimp at hval
            omega
          have heFun_inj : Function.Injective eFun := by
            intro i j hij
            by_cases hi0 : i.val = 0
            · by_cases hj0 : j.val = 0
              · exact Fin.ext (hi0.trans hj0.symm)
              · by_cases hj1 : j.val < m₁
                · have hmem := heFun_2 j
                  have hi_eq : eFun i = v := by simp [eFun, hi0]
                  have hmem₁ := heFun_1 j (by omega) hj1
                  exact False.elim (hmem₁.2 (hij.symm.trans hi_eq))
                · have hmem₂ := heFun_2 j (by omega)
                  have hi_eq : eFun i = v := by simp [eFun, hi0]
                  exact False.elim (hmem₂.2 (hij.symm.trans hi_eq))
            · by_cases hj0 : j.val = 0
              · have hj_eq : eFun j = v := by simp [eFun, hj0]
                by_cases hi1 : i.val < m₁
                · exact False.elim ((heFun_1 i (by omega) hi1).2 (hij.trans hj_eq))
                · exact False.elim ((heFun_2 i (by omega)).2 (hij.trans hj_eq))
              · by_cases hi1 : i.val < m₁ <;> by_cases hj1 : j.val < m₁
                · simp only [eFun, hi0, ↓reduceDIte, hi1, hj0, hj1] at hij
                  have hval := congrArg Fin.val (e₁.injective (Subtype.ext hij))
                  exact Fin.ext hval
                · have h1 := heFun_1 i (by omega) hi1
                  have h2 := heFun_2 j (by omega)
                  rw [hij] at h1
                  have hint_mem : eFun j ∈ ({v} : Set V) := hint ▸ ⟨h1.1, h2.1⟩
                  exact False.elim (h2.2 hint_mem)
                · have h1 := heFun_1 j (by omega) hj1
                  have h2 := heFun_2 i (by omega)
                  rw [← hij] at h1
                  have hint_mem : eFun i ∈ ({v} : Set V) := hint ▸ ⟨h1.1, h2.1⟩
                  exact False.elim (h2.2 hint_mem)
                · simp only [eFun, hi0, ↓reduceDIte, hi1, hj0, hj1] at hij
                  have hval := congrArg Fin.val (e₂.injective (Subtype.ext hij))
                  dsimp at hval
                  exact Fin.ext (by omega)
          let e : Fin n ≃ V := Equiv.ofBijective eFun
            ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heFun_inj, by simp [hcard]⟩)
          refine ⟨e, ?_⟩
          rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
          rw [Fin.lt_def] at hij hjk hkl
          have he_apply : ∀ t : Fin n, e t = eFun t := fun _ ↦ rfl
          change G.Adj (eFun i) (eFun k) at hik
          change G.Adj (eFun j) (eFun l) at hjl
          by_cases hl1 : l.val < m₁
          · let i' : Fin m₁ := ⟨i.val, by omega⟩
            let j' : Fin m₁ := ⟨j.val, by omega⟩
            let k' : Fin m₁ := ⟨k.val, by omega⟩
            let l' : Fin m₁ := ⟨l.val, hl1⟩
            have map₁ : ∀ (t : Fin n) (ht : t.val < m₁), (e₁ ⟨t.val, ht⟩).1 = eFun t := by
              intro t ht
              by_cases ht0 : t.val = 0
              · have ht_zero : (⟨t.val, ht⟩ : Fin m₁) = ⟨0, by omega⟩ := Fin.ext ht0
                rw [ht_zero, he₁_0]
                simp [eFun, ht0]
              · simp [eFun, ht0, ht]
            have hik₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj i' k' := by
              change G.Adj (e₁ i').1 (e₁ k').1
              rw [map₁ i (by omega), map₁ k (by omega)]
              exact hik
            have hjl₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj j' l' := by
              change G.Adj (e₁ j').1 (e₁ l').1
              rw [map₁ j (by omega), map₁ l hl1]
              exact hjl
            exact hNC₁.not_adj_of_lt (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk)
              (Fin.lt_def.mpr hkl) hik₁ hjl₁
          · have hm₁_le_l : m₁ ≤ l.val := by omega
            have hm₁_le_j : m₁ ≤ j.val := by
              by_contra hj_lt
              have hj_lt' : j.val < m₁ := by omega
              exact hno_cross (eFun j) (heFun_1 j (by omega) hj_lt')
                (eFun l) (heFun_2 l hm₁_le_l) hjl
            have hm₁_le_k : m₁ ≤ k.val := by omega
            have hi_cases : i.val = 0 ∨ m₁ ≤ i.val := by
              by_contra hnot
              push Not at hnot
              exact hno_cross (eFun i) (heFun_1 i (by omega) hnot.2)
                (eFun k) (heFun_2 k hm₁_le_k) hik
            let idx₂ : Fin n → Fin m₂ := fun t ↦
              if t.val = 0 then ⟨0, by omega⟩ else ⟨t.val - (m₁ - 1), by omega⟩
            have map₂ : ∀ t : Fin n, (t.val = 0 ∨ m₁ ≤ t.val) →
                (e₂ (idx₂ t)).1 = eFun t := by
              intro t ht
              rcases ht with ht0 | htm
              · simp only [idx₂, ht0, ↓reduceIte]
                rw [he₂_0]
                simp [eFun, ht0]
              · have ht0 : t.val ≠ 0 := by omega
                have htn : ¬ t.val < m₁ := by omega
                simp only [idx₂, ht0, ↓reduceIte]
                simp [eFun, ht0, htn]
            have hlt_ij : idx₂ i < idx₂ j := by
              have hj0 : j.val ≠ 0 := by omega
              rcases hi_cases with hi0 | him
              · simp [idx₂, hi0, hj0, Fin.lt_def]; omega
              · have hi0 : i.val ≠ 0 := by omega
                simp [idx₂, hi0, hj0, Fin.lt_def]; omega
            have hlt_jk : idx₂ j < idx₂ k := by
              have hj0 : j.val ≠ 0 := by omega
              have hk0 : k.val ≠ 0 := by omega
              simp [idx₂, hj0, hk0, Fin.lt_def]; omega
            have hlt_kl : idx₂ k < idx₂ l := by
              have hk0 : k.val ≠ 0 := by omega
              have hl0 : l.val ≠ 0 := by omega
              simp [idx₂, hk0, hl0, Fin.lt_def]; omega
            have hik₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj (idx₂ i) (idx₂ k) := by
              change G.Adj (e₂ (idx₂ i)).1 (e₂ (idx₂ k)).1
              rw [map₂ i hi_cases, map₂ k (Or.inr hm₁_le_k)]
              exact hik
            have hjl₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj (idx₂ j) (idx₂ l) := by
              change G.Adj (e₂ (idx₂ j)).1 (e₂ (idx₂ l)).1
              rw [map₂ j (Or.inr hm₁_le_j), map₂ l (Or.inr hm₁_le_l)]
              exact hjl
            exact hNC₂.not_adj_of_lt hlt_ij hlt_jk hlt_kl hik₂ hjl₂
        · push Not at hcut
          have h2 : G.IsVertexConnected 2 := by
            rw [isVertexConnected_two_iff]
            refine ⟨?_, hconn, hcut⟩
            rw [ENat.card_eq_coe_fintype_card, hcard]
            exact_mod_cast (by omega : 3 ≤ n)
          obtain ⟨v₀⟩ := hneV
          obtain ⟨e₀, _, hNI₀, _⟩ :=
            hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 v₀
          have hcard_eq : Nat.card V = n := by rw [Nat.card_eq_fintype_card, hcard]
          let e : Fin n ≃ V := (finCongr hcard_eq.symm).trans e₀
          let f : Fin n ↪o Fin (Nat.card V) :=
            OrderEmbedding.ofStrictMono (fun i ↦ finCongr hcard_eq.symm i) (fun i j hij ↦ by
              rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]
              exact Fin.lt_def.mp hij)
          exact ⟨e, hNI₀.hasNoncrossingEdges.comap_orderEmb f⟩
      · obtain ⟨v₀⟩ := hneV
        let K := G.connectedComponentMk v₀
        let S₁ : Set V := K.supp
        let S₂ : Set V := K.suppᶜ
        classical
        have hS₁_ne : S₁.Nonempty := ⟨v₀, (K.mem_supp_iff v₀).mpr rfl⟩
        have hS₂_ne : S₂.Nonempty := by
          by_contra hmt
          rw [Set.not_nonempty_iff_eq_empty] at hmt
          have hall : ∀ x : V, x ∈ S₁ := fun x ↦ by
            by_contra hx
            have hx2 : x ∈ S₂ := hx
            rw [hmt] at hx2
            exact hx2
          have : Nonempty V := ⟨v₀⟩
          have hGconn : G.Connected := ⟨fun x y ↦ by
            have hx : G.Reachable v₀ x :=
              ConnectedComponent.exact ((K.mem_supp_iff x).mp (hall x)).symm
            have hy : G.Reachable v₀ y :=
              ConnectedComponent.exact ((K.mem_supp_iff y).mp (hall y)).symm
            exact hx.symm.trans hy⟩
          exact hconn hGconn
        have hno_cross : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
          have hKx : G.connectedComponentMk x = K := (K.mem_supp_iff x).mp hx
          have hKy : G.connectedComponentMk y = K :=
            (ConnectedComponent.sound hxy.reachable).symm.trans hKx
          exact hy ((K.mem_supp_iff y).mpr hKy)
        let m₁ : ℕ := Fintype.card S₁
        let m₂ : ℕ := Fintype.card S₂
        have hm₁_pos : 0 < m₁ := Fintype.card_pos_iff.mpr hS₁_ne.to_subtype
        have hm₂_pos : 0 < m₂ := Fintype.card_pos_iff.mpr hS₂_ne.to_subtype
        have hm_sum : m₁ + m₂ = n := by
          have hm₁_eq : S₁.toFinset.card = m₁ := Set.toFinset_card S₁
          have hm₂_eq : S₂.toFinset.card = m₂ := Set.toFinset_card S₂
          have hcompl : S₂.toFinset = S₁.toFinsetᶜ := by
            ext x; simp only [Finset.mem_compl, Set.mem_toFinset, Set.mem_compl_iff, S₁, S₂]
          have hsum := Finset.card_add_card_compl S₁.toFinset
          rw [← hcompl, hm₁_eq, hm₂_eq, hcard] at hsum
          exact hsum
        obtain ⟨e₁, he₁⟩ := ih m₁ (by omega) rfl (hO.induce S₁)
        obtain ⟨e₂, he₂⟩ := ih m₂ (by omega) rfl (hO.induce S₂)
        let e : Fin n ≃ V :=
          (finCongr hm_sum.symm).trans
            (finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl S₁)))
        refine ⟨e, ?_⟩
        rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
        rw [Fin.lt_def] at hij hjk hkl
        let i' := finCongr hm_sum.symm i
        let j' := finCongr hm_sum.symm j
        let k' := finCongr hm_sum.symm k
        let l' := finCongr hm_sum.symm l
        have hi'_lt : i' < j' := Fin.lt_def.mpr (by simp [i', j', hij])
        have hj'_lt : j' < k' := Fin.lt_def.mpr (by simp [j', k', hjk])
        have hk'_lt : k' < l' := Fin.lt_def.mpr (by simp [k', l', hkl])
        have he_mem : ∀ (t : Fin (m₁ + m₂)),
            (t.val < m₁ → (Equiv.Set.sumCompl S₁ ((Equiv.sumCongr e₁ e₂)
              (finSumFinEquiv.symm t))) ∈ S₁) ∧
            (m₁ ≤ t.val → (Equiv.Set.sumCompl S₁ ((Equiv.sumCongr e₁ e₂)
              (finSumFinEquiv.symm t))) ∈ S₂) := fun t ↦ by
          constructor
          · intro ht
            have heq : t = finSumFinEquiv (Sum.inl ⟨t.val, ht⟩) := by
              rw [finSumFinEquiv_apply_left]; exact Fin.ext rfl
            rw [heq, Equiv.symm_apply_apply]
            exact (e₁ ⟨t.val, ht⟩).2
          · intro ht
            have heq : t = finSumFinEquiv (Sum.inr ⟨t.val - m₁, by omega⟩) := by
              rw [finSumFinEquiv_apply_right]; exact Fin.ext (by dsimp; omega)
            rw [heq, Equiv.symm_apply_apply]
            exact (e₂ ⟨t.val - m₁, by omega⟩).2
        by_cases hl1 : l'.val < m₁
        · have hi1 : i'.val < m₁ := lt_trans (Fin.lt_def.mp hi'_lt)
            (lt_trans (Fin.lt_def.mp hj'_lt) (lt_trans (Fin.lt_def.mp hk'_lt) hl1))
          have hj1 : j'.val < m₁ := lt_trans (Fin.lt_def.mp hj'_lt)
            (lt_trans (Fin.lt_def.mp hk'_lt) hl1)
          have hk1 : k'.val < m₁ := lt_trans (Fin.lt_def.mp hk'_lt) hl1
          have step₁ : ∀ (t : Fin (m₁ + m₂)) (ht : t.val < m₁),
              (Equiv.Set.sumCompl S₁ ((Equiv.sumCongr e₁ e₂) (finSumFinEquiv.symm t))) =
                (e₁ ⟨t.val, ht⟩).1 := fun t ht ↦ by
            have heq : t = finSumFinEquiv (Sum.inl ⟨t.val, ht⟩) := by
              rw [finSumFinEquiv_apply_left]; exact Fin.ext rfl
            conv_lhs => rw [heq, Equiv.symm_apply_apply]
            rfl
          have hik₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj
              ⟨i'.val, hi1⟩ ⟨k'.val, hk1⟩ := by
            change G.Adj (e₁ ⟨i'.val, hi1⟩).1 (e₁ ⟨k'.val, hk1⟩).1
            rw [← step₁ i' hi1, ← step₁ k' hk1]
            exact hik
          have hjl₁ : ((G.induce S₁).comap e₁.toEmbedding).Adj
              ⟨j'.val, hj1⟩ ⟨l'.val, hl1⟩ := by
            change G.Adj (e₁ ⟨j'.val, hj1⟩).1 (e₁ ⟨l'.val, hl1⟩).1
            rw [← step₁ j' hj1, ← step₁ l' hl1]
            exact hjl
          exact he₁.not_adj_of_lt (Fin.lt_def.mpr (Fin.lt_def.mp hi'_lt))
            (Fin.lt_def.mpr (Fin.lt_def.mp hj'_lt))
            (Fin.lt_def.mpr (Fin.lt_def.mp hk'_lt)) hik₁ hjl₁
        · have hm₁_le_l : m₁ ≤ l'.val := by omega
          have hm₁_le_j : m₁ ≤ j'.val := by
            by_contra hj_lt
            exact hno_cross _ ((he_mem j').1 (by omega)) _ ((he_mem l').2 hm₁_le_l) hjl
          have hm₁_le_k : m₁ ≤ k'.val := le_trans hm₁_le_j (Fin.lt_def.mp hj'_lt).le
          have hm₁_le_i : m₁ ≤ i'.val := by
            by_contra hi_lt
            exact hno_cross _ ((he_mem i').1 (by omega)) _ ((he_mem k').2 hm₁_le_k) hik
          have step₂ : ∀ (t : Fin (m₁ + m₂)) (ht : m₁ ≤ t.val),
              (Equiv.Set.sumCompl S₁ ((Equiv.sumCongr e₁ e₂) (finSumFinEquiv.symm t))) =
                (e₂ ⟨t.val - m₁, by omega⟩).1 := fun t ht ↦ by
            have heq : t = finSumFinEquiv (Sum.inr ⟨t.val - m₁, by omega⟩) := by
              rw [finSumFinEquiv_apply_right]; exact Fin.ext (by dsimp; omega)
            conv_lhs => rw [heq, Equiv.symm_apply_apply]
            rfl
          have hik₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
              ⟨i'.val - m₁, by omega⟩ ⟨k'.val - m₁, by omega⟩ := by
            change G.Adj (e₂ ⟨i'.val - m₁, by omega⟩).1 (e₂ ⟨k'.val - m₁, by omega⟩).1
            rw [← step₂ i' hm₁_le_i, ← step₂ k' hm₁_le_k]
            exact hik
          have hjl₂ : ((G.induce S₂).comap e₂.toEmbedding).Adj
              ⟨j'.val - m₁, by omega⟩ ⟨l'.val - m₁, by omega⟩ := by
            change G.Adj (e₂ ⟨j'.val - m₁, by omega⟩).1 (e₂ ⟨l'.val - m₁, by omega⟩).1
            rw [← step₂ j' hm₁_le_j, ← step₂ l' hm₁_le_l]
            exact hjl
          exact he₂.not_adj_of_lt
            (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hi'_lt; omega))
            (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hj'_lt; omega))
            (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hk'_lt; omega)) hik₂ hjl₂

/-- Every finite outerplanar graph admits a vertex ordering with pairwise non-crossing edges. -/
theorem IsOuterplanar.exists_hasNoncrossingEdges_equiv {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) :
    ∃ e : Fin (Fintype.card V) ≃ V, (G.comap e.toEmbedding).HasNoncrossingEdges :=
  exists_hasNoncrossingEdges_equiv_aux (Fintype.card V) rfl hO

end GeneralOuterplanar

/-! ### Maximal outerplanar graphs: 2-connectivity and chordality -/

section MaximalOuterplanar

/-- Every maximal outerplanar graph on at least `3` vertices is `2`-vertex-connected. -/
theorem IsMaximalOuterplanar.isVertexConnected_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmax : IsMaximalOuterplanar G) (hn : 3 ≤ Fintype.card V) : G.IsVertexConnected 2 := by
  obtain ⟨e, hNC⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hmax.isOuterplanar
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.toEmbedding
  have hiso : G ≃g H := ({ toEquiv := e, map_rel_iff' := Iff.rfl } : H ≃g G).symm
  have hmaxH : IsMaximalOuterplanar H := hmax.congr hiso
  have hmax_iff := (isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge H).mp hmaxH
  have hle : cycleGraph (Fintype.card V) ≤ H := by
    intro u v huv
    by_contra hnad
    have hNC_sup : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).HasNoncrossingEdges := by
      rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
      simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hik hjl
      have hbad : ∀ a b : Fin (Fintype.card V), a.val + 2 ≤ b.val →
          ¬ (a.val = 0 ∧ b.val + 1 = Fintype.card V) → ¬ (cycleGraph (Fintype.card V)).Adj a b :=
        isChordlessInterval_cycleGraph (Fintype.card V)
      have hno_cross_cyc : ∀ a b : Fin (Fintype.card V),
          a < b → (a.val + 2 ≤ b.val) → ¬ (a.val = 0 ∧ b.val + 1 = Fintype.card V) →
          s(a, b) = s(u, v) → False := by
        intro a b _ hab hnot heq
        have hadj_ab : (cycleGraph (Fintype.card V)).Adj a b := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        exact hbad a b hab hnot hadj_ab
      rw [Fin.lt_def] at hij hjk hkl
      rcases hik with hik | ⟨hik_eq, _⟩
      · rcases hjl with hjl | ⟨hjl_eq, _⟩
        · exact hNC.not_adj_of_lt hij hjk hkl hik hjl
        · exact hno_cross_cyc j l (by omega) (by omega) (fun ⟨hj0, _⟩ ↦ by omega)
            (Sym2.eq_iff.mpr hjl_eq)
      · exact hno_cross_cyc i k (by omega) (by omega)
          (fun ⟨_, hk_last⟩ ↦ by have := l.isLt; omega) (Sym2.eq_iff.mpr hik_eq)
    exact hmax_iff.2 huv.ne hnad hNC_sup.isOuterplanar
  have h2_cyc : (cycleGraph (Fintype.card V)).IsVertexConnected 2 := by
    have hHam : (cycleGraph (Fintype.card V)).IsHamiltonian := isHamiltonian_cycleGraph hn
    exact IsHamiltonian.isVertexConnected_two (by simpa) hHam
  have h2_H : H.IsVertexConnected 2 := h2_cyc.mono hle
  exact (Iso.isVertexConnected_iff hiso).mp h2_H

/-- Every maximal outerplanar graph is chordal. -/
theorem IsMaximalOuterplanar.isChordal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hmax : IsMaximalOuterplanar G) : G.IsChordal := by
  let _ := Fintype.ofFinite V
  obtain ⟨e, hNC⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hmax.isOuterplanar
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.toEmbedding
  have hiso : G ≃g H := ({ toEquiv := e, map_rel_iff' := Iff.rfl } : H ≃g G).symm
  have hmaxH : IsMaximalOuterplanar H := hmax.congr hiso
  have hmax_iff := (isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge H).mp hmaxH
  rw [hiso.isChordal_iff]
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro k hk
  refine ⟨fun f ↦ ?_⟩
  classical
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective Finset.univ f.injective, Finset.card_fin]
  let a : Fin k ↪o Fin (Fintype.card V) := S.orderEmbOfFin hScard
  have ha_mem : ∀ i : Fin k, a i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hScard i
  let g : Fin k → Fin k := fun i ↦ (Finset.mem_image.mp (ha_mem i)).choose
  have hg_eq : ∀ i : Fin k, f (g i) = a i := fun i ↦
    (Finset.mem_image.mp (ha_mem i)).choose_spec.2
  have hg_inj : Function.Injective g := fun i j hij ↦ a.injective <| by
    rw [← hg_eq i, ← hg_eq j, hij]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let eqv_g : Fin k ≃ Fin k := Equiv.ofBijective g hg_bij
  let K : SimpleGraph (Fin k) := H.comap a.toEmbedding
  have hK_NC : K.HasNoncrossingEdges := hNC.comap_orderEmb a
  have hK_iso : K ≃g cycleGraph k :=
    { toEquiv := eqv_g
      map_rel_iff' := fun {i j} ↦ by
        change (cycleGraph k).Adj (g i) (g j) ↔ H.Adj (a i) (a j)
        rw [← f.map_adj_iff, hg_eq i, hg_eq j] }
  have hK_eq : K = cycleGraph k :=
    eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph hK_NC ⟨hK_iso⟩
  let p : Fin (Fintype.card V) := a ⟨0, by omega⟩
  let q : Fin (Fintype.card V) := a ⟨2, by omega⟩
  have hpq : p < q := a.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hnad : ¬ H.Adj p q := by
    intro hadj
    have h02 : (cycleGraph k).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [← hK_eq]
      exact hadj
    rw [cycleGraph_adj'] at h02
    have hle : (⟨0, by omega⟩ : Fin k) ≤ ⟨2, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hlt : (⟨0, by omega⟩ : Fin k) < ⟨2, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le hle] at h02
    dsimp at h02
    omega
  have hno_cross : ∀ u v : Fin (Fintype.card V),
      p < u → u < q → (v < p ∨ q < v) → ¬ H.Adj u v := fun u v hu0 hu2 hv ↦
    hasNoncrossingEdges_not_adj_crossing_cycle_chord hNC hk a hK_eq hu0 hu2 hv
  have hNC_sup : (H ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).HasNoncrossingEdges :=
    hasNoncrossingEdges_sup_edge_of_not_adj_crossing hNC hpq hno_cross
  exact hmax_iff.2 hpq.ne hnad hNC_sup.isOuterplanar

end MaximalOuterplanar

end Papers.arxiv_2508_10077
