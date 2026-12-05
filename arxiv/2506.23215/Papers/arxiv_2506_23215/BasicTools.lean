module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2506_23215.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Basic Labeling Reductions: Terminal Reachability and Mixed Faults

This module formalizes two black-box graph reductions from `arXiv:2506.23215`:
1. Corollary `cor:is-conn-to-U-labels` (`main.tex:402-413`): reducing `f`-fault-tolerant
   reachability-to-`U` labels (`TerminalReachLabelingScheme`) to `f`-fault-tolerant `s`-`t`
   connectivity labels (`STConnLabelingScheme`) on the augmented graph `auxTerminalGraph G U`
   obtained by adding a super-terminal `none` adjacent to every `u ∈ U`.
2. Mixed vertex and edge faults (`main.tex:271-274`): reducing `f`-fault-tolerant Steiner
   connectivity under mixed vertex and edge failures (`MixedFaultSteinerLabelingScheme`) to
   vertex-only failures (`SteinerConnLabelingScheme`) on the edge-subdivision graph
   `subdivisionGraph G`.

## Main definitions

- `auxTerminalGraph`: graph on `Option V` adding a super-terminal `none` adjacent to all `u ∈ U`.
- `terminalReachSchemeOfST`: Corollary `cor:is-conn-to-U-labels` construction.
- `subdivisionGraph`: edge-subdivision graph on `V ⊕ G.edgeFinset`.
- `mixedFaultSchemeOfVertexScheme`: mixed vertex+edge fault reduction (`main.tex:271-274`).
- `STConnLabelingScheme.comapIso` and `SteinerConnLabelingScheme.comapIso`: transport of
  labeling schemes along graph isomorphisms.

## Main results

- `reachableAvoid_auxTerminalGraph_iff`: exact reachability equivalence for `auxTerminalGraph`.
- `reachableAvoid_subdivisionGraph_iff`: exact reachability equivalence for `subdivisionGraph`.
- `isSteinerCut_subdivisionGraph_iff`: exact Steiner-cut equivalence for `subdivisionGraph`.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

/-! ### Transport Along Graph Isomorphisms -/

section IsoTransport

variable {V W : Type*}

/-- Transport `ReachableAvoid` across a graph isomorphism. -/
theorem reachableAvoid_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Finset V} {u v : V} :
    ReachableAvoid H (F.map e.toEquiv.toEmbedding) (e u) (e v) ↔ ReachableAvoid G F u v := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp⟩ := reachableAvoid_iff.mp h
    refine reachableAvoid_iff.mpr ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v), fun z hz ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    intro hmem
    apply hp w hw
    rw [Finset.mem_map]
    exact ⟨e.symm w, hmem, e.apply_symm_apply w⟩
  · intro h
    obtain ⟨p, hp⟩ := reachableAvoid_iff.mp h
    refine reachableAvoid_iff.mpr ⟨p.map e.toHom, fun w hw ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [Finset.mem_map]
    rintro ⟨z', hz', heq⟩
    exact hp z hz (e.injective heq ▸ hz')

/-- Transport an `STConnLabelingScheme` backwards along a graph isomorphism `e : G ≃g H`. -/
def STConnLabelingScheme.comapIso {G : SimpleGraph V} {H : SimpleGraph W} {f : ℕ}
    (e : G ≃g H) (st : STConnLabelingScheme H f) : STConnLabelingScheme G f where
  label v := st.label (e v)
  query := st.query
  maxLen := st.maxLen
  label_length_le v := st.label_length_le (e v)
  correct F hF s t hs ht := by
    classical
    have hcard : (F.map e.toEquiv.toEmbedding).card ≤ f := by simpa using hF
    have hs' : e s ∉ F.map e.toEquiv.toEmbedding := by
      rw [Finset.mem_map]
      rintro ⟨z, hz, heq⟩
      exact hs (e.injective heq ▸ hz)
    have ht' : e t ∉ F.map e.toEquiv.toEmbedding := by
      rw [Finset.mem_map]
      rintro ⟨z, hz, heq⟩
      exact ht (e.injective heq ▸ hz)
    have hmap : (F.map e.toEquiv.toEmbedding).val.map st.label =
        F.val.map (fun v ↦ st.label (e v)) := by
      simp [Finset.map_val, Multiset.map_map]
    rw [← hmap, st.correct _ hcard (e s) (e t) hs' ht']
    exact reachableAvoid_iso_iff e

/-- `STConnLabelingScheme.comapIso` preserves `maxLen`. -/
theorem STConnLabelingScheme.comapIso_maxLen {G : SimpleGraph V} {H : SimpleGraph W} {f : ℕ}
    (e : G ≃g H) (st : STConnLabelingScheme H f) :
    (st.comapIso e).maxLen = st.maxLen := by
  rfl

/-- Transport a `SteinerConnLabelingScheme` backwards along a graph isomorphism `e : G ≃g H`. -/
def SteinerConnLabelingScheme.comapIso {G : SimpleGraph V} {H : SimpleGraph W} {U : Finset V}
    {f : ℕ} (e : G ≃g H)
    (scheme : SteinerConnLabelingScheme H (U.map e.toEquiv.toEmbedding) f) :
    SteinerConnLabelingScheme G U f where
  label v := scheme.label (e v)
  query := scheme.query
  maxLen := scheme.maxLen
  label_length_le v := scheme.label_length_le (e v)
  correct F hne hF := by
    classical
    have hne' : (F.map e.toEquiv.toEmbedding).Nonempty := hne.map
    have hcard : (F.map e.toEquiv.toEmbedding).card ≤ f := by simpa using hF
    have hmap : (F.map e.toEquiv.toEmbedding).val.map scheme.label =
        F.val.map (fun v ↦ scheme.label (e v)) := by
      simp [Finset.map_val, Multiset.map_map]
    rw [← hmap, scheme.correct _ hne' hcard, isSteinerCut_iff, separates_iff,
      isSteinerCut_iff, separates_iff]
    constructor
    · rintro ⟨w₁, hw₁, hw₁F, w₂, hw₂, hw₂F, hnr⟩
      rw [Finset.mem_map] at hw₁ hw₂
      obtain ⟨u₁, hu₁, rfl⟩ := hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := hw₂
      refine ⟨u₁, hu₁, fun h ↦ hw₁F (Finset.mem_map.mpr ⟨u₁, h, rfl⟩),
        u₂, hu₂, fun h ↦ hw₂F (Finset.mem_map.mpr ⟨u₂, h, rfl⟩), ?_⟩
      intro hr
      exact hnr ((reachableAvoid_iso_iff e).mpr hr)
    · rintro ⟨u₁, hu₁, hu₁F, u₂, hu₂, hu₂F, hnr⟩
      refine ⟨e u₁, Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩, ?_,
        e u₂, Finset.mem_map.mpr ⟨u₂, hu₂, rfl⟩, ?_, ?_⟩
      · rw [Finset.mem_map]
        rintro ⟨z, hz, heq⟩
        exact hu₁F (e.injective heq ▸ hz)
      · rw [Finset.mem_map]
        rintro ⟨z, hz, heq⟩
        exact hu₂F (e.injective heq ▸ hz)
      intro hr
      exact hnr ((reachableAvoid_iso_iff e).mp hr)

/-- `SteinerConnLabelingScheme.comapIso` preserves `maxLen`. -/
theorem SteinerConnLabelingScheme.comapIso_maxLen {G : SimpleGraph V} {H : SimpleGraph W}
    {U : Finset V} {f : ℕ} (e : G ≃g H)
    (scheme : SteinerConnLabelingScheme H (U.map e.toEquiv.toEmbedding) f) :
    (scheme.comapIso e).maxLen = scheme.maxLen := by
  rfl

end IsoTransport

/-! ### Corollary `cor:is-conn-to-U-labels`: Terminal Reachability via Super-Terminal -/

section AuxTerminalGraph

variable {V : Type*}

/-- Auxiliary graph `G'` (`main.tex:409-410`) on `Option V` obtained by adding a single new
super-terminal vertex `none` adjacent to every terminal `u ∈ U`. -/
def auxTerminalGraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some u => u ∈ U
    | some u, none => u ∈ U
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

/-- Adjacency in `auxTerminalGraph` between original vertices. -/
@[simp]
theorem auxTerminalGraph_adj_some_some (G : SimpleGraph V) (U : Finset V) (u v : V) :
    (auxTerminalGraph G U).Adj (some u) (some v) ↔ G.Adj u v :=
  Iff.rfl

/-- Adjacency in `auxTerminalGraph` from the super-terminal `none` to `some u`. -/
@[simp]
theorem auxTerminalGraph_adj_none_some (G : SimpleGraph V) (U : Finset V) (u : V) :
    (auxTerminalGraph G U).Adj none (some u) ↔ u ∈ U :=
  Iff.rfl

/-- Adjacency in `auxTerminalGraph` from `some u` to the super-terminal `none`. -/
@[simp]
theorem auxTerminalGraph_adj_some_none (G : SimpleGraph V) (U : Finset V) (u : V) :
    (auxTerminalGraph G U).Adj (some u) none ↔ u ∈ U :=
  Iff.rfl

/-- `none` has no self-loop in `auxTerminalGraph`. -/
theorem auxTerminalGraph_adj_none_none (G : SimpleGraph V) (U : Finset V) :
    ¬ (auxTerminalGraph G U).Adj none none :=
  not_false

/-- Decidable adjacency for `auxTerminalGraph`. -/
instance instDecidableRelAuxTerminalGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : DecidableRel (auxTerminalGraph G U).Adj := fun a b ↦
  match a, b with
  | some u, some v => decidable_of_iff (G.Adj u v) (auxTerminalGraph_adj_some_some G U u v).symm
  | none, some u => decidable_of_iff (u ∈ U) (auxTerminalGraph_adj_none_some G U u).symm
  | some u, none => decidable_of_iff (u ∈ U) (auxTerminalGraph_adj_some_none G U u).symm
  | none, none => isFalse (auxTerminalGraph_adj_none_none G U)

/-- Exact reachability equivalence (`main.tex:411`): a vertex `x` can reach some terminal `u ∈ U`
in `G - F` iff `some x` can reach the super-terminal `none` in `(auxTerminalGraph G U) - F`. -/
theorem reachableAvoid_auxTerminalGraph_iff (G : SimpleGraph V) (U F : Finset V) (x : V) :
    ReachableAvoid (auxTerminalGraph G U) (F.map ⟨some, Option.some_injective V⟩) (some x) none ↔
      ∃ u ∈ U, ReachableAvoid G F x u := by
  let F' : Finset (Option V) := F.map ⟨some, Option.some_injective V⟩
  have hnone_not_F' : none ∉ F' := by
    simp [F', Finset.mem_map]
  constructor
  · intro h
    obtain ⟨p, hp, hpF⟩ := h.exists_isPath
    have hrev_path : p.reverse.IsPath := hp.reverse
    have hrev_F : ∀ w ∈ p.reverse.support, w ∉ F' := fun w hw ↦
      hpF w (by simpa [Walk.support_reverse] using hw)
    cases hrev : p.reverse with
    | @cons _ b _ hadj q =>
      rw [hrev, Walk.cons_isPath_iff] at hrev_path
      cases b with
      | none => exact (auxTerminalGraph_adj_none_none G U hadj).elim
      | some u =>
        have huU : u ∈ U := hadj
        have hq_not_none : none ∉ q.support := hrev_path.2
        have hq_F : ∀ w ∈ q.support, w ∉ F' := fun w hw ↦
          hrev_F w (by rw [hrev, Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
        have hlift : ∀ {s t : Option V} (r : (auxTerminalGraph G U).Walk s t) {a b : V},
            s = some a → t = some b →
            none ∉ r.support → (∀ w ∈ r.support, w ∉ F') → ReachableAvoid G F a b := by
          intro s t r
          induction r with
          | nil =>
            intro a b ha hb _ hF'
            have hab : a = b := Option.some.inj (ha.symm.trans hb)
            subst hab
            exact ReachableAvoid.refl fun haF ↦
              hF' (some a) (by simp [ha]) (Finset.mem_map.mpr ⟨a, haF, rfl⟩)
          | @cons s' mid t' hstep rest ih =>
            intro a b ha hb hnot hF'
            subst ha hb
            cases mid with
            | none => exact (hnot (by simp)).elim
            | some c =>
              have hac : G.Adj a c := hstep
              have haF : a ∉ F := fun h ↦ hF' (some a) (by simp) (Finset.mem_map.mpr ⟨a, h, rfl⟩)
              have hcF : c ∉ F := fun h ↦
                hF' (some c) (by simp) (Finset.mem_map.mpr ⟨c, h, rfl⟩)
              have hrest := ih rfl rfl (fun hm ↦ hnot (by simp [hm]))
                (fun w hw ↦ hF' w (by simp [hw]))
              exact (ReachableAvoid.of_adj hac haF hcF).trans hrest
        exact ⟨u, huU, (hlift q rfl rfl hq_not_none hq_F).symm⟩
  · rintro ⟨u, huU, hxu⟩
    obtain ⟨p, hpF⟩ := reachableAvoid_iff.mp hxu
    have hlift : ∀ {a b : V} (r : G.Walk a b), (∀ z ∈ r.support, z ∉ F) →
        ReachableAvoid (auxTerminalGraph G U) F' (some a) (some b) := by
      intro a b r hr
      induction r with
      | @nil a =>
        exact ReachableAvoid.refl fun h ↦ by
          rw [Finset.mem_map] at h
          obtain ⟨z, hz, heq⟩ := h
          have hza : z = a := Option.some.inj heq
          exact hr a (by simp) (hza ▸ hz)
      | @cons a c b hac rest ih =>
        have haF' : some a ∉ F' := by
          simp only [F', Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
            exists_eq_right]
          exact hr a (by simp)
        have hcF' : some c ∉ F' := by
          simp only [F', Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
            exists_eq_right]
          exact hr c (by simp)
        have hac' : (auxTerminalGraph G U).Adj (some a) (some c) :=
          (auxTerminalGraph_adj_some_some G U a c).mpr hac
        exact (ReachableAvoid.of_adj hac' haF' hcF').trans (ih fun z hz ↦ hr z (by simp [hz]))
    have hxu' := hlift p hpF
    have huF' : some u ∉ F' := hxu'.not_mem_right
    have hunone : ReachableAvoid (auxTerminalGraph G U) F' (some u) none :=
      ReachableAvoid.of_adj ((auxTerminalGraph_adj_some_none G U u).mpr huU) huF' hnone_not_F'
    exact hxu'.trans hunone

/-- Corollary `cor:is-conn-to-U-labels` (`main.tex:402-413`): black-box construction of an
`f`-fault-tolerant reachability-to-`U` labeling scheme (`TerminalReachLabelingScheme G U f`) from
any `f`-fault-tolerant `s`-`t` connectivity labeling scheme on `auxTerminalGraph G U`, with
label length at most `2 * st.maxLen + 2 * Nat.log 2 st.maxLen + 3` bits. -/
def terminalReachSchemeOfST (G : SimpleGraph V) (U : Finset V) (f : ℕ)
    (st : STConnLabelingScheme (auxTerminalGraph G U) f) :
    TerminalReachLabelingScheme G U f where
  label x := encodePair (st.label (some x)) (st.label none)
  query lx mf :=
    match decodePair lx with
    | some (sx, sz) =>
      st.query sx sz (mf.map fun lb ↦
        match decodePair lb with
        | some (sy, _) => sy
        | none => [])
    | none => false
  maxLen := 2 * st.maxLen + 2 * Nat.log 2 st.maxLen + 3
  label_length_le x := by
    rw [length_encodePair]
    have h1 := st.label_length_le (some x)
    have h2 := st.label_length_le none
    have hlog : Nat.log 2 (st.label (some x)).length ≤ Nat.log 2 st.maxLen :=
      Nat.log_mono_right h1
    omega
  correct F hF x hx := by
    simp only [decodePair_encodePair, Multiset.map_map, Function.comp_def]
    let F' : Finset (Option V) := F.map ⟨some, Option.some_injective V⟩
    have hcard : F'.card ≤ f := by simpa [F'] using hF
    have hx' : some x ∉ F' := by simp [F', hx]
    have hnone' : none ∉ F' := by simp [F']
    have hmap : F.val.map (fun y ↦ st.label (some y)) = F'.val.map st.label := by
      simp [F', Finset.map_val, Multiset.map_map]
    rw [hmap, st.correct F' hcard (some x) none hx' hnone']
    exact reachableAvoid_auxTerminalGraph_iff G U F x

/-- Maximum label length of `terminalReachSchemeOfST`. -/
theorem terminalReachSchemeOfST_maxLen (G : SimpleGraph V) (U : Finset V) (f : ℕ)
    (st : STConnLabelingScheme (auxTerminalGraph G U) f) :
    (terminalReachSchemeOfST G U f st).maxLen = 2 * st.maxLen + 2 * Nat.log 2 st.maxLen + 3 := by
  rfl

/-- Canonical bijection `Option (Fin n) ≃ Fin (n + 1)` mapping `some i ↦ i.castSucc` and
`none ↦ Fin.last n`. -/
def equivOptionFin (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | some i => i.castSucc
    | none => Fin.last n
  invFun i := if h : i.val < n then some ⟨i.val, h⟩ else none
  left_inv x := by
    cases x with
    | none => simp [Fin.last]
    | some i => simp [i.isLt]
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · have hi : i.val = n := by omega
      simp [Fin.ext_iff, Fin.last, hi]

/-- Unconditional baseline `STConnLabelingScheme` on `auxTerminalGraph G U` for any graph `G`
on `Fin n` (witnessing non-vacuity of `terminalReachSchemeOfST`). -/
noncomputable def trivialAuxSTConnScheme {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (f : ℕ) :
    STConnLabelingScheme (auxTerminalGraph G U) f := by
  classical
  let e : Option (Fin n) ≃ Fin (n + 1) := equivOptionFin n
  let H : SimpleGraph (Fin (n + 1)) := (auxTerminalGraph G U).map e.toEmbedding
  let iso : auxTerminalGraph G U ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply, e.injective.eq_iff]
        constructor
        · rintro ⟨a', b', hab, rfl, rfl⟩
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  exact (trivialSTConnScheme H f).comapIso iso

end AuxTerminalGraph

/-! ### Edge-Subdivision Reduction for Mixed Vertex and Edge Faults -/

section SubdivisionGraph

variable {V : Type*} [Fintype V]

/-- Edge-subdivision graph `G'` on `V ⊕ G.edgeFinset` (`main.tex:271-274`): each edge
`e = {u, v}` of `G` is replaced by a degree-2 vertex `Sum.inr e` adjacent to `Sum.inl u` and
`Sum.inl v`. -/
def subdivisionGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V ⊕ G.edgeFinset) where
  Adj
    | Sum.inl u, Sum.inr e => u ∈ e.val
    | Sum.inr e, Sum.inl u => u ∈ e.val
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | e) (v | e') h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | e) h
    · exact h
    · exact h⟩

/-- Adjacency in `subdivisionGraph` between a vertex and an edge-vertex. -/
@[simp]
theorem subdivisionGraph_adj_inl_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (e : G.edgeFinset) :
    (subdivisionGraph G).Adj (Sum.inl u) (Sum.inr e) ↔ u ∈ e.val :=
  Iff.rfl

/-- Adjacency in `subdivisionGraph` between an edge-vertex and a vertex. -/
@[simp]
theorem subdivisionGraph_adj_inr_inl (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeFinset) (u : V) :
    (subdivisionGraph G).Adj (Sum.inr e) (Sum.inl u) ↔ u ∈ e.val :=
  Iff.rfl

/-- No two original vertices are directly adjacent in `subdivisionGraph`. -/
@[simp]
theorem subdivisionGraph_adj_inl_inl (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ¬ (subdivisionGraph G).Adj (Sum.inl u) (Sum.inl v) :=
  not_false

/-- No two edge-vertices are directly adjacent in `subdivisionGraph`. -/
@[simp]
theorem subdivisionGraph_adj_inr_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (e₁ e₂ : G.edgeFinset) :
    ¬ (subdivisionGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) :=
  not_false

/-- Decidable adjacency for `subdivisionGraph`. -/
instance instDecidableRelSubdivisionGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (subdivisionGraph G).Adj := fun a b ↦
  match a, b with
  | Sum.inl u, Sum.inr e =>
    decidable_of_iff (u ∈ e.val) (subdivisionGraph_adj_inl_inr G u e).symm
  | Sum.inr e, Sum.inl u =>
    decidable_of_iff (u ∈ e.val) (subdivisionGraph_adj_inr_inl G e u).symm
  | Sum.inl u, Sum.inl v => isFalse (subdivisionGraph_adj_inl_inl G u v)
  | Sum.inr e₁, Sum.inr e₂ => isFalse (subdivisionGraph_adj_inr_inr G e₁ e₂)

omit [Fintype V] in
/-- If two distinct vertices `u ≠ v` both belong to `e : Sym2 V`, then `e = s(u, v)`. -/
private theorem sym2_eq_of_mem_of_mem_of_ne {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim

/-- Exact reachability equivalence (`main.tex:271-274`): original vertices `u` and `v` are
connected in `G` avoiding vertex faults `F_V` and edge faults `F_E` iff `Sum.inl u` and
`Sum.inl v` are connected in `subdivisionGraph G` avoiding `F_V ∪ F_E`. -/
theorem reachableAvoid_subdivisionGraph_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F_V : Finset V) (F_E : Finset G.edgeFinset) (u v : V) :
    ReachableAvoid (subdivisionGraph G)
        (F_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F_E.map ⟨Sum.inr, Sum.inr_injective⟩)
        (Sum.inl u) (Sum.inl v) ↔
      ReachableAvoidMixed G F_V (F_E.image Subtype.val) u v := by
  let F : Finset (V ⊕ G.edgeFinset) :=
    F_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F_E.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmem_inl : ∀ x : V, Sum.inl x ∈ F ↔ x ∈ F_V := by
    intro x
    simp [F, Finset.mem_union, Finset.mem_map]
  have hmem_inr : ∀ e : G.edgeFinset, Sum.inr e ∈ F ↔ e ∈ F_E := by
    intro e
    simp [F, Finset.mem_union, Finset.mem_map]
  constructor
  · intro h
    obtain ⟨p, hpF⟩ := reachableAvoid_iff.mp h
    have hmain : ∀ m : ℕ, ∀ {a b : V} (r : (subdivisionGraph G).Walk (Sum.inl a) (Sum.inl b)),
        r.length ≤ m → (∀ z ∈ r.support, z ∉ F) →
        ReachableAvoidMixed G F_V (F_E.image Subtype.val) a b := by
      intro m
      induction m with
      | zero =>
        intro a b r hlen hrF
        cases r with
        | nil =>
          refine reachableAvoidMixed_iff.mpr ⟨Walk.nil, ?_, by simp⟩
          intro x hx
          simp only [Walk.support_nil, List.mem_singleton] at hx
          subst x
          exact (hmem_inl a).not.mp (hrF (Sum.inl a) (by simp))
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro a b r hlen hrF
        cases r with
        | nil =>
          refine reachableAvoidMixed_iff.mpr ⟨Walk.nil, ?_, by simp⟩
          intro x hx
          simp only [Walk.support_nil, List.mem_singleton] at hx
          subst x
          exact (hmem_inl a).not.mp (hrF (Sum.inl a) (by simp))
        | @cons _ w _ hadj₁ rest =>
          cases w with
          | inl c => exact (subdivisionGraph_adj_inl_inl G a c hadj₁).elim
          | inr e =>
            cases rest with
            | @cons _ z _ hadj₂ rest' =>
              cases z with
              | inr e' => exact (subdivisionGraph_adj_inr_inr G e e' hadj₂).elim
              | inl c =>
                have hlen' : rest'.length ≤ m := by
                  simp only [Walk.length_cons] at hlen
                  omega
                have hrestF : ∀ x ∈ rest'.support, x ∉ F := fun x hx ↦
                  hrF x (by simp [hx])
                have hcb : ReachableAvoidMixed G F_V (F_E.image Subtype.val) c b :=
                  ih rest' hlen' hrestF
                by_cases hac : a = c
                · exact hac ▸ hcb
                · have hae : a ∈ e.val := hadj₁
                  have hce : c ∈ e.val := hadj₂
                  have heq : e.val = s(a, c) := sym2_eq_of_mem_of_mem_of_ne hae hce hac
                  have hadjG : G.Adj a c := by
                    have hmemE : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.prop
                    rw [heq] at hmemE
                    exact G.mem_edgeSet.mp hmemE
                  have haF : a ∉ F_V := (hmem_inl a).not.mp (hrF (Sum.inl a) (by simp))
                  have heF : e ∉ F_E := (hmem_inr e).not.mp (hrF (Sum.inr e) (by simp))
                  have hse_not : s(a, c) ∉ F_E.image Subtype.val := by
                    rw [Finset.mem_image]
                    rintro ⟨e', he', he'eq⟩
                    apply heF
                    have : e' = e := Subtype.ext (he'eq.trans heq.symm)
                    exact this ▸ he'
                  obtain ⟨q, hqV, hqE⟩ := reachableAvoidMixed_iff.mp hcb
                  refine reachableAvoidMixed_iff.mpr ⟨Walk.cons hadjG q, ?_, ?_⟩
                  · intro x hx
                    simp only [Walk.support_cons, List.mem_cons] at hx
                    rcases hx with rfl | hxq
                    · exact haF
                    · exact hqV x hxq
                  · intro e' he'
                    simp only [Walk.edges_cons, List.mem_cons] at he'
                    rcases he' with rfl | he'q
                    · exact hse_not
                    · exact hqE e' he'q
    exact hmain p.length p le_rfl hpF
  · intro h
    obtain ⟨p, hpV, hpE⟩ := reachableAvoidMixed_iff.mp h
    clear h
    induction p with
    | @nil a =>
      have haF : Sum.inl a ∉ F := (hmem_inl a).not.mpr (hpV a (by simp))
      exact ReachableAvoid.refl haF
    | @cons a c b hadj rest ih =>
      have haF : Sum.inl a ∉ F := (hmem_inl a).not.mpr (hpV a (by simp))
      have hcF : Sum.inl c ∉ F := (hmem_inl c).not.mpr (hpV c (by simp))
      let e : G.edgeFinset := ⟨s(a, c), G.mem_edgeFinset.mpr hadj⟩
      have heF : Sum.inr e ∉ F := by
        rw [hmem_inr]
        intro heFE
        exact hpE s(a, c) (by simp) (Finset.mem_image.mpr ⟨e, heFE, rfl⟩)
      have hstep1 : ReachableAvoid (subdivisionGraph G) F (Sum.inl a) (Sum.inr e) :=
        ReachableAvoid.of_adj ((subdivisionGraph_adj_inl_inr G a e).mpr (by simp [e])) haF heF
      have hstep2 : ReachableAvoid (subdivisionGraph G) F (Sum.inr e) (Sum.inl c) :=
        ReachableAvoid.of_adj ((subdivisionGraph_adj_inr_inl G e c).mpr (by simp [e])) heF hcF
      exact (hstep1.trans hstep2).trans
        (ih (fun x hx ↦ hpV x (by simp [hx])) (fun e' he' ↦ hpE e' (by simp [he'])))

/-- Exact Steiner-cut equivalence for `subdivisionGraph G` (`main.tex:271-274`). -/
theorem isSteinerCut_subdivisionGraph_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U F_V : Finset V) (F_E : Finset G.edgeFinset) :
    IsSteinerCut (subdivisionGraph G) (U.map ⟨Sum.inl, Sum.inl_injective⟩)
        (F_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F_E.map ⟨Sum.inr, Sum.inr_injective⟩) ↔
      IsMixedSteinerCut G U F_V (F_E.image Subtype.val) := by
  let F : Finset (V ⊕ G.edgeFinset) :=
    F_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F_E.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmem_inl : ∀ x : V, Sum.inl x ∈ F ↔ x ∈ F_V := by
    intro x
    simp [F, Finset.mem_union, Finset.mem_map]
  rw [isSteinerCut_iff, separates_iff, isMixedSteinerCut_iff]
  constructor
  · rintro ⟨w₁, hw₁, hw₁F, w₂, hw₂, hw₂F, hnr⟩
    rw [Finset.mem_map] at hw₁ hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := hw₂
    refine ⟨u₁, hu₁, (hmem_inl u₁).not.mp hw₁F, u₂, hu₂, (hmem_inl u₂).not.mp hw₂F, ?_⟩
    intro hr
    exact hnr ((reachableAvoid_subdivisionGraph_iff G F_V F_E u₁ u₂).mpr hr)
  · rintro ⟨u₁, hu₁, hu₁F, u₂, hu₂, hu₂F, hnr⟩
    refine ⟨Sum.inl u₁, Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩, (hmem_inl u₁).not.mpr hu₁F,
      Sum.inl u₂, Finset.mem_map.mpr ⟨u₂, hu₂, rfl⟩, (hmem_inl u₂).not.mpr hu₂F, ?_⟩
    intro hr
    exact hnr ((reachableAvoid_subdivisionGraph_iff G F_V F_E u₁ u₂).mp hr)

/-- Mixed vertex and edge fault reduction (`main.tex:271-274`): any vertex-fault-tolerant Steiner
connectivity labeling scheme on `subdivisionGraph G` with terminal set `U.map Sum.inl` yields a
mixed vertex+edge fault-tolerant Steiner connectivity labeling scheme for `(G, U)` with identical
maximum label length. -/
def mixedFaultSchemeOfVertexScheme [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (f : ℕ)
    (scheme : SteinerConnLabelingScheme (subdivisionGraph G)
      (U.map ⟨Sum.inl, Sum.inl_injective⟩) f) :
    MixedFaultSteinerLabelingScheme G U f where
  vLabel v := scheme.label (Sum.inl v)
  eLabel e := scheme.label (Sum.inr e)
  query := scheme.query
  maxLen := scheme.maxLen
  vLabel_length_le v := scheme.label_length_le (Sum.inl v)
  eLabel_length_le e := scheme.label_length_le (Sum.inr e)
  correct F_V F_E hne hcard := by
    let F_V' : Finset (V ⊕ G.edgeFinset) := F_V.map ⟨Sum.inl, Sum.inl_injective⟩
    let F_E' : Finset (V ⊕ G.edgeFinset) := F_E.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint F_V' F_E' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [F_V', F_E', Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      obtain ⟨v, _, rfl⟩ := hx1
      obtain ⟨e, _, h⟩ := hx2
      exact Sum.inl_ne_inr h.symm
    have hF_ne : (F_V' ∪ F_E').Nonempty := by
      rcases hne with hv | he
      · exact hv.map.mono Finset.subset_union_left
      · exact he.map.mono Finset.subset_union_right
    have hF_card : (F_V' ∪ F_E').card ≤ f := by
      rw [Finset.card_union_of_disjoint hdisj]
      simpa [F_V', F_E'] using hcard
    have hval : (F_V' ∪ F_E').val = F_V'.val + F_E'.val := by
      rw [← Finset.disjUnion_eq_union F_V' F_E' hdisj]
      rfl
    have hmult : (F_V' ∪ F_E').val.map scheme.label =
        F_V.val.map (fun v ↦ scheme.label (Sum.inl v)) +
          F_E.val.map (fun e ↦ scheme.label (Sum.inr e)) := by
      rw [hval, Multiset.map_add]
      simp [F_V', F_E', Finset.map_val, Multiset.map_map]
    rw [← hmult, scheme.correct (F_V' ∪ F_E') hF_ne hF_card]
    exact isSteinerCut_subdivisionGraph_iff G U F_V F_E

/-- `mixedFaultSchemeOfVertexScheme` preserves `maxLen`. -/
theorem mixedFaultSchemeOfVertexScheme_maxLen [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (f : ℕ)
    (scheme : SteinerConnLabelingScheme (subdivisionGraph G)
      (U.map ⟨Sum.inl, Sum.inl_injective⟩) f) :
    (mixedFaultSchemeOfVertexScheme G U f scheme).maxLen = scheme.maxLen := by
  rfl

/-- The number of vertices in `subdivisionGraph G` is at most `n + n^2` (`main.tex:273`). -/
theorem card_subdivisionGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (V ⊕ G.edgeFinset) ≤ Fintype.card V + Fintype.card V * Fintype.card V := by
  classical
  rw [Fintype.card_sum, Fintype.card_coe]
  have hedge : G.edgeFinset.card ≤ Fintype.card (V × V) := by
    have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := fun e ↦ by
      induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
    have hcard_sym2 : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) :=
      Fintype.card_le_of_surjective _ hsurj
    exact (Finset.card_le_univ G.edgeFinset).trans hcard_sym2
  rw [Fintype.card_prod] at hedge
  omega

end SubdivisionGraph

end Papers.arxiv_2506_23215

end
