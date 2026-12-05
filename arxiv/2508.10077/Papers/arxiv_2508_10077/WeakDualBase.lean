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
public import Papers.arxiv_2508_10077.WeightedTreesAndCycles
public import Papers.arxiv_2508_10077.OuterplanarCycles
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Intrinsic Interior Faces, Weak Dual Trees, and Chord-Splitting Induction

Formalizes the intrinsic interior-face structure, weak dual graph $G^w$, and Proposition 3.2 of
`arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with bounded faces" by Peter
Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under standard Lean axioms.

## Main declarations

- **Intrinsic interior faces and weak dual**:
  `IsInteriorFace`, `InteriorFace`, `InteriorFace.congrEquiv`, `weakDual`, `weakDual_congr`.
- **Non-crossing facial structure**:
  `InteriorFace.orderEmb`, `InteriorFace.comap_orderEmb_eq_cycleGraph`,
  `InteriorFace.not_exists_mem_Ioo_and_outside`.
- **Proposition 3.2 (`prop:dual-is-a-tree`) and face-length sum**:
  `existsUnique_interiorFace_boundaryEdge`, `weakDual_isTree_of_isNoncrossingInterval`,
  `sum_interiorFace_card_sub_two_of_isNoncrossingInterval`, `weakDual_isTree`,
  `sum_interiorFace_card_sub_two`, `exists_adj_weakDual_bridgeReachSet_sum_of_chord`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Intrinsic Interior Faces and Weak Dual -/

section InteriorFaces

variable {V W : Type*}

private def cycleGraphIsoOfEq {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h
  exact Iso.refl

/-- A finite vertex subset `S` forms an *interior face* of `G` if `3 ≤ S.card` and `G.induce S`
is isomorphic to `cycleGraph S.card`. -/
@[expose] def IsInteriorFace (G : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card)

lemma isInteriorFace_def (G : SimpleGraph V) (S : Finset V) :
    IsInteriorFace G S =
      (3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card)) := rfl

@[simp]
lemma isInteriorFace_iff (G : SimpleGraph V) (S : Finset V) :
    IsInteriorFace G S ↔
      3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card) := Iff.rfl

/-- Graph isomorphisms preserve `IsInteriorFace`. -/
theorem IsInteriorFace.congr {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V}
    (h : IsInteriorFace G S) (e : G ≃g H) :
    IsInteriorFace H (S.map e.toEquiv.toEmbedding) := by
  refine ⟨by simpa using h.1, ?_⟩
  obtain ⟨φ⟩ := h.2
  let ψ : H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) ≃g
      G.induce (S : Set V) :=
    { toFun := fun w ↦ ⟨e.symm w.1, by
        have hw := Finset.mem_coe.mp w.2
        rw [Finset.mem_map] at hw
        obtain ⟨v, hv, hvw⟩ := hw
        simpa [← hvw] using hv⟩
      invFun := fun v ↦
        ⟨e v.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩)⟩
      left_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      right_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      map_rel_iff' := @fun w₁ w₂ ↦ by
        change G.Adj (e.symm w₁.1) (e.symm w₂.1) ↔ H.Adj w₁.1 w₂.1
        exact e.symm.map_rel_iff }
  exact ⟨ψ.trans (φ.trans (cycleGraphIsoOfEq (Finset.card_map _).symm))⟩

/-- Type of interior faces of `G`. -/
@[expose] def InteriorFace (G : SimpleGraph V) : Type _ :=
  { S : Finset V // IsInteriorFace G S }

lemma InteriorFace.ext {G : SimpleGraph V} {F₁ F₂ : InteriorFace G} (h : F₁.1 = F₂.1) :
    F₁ = F₂ :=
  Subtype.ext h

lemma InteriorFace.ext_iff {G : SimpleGraph V} {F₁ F₂ : InteriorFace G} :
    F₁ = F₂ ↔ F₁.1 = F₂.1 :=
  Subtype.ext_iff

noncomputable instance instFintypeInteriorFace [Fintype V] (G : SimpleGraph V) :
    Fintype (InteriorFace G) :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (IsInteriorFace G)
  Subtype.fintype (IsInteriorFace G)

instance instDecidableEqInteriorFace [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (InteriorFace G) :=
  inferInstanceAs (DecidableEq { S : Finset V // IsInteriorFace G S })

/-- Graph isomorphisms induce bijections on `InteriorFace`. -/
@[expose] def InteriorFace.congrEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    InteriorFace G ≃ InteriorFace H where
  toFun F := ⟨F.1.map e.toEquiv.toEmbedding, F.2.congr e⟩
  invFun F := ⟨F.1.map e.symm.toEquiv.toEmbedding, F.2.congr e.symm⟩
  left_inv F := InteriorFace.ext <| by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyx⟩ ↦ ?_,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    exact ((e.symm_apply_apply z).symm.trans ((congrArg e.symm hyz).trans hyx)) ▸ hz
  right_inv F := InteriorFace.ext <| by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyx⟩ ↦ ?_,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
    exact ((e.apply_symm_apply z).symm.trans ((congrArg e hyz).trans hyx)) ▸ hz

@[simp]
lemma InteriorFace.congrEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : InteriorFace G) :
    (InteriorFace.congrEquiv e F).1 = F.1.map e.toEquiv.toEmbedding := rfl

@[simp]
lemma InteriorFace.congrEquiv_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : InteriorFace H) :
    ((InteriorFace.congrEquiv e).symm F).1 = F.1.map e.symm.toEquiv.toEmbedding := rfl

/-- The *weak dual* `weakDual G` of a graph `G` has the interior faces of `G` as vertices, with
two distinct faces adjacent iff they share an edge of `G`. -/
@[expose] def weakDual (G : SimpleGraph V) : SimpleGraph (InteriorFace G) where
  Adj F₁ F₂ := F₁ ≠ F₂ ∧ ∃ u ∈ F₁.1, u ∈ F₂.1 ∧ ∃ v ∈ F₁.1, v ∈ F₂.1 ∧ u ≠ v ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu₁, hu₂, v, hv₁, hv₂, huv, hadj⟩ ↦
    ⟨hne.symm, v, hv₂, hv₁, u, hu₂, hu₁, huv.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma weakDual_adj {G : SimpleGraph V} {F₁ F₂ : InteriorFace G} :
    (weakDual G).Adj F₁ F₂ ↔
      F₁ ≠ F₂ ∧ ∃ u ∈ F₁.1, u ∈ F₂.1 ∧ ∃ v ∈ F₁.1, v ∈ F₂.1 ∧ u ≠ v ∧ G.Adj u v :=
  Iff.rfl

lemma weakDual_adj_iff_inter [DecidableEq V] {G : SimpleGraph V} {F₁ F₂ : InteriorFace G} :
    (weakDual G).Adj F₁ F₂ ↔
      F₁ ≠ F₂ ∧ ∃ u ∈ F₁.1 ∩ F₂.1, ∃ v ∈ F₁.1 ∩ F₂.1, u ≠ v ∧ G.Adj u v := by
  simp only [weakDual_adj, Finset.mem_inter]
  constructor
  · rintro ⟨hne, u, hu₁, hu₂, v, hv₁, hv₂, huv, hadj⟩
    exact ⟨hne, u, ⟨hu₁, hu₂⟩, v, ⟨hv₁, hv₂⟩, huv, hadj⟩
  · rintro ⟨hne, u, ⟨hu₁, hu₂⟩, v, ⟨hv₁, hv₂⟩, huv, hadj⟩
    exact ⟨hne, u, hu₁, hu₂, v, hv₁, hv₂, huv, hadj⟩

/-- Graph isomorphisms induce isomorphisms of weak duals. -/
@[expose] def weakDual_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    weakDual G ≃g weakDual H where
  toEquiv := InteriorFace.congrEquiv e
  map_rel_iff' := @fun F₁ F₂ ↦ by
    simp only [weakDual_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      InteriorFace.congrEquiv_apply, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨hne, u', ⟨u, hu₁, rfl⟩, ⟨u₂, hu₂, hu_eq⟩, v', ⟨v, hv₁, rfl⟩, ⟨v₂, hv₂, hv_eq⟩,
        huv, hadj⟩
      exact ⟨hne, u, hu₁, e.injective hu_eq ▸ hu₂, v, hv₁, e.injective hv_eq ▸ hv₂,
        fun h ↦ huv (congrArg e h), e.map_rel_iff.mp hadj⟩
    · rintro ⟨hne, u, hu₁, hu₂, v, hv₁, hv₂, huv, hadj⟩
      exact ⟨hne, e u, ⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩, e v, ⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩,
        e.injective.ne huv, e.map_rel_iff.mpr hadj⟩

@[simp]
lemma weakDual_congr_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : InteriorFace G) :
    weakDual_congr e F = InteriorFace.congrEquiv e F := rfl

end InteriorFaces

/-! ### Non-Crossing Structure of Interior Faces -/

section NoncrossingFaceStructure

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt hk

private lemma cycleGraph_induce_compl_preconnected {k : ℕ} (hk : 3 ≤ k) (u v : Fin k)
    (huv : u = v ∨ (cycleGraph k).Adj u v) :
    ((cycleGraph k).induce ({u, v}ᶜ : Set (Fin k))).Preconnected := by
  have : NeZero k := ⟨by omega⟩
  have h1k : (1 : Fin k).val = 1 := fin_val_one (by omega)
  have hstep_adj : ∀ {a b : Fin k},
      (a = b ∨ b = a + 1) → ((cycleGraph k).induce ({a, b}ᶜ : Set (Fin k))).Preconnected := by
    intro a b hab
    let d₀ : ℕ := if a = b then 1 else 2
    have hd₀_lt : d₀ < k := by dsimp [d₀]; split_ifs <;> omega
    have hnot_mem : ∀ (d : ℕ) (hd0 : d₀ ≤ d) (hd : d < k),
        a + ⟨d, by omega⟩ ∉ ({a, b} : Set (Fin k)) := by
      intro d hd0 hd hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · have h0' : a + ⟨d, by omega⟩ = a + 0 := h0.trans (add_zero a).symm
        have h0'' := congrArg Fin.val (add_left_cancel h0')
        rw [Fin.val_zero] at h0''
        dsimp [d₀] at hd0 h0''
        split_ifs at hd0 <;> omega
      · rcases hab with rfl | rfl
        · have h0' : a + ⟨d, by omega⟩ = a + 0 := h1.trans (add_zero a).symm
          have h0'' := congrArg Fin.val (add_left_cancel h0')
          rw [Fin.val_zero] at h0''
          dsimp [d₀] at hd0 h0''
          split_ifs at hd0 <;> omega
        · have h1' := congrArg Fin.val (add_left_cancel h1)
          rw [h1k] at h1'
          dsimp [d₀] at hd0 h1'
          rw [ite_eq_right_iff.mpr fun heq ↦ by
            have h01 : (0 : Fin k) = 1 := add_left_cancel ((add_zero a).trans heq)
            have h01' := congrArg Fin.val h01
            rw [Fin.val_zero, h1k] at h01'
            omega] at hd0
          omega
    let base : ↑({a, b}ᶜ : Set (Fin k)) := ⟨a + ⟨d₀, hd₀_lt⟩, hnot_mem d₀ le_rfl hd₀_lt⟩
    have hreach_base : ∀ m (hm : d₀ + m < k),
        ((cycleGraph k).induce ({a, b}ᶜ : Set (Fin k))).Reachable base
          ⟨a + ⟨d₀ + m, hm⟩, hnot_mem (d₀ + m) (by omega) hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact Reachable.refl base
      | succ m ih =>
        intro hm
        refine (ih (by omega)).trans (Adj.reachable ?_)
        change (cycleGraph k).Adj (a + ⟨d₀ + m, by omega⟩) (a + ⟨d₀ + (m + 1), hm⟩)
        have hsucc : a + ⟨d₀ + (m + 1), hm⟩ = (a + ⟨d₀ + m, by omega⟩) + 1 := by
          rw [add_assoc]; congr 1; apply Fin.ext
          rw [Fin.val_add, h1k]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsucc]
        exact TauCeti.cycleGraph_adj_add_one hk _
    intro x y
    have hsub_reach : ∀ z : ↑({a, b}ᶜ : Set (Fin k)),
        ((cycleGraph k).induce ({a, b}ᶜ : Set (Fin k))).Reachable base z := by
      intro z
      have hz := z.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
      have hne0 : (z.1 - a).val ≠ 0 := fun h0 ↦ hz.1 ((sub_eq_zero.mp (Fin.ext h0)))
      have hge : d₀ ≤ (z.1 - a).val := by
        dsimp [d₀]
        split_ifs with heq
        · omega
        · have hne1 : (z.1 - a).val ≠ 1 := fun h1 ↦ hz.2 <| by
            rcases hab with rfl | rfl
            · exact (heq rfl).elim
            · rw [← sub_eq_iff_eq_add']; exact Fin.ext (h1.trans h1k.symm)
          omega
      have hlt : (z.1 - a).val < k := (z.1 - a).isLt
      have hsum_lt : d₀ + ((z.1 - a).val - d₀) < k := by omega
      have hsum_ge : d₀ ≤ d₀ + ((z.1 - a).val - d₀) := Nat.le_add_right _ _
      have hz_eq : z =
          ⟨a + ⟨d₀ + ((z.1 - a).val - d₀), hsum_lt⟩, hnot_mem _ hsum_ge hsum_lt⟩ := by
        apply Subtype.ext; apply Fin.ext
        change z.1.val = (a.val + (d₀ + ((z.1 - a).val - d₀))) % k
        rw [show d₀ + ((z.1 - a).val - d₀) = (z.1 - a).val by omega]
        by_cases haz : a.val ≤ z.1.val
        · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr haz),
            show a.val + (z.1.val - a.val) = z.1.val by omega, Nat.mod_eq_of_lt z.1.isLt]
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)),
            show a.val + (k + z.1.val - a.val) = z.1.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt z.1.isLt]
      rw [hz_eq]
      exact hreach_base ((z.1 - a).val - d₀) hsum_lt
    exact (hsub_reach x).symm.trans (hsub_reach y)
  rcases huv with rfl | hadj
  · exact hstep_adj (Or.inl rfl)
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · exact hstep_adj (Or.inr h)
    · have heq : ({u, v}ᶜ : Set (Fin k)) = ({v, u}ᶜ : Set (Fin k)) := by ext x; simp [or_comm]
      rw [heq]
      exact hstep_adj (Or.inr h)

private lemma cycleGraph_induce_compl_set_preconnected {k : ℕ} (hk : 3 ≤ k) (S : Set (Fin k))
    (hS : S = ∅ ∨ (∃ u, S = {u, u}) ∨ (∃ u v, (cycleGraph k).Adj u v ∧ S = {u, v})) :
    ((cycleGraph k).induce Sᶜ).Preconnected := by
  rcases hS with rfl | ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩
  · have hconn := connected_cycleGraph (by omega : 1 ≤ k)
    intro x y
    obtain ⟨W⟩ := hconn.preconnected x.1 y.1
    exact ⟨W.induce _ fun z _ ↦ Set.mem_compl (Set.notMem_empty z)⟩
  · exact cycleGraph_induce_compl_preconnected hk u u (Or.inl rfl)
  · exact cycleGraph_induce_compl_preconnected hk u v (Or.inr huv)

/-- Canonical increasing enumeration of the vertices of an interior face of a graph on `Fin n`. -/
@[expose] def InteriorFace.orderEmb {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H) :
    Fin F.1.card ↪o Fin n :=
  F.1.orderEmbOfFin rfl

lemma InteriorFace.orderEmb_mem {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    (i : Fin F.1.card) : F.orderEmb i ∈ F.1 :=
  F.1.orderEmbOfFin_mem rfl i

lemma InteriorFace.exists_orderEmb_eq {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    {x : Fin n} (hx : x ∈ F.1) : ∃ i : Fin F.1.card, F.orderEmb i = x := by
  let iso := F.1.orderIsoOfFin rfl
  refine ⟨iso.symm ⟨x, hx⟩, ?_⟩
  dsimp [InteriorFace.orderEmb]
  rw [← Finset.coe_orderIsoOfFin_apply F.1 rfl (iso.symm ⟨x, hx⟩), iso.apply_symm_apply]

/-- In a non-crossing graph `H` on `Fin n`, pulling `H` back along the increasing enumeration of
any interior face `F` yields `cycleGraph F.1.card`. -/
theorem InteriorFace.comap_orderEmb_eq_cycleGraph {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) :
    H.comap F.orderEmb.toEmbedding = cycleGraph F.1.card := by
  let iso : H.comap F.orderEmb.toEmbedding ≃g H.induce (F.1 : Set (Fin n)) :=
    { toEquiv :=
        { toFun := fun i ↦ ⟨F.orderEmb i, F.orderEmb_mem i⟩
          invFun := fun x ↦ (F.1.orderIsoOfFin rfl).symm x
          left_inv := fun i ↦ by
            apply (F.1.orderIsoOfFin rfl).injective
            rw [(F.1.orderIsoOfFin rfl).apply_symm_apply]
            dsimp [InteriorFace.orderEmb]
            exact Subtype.ext (Finset.coe_orderIsoOfFin_apply F.1 rfl i).symm
          right_inv := fun x ↦ by
            apply Subtype.ext
            dsimp [InteriorFace.orderEmb]
            rw [← Finset.coe_orderIsoOfFin_apply F.1 rfl ((F.1.orderIsoOfFin rfl).symm x)]
            exact congrArg Subtype.val ((F.1.orderIsoOfFin rfl).apply_symm_apply x) }
      map_rel_iff' := Iff.rfl }
  exact eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph (hNC.comap_orderEmb F.orderEmb)
    ⟨iso.trans F.2.2.some⟩

lemma InteriorFace.adj_orderEmb_iff {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (i j : Fin F.1.card) :
    H.Adj (F.orderEmb i) (F.orderEmb j) ↔ (cycleGraph F.1.card).Adj i j := by
  rw [← F.comap_orderEmb_eq_cycleGraph hNC]
  rfl

/-- In a non-crossing graph `H`, consecutive vertices along `F.orderEmb` (cyclically) are adjacent
in `H`. -/
theorem InteriorFace.adj_orderEmb_succ {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (i : Fin F.1.card) :
    H.Adj (F.orderEmb i)
      (F.orderEmb ⟨(i.val + 1) % F.1.card, Nat.mod_lt _ (by have := F.2.1; omega)⟩) := by
  rw [F.adj_orderEmb_iff hNC]
  have h3 : 3 ≤ F.1.card := F.2.1
  have : NeZero F.1.card := ⟨by omega⟩
  have hsucc : i + 1 = ⟨(i.val + 1) % F.1.card, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, fin_val_one (by omega)]
  rw [← hsucc]
  exact TauCeti.cycleGraph_adj_add_one h3 i

/-- In a non-crossing graph `H`, no interior face can contain both a vertex strictly in `(p, q)`
and a vertex strictly outside `[p, q]` for an edge `p ~ q` (`p < q`). -/
theorem InteriorFace.not_exists_mem_Ioo_and_outside {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) {p q : Fin n} (hpq : p < q) (hadj : H.Adj p q)
    (F : InteriorFace H) {x y : Fin n} (hx : x ∈ F.1) (hy : y ∈ F.1)
    (hx_out : x < p ∨ q < x) (hy_in : p < y ∧ y < q) : False := by
  have h3 : 3 ≤ F.1.card := F.2.1
  have hcyc := F.comap_orderEmb_eq_cycleGraph hNC
  obtain ⟨ix, rfl⟩ := F.exists_orderEmb_eq hx
  obtain ⟨iy, rfl⟩ := F.exists_orderEmb_eq hy
  let S : Set (Fin F.1.card) := {i | F.orderEmb i = p ∨ F.orderEmb i = q}
  have hS : S = ∅ ∨ (∃ u, S = {u, u}) ∨
      (∃ u v, (cycleGraph F.1.card).Adj u v ∧ S = {u, v}) := by
    by_cases hp : p ∈ F.1 <;> by_cases hq : q ∈ F.1
    · obtain ⟨ip, hip⟩ := F.exists_orderEmb_eq hp
      obtain ⟨iq, hiq⟩ := F.exists_orderEmb_eq hq
      have hadj_pq : (cycleGraph F.1.card).Adj ip iq := by
        rw [← hcyc]; change H.Adj (F.orderEmb ip) (F.orderEmb iq); rwa [hip, hiq]
      refine Or.inr (Or.inr ⟨ip, iq, hadj_pq, ?_⟩)
      ext i; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hip, ← hiq, F.orderEmb.injective.eq_iff, F.orderEmb.injective.eq_iff]
    · obtain ⟨ip, hip⟩ := F.exists_orderEmb_eq hp
      refine Or.inr (Or.inl ⟨ip, ?_⟩)
      ext i; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hip, F.orderEmb.injective.eq_iff]
      exact ⟨fun h ↦ h.elim (fun heq ↦ Or.inl heq) (fun heq ↦ absurd (heq ▸ F.orderEmb_mem i) hq),
        fun h ↦ Or.inl (h.elim id id)⟩
    · obtain ⟨iq, hiq⟩ := F.exists_orderEmb_eq hq
      refine Or.inr (Or.inl ⟨iq, ?_⟩)
      ext i; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hiq, F.orderEmb.injective.eq_iff]
      exact ⟨fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ F.orderEmb_mem i) hp) (fun heq ↦ Or.inl heq),
        fun h ↦ Or.inr (h.elim id id)⟩
    · refine Or.inl ?_
      ext i; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (h | h)
      · exact hp (h ▸ F.orderEmb_mem i)
      · exact hq (h ▸ F.orderEmb_mem i)
  have hix : ix ∈ Sᶜ := fun h ↦ by
    rcases h with h | h
    · rw [h] at hx_out; exact hx_out.elim (lt_irrefl p) (fun hlt ↦ lt_asymm hpq hlt)
    · rw [h] at hx_out; exact hx_out.elim (fun hlt ↦ lt_asymm hpq hlt) (lt_irrefl q)
  have hiy : iy ∈ Sᶜ := fun h ↦ by
    rcases h with h | h
    · rw [h] at hy_in; exact lt_irrefl p hy_in.1
    · rw [h] at hy_in; exact lt_irrefl q hy_in.2
  obtain ⟨W⟩ := cycleGraph_induce_compl_set_preconnected h3 S hS ⟨ix, hix⟩ ⟨iy, hiy⟩
  let f : (cycleGraph F.1.card).induce Sᶜ →g H :=
    { toFun := fun z ↦ F.orderEmb z.1
      map_rel' := @fun a b hab ↦ by
        change (H.comap F.orderEmb.toEmbedding).Adj a.1 b.1; rw [hcyc]; exact hab }
  let W' : H.Walk (F.orderEmb ix) (F.orderEmb iy) := W.map f
  have hpW : p ∉ W'.support := by
    rw [Walk.support_map, List.mem_map]; rintro ⟨z, _, hz⟩; exact z.2 (Or.inl hz)
  have hqW : q ∉ W'.support := by
    rw [Walk.support_map, List.mem_map]; rintro ⟨z, _, hz⟩; exact z.2 (Or.inr hz)
  have hy' := (hasNoncrossingEdges_mem_Ioo_of_walk hNC hpq hadj W' hpW hqW).mpr hy_in
  exact hx_out.elim (fun h ↦ lt_asymm h hy'.1) (fun h ↦ lt_asymm h hy'.2)

/-- For any edge `p ~ q` (`p < q`) of a non-crossing graph `H`, every interior face lies entirely
inside `[p, q]` or entirely inside `[0, p] ∪ [q, n - 1]`. -/
theorem InteriorFace.subset_left_or_right_of_edge {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) {p q : Fin n} (hpq : p < q) (hadj : H.Adj p q)
    (F : InteriorFace H) :
    (∀ x ∈ F.1, p ≤ x ∧ x ≤ q) ∨ (∀ x ∈ F.1, x ≤ p ∨ q ≤ x) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨x, hxF, hx⟩, ⟨y, hyF, hy⟩⟩
  have hx_out : x < p ∨ q < x := by
    rcases lt_or_ge x p with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (hx hle)
  exact F.not_exists_mem_Ioo_and_outside hNC hpq hadj hxF hyF hx_out hy

end NoncrossingFaceStructure

/-! ### Two-Tree Bridge Gluing and Chord Splitting -/

section BridgeJoinAndChordSplit

/-- Disjoint union of two graphs `T₁` and `T₂` joined by a single bridge edge `(Sum.inl r₁,
Sum.inr r₂)`. -/
@[expose] def bridgeJoinGraph {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) :=
  T₁.sum T₂ ⊔ SimpleGraph.fromEdgeSet {s(Sum.inl r₁, Sum.inr r₂)}

lemma bridgeJoinGraph_adj {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {r₁ : V₁} {r₂ : V₂} {a b : V₁ ⊕ V₂} :
    (bridgeJoinGraph T₁ T₂ r₁ r₂).Adj a b ↔
      (T₁.sum T₂).Adj a b ∨ s(a, b) = s(Sum.inl r₁, Sum.inr r₂) := by
  simp only [bridgeJoinGraph, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq]
  constructor
  · rintro (h | ⟨heq, _⟩)
    · exact Or.inl h
    · exact Or.inr heq
  · rintro (h | heq)
    · exact Or.inl h
    · refine Or.inr ⟨heq, fun hab ↦ ?_⟩
      subst hab
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2

private lemma bridgeJoinGraph_isBridgeCut {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    (bridgeJoinGraph T₁ T₂ r₁ r₂).IsBridgeCut (Set.range Sum.inl) (Sum.inl r₁) (Sum.inr r₂) := by
  refine ⟨bridgeJoinGraph_adj.mpr (Or.inr rfl), ⟨r₁, rfl⟩, ?_, fun u v huv hu hv ↦ ?_⟩
  · rintro ⟨x, hx⟩; cases hx
  · rcases bridgeJoinGraph_adj.mp huv with hsum | heq
    · rcases u with u₁ | u₂ <;> rcases v with v₁ | v₂
      · exact False.elim (hv ⟨v₁, rfl⟩)
      · simp [SimpleGraph.sum] at hsum
      · obtain ⟨x, hx⟩ := hu; cases hx
      · obtain ⟨x, hx⟩ := hu; cases hx
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨x, hx⟩ := hu; cases hx

private lemma walk_sum_mem_of_adj {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {P : V₁ ⊕ V₂ → Prop}
    (hP : ∀ {x y}, G.Adj x y → P x → P y) {a b : V₁ ⊕ V₂} (p : G.Walk a b) (ha : P a) :
    ∀ z ∈ p.support, P z := by
  induction p with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons u v w huv q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih (hP huv ha) z hz

/-- Gluing two trees `T₁` and `T₂` along a single edge `(Sum.inl r₁, Sum.inr r₂)` produces a
tree. -/
theorem isTree_bridgeJoinGraph {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    (bridgeJoinGraph T₁ T₂ r₁ r₂).IsTree := by
  let G := bridgeJoinGraph T₁ T₂ r₁ r₂
  have hle_sum : T₁.sum T₂ ≤ G := le_sup_left
  let inlHom : T₁ →g G :=
    { toFun := Sum.inl, map_rel' := fun hadj ↦ hle_sum (by simp [SimpleGraph.sum, hadj]) }
  let inrHom : T₂ →g G :=
    { toFun := Sum.inr, map_rel' := fun hadj ↦ hle_sum (by simp [SimpleGraph.sum, hadj]) }
  have hadj_r : G.Adj (Sum.inl r₁) (Sum.inr r₂) := bridgeJoinGraph_adj.mpr (Or.inr rfl)
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl r₁⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · have to_r1 : ∀ x : V₁, G.Reachable (Sum.inl x) (Sum.inl r₁) := fun x ↦
      (hT₁.connected x r₁).map inlHom
    have to_r2 : ∀ y : V₂, G.Reachable (Sum.inr y) (Sum.inr r₂) := fun y ↦
      (hT₂.connected y r₂).map inrHom
    rcases a with x | y <;> rcases b with x' | y'
    · exact (to_r1 x).trans (to_r1 x').symm
    · exact (to_r1 x).trans (hadj_r.reachable.trans (to_r2 y').symm)
    · exact (to_r2 y).trans (hadj_r.symm.reachable.trans (to_r1 x').symm)
    · exact (to_r2 y).trans (to_r2 y').symm
  · have hbr : G.IsBridge s(Sum.inl r₁, Sum.inr r₂) :=
      (bridgeJoinGraph_isBridgeCut T₁ T₂ r₁ r₂).isBridge
    have hnot : s(Sum.inl r₁, Sum.inr r₂) ∉ c.edges := hbr.notMem_edges_of_isCycle hc
    let c₀ : (T₁.sum T₂).Walk u u := c.transfer (T₁.sum T₂) fun e he ↦ by
      rcases e with ⟨x, y⟩
      have hadjG : G.Adj x y := c.edges_subset_edgeSet he
      rcases bridgeJoinGraph_adj.mp hadjG with hsum | he0
      · exact hsum
      · exact False.elim (hnot (he0 ▸ he))
    have hc₀ : c₀.IsCycle := hc.transfer _
    rcases u with u₁ | u₂
    · have hsupp := walk_sum_mem_of_adj (G := T₁.sum T₂) (P := (· ∈ Set.range Sum.inl))
        (fun {x y} hxy hx ↦ by
          obtain ⟨x₁, rfl⟩ := hx; rcases y with y₁ | y₂
          · exact ⟨y₁, rfl⟩
          · simp [SimpleGraph.sum] at hxy)
        c₀ ⟨u₁, rfl⟩
      have hcyc_ind : (c₀.induce _ hsupp).IsCycle :=
        Walk.IsCycle.of_map (by rwa [Walk.map_induce])
      let f₁ : (T₁.sum T₂).induce (Set.range Sum.inl) →g T₁ :=
        { toFun := fun z ↦ z.2.choose
          map_rel' := @fun x y hxy ↦ by
            change (T₁.sum T₂).Adj x.1 y.1 at hxy
            rw [← x.2.choose_spec, ← y.2.choose_spec] at hxy
            simpa [SimpleGraph.sum] using hxy }
      have hf₁_inj : Function.Injective f₁ := fun x y hxy ↦
        Subtype.ext (x.2.choose_spec.symm.trans ((congrArg Sum.inl hxy).trans y.2.choose_spec))
      exact hT₁.isAcyclic _ (hcyc_ind.map hf₁_inj)
    · have hsupp := walk_sum_mem_of_adj (G := T₁.sum T₂) (P := (· ∈ Set.range Sum.inr))
        (fun {x y} hxy hx ↦ by
          obtain ⟨x₂, rfl⟩ := hx; rcases y with y₁ | y₂
          · simp [SimpleGraph.sum] at hxy
          · exact ⟨y₂, rfl⟩)
        c₀ ⟨u₂, rfl⟩
      have hcyc_ind : (c₀.induce _ hsupp).IsCycle :=
        Walk.IsCycle.of_map (by rwa [Walk.map_induce])
      let f₂ : (T₁.sum T₂).induce (Set.range Sum.inr) →g T₂ :=
        { toFun := fun z ↦ z.2.choose
          map_rel' := @fun x y hxy ↦ by
            change (T₁.sum T₂).Adj x.1 y.1 at hxy
            rw [← x.2.choose_spec, ← y.2.choose_spec] at hxy
            simpa [SimpleGraph.sum] using hxy }
      have hf₂_inj : Function.Injective f₂ := fun x y hxy ↦
        Subtype.ext (x.2.choose_spec.symm.trans ((congrArg Sum.inr hxy).trans y.2.choose_spec))
      exact hT₂.isAcyclic _ (hcyc_ind.map hf₂_inj)

private lemma isInteriorFace_map_comap {A B : Type*} {G : SimpleGraph B}
    (f : A ↪ B) {S : Finset A} (hS : IsInteriorFace (G.comap f) S) :
    IsInteriorFace G (S.map f) := by
  refine ⟨by simpa using hS.1, ?_⟩
  obtain ⟨φ⟩ := hS.2
  have hex : ∀ b : ↑((S.map f : Finset B) : Set B), ∃ a ∈ S, f a = b.1 := fun b ↦
    Finset.mem_map.mp (Finset.mem_coe.mp b.2)
  let ψ : G.induce ((S.map f : Finset B) : Set B) ≃g (G.comap f).induce (S : Set A) :=
    { toFun := fun b ↦ ⟨(hex b).choose, (hex b).choose_spec.1⟩
      invFun := fun a ↦ ⟨f a.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩
      left_inv := fun b ↦ Subtype.ext (hex b).choose_spec.2
      right_inv := fun a ↦ Subtype.ext <| f.injective
        (hex ⟨f a.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩).choose_spec.2
      map_rel_iff' := @fun b₁ b₂ ↦ by
        change G.Adj (f (hex b₁).choose) (f (hex b₂).choose) ↔ G.Adj b₁.1 b₂.1
        rw [(hex b₁).choose_spec.2, (hex b₂).choose_spec.2] }
  exact ⟨ψ.trans (φ.trans (cycleGraphIsoOfEq (Finset.card_map _).symm))⟩

private lemma isInteriorFace_preimage_comap {A B : Type*} {G : SimpleGraph B}
    (f : A ↪ B) {T : Finset B} (hsub : ∀ b ∈ T, b ∈ Set.range f)
    (hT : IsInteriorFace G T) :
    IsInteriorFace (G.comap f) (T.preimage f (f.injective.injOn)) := by
  have hmap : (T.preimage f (f.injective.injOn)).map f = T := by
    ext b
    simp only [Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hb ↦ let ⟨a, h⟩ := hsub b hb; ⟨a, h.symm ▸ hb, h⟩⟩
  have hcard : (T.preimage f (f.injective.injOn)).card = T.card := by
    rw [← Finset.card_map f, hmap]
  refine ⟨by rw [hcard]; exact hT.1, ?_⟩
  obtain ⟨φ⟩ := hT.2
  let ψ : (G.comap f).induce ((T.preimage f (f.injective.injOn) : Finset A) : Set A) ≃g
      G.induce (T : Set B) :=
    { toFun := fun a ↦ ⟨f a.1, Finset.mem_preimage.mp (Finset.mem_coe.mp a.2)⟩
      invFun := fun b ↦ ⟨(hsub b.1 b.2).choose, Finset.mem_coe.mpr <| Finset.mem_preimage.mpr <|
        (hsub b.1 b.2).choose_spec.symm ▸ b.2⟩
      left_inv := fun a ↦ Subtype.ext <| f.injective
        (hsub (f a.1) (Finset.mem_preimage.mp (Finset.mem_coe.mp a.2))).choose_spec
      right_inv := fun b ↦ Subtype.ext (hsub b.1 b.2).choose_spec
      map_rel_iff' := @fun _ _ ↦ Iff.rfl }
  exact ⟨ψ.trans (φ.trans (cycleGraphIsoOfEq hcard.symm))⟩

private def leftSplitEmb {n : ℕ} (p q : Fin n) (hpq : p.val + 2 ≤ q.val) :
    Fin (q.val - p.val + 1) ↪o Fin n :=
  finSubintervalOrderEmb (m := n) (a := p.val) (k := q.val - p.val + 1)
    (by have := q.isLt; omega)

private lemma mem_range_leftSplitEmb {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val)
    (x : Fin n) :
    x ∈ Set.range (leftSplitEmb p q hpq) ↔ p ≤ x ∧ x ≤ q := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [leftSplitEmb, Fin.le_def, finSubintervalOrderEmb_val]
    have := t.isLt
    omega
  · rintro ⟨hpx, hxq⟩
    rw [Fin.le_def] at hpx hxq
    refine ⟨⟨x.val - p.val, by omega⟩, Fin.ext ?_⟩
    simp only [leftSplitEmb, finSubintervalOrderEmb_val]
    omega

private lemma leftSplitEmb_zero {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    leftSplitEmb p q hpq ⟨0, by omega⟩ = p :=
  Fin.ext (by simp [leftSplitEmb])

private lemma leftSplitEmb_last {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    leftSplitEmb p q hpq ⟨q.val - p.val, by omega⟩ = q :=
  Fin.ext (by simp [leftSplitEmb]; omega)

private def rightSplitEmb {n : ℕ} (p q : Fin n) (hpq : p.val + 2 ≤ q.val) :
    Fin (n - (q.val - p.val) + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun t ↦ if ht : t.val ≤ p.val then ⟨t.val, by have := q.isLt; omega⟩
             else ⟨q.val + (t.val - p.val - 1), by have := t.isLt; omega⟩)
    (fun a b hab ↦ by
      rw [Fin.lt_def] at hab ⊢
      dsimp only
      split_ifs <;> dsimp <;> omega)

private lemma rightSplitEmb_apply_val {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val)
    (t : Fin (n - (q.val - p.val) + 1)) :
    (rightSplitEmb p q hpq t).val =
      if t.val ≤ p.val then t.val else q.val + (t.val - p.val - 1) := by
  change (if ht : t.val ≤ p.val then (⟨t.val, by have := q.isLt; omega⟩ : Fin n)
    else ⟨q.val + (t.val - p.val - 1), by have := t.isLt; omega⟩).val = _
  split_ifs <;> rfl

private lemma mem_range_rightSplitEmb {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val)
    (x : Fin n) :
    x ∈ Set.range (rightSplitEmb p q hpq) ↔ x ≤ p ∨ q ≤ x := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [Fin.le_def, Fin.le_def, rightSplitEmb_apply_val]
    split_ifs with ht
    · exact Or.inl ht
    · exact Or.inr (by omega)
  · rintro (hxp | hqx)
    · rw [Fin.le_def] at hxp
      refine ⟨⟨x.val, by have := q.isLt; omega⟩, Fin.ext ?_⟩
      rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ (h hxp).elim)]
    · rw [Fin.le_def] at hqx
      refine ⟨⟨p.val + 1 + (x.val - q.val), by have := x.isLt; omega⟩, Fin.ext ?_⟩
      rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
      dsimp; omega

private lemma rightSplitEmb_zero {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    rightSplitEmb p q hpq ⟨0, by have := q.isLt; omega⟩ = ⟨0, by have := q.isLt; omega⟩ :=
  Fin.ext <| by rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ by dsimp at h; omega)]

private lemma rightSplitEmb_p {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    rightSplitEmb p q hpq ⟨p.val, by have := q.isLt; omega⟩ = p :=
  Fin.ext <| by rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]

private lemma rightSplitEmb_p_succ {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    rightSplitEmb p q hpq ⟨p.val + 1, by have := q.isLt; omega⟩ = q :=
  Fin.ext <| by
    rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
    dsimp; omega

private lemma rightSplitEmb_last {n : ℕ} {p q : Fin n} (hpq : p.val + 2 ≤ q.val) :
    rightSplitEmb p q hpq ⟨n - (q.val - p.val), by have := q.isLt; omega⟩ =
      ⟨n - 1, by have := q.isLt; omega⟩ :=
  Fin.ext <| by
    have := q.isLt
    rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
    dsimp; omega

private lemma leftSplitGraph_prop {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNI : H.IsNoncrossingInterval) {p q : Fin n} (hpq : p.val + 2 ≤ q.val) (hadj : H.Adj p q) :
    let n₁ := q.val - p.val + 1
    let H₁ := H.comap (leftSplitEmb p q hpq).toEmbedding
    3 ≤ n₁ ∧ H₁.IsNoncrossingInterval ∧ H₁.Adj ⟨0, by omega⟩ ⟨n₁ - 1, by omega⟩ := by
  refine ⟨by omega, hNI.comap_finSubinterval (by omega) _, ?_⟩
  change H.Adj (leftSplitEmb p q hpq ⟨0, by omega⟩)
    (leftSplitEmb p q hpq ⟨q.val - p.val, by omega⟩)
  rw [leftSplitEmb_zero, leftSplitEmb_last]
  exact hadj

private lemma rightSplitGraph_prop {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin n)}
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {p q : Fin n} (hpq : p.val + 2 ≤ q.val) (hnot : ¬ (p.val = 0 ∧ q.val + 1 = n))
    (hadj : H.Adj p q) :
    let n₂ := n - (q.val - p.val) + 1
    let H₂ := H.comap (rightSplitEmb p q hpq).toEmbedding
    3 ≤ n₂ ∧ H₂.IsNoncrossingInterval ∧ H₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩ := by
  have hq_lt := q.isLt
  refine ⟨by omega, ⟨by omega, hNI.hasNoncrossingEdges.comap_orderEmb _, fun i hi ↦ ?_⟩, ?_⟩
  · change H.Adj (rightSplitEmb p q hpq i) (rightSplitEmb p q hpq ⟨i.val + 1, hi⟩)
    by_cases hip : i.val < p.val
    · have hlt_n : i.val + 1 < n := by omega
      have hval1 : rightSplitEmb p q hpq i = ⟨i.val, by omega⟩ := Fin.ext <| by
        rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ (h hip.le).elim)]
      have hval2 : rightSplitEmb p q hpq ⟨i.val + 1, hi⟩ = ⟨i.val + 1, hlt_n⟩ := Fin.ext <| by
        rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ by dsimp at h; omega)]
      rw [hval1, hval2]
      exact hNI.adj_succ ⟨i.val, by omega⟩ hlt_n
    · by_cases hip_eq : i.val = p.val
      · have hval1 : rightSplitEmb p q hpq i = p := Fin.ext <| by
          rw [rightSplitEmb_apply_val, ite_eq_left_iff.mpr (fun h ↦ by omega)]; exact hip_eq
        have hval2 : rightSplitEmb p q hpq ⟨i.val + 1, hi⟩ = q := Fin.ext <| by
          rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
          dsimp; omega
        rw [hval1, hval2]
        exact hadj
      · have hip_gt : p.val < i.val := by omega
        have hlt_n : q.val + (i.val - p.val - 1) + 1 < n := by omega
        have hval1 : rightSplitEmb p q hpq i = ⟨q.val + (i.val - p.val - 1), by omega⟩ :=
          Fin.ext <| by rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by omega)]
        have hval2 : rightSplitEmb p q hpq ⟨i.val + 1, hi⟩ =
            ⟨q.val + (i.val - p.val - 1) + 1, hlt_n⟩ := Fin.ext <| by
          rw [rightSplitEmb_apply_val, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)]
          dsimp; omega
        rw [hval1, hval2]
        exact hNI.adj_succ ⟨q.val + (i.val - p.val - 1), by omega⟩ hlt_n
  · change H.Adj (rightSplitEmb p q hpq ⟨0, by omega⟩)
      (rightSplitEmb p q hpq ⟨n - (q.val - p.val), by omega⟩)
    rw [rightSplitEmb_zero, rightSplitEmb_last]
    exact hwrap

private noncomputable def chordSplitEquiv {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) {p q : Fin n} (hpq : p.val + 2 ≤ q.val) (hadj : H.Adj p q) :
    InteriorFace H ≃
      InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding) ⊕
      InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding) := by
  classical
  let ι₁ := (leftSplitEmb p q hpq).toEmbedding
  let ι₂ := (rightSplitEmb p q hpq).toEmbedding
  have hsub_disj : ∀ F : InteriorFace H,
      ¬ ((∀ x ∈ F.1, x ∈ Set.range ι₁) ∧ (∀ x ∈ F.1, x ∈ Set.range ι₂)) := by
    intro F ⟨h1, h2⟩
    have hsub_pq : F.1 ⊆ {p, q} := fun x hx ↦ by
      have hx1 := (mem_range_leftSplitEmb hpq x).mp (h1 x hx)
      have hx2 := (mem_range_rightSplitEmb hpq x).mp (h2 x hx)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rw [Fin.le_def] at hx1 hx2
      rcases hx2 with hxp | hqx
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    have hcard : F.1.card ≤ ({p, q} : Finset (Fin n)).card := Finset.card_le_card hsub_pq
    have hcard2 : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := F.2.1
    omega
  let toFun : InteriorFace H →
      InteriorFace (H.comap ι₁) ⊕ InteriorFace (H.comap ι₂) := fun F ↦
    if h1 : ∀ x ∈ F.1, x ∈ Set.range ι₁ then
      Sum.inl ⟨F.1.preimage ι₁ ι₁.injective.injOn, isInteriorFace_preimage_comap ι₁ h1 F.2⟩
    else
      have h2 : ∀ x ∈ F.1, x ∈ Set.range ι₂ := by
        rcases F.subset_left_or_right_of_edge hNC (Fin.lt_def.mpr (by omega)) hadj with hL | hR
        · exact absurd (fun x hx ↦ (mem_range_leftSplitEmb hpq x).mpr (hL x hx)) h1
        · exact fun x hx ↦ (mem_range_rightSplitEmb hpq x).mpr (hR x hx)
      Sum.inr ⟨F.1.preimage ι₂ ι₂.injective.injOn, isInteriorFace_preimage_comap ι₂ h2 F.2⟩
  let invFun : InteriorFace (H.comap ι₁) ⊕ InteriorFace (H.comap ι₂) → InteriorFace H :=
    fun s ↦ match s with
      | Sum.inl F₁ => ⟨F₁.1.map ι₁, isInteriorFace_map_comap ι₁ F₁.2⟩
      | Sum.inr F₂ => ⟨F₂.1.map ι₂, isInteriorFace_map_comap ι₂ F₂.2⟩
  refine ⟨toFun, invFun, fun F ↦ ?_, fun s ↦ ?_⟩
  · dsimp only [toFun]
    split_ifs with h1
    · refine InteriorFace.ext ?_
      ext x
      simp only [invFun, Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht,
        fun hx ↦ by obtain ⟨t, ht⟩ := h1 x hx; exact ⟨t, ht.symm ▸ hx, ht⟩⟩
    · refine InteriorFace.ext ?_
      ext x
      simp only [invFun, Finset.mem_map, Finset.mem_preimage]
      have h2 : ∀ y ∈ F.1, y ∈ Set.range ι₂ := by
        rcases F.subset_left_or_right_of_edge hNC (Fin.lt_def.mpr (by omega)) hadj with hL | hR
        · exact absurd (fun z hz ↦ (mem_range_leftSplitEmb hpq z).mpr (hL z hz)) h1
        · exact fun z hz ↦ (mem_range_rightSplitEmb hpq z).mpr (hR z hz)
      exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht,
        fun hx ↦ by obtain ⟨t, ht⟩ := h2 x hx; exact ⟨t, ht.symm ▸ hx, ht⟩⟩
  · rcases s with F₁ | F₂
    · have h1 : ∀ x ∈ F₁.1.map ι₁, x ∈ Set.range ι₁ := fun x hx ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨t, rfl⟩
      dsimp only [toFun, invFun]
      split_ifs with h'
      · congr 1
        exact InteriorFace.ext (by ext t; simp)
      · exact absurd h1 h'
    · have h2 : ∀ x ∈ F₂.1.map ι₂, x ∈ Set.range ι₂ := fun x hx ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨t, rfl⟩
      have hn1 : ¬ (∀ x ∈ F₂.1.map ι₂, x ∈ Set.range ι₁) := fun h1 ↦
        hsub_disj ⟨F₂.1.map ι₂, isInteriorFace_map_comap ι₂ F₂.2⟩ ⟨h1, h2⟩
      dsimp only [toFun, invFun]
      split_ifs with h'
      · exact absurd h' hn1
      · congr 1
        exact InteriorFace.ext (by ext t; simp)

private lemma weakDual_comap_map_adj_iff {A B : Type*} {G : SimpleGraph B} (ι : A ↪ B)
    (F₁ F₂ : InteriorFace (G.comap ι)) :
    (weakDual G).Adj ⟨F₁.1.map ι, isInteriorFace_map_comap ι F₁.2⟩
      ⟨F₂.1.map ι, isInteriorFace_map_comap ι F₂.2⟩ ↔ (weakDual (G.comap ι)).Adj F₁ F₂ := by
  let G₁ : InteriorFace G := ⟨F₁.1.map ι, isInteriorFace_map_comap ι F₁.2⟩
  let G₂ : InteriorFace G := ⟨F₂.1.map ι, isInteriorFace_map_comap ι F₂.2⟩
  have hne_iff : G₁ ≠ G₂ ↔ F₁ ≠ F₂ := not_congr
    ⟨fun h ↦ InteriorFace.ext (Finset.map_inj.mp (congrArg Subtype.val h)),
     fun h ↦ InteriorFace.ext (Finset.map_inj.mpr (congrArg Subtype.val h))⟩
  change (weakDual G).Adj G₁ G₂ ↔ (weakDual (G.comap ι)).Adj F₁ F₂
  rw [weakDual_adj, weakDual_adj]
  simp only [G₁, G₂, Finset.mem_map]
  constructor
  · rintro ⟨hne, u', ⟨u, hu₁, rfl⟩, ⟨u₂, hu₂, hu_eq⟩, v', ⟨v, hv₁, rfl⟩, ⟨v₂, hv₂, hv_eq⟩,
      huv, hadj'⟩
    exact ⟨hne_iff.mp hne, u, hu₁, ι.injective hu_eq ▸ hu₂, v, hv₁, ι.injective hv_eq ▸ hv₂,
      fun h ↦ huv (congrArg ι h), hadj'⟩
  · rintro ⟨hne, u, hu₁, hu₂, v, hv₁, hv₂, huv, hadj'⟩
    exact ⟨hne_iff.mpr hne, ι u, ⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩, ι v, ⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩,
      ι.injective.ne huv, hadj'⟩

private lemma chordSplit_weakDual_adj_cross {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) {p q : Fin n} (hpq : p.val + 2 ≤ q.val) (hadj : H.Adj p q)
    (F₁s : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding))
    (hF₁s : ∀ F₁ : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding),
      (⟨0, by omega⟩ ∈ F₁.1 ∧ ⟨q.val - p.val, by omega⟩ ∈ F₁.1) ↔ F₁ = F₁s)
    (F₂s : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding))
    (hF₂s : ∀ F₂ : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding),
      (⟨p.val, by have := q.isLt; omega⟩ ∈ F₂.1 ∧
        ⟨p.val + 1, by have := q.isLt; omega⟩ ∈ F₂.1) ↔ F₂ = F₂s)
    (F₁ : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding))
    (F₂ : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding)) :
    (weakDual H).Adj ((chordSplitEquiv hNC hpq hadj).symm (Sum.inl F₁))
      ((chordSplitEquiv hNC hpq hadj).symm (Sum.inr F₂)) ↔ F₁ = F₁s ∧ F₂ = F₂s := by
  let ι₁ := (leftSplitEmb p q hpq).toEmbedding
  let ι₂ := (rightSplitEmb p q hpq).toEmbedding
  let eqv := chordSplitEquiv hNC hpq hadj
  have hinv_inl : eqv.symm (Sum.inl F₁) = ⟨F₁.1.map ι₁, isInteriorFace_map_comap ι₁ F₁.2⟩ := rfl
  have hinv_inr : eqv.symm (Sum.inr F₂) = ⟨F₂.1.map ι₂, isInteriorFace_map_comap ι₂ F₂.2⟩ := rfl
  constructor
  · intro hcross
    obtain ⟨_, u, hu₁, hu₂, v, hv₁, hv₂, huv, _⟩ := weakDual_adj.mp hcross
    change u ∈ F₁.1.map ι₁ at hu₁; change u ∈ F₂.1.map ι₂ at hu₂
    change v ∈ F₁.1.map ι₁ at hv₁; change v ∈ F₂.1.map ι₂ at hv₂
    have inter_pq : ∀ x ∈ F₁.1.map ι₁, x ∈ F₂.1.map ι₂ → x = p ∨ x = q := fun x hx₁ hx₂ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, _, hba⟩ := Finset.mem_map.mp hx₂
      have hx1 := (mem_range_leftSplitEmb hpq (ι₁ a)).mp ⟨a, rfl⟩
      have hx2 := (mem_range_rightSplitEmb hpq (ι₁ a)).mp ⟨b, hba⟩
      rw [Fin.le_def] at hx1 hx2
      rcases hx2 with hxp | hqx
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    have hpq_mem : (p ∈ F₁.1.map ι₁ ∧ p ∈ F₂.1.map ι₂) ∧
        (q ∈ F₁.1.map ι₁ ∧ q ∈ F₂.1.map ι₂) := by
      rcases inter_pq u hu₁ hu₂ with rfl | rfl <;> rcases inter_pq v hv₁ hv₂ with rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩⟩
      · exact ⟨⟨hv₁, hv₂⟩, ⟨hu₁, hu₂⟩⟩
      · exact (huv rfl).elim
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.mem_map.mp hpq_mem.1.1
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := Finset.mem_map.mp hpq_mem.2.1
    obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.mem_map.mp hpq_mem.1.2
    obtain ⟨b₁, hb₁, hb₁_eq⟩ := Finset.mem_map.mp hpq_mem.2.2
    exact ⟨(hF₁s F₁).mp
        ⟨ι₁.injective (ha₀_eq.trans (leftSplitEmb_zero hpq).symm) ▸ ha₀,
         ι₁.injective (ha₁_eq.trans (leftSplitEmb_last hpq).symm) ▸ ha₁⟩,
      (hF₂s F₂).mp
        ⟨ι₂.injective (hb₀_eq.trans (rightSplitEmb_p hpq).symm) ▸ hb₀,
         ι₂.injective (hb₁_eq.trans (rightSplitEmb_p_succ hpq).symm) ▸ hb₁⟩⟩
  · rintro ⟨h1, h2⟩
    refine weakDual_adj.mpr ⟨eqv.symm.injective.ne (by simp), p, ?_, ?_, q, ?_, ?_,
      Fin.ne_of_lt (Fin.lt_def.mpr (by omega)), hadj⟩
    · rw [hinv_inl, Finset.mem_map]
      exact ⟨⟨0, by omega⟩, ((hF₁s F₁).mpr h1).1, leftSplitEmb_zero hpq⟩
    · rw [hinv_inr, Finset.mem_map]
      exact ⟨⟨p.val, by have := q.isLt; omega⟩, ((hF₂s F₂).mpr h2).1, rightSplitEmb_p hpq⟩
    · rw [hinv_inl, Finset.mem_map]
      exact ⟨⟨q.val - p.val, by omega⟩, ((hF₁s F₁).mpr h1).2, leftSplitEmb_last hpq⟩
    · rw [hinv_inr, Finset.mem_map]
      exact ⟨⟨p.val + 1, by have := q.isLt; omega⟩, ((hF₂s F₂).mpr h2).2,
        rightSplitEmb_p_succ hpq⟩

private lemma chordSplit_weakDual_iso {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) {p q : Fin n} (hpq : p.val + 2 ≤ q.val) (hadj : H.Adj p q)
    (F₁s : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding))
    (hF₁s : ∀ F₁ : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding),
      (⟨0, by omega⟩ ∈ F₁.1 ∧ ⟨q.val - p.val, by omega⟩ ∈ F₁.1) ↔ F₁ = F₁s)
    (F₂s : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding))
    (hF₂s : ∀ F₂ : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding),
      (⟨p.val, by have := q.isLt; omega⟩ ∈ F₂.1 ∧
        ⟨p.val + 1, by have := q.isLt; omega⟩ ∈ F₂.1) ↔ F₂ = F₂s) :
    Nonempty (weakDual H ≃g
      bridgeJoinGraph (weakDual (H.comap (leftSplitEmb p q hpq).toEmbedding))
        (weakDual (H.comap (rightSplitEmb p q hpq).toEmbedding)) F₁s F₂s) := by
  let ι₁ := (leftSplitEmb p q hpq).toEmbedding
  let ι₂ := (rightSplitEmb p q hpq).toEmbedding
  let H₁ := H.comap ι₁
  let H₂ := H.comap ι₂
  let eqv := chordSplitEquiv hNC hpq hadj
  have hinv_inl : ∀ F₁ : InteriorFace H₁,
      eqv.symm (Sum.inl F₁) = ⟨F₁.1.map ι₁, isInteriorFace_map_comap ι₁ F₁.2⟩ := fun _ ↦ rfl
  have hinv_inr : ∀ F₂ : InteriorFace H₂,
      eqv.symm (Sum.inr F₂) = ⟨F₂.1.map ι₂, isInteriorFace_map_comap ι₂ F₂.2⟩ := fun _ ↦ rfl
  refine ⟨⟨eqv, @fun A B ↦ ?_⟩⟩
  obtain ⟨sA, rfl⟩ := eqv.symm.surjective A
  obtain ⟨sB, rfl⟩ := eqv.symm.surjective B
  simp only [Equiv.apply_symm_apply]
  rcases sA with F₁ | F₂ <;> rcases sB with F₁' | F₂'
  · rw [hinv_inl, hinv_inl, weakDual_comap_map_adj_iff, bridgeJoinGraph_adj]
    simp [SimpleGraph.sum]
    rfl
  · rw [chordSplit_weakDual_adj_cross hNC hpq hadj F₁s hF₁s F₂s hF₂s, bridgeJoinGraph_adj]
    simp [SimpleGraph.sum]
  · rw [(weakDual H).adj_comm,
      chordSplit_weakDual_adj_cross hNC hpq hadj F₁s hF₁s F₂s hF₂s, bridgeJoinGraph_adj]
    simp [SimpleGraph.sum, and_comm]
  · rw [hinv_inr, hinv_inr, weakDual_comap_map_adj_iff, bridgeJoinGraph_adj]
    simp [SimpleGraph.sum]
    rfl

end BridgeJoinAndChordSplit

/-! ### Proposition 3.2: Weak Dual Is a Tree and Face-Length Sum -/

section Prop3_2

private lemma interiorFace_cycleGraph_eq_univ {n : ℕ} (hn : 3 ≤ n)
    (F : InteriorFace (cycleGraph n)) : F.1 = Finset.univ := by
  by_contra hne
  have hnot_all : ¬ ∀ x : Fin n, x ∈ F.1 := fun hall ↦ hne (Finset.eq_univ_iff_forall.mpr hall)
  push Not at hnot_all
  obtain ⟨x₀, hx₀⟩ := hnot_all
  have hFne : F.1.Nonempty := Finset.card_pos.mp (by have := F.2.1; omega)
  obtain ⟨v₀, hv₀⟩ := hFne
  have hconn : (cycleGraph n).Connected := connected_cycleGraph (by omega)
  obtain ⟨p⟩ := hconn.preconnected v₀ x₀
  have hex_edge : ∀ {u₀ w : Fin n} (q : (cycleGraph n).Walk u₀ w),
      u₀ ∈ F.1 → w ∉ F.1 → ∃ v ∈ F.1, ∃ x ∉ F.1, (cycleGraph n).Adj v x := by
    intro u₀ w q
    induction q with
    | nil => intro hu₀ hw; exact False.elim (hw hu₀)
    | @cons a b c hab q ih =>
      intro ha hc
      by_cases hb : b ∈ F.1
      · exact ih hb hc
      · exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨v, hvF, x, hxF, hvx⟩ := hex_edge p hv₀ hx₀
  obtain ⟨φ⟩ := F.2.2
  have hdeg_ind : ((cycleGraph n).induce (F.1 : Set (Fin n))).degree ⟨v, hvF⟩ = 2 := by
    have hk : 3 ≤ F.1.card := F.2.1
    obtain ⟨m, hm⟩ : ∃ m, F.1.card = m + 3 := ⟨F.1.card - 3, by omega⟩
    rw [← φ.degree_eq ⟨v, hvF⟩]
    let φ' : cycleGraph F.1.card ≃g cycleGraph (m + 3) := cycleGraphIsoOfEq hm
    rw [← φ'.degree_eq (φ ⟨v, hvF⟩)]
    exact cycleGraph_degree_three_le
  have hdeg_amb : (cycleGraph n).degree v = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le
  have hsub : Finset.image Subtype.val
      (((cycleGraph n).induce (F.1 : Set (Fin n))).neighborFinset ⟨v, hvF⟩) ⊆
      ((cycleGraph n).neighborFinset v).erase x := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨⟨w', hw'⟩, hw_mem, rfl⟩ := hw
    rw [mem_neighborFinset] at hw_mem
    refine Finset.mem_erase.mpr ⟨fun hwx ↦ hxF (hwx ▸ hw'), (mem_neighborFinset _ _ _).mpr hw_mem⟩
  have hx_mem : x ∈ (cycleGraph n).neighborFinset v := (mem_neighborFinset _ _ _).mpr hvx
  have hcard_le : (Finset.image Subtype.val
      (((cycleGraph n).induce (F.1 : Set (Fin n))).neighborFinset ⟨v, hvF⟩)).card ≤
      (((cycleGraph n).neighborFinset v).erase x).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    hdeg_ind, Finset.card_erase_of_mem hx_mem, card_neighborFinset_eq_degree,
    hdeg_amb] at hcard_le
  omega

private lemma cycleGraph_strong_base {n : ℕ} (hn : 3 ≤ n) :
    (∀ i : Fin n, ∃! F : InteriorFace (cycleGraph n),
      i ∈ F.1 ∧ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ F.1) ∧
    (weakDual (cycleGraph n)).IsTree ∧
    ∑ F : InteriorFace (cycleGraph n), (F.1.card - 2) = n - 2 := by
  have huniv_iso : IsInteriorFace (cycleGraph n) Finset.univ := by
    refine ⟨by simpa using hn, ?_⟩
    let ψ : (cycleGraph n).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g
        cycleGraph n :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := @fun _ _ ↦ Iff.rfl }
    exact ⟨ψ.trans (cycleGraphIsoOfEq (Finset.card_fin n).symm)⟩
  let F₀ : InteriorFace (cycleGraph n) := ⟨Finset.univ, huniv_iso⟩
  have huniq : ∀ F : InteriorFace (cycleGraph n), F = F₀ := fun F ↦
    InteriorFace.ext (interiorFace_cycleGraph_eq_univ hn F)
  have : Nonempty (InteriorFace (cycleGraph n)) := ⟨F₀⟩
  refine ⟨fun i ↦ ⟨F₀, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun F _ ↦ huniq F⟩, ?_, ?_⟩
  · refine ⟨⟨fun F F' ↦ by rw [huniq F, huniq F']⟩, fun F c hc ↦ ?_⟩
    have h3 := hc.three_le_length
    have hcard1 : Fintype.card (InteriorFace (cycleGraph n)) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (huniq a).trans (huniq b).symm
    have hcard : c.support.dropLast.length ≤ 1 :=
      hc.nodup_dropLast_support.length_le_card.trans hcard1
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel] at hcard
    omega
  · rw [Fintype.sum_eq_single F₀ (fun F hne ↦ absurd (huniq F) hne)]
    simp [F₀]

private lemma exists_chord_split_boundary_faces {n : ℕ} {H : SimpleGraph (Fin n)}
    {p q : Fin n} (hpq : p.val + 2 ≤ q.val)
    (hbdy₁ : ∀ i : Fin (q.val - p.val + 1),
      ∃! F : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding),
        i ∈ F.1 ∧ ⟨(i.val + 1) % (q.val - p.val + 1), Nat.mod_lt _ (by omega)⟩ ∈ F.1)
    (hbdy₂ : ∀ i : Fin (n - (q.val - p.val) + 1),
      ∃! F : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding),
        i ∈ F.1 ∧ ⟨(i.val + 1) % (n - (q.val - p.val) + 1), Nat.mod_lt _ (by omega)⟩ ∈ F.1) :
    (∃ F₁s : InteriorFace (H.comap (leftSplitEmb p q hpq).toEmbedding),
      ⟨0, by omega⟩ ∈ F₁s.1 ∧ ⟨q.val - p.val, by omega⟩ ∈ F₁s.1 ∧
      ∀ F₁, (⟨0, by omega⟩ ∈ F₁.1 ∧ ⟨q.val - p.val, by omega⟩ ∈ F₁.1) ↔ F₁ = F₁s) ∧
    (∃ F₂s : InteriorFace (H.comap (rightSplitEmb p q hpq).toEmbedding),
      ⟨p.val, by have := q.isLt; omega⟩ ∈ F₂s.1 ∧
      ⟨p.val + 1, by have := q.isLt; omega⟩ ∈ F₂s.1 ∧
      ∀ F₂, (⟨p.val, by have := q.isLt; omega⟩ ∈ F₂.1 ∧
        ⟨p.val + 1, by have := q.isLt; omega⟩ ∈ F₂.1) ↔ F₂ = F₂s) := by
  have hq_lt := q.isLt
  let n₁ := q.val - p.val + 1
  let n₂ := n - (q.val - p.val) + 1
  refine ⟨?_, ?_⟩
  · obtain ⟨F₁s, ⟨h0, hlast⟩, huniq⟩ := hbdy₁ ⟨q.val - p.val, by omega⟩
    have hlast_eq :
        (⟨((⟨q.val - p.val, by omega⟩ : Fin n₁).val + 1) % n₁, Nat.mod_lt _ (by omega)⟩ :
          Fin n₁) = ⟨0, by omega⟩ := Fin.ext <| by
      change ((q.val - p.val) + 1) % n₁ = 0
      rw [show q.val - p.val + 1 = n₁ by rfl, Nat.mod_self]
    have h0' : ⟨0, by omega⟩ ∈ F₁s.1 := hlast_eq ▸ hlast
    have hq' : ⟨q.val - p.val, by omega⟩ ∈ F₁s.1 := h0
    refine ⟨F₁s, h0', hq', fun F₁ ↦ ⟨fun ⟨ha, hb⟩ ↦ huniq F₁ ⟨hb, ?_⟩, fun h ↦ h ▸ ⟨h0', hq'⟩⟩⟩
    exact hlast_eq.symm ▸ ha
  · obtain ⟨F₂s, ⟨hp, hp1⟩, huniq⟩ := hbdy₂ ⟨p.val, by omega⟩
    have hp1_eq :
        (⟨((⟨p.val, by omega⟩ : Fin n₂).val + 1) % n₂, Nat.mod_lt _ (by omega)⟩ :
          Fin n₂) = ⟨p.val + 1, by omega⟩ := Fin.ext <| by
      change (p.val + 1) % n₂ = p.val + 1
      exact Nat.mod_eq_of_lt (by dsimp [n₂]; omega)
    have hp1' : ⟨p.val + 1, by omega⟩ ∈ F₂s.1 := hp1_eq ▸ hp1
    refine ⟨F₂s, hp, hp1', fun F₂ ↦ ⟨fun ⟨ha, hb⟩ ↦ huniq F₂ ⟨ha, ?_⟩, fun h ↦ h ▸ ⟨hp, hp1'⟩⟩⟩
    exact hp1_eq.symm ▸ hb

private theorem chord_splitting_induction :
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∀ (H : SimpleGraph (Fin n)), H.IsNoncrossingInterval →
        H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ →
        (∀ i : Fin n, ∃! F : InteriorFace H,
          i ∈ F.1 ∧ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ F.1) ∧
        (weakDual H).IsTree ∧
        ∑ F : InteriorFace H, (F.1.card - 2) = n - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn H hNI hwrap
    by_cases hch : H.IsChordlessInterval
    · have hH_eq : H = cycleGraph n := hNI.eq_cycleGraph_of_isChordlessInterval hn hch hwrap
      subst hH_eq
      exact cycleGraph_strong_base hn
    · simp only [isChordlessInterval_iff] at hch
      push Not at hch
      obtain ⟨p, q, hpq, hnot_0n, hadj⟩ := hch
      have hq_lt := q.isLt
      let n₁ := q.val - p.val + 1
      let n₂ := n - (q.val - p.val) + 1
      have hn₁_lt : n₁ < n := by omega
      have hn₂_lt : n₂ < n := by omega
      let ι₁ := (leftSplitEmb p q hpq).toEmbedding
      let ι₂ := (rightSplitEmb p q hpq).toEmbedding
      let H₁ := H.comap ι₁
      let H₂ := H.comap ι₂
      obtain ⟨hn₁_ge, hNI₁, hwrap₁⟩ := leftSplitGraph_prop hNI hpq hadj
      obtain ⟨hn₂_ge, hNI₂, hwrap₂⟩ :=
        rightSplitGraph_prop hn hNI hwrap hpq (fun h ↦ hnot_0n h.1 h.2) hadj
      obtain ⟨hbdy₁, htree₁, hsum₁⟩ := ih n₁ hn₁_lt hn₁_ge H₁ hNI₁ hwrap₁
      obtain ⟨hbdy₂, htree₂, hsum₂⟩ := ih n₂ hn₂_lt hn₂_ge H₂ hNI₂ hwrap₂
      obtain ⟨⟨F₁s, _, _, hF₁s_iff⟩, ⟨F₂s, _, _, hF₂s_iff⟩⟩ :=
        exists_chord_split_boundary_faces hpq hbdy₁ hbdy₂
      let eqv := chordSplitEquiv hNI.hasNoncrossingEdges hpq hadj
      obtain ⟨iso_wd⟩ := chordSplit_weakDual_iso hNI.hasNoncrossingEdges hpq hadj
        F₁s hF₁s_iff F₂s hF₂s_iff
      have htree_H : (weakDual H).IsTree :=
        iso_wd.isTree_iff.mpr (isTree_bridgeJoinGraph htree₁ htree₂ F₁s F₂s)
      have hsum_H : ∑ F : InteriorFace H, (F.1.card - 2) = n - 2 := by
        have hbij := Fintype.sum_equiv eqv (fun F ↦ F.1.card - 2)
          (fun s ↦ match s with | Sum.inl F₁ => F₁.1.card - 2 | Sum.inr F₂ => F₂.1.card - 2)
          fun F ↦ by
            have hF : F = eqv.symm (eqv F) := (eqv.symm_apply_apply F).symm
            rcases h_s : eqv F with F₁ | F₂
            · have hF_eq : F = eqv.symm (Sum.inl F₁) := hF.trans (congrArg eqv.symm h_s)
              rw [hF_eq]
              change (F₁.1.map ι₁).card - 2 = F₁.1.card - 2
              rw [Finset.card_map]
            · have hF_eq : F = eqv.symm (Sum.inr F₂) := hF.trans (congrArg eqv.symm h_s)
              rw [hF_eq]
              change (F₂.1.map ι₂).card - 2 = F₂.1.card - 2
              rw [Finset.card_map]
        rw [hbij, Fintype.sum_sum_type, hsum₁, hsum₂]
        dsimp [n₁, n₂]
        omega
      refine ⟨fun i ↦ ?_, htree_H, hsum_H⟩
      let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hj_val : j.val = (i.val + 1) % n := rfl
      by_cases hij_left : p ≤ i ∧ j ≤ q ∧ i.val + 1 < n
      · have hj_eq : j.val = i.val + 1 := hj_val.trans (Nat.mod_eq_of_lt hij_left.2.2)
        have hpi : p.val ≤ i.val := Fin.le_def.mp hij_left.1
        have hjq : j.val ≤ q.val := Fin.le_def.mp hij_left.2.1
        let i₁ : Fin n₁ := ⟨i.val - p.val, by dsimp [n₁]; omega⟩
        obtain ⟨F₁, ⟨hF₁_a, hF₁_b⟩, hF₁_uniq⟩ := hbdy₁ i₁
        have hi₁_next : (i₁.val + 1) % n₁ = i₁.val + 1 :=
          Nat.mod_eq_of_lt (by dsimp [i₁, n₁]; omega)
        have hi_map : ι₁ i₁ = i := Fin.ext <| by simp [ι₁, leftSplitEmb, i₁]; omega
        have hj_map : ι₁ ⟨(i₁.val + 1) % n₁, Nat.mod_lt _ (by omega)⟩ = j := Fin.ext <| by
          change (leftSplitEmb p q hpq ⟨(i₁.val + 1) % n₁, _⟩).val = j.val
          simp only [leftSplitEmb, finSubintervalOrderEmb_val, hi₁_next]
          dsimp [i₁]; omega
        refine ⟨eqv.symm (Sum.inl F₁),
          ⟨Finset.mem_map.mpr ⟨i₁, hF₁_a, hi_map⟩, Finset.mem_map.mpr ⟨_, hF₁_b, hj_map⟩⟩,
          fun F ⟨hFi, hFj⟩ ↦ ?_⟩
        have hF_eq : F = eqv.symm (eqv F) := (eqv.symm_apply_apply F).symm
        rcases h_s : eqv F with F₁' | F₂'
        · have hF_eq' : F = eqv.symm (Sum.inl F₁') := hF_eq.trans (congrArg eqv.symm h_s)
          rw [hF_eq']; congr 2
          refine hF₁_uniq F₁' ⟨?_, ?_⟩
          · rw [hF_eq'] at hFi; obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp hFi
            exact (ι₁.injective (hxi.trans hi_map.symm)) ▸ hx
          · rw [hF_eq'] at hFj; obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hFj
            exact (ι₁.injective (hxj.trans hj_map.symm)) ▸ hx
        · have hF_eq' : F = eqv.symm (Sum.inr F₂') := hF_eq.trans (congrArg eqv.symm h_s)
          exfalso; rw [hF_eq'] at hFi hFj
          obtain ⟨a, _, hai⟩ := Finset.mem_map.mp hFi
          obtain ⟨b, _, hbj⟩ := Finset.mem_map.mp hFj
          have hi_r := (mem_range_rightSplitEmb hpq i).mp ⟨a, hai⟩
          have hj_r := (mem_range_rightSplitEmb hpq j).mp ⟨b, hbj⟩
          rw [Fin.le_def, Fin.le_def] at hi_r hj_r; omega
      · have hij_right : (i ≤ p ∨ q ≤ i) ∧ (j ≤ p ∨ q ≤ j) := by
          rcases lt_or_ge i.val p.val with hip | hpi
          · refine ⟨Or.inl (Fin.le_def.mpr hip.le), Or.inl (Fin.le_def.mpr ?_)⟩
            rw [hj_val, Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hi_last : i.val + 1 = n
            · refine ⟨Or.inr (Fin.le_def.mpr (by omega)), Or.inl (Fin.le_def.mpr ?_)⟩
              rw [hj_val, hi_last, Nat.mod_self]; omega
            · have hij_lt : i.val + 1 < n := by have := i.isLt; omega
              have hj_eq : j.val = i.val + 1 := hj_val.trans (Nat.mod_eq_of_lt hij_lt)
              have hq_le_j : ¬ (j ≤ q) := fun h ↦ hij_left ⟨Fin.le_def.mpr hpi, h, hij_lt⟩
              rw [Fin.le_def, hj_eq] at hq_le_j
              refine ⟨Or.inr (Fin.le_def.mpr (by omega)), Or.inr (Fin.le_def.mpr ?_)⟩; omega
        let idx : Fin n → Fin n₂ := fun x ↦
          if hx : x.val ≤ p.val then ⟨x.val, by dsimp [n₂]; omega⟩
          else ⟨x.val - q.val + p.val + 1, by have := x.isLt; dsimp [n₂]; omega⟩
        have hidx_val : ∀ x : Fin n, (idx x).val =
            if x.val ≤ p.val then x.val else x.val - q.val + p.val + 1 := fun x ↦ by
          dsimp [idx]; split_ifs <;> rfl
        have hidx_map : ∀ x : Fin n, (x ≤ p ∨ q ≤ x) → ι₂ (idx x) = x := fun x hx ↦ by
          apply Fin.ext; change (rightSplitEmb p q hpq (idx x)).val = x.val
          rw [rightSplitEmb_apply_val, hidx_val]
          by_cases hxp : x.val ≤ p.val
          · have h1 : (if x.val ≤ p.val then x.val else x.val - q.val + p.val + 1) = x.val :=
              ite_eq_left_iff.mpr fun h ↦ (h hxp).elim
            rw [h1, ite_eq_left_iff.mpr fun h ↦ (h hxp).elim]
          · have h1 : (if x.val ≤ p.val then x.val else x.val - q.val + p.val + 1) =
                x.val - q.val + p.val + 1 := ite_eq_right_iff.mpr fun h ↦ (hxp h).elim
            have hqx : q.val ≤ x.val := by
              rcases hx with h | h
              · exact (hxp (Fin.le_def.mp h)).elim
              · exact Fin.le_def.mp h
            rw [h1, ite_eq_right_iff.mpr fun h ↦ by omega]; omega
        have hidx_next : idx j = ⟨((idx i).val + 1) % n₂, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; change (idx j).val = ((idx i).val + 1) % n₂
          by_cases hi_last : i.val + 1 = n
          · have hj0 : j.val = 0 := by rw [hj_val, hi_last, Nat.mod_self]
            have hidx_i : (idx i).val = n₂ - 1 := by
              rw [hidx_val, ite_eq_right_iff.mpr (fun h ↦ by omega)]; dsimp [n₂]; omega
            have hidx_j : (idx j).val = 0 := by
              rw [hidx_val, hj0, ite_eq_left_iff.mpr (fun h ↦ by omega)]
            rw [hidx_j, hidx_i, show n₂ - 1 + 1 = n₂ by omega, Nat.mod_self]
          · have hij_lt : i.val + 1 < n := by have := i.isLt; omega
            have hj_eq : j.val = i.val + 1 := hj_val.trans (Nat.mod_eq_of_lt hij_lt)
            have hmod : ((idx i).val + 1) % n₂ = (idx i).val + 1 := Nat.mod_eq_of_lt <| by
              rw [hidx_val]
              split_ifs <;> (have := i.isLt; dsimp [n₂] at *; omega)
            rw [hmod]
            by_cases hip : i.val < p.val
            · rw [hidx_val, hidx_val, ite_eq_left_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ by omega), hj_eq]
            · have hqi : q.val ≤ i.val := by
                rcases hij_right.1 with h | h
                · rw [Fin.le_def] at h
                  have hj_r : j.val ≤ p.val ∨ q.val ≤ j.val := by
                    rcases hij_right.2 with h' | h'
                    · exact Or.inl (Fin.le_def.mp h')
                    · exact Or.inr (Fin.le_def.mp h')
                  omega
                · exact Fin.le_def.mp h
              rw [hidx_val, hidx_val, ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_right_iff.mpr (fun h ↦ by omega), hj_eq]; omega
        obtain ⟨F₂, ⟨hF₂_a, hF₂_b⟩, hF₂_uniq⟩ := hbdy₂ (idx i)
        have hi_map := hidx_map i hij_right.1
        have hj_map := hidx_map j hij_right.2
        refine ⟨eqv.symm (Sum.inr F₂),
          ⟨Finset.mem_map.mpr ⟨idx i, hF₂_a, hi_map⟩,
           Finset.mem_map.mpr ⟨idx j, hidx_next ▸ hF₂_b, hj_map⟩⟩,
          fun F ⟨hFi, hFj⟩ ↦ ?_⟩
        have hF_eq : F = eqv.symm (eqv F) := (eqv.symm_apply_apply F).symm
        rcases h_s : eqv F with F₁' | F₂'
        · have hF_eq' : F = eqv.symm (Sum.inl F₁') := hF_eq.trans (congrArg eqv.symm h_s)
          exfalso; rw [hF_eq'] at hFi hFj
          obtain ⟨a, _, hai⟩ := Finset.mem_map.mp hFi
          obtain ⟨b, _, hbj⟩ := Finset.mem_map.mp hFj
          have hi_l := (mem_range_leftSplitEmb hpq i).mp ⟨a, hai⟩
          have hj_l := (mem_range_leftSplitEmb hpq j).mp ⟨b, hbj⟩
          rw [Fin.le_def, Fin.le_def] at hi_l hj_l
          by_cases hi_last : i.val + 1 = n
          · have hj0 : j.val = 0 := by rw [hj_val, hi_last, Nat.mod_self]
            omega
          · exact hij_left ⟨Fin.le_def.mpr hi_l.1, Fin.le_def.mpr hj_l.2, by have := i.isLt; omega⟩
        · have hF_eq' : F = eqv.symm (Sum.inr F₂') := hF_eq.trans (congrArg eqv.symm h_s)
          rw [hF_eq']; congr 2
          refine hF₂_uniq F₂' ⟨?_, ?_⟩
          · rw [hF_eq'] at hFi; obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp hFi
            exact (ι₂.injective (hxi.trans hi_map.symm)) ▸ hx
          · rw [hF_eq'] at hFj; obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hFj
            exact ((ι₂.injective (hxj.trans hj_map.symm)).trans hidx_next) ▸ hx

/-- Every outer boundary edge `(i, (i + 1) % n)` of a non-crossing interval graph `H` on `Fin n`
(`3 ≤ n`) with closing edge `0 ~ n - 1` lies in a unique interior face. -/
theorem existsUnique_interiorFace_boundaryEdge {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (i : Fin n) :
    ∃! F : InteriorFace H,
      i ∈ F.1 ∧ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ F.1 :=
  (chord_splitting_induction n hn H hNI hwrap).1 i

/-- Every non-crossing interval graph on `Fin n` (`3 ≤ n`) with closing edge `0 ~ n - 1` has at
least one interior face. -/
theorem nonempty_interiorFace_of_isNoncrossingInterval {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval)
    (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :
    Nonempty (InteriorFace H) := by
  obtain ⟨F, -, _⟩ := existsUnique_interiorFace_boundaryEdge hn hNI hwrap ⟨0, by omega⟩
  exact ⟨F⟩

/-- **Proposition 3.2 (non-crossing polygon form)**: the weak dual of any non-crossing interval
graph on `Fin n` (`3 ≤ n`) with closing edge `0 ~ n - 1` is a tree. -/
theorem weakDual_isTree_of_isNoncrossingInterval {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :
    (weakDual H).IsTree :=
  (chord_splitting_induction n hn H hNI hwrap).2.1

/-- Face-length sum identity for non-crossing interval graphs on `Fin n` (`3 ≤ n`) with closing
edge `0 ~ n - 1`: `∑ F : InteriorFace H, (F.1.card - 2) = n - 2`. -/
theorem sum_interiorFace_card_sub_two_of_isNoncrossingInterval {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval)
    (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :
    ∑ F : InteriorFace H, (F.1.card - 2) = n - 2 :=
  (chord_splitting_induction n hn H hNI hwrap).2.2

/-- Every finite `2`-vertex-connected outerplanar graph admits a non-crossing interval bijection
from `Fin (Fintype.card V)` containing the closing edge `0 ~ Fintype.card V - 1`. -/
theorem exists_noncrossingInterval_finCard {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    3 ≤ Fintype.card V ∧
      ∃ e : Fin (Fintype.card V) ≃ V,
        (G.comap e.toEmbedding).IsNoncrossingInterval ∧
        (G.comap e.toEmbedding).Adj ⟨0, by
          have := h2.add_one_le_natCard
          rw [Nat.card_eq_fintype_card] at this
          omega⟩ ⟨Fintype.card V - 1, by
          have := h2.add_one_le_natCard
          rw [Nat.card_eq_fintype_card] at this
          omega⟩ := by
  have hcard : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  refine ⟨hcard, ?_⟩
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
    have h0 : finCongr hcard_eq.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hl : finCongr hcard_eq.symm ⟨Fintype.card V - 1, by omega⟩ =
        ⟨Nat.card V - 1, by omega⟩ := Fin.ext (by simp)
    rw [h0, hl]
    exact hclose₀

/-- **Proposition 3.2 (`prop:dual-is-a-tree`)**: for any finite `2`-vertex-connected outerplanar
graph `G`, its weak dual `weakDual G` is a tree. -/
theorem weakDual_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) : (weakDual G).IsTree := by
  let _ := Fintype.ofFinite V
  obtain ⟨hcard, e, hNI, hwrap⟩ := exists_noncrossingInterval_finCard hO h2
  have hiso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact (weakDual_congr hiso).isTree_iff.mp
    (weakDual_isTree_of_isNoncrossingInterval hcard hNI hwrap)

/-- Face-length sum identity for finite `2`-vertex-connected outerplanar graphs:
`∑ F : InteriorFace G, (F.1.card - 2) = Fintype.card V - 2`. -/
theorem sum_interiorFace_card_sub_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    ∑ F : InteriorFace G, (F.1.card - 2) = Fintype.card V - 2 := by
  obtain ⟨hcard, e, hNI, hwrap⟩ := exists_noncrossingInterval_finCard hO h2
  have hiso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hsum := sum_interiorFace_card_sub_two_of_isNoncrossingInterval hcard hNI hwrap
  have hbij := Fintype.sum_equiv (InteriorFace.congrEquiv hiso)
    (fun F ↦ F.1.card - 2) (fun F ↦ F.1.card - 2) fun F ↦ by
      simp [Finset.card_map]
  rw [← hsum]
  exact hbij.symm

/-- Bridge-reachability weight correspondence for an arbitrary internal chord `p ~ q` in a
non-crossing interval graph on `Fin n`: for the unique left face `F₁` containing `{p, q}` and
unique right face `F₂` containing `{p, q}`, they are adjacent in `weakDual H`, and the branch sums
of `F'.1.card - 2` equal `q.val - p.val - 1` (left) and `n - (q.val - p.val) - 1` (right). -/
theorem exists_adj_weakDual_bridgeReachSet_sum_of_chord {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval)
    (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) {p q : Fin n}
    (hpq : p.val + 2 ≤ q.val) (hnot : ¬ (p.val = 0 ∧ q.val + 1 = n)) (hadj : H.Adj p q) :
    ∃ F₁ F₂ : InteriorFace H,
      (∀ x ∈ F₁.1, p ≤ x ∧ x ≤ q) ∧ p ∈ F₁.1 ∧ q ∈ F₁.1 ∧
      (∀ x ∈ F₂.1, x ≤ p ∨ q ≤ x) ∧ p ∈ F₂.1 ∧ q ∈ F₂.1 ∧
      (weakDual H).Adj F₁ F₂ ∧
      (∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₁ F₂)).toFinset,
        (F'.1.card - 2) = q.val - p.val - 1) ∧
      (∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₂ F₁)).toFinset,
        (F'.1.card - 2) = n - (q.val - p.val) - 1) := by
  classical
  have hq_lt := q.isLt
  let ι₁ := (leftSplitEmb p q hpq).toEmbedding
  let ι₂ := (rightSplitEmb p q hpq).toEmbedding
  let H₁ := H.comap ι₁
  let H₂ := H.comap ι₂
  obtain ⟨hn₁_ge, hNI₁, hwrap₁⟩ := leftSplitGraph_prop hNI hpq hadj
  obtain ⟨hn₂_ge, hNI₂, hwrap₂⟩ := rightSplitGraph_prop hn hNI hwrap hpq hnot hadj
  have hbdy₁ := (chord_splitting_induction _ hn₁_ge H₁ hNI₁ hwrap₁).1
  have hbdy₂ := (chord_splitting_induction _ hn₂_ge H₂ hNI₂ hwrap₂).1
  obtain ⟨⟨F₁s, hF₁s_0', hF₁s_q', hF₁s_iff⟩, ⟨F₂s, hF₂s_p, hF₂s_p1', hF₂s_iff⟩⟩ :=
    exists_chord_split_boundary_faces hpq hbdy₁ hbdy₂
  let eqv := chordSplitEquiv hNI.hasNoncrossingEdges hpq hadj
  let F₁ : InteriorFace H := eqv.symm (Sum.inl F₁s)
  let F₂ : InteriorFace H := eqv.symm (Sum.inr F₂s)
  have hF₁_mem : ∀ x ∈ F₁.1, p ≤ x ∧ x ≤ q := fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_range_leftSplitEmb hpq _).mp ⟨t, rfl⟩
  have hF₂_mem : ∀ x ∈ F₂.1, x ≤ p ∨ q ≤ x := fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_range_rightSplitEmb hpq _).mp ⟨t, rfl⟩
  have hp₁ : p ∈ F₁.1 := Finset.mem_map.mpr ⟨⟨0, by omega⟩, hF₁s_0', leftSplitEmb_zero hpq⟩
  have hq₁ : q ∈ F₁.1 :=
    Finset.mem_map.mpr ⟨⟨q.val - p.val, by omega⟩, hF₁s_q', leftSplitEmb_last hpq⟩
  have hp₂ : p ∈ F₂.1 := Finset.mem_map.mpr ⟨⟨p.val, by omega⟩, hF₂s_p, rightSplitEmb_p hpq⟩
  have hq₂ : q ∈ F₂.1 :=
    Finset.mem_map.mpr ⟨⟨p.val + 1, by omega⟩, hF₂s_p1', rightSplitEmb_p_succ hpq⟩
  have hadj_F : (weakDual H).Adj F₁ F₂ :=
    weakDual_adj.mpr ⟨eqv.symm.injective.ne (by simp), p, hp₁, hp₂, q, hq₁, hq₂,
      Fin.ne_of_lt (Fin.lt_def.mpr (by omega)), hadj⟩
  have htree := weakDual_isTree_of_isNoncrossingInterval hn hNI hwrap
  have hcut : (weakDual H).IsBridgeCut
      {F : InteriorFace H | ∃ F' : InteriorFace H₁, eqv.symm (Sum.inl F') = F} F₁ F₂ := by
    refine ⟨hadj_F, ⟨F₁s, rfl⟩, fun ⟨F', hF'⟩ ↦ ?_, fun A B hAB hA hB ↦ ?_⟩
    · exact Sum.inl_ne_inr (eqv.symm.injective hF')
    · obtain ⟨F₁', rfl⟩ := hA
      have hB_inr : ∃ F₂' : InteriorFace H₂, eqv.symm (Sum.inr F₂') = B := by
        rcases h_eq : eqv B with F₁'' | F₂''
        · exact False.elim
            (hB ⟨F₁'', (eqv.symm_apply_apply B).symm ▸ congrArg eqv.symm h_eq.symm⟩)
        · exact ⟨F₂'', by rw [← h_eq, eqv.symm_apply_apply]⟩
      obtain ⟨F₂', rfl⟩ := hB_inr
      have hcross := (chordSplit_weakDual_adj_cross hNI.hasNoncrossingEdges hpq hadj
        F₁s hF₁s_iff F₂s hF₂s_iff F₁' F₂').mp hAB
      exact ⟨congrArg (eqv.symm ∘ Sum.inl) hcross.1,
        congrArg (eqv.symm ∘ Sum.inr) hcross.2⟩
  have hbr₁ : (weakDual H).bridgeReachSet F₁ F₂ =
      {F : InteriorFace H | ∃ F' : InteriorFace H₁, eqv.symm (Sum.inl F') = F} :=
    hcut.bridgeReachSet_eq htree.connected
  have hbr₂ : (weakDual H).bridgeReachSet F₂ F₁ =
      {F : InteriorFace H | ∃ F' : InteriorFace H₁, eqv.symm (Sum.inl F') = F}ᶜ :=
    hcut.compl.bridgeReachSet_eq htree.connected
  have hbr₂' : (weakDual H).bridgeReachSet F₂ F₁ =
      {F : InteriorFace H | ∃ F' : InteriorFace H₂, eqv.symm (Sum.inr F') = F} := by
    rw [hbr₂]
    ext F
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hnot1
      rcases h_eq : eqv F with F₁' | F₂'
      · exact False.elim (hnot1 ⟨F₁', by rw [← h_eq, eqv.symm_apply_apply]⟩)
      · exact ⟨F₂', by rw [← h_eq, eqv.symm_apply_apply]⟩
    · rintro ⟨F₂', rfl⟩ ⟨F₁', h⟩
      exact Sum.inl_ne_inr (eqv.symm.injective h)
  have hsum_left : ∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₁ F₂)).toFinset,
      (F'.1.card - 2) = q.val - p.val - 1 := by
    have hfin_eq : (Set.toFinite ((weakDual H).bridgeReachSet F₁ F₂)).toFinset =
        Finset.univ.image (fun F' : InteriorFace H₁ ↦ eqv.symm (Sum.inl F')) := by
      ext F
      simp only [Set.Finite.mem_toFinset, hbr₁, Set.mem_ofPred_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
    rw [hfin_eq, Finset.sum_image (fun a _ b _ hab ↦ Sum.inl.inj (eqv.symm.injective hab))]
    have hcard_eq : ∀ F' : InteriorFace H₁, (eqv.symm (Sum.inl F')).1.card - 2 = F'.1.card - 2 :=
      fun F' ↦ by change (F'.1.map ι₁).card - 2 = F'.1.card - 2; rw [Finset.card_map]
    simp_rw [hcard_eq]
    rw [sum_interiorFace_card_sub_two_of_isNoncrossingInterval hn₁_ge hNI₁ hwrap₁]
    omega
  have hsum_right : ∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₂ F₁)).toFinset,
      (F'.1.card - 2) = n - (q.val - p.val) - 1 := by
    have hfin_eq : (Set.toFinite ((weakDual H).bridgeReachSet F₂ F₁)).toFinset =
        Finset.univ.image (fun F' : InteriorFace H₂ ↦ eqv.symm (Sum.inr F')) := by
      ext F
      simp only [Set.Finite.mem_toFinset, hbr₂', Set.mem_ofPred_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
    rw [hfin_eq, Finset.sum_image (fun a _ b _ hab ↦ Sum.inr.inj (eqv.symm.injective hab))]
    have hcard_eq : ∀ F' : InteriorFace H₂, (eqv.symm (Sum.inr F')).1.card - 2 = F'.1.card - 2 :=
      fun F' ↦ by change (F'.1.map ι₂).card - 2 = F'.1.card - 2; rw [Finset.card_map]
    simp_rw [hcard_eq]
    rw [sum_interiorFace_card_sub_two_of_isNoncrossingInterval hn₂_ge hNI₂ hwrap₂]
    omega
  exact ⟨F₁, F₂, hF₁_mem, hp₁, hq₁, hF₂_mem, hp₂, hq₂, hadj_F, hsum_left, hsum_right⟩

end Prop3_2

end Papers.arxiv_2508_10077
