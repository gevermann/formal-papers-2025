module

public import Papers.arxiv_2512_17071.ExtensionCore
public import Papers.arxiv_2512_17071.SwapLifts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Extension Lemma and Balanced Orientation Extension Step

Formalizes the single-step extension theorems of Kun–Tóth (`arXiv:2512.17071`):
1. Generic boundary-stub nonemptiness (`nonempty_copyStub_of_grad`) and preservation of
   non-bipartiteness across bridge-gadget subdivision, grid cross-swaps, and `Gad(1)` preimage
   equalization (`not_isBipartiteGraph_swapGraph_of_asm`,
   `not_isBipartiteGraph_extGraph_of_asm`).
2. Universe-stable tower-level carrier `FlowLevel` and the Extension Lemma
   (`exists_extension_step_flow` and `lemma_extension_almost_orthogonal`, matching Section 3.3.2,
   `\label{lemma:extension}`) for `d`-regular (`d ≥ 3`) connected non-bipartite finite graphs with
   `k` bounded rational circulations.
3. Universe-stable tower-level carrier `BalancedLevel` and the balanced-orientation extension step
   (`exists_extension_step_balanced`, matching Section 4.1, `\label{subsec:balanced_orientation}`)
   for `2d`-regular (`d ≥ 2`) connected non-bipartite finite graphs with a balanced orientation.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section GenericExtensionHelpers

/-- If some coordinate `β b₁` is strictly positive on an edge `(u₀, v₁)` of `G`, then placing
all coordinates at the top boundary `K * M_n` produces a boundary stub in `CopyStub G β K M_n D_n`.
-/
theorem nonempty_copyStub_of_grad {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M_n) (hD : 0 < D_n)
    {u₀ v₁ : V} {b₁ : ι} (hadj : G.Adj u₀ v₁) (hpos : 0 < β b₁ (u₀, v₁)) :
    Nonempty (CopyStub G β K M_n D_n) := by
  have hD_ne : (D_n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hqMax : ((K * M_n : ℕ) : ℚ) ∈ boxCoords K M_n D_n := by
    rw [mem_boxCoords_iff]
    refine ⟨K * M_n * D_n, Nat.mul_pos (Nat.mul_pos hK hM) hD, le_rfl, ?_⟩
    push_cast
    field_simp [hD_ne]
  let qMax : BoxCoord K M_n D_n := ⟨((K * M_n : ℕ) : ℚ), hqMax⟩
  let x : BoxVert V ι K M_n D_n := (u₀, fun _ ↦ qMax)
  refine ⟨⟨(x, v₁), isCopyStub_iff.mpr ⟨hadj, b₁, fun hmem ↦ ?_⟩⟩⟩
  have hle : (x.2 b₁).1 + β b₁ (u₀, v₁) ≤ ((K * M_n : ℕ) : ℚ) := boxCoords_le hD hmem
  have hval : (x.2 b₁).1 = ((K * M_n : ℕ) : ℚ) := rfl
  linarith

private lemma swapVerts_gridSwapTuple_not_inr {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (rs : BridgeIdx G β K M_n D_n deg)
    (z : GadVert deg (bridgeLen W rs))
    (hz : ∀ l : Fin (2 * bridgeLen W rs), z ≠ gadLayer l ⟨1, by omega⟩)
    {sw : SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W}
    (hsw : sw ∈ swapList C W hdeg3 hD) :
    Sum.inr ⟨rs, z⟩ ∉ swapVerts sw := by
  obtain ⟨b, rs₀, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', _, _, _, _, heq⟩ := gridSwapTuple_spec C W hdeg3 hD b rs₀ hcan
  intro hmem
  change _ ∈ ({_, _, _, _} : Set _) at hmem
  rw [heq] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, Sigma.mk.injEq] at hmem
  rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    exact hz _ (eq_of_heq h)

private lemma extHom_inl_inl_inl {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) [Fintype G.edgeSet]
    (hquot : ∀ e : G.edgeSet,
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) / deg ^ 2 ≤
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)
    (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n) :
    extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
  (eqHom_inl (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot _).trans
    ((iterEdgeSwapHom_apply _ _ _ _).trans
      ((subdivHom_inl hβ hD hβ_bound hβ_den C W _).trans (asmHom_inl r x)))

private lemma swapGraph_adj_of_subdiv_not_mem {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    {x y : SubdivVert C W} (hadj : (subdivGraph hβ hD hβ_bound hβ_den C W).Adj x y)
    (hx : ∀ sw ∈ swapList C W hdeg3 hD, x ∉ swapVerts sw) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj x y := by
  have hlist := isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W
  rw [iterEdgeSwapGraph_adj_iff hlist]
  refine Or.inl ⟨hadj, fun sw hsw ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx sw hsw (Set.mem_insert _ _)
    · exact hx sw hsw (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx sw hsw (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact hx sw hsw (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Non-bipartiteness of `asmGraph` is preserved by `swapGraph`: every subdivided bridge edge is
traversed by the unswapped fiber `j = 0` odd path of length `2 * m + 3`. -/
theorem not_isBipartiteGraph_swapGraph_of_asm {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hnb : ¬ IsBipartiteGraph (asmGraph hβ hD hβ_bound hβ_den C)) :
    ¬ IsBipartiteGraph (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W) := by
  intro hbip
  rw [isBipartiteGraph_iff] at hbip
  obtain ⟨col, hcol⟩ := hbip
  apply hnb
  rw [isBipartiteGraph_iff]
  refine ⟨fun a ↦ col (Sum.inl a), fun a b hab ↦ ?_⟩
  by_cases hbr : ∀ rs, s(a, b) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)
  · have hsub : (subdivGraph hβ hD hβ_bound hβ_den C W).Adj (Sum.inl a) (Sum.inl b) :=
      (gadSubdivGraph_adj_inl_inl (bridgeLen_pos W) a b).mpr ⟨hab, hbr⟩
    exact hcol _ _ (swapGraph_adj_of_subdiv_not_mem C W hsub fun sw hsw ↦ by
      obtain ⟨b', rs', hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
      exact swapVerts_gridSwapTuple_not_inl C W hdeg3 hD b' rs' hcan a)
  · push Not at hbr
    obtain ⟨rs, hrs⟩ := hbr
    let m := bridgeLen W rs
    have hm : 1 ≤ m := bridgeLen_pos W rs
    let j0 : Fin (deg - 1) := ⟨0, by omega⟩
    have hUL : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inl (bridgeU C rs)) (Sum.inr ⟨rs, gadLeft deg m⟩) :=
      swapGraph_adj_of_subdiv_not_mem C W
        ((gadSubdivGraph_adj_inl_inr (bridgeLen_pos W) (bridgeU C rs) rs
          (gadLeft deg m)).mpr (Or.inl ⟨rfl, rfl⟩))
        (fun sw hsw ↦ by
          obtain ⟨b', rs', hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
          exact swapVerts_gridSwapTuple_not_inl C W hdeg3 hD b' rs' hcan _)
    have hL0 : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inr ⟨rs, gadLeft deg m⟩) (Sum.inr ⟨rs, gadLayer ⟨0, by omega⟩ j0⟩) :=
      swapGraph_adj_of_subdiv_not_mem C W
        ((gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mpr
          ((gadGraph_adj_left_layer hm ⟨0, by omega⟩ j0).mpr rfl))
        (fun _ hsw ↦ swapVerts_gridSwapTuple_not_inr C W hdeg3 hD rs _
          (fun _ h ↦ gadLayer_ne_gadLeft _ _ h.symm) hsw)
    have hcolL : col (Sum.inr ⟨rs, gadLeft deg m⟩) = !col (Sum.inl (bridgeU C rs)) :=
      bool_eq_not_of_ne (hcol _ _ hUL)
    have hcolLayer : ∀ t (ht : t < 2 * m),
        col (Sum.inr ⟨rs, gadLayer ⟨t, ht⟩ j0⟩) =
          if Even t then col (Sum.inl (bridgeU C rs)) else !col (Sum.inl (bridgeU C rs)) := by
      intro t
      induction t with
      | zero =>
        intro ht
        simp only [show Even 0 from ⟨0, rfl⟩, ↓reduceIte]
        rw [bool_eq_not_of_ne (hcol _ _ hL0), hcolL, Bool.not_not]
      | succ k ih =>
        intro hk
        have hstep : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
            (Sum.inr ⟨rs, gadLayer ⟨k, by omega⟩ j0⟩)
            (Sum.inr ⟨rs, gadLayer ⟨k + 1, hk⟩ j0⟩) := by
          refine swapGraph_adj_of_subdiv_not_mem C W
            ((gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mpr ?_)
            (fun _ hsw ↦ swapVerts_gridSwapTuple_not_inr C W hdeg3 hD rs _
              (fun _ h ↦ absurd (congrArg Fin.val (gadLayer_inj.mp h).2) Nat.zero_ne_one) hsw)
          rw [gadGraph_adj_layer_layer hm]
          rcases Nat.even_or_odd k with he | ho
          · exact Or.inl ⟨he, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨ho, rfl, rfl⟩))
        rw [bool_eq_not_of_ne (hcol _ _ hstep), ih (by omega)]
        rcases Nat.even_or_odd k with he | ho
        · have hne : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
          simp [he, hne]
        · have he' : Even (k + 1) := by
            rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
          have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
          simp [he', hne]
    have hlast : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inr ⟨rs, gadLayer ⟨2 * m - 1, by omega⟩ j0⟩) (Sum.inr ⟨rs, gadRight deg m⟩) :=
      swapGraph_adj_of_subdiv_not_mem C W
        ((gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mpr
          ((gadGraph_adj_layer_right hm ⟨2 * m - 1, by omega⟩ j0).mpr rfl))
        (fun _ hsw ↦ swapVerts_gridSwapTuple_not_inr C W hdeg3 hD rs _
          (fun _ h ↦ absurd (congrArg Fin.val (gadLayer_inj.mp h).2) Nat.zero_ne_one) hsw)
    have hRV : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inr ⟨rs, gadRight deg m⟩) (Sum.inl (bridgeV C hD hβ_bound hβ_den rs)) :=
      swapGraph_adj_of_subdiv_not_mem C W
        (((gadSubdivGraph_adj_inl_inr (bridgeLen_pos W) (bridgeV C hD hβ_bound hβ_den rs) rs
          (gadRight deg m)).mpr (Or.inr ⟨rfl, rfl⟩)).symm)
        (fun _ hsw ↦ swapVerts_gridSwapTuple_not_inr C W hdeg3 hD rs _
          (fun _ h ↦ gadLayer_ne_gadRight _ _ h.symm) hsw)
    have hodd_last : ¬ Even (2 * m - 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m - 1, by omega⟩
    have hcolR : col (Sum.inr ⟨rs, gadRight deg m⟩) = col (Sum.inl (bridgeU C rs)) := by
      rw [bool_eq_not_of_ne (hcol _ _ hlast), hcolLayer (2 * m - 1) (by omega)]
      simp [hodd_last]
    have hUV_ne : col (Sum.inl (bridgeU C rs)) ≠ col (Sum.inl (bridgeV C hD hβ_bound hβ_den rs)) :=
      by rw [← hcolR]; exact hcol _ _ hRV
    rcases Sym2.eq_iff.mp hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hUV_ne
    · exact hUV_ne.symm

/-- Non-bipartiteness of `asmGraph` is preserved by the equalized extension `extGraph`. -/
theorem not_isBipartiteGraph_extGraph_of_asm {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) [Fintype G.edgeSet]
    (hquot : ∀ e : G.edgeSet,
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) / deg ^ 2 ≤
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)
    (hnb : ¬ IsBipartiteGraph (asmGraph hβ hD hβ_bound hβ_den C)) :
    ¬ IsBipartiteGraph (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
  eqGraph_not_isBipartite (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega)
    (not_isBipartiteGraph_swapGraph_of_asm C W hnb)

end GenericExtensionHelpers

section FlowExtensionLemma

/-- Universe-`0` tower-level state for the general circulation Extension Lemma: a finite
`d`-regular connected non-bipartite graph `G` with `k` rational circulations bounded by `M` with
common denominator dividing `D` and dimension-room bound `2 * k < (d - 2) * |V| + 2`. -/
structure FlowLevel (d k M D : ℕ) : Type 1 where
  /-- Finite vertex type at this tower level. -/
  V : Type
  /-- Finiteness instance on `V`. -/
  fintypeV : Fintype V
  /-- Nonemptiness instance on `V`. -/
  nonemptyV : Nonempty V
  /-- Decidable equality on `V`. -/
  decEqV : DecidableEq V
  /-- Underlying `d`-regular finite simple graph. -/
  G : SimpleGraph V
  /-- Decidable adjacency on `G`. -/
  decRelG : DecidableRel G.Adj
  /-- `G` is `d`-regular. -/
  hreg : ∀ u : V, (G.neighborSet u).ncard = d
  /-- `G` is connected. -/
  hconn : G.Connected
  /-- `G` is non-bipartite. -/
  hnb : ¬ IsBipartiteGraph G
  /-- Dimension-room bound `2 * k < (d - 2) * |V| + 2`. -/
  hcard : 2 * k < (d - 2) * @Fintype.card V fintypeV + 2
  /-- `k` finite circulations on `G`. -/
  α : Fin k → V × V → ℝ
  /-- Each `α i` is a finite circulation on `G`. -/
  hα_circ : ∀ i : Fin k, @IsFiniteCirculation V fintypeV G (α i)
  /-- Each `α i` vanishes on non-edges. -/
  hα_zero : ∀ i : Fin k, ∀ u v : V, ¬ G.Adj u v → α i (u, v) = 0
  /-- Uniform supremum bound `|α i (u, v)| ≤ M` on edges. -/
  hα_bound : ∀ i : Fin k, ∀ u v : V, G.Adj u v → |α i (u, v)| ≤ (M : ℝ)
  /-- Common denominator `D`: each edge value lies in `(1 / D) ℤ`. -/
  hα_den : ∀ i : Fin k, ∀ u v : V, G.Adj u v → ∃ z : ℤ, α i (u, v) = (z : ℝ) / (D : ℝ)

/-- `Fintype` instance on `L.V`. -/
scoped instance instFintypeFlowLevel {d k M D : ℕ} (L : FlowLevel d k M D) : Fintype L.V :=
  L.fintypeV

/-- `Nonempty` instance on `L.V`. -/
scoped instance instNonemptyFlowLevel {d k M D : ℕ} (L : FlowLevel d k M D) : Nonempty L.V :=
  L.nonemptyV

/-- `DecidableEq` instance on `L.V`. -/
scoped instance instDecidableEqFlowLevel {d k M D : ℕ} (L : FlowLevel d k M D) :
    DecidableEq L.V :=
  L.decEqV

/-- `DecidableRel` instance on `L.G.Adj`. -/
scoped instance instDecidableRelFlowLevel {d k M D : ℕ} (L : FlowLevel d k M D) :
    DecidableRel L.G.Adj :=
  L.decRelG

/-- Single-step extension lemma for `k` bounded rational circulations: given a
`FlowLevel d k M D` with `3 ≤ d` and `0 < D`, an even cutoff `M_n ≥ 2`, and tolerances `ε > 0`,
`θ > 0`, constructs a next level `L' : FlowLevel d k M D`, a `d`-proper homomorphism
`f : L'.V → L.V`, a bad vertex set `U ⊆ L'.V` of fraction `< θ`, a finite `ε / 2`-net `ℬ` of
orthogonal edge functions bounded by `M_n`, and a box scale `K` with `K * M_n`-bounded
`M_n`-Lipschitz potentials extending every `β ∈ ℬ` outside `U`, while preserving the circulations
outside `U` and perturbing their inner products by at most `2 * θ * M ^ 2`. -/
theorem exists_extension_step_flow {d k M D : ℕ} (hd : 3 ≤ d) (hD : 0 < D)
    (L : FlowLevel d k M D) {M_n : ℕ} (hM_n : 2 ≤ M_n) (hM_even : Even M_n)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (L' : FlowLevel d k M D) (f : L'.V → L.V) (U : Set L'.V)
      (ℬ : Set (L.V × L.V → ℝ)) (K : ℕ),
      IsDProperStep L'.G L.G f d ∧
      2 * Fintype.card L.V ≤ Fintype.card L'.V ∧
      (U.ncard : ℝ) / (Fintype.card L'.V : ℝ) < θ ∧
      (∀ u : L'.V, u ∉ U → Set.BijOn f (L'.G.neighborSet u) (L.G.neighborSet (f u))) ∧
      (∀ i : Fin k, ∀ u v : L'.V, L'.G.Adj u v → u ∉ U → L'.α i (u, v) = L.α i (f u, f v)) ∧
      (∀ i j : Fin k, |finiteEdgeInner L'.G (L'.α i) (L'.α j) -
        finiteEdgeInner L.G (L.α i) (L.α j)| ≤ 2 * θ * (M : ℝ) ^ 2) ∧
      (ℬ.Finite ∧ ∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (M_n : ℝ)) ∧
      (∀ w : L.V × L.V → ℝ,
        (∀ u v : L.V, L.G.Adj u v → w (v, u) = -w (u, v)) →
        (∀ i : Fin k, finiteEdgeInner L.G (L.α i) w = 0) →
        (∀ u v : L.V, L.G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < ε / 2) ∧
      (∀ β ∈ ℬ, ∃ h_β : L'.V → ℝ,
        (∀ u : L'.V, |h_β u| ≤ ((K * M_n : ℕ) : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → |h_β v - h_β u| ≤ (M_n : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → u ∉ U → h_β v - h_β u = β (f u, f v))) := by
  classical
  have hdeg : ∀ u : L.V, L.G.degree u = d := fun u ↦ by
    rw [← SimpleGraph.ncard_neighborSet, L.hreg u]
  let α_rat : Fin k → L.V × L.V → ℚ := fun i p ↦
    if h : L.G.Adj p.1 p.2 then ((Classical.choose (L.hα_den i p.1 p.2 h) : ℤ) : ℚ) / (D : ℚ) else 0
  have hα_rat_cast : ∀ i p, (α_rat i p : ℝ) = L.α i p := fun i ⟨u, v⟩ ↦ by
    dsimp only [α_rat]
    split_ifs with h
    · push_cast
      exact (Classical.choose_spec (L.hα_den i u v h)).symm
    · rw [Rat.cast_zero, L.hα_zero i u v h]
  have hα_rat_circ : ∀ i : Fin k, IsFiniteCirculation L.G (fun p ↦ (α_rat i p : ℝ)) := fun i ↦ by
    convert L.hα_circ i using 1
    exact funext (hα_rat_cast i)
  obtain ⟨N, D_n, β, b₀, hN, hD_n, hβ, _, hβ_bound, hβ_den, h_orth_rat, hβ_grad, hb₀_walk, hnet⟩ :=
    exists_rat_net L.G L.hconn hd L.hreg α_rat hα_rat_circ L.hcard (by omega : 1 ≤ M_n) hε
  have h_orth : ∀ (i : Fin k) (b : Fin N),
      finiteEdgeInner L.G (L.α i) (fun p ↦ (β b p : ℝ)) = 0 := fun i b ↦ by
    have h := h_orth_rat b i
    rwa [show (fun p ↦ (α_rat i p : ℝ)) = L.α i from funext (hα_rat_cast i)] at h
  let u₀ : L.V := Classical.arbitrary L.V
  obtain ⟨b₁, _, _, ⟨v₁, hadj₀, hpos₀⟩, _⟩ := hβ_grad u₀
  obtain ⟨W⟩ := exists_stubWalks_nonBipartite (ι := Fin N) L.hconn L.hnb hadj₀
  let B_vert : ℕ := flowSurgeryVertBound d k M D (Fintype.card L.V)
  let L_walk : ℕ := maxStubWalkLen W
  let K : ℕ := max 2 (extKThresh B_vert L_walk (Fintype.card (Fin N)) d (Fintype.card L.V) θ)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_thresh : extKThresh B_vert L_walk (Fintype.card (Fin N)) d (Fintype.card L.V) θ ≤ K :=
    le_max_right _ _
  have hN_card2 : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  have hN_card1 : 1 ≤ Fintype.card (Fin N) := by omega
  let C : AssembledCore L.G β K M_n D_n d :=
    flowAssembledCore hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD L.hα_circ
      L.hα_bound L.hα_den hβ_bound hβ_den h_orth
  have hB : C.P_vertBound ≤ B_vert :=
    (flowAssembledCore_vertBound hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD L.hα_circ
      L.hα_bound L.hα_den hβ_bound hβ_den h_orth).le
  have hquot := swapHom_quot_le_of_thresh hdeg hβ hd hD_n hβ_bound hβ_den hN_card1 C W hB le_rfl
    hK_thresh
  let V' : Type := ExtVert hβ hd hD_n hβ_bound hβ_den C W hquot
  let G' : SimpleGraph V' := extGraph hβ hd hD_n hβ_bound hβ_den C W hquot
  let f : G' →g L.G := extHom hβ hd hD_n hβ_bound hβ_den C W hquot
  let U : Set V' := extBadVerts hβ hd hD_n hβ_bound hβ_den C W hquot
  let sf := fun i : Fin k ↦ swapFlow hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD
    L.hα_circ L.hα_bound L.hα_den hβ_bound hβ_den h_orth W i
  let α' : Fin k → V' × V' → ℝ := fun i ↦
    eqFlow (swapHom hβ hd hD_n hβ_bound hβ_den C W) d
      (swapMaxPreimage hβ hd hD_n hβ_bound hβ_den C W) hquot hd (sf i)
  have h2V : 2 * Fintype.card L.V ≤ Fintype.card V' :=
    two_mul_card_le_card_extVert hβ hd hD_n hβ_bound hβ_den C W hquot hdeg hK2 (by omega) hN_card1
  have hneV' : Nonempty V' :=
    Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := L.V); omega)
  have hreg' : ∀ u : V', (G'.neighborSet u).ncard = d := fun u ↦ by
    rw [SimpleGraph.ncard_neighborSet]
    exact extGraph_degree hβ hd hD_n hβ_bound hβ_den C W hquot hdeg u
  have hconn' : G'.Connected :=
    extGraph_connected hβ hd hD_n hβ_bound hβ_den C W hquot L.hconn hK2 (by omega) hβ_grad b₀
      hb₀_walk
  have hnb' : ¬ IsBipartiteGraph G' :=
    not_isBipartiteGraph_extGraph_of_asm C W hquot
      (not_isBipartiteGraph_asmGraph_of_nonempty hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb
        hD L.hα_circ L.hα_bound L.hα_den hβ_bound hβ_den h_orth
        (nonempty_copyStub_of_grad (by omega) (by omega) hD_n hadj₀ hpos₀))
  have hcard' : 2 * k < (d - 2) * Fintype.card V' + 2 := by
    have hleV : Fintype.card L.V ≤ Fintype.card V' := by omega
    have hmul : (d - 2) * Fintype.card L.V ≤ (d - 2) * Fintype.card V' :=
      Nat.mul_le_mul_left (d - 2) hleV
    have hLcard := L.hcard
    omega
  have hα'_circ : ∀ i : Fin k, IsFiniteCirculation G' (α' i) := fun i ↦
    isFiniteCirculation_eqFlow _ d _ hquot hd
      (isFiniteCirculation_swapFlow hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD
        L.hα_circ L.hα_bound L.hα_den hβ_bound hβ_den h_orth W i)
  have hα'_zero : ∀ i u v, ¬ G'.Adj u v → α' i (u, v) = 0 := fun i u v hnot ↦
    eqFlow_eq_zero_of_not_adj _ d _ hquot hd (sf i) hnot
  have hα'_bound : ∀ i u v, G'.Adj u v → |α' i (u, v)| ≤ (M : ℝ) := fun i u v _ ↦
    abs_eqFlow_le _ d _ hquot hd (Nat.cast_nonneg M)
      (fun a b _ ↦ abs_swapFlow_le hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD
        L.hα_circ L.hα_bound L.hα_den hβ_bound hβ_den h_orth W i (a, b)) u v
  have hα'_den : ∀ i u v, G'.Adj u v → ∃ z : ℤ, α' i (u, v) = (z : ℝ) / (D : ℝ) := fun i u v _ ↦
    eqFlow_denom _ d _ hquot hd
      (fun a b _ ↦ swapFlow_denom hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD
        L.hα_circ L.hα_bound L.hα_den hβ_bound hβ_den h_orth W i (a, b)) u v
  let L' : FlowLevel d k M D :=
    { V := V'
      fintypeV := inferInstance
      nonemptyV := hneV'
      decEqV := Classical.decEq V'
      G := G'
      decRelG := Classical.decRel G'.Adj
      hreg := hreg'
      hconn := hconn'
      hnb := hnb'
      hcard := hcard'
      α := α'
      hα_circ := hα'_circ
      hα_zero := hα'_zero
      hα_bound := hα'_bound
      hα_den := hα'_den }
  have hprop : IsDProperStep G' L.G f d :=
    isDProperStep_extHom hβ hd hD_n hβ_bound hβ_den C W hquot hdeg (by omega) (by omega) hN_card1
  have hU_ratio : (U.ncard : ℝ) / (Fintype.card V' : ℝ) < θ :=
    extBadVerts_ratio_lt hβ hd hD_n hβ_bound hβ_den C W hquot hdeg (by omega) hN_card1 hB le_rfl
      hθ hK_thresh
  have hbij : ∀ u : V', u ∉ U → Set.BijOn f (G'.neighborSet u) (L.G.neighborSet (f u)) :=
    fun u hu ↦ (extGraph_good_localBij_and_grad hβ hd hD_n hβ_bound hβ_den C W hquot hu).1
  have hα_agree : ∀ i : Fin k, ∀ u v : V', G'.Adj u v → u ∉ U → α' i (u, v) = L.α i (f u, f v) := by
    intro i u v huv hu
    rw [mem_extBadVerts_iff, not_not, mem_extGoodVerts_iff] at hu
    obtain ⟨r, x, rfl, hx, hnot_bad⟩ := hu
    obtain ⟨x', rfl, hadj_box⟩ :=
      (extGraph_adj_of_good hβ hd hD_n hβ_bound hβ_den C W hquot hx hnot_bad v).mp huv
    have hadj_swap : (swapGraph hβ hd hD_n hβ_bound hβ_den C W).Adj
        (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, x'))) :=
      ((swap_inl_clean hβ hd hD_n hβ_bound hβ_den C W).2 r x hx _).mpr ⟨x', rfl, hadj_box⟩
    have hfx : f (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
      extHom_inl_inl_inl C W hquot r x
    have hfx' : f (Sum.inl (Sum.inl (Sum.inl (r, x')))) = x'.1 :=
      extHom_inl_inl_inl C W hquot r x'
    rw [hfx, hfx']
    exact (eqFlow_inl_inl_of_adj_not_mem_bad _ d _ hquot hd (sf i) hadj_swap hnot_bad).trans
      (swapFlow_inl_inl hβ hK2 hN_card2 hM_even hD_n hd hdeg L.hconn L.hnb hD L.hα_circ
        L.hα_bound L.hα_den hβ_bound hβ_den h_orth W i r hadj_box)
  have hinner : ∀ i j : Fin k,
      |finiteEdgeInner G' (α' i) (α' j) - finiteEdgeInner L.G (L.α i) (L.α j)| ≤
        2 * θ * (M : ℝ) ^ 2 := fun i j ↦ by
    have h1 := abs_finiteEdgeInner_sub_le_of_good (by omega : 1 ≤ d) hprop U (Nat.cast_nonneg M)
      (hα'_bound i) (hα'_bound j) (L.hα_bound i) (L.hα_bound j) hbij
      (fun u hu v huv ↦ ⟨hα_agree i u v huv hu, hα_agree j u v huv hu⟩)
    exact h1.trans (by nlinarith [sq_nonneg (M : ℝ)])
  let ℬ : Set (L.V × L.V → ℝ) := Set.range (fun b : Fin N ↦ fun p : L.V × L.V ↦ (β b p : ℝ))
  refine ⟨L', f, U, ℬ, K, hprop, h2V, hU_ratio, hbij, hα_agree, hinner, ?_, ?_, ?_⟩
  · refine ⟨Set.finite_range _, ?_⟩
    rintro _ ⟨b, rfl⟩ u v huv
    have hb : (|β b (u, v)| : ℝ) ≤ ((M_n : ℚ) : ℝ) := by exact_mod_cast hβ_bound b u v huv
    simpa [Rat.cast_abs] using hb
  · intro w hw_anti hw_orth hw_bound
    have hw_orth' : ∀ i : Fin k, finiteEdgeInner L.G (fun p ↦ (α_rat i p : ℝ)) w = 0 := fun i ↦ by
      rw [show (fun p ↦ (α_rat i p : ℝ)) = L.α i from funext (hα_rat_cast i)]
      exact hw_orth i
    obtain ⟨b, hb⟩ := hnet w hw_anti hw_orth' hw_bound
    exact ⟨fun p ↦ (β b p : ℝ), ⟨b, rfl⟩, hb⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨extPot hβ hd hD_n hβ_bound hβ_den C W hquot b, ?_, ?_, ?_⟩
    · intro u
      simpa [Nat.cast_mul] using abs_extPot_le hβ hd hD_n hβ_bound hβ_den C W hquot b u
    · intro u v huv
      exact abs_extPot_sub_le hβ hd hD_n hβ_bound hβ_den C W hquot hM_n b huv
    · intro u v huv hu
      exact (extGraph_good_localBij_and_grad hβ hd hD_n hβ_bound hβ_den C W hquot hu).2 v huv b

/-- Almost-orthogonal extension step: preserves the inductive inner-product bound
`|⟨α_i, α_j⟩| ≤ 1 / (2 * k) - 1 / (2 * k + 2 * n)` from step `n` to step `n + 1` along with all
regularity, connectivity, non-bipartiteness, properness, net, and potential guarantees. -/
theorem lemma_extension_almost_orthogonal {d k M D : ℕ} (hd : 3 ≤ d) (hD : 0 < D)
    (L : FlowLevel d k M D) (n : ℕ)
    (horth : ∀ i j : Fin k, i ≠ j →
      |finiteEdgeInner L.G (L.α i) (L.α j)| ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) + 2 * (n : ℝ)))
    {M_n : ℕ} (hM_n : 2 ≤ M_n) (hM_even : Even M_n)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (L' : FlowLevel d k M D) (f : L'.V → L.V) (U : Set L'.V)
      (ℬ : Set (L.V × L.V → ℝ)) (K : ℕ),
      IsDProperStep L'.G L.G f d ∧
      2 * Fintype.card L.V ≤ Fintype.card L'.V ∧
      (U.ncard : ℝ) / (Fintype.card L'.V : ℝ) < θ ∧
      (∀ u : L'.V, u ∉ U → Set.BijOn f (L'.G.neighborSet u) (L.G.neighborSet (f u))) ∧
      (∀ i : Fin k, ∀ u v : L'.V, L'.G.Adj u v → u ∉ U → L'.α i (u, v) = L.α i (f u, f v)) ∧
      (∀ i j : Fin k, i ≠ j →
        |finiteEdgeInner L'.G (L'.α i) (L'.α j)| ≤
          1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) + 2 * ((n + 1 : ℕ) : ℝ))) ∧
      (ℬ.Finite ∧ ∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (M_n : ℝ)) ∧
      (∀ w : L.V × L.V → ℝ,
        (∀ u v : L.V, L.G.Adj u v → w (v, u) = -w (u, v)) →
        (∀ i : Fin k, finiteEdgeInner L.G (L.α i) w = 0) →
        (∀ u v : L.V, L.G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < ε / 2) ∧
      (∀ β ∈ ℬ, ∃ h_β : L'.V → ℝ,
        (∀ u : L'.V, |h_β u| ≤ ((K * M_n : ℕ) : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → |h_β v - h_β u| ≤ (M_n : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → u ∉ U → h_β v - h_β u = β (f u, f v))) := by
  by_cases hk : k = 0
  · subst hk
    obtain ⟨L', f, U, ℬ, K, hprop, h2V, hU, hbij, hagree, _, hℬ, hnet, hext⟩ :=
      exists_extension_step_flow hd hD L hM_n hM_even hε hθ
    exact ⟨L', f, U, ℬ, K, hprop, h2V, hU, hbij, hagree, fun i ↦ Fin.elim0 i, hℬ, hnet, hext⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let M1 : ℝ := ((max M 1 : ℕ) : ℝ)
    have hM1_pos : 0 < M1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
    have hM_le : (M : ℝ) ≤ M1 := Nat.cast_le.mpr (le_max_left M 1)
    let θ' : ℝ := min θ (1 / (4 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ)) * M1 ^ 2))
    have hθ'_pos : 0 < θ' := lt_min hθ (by positivity)
    obtain ⟨L', f, U, ℬ, K, hprop, h2V, hU, hbij, hagree, hinner, hℬ, hnet, hext⟩ :=
      exists_extension_step_flow hd hD L hM_n hM_even hε hθ'_pos
    refine ⟨L', f, U, ℬ, K, hprop, h2V, hU.trans_le (min_le_left _ _), hbij, hagree, ?_,
      hℬ, hnet, hext⟩
    intro i j hij
    have hstep_le : 2 * θ' * (M : ℝ) ^ 2 ≤
        1 / (2 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ))) := by
      have hMsq : (M : ℝ) ^ 2 ≤ M1 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have hθ'_r : θ' ≤ 1 / (4 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ)) * M1 ^ 2) :=
        min_le_right _ _
      calc 2 * θ' * (M : ℝ) ^ 2
          ≤ 2 * (1 / (4 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ)) * M1 ^ 2)) * M1 ^ 2 := by
            have h1 : 2 * θ' ≤
                2 * (1 / (4 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ)) * M1 ^ 2)) := by
              linarith
            exact mul_le_mul h1 hMsq (sq_nonneg _) (by positivity)
        _ = 1 / (2 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ))) := by
            field_simp [hM1_pos.ne']
            ring
    have hgap :
        (1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) + 2 * (n : ℝ))) +
          1 / (2 * ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ))) =
          1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) + 2 * ((n + 1 : ℕ) : ℝ)) := by
      have hkn : (k : ℝ) + (n : ℝ) ≠ 0 := by positivity
      have hkn1 : (k : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
      have hden1 : 2 * (k : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
      have hden2 : 2 * (k : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      push_cast
      field_simp [hkn, hkn1, hden1, hden2]
      ring
    have htri : |finiteEdgeInner L'.G (L'.α i) (L'.α j)| ≤
        |finiteEdgeInner L.G (L.α i) (L.α j)| +
          |finiteEdgeInner L'.G (L'.α i) (L'.α j) - finiteEdgeInner L.G (L.α i) (L.α j)| := by
      have h := abs_add_le (finiteEdgeInner L.G (L.α i) (L.α j))
        (finiteEdgeInner L'.G (L'.α i) (L'.α j) - finiteEdgeInner L.G (L.α i) (L.α j))
      simpa only [add_sub_cancel] using h
    linarith [horth i j hij, hinner i j]

end FlowExtensionLemma

section BalancedExtensionLemma

/-- Universe-`0` tower-level state for the balanced-orientation extension step: a finite
`2 * d`-regular connected non-bipartite graph `G` equipped with a balanced orientation `o`
vanishing on non-edges. -/
structure BalancedLevel (d : ℕ) : Type 1 where
  /-- Finite vertex type at this tower level. -/
  V : Type
  /-- Finiteness instance on `V`. -/
  fintypeV : Fintype V
  /-- Nonemptiness instance on `V`. -/
  nonemptyV : Nonempty V
  /-- Decidable equality on `V`. -/
  decEqV : DecidableEq V
  /-- Underlying `2 * d`-regular finite simple graph. -/
  G : SimpleGraph V
  /-- Decidable adjacency on `G`. -/
  decRelG : DecidableRel G.Adj
  /-- `G` is `2 * d`-regular. -/
  hreg : ∀ u : V, (G.neighborSet u).ncard = 2 * d
  /-- `G` is connected. -/
  hconn : G.Connected
  /-- `G` is non-bipartite. -/
  hnb : ¬ IsBipartiteGraph G
  /-- Balanced orientation edge function on `G`. -/
  o : V × V → ℝ
  /-- `o` is a balanced orientation of `G`. -/
  ho : G.IsBalancedOrientation o
  /-- `o` vanishes on non-edges. -/
  ho_zero : ∀ u v : V, ¬ G.Adj u v → o (u, v) = 0

/-- `Fintype` instance on `L.V`. -/
scoped instance instFintypeBalancedLevel {d : ℕ} (L : BalancedLevel d) : Fintype L.V :=
  L.fintypeV

/-- `Nonempty` instance on `L.V`. -/
scoped instance instNonemptyBalancedLevel {d : ℕ} (L : BalancedLevel d) : Nonempty L.V :=
  L.nonemptyV

/-- `DecidableEq` instance on `L.V`. -/
scoped instance instDecidableEqBalancedLevel {d : ℕ} (L : BalancedLevel d) : DecidableEq L.V :=
  L.decEqV

/-- `DecidableRel` instance on `L.G.Adj`. -/
scoped instance instDecidableRelBalancedLevel {d : ℕ} (L : BalancedLevel d) :
    DecidableRel L.G.Adj :=
  L.decRelG

/-- Single-step extension lemma for balanced orientations: given a `BalancedLevel d` (`2 ≤ d`),
cutoff `M_n ≥ 2`, and tolerances `ε > 0`, `θ > 0`, constructs a next level `L' : BalancedLevel d`,
a `2 * d`-proper homomorphism `f : L'.V → L.V`, a bad vertex set `U ⊆ L'.V` of fraction `< θ`, a
finite `ε / 2`-net `ℬ` of edge functions orthogonal to `L.o` and bounded by `M_n`, and a box scale
`K` with `K * M_n`-bounded `M_n`-Lipschitz potentials extending every `β ∈ ℬ` outside `U`, while
preserving the balanced orientation outside `U`. -/
theorem exists_extension_step_balanced {d : ℕ} (hd : 2 ≤ d) (L : BalancedLevel d)
    {M_n : ℕ} (hM_n : 2 ≤ M_n) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (L' : BalancedLevel d) (f : L'.V → L.V) (U : Set L'.V)
      (ℬ : Set (L.V × L.V → ℝ)) (K : ℕ),
      IsDProperStep L'.G L.G f (2 * d) ∧
      2 * Fintype.card L.V ≤ Fintype.card L'.V ∧
      (U.ncard : ℝ) / (Fintype.card L'.V : ℝ) < θ ∧
      (∀ u : L'.V, u ∉ U → Set.BijOn f (L'.G.neighborSet u) (L.G.neighborSet (f u))) ∧
      (∀ u v : L'.V, L'.G.Adj u v → u ∉ U → L'.o (u, v) = L.o (f u, f v)) ∧
      |finiteEdgeInner L'.G L'.o L'.o - finiteEdgeInner L.G L.o L.o| ≤ 2 * θ ∧
      (ℬ.Finite ∧ ∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (M_n : ℝ)) ∧
      (∀ w : L.V × L.V → ℝ,
        (∀ u v : L.V, L.G.Adj u v → w (v, u) = -w (u, v)) →
        finiteEdgeInner L.G L.o w = 0 →
        (∀ u v : L.V, L.G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < ε / 2) ∧
      (∀ β ∈ ℬ, ∃ h_β : L'.V → ℝ,
        (∀ u : L'.V, |h_β u| ≤ ((K * M_n : ℕ) : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → |h_β v - h_β u| ≤ (M_n : ℝ)) ∧
        (∀ u v : L'.V, L'.G.Adj u v → u ∉ U → h_β v - h_β u = β (f u, f v))) := by
  classical
  have hdeg : ∀ u : L.V, L.G.degree u = 2 * d := fun u ↦ by
    rw [← SimpleGraph.ncard_neighborSet, L.hreg u]
  have ho_lf := (SimpleGraph.isBalancedOrientation_iff_locallyFinite L.G L.o).mp L.ho
  have ho_circ : IsFiniteCirculation L.G L.o := by
    refine isFiniteCirculation_iff.mpr ⟨fun u v _ ↦ ho_lf.1 u v, fun u ↦ ?_⟩
    rw [finiteVertexSum_eq_sum_neighborFinset]
    exact ho_lf.2.2 u
  have ho_mem : ∀ u v : L.V, L.G.Adj u v → L.o (u, v) ∈ ({1, -1} : Set ℝ) := fun u v huv ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using ho_lf.2.1 u v huv
  have ho_abs : ∀ u v : L.V, L.G.Adj u v → |L.o (u, v)| ≤ 1 := fun u v huv ↦ by
    rcases ho_lf.2.1 u v huv with h | h <;> norm_num [h]
  let o_rat : Fin 1 → L.V × L.V → ℚ := fun _ p ↦
    if L.G.Adj p.1 p.2 then (if L.o p = 1 then 1 else -1) else 0
  have ho_rat_cast : ∀ (i : Fin 1) (p : L.V × L.V), (o_rat i p : ℝ) = L.o p := fun _ ⟨u, v⟩ ↦ by
    dsimp only [o_rat]
    by_cases huv : L.G.Adj u v
    · simp only [huv, ↓reduceIte]
      rcases ho_lf.2.1 u v huv with h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
    · simp [huv, L.ho_zero u v huv]
  have ho_rat_circ : ∀ i : Fin 1, IsFiniteCirculation L.G (fun p ↦ (o_rat i p : ℝ)) := fun i ↦ by
    convert ho_circ using 1
    exact funext (ho_rat_cast i)
  have hcard_bal : 2 * 1 < (2 * d - 2) * Fintype.card L.V + 2 := by
    have hV : 1 ≤ Fintype.card L.V := Fintype.card_pos
    have h2 : 2 ≤ 2 * d - 2 := by omega
    nlinarith
  obtain ⟨N, D_n, β, b₀, hN, hD_n, hβ, _, hβ_bound, hβ_den, h_orth_rat, hβ_grad, hb₀_walk, hnet⟩ :=
    exists_rat_net L.G L.hconn (by omega : 3 ≤ 2 * d) L.hreg o_rat ho_rat_circ hcard_bal
      (by omega : 1 ≤ M_n) hε
  have h_orth : ∀ b : Fin N, finiteEdgeInner L.G L.o (fun p ↦ (β b p : ℝ)) = 0 := fun b ↦ by
    have h := h_orth_rat b 0
    rwa [show (fun p ↦ (o_rat 0 p : ℝ)) = L.o from funext (ho_rat_cast 0)] at h
  let u₀ : L.V := Classical.arbitrary L.V
  obtain ⟨b₁, _, _, ⟨v₁, hadj₀, hpos₀⟩, _⟩ := hβ_grad u₀
  obtain ⟨W⟩ := exists_stubWalks_nonBipartite (ι := Fin N) L.hconn L.hnb hadj₀
  let B_vert : ℕ := combSurgeryVertBound d (Fintype.card L.V)
  let L_walk : ℕ := maxStubWalkLen W
  let K : ℕ := max 2 (extKThresh B_vert L_walk (Fintype.card (Fin N)) (2 * d) (Fintype.card L.V) θ)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_thresh :
      extKThresh B_vert L_walk (Fintype.card (Fin N)) (2 * d) (Fintype.card L.V) θ ≤ K :=
    le_max_right _ _
  have hN_card1 : 1 ≤ Fintype.card (Fin N) := by simp only [Fintype.card_fin]; omega
  let C : AssembledCore L.G β K M_n D_n (2 * d) :=
    balancedAssembledCore hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ ho_mem hβ_bound hβ_den h_orth
  have hB : C.P_vertBound ≤ B_vert :=
    (balancedAssembledCore_vertBound hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ ho_mem hβ_bound
      hβ_den h_orth).le
  have hquot := swapHom_quot_le_of_thresh hdeg hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
    hN_card1 C W hB le_rfl hK_thresh
  let V' : Type := ExtVert hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot
  let G' : SimpleGraph V' := extGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot
  let f : G' →g L.G := extHom hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot
  let U : Set V' := extBadVerts hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot
  let so := swapBalancedOrient hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ ho_mem hβ_bound hβ_den
    h_orth W
  let o' : V' × V' → ℝ :=
    eqBalancedOrient (swapHom hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W) d
      (swapMaxPreimage hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W) hquot so
  have h2V : 2 * Fintype.card L.V ≤ Fintype.card V' :=
    two_mul_card_le_card_extVert hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hdeg hK2
      (by omega) hN_card1
  have hneV' : Nonempty V' :=
    Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := L.V); omega)
  have hreg' : ∀ u : V', (G'.neighborSet u).ncard = 2 * d := fun u ↦ by
    rw [SimpleGraph.ncard_neighborSet]
    exact extGraph_degree hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hdeg u
  have hconn' : G'.Connected :=
    extGraph_connected hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot L.hconn hK2
      (by omega) hβ_grad b₀ hb₀_walk
  have hnb' : ¬ IsBipartiteGraph G' :=
    not_isBipartiteGraph_extGraph_of_asm C W hquot
      (not_isBipartiteGraph_balancedAsmGraph_of_nonempty hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ
        ho_mem hβ_bound hβ_den h_orth
        (nonempty_copyStub_of_grad (by omega) (by omega) hD_n hadj₀ hpos₀))
  have ho' : G'.IsBalancedOrientation o' :=
    isBalancedOrientation_eqBalancedOrient _ d _ hquot hd
      (isBalancedOrientation_swapBalancedOrient hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ ho_mem
        hβ_bound hβ_den h_orth W)
  have ho'_zero : ∀ u v : V', ¬ G'.Adj u v → o' (u, v) = 0 := fun u v hnot ↦
    eqBalancedOrient_eq_zero_of_not_adj _ d _ hquot so hnot
  have ho'_abs : ∀ u v : V', G'.Adj u v → |o' (u, v)| ≤ 1 := fun u v huv ↦ by
    rcases ((SimpleGraph.isBalancedOrientation_iff_locallyFinite G' o').mp ho').2.1 u v huv with
      h | h <;> norm_num [h]
  let L' : BalancedLevel d :=
    { V := V'
      fintypeV := inferInstance
      nonemptyV := hneV'
      decEqV := Classical.decEq V'
      G := G'
      decRelG := Classical.decRel G'.Adj
      hreg := hreg'
      hconn := hconn'
      hnb := hnb'
      o := o'
      ho := ho'
      ho_zero := ho'_zero }
  have hprop : IsDProperStep G' L.G f (2 * d) :=
    isDProperStep_extHom hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hdeg
      (by omega) (by omega) hN_card1
  have hU_ratio : (U.ncard : ℝ) / (Fintype.card V' : ℝ) < θ :=
    extBadVerts_ratio_lt hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hdeg (by omega)
      hN_card1 hB le_rfl hθ hK_thresh
  have hbij : ∀ u : V', u ∉ U → Set.BijOn f (G'.neighborSet u) (L.G.neighborSet (f u)) :=
    fun u hu ↦
      (extGraph_good_localBij_and_grad hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot
        hu).1
  have ho_agree : ∀ u v : V', G'.Adj u v → u ∉ U → o' (u, v) = L.o (f u, f v) := by
    intro u v huv hu
    rw [mem_extBadVerts_iff, not_not, mem_extGoodVerts_iff] at hu
    obtain ⟨r, x, rfl, hx, hnot_bad⟩ := hu
    obtain ⟨x', rfl, hadj_box⟩ :=
      (extGraph_adj_of_good hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hx hnot_bad
        v).mp huv
    have hadj_swap : (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W).Adj
        (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, x'))) :=
      ((swap_inl_clean hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W).2 r x hx _).mpr
        ⟨x', rfl, hadj_box⟩
    have hfx : f (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
      extHom_inl_inl_inl C W hquot r x
    have hfx' : f (Sum.inl (Sum.inl (Sum.inl (r, x')))) = x'.1 :=
      extHom_inl_inl_inl C W hquot r x'
    rw [hfx, hfx']
    exact (eqBalancedOrient_inl_inl_of_adj_not_mem_bad _ d _ hquot so hadj_swap hnot_bad).trans
      (swapBalancedOrient_inl_inl hβ hK2 hD_n hd hdeg L.hconn L.hnb ho_circ ho_mem hβ_bound hβ_den
        h_orth W r hadj_box)
  have hinner : |finiteEdgeInner G' o' o' - finiteEdgeInner L.G L.o L.o| ≤ 2 * θ := by
    have h1 := abs_finiteEdgeInner_sub_le_of_good (by omega : 1 ≤ 2 * d) hprop U zero_le_one
      ho'_abs ho'_abs ho_abs ho_abs hbij
      (fun u hu v huv ↦ ⟨ho_agree u v huv hu, ho_agree u v huv hu⟩)
    nlinarith
  let ℬ : Set (L.V × L.V → ℝ) := Set.range (fun b : Fin N ↦ fun p : L.V × L.V ↦ (β b p : ℝ))
  refine ⟨L', f, U, ℬ, K, hprop, h2V, hU_ratio, hbij, ho_agree, hinner, ?_, ?_, ?_⟩
  · refine ⟨Set.finite_range _, ?_⟩
    rintro _ ⟨b, rfl⟩ u v huv
    have hb : (|β b (u, v)| : ℝ) ≤ ((M_n : ℚ) : ℝ) := by exact_mod_cast hβ_bound b u v huv
    simpa [Rat.cast_abs] using hb
  · intro w hw_anti hw_orth hw_bound
    have hw_orth' : ∀ i : Fin 1, finiteEdgeInner L.G (fun p ↦ (o_rat i p : ℝ)) w = 0 := fun i ↦ by
      rw [show (fun p ↦ (o_rat i p : ℝ)) = L.o from funext (ho_rat_cast i)]
      exact hw_orth
    obtain ⟨b, hb⟩ := hnet w hw_anti hw_orth' hw_bound
    exact ⟨fun p ↦ (β b p : ℝ), ⟨b, rfl⟩, hb⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨extPot hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot b, ?_, ?_, ?_⟩
    · intro u
      simpa [Nat.cast_mul] using
        abs_extPot_le hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot b u
    · intro u v huv
      exact abs_extPot_sub_le hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W hquot hM_n b huv
    · intro u v huv hu
      exact (extGraph_good_localBij_and_grad hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den C W
        hquot hu).2 v huv b

end BalancedExtensionLemma

end Papers.arxiv_2512_17071
