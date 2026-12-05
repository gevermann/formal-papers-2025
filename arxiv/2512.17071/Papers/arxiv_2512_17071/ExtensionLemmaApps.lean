module

public import Papers.arxiv_2512_17071.ExtensionCore
public import Papers.arxiv_2512_17071.SwapLifts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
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
# Application Extension Steps: Schreier Decorations and Bipartite Edge Colorings

Packages the two combinatorial application extension steps of Kun–Tóth (`arXiv:2512.17071`,
Section 4, `Graphings_with_few_circulations.tex:678-717`) on top of `ExtensionCore`,
`ExtensionPieces`, `SwapLifts`, `PreimageEqualize`, and `RationalNet`:
1. **Schreier Decoration Extension Step** (`SchreierLevel`, `exists_extension_step_schreier`):
   preserves `2 * d`-regularity (`d ≥ 2`), connectivity, non-bipartiteness, and `d`-label
   finite Schreier decorations while producing an `ε / 2`-net of orthogonal circulations with
   `M_n`-Lipschitz potentials outside a `< θ` bad vertex set.
2. **Bipartite Proper `d`-Edge-Coloring Extension Step** (`ColorLevel`,
   `exists_extension_step_color`): preserves `d`-regularity (`d ≥ 3`), connectivity, proper
   `Bool` 2-coloring, and proper `Fin d`-edge coloring while orthogonalizing against the
   `(d - 1)`-dimensional span of the `d` bipartite color circulations.

Both level structures keep `V : Type` (universe `0`) so inverse towers iterate without universe
drift. Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section SharedHelpers

private lemma degree_eq_of_ncard_neighborSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {deg : ℕ} (hreg : ∀ u : V, (G.neighborSet u).ncard = deg) (u : V) :
    G.degree u = deg := by
  rw [← SimpleGraph.ncard_neighborSet, hreg u]

private lemma exists_adj_of_ncard_pos {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {deg : ℕ} (hdeg : 0 < deg) (hreg : ∀ u : V, (G.neighborSet u).ncard = deg) :
    ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
  let u₀ : V := Classical.arbitrary V
  have hne : (G.neighborSet u₀).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hreg u₀]; omega)
  obtain ⟨v₀, hv₀⟩ := hne
  exact ⟨u₀, v₀, hv₀⟩

private lemma exists_copyStub_of_grad {V ι : Type*} [Nonempty V]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    (hK : 2 ≤ K) (hM : 1 ≤ M_n) (hD : 0 < D_n)
    (hβ_grad : ∀ x : V, ∃ b₁ b₂ : ι, b₁ ≠ b₂ ∧
      (∃ v₁, G.Adj x v₁ ∧ 0 < β b₁ (x, v₁)) ∧ (∃ v₂, G.Adj x v₂ ∧ β b₁ (x, v₂) < 0) ∧
      (∃ v₃, G.Adj x v₃ ∧ 0 < β b₂ (x, v₃)) ∧ (∃ v₄, G.Adj x v₄ ∧ β b₂ (x, v₄) < 0)) :
    Nonempty (CopyStub G β K M_n D_n) := by
  let x₀ : V := Classical.arbitrary V
  obtain ⟨b₁, _, _, ⟨v₁, hv₁_adj, hv₁_pos⟩, _⟩ := hβ_grad x₀
  have hD_ne : (D_n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hqMax_mem : ((K * M_n : ℕ) : ℚ) ∈ boxCoords K M_n D_n := by
    refine mem_boxCoords_iff.mpr ⟨K * M_n * D_n, ?_, le_rfl, ?_⟩
    · exact Nat.mul_pos (Nat.mul_pos (by omega) hM) hD
    · push_cast; field_simp [hD_ne]
  let qMax : BoxCoord K M_n D_n := ⟨((K * M_n : ℕ) : ℚ), hqMax_mem⟩
  let x : BoxVert V ι K M_n D_n := (x₀, fun _ ↦ qMax)
  have hnot_mem : (x.2 b₁).1 + β b₁ (x.1, v₁) ∉ boxCoords K M_n D_n := fun hm ↦ by
    have hle := boxCoords_le hD hm
    dsimp only [x, qMax] at hle
    linarith
  exact ⟨⟨(x, v₁), isCopyStub_iff.mpr ⟨hv₁_adj, b₁, hnot_mem⟩⟩⟩

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma not_mem_swapVerts_spine {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
    [Fintype (CopyStub G β K M_n D_n)]
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (rs : BridgeIdx G β K M_n D_n deg)
    (t : Fin (2 * bridgeLen W rs + 2))
    {sw : SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W}
    (hsw : sw ∈ swapList C W hdeg3 hD) :
    Sum.inr ⟨rs, gadSpineVertex (⟨0, by omega⟩ : Fin (deg - 1)) t⟩ ∉ swapVerts sw := by
  obtain ⟨b, rs', hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', _, _, _, _, hspec⟩ := gridSwapTuple_spec C W hdeg3 hD b rs' hcan
  intro hmem
  rw [hspec] at hmem
  change _ ∈ ({_, _, _, _} : Set _) at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hne : ∀ {rs₀ : BridgeIdx G β K M_n D_n deg} (l : Fin (2 * bridgeLen W rs₀)),
      (Sum.inr ⟨rs, gadSpineVertex (⟨0, by omega⟩ : Fin (deg - 1)) t⟩ : SubdivVert C W) ≠
        Sum.inr ⟨rs₀, gadLayer l ⟨1, by omega⟩⟩ := fun l heq ↦ by
    obtain ⟨hr, hz⟩ := Sigma.ext_iff.mp (Sum.inr.inj heq)
    dsimp only at hr hz
    subst hr
    have hzeq := eq_of_heq hz
    by_cases h0 : t.1 = 0
    · have ht0 : t = ⟨0, by omega⟩ := Fin.ext h0
      rw [ht0, gadSpineVertex_zero] at hzeq
      exact gadLeft_ne_gadLayer l ⟨1, by omega⟩ hzeq
    · by_cases htop : t.1 = 2 * bridgeLen W rs + 1
      · have httop : t = ⟨2 * bridgeLen W rs + 1, by omega⟩ := Fin.ext htop
        rw [httop, gadSpineVertex_last] at hzeq
        exact gadRight_ne_gadLayer l ⟨1, by omega⟩ hzeq
      · have htmid : t = ⟨(⟨t.1 - 1, by omega⟩ : Fin (2 * bridgeLen W rs)).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [htmid, gadSpineVertex_mid] at hzeq
        exact absurd (congrArg Fin.val (gadLayer_inj.mp hzeq).2) (by simp)
  rcases hmem with h | h | h | h
  · exact hne l₁ h
  · exact hne l₂ h
  · exact hne l₁' h
  · exact hne l₂' h

private lemma swapGraph_adj_of_subdiv_not_mem {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
    [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    {x y : SubdivVert C W} (hadj : (subdivGraph hβ hD hβ_bound hβ_den C W).Adj x y)
    (hx : ∀ sw ∈ swapList C W hdeg3 hD, x ∉ swapVerts sw) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj x y := by
  have hlist := isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W
  rw [iterEdgeSwapGraph_adj_iff hlist]
  refine Or.inl ⟨hadj, fun sw hsw ↦ ?_⟩
  have hnx := hx sw hsw
  refine ⟨fun h ↦ hnx ?_, fun h ↦ hnx ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      · change _ ∈ ({_, _, _, _} : Set _); simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      · change _ ∈ ({_, _, _, _} : Set _); simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto

private lemma not_isBipartiteGraph_swapGraph_of_asm {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
    [Fintype (CopyStub G β K M_n D_n)]
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hnb : ¬ IsBipartiteGraph (asmGraph hβ hD hβ_bound hβ_den C)) :
    ¬ IsBipartiteGraph (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W) := by
  intro hbip
  obtain ⟨col, hcol⟩ := (isBipartiteGraph_iff _).mp hbip
  apply hnb
  refine (isBipartiteGraph_iff _).mpr ⟨fun a ↦ col (Sum.inl a), fun u v huv ↦ ?_⟩
  have hinl_not : ∀ (a : AsmVert C) sw, sw ∈ swapList C W hdeg3 hD →
      Sum.inl a ∉ swapVerts sw := fun a sw hsw ↦ by
    obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    exact swapVerts_gridSwapTuple_not_inl C W hdeg3 hD b rs hcan a
  by_cases hbr : ∃ rs : BridgeIdx G β K M_n D_n deg,
      s(u, v) = s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)
  · obtain ⟨rs, hrs⟩ := hbr
    let m := bridgeLen W rs
    let j₀ : Fin (deg - 1) := ⟨0, by omega⟩
    have hcol_bridge : col (Sum.inl (bridgeU C rs)) ≠
        col (Sum.inl (bridgeV C hD hβ_bound hβ_den rs)) := by
      have hleft_adj : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
          (Sum.inl (bridgeU C rs)) (Sum.inr ⟨rs, gadSpineVertex j₀ ⟨0, by omega⟩⟩) := by
        refine swapGraph_adj_of_subdiv_not_mem C W ?_ (fun sw hsw ↦ hinl_not _ sw hsw)
        rw [gadSpineVertex_zero]
        exact (gadSubdivGraph_adj_inl_inr (bridgeLen_pos W) _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
      have hright_adj : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
          (Sum.inr ⟨rs, gadSpineVertex j₀ ⟨2 * m + 1, by omega⟩⟩)
          (Sum.inl (bridgeV C hD hβ_bound hβ_den rs)) := by
        refine swapGraph_adj_of_subdiv_not_mem C W ?_
          (fun sw hsw ↦ not_mem_swapVerts_spine C W hdeg3 hD rs _ hsw)
        rw [gadSpineVertex_last]
        exact (gadSubdivGraph_adj_inr_inl (bridgeLen_pos W) _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
      have hstep : ∀ k (hk : k < 2 * m + 1),
          (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
            (Sum.inr ⟨rs, gadSpineVertex j₀ ⟨k, by omega⟩⟩)
            (Sum.inr ⟨rs, gadSpineVertex j₀ ⟨k + 1, by omega⟩⟩) := fun k hk ↦ by
        refine swapGraph_adj_of_subdiv_not_mem C W ?_
          (fun sw hsw ↦ not_mem_swapVerts_spine C W hdeg3 hD rs _ hsw)
        exact (gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mpr
          (gadSpineVertex_adj (bridgeLen_pos W rs) j₀ ⟨k, hk⟩)
      have hpar : ∀ k (hk : k ≤ 2 * m + 1),
          col (Sum.inr ⟨rs, gadSpineVertex j₀ ⟨k, by omega⟩⟩) =
            if Even k then !col (Sum.inl (bridgeU C rs)) else col (Sum.inl (bridgeU C rs)) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd Even.zero h]
          exact bool_eq_not_of_ne (hcol _ _ hleft_adj)
        | succ k ih =>
          intro hk
          have hne := hcol _ _ (hstep k (by omega))
          rw [ih (by omega)] at hne
          by_cases hev : Even k
          · have hnot : ¬ Even (k + 1) := by rcases hev with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hne
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            simpa only [Bool.not_not] using bool_eq_not_of_ne hne
          · have hev' : Even (k + 1) := by
              rcases Nat.not_even_iff_odd.mp hev with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev] at hne
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hev' h]
            exact bool_eq_not_of_ne hne
      have hlast := hpar (2 * m + 1) le_rfl
      have hodd : ¬ Even (2 * m + 1) := fun ⟨s, hs⟩ ↦ by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd] at hlast
      rw [← hlast]
      exact hcol _ _ hright_adj
    rcases Sym2.eq_iff.mp hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcol_bridge
    · exact hcol_bridge.symm
  · push Not at hbr
    have hsub : (subdivGraph hβ hD hβ_bound hβ_den C W).Adj (Sum.inl u) (Sum.inl v) :=
      (gadSubdivGraph_adj_inl_inl (bridgeLen_pos W) u v).mpr ⟨huv, hbr⟩
    exact hcol _ _ (swapGraph_adj_of_subdiv_not_mem C W hsub (fun sw hsw ↦ hinl_not u sw hsw))

private lemma edgeLabeling_get_eq {α γ : Type*} {H : SimpleGraph α} (L : H.EdgeLabeling γ)
    {u₁ v₁ u₂ v₂ : α} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) :
    L.get u₁ v₁ h₁ = L.get u₂ v₂ h₂ := by
  subst hu; subst hv; rfl

private lemma finiteEdgeInner_sum_left {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    (f : Fin d → V × V → ℝ) (g : V × V → ℝ) :
    ∑ j : Fin d, finiteEdgeInner G (f j) g =
      finiteEdgeInner G (fun e ↦ ∑ j : Fin d, f j e) g := by
  classical
  simp only [finiteEdgeInner_def]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [huv, ↓reduceIte, Finset.sum_mul]
  · simp only [huv, ↓reduceIte, Finset.sum_const_zero]

private lemma extHom_inl_inl_inl {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
    [Fintype (CopyStub G β K M_n D_n)]
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) [Fintype G.edgeSet]
    (hquot : ∀ e : G.edgeSet,
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) / deg ^ 2 ≤
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)
    (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n) :
    extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
  (eqHom_inl (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (Sum.inl (Sum.inl (r, x)))).trans
    ((iterEdgeSwapHom_apply _ _ _ (Sum.inl (Sum.inl (r, x)))).trans
      ((subdivHom_inl hβ hD hβ_bound hβ_den C W (Sum.inl (r, x))).trans
        (asmHom_inl (C := C) r x)))

end SharedHelpers

section SchreierExtension

/-- Single level of the `2 * d`-regular non-bipartite Schreier-decorated inverse tower, with
vertex set `V : Type` (universe `0`) to prevent universe drift under `Nat.rec`. -/
structure SchreierLevel (d : ℕ) where
  /-- Finite vertex set in universe `0`. -/
  V : Type
  /-- Fintype witness on `V`. -/
  [fintypeV : Fintype V]
  /-- Nonemptiness witness on `V`. -/
  [nonemptyV : Nonempty V]
  /-- Decidable equality on `V`. -/
  [decEqV : DecidableEq V]
  /-- Underlying `2 * d`-regular connected non-bipartite simple graph. -/
  G : SimpleGraph V
  /-- Decidable adjacency on `G`. -/
  [decRelG : DecidableRel G.Adj]
  /-- `G` is `(2 * d)`-regular. -/
  hreg : ∀ u, (G.neighborSet u).ncard = 2 * d
  /-- `G` is connected. -/
  hconn : G.Connected
  /-- `G` is non-bipartite. -/
  hnb : ¬ IsBipartiteGraph G
  /-- Cardinality hypothesis `2 * d < (2 * d - 2) * |V| + 2` for rational-net construction. -/
  hcard : 2 * d < (2 * d - 2) * Fintype.card V + 2
  /-- `d`-label Schreier decoration flows on `G`. -/
  α : Fin d → V × V → ℝ
  /-- `α` is a `d`-label finite Schreier decoration on `G`. -/
  hα_dec : IsFiniteSchreierDecoration G d α
  /-- Each label flow `α c` is a finite circulation on `G`. -/
  hα_circ : ∀ c, IsFiniteCirculation G (α c)
  /-- Each label flow `α c` vanishes on non-edges of `G`. -/
  hα_zero : ∀ c u v, ¬ G.Adj u v → α c (u, v) = 0

instance instFintypeSchreierLevelV {d : ℕ} (L : SchreierLevel d) : Fintype L.V := L.fintypeV
instance instNonemptySchreierLevelV {d : ℕ} (L : SchreierLevel d) : Nonempty L.V := L.nonemptyV
instance instDecidableEqSchreierLevelV {d : ℕ} (L : SchreierLevel d) : DecidableEq L.V := L.decEqV
instance instDecidableRelSchreierLevelG {d : ℕ} (L : SchreierLevel d) : DecidableRel L.G.Adj :=
  L.decRelG

/-- Schreier decoration extension step (`arXiv:2512.17071`, Section 4.2): from any
`2 * d`-regular (`d ≥ 2`) connected non-bipartite Schreier-decorated level `L`, constructs a
strictly larger Schreier-decorated level `L'` with a `(2 * d)`-proper homomorphism `f : L'.V → L.V`,
bad vertex set `U` of fraction `< θ`, local bijectivity and exact Schreier-decoration preservation
outside `U`, and a finite orthogonal `ε / 2`-net `ℬ` with `M_n`-Lipschitz potentials `h_β`. -/
theorem exists_extension_step_schreier {d : ℕ} (hd : 2 ≤ d) (L : SchreierLevel d)
    {M_n : ℕ} (hM_n : 2 ≤ M_n) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (L' : SchreierLevel d) (f : L'.V → L.V) (U : Set L'.V)
      (ℬ : Set (L.V × L.V → ℝ)) (K : ℕ),
      IsDProperStep L'.G L.G f (2 * d) ∧
      2 * Fintype.card L.V ≤ Fintype.card L'.V ∧
      (U.ncard : ℝ) / (Fintype.card L'.V : ℝ) < θ ∧
      (∀ u : L'.V, u ∉ U → Set.BijOn f (L'.G.neighborSet u) (L.G.neighborSet (f u))) ∧
      (∀ c : Fin d, ∀ u v : L'.V, L'.G.Adj u v → u ∉ U → v ∉ U →
        L'.α c (u, v) = L.α c (f u, f v)) ∧
      (∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (M_n : ℝ)) ∧
      (∀ w : L.V × L.V → ℝ,
        (∀ u v, L.G.Adj u v → w (v, u) = -w (u, v)) →
        (∀ c : Fin d, finiteEdgeInner L.G (L.α c) w = 0) →
        (∀ u v, L.G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < ε / 2) ∧
      (∀ β ∈ ℬ, ∃ h_β : L'.V → ℝ,
        (∀ u, |h_β u| ≤ ((K * M_n : ℕ) : ℝ)) ∧
        (∀ u v, L'.G.Adj u v → |h_β v - h_β u| ≤ (M_n : ℝ)) ∧
        (∀ u v, L'.G.Adj u v → u ∉ U → v ∉ U → h_β v - h_β u = β (f u, f v))) := by
  classical
  have hdeg3 : 3 ≤ 2 * d := by omega
  have hdeg : ∀ u : L.V, L.G.degree u = 2 * d := degree_eq_of_ncard_neighborSet L.hreg
  -- Rational version of the `{-1, 0, 1}`-valued Schreier flows `L.α`.
  let α_q : Fin d → L.V × L.V → ℚ := fun c p ↦
    if L.α c p = 1 then 1 else if L.α c p = -1 then -1 else 0
  have hα_q_cast : ∀ c : Fin d, (fun p ↦ (α_q c p : ℝ)) = L.α c := fun c ↦ by
    funext ⟨u, v⟩
    have hmem := (isFiniteSchreierDecoration_iff.mp L.hα_dec).2.2.1 c u v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    dsimp only [α_q]
    rcases hmem with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hα_q_circ : ∀ c : Fin d, IsFiniteCirculation L.G (fun p ↦ (α_q c p : ℝ)) := fun c ↦ by
    rw [hα_q_cast c]; exact L.hα_circ c
  obtain ⟨N, D_n, β, b₀, hN, hD, hβ, _hβ_zero, hβ_bound, hβ_den, hβ_orth, hβ_grad, hb₀_walk,
    hnet⟩ := exists_rat_net L.G L.hconn hdeg3 L.hreg α_q hα_q_circ L.hcard (by omega : 1 ≤ M_n) hε
  have hι : 1 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  have h_orth : ∀ (c : Fin d) (b : Fin N),
      finiteEdgeInner L.G (L.α c) (fun p ↦ (β b p : ℝ)) = 0 := fun c b ↦ by
    rw [← hα_q_cast c]; exact hβ_orth b c
  obtain ⟨u₀, v₀, huv₀⟩ := exists_adj_of_ncard_pos (by omega : 0 < 2 * d) L.hreg
  obtain ⟨W⟩ := exists_stubWalks_nonBipartite (ι := Fin N) L.hconn L.hnb huv₀
  let B_vert : ℕ := combSurgeryVertBound d (Fintype.card L.V)
  let L_walk : ℕ := maxStubWalkLen W
  let K : ℕ := max 2 (extKThresh B_vert L_walk (Fintype.card (Fin N)) (2 * d) (Fintype.card L.V) θ)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_thresh : extKThresh B_vert L_walk (Fintype.card (Fin N)) (2 * d) (Fintype.card L.V) θ ≤
    K :=
    le_max_right _ _
  have hα_mem : ∀ c u v, L.G.Adj u v → L.α c (u, v) ∈ ({-1, 0, 1} : Set ℝ) :=
    fun c u v _ ↦ (isFiniteSchreierDecoration_iff.mp L.hα_dec).2.2.1 c u v
  have hα_disj : ∀ u v, L.G.Adj u v → ∃! c : Fin d, L.α c (u, v) ≠ 0 :=
    (isFiniteSchreierDecoration_iff.mp L.hα_dec).2.2.2.1
  have hα_pos : ∀ c u, ∃! v, L.G.Adj u v ∧ L.α c (u, v) = 1 :=
    (isFiniteSchreierDecoration_iff.mp L.hα_dec).2.2.2.2.1
  have hα_neg : ∀ c u, ∃! v, L.G.Adj u v ∧ L.α c (u, v) = -1 :=
    (isFiniteSchreierDecoration_iff.mp L.hα_dec).2.2.2.2.2
  let C := schreierAssembledCore hβ hK2 hD hd hdeg L.hconn L.hnb L.hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  have hB : C.P_vertBound ≤ B_vert := le_of_eq (schreierAssembledCore_vertBound hβ hK2 hD hd hdeg
    L.hconn L.hnb L.hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)
  have hquot := swapHom_quot_le_of_thresh hdeg hβ hdeg3 hD hβ_bound hβ_den hι C W hB le_rfl
    (θ := θ) hK_thresh
  let V' : Type := ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot
  let G' : SimpleGraph V' := extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot
  let fHom : G' →g L.G := extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot
  let U : Set V' := extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot
  have hcard_ge : 2 * Fintype.card L.V ≤ Fintype.card V' :=
    two_mul_card_le_card_extVert hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg hK2 (by omega) hι
  have hnonempty' : Nonempty V' :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.mul_pos (by norm_num) Fintype.card_pos) hcard_ge)
  have hreg' : ∀ u : V', (G'.neighborSet u).ncard = 2 * d := fun u ↦ by
    rw [SimpleGraph.ncard_neighborSet]
    exact extGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg u
  have hconn' : G'.Connected :=
    extGraph_connected hβ hdeg3 hD hβ_bound hβ_den C W hquot L.hconn hK2 (by omega) hβ_grad b₀
      hb₀_walk
  have hstub_ne : Nonempty (CopyStub L.G β K M_n D_n) :=
    exists_copyStub_of_grad hK2 (by omega) hD hβ_grad
  have hnb' : ¬ IsBipartiteGraph G' :=
    eqGraph_not_isBipartite (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) (2 * d)
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega)
      (not_isBipartiteGraph_swapGraph_of_asm C W
        (not_isBipartiteGraph_schreierAsmGraph_of_nonempty hβ hK2 hD hd hdeg L.hconn L.hnb
          L.hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth hstub_ne))
  have hcard' : 2 * d < (2 * d - 2) * Fintype.card V' + 2 :=
    lt_of_lt_of_le L.hcard (by
      have hle : Fintype.card L.V ≤ Fintype.card V' := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) 2)
  -- Lift the Schreier decoration through `swapGraph` and `eqGraph`.
  let sf := swapSchreierFlow hβ hK2 hD hd hdeg L.hconn L.hnb L.hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth W
  have hsf_dec := isFiniteSchreierDecoration_swapSchreierFlow hβ hK2 hD hd hdeg L.hconn L.hnb
    L.hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth W hα_pos hα_neg
  have hsf_circ := isFiniteCirculation_swapSchreierFlow hβ hK2 hD hd hdeg L.hconn L.hnb
    L.hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth W
  have hsf_anti : ∀ c u v, (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj u v →
      sf c (v, u) = -sf c (u, v) :=
    fun c u v _ ↦ (isFiniteSchreierDecoration_iff.mp hsf_dec).1 c u v
  have hsf_mem : ∀ c u v, sf c (u, v) ∈ ({-1, 0, 1} : Set ℝ) :=
    (isFiniteSchreierDecoration_iff.mp hsf_dec).2.2.1
  have hsf_disj : ∀ u v, (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj u v →
      ∃! c : Fin d, sf c (u, v) ≠ 0 :=
    (isFiniteSchreierDecoration_iff.mp hsf_dec).2.2.2.1
  have hsf_uniq : ∀ (c : Fin d) (a : SubdivVert C W) (v : ℝ), v = 1 ∨ v = -1 →
      ∃! b : SubdivVert C W, (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj a b ∧
        sf c (a, b) = v := fun c a v hv ↦ by
    rcases hv with rfl | rfl
    · exact (isFiniteSchreierDecoration_iff.mp hsf_dec).2.2.2.2.1 c a
    · exact (isFiniteSchreierDecoration_iff.mp hsf_dec).2.2.2.2.2 c a
  let α' : Fin d → V' × V' → ℝ :=
    eqSchreierFlow (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) d
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot sf hsf_disj
  have hα'_dec : IsFiniteSchreierDecoration G' d α' := by
    refine isFiniteSchreierDecoration_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c x y
      exact eqSchreierFlow_antisymm _ d _ hquot hsf_anti hsf_disj c x y
    · intro c x y hnot
      exact eqSchreierFlow_eq_zero_of_not_adj _ d _ hquot sf hsf_disj c hnot
    · intro c x y
      exact eqSchreierFlow_mem _ d _ hquot hsf_mem hsf_disj c x y
    · intro x y hxy
      exact eqSchreierFlow_disj _ d _ hquot hsf_mem hsf_disj hxy
    · intro c x
      exact eqSchreierFlow_unique_val _ d _ hquot hd hsf_anti hsf_mem hsf_disj hsf_uniq c x 1
        (Or.inl rfl)
    · intro c x
      exact eqSchreierFlow_unique_val _ d _ hquot hd hsf_anti hsf_mem hsf_disj hsf_uniq c x (-1)
        (Or.inr rfl)
  have hα'_circ : ∀ c : Fin d, IsFiniteCirculation G' (α' c) := fun c ↦
    isFiniteCirculation_eqSchreierFlow _ d _ hquot hd hsf_circ hsf_disj c
  have hα'_zero : ∀ c u v, ¬ G'.Adj u v → α' c (u, v) = 0 :=
    fun c _ _ hnot ↦ eqSchreierFlow_eq_zero_of_not_adj _ d _ hquot sf hsf_disj c hnot
  let L' : SchreierLevel d :=
    { V := V'
      fintypeV := inferInstance
      nonemptyV := hnonempty'
      decEqV := inferInstance
      G := G'
      decRelG := inferInstance
      hreg := hreg'
      hconn := hconn'
      hnb := hnb'
      hcard := hcard'
      α := α'
      hα_dec := hα'_dec
      hα_circ := hα'_circ
      hα_zero := hα'_zero }
  let ℬ : Set (L.V × L.V → ℝ) := Set.range fun b : Fin N ↦ fun p ↦ (β b p : ℝ)
  refine ⟨L', fHom, U, ℬ, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isDProperStep_extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg (by omega) (by omega) hι
  · exact hcard_ge
  · exact extBadVerts_ratio_lt hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg (by omega) hι hB le_rfl
      hθ hK_thresh
  · intro u hu
    exact (extGraph_good_localBij_and_grad hβ hdeg3 hD hβ_bound hβ_den C W hquot hu).1
  · intro c u v huv hu _hv
    rw [mem_extBadVerts_iff, not_not, mem_extGoodVerts_iff] at hu
    obtain ⟨r, x, rfl, hx, hnot_bad⟩ := hu
    obtain ⟨x', rfl, hadj_box⟩ :=
      (extGraph_adj_of_good hβ hdeg3 hD hβ_bound hβ_den C W hquot hx hnot_bad v).mp huv
    have hswap_adj : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, x'))) :=
      ((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).2 r x hx _).mpr ⟨x', rfl, hadj_box⟩
    have hu_hom : fHom (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
      extHom_inl_inl_inl hβ hdeg3 hD hβ_bound hβ_den C W hquot r x
    have hv_hom : fHom (Sum.inl (Sum.inl (Sum.inl (r, x')))) = x'.1 :=
      extHom_inl_inl_inl hβ hdeg3 hD hβ_bound hβ_den C W hquot r x'
    rw [hu_hom, hv_hom]
    exact (eqSchreierFlow_inl_inl_of_adj_not_mem_bad _ d _ hquot sf hsf_disj c hswap_adj
      hnot_bad).trans (swapSchreierFlow_inl_inl hβ hK2 hD hd hdeg L.hconn L.hnb L.hα_circ
      hα_mem hα_disj hβ_bound hβ_den h_orth W c r hadj_box)
  · rintro _ ⟨b, rfl⟩ u v huv
    dsimp only
    have hb := hβ_bound b u v huv
    exact_mod_cast hb
  · intro w hw_anti hw_orth hw_bound
    have hw_orth' : ∀ c : Fin d, finiteEdgeInner L.G (fun p ↦ (α_q c p : ℝ)) w = 0 := fun c ↦ by
      rw [hα_q_cast c]; exact hw_orth c
    obtain ⟨b, hb⟩ := hnet w hw_anti hw_orth' hw_bound
    exact ⟨fun p ↦ (β b p : ℝ), ⟨b, rfl⟩, hb⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b, ?_, ?_, ?_⟩
    · intro u
      simpa only [Nat.cast_mul] using abs_extPot_le hβ hdeg3 hD hβ_bound hβ_den C W hquot b u
    · intro u v huv
      exact abs_extPot_sub_le hβ hdeg3 hD hβ_bound hβ_den C W hquot hM_n b huv
    · intro u v huv hu _hv
      exact (extGraph_good_localBij_and_grad hβ hdeg3 hD hβ_bound hβ_den C W hquot hu).2 v huv b

end SchreierExtension

section ColorExtension

/-- Single level of the `d`-regular bipartite properly `d`-edge-colored inverse tower, with
vertex set `V : Type` (universe `0`) to prevent universe drift under `Nat.rec`. -/
structure ColorLevel (d : ℕ) where
  /-- Finite vertex set in universe `0`. -/
  V : Type
  /-- Fintype witness on `V`. -/
  [fintypeV : Fintype V]
  /-- Nonemptiness witness on `V`. -/
  [nonemptyV : Nonempty V]
  /-- Decidable equality on `V`. -/
  [decEqV : DecidableEq V]
  /-- Underlying `d`-regular connected bipartite simple graph. -/
  G : SimpleGraph V
  /-- Decidable adjacency on `G`. -/
  [decRelG : DecidableRel G.Adj]
  /-- `G` is `d`-regular. -/
  hreg : ∀ u, (G.neighborSet u).ncard = d
  /-- `G` is connected. -/
  hconn : G.Connected
  /-- Cardinality hypothesis `2 * (d - 1) < (d - 2) * |V| + 2` for rational-net construction. -/
  hcard : 2 * (d - 1) < (d - 2) * Fintype.card V + 2
  /-- Proper bipartition `Bool` 2-coloring of `G`. -/
  bicol : V → Bool
  /-- Adjacent vertices receive distinct `bicol` values. -/
  hbicol : ∀ u v, G.Adj u v → bicol u ≠ bicol v
  /-- `Fin d`-edge coloring of `G`. -/
  col : G.EdgeLabeling (Fin d)
  /-- `col` is a proper `d`-edge coloring of `G`. -/
  hcol : G.IsProperEdgeColoring col

instance instFintypeColorLevelV {d : ℕ} (L : ColorLevel d) : Fintype L.V := L.fintypeV
instance instNonemptyColorLevelV {d : ℕ} (L : ColorLevel d) : Nonempty L.V := L.nonemptyV
instance instDecidableEqColorLevelV {d : ℕ} (L : ColorLevel d) : DecidableEq L.V := L.decEqV
instance instDecidableRelColorLevelG {d : ℕ} (L : ColorLevel d) : DecidableRel L.G.Adj := L.decRelG

/-- Bipartite proper `d`-edge-coloring extension step (`arXiv:2512.17071`, Section 4.3): from any
`d`-regular (`d ≥ 3`) connected bipartite `d`-edge-colored level `L`, constructs a strictly larger
level `L'` with a `d`-proper homomorphism `f : L'.V → L.V` preserving `bicol`, bad vertex set `U`
of fraction `< θ`, local bijectivity and exact `Fin d`-edge-color preservation outside `U`, and a
finite `ε / 2`-net `ℬ` orthogonal to all `d` bipartite color circulations with `M_n`-Lipschitz
potentials `h_β`. -/
theorem exists_extension_step_color {d : ℕ} (hd : 3 ≤ d) (L : ColorLevel d)
    {M_n : ℕ} (hM_n : 2 ≤ M_n) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ (L' : ColorLevel d) (f : L'.V → L.V) (U : Set L'.V)
      (ℬ : Set (L.V × L.V → ℝ)) (K : ℕ),
      IsDProperStep L'.G L.G f d ∧
      2 * Fintype.card L.V ≤ Fintype.card L'.V ∧
      (∀ u : L'.V, L'.bicol u = L.bicol (f u)) ∧
      (U.ncard : ℝ) / (Fintype.card L'.V : ℝ) < θ ∧
      (∀ u : L'.V, u ∉ U → Set.BijOn f (L'.G.neighborSet u) (L.G.neighborSet (f u))) ∧
      (∀ u v : L'.V, ∀ (h : L'.G.Adj u v) (h' : L.G.Adj (f u) (f v)),
        u ∉ U → v ∉ U → L'.col.get u v h = L.col.get (f u) (f v) h') ∧
      (∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (M_n : ℝ)) ∧
      (∀ w : L.V × L.V → ℝ,
        (∀ u v, L.G.Adj u v → w (v, u) = -w (u, v)) →
        (∀ i : Fin (d - 1),
          finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col ⟨i.1, by omega⟩) w = 0) →
        (∀ u v, L.G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < ε / 2) ∧
      (∀ β ∈ ℬ, ∃ h_β : L'.V → ℝ,
        (∀ u, |h_β u| ≤ ((K * M_n : ℕ) : ℝ)) ∧
        (∀ u v, L'.G.Adj u v → |h_β v - h_β u| ≤ (M_n : ℝ)) ∧
        (∀ u v, L'.G.Adj u v → u ∉ U → v ∉ U → h_β v - h_β u = β (f u, f v))) := by
  classical
  have hdeg : ∀ u : L.V, L.G.degree u = d := degree_eq_of_ncard_neighborSet L.hreg
  -- Rational version of the first `d - 1` bipartite color circulations.
  let α_q : Fin (d - 1) → L.V × L.V → ℚ := fun i e ↦
    if h : L.G.Adj e.1 e.2 then
      if L.bicol e.1 = false then
        if L.col.get e.1 e.2 h = ⟨i.1, by omega⟩ then (1 : ℚ) else -(1 / ((d - 1 : ℕ) : ℚ))
      else
        if L.col.get e.1 e.2 h = ⟨i.1, by omega⟩ then -(1 : ℚ) else 1 / ((d - 1 : ℕ) : ℚ)
    else 0
  have hα_q_cast : ∀ i : Fin (d - 1),
      (fun p ↦ (α_q i p : ℝ)) = bipartiteColorCirc L.G L.bicol L.col ⟨i.1, by omega⟩ := fun i ↦ by
    funext ⟨u, v⟩
    dsimp only [α_q]
    by_cases h : L.G.Adj u v
    · rw [dite_eq_left h, bipartiteColorCirc_of_adj L.G L.bicol L.col ⟨i.1, by omega⟩ h]
      split_ifs <;> push_cast <;> rfl
    · rw [dite_eq_right h, bipartiteColorCirc_of_not_adj L.G L.bicol L.col ⟨i.1, by omega⟩ h]
      simp
  have hα_q_circ : ∀ i : Fin (d - 1), IsFiniteCirculation L.G (fun p ↦ (α_q i p : ℝ)) := fun i ↦ by
    rw [hα_q_cast i]
    exact isFiniteCirculation_bipartiteColorCirc hd L.G hdeg L.bicol L.hbicol L.col L.hcol
      ⟨i.1, by omega⟩
  obtain ⟨N, D_n, β, b₀, hN, hD, hβ, _hβ_zero, hβ_bound, hβ_den, hβ_orth, hβ_grad, hb₀_walk,
    hnet⟩ := exists_rat_net L.G L.hconn hd L.hreg α_q hα_q_circ L.hcard (by omega : 1 ≤ M_n) hε
  have hι : 1 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  -- Deduce orthogonality to all `d` color circulations via `sum_bipartiteColorCirc_eq_zero`.
  have h_orth : ∀ (i : Fin d) (b : Fin N),
      finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col i) (fun p ↦ (β b p : ℝ)) = 0 := by
    have hlt : ∀ (i : Fin d) (hi : i.1 < d - 1) (b : Fin N),
        finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col i) (fun p ↦ (β b p : ℝ)) = 0 :=
      fun i hi b ↦ by
        have hi_eq : (⟨(⟨i.1, hi⟩ : Fin (d - 1)).1, by omega⟩ : Fin d) = i := Fin.ext rfl
        rw [← hi_eq, ← hα_q_cast ⟨i.1, hi⟩]
        exact hβ_orth b ⟨i.1, hi⟩
    intro i b
    by_cases hi : i.1 < d - 1
    · exact hlt i hi b
    · have hsum0 : ∑ j : Fin d,
          finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col j) (fun p ↦ (β b p : ℝ)) = 0 :=
        by
          rw [finiteEdgeInner_sum_left]
          have hf0 : (fun e ↦ ∑ j : Fin d, bipartiteColorCirc L.G L.bicol L.col j e) = 0 := by
            funext e; exact sum_bipartiteColorCirc_eq_zero hd L.G L.bicol L.col e
          rw [hf0, finiteEdgeInner_def]
          simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum0
      have herase : ∑ j ∈ Finset.univ.erase i,
          finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col j)
            (fun p ↦ (β b p : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjne : j ≠ i := Finset.ne_of_mem_erase hj
          have hjlt : j.1 < d - 1 := by
            have := j.2; have := i.2
            have : j.1 ≠ i.1 := fun h ↦ hjne (Fin.ext h)
            omega
          exact hlt j hjlt b
      linarith
  obtain ⟨u₀, v₀, huv₀⟩ := exists_adj_of_ncard_pos (by omega : 0 < d) L.hreg
  obtain ⟨W⟩ := exists_stubWalks_bipartite (ι := Fin N) L.hconn L.bicol L.hbicol huv₀
  let B_vert : ℕ := colorSurgeryVertBound d (Fintype.card L.V)
  let L_walk : ℕ := maxStubWalkLen W
  let K : ℕ := max 2 (extKThresh B_vert L_walk (Fintype.card (Fin N)) d (Fintype.card L.V) θ)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_thresh : extKThresh B_vert L_walk (Fintype.card (Fin N)) d (Fintype.card L.V) θ ≤ K :=
    le_max_right _ _
  let C := colorAssembledCore hβ hK2 hD hd hdeg L.hconn L.hbicol L.hcol hβ_bound hβ_den h_orth
  have hB : C.P_vertBound ≤ B_vert := le_of_eq (colorAssembledCore_vertBound hβ hK2 hD hd hdeg
    L.hconn L.hbicol L.hcol hβ_bound hβ_den h_orth)
  have hquot := swapHom_quot_le_of_thresh hdeg hβ hd hD hβ_bound hβ_den hι C W hB le_rfl
    (θ := θ) hK_thresh
  let V' : Type := ExtVert hβ hd hD hβ_bound hβ_den C W hquot
  let G' : SimpleGraph V' := extGraph hβ hd hD hβ_bound hβ_den C W hquot
  let fHom : G' →g L.G := extHom hβ hd hD hβ_bound hβ_den C W hquot
  let U : Set V' := extBadVerts hβ hd hD hβ_bound hβ_den C W hquot
  have hcard_ge : 2 * Fintype.card L.V ≤ Fintype.card V' :=
    two_mul_card_le_card_extVert hβ hd hD hβ_bound hβ_den C W hquot hdeg hK2 (by omega) hι
  have hnonempty' : Nonempty V' :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.mul_pos (by norm_num) Fintype.card_pos) hcard_ge)
  have hreg' : ∀ u : V', (G'.neighborSet u).ncard = d := fun u ↦ by
    rw [SimpleGraph.ncard_neighborSet]
    exact extGraph_degree hβ hd hD hβ_bound hβ_den C W hquot hdeg u
  have hconn' : G'.Connected :=
    extGraph_connected hβ hd hD hβ_bound hβ_den C W hquot L.hconn hK2 (by omega) hβ_grad b₀ hb₀_walk
  have hcard' : 2 * (d - 1) < (d - 2) * Fintype.card V' + 2 :=
    lt_of_lt_of_le L.hcard (by
      have hle : Fintype.card L.V ≤ Fintype.card V' := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) 2)
  let bicol' : V' → Bool := fun u ↦ L.bicol (fHom u)
  have hbicol' : ∀ u v : V', G'.Adj u v → bicol' u ≠ bicol' v :=
    fun u v huv ↦ L.hbicol _ _ (fHom.map_rel huv)
  let col' : G'.EdgeLabeling (Fin d) :=
    eqEdgeColor (swapHom hβ hd hD hβ_bound hβ_den C W) d
      (swapMaxPreimage hβ hd hD hβ_bound hβ_den C W) hquot
      (swapEdgeColor hβ hK2 hD hd hdeg L.hconn L.hbicol L.hcol hβ_bound hβ_den h_orth W)
  have hcol' : G'.IsProperEdgeColoring col' :=
    isProperEdgeColoring_eqEdgeColor _ d _ hquot
      (isProperEdgeColoring_swapEdgeColor hβ hK2 hD hd hdeg L.hconn L.hbicol L.hcol hβ_bound
        hβ_den h_orth W)
  let L' : ColorLevel d :=
    { V := V'
      fintypeV := inferInstance
      nonemptyV := hnonempty'
      decEqV := inferInstance
      G := G'
      decRelG := inferInstance
      hreg := hreg'
      hconn := hconn'
      hcard := hcard'
      bicol := bicol'
      hbicol := hbicol'
      col := col'
      hcol := hcol' }
  let ℬ : Set (L.V × L.V → ℝ) := Set.range fun b : Fin N ↦ fun p ↦ (β b p : ℝ)
  refine ⟨L', fHom, U, ℬ, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isDProperStep_extHom hβ hd hD hβ_bound hβ_den C W hquot hdeg (by omega) (by omega) hι
  · exact hcard_ge
  · intro u; rfl
  · exact extBadVerts_ratio_lt hβ hd hD hβ_bound hβ_den C W hquot hdeg (by omega) hι hB le_rfl
      hθ hK_thresh
  · intro u hu
    exact (extGraph_good_localBij_and_grad hβ hd hD hβ_bound hβ_den C W hquot hu).1
  · intro u v huv huv' hu _hv
    rw [mem_extBadVerts_iff, not_not, mem_extGoodVerts_iff] at hu
    obtain ⟨r, x, rfl, hx, hnot_bad⟩ := hu
    obtain ⟨x', rfl, hadj_box⟩ :=
      (extGraph_adj_of_good hβ hd hD hβ_bound hβ_den C W hquot hx hnot_bad v).mp huv
    have hu_hom : fHom (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 :=
      extHom_inl_inl_inl hβ hd hD hβ_bound hβ_den C W hquot r x
    have hv_hom : fHom (Sum.inl (Sum.inl (Sum.inl (r, x')))) = x'.1 :=
      extHom_inl_inl_inl hβ hd hD hβ_bound hβ_den C W hquot r x'
    have h1 := eqEdgeColor_get_inl_inl_of_not_mem_bad (swapHom hβ hd hD hβ_bound hβ_den C W) d
      (swapMaxPreimage hβ hd hD hβ_bound hβ_den C W) hquot
      (swapEdgeColor hβ hK2 hD hd hdeg L.hconn L.hbicol L.hcol hβ_bound hβ_den h_orth W) huv
    have h2 := swapEdgeColor_get_inl_inl hβ hK2 hD hd hdeg L.hconn L.hbicol L.hcol hβ_bound
      hβ_den h_orth W r hadj_box ((gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) _ _).mp huv).1
    exact h1.trans (h2.trans (edgeLabeling_get_eq L.col hu_hom.symm hv_hom.symm _ huv'))
  · rintro _ ⟨b, rfl⟩ u v huv
    dsimp only
    have hb := hβ_bound b u v huv
    exact_mod_cast hb
  · intro w hw_anti hw_orth hw_bound
    have hw_orth' : ∀ i : Fin (d - 1), finiteEdgeInner L.G (fun p ↦ (α_q i p : ℝ)) w = 0 :=
      fun i ↦ by rw [hα_q_cast i]; exact hw_orth i
    obtain ⟨b, hb⟩ := hnet w hw_anti hw_orth' hw_bound
    exact ⟨fun p ↦ (β b p : ℝ), ⟨b, rfl⟩, hb⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨extPot hβ hd hD hβ_bound hβ_den C W hquot b, ?_, ?_, ?_⟩
    · intro u
      simpa only [Nat.cast_mul] using abs_extPot_le hβ hd hD hβ_bound hβ_den C W hquot b u
    · intro u v huv
      exact abs_extPot_sub_le hβ hd hD hβ_bound hβ_den C W hquot hM_n b huv
    · intro u v huv hu _hv
      exact (extGraph_good_localBij_and_grad hβ hd hD hβ_bound hβ_den C W hquot hu).2 v huv b

end ColorExtension

end Papers.arxiv_2512_17071
