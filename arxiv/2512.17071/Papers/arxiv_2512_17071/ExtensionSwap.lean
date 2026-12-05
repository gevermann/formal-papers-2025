module

public import Papers.arxiv_2512_17071.ExtensionAssemble
public import Papers.arxiv_2512_17071.GraphEdgeSwap
public import Papers.arxiv_2512_17071.RationalNet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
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
# Bridge-Gadget Subdivision and Grid Cross-Swap Connectivity

Formalizes the bridge-gadget subdivision and grid cross-swap connectivity stage of Kun–Tóth
(`arXiv:2512.17071`, Section 3.3.2 and Section 4, `Graphings_with_few_circulations.tex:442-452`):
1. Uniform odd-walk routing `StubWalkData` through fixed target edges for both non-bipartite
   (`exists_stubWalks_nonBipartite`) and bipartite (`exists_stubWalks_bipartite`) regular graphs.
2. Bridge-gadget subdivision (`subdivGraph`, `subdivHom`, `subdivPot`) replacing every boundary
   bridge `(asmBridgeLeft r s, asmBridgeRight ... r s)` of `asmGraph` by `Gad(m_uv)`, proving
   `deg`-regularity, `deg ^ 2` edge-preimage divisibility, and potential range/gradient bounds.
3. Vertex-disjoint grid cross-swap list `swapList` along `copyCoordEquiv` increments in each
   coordinate `b : ι`, proving `IsValidEdgeSwapList`, `M_n`-Lipschitz potentials
   (`abs_sub_swapGraph_pot_le`), `deg`-regularity (`swapGraph_degree`), `deg ^ 2` edge-preimage
   divisibility (`dvd_card_edgePreimage_swapHom`), `O(1 / K)` extra-vertex bounds
   (`card_swapVert`), `V₀` interior preservation (`swap_inl_clean`), and gadget-deletion survival
   (`swapList_hstay`); full connectivity (`swapGraph_connected`) is proved in
   `ExtensionSwapConn`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section WalkRouting

/-- Uniform odd-walk routing package assigning to every directed edge `(u, v)` of `G` a walk
`w_uv : G.Walk u v` of length `2 * m_uv + 3` passing through a fixed edge `(u*, v*)` at `2 * |ι|`
consecutive even-layer slots `2 * (a_uv + t) + 2 → 2 * (a_uv + t) + 3`. -/
structure StubWalkData {V : Type u₁} (G : SimpleGraph V) (ι : Type u₂) [Fintype ι] where
  /-- Gadget half-length parameter `m_uv ≥ 1` for each directed edge `(u, v)`. -/
  m_uv : ∀ u v : V, G.Adj u v → ℕ
  /-- Starting block offset `a_uv` inside the gadget layers. -/
  a_uv : ∀ u v : V, G.Adj u v → ℕ
  /-- Target edge left endpoint `u*` (depending only on `(u, v)`). -/
  u_star : ∀ u v : V, G.Adj u v → V
  /-- Target edge right endpoint `v*` (depending only on `(u, v)`). -/
  v_star : ∀ u v : V, G.Adj u v → V
  /-- Target edge adjacency `G.Adj u* v*`. -/
  hstar_adj : ∀ u v (huv : G.Adj u v), G.Adj (u_star u v huv) (v_star u v huv)
  /-- Walk in `G` from `u` to `v`. -/
  w_uv : ∀ u v : V, G.Adj u v → G.Walk u v
  /-- Each gadget parameter satisfies `1 ≤ m_uv`. -/
  hm_pos : ∀ u v (huv : G.Adj u v), 1 ≤ m_uv u v huv
  /-- Slot offset fits strictly inside `m_uv`: `a_uv + 2 * |ι| < m_uv`. -/
  ha_lt : ∀ u v (huv : G.Adj u v), a_uv u v huv + 2 * Fintype.card ι < m_uv u v huv
  /-- Walk length equals `2 * m_uv + 3`. -/
  hw_len : ∀ u v (huv : G.Adj u v), (w_uv u v huv).length = 2 * m_uv u v huv + 3
  /-- Walk traverses `(u*, v*)` at every slot `t < 2 * |ι|`. -/
  hhit : ∀ u v (huv : G.Adj u v) (t : ℕ), t < 2 * Fintype.card ι →
    (w_uv u v huv).getVert (2 * (a_uv u v huv + t) + 2) = u_star u v huv ∧
    (w_uv u v huv).getVert (2 * (a_uv u v huv + t) + 3) = v_star u v huv

/-- Existence of `StubWalkData` on any connected non-bipartite graph `G` with an edge `(u₀, v₀)`. -/
theorem exists_stubWalks_nonBipartite {V : Type u₁} {ι : Type u₂} [Fintype ι]
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ IsBipartiteGraph G)
    {u₀ v₀ : V} (h₀ : G.Adj u₀ v₀) :
    Nonempty (StubWalkData G ι) := by
  have hex : ∀ u v : V, G.Adj u v →
      ∃ (m a : ℕ) (w : G.Walk u v), 1 ≤ m ∧ a + 2 * Fintype.card ι < m ∧
        w.length = 2 * m + 3 ∧
        ∀ t < 2 * Fintype.card ι,
          w.getVert (2 * (a + t) + 2) = u₀ ∧ w.getVert (2 * (a + t) + 3) = v₀ := by
    intro u v _
    obtain ⟨m_w, a_w, w, hmL, _, has, hw, hhit⟩ :=
      exists_oddWalk_through_edge hconn hnb h₀ (2 * Fintype.card ι + 1) 2 u v
    exact ⟨m_w - 1, a_w, w, by omega, by omega, by omega, fun t ht ↦ hhit t (by omega)⟩
  choose m a w hm ha hw hhit using hex
  exact ⟨⟨m, a, fun _ _ _ ↦ u₀, fun _ _ _ ↦ v₀, fun _ _ _ ↦ h₀, w, hm, ha, hw, hhit⟩⟩

/-- Existence of `StubWalkData` on any connected bipartite graph `G` with proper 2-coloring `col`
and fixed edge `(u₀, v₀)`. -/
theorem exists_stubWalks_bipartite {V : Type u₁} {ι : Type u₂} [Fintype ι]
    {G : SimpleGraph V} (hconn : G.Connected) (col : V → Bool)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {u₀ v₀ : V} (h₀ : G.Adj u₀ v₀) :
    Nonempty (StubWalkData G ι) := by
  have hex : ∀ u v : V, G.Adj u v →
      ∃ (m a : ℕ) (u' v' : V) (w : G.Walk u v),
        G.Adj u' v' ∧ 1 ≤ m ∧ a + 2 * Fintype.card ι < m ∧ w.length = 2 * m + 3 ∧
        ∀ t < 2 * Fintype.card ι,
          w.getVert (2 * (a + t) + 2) = u' ∧ w.getVert (2 * (a + t) + 3) = v' := by
    intro u v huv
    have hcuv : col u ≠ col v := hcol u v huv
    by_cases hu : col u = col u₀
    · obtain ⟨m_w, a_w, w, hmL, _, has, hw, hhit⟩ :=
        exists_bipartite_walk_through_edge hconn col hcol h₀ (2 * Fintype.card ι + 1) 2 hu hcuv
      exact ⟨m_w - 1, a_w, u₀, v₀, w, h₀, by omega, by omega, by omega,
        fun t ht ↦ hhit t (by omega)⟩
    · have huv₀ : col u = col v₀ := by
        have h0 : col u₀ ≠ col v₀ := hcol u₀ v₀ h₀
        cases hcu : col u <;> cases hcu0 : col u₀ <;> cases hcv0 : col v₀ <;> simp_all
      obtain ⟨m_w, a_w, w, hmL, _, has, hw, hhit⟩ :=
        exists_bipartite_walk_through_edge hconn col hcol h₀.symm
          (2 * Fintype.card ι + 1) 2 huv₀ hcuv
      exact ⟨m_w - 1, a_w, v₀, u₀, w, h₀.symm, by omega, by omega, by omega,
        fun t ht ↦ hhit t (by omega)⟩
  choose m a u' v' w hstar hm ha hw hhit using hex
  exact ⟨⟨m, a, u', v', hstar, w, hm, ha, hw, hhit⟩⟩

end WalkRouting

section BridgeSubdivision

/-- Index type for all boundary bridges across the `(deg ^ 2) ^ |ι|` copies of `boxCopyGraph`. -/
abbrev BridgeIdx {V : Type u₁} {ι : Type u₂} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (K M_n D_n deg : ℕ) : Type (max u₁ u₂) :=
  (ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n

/-- Gadget half-length `m_uv` associated to boundary bridge `rs = (r, s)`. -/
abbrev bridgeLen {V : Type u₁} {ι : Type u₂} [Fintype ι] {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ} (W : StubWalkData G ι)
    (rs : BridgeIdx G β K M_n D_n deg) : ℕ :=
  W.m_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1

lemma bridgeLen_pos {V : Type u₁} {ι : Type u₂} [Fintype ι] {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ} (W : StubWalkData G ι)
    (rs : BridgeIdx G β K M_n D_n deg) :
    1 ≤ bridgeLen W rs :=
  W.hm_pos rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- Vertex type of the bridge-gadget subdivision graph over `AsmVert C`. -/
abbrev SubdivVert (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) :
    Type (max u₁ u₂) :=
  GadSubdivVert (AsmVert C) deg (BridgeIdx G β K M_n D_n deg) (bridgeLen W)

noncomputable instance instFintypeSubdivVert (C : AssembledCore G β K M_n D_n deg)
    (W : StubWalkData G ι) : Fintype (SubdivVert C W) := by
  classical
  change Fintype (AsmVert C ⊕ (Σ rs : BridgeIdx G β K M_n D_n deg, GadVert deg (bridgeLen W rs)))
  exact @instFintypeSum _ _ (instFintypeAsmVert C) Sigma.instFintype

/-- Left (`V₀`) endpoint of bridge `rs = (r, s)`. -/
abbrev bridgeU (C : AssembledCore G β K M_n D_n deg)
    (rs : BridgeIdx G β K M_n D_n deg) : AsmVert C :=
  asmBridgeLeft (C := C) rs.1 rs.2

lemma bridgeU_def (C : AssembledCore G β K M_n D_n deg)
    (rs : BridgeIdx G β K M_n D_n deg) :
    bridgeU C rs = Sum.inl (rs.1, rs.2.1.1) :=
  asmBridgeLeft_def rs.1 rs.2

/-- Right (piece port) endpoint of bridge `rs = (r, s)`. -/
noncomputable abbrev bridgeV (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (rs : BridgeIdx G β K M_n D_n deg) : AsmVert C :=
  asmBridgeRight C hD hβ_bound hβ_den rs.1 rs.2

lemma bridgeV_def (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (rs : BridgeIdx G β K M_n D_n deg) :
    bridgeV C hD hβ_bound hβ_den rs =
      Sum.inr ⟨rs.1, stubPiece rs.2, asmPiecePort C hD hβ_bound hβ_den rs.2⟩ :=
  asmBridgeRight_def C hD hβ_bound hβ_den rs.1 rs.2

lemma bridgeU_adj_bridgeV (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (rs : BridgeIdx G β K M_n D_n deg) :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (bridgeU C rs)
      (bridgeV C hD hβ_bound hβ_den rs) :=
  asmGraph_bridge_adj hβ hD hβ_bound hβ_den C rs.1 rs.2

lemma bridge_sym2_injective (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    Function.Injective fun rs : BridgeIdx G β K M_n D_n deg ↦
      s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hU, hV⟩ | ⟨hUV, _⟩
  · rw [bridgeU_def, bridgeU_def] at hU
    rw [bridgeV_def, bridgeV_def] at hV
    have hr : r₁ = r₂ := (Prod.mk.inj (Sum.inl.inj hU)).1
    have hs : s₁ = s₂ := by
      subst hr
      have hsig := Sum.inr.inj hV
      have h2 : (⟨stubPiece s₁, asmPiecePort C hD hβ_bound hβ_den s₁⟩ : Σ p, C.P_Vert p) =
          ⟨stubPiece s₂, asmPiecePort C hD hβ_bound hβ_den s₂⟩ :=
        eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      exact asmPiecePort_sigma_inj C hD hβ_bound hβ_den h2
    exact Prod.ext hr hs
  · rw [bridgeU_def, bridgeV_def] at hUV
    cases hUV

/-- Equivalence between undirected `edgePreimage φ e` (`Finset`) and `edgePreimageSet φ e`
(`Set`) cardinality. -/
theorem card_edgePreimage_eq_ncard_set {W' V' : Type*} [Fintype W']
    {H : SimpleGraph W'} {G' : SimpleGraph V'} (φ : H →g G') (e : G'.edgeSet) :
    (edgePreimage φ e).card = (edgePreimageSet φ e).ncard := by
  classical
  rw [← Set.ncard_coe_finset]; congr 1; ext e'
  simp only [Finset.mem_coe, mem_edgePreimage_iff, mem_edgePreimageSet_iff]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- Undirected edge-preimage size equals directed edge-preimage size for any edge `s(u, v)`. -/
theorem card_edgePreimage_eq_dir_ncard {W' V' : Type*} [Fintype W']
    {H : SimpleGraph W'} {G' : SimpleGraph V'} (φ : H →g G') {u v : V'} (huv : G'.Adj u v) :
    (edgePreimage φ ⟨s(u, v), huv⟩).card =
      {p : W' × W' | H.Adj p.1 p.2 ∧ φ p.1 = u ∧ φ p.2 = v}.ncard := by
  classical
  let S := Finset.univ.filter fun p : W' × W' ↦ H.Adj p.1 p.2 ∧ φ p.1 = u ∧ φ p.2 = v
  rw [show {p : W' × W' | H.Adj p.1 p.2 ∧ φ p.1 = u ∧ φ p.2 = v} = (S : Set _) by
      ext; simp [S], Set.ncard_coe_finset]
  refine (Finset.card_bij (fun p hp ↦ (⟨s(p.1, p.2), (Finset.mem_filter.mp hp).2.1⟩ : H.edgeSet))
    (fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hu, hv⟩
      exact (mem_edgePreimage_iff φ _ _).mpr
        (Subtype.ext (by simp [SimpleGraph.Hom.mapEdgeSet, hu, hv])))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact absurd (h1.2.1.symm.trans ((congrArg φ ha).trans h2.2.2)) huv.ne)
    (fun z he' ↦ by
      rcases z with ⟨⟨a, b⟩, hz⟩
      have hmap := congrArg Subtype.val ((mem_edgePreimage_iff φ _ _).mp he')
      rcases Sym2.eq_iff.mp (by simpa [SimpleGraph.Hom.mapEdgeSet] using hmap :
          s(φ a, φ b) = s(u, v)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ha, hb⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm, hb, ha⟩,
          Subtype.ext Sym2.eq_swap⟩)).symm

section SubdivOps

variable (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hD : 0 < D_n)
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)

/-- Graph obtained from `asmGraph` by replacing every boundary bridge `(bridgeU rs, bridgeV rs)`
with the gadget `Gad(bridgeLen W rs)`. -/
noncomputable abbrev subdivGraph : SimpleGraph (SubdivVert C W) :=
  gadSubdivGraph (d := deg) (asmGraph hβ hD hβ_bound hβ_den C)
    (bridgeU C) (bridgeV C hD hβ_bound hβ_den) (bridgeLen_pos W)

/-- Walk in `G` assigned to bridge `rs` for `gadSubdivHom`. -/
noncomputable def bridgeWalk (rs : BridgeIdx G β K M_n D_n deg) :
    G.Walk (asmHom hβ hD hβ_bound hβ_den C (bridgeU C rs))
      (asmHom hβ hD hβ_bound hβ_den C (bridgeV C hD hβ_bound hβ_den rs)) :=
  (W.w_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1).copy
    (asmHom_bridgeLeft (hβ := hβ) (hD := hD) (hβ_bound := hβ_bound)
      (hβ_den := hβ_den) (C := C) rs.1 rs.2).symm
    (asmHom_bridgeRight (hβ := hβ) (hD := hD) (hβ_bound := hβ_bound)
      (hβ_den := hβ_den) (C := C) rs.1 rs.2).symm

lemma bridgeWalk_length (rs : BridgeIdx G β K M_n D_n deg) :
    (bridgeWalk hβ hD hβ_bound hβ_den C W rs).length = 2 * bridgeLen W rs + 3 :=
  (SimpleGraph.Walk.length_copy _ _ _).trans
    (W.hw_len rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1)

lemma bridgeWalk_getVert (rs : BridgeIdx G β K M_n D_n deg) (k : ℕ) :
    (bridgeWalk hβ hD hβ_bound hβ_den C W rs).getVert k =
      (W.w_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1).getVert k :=
  SimpleGraph.Walk.getVert_copy _ _ _ _

/-- Graph homomorphism `subdivHom : subdivGraph →g G`. -/
noncomputable abbrev subdivHom : subdivGraph hβ hD hβ_bound hβ_den C W →g G :=
  gadSubdivHom (d := deg) (bridgeLen_pos W) (asmHom hβ hD hβ_bound hβ_den C)
    (bridgeWalk hβ hD hβ_bound hβ_den C W) (bridgeWalk_length hβ hD hβ_bound hβ_den C W)

lemma subdivHom_inl (a : AsmVert C) :
    subdivHom hβ hD hβ_bound hβ_den C W (Sum.inl a) = asmHom hβ hD hβ_bound hβ_den C a :=
  gadSubdivHom_inl (d := deg) (bridgeLen_pos W) _ _ _ a

lemma subdivHom_inr (rs : BridgeIdx G β K M_n D_n deg) (z : GadVert deg (bridgeLen W rs)) :
    subdivHom hβ hD hβ_bound hβ_den C W (Sum.inr ⟨rs, z⟩) =
      (W.w_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1).getVert (gadDepth z + 1) := by
  rw [gadSubdivHom_inr, bridgeWalk_getVert]

/-- `subdivGraph` is `deg`-regular everywhere when `2 ≤ deg`. -/
theorem subdivGraph_degree [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hdeg2 : 2 ≤ deg)
    (x : SubdivVert C W) [(subdivGraph hβ hD hβ_bound hβ_den C W).LocallyFinite] :
    (subdivGraph hβ hD hβ_bound hβ_den C W).degree x = deg := by
  classical
  rcases x with a | ⟨rs, z⟩
  · have h1 : (subdivGraph hβ hD hβ_bound hβ_den C W).degree (Sum.inl a) =
        (asmGraph hβ hD hβ_bound hβ_den C).degree a := by
      convert gadSubdivGraph_degree_inl (d := deg)
        (bridgeU_adj_bridgeV hβ hD hβ_bound hβ_den C)
        (bridge_sym2_injective C hD hβ_bound hβ_den) (bridgeLen_pos W) a
    exact h1.trans (asmGraph_degree hβ hdeg (by omega) hD hβ_bound hβ_den C a)
  · convert gadSubdivGraph_degree_inr (H := asmGraph hβ hD hβ_bound hβ_den C)
      (eU := bridgeU C) (eV := bridgeV C hD hβ_bound hβ_den) hdeg2 (bridgeLen_pos W) rs z

private def localAsmSplit : AsmVert C ≃ (ι → Fin (deg ^ 2)) × Copy0AsmVert C where
  toFun | Sum.inl (r, x) => (r, Sum.inl x) | Sum.inr ⟨r, p, u⟩ => (r, Sum.inr ⟨p, u⟩)
  invFun | (r, Sum.inl x) => Sum.inl (r, x) | (r, Sum.inr ⟨p, u⟩) => Sum.inr ⟨r, p, u⟩
  left_inv | Sum.inl (_, _) => rfl | Sum.inr ⟨_, _, _⟩ => rfl
  right_inv | (_, Sum.inl _) => rfl | (_, Sum.inr ⟨_, _⟩) => rfl

private lemma localAsmSplit_copy_eq {a b : AsmVert C}
    (hadj : (asmGraph hβ hD hβ_bound hβ_den C).Adj a b) :
    (localAsmSplit C a).1 = (localAsmSplit C b).1 := by
  rcases a with ⟨r₁, x₁⟩ | ⟨r₁, p₁, w₁⟩ <;> rcases b with ⟨r₂, x₂⟩ | ⟨r₂, p₂, w₂⟩
  · exact (boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp hadj)).1
  · exact (asmGraph_adj_inl_inr.mp hadj).1
  · exact (asmGraph_adj_inr_inl.mp hadj).1.symm
  · exact (asmGraph_adj_inr_inr.mp hadj).1

private lemma localAsmSplit_adj_shift (r₁ r₂ : ι → Fin (deg ^ 2)) (x y : Copy0AsmVert C) :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj
      ((localAsmSplit C).symm (r₁, x)) ((localAsmSplit C).symm (r₁, y)) ↔
    (asmGraph hβ hD hβ_bound hβ_den C).Adj
      ((localAsmSplit C).symm (r₂, x)) ((localAsmSplit C).symm (r₂, y)) := by
  rcases x with x | ⟨p₁, w₁⟩ <;> rcases y with y | ⟨p₂, w₂⟩ <;> simp [localAsmSplit]

private lemma localAsmSplit_hom_shift (r₁ r₂ : ι → Fin (deg ^ 2)) (x : Copy0AsmVert C) :
    asmHom hβ hD hβ_bound hβ_den C ((localAsmSplit C).symm (r₁, x)) =
      asmHom hβ hD hβ_bound hβ_den C ((localAsmSplit C).symm (r₂, x)) := by
  rcases x with x | ⟨p, w⟩ <;> simp [localAsmSplit]

private lemma not_bridge_iff_asmAdj (a b : AsmVert C)
    (hadj : (asmGraph hβ hD hβ_bound hβ_den C).Adj a b) :
    (∀ rs : BridgeIdx G β K M_n D_n deg,
      s(a, b) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)) ↔
      (localAsmSplit C a).2.isLeft = (localAsmSplit C b).2.isLeft := by
  rcases a with ⟨r₁, x₁⟩ | ⟨r₁, p₁, w₁⟩ <;> rcases b with ⟨r₂, x₂⟩ | ⟨r₂, p₂, w₂⟩
  · simp only [localAsmSplit, Equiv.coe_fn_mk, Sum.isLeft_inl, iff_true]
    intro rs heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;>
      [rw [bridgeV_def] at h; rw [bridgeV_def] at h] <;> cases h
  · simp only [localAsmSplit, Equiv.coe_fn_mk, Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false,
      iff_false, not_forall, not_ne_iff]
    rcases asmGraph_adj_inl_inr.mp hadj with ⟨rfl, s, rfl, hsp⟩
    refine ⟨(r₁, s), ?_⟩; obtain rfl : p₂ = stubPiece s := congrArg Sigma.fst hsp
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hsp).2; rw [bridgeU_def, bridgeV_def]
  · simp only [localAsmSplit, Equiv.coe_fn_mk, Sum.isLeft_inr, Sum.isLeft_inl, Bool.false_eq_true,
      iff_false, not_forall, not_ne_iff]
    rcases asmGraph_adj_inr_inl.mp hadj with ⟨rfl, s, rfl, hsp⟩
    refine ⟨(r₂, s), ?_⟩; obtain rfl : p₁ = stubPiece s := congrArg Sigma.fst hsp
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hsp).2
    rw [bridgeU_def, bridgeV_def]; exact Sym2.eq_swap
  · simp only [localAsmSplit, Equiv.coe_fn_mk, Sum.isLeft_inr, iff_true]
    intro rs heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;>
      [rw [bridgeU_def] at h; rw [bridgeU_def] at h] <;> cases h

/-- Directed edge-preimage cardinality of `subdivHom` is divisible by `deg ^ 2` when `1 ≤ |ι|`. -/
theorem dvd_ncard_dirEdgePreimage_subdivHom (hdeg2 : 2 ≤ deg) (hι : 1 ≤ Fintype.card ι) (u v : V) :
    deg ^ 2 ∣
      {p : SubdivVert C W × SubdivVert C W |
        (subdivGraph hβ hD hβ_bound hβ_den C W).Adj p.1 p.2 ∧
          subdivHom hβ hD hβ_bound hβ_den C W p.1 = u ∧
          subdivHom hβ hD hβ_bound hβ_den C W p.2 = v}.ncard := by
  classical
  have hdvd_pow : deg ^ 2 ∣ (deg ^ 2) ^ Fintype.card ι :=
    ⟨(deg ^ 2) ^ (Fintype.card ι - 1), by rw [← pow_succ', Nat.sub_add_cancel hι]⟩
  rw [gadSubdivHom_edgePreimage_ncard (d := deg) hdeg2
    (bridgeU_adj_bridgeV hβ hD hβ_bound hβ_den C) (bridgeLen_pos W)
    (asmHom hβ hD hβ_bound hβ_den C) (bridgeWalk hβ hD hβ_bound hβ_den C W)
    (bridgeWalk_length hβ hD hβ_bound hβ_den C W)]
  refine dvd_add ?_ ?_
  · let H := asmGraph hβ hD hβ_bound hβ_den C; let φ := asmHom hβ hD hβ_bound hβ_den C
    let r₀ : ι → Fin (deg ^ 2) := fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩
    let S := Finset.univ.filter fun p : AsmVert C × AsmVert C ↦
      H.Adj p.1 p.2 ∧ (∀ rs, s(p.1, p.2) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)) ∧
        φ p.1 = u ∧ φ p.2 = v
    let S₀ := Finset.univ.filter fun q : Copy0AsmVert C × Copy0AsmVert C ↦
      H.Adj ((localAsmSplit C).symm (r₀, q.1)) ((localAsmSplit C).symm (r₀, q.2)) ∧
        q.1.isLeft = q.2.isLeft ∧
        φ ((localAsmSplit C).symm (r₀, q.1)) = u ∧ φ ((localAsmSplit C).symm (r₀, q.2)) = v
    rw [show {p : AsmVert C × AsmVert C | H.Adj p.1 p.2 ∧
        (∀ rs, s(p.1, p.2) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)) ∧
        φ p.1 = u ∧ φ p.2 = v} = (S : Set _) by ext; simp [S], Set.ncard_coe_finset]
    have hcard : S.card = (deg ^ 2) ^ Fintype.card ι * S₀.card := by
      rw [← Fintype.card_fin (deg ^ 2), ← Fintype.card_fun, ← Finset.card_univ,
        ← Finset.card_product]
      refine Finset.card_bij
        (fun p _ ↦ ((localAsmSplit C p.1).1, ((localAsmSplit C p.1).2, (localAsmSplit C p.2).2)))
        (fun p hp ↦ by
          rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, hnb, hu, hv⟩
          have hr := localAsmSplit_copy_eq hβ hD hβ_bound hβ_den C hadj
          have hLR := (not_bridge_iff_asmAdj hβ hD hβ_bound hβ_den C p.1 p.2 hadj).mp hnb
          have hp1 : p.1 =
              (localAsmSplit C).symm ((localAsmSplit C p.1).1, (localAsmSplit C p.1).2) :=
            ((localAsmSplit C).symm_apply_apply p.1).symm
          have hp2 : p.2 =
              (localAsmSplit C).symm ((localAsmSplit C p.1).1, (localAsmSplit C p.2).2) := by
            rw [hr]; exact ((localAsmSplit C).symm_apply_apply p.2).symm
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (localAsmSplit_adj_shift hβ hD hβ_bound hβ_den C _ r₀ _ _).mp
              (by rwa [← hp1, ← hp2]), hLR,
              (localAsmSplit_hom_shift hβ hD hβ_bound hβ_den C r₀ _ _).trans (by rwa [← hp1]),
              (localAsmSplit_hom_shift hβ hD hβ_bound hβ_den C r₀ _ _).trans (by rwa [← hp2])⟩⟩)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          simp only [Prod.mk.injEq] at heq
          have hr1 := localAsmSplit_copy_eq hβ hD hβ_bound hβ_den C (Finset.mem_filter.mp hp₁).2.1
          have hr2 := localAsmSplit_copy_eq hβ hD hβ_bound hβ_den C (Finset.mem_filter.mp hp₂).2.1
          exact Prod.ext ((localAsmSplit C).injective (Prod.ext heq.1 heq.2.1))
            ((localAsmSplit C).injective (Prod.ext (hr1.symm.trans (heq.1.trans hr2)) heq.2.2)))
        (fun ⟨r, q₀⟩ hp ↦ by
          rcases (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 with ⟨hadj₀, hLR, hu, hv⟩
          have hadj := (localAsmSplit_adj_shift hβ hD hβ_bound hβ_den C r r₀ _ _).mpr hadj₀
          exact ⟨((localAsmSplit C).symm (r, q₀.1), (localAsmSplit C).symm (r, q₀.2)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
              (not_bridge_iff_asmAdj hβ hD hβ_bound hβ_den C _ _ hadj).mpr (by simpa using hLR),
              (localAsmSplit_hom_shift hβ hD hβ_bound hβ_den C r r₀ _).trans hu,
              (localAsmSplit_hom_shift hβ hD hβ_bound hβ_den C r r₀ _).trans hv⟩, by simp⟩)
    rw [hcard]; exact dvd_mul_of_dvd_left hdvd_pow _
  · rw [Fintype.sum_prod_type]
    have hconst : ∀ r : ι → Fin (deg ^ 2),
        (∑ s : CopyStub G β K M_n D_n, ∑ t : Fin (2 * bridgeLen W (r, s) + 3),
          ((if (bridgeWalk hβ hD hβ_bound hβ_den C W (r, s)).getVert t.1 = u ∧
              (bridgeWalk hβ hD hβ_bound hβ_den C W (r, s)).getVert (t.1 + 1) = v then
              gadStepMult deg (bridgeLen W (r, s)) t.1 else 0) +
           (if (bridgeWalk hβ hD hβ_bound hβ_den C W (r, s)).getVert (t.1 + 1) = u ∧
              (bridgeWalk hβ hD hβ_bound hβ_den C W (r, s)).getVert t.1 = v then
              gadStepMult deg (bridgeLen W (r, s)) t.1 else 0))) =
        ∑ s : CopyStub G β K M_n D_n,
          ∑ t : Fin (2 * W.m_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1 + 3),
            ((if (W.w_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1).getVert t.1 = u ∧
                (W.w_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1).getVert (t.1 + 1) = v then
                gadStepMult deg (W.m_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1) t.1 else 0) +
             (if (W.w_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1).getVert (t.1 + 1) = u ∧
                (W.w_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1).getVert t.1 = v then
                gadStepMult deg (W.m_uv s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1) t.1 else 0)) :=
      fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [bridgeWalk_getVert, bridgeWalk_getVert]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
    exact dvd_mul_of_dvd_left hdvd_pow _

/-- Undirected edge-preimage cardinality of `subdivHom` is divisible by `deg ^ 2` when `1 ≤ |ι|`. -/
theorem dvd_card_edgePreimage_subdivHom (hdeg2 : 2 ≤ deg) (hι : 1 ≤ Fintype.card ι)
    (e : G.edgeSet) :
    deg ^ 2 ∣ (edgePreimage (subdivHom hβ hD hβ_bound hβ_den C W) e).card := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    rw [card_edgePreimage_eq_dir_ncard _ hz]
    exact dvd_ncard_dirEdgePreimage_subdivHom hβ hD hβ_bound hβ_den C W hdeg2 hι u v

/-- Linear potential extension of `asmPot` onto `SubdivVert C W`. -/
noncomputable abbrev subdivPot (hdeg1 : 1 ≤ deg) (b : ι) : SubdivVert C W → ℝ :=
  gadSubdivPotential (d := deg) (bridgeU C) (bridgeV C hD hβ_bound hβ_den) (bridgeLen W)
    (asmPot hdeg1 hD C b)

lemma subdivPot_inl (hdeg1 : 1 ≤ deg) (b : ι) (a : AsmVert C) :
    subdivPot hD hβ_bound hβ_den C W hdeg1 b (Sum.inl a) = asmPot hdeg1 hD C b a :=
  gadSubdivPotential_inl _ _ _ _ a

lemma subdivPot_inr (hdeg1 : 1 ≤ deg) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (z : GadVert deg (bridgeLen W rs)) :
    subdivPot hD hβ_bound hβ_den C W hdeg1 b (Sum.inr ⟨rs, z⟩) =
      asmPot hdeg1 hD C b (bridgeU C rs) +
        (asmPot hdeg1 hD C b (bridgeV C hD hβ_bound hβ_den rs) -
          asmPot hdeg1 hD C b (bridgeU C rs)) *
          ((gadDepth z + 1 : ℝ) / (2 * bridgeLen W rs + 3 : ℝ)) :=
  gadSubdivPotential_inr _ _ _ _ rs z

theorem subdivPot_mem_Icc (hdeg1 : 1 ≤ deg) (b : ι) (x : SubdivVert C W) :
    subdivPot hD hβ_bound hβ_den C W hdeg1 b x ∈
      Set.Icc (1 / ((deg ^ 2 * D_n : ℕ) : ℝ)) ((K * M_n : ℕ) : ℝ) :=
  gadSubdivPotential_mem_Icc _ _ _ (asmPot_mem_Icc hdeg1 hD C b) x

/-- Sharp gradient bound `≤ 1 / (2 * m + 3)` on internal edges of gadget `rs`. -/
theorem subdivPot_grad_gadget (hdeg1 : 1 ≤ deg) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    {z₁ z₂ : GadVert deg (bridgeLen W rs)}
    (hz : (gadGraph deg (bridgeLen W rs) (bridgeLen_pos W rs)).Adj z₁ z₂) :
    |subdivPot hD hβ_bound hβ_den C W hdeg1 b (Sum.inr ⟨rs, z₂⟩) -
        subdivPot hD hβ_bound hβ_den C W hdeg1 b (Sum.inr ⟨rs, z₁⟩)| ≤
      1 / (2 * (bridgeLen W rs : ℝ) + 3) := by
  have hden : (0 : ℝ) < 2 * (bridgeLen W rs : ℝ) + 3 := by positivity
  have hbr := abs_asmPot_bridge_sub_le hdeg1 hD hβ_bound hβ_den C b rs.1 rs.2
  rw [subdivPot_inr, subdivPot_inr]
  set U := asmPot hdeg1 hD C b (bridgeU C rs)
  set Vv := asmPot hdeg1 hD C b (bridgeV C hD hβ_bound hβ_den rs)
  rcases gadDepth_eq_of_adj (bridgeLen_pos W rs) hz with hdep | hdep
  · rw [show (U + (Vv - U) * ((gadDepth z₂ + 1 : ℝ) / (2 * bridgeLen W rs + 3 : ℝ))) -
        (U + (Vv - U) * ((gadDepth z₁ + 1 : ℝ) / (2 * bridgeLen W rs + 3 : ℝ))) =
        (Vv - U) / (2 * bridgeLen W rs + 3 : ℝ) by rw [hdep]; push_cast; ring,
      abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right hbr hden.le
  · rw [show (U + (Vv - U) * ((gadDepth z₂ + 1 : ℝ) / (2 * bridgeLen W rs + 3 : ℝ))) -
        (U + (Vv - U) * ((gadDepth z₁ + 1 : ℝ) / (2 * bridgeLen W rs + 3 : ℝ))) =
        -((Vv - U) / (2 * bridgeLen W rs + 3 : ℝ)) by rw [hdep]; push_cast; ring,
      abs_neg, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right hbr hden.le

/-- `M_n`-Lipschitz gradient bound on all edges of `subdivGraph`. -/
theorem subdivPot_grad (hdeg1 : 1 ≤ deg) (hM : 1 ≤ M_n) (b : ι)
    {x y : SubdivVert C W} (hadj : (subdivGraph hβ hD hβ_bound hβ_den C W).Adj x y) :
    |subdivPot hD hβ_bound hβ_den C W hdeg1 b y -
        subdivPot hD hβ_bound hβ_den C W hdeg1 b x| ≤ (M_n : ℝ) := by
  simpa using abs_gadSubdivPotential_sub_le (d := deg) (bridgeLen_pos W) (asmPot hdeg1 hD C b)
    (C_surv := (M_n : ℝ)) (C_gad := (M_n : ℝ))
    (fun _ _ h _ ↦ asmPot_grad hdeg1 hM hD hβ_bound hβ_den C b h)
    (fun rs ↦ (div_le_self (abs_nonneg _) (by
      linarith [show (1 : ℝ) ≤ (bridgeLen W rs : ℝ) by exact_mod_cast bridgeLen_pos W rs])).trans
      ((abs_asmPot_bridge_sub_le hdeg1 hD hβ_bound hβ_den C b rs.1 rs.2).trans
        (by exact_mod_cast hM)))
    hadj

end SubdivOps

end BridgeSubdivision

section GridCoords

variable {V : Type u₁} {ι : Type u₂} [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  (hdeg1 : 1 ≤ deg) (hD : 0 < D_n)

/-- Total coordinate index `0 ≤ idx < K * M_n * (deg ^ 2 * D_n)` of `(r, x)` along `b : ι`. -/
@[expose] def totalCoordIdx (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) (b : ι) : ℕ :=
  boxCoordNat (copyCoordEquiv (Nat.pow_pos hdeg1) hD (rx.1 b, rx.2.2 b)) - 1

omit [DecidableEq ι] in
lemma totalCoordIdx_def (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) (b : ι) :
    totalCoordIdx hdeg1 hD rx b =
      boxCoordNat (copyCoordEquiv (Nat.pow_pos hdeg1) hD (rx.1 b, rx.2.2 b)) - 1 :=
  rfl

omit [DecidableEq ι] in
lemma totalCoordIdx_lt (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) (b : ι) :
    totalCoordIdx hdeg1 hD rx b < K * M_n * (deg ^ 2 * D_n) := by
  have := boxCoordNat_pos (copyCoordEquiv (Nat.pow_pos hdeg1) hD (rx.1 b, rx.2.2 b))
  have := boxCoordNat_le (copyCoordEquiv (Nat.pow_pos hdeg1) hD (rx.1 b, rx.2.2 b))
  dsimp only [totalCoordIdx]; omega

/-- Increment the total coordinate `b` of `(r, x)` by `+1` (in `1 / (deg ^ 2 * D_n)` units). -/
noncomputable def stepUpVert (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n :=
  let hs := Nat.pow_pos hdeg1
  let q_next : BoxCoord K M_n (deg ^ 2 * D_n) :=
    ⟨((totalCoordIdx hdeg1 hD rx b + 2 : ℕ) : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ),
      mem_boxCoords_iff.mpr ⟨totalCoordIdx hdeg1 hD rx b + 2, by omega, by omega, rfl⟩⟩
  let y_orig := copyEquiv hs hD rx
  (copyEquiv hs hD).symm (y_orig.1, Function.update y_orig.2 b q_next)

lemma stepUpVert_copyEquiv (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    copyEquiv (Nat.pow_pos hdeg1) hD (stepUpVert hdeg1 hD b rx hlt) =
      ((copyEquiv (Nat.pow_pos hdeg1) hD rx).1,
        Function.update (copyEquiv (Nat.pow_pos hdeg1) hD rx).2 b
          ⟨((totalCoordIdx hdeg1 hD rx b + 2 : ℕ) : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ),
            mem_boxCoords_iff.mpr ⟨totalCoordIdx hdeg1 hD rx b + 2, by omega, by omega, rfl⟩⟩) := by
  dsimp only [stepUpVert]; rw [Equiv.apply_symm_apply]

lemma stepUpVert_base (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    (stepUpVert hdeg1 hD b rx hlt).2.1 = rx.2.1 := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  rw [← copyEquiv_apply_fst hs hD, stepUpVert, Equiv.apply_symm_apply, copyEquiv_apply_fst]

lemma stepUpVert_coord_ne (b c : ι) (hcb : c ≠ b)
    (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    (stepUpVert hdeg1 hD b rx hlt).1 c = rx.1 c ∧
      (stepUpVert hdeg1 hD b rx hlt).2.2 c = rx.2.2 c := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  have h : (copyEquiv hs hD (stepUpVert hdeg1 hD b rx hlt)).2 c = (copyEquiv hs hD rx).2 c := by
    rw [stepUpVert, Equiv.apply_symm_apply]; exact Function.update_of_ne hcb _ _
  have hval : ((copyEquiv hs hD (stepUpVert hdeg1 hD b rx hlt)).2 c).1 =
      ((copyEquiv hs hD rx).2 c).1 := congrArg Subtype.val h
  rw [copyEquiv_apply_snd, copyEquiv_apply_snd] at hval
  have hp := (copyCoordEquiv hs hD).injective (BoxCoord.ext hval)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

lemma stepUpVert_totalCoord_self (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    (copyCoordEquiv (Nat.pow_pos hdeg1) hD
      ((stepUpVert hdeg1 hD b rx hlt).1 b, (stepUpVert hdeg1 hD b rx hlt).2.2 b)).1 =
      (copyCoordEquiv (Nat.pow_pos hdeg1) hD (rx.1 b, rx.2.2 b)).1 +
        1 / ((deg ^ 2 * D_n : ℕ) : ℚ) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  have h : ((copyEquiv hs hD (stepUpVert hdeg1 hD b rx hlt)).2 b).1 =
      ((totalCoordIdx hdeg1 hD rx b + 2 : ℕ) : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ) := by
    rw [stepUpVert, Equiv.apply_symm_apply]; simp
  rw [copyEquiv_apply_snd] at h
  rw [h, ← boxCoordNat_cast (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b)), ← add_div]
  have := boxCoordNat_pos (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b))
  congr 1; dsimp only [totalCoordIdx]
  exact_mod_cast (by omega :
    boxCoordNat (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b)) - 1 + 2 =
      boxCoordNat (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b)) + 1)

lemma stepUpVert_idx_self (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    totalCoordIdx hdeg1 hD (stepUpVert hdeg1 hD b rx hlt) b = totalCoordIdx hdeg1 hD rx b + 1 := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  have hsc : (0 : ℚ) < ((deg ^ 2 * D_n : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hs hD)
  have h1 := stepUpVert_totalCoord_self hdeg1 hD b rx hlt
  rw [← boxCoordNat_cast (copyCoordEquiv hs hD _), ← boxCoordNat_cast (copyCoordEquiv hs hD _),
    ← add_div, div_left_inj₀ hsc.ne'] at h1
  have hnat : boxCoordNat (copyCoordEquiv hs hD
      ((stepUpVert hdeg1 hD b rx hlt).1 b, (stepUpVert hdeg1 hD b rx hlt).2.2 b)) =
      boxCoordNat (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b)) + 1 := by exact_mod_cast h1
  have := boxCoordNat_pos (copyCoordEquiv hs hD (rx.1 b, rx.2.2 b))
  dsimp only [totalCoordIdx]; omega

lemma stepUpVert_copyCoord_abs_sub_le (b : ι) (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)
    (hlt : totalCoordIdx hdeg1 hD rx b + 1 < K * M_n * (deg ^ 2 * D_n)) :
    |((stepUpVert hdeg1 hD b rx hlt).2.2 b).1 - (rx.2.2 b).1| ≤
      1 + 1 / ((deg ^ 2 * D_n : ℕ) : ℚ) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  have hD_pos : (0 : ℚ) < (D_n : ℚ) := Nat.cast_pos.mpr hD
  let q₁ : BoxCoord K M_n D_n := ⟨1 / (D_n : ℚ), by
    rcases mem_boxCoords_iff.mp (rx.2.2 b).2 with ⟨m, hm1, hm2, _⟩
    exact mem_boxCoords_iff.mpr ⟨1, le_rfl, hm1.trans hm2, by simp⟩⟩
  have hdiff : ∀ (r : Fin (deg ^ 2)) (q : BoxCoord K M_n D_n),
      -(1 / (D_n : ℚ)) < (copyCoordEquiv hs hD (r, q)).1 - q.1 ∧
        (copyCoordEquiv hs hD (r, q)).1 - q.1 ≤ 1 - 1 / (D_n : ℚ) := fun r q ↦ by
    have hsub := copyCoordEquiv_sub hs hD r q₁ q
    have := boxCoords_pos (Nat.mul_pos hs hD) (copyCoordEquiv hs hD (r, q₁)).2
    have hle : (copyCoordEquiv hs hD (r, q₁)).1 ≤ (1 : ℕ) :=
      (copyCoordEquiv_le_nat_iff hs hD r q₁ 1).mpr ((div_le_one hD_pos).mpr (by exact_mod_cast hD))
    dsimp only [q₁] at hsub; norm_num at hle; exact ⟨by linarith, by linarith⟩
  have := hdiff (rx.1 b) (rx.2.2 b)
  have := hdiff ((stepUpVert hdeg1 hD b rx hlt).1 b) ((stepUpVert hdeg1 hD b rx hlt).2.2 b)
  have := stepUpVert_totalCoord_self hdeg1 hD b rx hlt
  have : (0 : ℚ) ≤ 1 / ((deg ^ 2 * D_n : ℕ) : ℚ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma stepUpVert_injective (b : ι) {rx₁ rx₂ : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n}
    {hlt₁ : totalCoordIdx hdeg1 hD rx₁ b + 1 < K * M_n * (deg ^ 2 * D_n)}
    {hlt₂ : totalCoordIdx hdeg1 hD rx₂ b + 1 < K * M_n * (deg ^ 2 * D_n)}
    (heq : stepUpVert hdeg1 hD b rx₁ hlt₁ = stepUpVert hdeg1 hD b rx₂ hlt₂) : rx₁ = rx₂ := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos hdeg1
  apply (copyEquiv hs hD).injective; refine Prod.ext ?_ (funext fun c ↦ ?_)
  · simpa [stepUpVert_base] using congrArg (fun p ↦ p.2.1) heq
  · apply BoxCoord.ext; rw [copyEquiv_apply_snd, copyEquiv_apply_snd]
    by_cases hcb : c = b
    · subst hcb
      have h1 := stepUpVert_idx_self hdeg1 hD c rx₁ hlt₁
      have h2 := stepUpVert_idx_self hdeg1 hD c rx₂ hlt₂; rw [heq] at h1
      have := boxCoordNat_pos (copyCoordEquiv hs hD (rx₁.1 c, rx₁.2.2 c))
      have := boxCoordNat_pos (copyCoordEquiv hs hD (rx₂.1 c, rx₂.2.2 c))
      exact congrArg Subtype.val
        (boxCoordNat_injective (by dsimp only [totalCoordIdx] at h1 h2; omega))
    · have hc1 := stepUpVert_coord_ne hdeg1 hD b c hcb rx₁ hlt₁
      have hc2 := stepUpVert_coord_ne hdeg1 hD b c hcb rx₂ hlt₂; rw [heq] at hc1
      exact congrArg (fun p ↦ (copyCoordEquiv hs hD p).1)
        (Prod.ext (hc1.1.symm.trans hc2.1) (hc1.2.symm.trans hc2.2))

/-- Bridge `rs = (r, s)` has a valid `+1` neighbor stub in coordinate `b`. -/
@[expose] def CanStepUp (b : ι) (rs : BridgeIdx G β K M_n D_n deg) : Prop :=
  ∃ hlt : totalCoordIdx hdeg1 hD (rs.1, rs.2.1.1) b + 1 < K * M_n * (deg ^ 2 * D_n),
    IsCopyStub G β K M_n D_n ((stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) hlt).2, rs.2.1.2)

lemma canStepUp_lt {b : ι} {rs : BridgeIdx G β K M_n D_n deg}
    (h : CanStepUp hdeg1 hD b rs) :
    totalCoordIdx hdeg1 hD (rs.1, rs.2.1.1) b + 1 < K * M_n * (deg ^ 2 * D_n) :=
  h.choose

lemma canStepUp_stub {b : ι} {rs : BridgeIdx G β K M_n D_n deg}
    (h : CanStepUp hdeg1 hD b rs) :
    IsCopyStub G β K M_n D_n
      ((stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)).2, rs.2.1.2) :=
  h.choose_spec

/-- The `+1` neighbor bridge `stepUpBridge` of `rs` in coordinate `b`. -/
noncomputable def stepUpBridge (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp hdeg1 hD b rs) : BridgeIdx G β K M_n D_n deg :=
  let next := stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)
  (next.1, ⟨(next.2, rs.2.1.2), canStepUp_stub hdeg1 hD h⟩)

lemma stepUpBridge_fst (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp hdeg1 hD b rs) :
    (stepUpBridge hdeg1 hD b rs h).1 =
      (stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)).1 := by
  dsimp only [stepUpBridge]

lemma stepUpBridge_vert (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp hdeg1 hD b rs) :
    (stepUpBridge hdeg1 hD b rs h).2.1.1 =
      (stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)).2 := by
  dsimp only [stepUpBridge]

lemma stepUpBridge_target (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp hdeg1 hD b rs) :
    (stepUpBridge hdeg1 hD b rs h).2.1.2 = rs.2.1.2 := by
  dsimp only [stepUpBridge]

lemma stepUpBridge_ne (b : ι) (rs : BridgeIdx G β K M_n D_n deg) (h : CanStepUp hdeg1 hD b rs) :
    rs ≠ stepUpBridge hdeg1 hD b rs h := by
  intro heq
  have h1 : rs.1 = (stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)).1 :=
    (congrArg Prod.fst heq).trans (stepUpBridge_fst hdeg1 hD b rs h)
  have h2 : rs.2.1.1 = (stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)).2 :=
    (congrArg (fun p ↦ p.2.1.1) heq).trans (stepUpBridge_vert hdeg1 hD b rs h)
  have hrx : (rs.1, rs.2.1.1) =
      stepUpVert hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h) := Prod.ext h1 h2
  have hidx := stepUpVert_idx_self hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)
  rw [← hrx] at hidx; omega

lemma stepUpBridge_same_edge (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp hdeg1 hD b rs) :
    (stepUpBridge hdeg1 hD b rs h).2.1.1.1 = rs.2.1.1.1 ∧
      (stepUpBridge hdeg1 hD b rs h).2.1.2 = rs.2.1.2 := by
  refine ⟨?_, stepUpBridge_target hdeg1 hD b rs h⟩
  rw [stepUpBridge_vert]
  exact stepUpVert_base hdeg1 hD b (rs.1, rs.2.1.1) (canStepUp_lt hdeg1 hD h)

lemma stepUpBridge_len_eq [Fintype ι] (W : StubWalkData G ι) (b : ι)
    (rs : BridgeIdx G β K M_n D_n deg) (h : CanStepUp hdeg1 hD b rs) :
    bridgeLen W (stepUpBridge hdeg1 hD b rs h) = bridgeLen W rs := by
  obtain ⟨hu, _⟩ := stepUpBridge_same_edge hdeg1 hD b rs h; dsimp only [bridgeLen]; congr 1

end GridCoords

section GridCrossSwaps

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- Maximum gadget half-length `maxStubWalkLen W` over all directed edges of `G`. -/
noncomputable def maxStubWalkLen (W : StubWalkData G ι) : ℕ := by
  classical
  exact (Finset.univ : Finset {p : V × V // G.Adj p.1 p.2}).sup fun p ↦ W.m_uv p.1.1 p.1.2 p.2

omit [DecidableEq ι] [Fintype (CopyStub G β K M_n D_n)] in
lemma bridgeLen_le_maxStubWalkLen (W : StubWalkData G ι) (rs : BridgeIdx G β K M_n D_n deg) :
    bridgeLen W rs ≤ maxStubWalkLen W := by
  classical
  exact Finset.le_sup (f := fun p : {p : V × V // G.Adj p.1 p.2} ↦ W.m_uv p.1.1 p.1.2 p.2)
    (Finset.mem_univ ⟨(rs.2.1.1.1, rs.2.1.2), (isCopyStub_iff.mp rs.2.2).1⟩)

/-- Single cross-swap 4-tuple `(a, b_v, a', b'_v)` linking the `+`-slot of `rs` with the `-`-slot
of `stepUpBridge ... b rs` in coordinate `b`. -/
noncomputable def gridSwapTuple (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W :=
  let rs' := stepUpBridge (by omega : 1 ≤ deg) hD b rs h
  let u := rs.2.1.1.1; let v := rs.2.1.2; let huv := (isCopyStub_iff.mp rs.2.2).1
  let a0 := W.a_uv u v huv
  have hm0 : bridgeLen W rs = W.m_uv u v huv := rfl
  have hm_eq : bridgeLen W rs' = bridgeLen W rs := stepUpBridge_len_eq (by omega) hD W b rs h
  have ha := W.ha_lt u v huv; have hb := (Fintype.equivFin ι b).2
  let t_pos := 2 * (Fintype.equivFin ι b).1; let t_neg := 2 * (Fintype.equivFin ι b).1 + 1
  let j1 : Fin (deg - 1) := ⟨1, by omega⟩
  (Sum.inr ⟨rs, gadLayer ⟨2 * (a0 + t_pos), by omega⟩ j1⟩,
   Sum.inr ⟨rs, gadLayer ⟨2 * (a0 + t_pos) + 1, by omega⟩ j1⟩,
   Sum.inr ⟨rs', gadLayer ⟨2 * (a0 + t_neg), by omega⟩ j1⟩,
   Sum.inr ⟨rs', gadLayer ⟨2 * (a0 + t_neg) + 1, by omega⟩ j1⟩)

lemma gridSwapTuple_fst_eq (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    ∃ z, (gridSwapTuple C W hdeg3 hD b rs h).1 = Sum.inr ⟨rs, z⟩ :=
  ⟨_, rfl⟩

lemma gridSwapTuple_fth_eq (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    ∃ z : GadVert deg (bridgeLen W (stepUpBridge (by omega : 1 ≤ deg) hD b rs h)),
      (gridSwapTuple C W hdeg3 hD b rs h).2.2.2 =
        Sum.inr ⟨stepUpBridge (by omega : 1 ≤ deg) hD b rs h, z⟩ :=
  ⟨_, rfl⟩

/-- Exact layer specification of the 4 vertices in `gridSwapTuple`: both swapped edges lie on
fiber `j₁ = ⟨1, _⟩` between an even layer and the following odd layer in `rs` and `stepUpBridge`. -/
lemma gridSwapTuple_spec (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    let rs' := stepUpBridge (by omega : 1 ≤ deg) hD b rs h
    let j1 : Fin (deg - 1) := ⟨1, by omega⟩
    ∃ (l₁ l₂ : Fin (2 * bridgeLen W rs)) (l₁' l₂' : Fin (2 * bridgeLen W rs')),
      Even l₁.1 ∧ l₂.1 = l₁.1 + 1 ∧ Even l₁'.1 ∧ l₂'.1 = l₁'.1 + 1 ∧
      gridSwapTuple C W hdeg3 hD b rs h =
        (Sum.inr ⟨rs, gadLayer l₁ j1⟩, Sum.inr ⟨rs, gadLayer l₂ j1⟩,
         Sum.inr ⟨rs', gadLayer l₁' j1⟩, Sum.inr ⟨rs', gadLayer l₂' j1⟩) := by
  have hm_eq := stepUpBridge_len_eq (by omega : 1 ≤ deg) hD W b rs h
  have ha := W.ha_lt rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
  have hb := (Fintype.equivFin ι b).2
  let a0 := W.a_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
  let t_pos := 2 * (Fintype.equivFin ι b).1
  let t_neg := 2 * (Fintype.equivFin ι b).1 + 1
  exact ⟨⟨2 * (a0 + t_pos), by dsimp [bridgeLen]; omega⟩,
    ⟨2 * (a0 + t_pos) + 1, by dsimp [bridgeLen]; omega⟩,
    ⟨2 * (a0 + t_neg), by rw [hm_eq]; dsimp [bridgeLen]; omega⟩,
    ⟨2 * (a0 + t_neg) + 1, by rw [hm_eq]; dsimp [bridgeLen]; omega⟩,
    even_two_mul _, rfl, even_two_mul _, rfl, rfl⟩

/-- No vertex of `Sum.inl a` appears in `swapVerts` of any tuple in `swapList`. -/
lemma swapVerts_gridSwapTuple_not_inl (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) (a : AsmVert C) :
    Sum.inl a ∉ swapVerts (gridSwapTuple C W hdeg3 hD b rs h) := by
  intro hmem
  change Sum.inl a ∈ ({_, _, _, _} : Set _) at hmem
  simp only [gridSwapTuple, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h1 | h1 | h1 <;> cases h1

/-- Finite list of all vertex-disjoint grid cross-swaps across all coordinates `b : ι` and all
step-up bridge pairs. -/
noncomputable def swapList (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) :
    List (SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W) := by
  classical
  exact (Finset.univ.filter fun p : ι × BridgeIdx G β K M_n D_n deg ↦
    CanStepUp (by omega : 1 ≤ deg) hD p.1 p.2).attach.toList.map fun ⟨⟨b, rs⟩, hk⟩ ↦
    gridSwapTuple C W hdeg3 hD b rs (Finset.mem_filter.mp hk).2

lemma mem_swapList_iff (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (sw : SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W) :
    sw ∈ swapList C W hdeg3 hD ↔
      ∃ (b : ι) (rs : BridgeIdx G β K M_n D_n deg) (h : CanStepUp (by omega : 1 ≤ deg) hD b rs),
        sw = gridSwapTuple C W hdeg3 hD b rs h := by
  classical
  dsimp only [swapList]; rw [List.mem_map]
  exact ⟨fun ⟨⟨⟨b, rs⟩, hk⟩, _, hr⟩ ↦ ⟨b, rs, (Finset.mem_filter.mp hk).2, hr.symm⟩,
    fun ⟨b, rs, h, hr⟩ ↦ ⟨⟨(b, rs), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
      Finset.mem_toList.mpr (Finset.mem_attach _ _), hr.symm⟩⟩

section SwapOps

variable (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)

private lemma gridSwapTuple_valid (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    let sw := gridSwapTuple C W hdeg3 hD b rs h
    IsValidEdgeSwap (subdivGraph hβ hD hβ_bound hβ_den C W) sw.1 sw.2.1 sw.2.2.1 sw.2.2.2 := by
  have hne_rs := stepUpBridge_ne (by omega : 1 ≤ deg) hD b rs h
  have hne_sig : ∀ {r₁ r₂ : BridgeIdx G β K M_n D_n deg}
      {z₁ : GadVert deg (bridgeLen W r₁)} {z₂ : GadVert deg (bridgeLen W r₂)},
      r₁ ≠ r₂ → (Sum.inr ⟨r₁, z₁⟩ : SubdivVert C W) ≠ Sum.inr ⟨r₂, z₂⟩ := fun hr heq ↦
    hr (Sigma.ext_iff.mp (Sum.inr.inj heq)).1
  have hnot_adj : ∀ {r₁ r₂ : BridgeIdx G β K M_n D_n deg}
      {z₁ : GadVert deg (bridgeLen W r₁)} {z₂ : GadVert deg (bridgeLen W r₂)},
      r₁ ≠ r₂ → ¬ (subdivGraph hβ hD hβ_bound hβ_den C W).Adj
        (Sum.inr ⟨r₁, z₁⟩) (Sum.inr ⟨r₂, z₂⟩) := fun {r₁ r₂ z₁ z₂} hr hadj ↦
    hr ((gadSubdivGraph_adj_inr_inr (bridgeLen_pos W) r₁ r₂ z₁ z₂).mp hadj).1
  dsimp only [gridSwapTuple, isValidEdgeSwap_iff]
  refine ⟨?_, ?_, hne_sig hne_rs, hne_sig hne_rs, hne_sig hne_rs, hne_sig hne_rs.symm,
    ?_, ?_, hnot_adj hne_rs, hnot_adj hne_rs.symm⟩
  · intro heq; have hl := congrArg Fin.val
      (gadLayer_inj.mp (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj heq)).2)).1
    dsimp only at hl; omega
  · intro heq; have hl := congrArg Fin.val
      (gadLayer_inj.mp (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj heq)).2)).1
    dsimp only at hl; omega
  · rw [gadSubdivGraph_adj_inr_inr_same, gadGraph_adj_layer_layer]
    exact Or.inl ⟨even_two_mul _, rfl⟩
  · rw [gadSubdivGraph_adj_inr_inr_same, gadGraph_adj_layer_layer]
    exact Or.inl ⟨even_two_mul _, rfl⟩

private lemma gridSwapTuple_disjoint {b₁ b₂ : ι} {rs₁ rs₂ : BridgeIdx G β K M_n D_n deg}
    (h₁ : CanStepUp (by omega : 1 ≤ deg) hD b₁ rs₁)
    (h₂ : CanStepUp (by omega : 1 ≤ deg) hD b₂ rs₂) (hne : (b₁, rs₁) ≠ (b₂, rs₂)) :
    Disjoint (swapVerts (gridSwapTuple C W hdeg3 hD b₁ rs₁ h₁))
      (swapVerts (gridSwapTuple C W hdeg3 hD b₂ rs₂ h₂)) := by
  have hkey : ∀ (b : ι) (rs : BridgeIdx G β K M_n D_n deg)
      (h : CanStepUp (by omega : 1 ≤ deg) hD b rs) (x : SubdivVert C W),
      x ∈ swapVerts (gridSwapTuple C W hdeg3 hD b rs h) →
      ∃ (rs_x : BridgeIdx G β K M_n D_n deg) (l : Fin (2 * bridgeLen W rs_x))
        (j : Fin (deg - 1)), x = Sum.inr ⟨rs_x, gadLayer l j⟩ ∧
        let a_x := W.a_uv rs_x.2.1.1.1 rs_x.2.1.2 (isCopyStub_iff.mp rs_x.2.2).1
        ((rs_x = rs ∧ l.1 / 2 = a_x + 2 * (Fintype.equivFin ι b).1) ∨
         (rs_x = stepUpBridge (by omega : 1 ≤ deg) hD b rs h ∧
           l.1 / 2 = a_x + 2 * (Fintype.equivFin ι b).1 + 1)) := by
    intro b rs h x hx
    change x ∈ ({_, _, _, _} : Set _) at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, gridSwapTuple] at hx
    have hs_same := stepUpBridge_same_edge (by omega : 1 ≤ deg) hD b rs h
    have ha_eq : W.a_uv (stepUpBridge (by omega : 1 ≤ deg) hD b rs h).2.1.1.1
        (stepUpBridge (by omega : 1 ≤ deg) hD b rs h).2.1.2
        (isCopyStub_iff.mp (stepUpBridge (by omega : 1 ≤ deg) hD b rs h).2.2).1 =
        W.a_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1 := by congr 1; exact hs_same.1
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨rs, _, _, rfl, Or.inl ⟨rfl, by dsimp; omega⟩⟩
    · exact ⟨rs, _, _, rfl, Or.inl ⟨rfl, by dsimp; omega⟩⟩
    · exact ⟨_, _, _, rfl, Or.inr ⟨rfl, by rw [ha_eq]; dsimp; omega⟩⟩
    · exact ⟨_, _, _, rfl, Or.inr ⟨rfl, by rw [ha_eq]; dsimp; omega⟩⟩
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨r₁, l₁, j₁, hx1, hc1⟩ := hkey b₁ rs₁ h₁ x hx₁
  obtain ⟨r₂, l₂, j₂, hx2, hc2⟩ := hkey b₂ rs₂ h₂ x hx₂
  obtain ⟨hr, hzeq⟩ := Sigma.ext_iff.mp (Sum.inr.inj (hx1.symm.trans hx2))
  dsimp only at hr hzeq; subst hr
  have hl : l₁.1 = l₂.1 := congrArg Fin.val (gadLayer_inj.mp (eq_of_heq hzeq)).1
  rcases hc1 with ⟨hr1, hl1⟩ | ⟨hr1, hl1⟩ <;> rcases hc2 with ⟨hr2, hl2⟩ | ⟨hr2, hl2⟩
  · have hb_fin : (Fintype.equivFin ι b₁).1 = (Fintype.equivFin ι b₂).1 := by omega
    exact Prod.ext ((Fintype.equivFin ι).injective (Fin.ext hb_fin)) (hr1.symm.trans hr2)
  · omega
  · omega
  · have hb_fin : (Fintype.equivFin ι b₁).1 = (Fintype.equivFin ι b₂).1 := by omega
    have hb : b₁ = b₂ := (Fintype.equivFin ι).injective (Fin.ext hb_fin); subst hb
    have hstep := hr1.symm.trans hr2
    have h1 : (stepUpVert (by omega : 1 ≤ deg) hD b₁ (rs₁.1, rs₁.2.1.1)
          (canStepUp_lt _ hD h₁)).1 =
        (stepUpVert (by omega : 1 ≤ deg) hD b₁ (rs₂.1, rs₂.2.1.1)
          (canStepUp_lt _ hD h₂)).1 :=
      (stepUpBridge_fst _ _ _ _ _).symm.trans
        ((congrArg Prod.fst hstep).trans (stepUpBridge_fst _ _ _ _ _))
    have h2 : (stepUpVert (by omega : 1 ≤ deg) hD b₁ (rs₁.1, rs₁.2.1.1)
          (canStepUp_lt _ hD h₁)).2 =
        (stepUpVert (by omega : 1 ≤ deg) hD b₁ (rs₂.1, rs₂.2.1.1)
          (canStepUp_lt _ hD h₂)).2 :=
      (stepUpBridge_vert _ _ _ _ _).symm.trans
        ((congrArg (fun p ↦ p.2.1.1) hstep).trans (stepUpBridge_vert _ _ _ _ _))
    obtain ⟨hr_eq, hx_eq⟩ := Prod.mk.inj (stepUpVert_injective (by omega) hD b₁ (Prod.ext h1 h2))
    exact Prod.ext rfl
      (Prod.ext hr_eq (Subtype.ext (Prod.ext hx_eq (congrArg (fun p ↦ p.2.1.2) hstep))))

/-- `swapList` is a valid vertex-disjoint 2-edge cross-swap list on `subdivGraph`. -/
theorem isValidEdgeSwapList_swapList :
    IsValidEdgeSwapList (subdivGraph hβ hD hβ_bound hβ_den C W) (swapList C W hdeg3 hD) := by
  classical
  refine ⟨fun sw hsw ↦ ?_, ?_⟩
  · obtain ⟨b, rs, h, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    exact gridSwapTuple_valid hβ hdeg3 hD hβ_bound hβ_den C W b rs h
  · dsimp only [swapList]; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun {x y} _ _ hne ↦ gridSwapTuple_disjoint hdeg3 hD C W _ _ (fun h ↦ hne (Subtype.ext h)))
      (Finset.nodup_toList _)

/-- Every cross-swap in `swapList` matches `subdivHom` on its paired endpoints. -/
theorem swapList_hom_eq (sw : SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W)
    (hsw : sw ∈ swapList C W hdeg3 hD) :
    subdivHom hβ hD hβ_bound hβ_den C W sw.1 = subdivHom hβ hD hβ_bound hβ_den C W sw.2.2.1 ∧
      subdivHom hβ hD hβ_bound hβ_den C W sw.2.1 =
        subdivHom hβ hD hβ_bound hβ_den C W sw.2.2.2 := by
  obtain ⟨b, rs, h, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
  have hsame := stepUpBridge_same_edge (by omega : 1 ≤ deg) hD b rs h
  have hb := (Fintype.equivFin ι b).2
  have hhit1 := W.hhit rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
    (2 * (Fintype.equivFin ι b).1) (by omega)
  have hhit2 := W.hhit rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
    (2 * (Fintype.equivFin ι b).1 + 1) (by omega)
  have hw_congr : ∀ {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      u₁ = u₂ → v₁ = v₂ → ∀ k, (W.w_uv u₁ v₁ h₁).getVert k = (W.w_uv u₂ v₂ h₂).getVert k := by
    rintro _ _ _ _ _ _ rfl rfl _; rfl
  have hw_eq := hw_congr (isCopyStub_iff.mp (stepUpBridge (by omega : 1 ≤ deg) hD b rs h).2.2).1
    (isCopyStub_iff.mp rs.2.2).1 hsame.1 hsame.2
  dsimp only [gridSwapTuple]
  rw [subdivHom_inr, subdivHom_inr, subdivHom_inr, subdivHom_inr, hw_eq, hw_eq]
  simp only [gadDepth_layer]
  exact ⟨hhit1.1.trans hhit2.1.symm, hhit1.2.trans hhit2.2.symm⟩

/-- Connected graph `swapGraph` obtained by applying `swapList` to `subdivGraph`. -/
noncomputable abbrev swapGraph : SimpleGraph (SubdivVert C W) :=
  iterEdgeSwapGraph (subdivGraph hβ hD hβ_bound hβ_den C W) (swapList C W hdeg3 hD)

/-- Induced graph homomorphism `swapHom : swapGraph →g G`. -/
noncomputable abbrev swapHom : swapGraph hβ hdeg3 hD hβ_bound hβ_den C W →g G :=
  iterEdgeSwapHom (subdivHom hβ hD hβ_bound hβ_den C W)
    (isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W)
    (swapList_hom_eq hβ hdeg3 hD hβ_bound hβ_den C W)

/-- `swapGraph` is `deg`-regular everywhere. -/
theorem swapGraph_degree [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (x : SubdivVert C W)
    [(swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).LocallyFinite] :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).degree x = deg := by
  classical
  have h1 : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).degree x =
      (subdivGraph hβ hD hβ_bound hβ_den C W).degree x := by
    convert iterEdgeSwapGraph_degree
      (isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W) x
  exact h1.trans (subdivGraph_degree hβ hD hβ_bound hβ_den C W hdeg (by omega) x)

/-- Edge-preimage cardinality invariance across `swapHom`. -/
theorem swapHom_edgePreimage_ncard (e : G.edgeSet) :
    (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card =
      (edgePreimage (subdivHom hβ hD hβ_bound hβ_den C W) e).card := by
  rw [card_edgePreimage_eq_ncard_set, card_edgePreimage_eq_ncard_set]
  exact iterEdgeSwapHom_edgePreimage_ncard _ _ _ e

/-- `deg ^ 2` divides every undirected edge preimage of `swapHom` when `1 ≤ |ι|`. -/
theorem dvd_card_edgePreimage_swapHom (hι : 1 ≤ Fintype.card ι) (e : G.edgeSet) :
    deg ^ 2 ∣ (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card := by
  rw [swapHom_edgePreimage_ncard]
  exact dvd_card_edgePreimage_subdivHom hβ hD hβ_bound hβ_den C W (by omega) hι e

private lemma abs_sub_gridSwapTuple_bb' (c b : ι) (rs : BridgeIdx G β K M_n D_n deg)
    (hcan : CanStepUp (by omega : 1 ≤ deg) hD b rs) :
    |subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) c
        (gridSwapTuple C W hdeg3 hD b rs hcan).2.1 -
      subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) c
        (gridSwapTuple C W hdeg3 hD b rs hcan).2.2.2| ≤
      1 + 1 / 9 + 2 / (2 * (bridgeLen W rs : ℝ) + 3) := by
  let rs' := stepUpBridge (by omega : 1 ≤ deg) hD b rs hcan
  have hm_eq := stepUpBridge_len_eq (by omega : 1 ≤ deg) hD W b rs hcan
  have hden_pos : (0 : ℝ) < 2 * (bridgeLen W rs : ℝ) + 3 := by positivity
  have hinv9 : 1 / ((deg ^ 2 * D_n : ℕ) : ℝ) ≤ 1 / 9 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by nlinarith : 9 ≤ deg ^ 2 * D_n))
  have hU_diff : |asmPot (by omega : 1 ≤ deg) hD C c (bridgeU C rs') -
      asmPot (by omega : 1 ≤ deg) hD C c (bridgeU C rs)| ≤ 1 + 1 / 9 := by
    rw [bridgeU_def, bridgeU_def, asmPot_inl, asmPot_inl]
    by_cases hcb : c = b
    · subst hcb
      have htot := stepUpVert_totalCoord_self (by omega : 1 ≤ deg) hD c (rs.1, rs.2.1.1)
        (canStepUp_lt _ hD hcan)
      have hsub : ((copyCoordEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD
          (rs'.1 c, rs'.2.1.1.2 c)).1 : ℝ) -
          ((copyCoordEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD
            (rs.1 c, rs.2.1.1.2 c)).1 : ℝ) = 1 / ((deg ^ 2 * D_n : ℕ) : ℝ) := by
        rw [← Rat.cast_sub, show (copyCoordEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD
            (rs'.1 c, rs'.2.1.1.2 c)).1 - (copyCoordEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD
              (rs.1 c, rs.2.1.1.2 c)).1 = 1 / ((deg ^ 2 * D_n : ℕ) : ℚ) by
          dsimp only [rs', stepUpBridge]; linarith [htot]]
        push_cast; rfl
      rw [hsub, abs_of_pos (by positivity)]; linarith
    · have hne := stepUpVert_coord_ne (by omega : 1 ≤ deg) hD b c hcb (rs.1, rs.2.1.1)
        (canStepUp_lt _ hD hcan)
      dsimp only [rs', stepUpBridge]; rw [hne.1, hne.2, sub_self, abs_zero]; norm_num
  have hV_diff : |asmPot (by omega : 1 ≤ deg) hD C c (bridgeV C hD hβ_bound hβ_den rs') -
      asmPot (by omega : 1 ≤ deg) hD C c (bridgeV C hD hβ_bound hβ_den rs)| ≤ 1 + 1 / 9 := by
    have hport : ∀ (s : CopyStub G β K M_n D_n) (r : ι → Fin (deg ^ 2)),
        asmPot (by omega : 1 ≤ deg) hD C c (bridgeV C hD hβ_bound hβ_den (r, s)) =
          ((s.1.1.2 c).1 : ℝ) := fun s r ↦ by
      rw [bridgeV_def, asmPot_inr, asmPiecePort_def, C.P_pot_port, potTarget_apply]
    rw [hport rs'.2 rs'.1, hport rs.2 rs.1]
    by_cases hcb : c = b
    · subst hcb
      have hq := stepUpVert_copyCoord_abs_sub_le (by omega : 1 ≤ deg) hD c (rs.1, rs.2.1.1)
        (canStepUp_lt _ hD hcan)
      have hcast : |((rs'.2.1.1.2 c).1 : ℝ) - ((rs.2.1.1.2 c).1 : ℝ)| ≤
          1 + 1 / ((deg ^ 2 * D_n : ℕ) : ℝ) := by
        have : (((|((stepUpVert (by omega : 1 ≤ deg) hD c (rs.1, rs.2.1.1)
            (canStepUp_lt _ hD hcan)).2.2 c).1 - (rs.2.1.1.2 c).1| : ℚ) : ℝ)) ≤
            (1 + 1 / ((deg ^ 2 * D_n : ℕ) : ℚ) : ℚ) := by
          exact_mod_cast hq
        simpa [rs', stepUpBridge] using this
      linarith
    · have hne := stepUpVert_coord_ne (by omega : 1 ≤ deg) hD b c hcb (rs.1, rs.2.1.1)
        (canStepUp_lt _ hD hcan)
      dsimp only [rs', stepUpBridge]; rw [hne.2, sub_self, abs_zero]; norm_num
  dsimp only [gridSwapTuple]; rw [subdivPot_inr, subdivPot_inr]
  simp only [gadDepth_layer]; rw [hm_eq]
  set U := asmPot (by omega : 1 ≤ deg) hD C c (bridgeU C rs)
  set Vv := asmPot (by omega : 1 ≤ deg) hD C c (bridgeV C hD hβ_bound hβ_den rs)
  set U' := asmPot (by omega : 1 ≤ deg) hD C c (bridgeU C rs')
  set Vv' := asmPot (by omega : 1 ≤ deg) hD C c (bridgeV C hD hβ_bound hβ_den rs')
  set D := (2 * (bridgeLen W rs : ℝ) + 3)
  let k₁ : ℕ := 2 * (W.a_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1 +
    2 * (Fintype.equivFin ι b).1) + 1 + 1
  let k₂ : ℕ := 2 * (W.a_uv rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1 +
    (2 * (Fintype.equivFin ι b).1 + 1)) + 1 + 1
  set θ₁ : ℝ := ((k₁ : ℝ) + 1) / D; set θ₂ : ℝ := ((k₂ : ℝ) + 1) / D
  have hθ2_nn : 0 ≤ θ₂ := by dsimp only [θ₂]; positivity
  have hθ2_le : θ₂ ≤ 1 := by
    dsimp only [θ₂, D]; rw [div_le_one hden_pos]
    have := W.ha_lt rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
    have := (Fintype.equivFin ι b).2
    have hnat : ((k₂ + 1 : ℕ) : ℝ) ≤ ((2 * bridgeLen W rs + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp only [k₂, bridgeLen]; omega : k₂ + 1 ≤ 2 * bridgeLen W rs + 3)
    push_cast at hnat; linarith
  have hθ_diff : θ₂ - θ₁ = 2 / D := by
    dsimp only [θ₁, θ₂, k₁, k₂]; rw [← sub_div]; push_cast; ring
  have hVU : |Vv - U| ≤ 1 := abs_asmPot_bridge_sub_le (by omega) hD hβ_bound hβ_den C c rs.1 rs.2
  change |(U + (Vv - U) * θ₁) - (U' + (Vv' - U') * θ₂)| ≤ 1 + 1 / 9 + 2 / D
  rw [show (U + (Vv - U) * θ₁) - (U' + (Vv' - U') * θ₂) =
      -((1 - θ₂) * (U' - U) + θ₂ * (Vv' - Vv) + (θ₂ - θ₁) * (Vv - U)) by ring, abs_neg]
  calc |(1 - θ₂) * (U' - U) + θ₂ * (Vv' - Vv) + (θ₂ - θ₁) * (Vv - U)|
      ≤ |(1 - θ₂) * (U' - U)| + |θ₂ * (Vv' - Vv)| + |(θ₂ - θ₁) * (Vv - U)| := by
        linarith [abs_add_le ((1 - θ₂) * (U' - U) + θ₂ * (Vv' - Vv)) ((θ₂ - θ₁) * (Vv - U)),
          abs_add_le ((1 - θ₂) * (U' - U)) (θ₂ * (Vv' - Vv))]
    _ = (1 - θ₂) * |U' - U| + θ₂ * |Vv' - Vv| + (2 / D) * |Vv - U| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ2_nn,
          hθ_diff, abs_of_pos (div_pos (by norm_num) hden_pos)]
    _ ≤ (1 - θ₂) * (1 + 1 / 9) + θ₂ * (1 + 1 / 9) + (2 / D) * 1 := by
        linarith [mul_le_mul_of_nonneg_left hU_diff (by linarith : 0 ≤ 1 - θ₂),
          mul_le_mul_of_nonneg_left hV_diff hθ2_nn,
          mul_le_mul_of_nonneg_left hVU (by positivity : (0 : ℝ) ≤ 2 / D)]
    _ = 1 + 1 / 9 + 2 / D := by ring

/-- `M_n`-Lipschitz potential gradient bound across all edges of `swapGraph` (`2 ≤ M_n`). -/
theorem abs_sub_swapGraph_pot_le (hM : 2 ≤ M_n) (c : ι) {x y : SubdivVert C W}
    (hxy : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj x y) :
    |subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) c y -
        subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) c x| ≤ (M_n : ℝ) := by
  have hlist := isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W
  let φ := subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) c
  have hM2 : (2 : ℝ) ≤ (M_n : ℝ) := by exact_mod_cast hM
  have hfin : ∀ (rs : BridgeIdx G β K M_n D_n deg) (u v : SubdivVert C W),
      |φ v - φ u| ≤ 1 / (2 * (bridgeLen W rs : ℝ) + 3) +
        (1 + 1 / 9 + 2 / (2 * (bridgeLen W rs : ℝ) + 3)) → |φ v - φ u| ≤ (M_n : ℝ) := by
    intro rs _ _ hle
    have hinv5 : 1 / (2 * (bridgeLen W rs : ℝ) + 3) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [show (1 : ℝ) ≤ (bridgeLen W rs : ℝ) by exact_mod_cast bridgeLen_pos W rs])
    have h2 : 2 / (2 * (bridgeLen W rs : ℝ) + 3) = 2 * (1 / (2 * (bridgeLen W rs : ℝ) + 3)) := by
      ring
    linarith
  rcases (iterEdgeSwapGraph_adj_iff hlist x y).mp hxy with ⟨hadj, _⟩ | ⟨sw, hsw, h1 | h1⟩
  · exact subdivPot_grad hβ hD hβ_bound hβ_den C W (by omega) (by omega) c hadj
  · obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    have hbb' := abs_sub_gridSwapTuple_bb' hdeg3 hD hβ_bound hβ_den C W c b rs hcan
    have hval := gridSwapTuple_valid hβ hdeg3 hD hβ_bound hβ_den C W b rs hcan
    have hstep : |φ (gridSwapTuple C W hdeg3 hD b rs hcan).2.1 -
        φ (gridSwapTuple C W hdeg3 hD b rs hcan).1| ≤ 1 / (2 * (bridgeLen W rs : ℝ) + 3) :=
      subdivPot_grad_gadget hD hβ_bound hβ_den C W (by omega) c rs
        ((gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mp hval.adj_ab)
    have htri := (abs_sub_swap_ab'_le (a := (gridSwapTuple C W hdeg3 hD b rs hcan).1) φ hbb').trans
      (add_le_add_left hstep _)
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfin rs _ _ (by simpa [φ] using htri)
    · rw [abs_sub_comm]; exact hfin rs _ _ (by simpa [φ] using htri)
  · obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    have hbb' := abs_sub_gridSwapTuple_bb' hdeg3 hD hβ_bound hβ_den C W c b rs hcan
    have hval := gridSwapTuple_valid hβ hdeg3 hD hβ_bound hβ_den C W b rs hcan
    have hm_eq := stepUpBridge_len_eq (by omega : 1 ≤ deg) hD W b rs hcan
    have hstep : |φ (gridSwapTuple C W hdeg3 hD b rs hcan).2.2.2 -
        φ (gridSwapTuple C W hdeg3 hD b rs hcan).2.2.1| ≤ 1 / (2 * (bridgeLen W rs : ℝ) + 3) := by
      rw [← hm_eq]
      exact subdivPot_grad_gadget hD hβ_bound hβ_den C W (by omega) c _
        ((gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) _ _ _).mp hval.adj_a'b')
    have htri := (abs_sub_swap_a'b_le (a' := (gridSwapTuple C W hdeg3 hD b rs hcan).2.2.1)
      φ hbb').trans (add_le_add_left hstep _)
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfin rs _ _ (by simpa [φ] using htri)
    · rw [abs_sub_comm]; exact hfin rs _ _ (by simpa [φ] using htri)

include hD hβ_bound hβ_den in
/-- Exact vertex count of `SubdivVert C W` (shared by `subdivGraph` and `swapGraph`) and
`O(1 / K)` upper bound in terms of `|AsmVert C|`. -/
theorem card_swapVert [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hK : 1 ≤ K) :
    Fintype.card (SubdivVert C W) =
      Fintype.card (AsmVert C) +
        ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) ∧
    K * (Fintype.card (SubdivVert C W) - Fintype.card (AsmVert C)) ≤
      (2 + 2 * maxStubWalkLen W * (deg - 1)) * (Fintype.card ι * deg) *
        Fintype.card (AsmVert C) := by
  classical
  have hgad : ∀ m : ℕ, Fintype.card (GadVert deg m) = 2 + 2 * m * (deg - 1) := fun m ↦ by
    change Fintype.card (Unit ⊕ Unit ⊕ (Fin (2 * m) × Fin (deg - 1))) = _
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  have hcard : Fintype.card (SubdivVert C W) = Fintype.card (AsmVert C) +
      ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) := by
    change Fintype.card (AsmVert C ⊕ (Σ rs : BridgeIdx G β K M_n D_n deg,
      GadVert deg (bridgeLen W rs))) = _
    rw [Fintype.card_sum, Fintype.card_sigma]
    congr 1; exact Finset.sum_congr rfl fun rs _ ↦ hgad (bridgeLen W rs)
  refine ⟨hcard, ?_⟩; rw [hcard, Nat.add_sub_cancel_left]
  have hsum : ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) ≤
      (2 + 2 * maxStubWalkLen W * (deg - 1)) * Fintype.card (BridgeIdx G β K M_n D_n deg) := by
    calc ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1))
        ≤ ∑ _rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * maxStubWalkLen W * (deg - 1)) :=
          Finset.sum_le_sum fun rs _ ↦ by have := bridgeLen_le_maxStubWalkLen W rs; gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  calc K * ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1))
      ≤ (2 + 2 * maxStubWalkLen W * (deg - 1)) *
          (K * Fintype.card ((ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n)) := by
        linarith [Nat.mul_le_mul_left K hsum]
    _ ≤ (2 + 2 * maxStubWalkLen W * (deg - 1)) *
          (Fintype.card ι * deg * Fintype.card (AsmVert C)) :=
        Nat.mul_le_mul_left _ (card_bdry_le_nat hdeg hK hD hβ_bound hβ_den C)
    _ = _ := by ring

/-- All `V₀` interior vertices and all `V₀`-internal edges are completely untouched by bridge
gadgets and grid cross-swaps in `swapGraph`. -/
theorem swap_inl_clean :
    (∀ a b : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n,
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ↔
        (boxCopyUnionGraph G β hβ K M_n (deg ^ 2) D_n).Adj a b) ∧
    (∀ (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n), x ∈ interiorVerts K M_n D_n →
      ∀ y : SubdivVert C W,
        (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj (Sum.inl (Sum.inl (r, x))) y ↔
          ∃ x' : BoxVert V ι K M_n D_n,
            y = Sum.inl (Sum.inl (r, x')) ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x x') := by
  have hlist := isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W
  have hnot_sw : ∀ sw ∈ swapList C W hdeg3 hD, ∀ a : AsmVert C, Sum.inl a ∉ swapVerts sw := by
    intro sw hsw a hmem; obtain ⟨b, rs, h, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    change Sum.inl a ∈ ({_, _, _, _} : Set _) at hmem
    simp only [gridSwapTuple, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 | h1 | h1 <;> cases h1
  have hadj_inl : ∀ (a : AsmVert C) (y : SubdivVert C W),
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj (Sum.inl a) y ↔
        (subdivGraph hβ hD hβ_bound hβ_den C W).Adj (Sum.inl a) y := fun a y ↦ by
    rw [iterEdgeSwapGraph_adj_iff hlist]
    refine ⟨?_, fun hadj ↦ Or.inl ⟨hadj, fun sw hsw ↦ ⟨?_, ?_⟩⟩⟩
    · rintro (⟨hadj, _⟩ | ⟨sw, hsw, h1 | h1⟩)
      · exact hadj
      · rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd (ha ▸ (Or.inl rfl : sw.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _)))
            (hnot_sw sw hsw a)
        · exact absurd (ha ▸ (Or.inr (Or.inr (Or.inr rfl)) :
            sw.2.2.2 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _))) (hnot_sw sw hsw a)
      · rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd (ha ▸ (Or.inr (Or.inr (Or.inl rfl)) :
            sw.2.2.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _))) (hnot_sw sw hsw a)
        · exact absurd (ha ▸ (Or.inr (Or.inl rfl) :
            sw.2.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _))) (hnot_sw sw hsw a)
    · intro h1; rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hnot_sw sw hsw a
          (ha ▸ (Or.inl rfl : sw.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _)))
      · exact hnot_sw sw hsw a
          (ha ▸ (Or.inr (Or.inl rfl) : sw.2.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _)))
    · intro h1; rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hnot_sw sw hsw a (ha ▸ (Or.inr (Or.inr (Or.inl rfl)) :
          sw.2.2.1 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _)))
      · exact hnot_sw sw hsw a (ha ▸ (Or.inr (Or.inr (Or.inr rfl)) :
          sw.2.2.2 ∈ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set _)))
  refine ⟨fun a b ↦ ?_, fun r x hx y ↦ ?_⟩
  · rw [hadj_inl, gadSubdivGraph_adj_inl_inl, asmGraph_adj_inl_inl]
    refine ⟨And.left, fun h ↦ ⟨h, fun rs heq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
      [rw [bridgeV_def] at h2; rw [bridgeV_def] at h1]
    all_goals cases ‹_ = Sum.inr _›
  · rw [hadj_inl]
    rcases y with (⟨r', x'⟩ | ⟨r', p, w⟩) | ⟨rs, z⟩
    · rw [gadSubdivGraph_adj_inl_inl, asmGraph_adj_inl_inl, boxCopyUnionGraph_adj]
      refine ⟨fun ⟨⟨hr, h⟩, _⟩ ↦ ⟨x', by subst hr; rfl, h⟩, fun ⟨x'', heq, h⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))
      refine ⟨⟨rfl, h⟩, fun rs heq' ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq' with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [rw [bridgeV_def] at h2; rw [bridgeV_def] at h1]
      all_goals cases ‹_ = Sum.inr _›
    · refine iff_of_false (fun h ↦ ?_) (by rintro ⟨_, h, _⟩; cases h)
      rw [gadSubdivGraph_adj_inl_inl, asmGraph_adj_inl_inr] at h
      rcases h.1 with ⟨_, s, hs, _⟩
      exact isCopyStub_false_of_interior hD hβ_bound hβ_den hx s.1.2 (hs ▸ s.2)
    · refine iff_of_false (fun h ↦ ?_) (by rintro ⟨_, h, _⟩; cases h)
      rw [gadSubdivGraph_adj_inl_inr] at h
      rcases h with ⟨hU, _⟩ | ⟨hV, _⟩
      · rw [bridgeU_def] at hU
        exact isCopyStub_false_of_interior hD hβ_bound hβ_den hx rs.2.1.2
          ((Prod.mk.inj (Sum.inl.inj hU)).2.symm ▸ rs.2.2)
      · rw [bridgeV_def] at hV; cases hV

/-- Removing all swapped edges keeps every gadget edge reachable via the `j = 0` track. -/
theorem swapList_hstay {x y : SubdivVert C W}
    (he : s(x, y) ∈ swappedEdges (swapList C W hdeg3 hD)) :
    ((subdivGraph hβ hD hβ_bound hβ_den C W).deleteEdges
      (swappedEdges (swapList C W hdeg3 hD))).Reachable x y := by
  have hnot_j0 : ∀ (rs : BridgeIdx G β K M_n D_n deg) (l : Fin (2 * bridgeLen W rs))
      (w : SubdivVert C W),
      s(Sum.inr ⟨rs, gadLayer l ⟨0, by omega⟩⟩, w) ∉ swappedEdges (swapList C W hdeg3 hD) := by
    intro rs l w hm
    obtain ⟨sw, hsw, h1 | h1⟩ := mem_swappedEdges_iff.mp hm <;>
      obtain ⟨b, rs', hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw <;>
      dsimp only [gridSwapTuple] at h1 <;>
      (rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        (obtain ⟨hr, hz⟩ := Sigma.ext_iff.mp (Sum.inr.inj ha); dsimp only at hr hz; subst hr
         exact absurd (congrArg Fin.val (gadLayer_inj.mp (eq_of_heq hz)).2) (by simp)))
  have h3 : ∀ (rs : BridgeIdx G β K M_n D_n deg) (k : ℕ) (hk : 2 * k + 1 < 2 * bridgeLen W rs),
      ((subdivGraph hβ hD hβ_bound hβ_den C W).deleteEdges
        (swappedEdges (swapList C W hdeg3 hD))).Reachable
        (Sum.inr ⟨rs, gadLayer ⟨2 * k, by omega⟩ ⟨1, by omega⟩⟩)
        (Sum.inr ⟨rs, gadLayer ⟨2 * k + 1, hk⟩ ⟨1, by omega⟩⟩) := by
    intro rs k hk
    have hadj : ∀ j₁ j₂ : Fin (deg - 1), (subdivGraph hβ hD hβ_bound hβ_den C W).Adj
        (Sum.inr ⟨rs, gadLayer ⟨2 * k, by omega⟩ j₁⟩)
        (Sum.inr ⟨rs, gadLayer ⟨2 * k + 1, hk⟩ j₂⟩) := fun _ _ ↦ by
      rw [gadSubdivGraph_adj_inr_inr_same, gadGraph_adj_layer_layer]
      exact Or.inl ⟨even_two_mul k, rfl⟩
    have e01 := SimpleGraph.deleteEdges_adj.mpr ⟨hadj ⟨1, by omega⟩ ⟨0, by omega⟩,
      fun hm ↦ hnot_j0 rs ⟨2 * k + 1, hk⟩ _ (Sym2.eq_swap.symm ▸ hm)⟩
    have e12 := SimpleGraph.deleteEdges_adj.mpr
      ⟨(hadj ⟨0, by omega⟩ ⟨0, by omega⟩).symm, hnot_j0 rs ⟨2 * k + 1, hk⟩ _⟩
    have e23 := SimpleGraph.deleteEdges_adj.mpr
      ⟨hadj ⟨0, by omega⟩ ⟨1, by omega⟩, hnot_j0 rs ⟨2 * k, by omega⟩ _⟩
    exact (e01.reachable.trans e12.reachable).trans e23.reachable
  obtain ⟨sw, hsw, h1 | h1⟩ := mem_swappedEdges_iff.mp he <;>
    obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw <;>
    dsimp only [gridSwapTuple] at h1 <;>
    (rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h3 _ _ _; exact (h3 _ _ _).symm)

end SwapOps

end GridCrossSwaps

end Papers.arxiv_2512_17071
