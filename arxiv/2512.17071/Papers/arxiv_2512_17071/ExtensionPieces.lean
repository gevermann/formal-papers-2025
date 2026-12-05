module

public import Papers.arxiv_2512_17071.ExtensionAssemble

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Sym2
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
# Boundary Surgery Assembly Pieces and Regularity Step

Instantiates `AssembledCore` and lifts all edge structures onto `asmGraph` for the four
boundary-surgery constructions of Kun–Tóth (`arXiv:2512.17071`, Section 3.3.2 and Section 4):
1. Generic `d`-proper step criterion `isDProperStep_of_regular_edgePreimage` from uniform edge
   preimages between `deg`-regular finite graphs.
2. General rational circulation assembly (`flowAssembledCore`, `asmFlow`,
   `isFiniteCirculation_asmFlow`, `abs_asmFlow_le`, `asmFlow_denom`,
   `not_isBipartiteGraph_asmGraph_of_nonempty`).
3. Balanced orientation assembly (`balancedAssembledCore`, `asmBalancedOrient`,
   `isBalancedOrientation_asmBalancedOrient`, `not_isBipartiteGraph_balancedAsmGraph_of_nonempty`).
4. `d`-label Schreier decoration assembly (`schreierAssembledCore`, `asmSchreierFlow`,
   uniqueness of `+1`/`-1` edges, `isFiniteCirculation_asmSchreierFlow`,
   `not_isBipartiteGraph_schreierAsmGraph_of_nonempty`).
5. Bipartite `d`-edge-coloring assembly (`colorAssembledCore`, `asmBicol`, `asmEdgeColor`,
   `isProperEdgeColoring_asmEdgeColor`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section RegularEdgePreimage

/-- If `H` and `G` are finite `deg`-regular graphs (`1 ≤ deg`), `f : H →g G`, and every directed
edge of `G` has `c` (`1 ≤ c`) directed preimages in `H`, then every vertex of `G` has `c`
preimages in `H` and `|W| = c * |V|`. -/
theorem isDProperStep_of_regular_edgePreimage {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [H.LocallyFinite] [G.LocallyFinite]
    {deg c : ℕ} (hdeg : 1 ≤ deg) (hH : H.IsRegularOfDegree deg) (hG : G.IsRegularOfDegree deg)
    (f : H →g G) (_hc_pos : 1 ≤ c)
    (hc : ∀ u v : V, G.Adj u v →
      {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = u ∧ f p.2 = v}.ncard = c) :
    (∀ u : V, {x : W | f x = u}.ncard = c) ∧ Fintype.card W = c * Fintype.card V :=
  proper_of_regular_edgePreimage hdeg hH hG f hc

end RegularEdgePreimage

section GenericAssemblyHelpers

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- If any surgery piece `C.P_graph p` is non-bipartite and `1 ≤ deg`, then `asmGraph` is
non-bipartite. -/
theorem not_isBipartiteGraph_asmGraph_of_piece
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} (hdeg : 1 ≤ deg)
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (p : PieceIdx K ι)
    (hnb : ¬ IsBipartiteGraph (C.P_graph p)) :
    ¬ IsBipartiteGraph (asmGraph hβ hD hβ_bound hβ_den C) := by
  intro hbip
  rw [isBipartiteGraph_iff] at hbip
  obtain ⟨col, hcol⟩ := hbip
  apply hnb
  let r₀ : ι → Fin (deg ^ 2) := fun _ ↦ ⟨0, Nat.pow_pos hdeg⟩
  rw [isBipartiteGraph_iff]
  refine ⟨fun u ↦ col (Sum.inr ⟨r₀, p, u⟩), fun u v huv ↦ hcol _ _ ?_⟩
  exact asmGraph_adj_inr_inr.mpr ⟨rfl, rfl, huv⟩

private noncomputable def asmEdgeLift
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ) :
    AsmVert C × AsmVert C → ℝ
  | (Sum.inl (r₁, x), Sum.inl (r₂, y)) => by
      classical
      exact if r₁ = r₂ ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x y then f_base (x.1, y.1) else 0
  | (Sum.inl (r, x), Sum.inr ⟨r', p, u⟩) => by
      classical
      exact if h : r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
          (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
        then let s := Classical.choose h.2; f_base (s.1.1.1, s.1.2)
        else 0
  | (Sum.inr ⟨r', p, u⟩, Sum.inl (r, x)) => by
      classical
      exact if h : r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
          (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
        then let s := Classical.choose h.2; -f_base (s.1.1.1, s.1.2)
        else 0
  | (Sum.inr ⟨r₁, p₁, u₁⟩, Sum.inr ⟨r₂, p₂, u₂⟩) => by
      classical
      exact if h : r₁ = r₂ ∧ p₁ = p₂ then f_piece p₁ (u₁, h.2 ▸ u₂) else 0

private lemma asmEdgeLift_antisymm
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (hf_base : ∀ u v, G.Adj u v → f_base (v, u) = -f_base (u, v))
    (hf_piece : ∀ p u v, f_piece p (v, u) = -f_piece p (u, v))
    (u v : AsmVert C) :
    asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece (v, u) =
      -asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece (u, v) := by
  classical
  rcases u with ⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases v with ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩
  · dsimp only [asmEdgeLift]
    by_cases h1 : r₁ = r₂ ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x y
    · have h2 : r₂ = r₁ ∧ (boxCopyGraph G β hβ K M_n D_n).Adj y x := ⟨h1.1.symm, h1.2.symm⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
      exact hf_base x.1 y.1 (boxCopyGraph_adj.mp h1.2).1
    · have h2 : ¬(r₂ = r₁ ∧ (boxCopyGraph G β hβ K M_n D_n).Adj y x) :=
        fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), neg_zero]
  · dsimp only [asmEdgeLift]; split_ifs <;> ring
  · dsimp only [asmEdgeLift]; split_ifs <;> ring
  · dsimp only [asmEdgeLift]
    by_cases h : r₁ = r₂ ∧ p₁ = p₂
    · rcases h with ⟨rfl, rfl⟩
      rw [dite_eq_left ⟨rfl, rfl⟩, dite_eq_left ⟨rfl, rfl⟩, hf_piece p₁ u₁ u₂]
    · have h' : ¬(r₂ = r₁ ∧ p₂ = p₁) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      rw [dite_eq_right h', dite_eq_right h, neg_zero]

private lemma asmEdgeLift_eq_zero_of_not_adj
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (hf_piece : ∀ p u v, ¬ (C.P_graph p).Adj u v → f_piece p (u, v) = 0)
    {u v : AsmVert C} (hnot : ¬ (asmGraph hβ hD hβ_bound hβ_den C).Adj u v) :
    asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece (u, v) = 0 := by
  classical
  rcases u with ⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases v with ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩
  · dsimp only [asmEdgeLift]
    rw [asmGraph_adj_inl_inl, boxCopyUnionGraph_adj] at hnot
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · dsimp only [asmEdgeLift]; rw [asmGraph_adj_inl_inr] at hnot; exact dite_eq_right hnot
  · dsimp only [asmEdgeLift]; rw [asmGraph_adj_inr_inl] at hnot; exact dite_eq_right hnot
  · dsimp only [asmEdgeLift]; rw [asmGraph_adj_inr_inr] at hnot
    by_cases h : r₁ = r₂ ∧ p₁ = p₂
    · rcases h with ⟨rfl, rfl⟩
      rw [dite_eq_left ⟨rfl, rfl⟩]
      exact hf_piece p₁ u₁ u₂ fun hadj ↦ hnot ⟨rfl, rfl, hadj⟩
    · exact dite_eq_right h

private lemma asmEdgeLift_inl_inl
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (r : ι → Fin (deg ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece (Sum.inl (r, x), Sum.inl (r, y)) =
      f_base (x.1, y.1) := by
  classical
  dsimp only [asmEdgeLift]
  simp only [hadj, and_self, ↓reduceIte]

private lemma asmEdgeLift_bridge
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece
        (asmBridgeLeft r s, asmBridgeRight C hD hβ_bound hβ_den r s) =
      f_base (s.1.1.1, s.1.2) := by
  classical
  rw [asmBridgeLeft_def, asmBridgeRight_def]
  dsimp only [asmEdgeLift]
  have hex : r = r ∧ ∃ s' : CopyStub G β K M_n D_n, s'.1.1 = s.1.1 ∧
      (⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩ : Σ p', C.P_Vert p') =
        ⟨stubPiece s', asmPiecePort C hD hβ_bound hβ_den s'⟩ := ⟨rfl, s, rfl, rfl⟩
  rw [dite_eq_left hex, asmPiecePort_sigma_inj C hD hβ_bound hβ_den
    (Classical.choose_spec hex.2).2.symm]

private lemma finiteVertexSum_asmEdgeLift_inl
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (hf_circ : IsFiniteCirculation G f_base)
    (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n) :
    finiteVertexSum (asmGraph hβ hD hβ_bound hβ_den C)
      (asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece) (Sum.inl (r, x)) = 0 := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  let H := asmGraph hβ hD hβ_bound hβ_den C
  let fl := asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : (∑ r' : ι → Fin (deg ^ 2), ∑ y : BoxVert V ι K M_n D_n,
      if H.Adj (Sum.inl (r, x)) (Sum.inl (r', y)) then fl (Sum.inl (r, x), Sum.inl (r', y))
      else 0) =
      - ∑ s ∈ Finset.univ.filter (fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x),
        f_base (s.1.1.1, s.1.2) := by
    rw [Finset.sum_eq_single r]
    · have hbox : (∑ y : BoxVert V ι K M_n D_n,
          if H.Adj (Sum.inl (r, x)) (Sum.inl (r, y)) then fl (Sum.inl (r, x), Sum.inl (r, y))
          else 0) = finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift f_base) x := by
        rw [finiteVertexSum_def]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y
        · have hadj' : H.Adj (Sum.inl (r, x)) (Sum.inl (r, y)) :=
            asmGraph_adj_inl_inl.mpr (boxCopyUnionGraph_adj.mpr ⟨rfl, hadj⟩)
          simp only [hadj', hadj, ↓reduceIte]
          dsimp only [fl]
          rw [asmEdgeLift_inl_inl hβ hD hβ_bound hβ_den C f_base f_piece r hadj, alphaLift_apply]
        · have hadj' : ¬ H.Adj (Sum.inl (r, x)) (Sum.inl (r, y)) := fun h ↦
            hadj (boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h)).2
          simp only [hadj', hadj, ↓reduceIte]
      rw [hbox, finiteVertexSum_boxCopy_eq_neg_stub_sum hf_circ x]
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hr' (boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h)).1.symm)
    · intro h; exact absurd (Finset.mem_univ r) h
  have hinr : (∑ z : AsmExtraVert C,
      if H.Adj (Sum.inl (r, x)) (Sum.inr z) then fl (Sum.inl (r, x), Sum.inr z) else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x),
        f_base (s.1.1.1, s.1.2) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single r]
    · let T : Finset ((p : PieceIdx K ι) × C.P_Vert p) :=
        Finset.univ.filter fun q ↦ H.Adj (Sum.inl (r, x)) (Sum.inr ⟨r, q.1, q.2⟩)
      rw [show (∑ q : (p : PieceIdx K ι) × C.P_Vert p,
          if H.Adj (Sum.inl (r, x)) (Sum.inr ⟨r, q.1, q.2⟩)
          then fl (Sum.inl (r, x), Sum.inr ⟨r, q.1, q.2⟩) else 0) =
          ∑ q ∈ T, fl (Sum.inl (r, x), Sum.inr ⟨r, q.1, q.2⟩) by rw [← Finset.sum_filter]]
      refine (Finset.sum_bij (fun q _ ↦ ⟨stubPiece q, asmPiecePort C hD hβ_bound hβ_den q⟩)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          asmGraph_adj_inl_inr.mpr ⟨rfl, q, (Finset.mem_filter.mp hq).2, rfl⟩⟩)
        (fun _ _ _ _ h ↦ asmPiecePort_sigma_inj C hD hβ_bound hβ_den h)
        (fun ⟨p, u⟩ hq ↦ by
          rcases (asmGraph_adj_inl_inr.mp (Finset.mem_filter.mp hq).2).2 with ⟨s, hs1, hsig⟩
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩, hsig.symm⟩)
        (fun s hs ↦ by
          have hsx : s.1.1 = x := (Finset.mem_filter.mp hs).2
          have hbr := asmEdgeLift_bridge hβ hD hβ_bound hβ_den C f_base f_piece r s
          rw [asmBridgeLeft_def, asmBridgeRight_def] at hbr
          conv_lhs at hbr => rw [hsx]
          exact hbr.symm)).symm
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun ⟨p, u⟩ _ ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hr' (asmGraph_adj_inl_inr.mp h).1.symm)
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hinl, hinr, neg_add_cancel]

private lemma finiteVertexSum_asmEdgeLift_inr
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ)
    (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (hf_port : ∀ p (s : ↥(pieceStubs G β K M_n D_n p)),
      @finiteVertexSum (C.P_Vert p) (C.P_fintype p) (C.P_graph p) (f_piece p) (C.P_port p s) =
        f_base (s.1.1.1.1, s.1.1.2))
    (hf_other : ∀ p (u : C.P_Vert p), (∀ s, C.P_port p s ≠ u) →
      @finiteVertexSum (C.P_Vert p) (C.P_fintype p) (C.P_graph p) (f_piece p) u = 0)
    (r : ι → Fin (deg ^ 2)) (p : PieceIdx K ι) (u : C.P_Vert p) :
    finiteVertexSum (asmGraph hβ hD hβ_bound hβ_den C)
      (asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece) (Sum.inr ⟨r, p, u⟩) = 0 := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  let H := asmGraph hβ hD hβ_bound hβ_den C
  let fl := asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinr : (∑ z : AsmExtraVert C,
      if H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inr z) then fl (Sum.inr ⟨r, p, u⟩, Sum.inr z) else 0) =
      @finiteVertexSum (C.P_Vert p) (C.P_fintype p) (C.P_graph p) (f_piece p) u := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single r]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single p]
      · rw [@finiteVertexSum_def (C.P_Vert p) (C.P_fintype p)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hadj : (C.P_graph p).Adj u w
        · have hadj' : H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inr ⟨r, p, w⟩) :=
            asmGraph_adj_inr_inr.mpr ⟨rfl, rfl, hadj⟩
          simp only [hadj', hadj, ↓reduceIte]
          dsimp only [fl, asmEdgeLift]; rw [dite_eq_left ⟨rfl, rfl⟩]
        · have hadj' : ¬ H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inr ⟨r, p, w⟩) := by
            intro h; rcases asmGraph_adj_inr_inr.mp h with ⟨_, hp, hpw⟩
            rw [Subsingleton.elim hp rfl] at hpw; exact hadj hpw
          simp only [hadj', hadj, ↓reduceIte]
      · intro p' _ hp'
        exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          obtain ⟨hp, _⟩ := (asmGraph_adj_inr_inr.mp h).2
          exact False.elim (hp' hp.symm)
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun ⟨p', w⟩ _ ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hr' (asmGraph_adj_inr_inr.mp h).1.symm)
    · intro h; exact absurd (Finset.mem_univ r) h
  by_cases hport : ∃ s₀ : ↥(pieceStubs G β K M_n D_n p), C.P_port p s₀ = u
  · obtain ⟨s₀, rfl⟩ := hport
    have hsp0 : (⟨p, C.P_port p s₀⟩ : Σ p', C.P_Vert p') =
        ⟨stubPiece s₀.1, asmPiecePort C hD hβ_bound hβ_den s₀.1⟩ := by
      rw [asmPiecePort_def]
      exact piece_sigma_eq_of_val_eq C s₀ ⟨s₀.1, mem_pieceStubs_stubPiece hD hβ_bound hβ_den s₀.1⟩
        rfl
    have hinl : (∑ r' : ι → Fin (deg ^ 2), ∑ x : BoxVert V ι K M_n D_n,
        if H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) (Sum.inl (r', x))
        then fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, Sum.inl (r', x)) else 0) =
        -f_base (s₀.1.1.1.1, s₀.1.1.2) := by
      rw [Finset.sum_eq_single r, Finset.sum_eq_single s₀.1.1.1]
      · have hadj : H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) (Sum.inl (r, s₀.1.1.1)) :=
          asmGraph_adj_inr_inl.mpr ⟨rfl, s₀.1, rfl, hsp0⟩
        simp only [hadj, ↓reduceIte]
        dsimp only [fl, asmEdgeLift]
        have hex : r = r ∧ ∃ s' : CopyStub G β K M_n D_n, s'.1.1 = s₀.1.1.1 ∧
            (⟨p, C.P_port p s₀⟩ : Σ p', C.P_Vert p') =
              ⟨stubPiece s', asmPiecePort C hD hβ_bound hβ_den s'⟩ := ⟨rfl, s₀.1, rfl, hsp0⟩
        rw [dite_eq_left hex, asmPiecePort_sigma_inj C hD hβ_bound hβ_den
          ((Classical.choose_spec hex.2).2.symm.trans hsp0)]
      · intro x _ hx; refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
        rcases (asmGraph_adj_inr_inl.mp h).2 with ⟨s', hx', hsp'⟩
        have hs_eq := asmPiecePort_sigma_inj C hD hβ_bound hβ_den (hsp'.symm.trans hsp0)
        exact hx (hx'.symm.trans (congrArg (fun q : CopyStub G β K M_n D_n ↦ q.1.1) hs_eq))
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (hr' (asmGraph_adj_inr_inl.mp h).1)
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hinl, hinr, hf_port p s₀, neg_add_cancel]
  · push Not at hport
    have hinl : (∑ r' : ι → Fin (deg ^ 2), ∑ x : BoxVert V ι K M_n D_n,
        if H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inl (r', x))
        then fl (Sum.inr ⟨r, p, u⟩, Sum.inl (r', x)) else 0) = 0 :=
      Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        rcases (asmGraph_adj_inr_inl.mp h).2 with ⟨s', _, hsp'⟩
        have hp : stubPiece s' = p := (congrArg Sigma.fst hsp').symm
        have hsp_eq : (⟨p, u⟩ : Σ q, C.P_Vert q) =
            ⟨p, C.P_port p ⟨s', hp ▸ mem_pieceStubs_stubPiece hD hβ_bound hβ_den s'⟩⟩ := by
          refine hsp'.trans ?_
          rw [asmPiecePort_def]
          rcases hp with rfl; rfl
        exact False.elim (hport _ (eq_of_heq (Sigma.mk.inj_iff.mp hsp_eq).2).symm)
    rw [hinl, hinr, hf_other p u hport, add_zero]

private lemma isFiniteCirculation_asmEdgeLift
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (f_base : V × V → ℝ) (hf_circ : IsFiniteCirculation G f_base)
    (f_piece : ∀ p : PieceIdx K ι, C.P_Vert p × C.P_Vert p → ℝ)
    (hf_piece_anti : ∀ p u v, f_piece p (v, u) = -f_piece p (u, v))
    (hf_port : ∀ p (s : ↥(pieceStubs G β K M_n D_n p)),
      @finiteVertexSum (C.P_Vert p) (C.P_fintype p) (C.P_graph p) (f_piece p) (C.P_port p s) =
        f_base (s.1.1.1.1, s.1.1.2))
    (hf_other : ∀ p (u : C.P_Vert p), (∀ s, C.P_port p s ≠ u) →
      @finiteVertexSum (C.P_Vert p) (C.P_fintype p) (C.P_graph p) (f_piece p) u = 0) :
    IsFiniteCirculation (asmGraph hβ hD hβ_bound hβ_den C)
      (asmEdgeLift hβ hD hβ_bound hβ_den C f_base f_piece) := by
  refine isFiniteCirculation_iff.mpr ⟨fun u v _ ↦
    asmEdgeLift_antisymm hβ hD hβ_bound hβ_den C f_base f_piece
      (isFiniteCirculation_iff.mp hf_circ).1 hf_piece_anti u v, fun u ↦ ?_⟩
  rcases u with ⟨r, x⟩ | ⟨r, p, w⟩
  · exact finiteVertexSum_asmEdgeLift_inl hβ hD hβ_bound hβ_den C f_base hf_circ f_piece r x
  · exact finiteVertexSum_asmEdgeLift_inr hβ hD hβ_bound hβ_den C f_base f_piece
      hf_port hf_other r p w

end GenericAssemblyHelpers

section FlowAssembly

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n d k M D : ℕ}
  (hK : 2 ≤ K) (hι : 2 ≤ Fintype.card ι) (hM : Even M_n) (hD_n : 0 < D_n)
  (hd : 3 ≤ d) (hdeg : ∀ u, G.degree u = d) (hconn : G.Connected) (hnb : ¬ IsBipartiteGraph G)
  (hD : 0 < D) [Fintype (CopyStub G β K M_n D_n)] {α : Fin k → V × V → ℝ}
  (hα_circ : ∀ i, IsFiniteCirculation G (α i))
  (hα_bound : ∀ i u v, G.Adj u v → |α i (u, v)| ≤ (M : ℝ))
  (hα_den : ∀ i u v, G.Adj u v → ∃ z : ℤ, α i (u, v) = (z : ℝ) / (D : ℝ))
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (h_orth : ∀ (i : Fin k) (b : ι), finiteEdgeInner G (α i) (fun p ↦ (β b p : ℝ)) = 0)

private noncomputable def flowPiece (p : PieceIdx K ι) :
    FlowSurgeryPiece G β K M_n D_n d k M D (p.elim K (fun _ ↦ 1))
      (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ) (pieceStubs G β K M_n D_n p) α potTarget := by
  classical
  refine Classical.choice (exists_flowSurgeryPiece (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ)
    hd hdeg hconn hnb hD (pieceStubs G β K M_n D_n p)
    (even_card_pieceStubs hβ hK hι hM hD_n hβ_bound hβ_den p)
    (fun i u v huv ↦ (isFiniteCirculation_iff.mp (hα_circ i)).1 u v huv)
    hα_bound hα_den
    (fun i ↦ sum_pieceStubs_eq_zero (hβ := hβ) hK hD_n (hα_circ i) hβ_bound hβ_den (h_orth i) p)
    potTarget (p.elim K (fun _ ↦ 1))
    (fun s _ b ↦ potTarget_mem_Icc hD_n s.1.1 b) ?_)
  cases p with
  | none => exact fun s₁ _ s₂ _ b ↦ abs_potTarget_sub_le_none hD_n s₁ s₂ b
  | some m => exact fun s₁ h₁ s₂ h₂ b ↦ abs_potTarget_sub_le_some h₁ h₂ b

/-- Assembled core of `d`-regular flow boundary surgery pieces across all `PieceIdx K ι`. -/
noncomputable def flowAssembledCore : AssembledCore G β K M_n D_n d :=
  let pc := flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
    hβ_bound hβ_den h_orth
  { P_Vert := fun p ↦ (pc p).Vert
    P_fintype := fun p ↦ (pc p).fintypeVert
    P_decEq := fun p ↦ (pc p).decEqVert
    P_graph := fun p ↦ (pc p).graph
    P_decRel := fun p ↦ (pc p).decRelGraph
    P_port := fun p ↦ (pc p).port
    P_port_inj := fun p ↦ (pc p).port_inj
    P_deg_port := fun p ↦ (pc p).deg_port
    P_deg_other := fun p ↦ (pc p).deg_other
    P_reach_port := fun p ↦ (pc p).reach_port
    P_hom := fun p ↦ (pc p).hom
    P_hom_port := fun p ↦ (pc p).hom_port
    P_pot := fun p ↦ (pc p).pot
    P_pot_range := fun p ↦ (pc p).pot_range
    P_pot_port := fun p ↦ (pc p).pot_port
    P_pot_grad := fun p ↦ (pc p).pot_grad
    P_vertBound := flowSurgeryVertBound d k M D (Fintype.card V)
    P_card_le_some := fun m ↦ (pc (some m)).card_le
    P_card_le_none := (pc none).card_le }

/-- Exact vertex-bound multiplier `flowSurgeryVertBound` of `flowAssembledCore`. -/
theorem flowAssembledCore_vertBound :
    (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth).P_vertBound = flowSurgeryVertBound d k M D (Fintype.card V) := by
  dsimp only [flowAssembledCore]

/-- Lifted `k`-tuple of rational circulations on `AsmVert (flowAssembledCore ...)`. -/
noncomputable def asmFlow (i : Fin k) :
    AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth) ×
    AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth) → ℝ :=
  asmEdgeLift hβ hD_n hβ_bound hβ_den
    (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth)
    (α i)
    (fun p ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow i)

lemma asmFlow_antisymm (i : Fin k)
    (u v : AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
      hα_den hβ_bound hβ_den h_orth)) :
    asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i (v, u) =
      -asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i (u, v) := by
  dsimp only [asmFlow]
  exact asmEdgeLift_antisymm hβ hD_n hβ_bound hβ_den _ (α i) _
    (isFiniteCirculation_iff.mp (hα_circ i)).1
    (fun p ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow_antisymm i) u v

lemma asmFlow_eq_zero_of_not_adj (i : Fin k)
    {u v : AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
      hα_den hβ_bound hβ_den h_orth)}
    (hnot : ¬ (asmGraph hβ hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n hd hdeg
      hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth)).Adj u v) :
    asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
      h_orth i (u, v) = 0 := by
  dsimp only [asmFlow]
  exact asmEdgeLift_eq_zero_of_not_adj hβ hD_n hβ_bound hβ_den _ (α i) _
    (fun p _ _ h ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow_eq_zero_of_not_adj i _ _ h) hnot

theorem isFiniteCirculation_asmFlow (i : Fin k) :
    IsFiniteCirculation
      (asmGraph hβ hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD
        hα_circ hα_bound hα_den hβ_bound hβ_den h_orth))
      (asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i) := by
  dsimp only [asmFlow]
  exact isFiniteCirculation_asmEdgeLift hβ hD_n hβ_bound hβ_den _ (α i) (hα_circ i) _
    (fun p ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow_antisymm i)
    (fun p s ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow_port_sum i s)
    (fun p u hu ↦ (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p).flow_other_sum i u hu)

theorem abs_asmFlow_le (i : Fin k)
    (e : AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth) ×
      AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
        hβ_bound hβ_den h_orth)) :
    |asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
      h_orth i e| ≤ (M : ℝ) := by
  classical
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rcases e with ⟨⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩, ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩⟩
  · dsimp only [asmFlow, asmEdgeLift]; split_ifs with h
    · exact hα_bound i x.1 y.1 (boxCopyGraph_adj.mp h.2).1
    · rw [abs_zero]; exact hM0
  · dsimp only [asmFlow, asmEdgeLift]; split_ifs with h
    · exact hα_bound i _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
    · rw [abs_zero]; exact hM0
  · dsimp only [asmFlow, asmEdgeLift]; split_ifs with h
    · rw [abs_neg]; exact hα_bound i _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
    · rw [abs_zero]; exact hM0
  · dsimp only [asmFlow, asmEdgeLift]; split_ifs with h
    · exact (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
        hβ_bound hβ_den h_orth p₁).flow_abs_le i u₁ (h.2 ▸ u₂)
    · rw [abs_zero]; exact hM0

theorem asmFlow_denom (i : Fin k)
    (e : AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth) ×
      AsmVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
        hβ_bound hβ_den h_orth)) :
    ∃ z : ℤ, asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
      hβ_den h_orth i e = (z : ℝ) / (D : ℝ) := by
  classical
  rcases e with ⟨⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩, ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩⟩ <;>
    dsimp only [asmFlow, asmEdgeLift] <;> split_ifs with h
  · exact hα_den i x.1 y.1 (boxCopyGraph_adj.mp h.2).1
  · exact ⟨0, by simp⟩
  · exact hα_den i _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
  · exact ⟨0, by simp⟩
  · obtain ⟨z, hz⟩ := hα_den i _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
    exact ⟨-z, by rw [hz, Int.cast_neg, neg_div]⟩
  · exact ⟨0, by simp⟩
  · exact (flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth p₁).flow_denom i u₁ (h.2 ▸ u₂)
  · exact ⟨0, by simp⟩

lemma asmFlow_inl_inl (i : Fin k) (r : ι → Fin (d ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i (Sum.inl (r, x), Sum.inl (r, y)) = α i (x.1, y.1) := by
  dsimp only [asmFlow]; exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den _ (α i) _ r hadj

lemma asmFlow_bridge (i : Fin k) (r : ι → Fin (d ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i (asmBridgeLeft r s, asmBridgeRight (flowAssembledCore hβ hK hι hM hD_n hd hdeg
          hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth) hD_n hβ_bound hβ_den r s) =
      α i (s.1.1.1, s.1.2) := by
  dsimp only [asmFlow]; exact asmEdgeLift_bridge hβ hD_n hβ_bound hβ_den _ (α i) _ r s

theorem not_isBipartiteGraph_asmGraph_of_nonempty (hne : Nonempty (CopyStub G β K M_n D_n)) :
    ¬ IsBipartiteGraph (asmGraph hβ hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n
      hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth)) := by
  obtain ⟨s⟩ := hne
  exact not_isBipartiteGraph_asmGraph_of_piece (by omega) _ (stubPiece s)
    ((flowPiece hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
      h_orth (stubPiece s)).not_bipartite ⟨s, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s⟩)

end FlowAssembly

section BalancedAssembly

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n d : ℕ}
  (hK : 2 ≤ K) (hD_n : 0 < D_n)
  (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u = 2 * d) (hconn : G.Connected)
  (hnb : ¬ IsBipartiteGraph G) [Fintype (CopyStub G β K M_n D_n)] {α : V × V → ℝ}
  (hα_circ : IsFiniteCirculation G α)
  (hα_mem : ∀ u v, G.Adj u v → α (u, v) ∈ ({1, -1} : Set ℝ))
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (h_orth : ∀ b : ι, finiteEdgeInner G α (fun p ↦ (β b p : ℝ)) = 0)

private noncomputable def balancedPiece (p : PieceIdx K ι) :
    BalancedSurgeryPiece G β K M_n D_n d (p.elim K (fun _ ↦ 1))
      (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ) (pieceStubs G β K M_n D_n p) α potTarget := by
  classical
  refine Classical.choice (exists_balancedSurgeryPiece (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ)
    hd hdeg hconn hnb (pieceStubs G β K M_n D_n p)
    (isFiniteCirculation_iff.mp hα_circ).1 hα_mem
    (sum_pieceStubs_eq_zero (hβ := hβ) hK hD_n hα_circ hβ_bound hβ_den h_orth p)
    potTarget (fun s _ b ↦ potTarget_mem_Icc hD_n s.1.1 b) ?_)
  cases p with
  | none => exact fun s₁ _ s₂ _ b ↦ abs_potTarget_sub_le_none hD_n s₁ s₂ b
  | some m => exact fun s₁ h₁ s₂ h₂ b ↦ abs_potTarget_sub_le_some h₁ h₂ b

/-- Assembled core of `(2 * d)`-regular balanced-orientation boundary surgery pieces. -/
noncomputable def balancedAssembledCore : AssembledCore G β K M_n D_n (2 * d) :=
  let pc := balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth
  { P_Vert := fun p ↦ (pc p).Vert
    P_fintype := fun p ↦ (pc p).fintypeVert
    P_decEq := fun p ↦ (pc p).decEqVert
    P_graph := fun p ↦ (pc p).graph
    P_decRel := fun p ↦ (pc p).decRelGraph
    P_port := fun p ↦ (pc p).port
    P_port_inj := fun p ↦ (pc p).port_inj
    P_deg_port := fun p s ↦ by convert (pc p).deg_port s
    P_deg_other := fun p u hu ↦ by convert (pc p).deg_other u hu
    P_reach_port := fun p ↦ (pc p).reach_port
    P_hom := fun p ↦ (pc p).hom
    P_hom_port := fun p ↦ (pc p).hom_port
    P_pot := fun p ↦ (pc p).pot
    P_pot_range := fun p ↦ (pc p).pot_range
    P_pot_port := fun p ↦ (pc p).pot_port
    P_pot_grad := fun p ↦ (pc p).pot_grad
    P_vertBound := combSurgeryVertBound d (Fintype.card V)
    P_card_le_some := fun m ↦ (pc (some m)).card_le
    P_card_le_none := (pc none).card_le }

/-- Exact vertex-bound multiplier `combSurgeryVertBound` of `balancedAssembledCore`. -/
theorem balancedAssembledCore_vertBound :
    (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth).P_vertBound = combSurgeryVertBound d (Fintype.card V) := by
  dsimp only [balancedAssembledCore]

/-- Lifted balanced orientation on `AsmVert (balancedAssembledCore ...)`. -/
noncomputable def asmBalancedOrient :
    AsmVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth) ×
    AsmVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth) → ℝ :=
  asmEdgeLift hβ hD_n hβ_bound hβ_den
    (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)
    α
    (fun p ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient)

lemma asmBalancedOrient_antisymm
    (u v : AsmVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth)) :
    asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
        h_orth (v, u) =
      -asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
        h_orth (u, v) := by
  dsimp only [asmBalancedOrient]
  exact asmEdgeLift_antisymm hβ hD_n hβ_bound hβ_den _ α _
    (isFiniteCirculation_iff.mp hα_circ).1
    (fun p ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient_antisymm) u v

lemma asmBalancedOrient_eq_zero_of_not_adj
    {u v : AsmVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth)}
    (hnot : ¬ (asmGraph hβ hD_n hβ_bound hβ_den (balancedAssembledCore hβ hK hD_n hd hdeg
      hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)).Adj u v) :
    asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
      h_orth (u, v) = 0 := by
  dsimp only [asmBalancedOrient]
  exact asmEdgeLift_eq_zero_of_not_adj hβ hD_n hβ_bound hβ_den _ α _
    (fun p _ _ h ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient_eq_zero_of_not_adj _ _ h) hnot

theorem isFiniteCirculation_asmBalancedOrient :
    IsFiniteCirculation
      (asmGraph hβ hD_n hβ_bound hβ_den (balancedAssembledCore hβ hK hD_n hd hdeg hconn
        hnb hα_circ hα_mem hβ_bound hβ_den h_orth))
      (asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
        h_orth) := by
  dsimp only [asmBalancedOrient]
  exact isFiniteCirculation_asmEdgeLift hβ hD_n hβ_bound hβ_den _ α hα_circ _
    (fun p ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient_antisymm)
    (fun p s ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient_port_sum s)
    (fun p u hu ↦ (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth p).orient_other_sum u hu)

lemma asmBalancedOrient_inl_inl (r : ι → Fin ((2 * d) ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
        h_orth (Sum.inl (r, x), Sum.inl (r, y)) = α (x.1, y.1) := by
  dsimp only [asmBalancedOrient]; exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den _ α _ r hadj

lemma asmBalancedOrient_bridge (r : ι → Fin ((2 * d) ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth
        (asmBridgeLeft r s, asmBridgeRight (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb
          hα_circ hα_mem hβ_bound hβ_den h_orth) hD_n hβ_bound hβ_den r s) =
      α (s.1.1.1, s.1.2) := by
  dsimp only [asmBalancedOrient]; exact asmEdgeLift_bridge hβ hD_n hβ_bound hβ_den _ α _ r s

theorem isBalancedOrientation_asmBalancedOrient :
    (asmGraph hβ hD_n hβ_bound hβ_den (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb
      hα_circ hα_mem hβ_bound hβ_den h_orth)).IsBalancedOrientation
      (asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
        h_orth) := by
  classical
  let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
    hβ_bound hβ_den h_orth
  let H := asmGraph hβ hD_n hβ_bound hβ_den C
  let o := asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
    hβ_bound hβ_den h_orth
  have hcirc := isFiniteCirculation_asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ
    hα_mem hβ_bound hβ_den h_orth
  refine SimpleGraph.isBalancedOrientation_iff.mpr
    ⟨asmBalancedOrient_antisymm hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth, fun x y hadj ↦ ?_, fun x ↦ ?_⟩
  · rcases x with ⟨r₁, x₁⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases y with ⟨r₂, x₂⟩ | ⟨r₂, p₂, u₂⟩
    · rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp hadj) with ⟨rfl, hadj'⟩
      dsimp only at hadj'
      have ho := asmBalancedOrient_inl_inl hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
        hβ_bound hβ_den h_orth r₁ hadj'
      dsimp only [o]
      rw [ho]
      exact hα_mem x₁.1 x₂.1 (boxCopyGraph_adj.mp hadj').1
    · dsimp only [o, asmBalancedOrient, asmEdgeLift]
      rw [dite_eq_left (asmGraph_adj_inl_inr.mp hadj)]
      exact hα_mem _ _ (isCopyStub_iff.mp (Classical.choose (asmGraph_adj_inl_inr.mp hadj).2).2).1
    · dsimp only [o, asmBalancedOrient, asmEdgeLift]
      rw [dite_eq_left (asmGraph_adj_inr_inl.mp hadj)]
      have hmem := hα_mem _ _
        (isCopyStub_iff.mp (Classical.choose (asmGraph_adj_inr_inl.mp hadj).2).2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
      rcases hmem with h1 | h1
      · right; linarith
      · left; linarith
    · rcases asmGraph_adj_inr_inr.mp hadj with ⟨rfl, rfl, hadj'⟩
      dsimp only [o, asmBalancedOrient, asmEdgeLift]; rw [dite_eq_left ⟨rfl, rfl⟩]
      exact (balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
        hβ_bound hβ_den h_orth p₁).orient_mem_pm_one u₁ u₂ hadj'
  · refine ⟨Set.toFinite _, ?_⟩
    have hsum : ∑ y ∈ (Set.toFinite (H.neighborSet x)).toFinset, o (x, y) =
        finiteVertexSum H o x := by
      rw [finiteVertexSum_def, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext y; simp [SimpleGraph.mem_neighborSet]) fun _ _ ↦ rfl
    exact hsum.trans ((isFiniteCirculation_iff.mp hcirc).2 x)

theorem not_isBipartiteGraph_balancedAsmGraph_of_nonempty
    (hne : Nonempty (CopyStub G β K M_n D_n)) :
    ¬ IsBipartiteGraph (asmGraph hβ hD_n hβ_bound hβ_den (balancedAssembledCore hβ hK hD_n
      hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)) := by
  obtain ⟨s⟩ := hne
  exact not_isBipartiteGraph_asmGraph_of_piece (by omega) _ (stubPiece s)
    ((balancedPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
      h_orth (stubPiece s)).not_bipartite ⟨s, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s⟩)

end BalancedAssembly

section SchreierAssembly

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n d : ℕ}
  (hK : 2 ≤ K) (hD_n : 0 < D_n)
  (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u = 2 * d) (hconn : G.Connected)
  (hnb : ¬ IsBipartiteGraph G) [Fintype (CopyStub G β K M_n D_n)] {α : Fin d → V × V → ℝ}
  (hα_circ : ∀ c, IsFiniteCirculation G (α c))
  (hα_mem : ∀ c u v, G.Adj u v → α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
  (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (h_orth : ∀ (c : Fin d) (b : ι), finiteEdgeInner G (α c) (fun p ↦ (β b p : ℝ)) = 0)

private noncomputable def schreierPiece (p : PieceIdx K ι) :
    SchreierSurgeryPiece G β K M_n D_n d (p.elim K (fun _ ↦ 1))
      (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ) (pieceStubs G β K M_n D_n p) α potTarget := by
  classical
  refine Classical.choice (exists_schreierSurgeryPiece (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ)
    hd hdeg hconn hnb (pieceStubs G β K M_n D_n p)
    (fun c u v huv ↦ (isFiniteCirculation_iff.mp (hα_circ c)).1 u v huv)
    hα_mem hα_disj
    (fun c ↦ sum_pieceStubs_eq_zero (hβ := hβ) hK hD_n (hα_circ c) hβ_bound hβ_den (h_orth c) p)
    potTarget (fun s _ b ↦ potTarget_mem_Icc hD_n s.1.1 b) ?_)
  cases p with
  | none => exact fun s₁ _ s₂ _ b ↦ abs_potTarget_sub_le_none hD_n s₁ s₂ b
  | some m => exact fun s₁ h₁ s₂ h₂ b ↦ abs_potTarget_sub_le_some h₁ h₂ b

/-- Assembled core of `(2 * d)`-regular `d`-label Schreier boundary surgery pieces. -/
noncomputable def schreierAssembledCore : AssembledCore G β K M_n D_n (2 * d) :=
  let pc := schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  { P_Vert := fun p ↦ (pc p).Vert
    P_fintype := fun p ↦ (pc p).fintypeVert
    P_decEq := fun p ↦ (pc p).decEqVert
    P_graph := fun p ↦ (pc p).graph
    P_decRel := fun p ↦ (pc p).decRelGraph
    P_port := fun p ↦ (pc p).port
    P_port_inj := fun p ↦ (pc p).port_inj
    P_deg_port := fun p s ↦ by convert (pc p).deg_port s
    P_deg_other := fun p u hu ↦ by convert (pc p).deg_other u hu
    P_reach_port := fun p ↦ (pc p).reach_port
    P_hom := fun p ↦ (pc p).hom
    P_hom_port := fun p ↦ (pc p).hom_port
    P_pot := fun p ↦ (pc p).pot
    P_pot_range := fun p ↦ (pc p).pot_range
    P_pot_port := fun p ↦ (pc p).pot_port
    P_pot_grad := fun p ↦ (pc p).pot_grad
    P_vertBound := combSurgeryVertBound d (Fintype.card V)
    P_card_le_some := fun m ↦ (pc (some m)).card_le
    P_card_le_none := (pc none).card_le }

/-- Exact vertex-bound multiplier `combSurgeryVertBound` of `schreierAssembledCore`. -/
theorem schreierAssembledCore_vertBound :
    (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth).P_vertBound = combSurgeryVertBound d (Fintype.card V) := by
  dsimp only [schreierAssembledCore]

/-- Lifted `d`-label Schreier flow on `AsmVert (schreierAssembledCore ...)`. -/
noncomputable def asmSchreierFlow (c : Fin d) :
    AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth) ×
    AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth) → ℝ :=
  asmEdgeLift hβ hD_n hβ_bound hβ_den
    (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth)
    (α c)
    (fun p ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow c)

lemma asmSchreierFlow_antisymm (c : Fin d)
    (u v : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth)) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c (v, u) =
      -asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c (u, v) := by
  dsimp only [asmSchreierFlow]
  exact asmEdgeLift_antisymm hβ hD_n hβ_bound hβ_den _ (α c) _
    (isFiniteCirculation_iff.mp (hα_circ c)).1
    (fun p ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow_antisymm c) u v

lemma asmSchreierFlow_eq_zero_of_not_adj (c : Fin d)
    {u v : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth)}
    (hnot : ¬ (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg
      hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)).Adj u v) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
      hβ_den h_orth c (u, v) = 0 := by
  dsimp only [asmSchreierFlow]
  exact asmEdgeLift_eq_zero_of_not_adj hβ hD_n hβ_bound hβ_den _ (α c) _
    (fun p _ _ h ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow_eq_zero_of_not_adj c _ _ h) hnot

private lemma asmSchreierFlow_inr_inr (c : Fin d) (r : ι → Fin ((2 * d) ^ 2))
    (p : PieceIdx K ι) (u₁ u₂ : (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ
      hα_mem hα_disj hβ_bound hβ_den h_orth).P_Vert p) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth c
        (Sum.inr ⟨r, p, u₁⟩, Sum.inr ⟨r, p, u₂⟩) =
      (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth
        p).flow c (u₁, u₂) := by
  dsimp only [asmSchreierFlow, asmEdgeLift]; rw [dite_eq_left ⟨rfl, rfl⟩]; rfl

theorem asmSchreierFlow_mem (c : Fin d)
    (u v : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth)) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
      hβ_den h_orth c (u, v) ∈ ({-1, 0, 1} : Set ℝ) := by
  classical
  rcases u with ⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases v with ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩
  · dsimp only [asmSchreierFlow, asmEdgeLift]; split_ifs with h
    · exact hα_mem c x.1 y.1 (boxCopyGraph_adj.mp h.2).1
    · simp
  · dsimp only [asmSchreierFlow, asmEdgeLift]; split_ifs with h
    · exact hα_mem c _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
    · simp
  · dsimp only [asmSchreierFlow, asmEdgeLift]; split_ifs with h
    · have hmem := hα_mem c _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
      rcases hmem with h1 | h1 | h1
      · right; right; linarith
      · right; left; linarith
      · left; linarith
    · simp
  · by_cases h : r₁ = r₂ ∧ p₁ = p₂
    · rcases h with ⟨rfl, rfl⟩
      rw [asmSchreierFlow_inr_inr]
      exact (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth p₁).flow_mem c u₁ u₂
    · dsimp only [asmSchreierFlow, asmEdgeLift]; rw [dite_eq_right h]; simp

theorem asmSchreierFlow_disj
    {u v : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth)}
    (hadj : (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg
      hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)).Adj u v) :
    ∃! c : Fin d, asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth c (u, v) ≠ 0 := by
  classical
  rcases u with ⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases v with ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩
  · rw [asmGraph_adj_inl_inl, boxCopyUnionGraph_adj] at hadj
    rcases hadj with ⟨rfl, hadj'⟩
    have hfl : ∀ c, asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth c (Sum.inl (r₁, x), Sum.inl (r₁, y)) = α c (x.1, y.1) :=
      fun c ↦ by
        dsimp only [asmSchreierFlow]
        exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den _ (α c) _ r₁ hadj'
    simp_rw [hfl]
    exact hα_disj x.1 y.1 (boxCopyGraph_adj.mp hadj').1
  · have h := asmGraph_adj_inl_inr.mp hadj
    dsimp only [asmSchreierFlow, asmEdgeLift]
    simp_rw [dite_eq_left h]
    exact hα_disj _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
  · have h := asmGraph_adj_inr_inl.mp hadj
    dsimp only [asmSchreierFlow, asmEdgeLift]
    simp_rw [dite_eq_left h, neg_ne_zero]
    exact hα_disj _ _ (isCopyStub_iff.mp (Classical.choose h.2).2).1
  · rcases asmGraph_adj_inr_inr.mp hadj with ⟨rfl, rfl, hadj'⟩
    simp_rw [asmSchreierFlow_inr_inr]
    exact (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p₁).flow_disj u₁ u₂ hadj'

private lemma asmSchreierFlow_unique_val {val : ℝ} (hval : val = 1 ∨ val = -1) (c : Fin d)
    (hα_val : ∀ u : V, ∃! v, G.Adj u v ∧ α c (u, v) = val)
    (u : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth)) :
    ∃! v, (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg
      hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)).Adj u v ∧
      asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c (u, v) = val := by
  classical
  let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  let H := asmGraph hβ hD_n hβ_bound hβ_den C
  let fl := asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
    hβ_den h_orth c
  rcases u with ⟨r, x⟩ | ⟨r, p, w⟩
  · obtain ⟨w₀, ⟨hw₀_adj, hw₀_val⟩, hw₀_uniq⟩ := hα_val x.1
    by_cases hstub : IsCopyStub G β K M_n D_n (x, w₀)
    · let s₀ : CopyStub G β K M_n D_n := ⟨(x, w₀), hstub⟩
      refine ⟨asmBridgeRight C hD_n hβ_bound hβ_den r s₀,
        ⟨?_, ?_⟩, fun v ⟨hv_adj, hv_fl⟩ ↦ ?_⟩
      · exact (asmBridgeLeft_def (C := C) r s₀) ▸
          asmGraph_bridge_adj hβ hD_n hβ_bound hβ_den C r s₀
      · have hbr := asmEdgeLift_bridge hβ hD_n hβ_bound hβ_den C (α c)
          (fun p ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
            hβ_bound hβ_den h_orth p).flow c) r s₀
        rw [asmBridgeLeft_def] at hbr
        exact hbr.trans hw₀_val
      · rcases v with ⟨r', y⟩ | ⟨r', p', w'⟩
        · rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp hv_adj) with ⟨rfl, hadj'⟩
          dsimp only at hadj' hv_fl
          have hv' : asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
              hβ_bound hβ_den h_orth c (Sum.inl (r, x), Sum.inl (r, y)) = α c (x.1, y.1) := by
            dsimp only [asmSchreierFlow]
            exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den C (α c) _ r hadj'
          rw [hv'] at hv_fl
          have hy1 : y.1 = w₀ := hw₀_uniq y.1 ⟨(boxCopyGraph_adj.mp hadj').1, hv_fl⟩
          exact absurd ⟨y, hy1, hadj'⟩ ((isCopyStub_iff_no_lift (hβ := hβ) x w₀).mp hstub).2
        · rcases asmGraph_adj_inl_inr.mp hv_adj with ⟨rfl, s', hx', hsig⟩
          dsimp only [fl, asmSchreierFlow, asmEdgeLift] at hv_fl
          have hex : r = r ∧ ∃ s, s.1.1 = x ∧ (⟨p', w'⟩ : Σ q, C.P_Vert q) =
              ⟨stubPiece s, asmPiecePort C hD_n hβ_bound hβ_den s⟩ := ⟨rfl, s', hx', hsig⟩
          rw [dite_eq_left hex] at hv_fl
          let s'' := Classical.choose hex.2
          have hs''_spec := Classical.choose_spec hex.2
          have hw1 : s''.1.2 = w₀ := hw₀_uniq s''.1.2
            ⟨hs''_spec.1 ▸ (isCopyStub_iff.mp s''.2).1, by rw [← hs''_spec.1]; exact hv_fl⟩
          have hs''_eq : s'' = s₀ := Subtype.ext (Prod.ext hs''_spec.1 hw1)
          have hsig' : (⟨p', w'⟩ : Σ q, C.P_Vert q) =
              ⟨stubPiece s₀, asmPiecePort C hD_n hβ_bound hβ_den s₀⟩ :=
            hs''_spec.2.trans (hs''_eq ▸ rfl)
          rw [asmBridgeRight_def]
          exact congrArg (fun q : Σ q, C.P_Vert q ↦ (Sum.inr ⟨r, q.1, q.2⟩ : AsmVert C)) hsig'
    · have hex : ∃ y, y.1 = w₀ ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x y := by
        by_contra hno
        exact hstub ((isCopyStub_iff_no_lift (hβ := hβ) x w₀).mpr ⟨hw₀_adj, hno⟩)
      obtain ⟨y₀, hy₀_1, hy₀_adj⟩ := hex
      refine ⟨Sum.inl (r, y₀),
        ⟨asmGraph_adj_inl_inl.mpr (boxCopyUnionGraph_adj.mpr ⟨rfl, hy₀_adj⟩), ?_⟩,
        fun v ⟨hv_adj, hv_fl⟩ ↦ ?_⟩
      · have hfl : asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
            hβ_bound hβ_den h_orth c (Sum.inl (r, x), Sum.inl (r, y₀)) = α c (x.1, y₀.1) := by
          dsimp only [asmSchreierFlow]
          exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den C (α c) _ r hy₀_adj
        rw [hfl, hy₀_1, hw₀_val]
      · rcases v with ⟨r', y⟩ | ⟨r', p', w'⟩
        · rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp hv_adj) with ⟨rfl, hadj'⟩
          dsimp only at hadj' hv_fl
          have hfl : asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
              hβ_bound hβ_den h_orth c (Sum.inl (r, x), Sum.inl (r, y)) = α c (x.1, y.1) := by
            dsimp only [asmSchreierFlow]
            exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den C (α c) _ r hadj'
          rw [hfl] at hv_fl
          have hy1 : y.1 = w₀ := hw₀_uniq y.1 ⟨(boxCopyGraph_adj.mp hadj').1, hv_fl⟩
          have hy_eq : y = y₀ := Prod.ext (hy1.trans hy₀_1.symm) (funext fun b ↦ BoxCoord.ext (by
            have h1 := (boxCopyGraph_adj.mp hadj').2 b
            have h2 := (boxCopyGraph_adj.mp hy₀_adj).2 b
            rw [hy1] at h1; rw [hy₀_1] at h2; linarith))
          rw [hy_eq]
        · rcases asmGraph_adj_inl_inr.mp hv_adj with ⟨rfl, s', hx', hsig⟩
          dsimp only [fl, asmSchreierFlow, asmEdgeLift] at hv_fl
          have hex' : r = r ∧ ∃ s, s.1.1 = x ∧ (⟨p', w'⟩ : Σ q, C.P_Vert q) =
              ⟨stubPiece s, asmPiecePort C hD_n hβ_bound hβ_den s⟩ := ⟨rfl, s', hx', hsig⟩
          rw [dite_eq_left hex'] at hv_fl
          let s'' := Classical.choose hex'.2
          have hs''_spec := Classical.choose_spec hex'.2
          have hw1 : s''.1.2 = w₀ := hw₀_uniq s''.1.2
            ⟨hs''_spec.1 ▸ (isCopyStub_iff.mp s''.2).1, by rw [← hs''_spec.1]; exact hv_fl⟩
          exact absurd (by rw [← hs''_spec.1, ← hw1]; exact s''.2) hstub
  · let pc := schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p
    by_cases hport : ∃ s₀ : ↥(pieceStubs G β K M_n D_n p), C.P_port p s₀ = w
    · obtain ⟨s₀, rfl⟩ := hport
      have hsp0 : (⟨p, C.P_port p s₀⟩ : Σ p', C.P_Vert p') =
          ⟨stubPiece s₀.1, asmPiecePort C hD_n hβ_bound hβ_den s₀.1⟩ := by
        rw [asmPiecePort_def]
        exact piece_sigma_eq_of_val_eq C s₀
          ⟨s₀.1, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s₀.1⟩ rfl
      have hbr_adj : H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) (Sum.inl (r, s₀.1.1.1)) :=
        asmGraph_adj_inr_inl.mpr ⟨rfl, s₀.1, rfl, hsp0⟩
      have hbr_fl : fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, Sum.inl (r, s₀.1.1.1)) =
          -α c (s₀.1.1.1.1, s₀.1.1.2) := by
        dsimp only [fl, asmSchreierFlow, asmEdgeLift]
        have hex : r = r ∧ ∃ s' : CopyStub G β K M_n D_n, s'.1.1 = s₀.1.1.1 ∧
            (⟨p, C.P_port p s₀⟩ : Σ p', C.P_Vert p') =
              ⟨stubPiece s', asmPiecePort C hD_n hβ_bound hβ_den s'⟩ := ⟨rfl, s₀.1, rfl, hsp0⟩
        rw [dite_eq_left hex, asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den
          ((Classical.choose_spec hex.2).2.symm.trans hsp0)]
      have hinr_fl : ∀ v' : C.P_Vert p,
          fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, Sum.inr ⟨r, p, v'⟩) =
            pc.flow c (pc.port s₀, v') := fun v' ↦ by
        dsimp only [fl, asmSchreierFlow, asmEdgeLift]; rw [dite_eq_left ⟨rfl, rfl⟩]; rfl
      have huniq_piece :
          (∃! v' : pc.Vert, pc.graph.Adj (pc.port s₀) v' ∧ pc.flow c (pc.port s₀, v') = val) →
          (∀ x, H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) (Sum.inl x) →
            fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, Sum.inl x) ≠ val) →
          ∃! v : AsmVert C, H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) v ∧
            fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, v) = val := by
        rintro ⟨v₀, ⟨hv₀_adj, hv₀_fl⟩, hv₀_uniq⟩ hno_inl
        refine ⟨Sum.inr ⟨r, p, v₀⟩, ⟨asmGraph_adj_inr_inr.mpr ⟨rfl, rfl, hv₀_adj⟩,
          (hinr_fl v₀).trans hv₀_fl⟩, fun v ⟨hv_adj, hv_fl⟩ ↦ ?_⟩
        rcases v with x | ⟨r', p', v'⟩
        · exact absurd hv_fl (hno_inl x hv_adj)
        · rcases asmGraph_adj_inr_inr.mp hv_adj with ⟨rfl, rfl, hv'⟩
          rw [hinr_fl v'] at hv_fl
          exact congrArg (fun q : C.P_Vert p ↦ (Sum.inr ⟨r, p, q⟩ : AsmVert C))
            (hv₀_uniq v' ⟨hv', hv_fl⟩)
      have huniq_bridge :
          -α c (s₀.1.1.1.1, s₀.1.1.2) = val →
          (∀ v' : pc.Vert, pc.flow c (pc.port s₀, v') ≠ val) →
          ∃! v : AsmVert C, H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) v ∧
            fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, v) = val := by
        intro hbr_eq hno_inr
        refine ⟨Sum.inl (r, s₀.1.1.1), ⟨hbr_adj, hbr_fl.trans hbr_eq⟩, fun v ⟨hv_adj, hv_fl⟩ ↦ ?_⟩
        rcases v with ⟨r', x'⟩ | ⟨r', p', v'⟩
        · rcases asmGraph_adj_inr_inl.mp hv_adj with ⟨rfl, s', rfl, hsp'⟩
          have hs_eq := asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den (hsp'.symm.trans hsp0)
          subst hs_eq; rfl
        · rcases asmGraph_adj_inr_inr.mp hv_adj with ⟨rfl, rfl, _⟩
          rw [hinr_fl v'] at hv_fl; exact absurd hv_fl (hno_inr v')
      have hno_inl_of_ne : -α c (s₀.1.1.1.1, s₀.1.1.2) ≠ val →
          ∀ x, H.Adj (Sum.inr ⟨r, p, C.P_port p s₀⟩) (Sum.inl x) →
            fl (Sum.inr ⟨r, p, C.P_port p s₀⟩, Sum.inl x) ≠ val := by
        intro hne ⟨r', x'⟩ hadj
        rcases asmGraph_adj_inr_inl.mp hadj with ⟨rfl, s', rfl, hsp'⟩
        have hs_eq := asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den (hsp'.symm.trans hsp0)
        subst hs_eq; rwa [hbr_fl]
      have hmem := hα_mem c _ _ (isCopyStub_iff.mp s₀.1.2).1
      rcases mem_three_iff_real hmem with ha | ha | ha
      · rcases hval with rfl | rfl
        · exact huniq_bridge (by linarith) (pc.flow_port_neg_case c s₀ ha).2
        · exact huniq_piece (pc.flow_port_neg_case c s₀ ha).1 (hno_inl_of_ne (by linarith))
      · rcases hval with rfl | rfl
        · exact huniq_piece (pc.flow_port_zero_case c s₀ ha).1 (hno_inl_of_ne (by linarith))
        · exact huniq_piece (pc.flow_port_zero_case c s₀ ha).2 (hno_inl_of_ne (by linarith))
      · rcases hval with rfl | rfl
        · exact huniq_piece (pc.flow_port_pos_case c s₀ ha).1 (hno_inl_of_ne (by linarith))
        · exact huniq_bridge (by linarith) (pc.flow_port_pos_case c s₀ ha).2
    · push Not at hport
      have hno_inl : ∀ x, ¬ H.Adj (Sum.inr ⟨r, p, w⟩) (Sum.inl x) := fun ⟨r', x'⟩ hadj ↦ by
        rcases (asmGraph_adj_inr_inl.mp hadj).2 with ⟨s', _, hsp'⟩
        have hp : stubPiece s' = p := (congrArg Sigma.fst hsp').symm
        have hsp_eq : (⟨p, w⟩ : Σ q, C.P_Vert q) =
            ⟨p, C.P_port p ⟨s', hp ▸ mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s'⟩⟩ := by
          refine hsp'.trans ?_; rw [asmPiecePort_def]; rcases hp with rfl; rfl
        exact hport _ (eq_of_heq (Sigma.mk.inj_iff.mp hsp_eq).2).symm
      have hpiece := hval.elim
        (fun hv ↦ hv ▸ pc.flow_other_unique_pos c w hport)
        (fun hv ↦ hv ▸ pc.flow_other_unique_neg c w hport)
      obtain ⟨v₀, ⟨hv₀_adj, hv₀_fl⟩, hv₀_uniq⟩ := hpiece
      refine ⟨Sum.inr ⟨r, p, v₀⟩, ⟨asmGraph_adj_inr_inr.mpr ⟨rfl, rfl, hv₀_adj⟩, ?_⟩,
        fun v ⟨hv_adj, hv_fl⟩ ↦ ?_⟩
      · dsimp only [fl, asmSchreierFlow, asmEdgeLift]; rw [dite_eq_left ⟨rfl, rfl⟩]; exact hv₀_fl
      · rcases v with x | ⟨r', p', v'⟩
        · exact absurd hv_adj (hno_inl x)
        · rcases asmGraph_adj_inr_inr.mp hv_adj with ⟨rfl, rfl, hv'⟩
          dsimp only [fl, asmSchreierFlow, asmEdgeLift] at hv_fl
          rw [dite_eq_left ⟨rfl, rfl⟩] at hv_fl
          exact congrArg (fun q : C.P_Vert p ↦ (Sum.inr ⟨r, p, q⟩ : AsmVert C))
            (hv₀_uniq v' ⟨hv', hv_fl⟩)
where
  mem_three_iff_real {x a b c : ℝ} (h : x ∈ ({a, b, c} : Set ℝ)) :
      x = a ∨ x = b ∨ x = c := by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h

theorem asmSchreierFlow_unique_pos
    (hα_pos : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = 1) (c : Fin d)
    (u : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth)) :
    ∃! v, (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg hconn
      hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)).Adj u v ∧
      asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c (u, v) = 1 :=
  asmSchreierFlow_unique_val hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
    hβ_den h_orth (Or.inl rfl) c (hα_pos c) u

theorem asmSchreierFlow_unique_neg
    (hα_neg : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = -1) (c : Fin d)
    (u : AsmVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth)) :
    ∃! v, (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg hconn
      hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)).Adj u v ∧
      asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c (u, v) = -1 :=
  asmSchreierFlow_unique_val hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
    hβ_den h_orth (Or.inr rfl) c (hα_neg c) u

theorem isFiniteCirculation_asmSchreierFlow (c : Fin d) :
    IsFiniteCirculation
      (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg hconn
        hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth))
      (asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth c) := by
  dsimp only [asmSchreierFlow]
  exact isFiniteCirculation_asmEdgeLift hβ hD_n hβ_bound hβ_den _ (α c) (hα_circ c) _
    (fun p ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow_antisymm c)
    (fun p s ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow_port_sum c s)
    (fun p u hu ↦ (schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth p).flow_other_sum c u hu)

lemma asmSchreierFlow_inl_inl (c : Fin d) (r : ι → Fin ((2 * d) ^ 2))
    {x y : BoxVert V ι K M_n D_n} (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
        h_orth c (Sum.inl (r, x), Sum.inl (r, y)) = α c (x.1, y.1) := by
  dsimp only [asmSchreierFlow]; exact asmEdgeLift_inl_inl hβ hD_n hβ_bound hβ_den _ (α c) _ r hadj

lemma asmSchreierFlow_bridge (c : Fin d) (r : ι → Fin ((2 * d) ^ 2))
    (s : CopyStub G β K M_n D_n) :
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth c
        (asmBridgeLeft r s, asmBridgeRight (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb
          hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth) hD_n hβ_bound hβ_den r s) =
      α c (s.1.1.1, s.1.2) := by
  dsimp only [asmSchreierFlow]; exact asmEdgeLift_bridge hβ hD_n hβ_bound hβ_den _ (α c) _ r s

theorem not_isBipartiteGraph_schreierAsmGraph_of_nonempty
    (hne : Nonempty (CopyStub G β K M_n D_n)) :
    ¬ IsBipartiteGraph (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n
      hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth)) := by
  obtain ⟨s⟩ := hne
  exact not_isBipartiteGraph_asmGraph_of_piece (by omega) _ (stubPiece s)
    ((schreierPiece hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
      h_orth (stubPiece s)).not_bipartite ⟨s, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s⟩)

end SchreierAssembly

section ColorAssembly

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n d : ℕ}
  {col : V → Bool} {baseEdgeCol : G.EdgeLabeling (Fin d)}
  (hK : 2 ≤ K) (hD_n : 0 < D_n)
  (hd : 3 ≤ d) (hdeg : ∀ u, G.degree u = d) (hconn : G.Connected)
  (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (hbase : G.IsProperEdgeColoring baseEdgeCol)
  [Fintype (CopyStub G β K M_n D_n)]
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (h_orth : ∀ (i : Fin d) (b : ι),
    finiteEdgeInner G (bipartiteColorCirc G col baseEdgeCol i) (fun p ↦ (β b p : ℝ)) = 0)

private noncomputable def colorPiece (p : PieceIdx K ι) :
    ColorSurgeryPiece G β K M_n D_n d (p.elim K (fun _ ↦ 1))
      (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ) (pieceStubs G β K M_n D_n p) col baseEdgeCol
      potTarget := by
  classical
  refine Classical.choice (exists_colorSurgeryPiece (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ)
    hd hdeg hconn hcol hbase (pieceStubs G β K M_n D_n p)
    (fun i ↦ sum_pieceStubs_eq_zero (hβ := hβ) hK hD_n
      (isFiniteCirculation_bipartiteColorCirc hd G hdeg col hcol baseEdgeCol hbase i)
      hβ_bound hβ_den (h_orth i) p)
    potTarget (fun s _ b ↦ potTarget_mem_Icc hD_n s.1.1 b) ?_)
  cases p with
  | none => exact fun s₁ _ s₂ _ b ↦ abs_potTarget_sub_le_none hD_n s₁ s₂ b
  | some m => exact fun s₁ h₁ s₂ h₂ b ↦ abs_potTarget_sub_le_some h₁ h₂ b

/-- Assembled core of bipartite `d`-edge-colored boundary surgery pieces. -/
noncomputable def colorAssembledCore : AssembledCore G β K M_n D_n d :=
  let pc := colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  { P_Vert := fun p ↦ (pc p).Vert
    P_fintype := fun p ↦ (pc p).fintypeVert
    P_decEq := fun p ↦ (pc p).decEqVert
    P_graph := fun p ↦ (pc p).graph
    P_decRel := fun p ↦ (pc p).decRelGraph
    P_port := fun p ↦ (pc p).port
    P_port_inj := fun p ↦ (pc p).port_inj
    P_deg_port := fun p s ↦ by convert (pc p).deg_port s
    P_deg_other := fun p u hu ↦ by convert (pc p).deg_other u hu
    P_reach_port := fun p ↦ (pc p).reach_port
    P_hom := fun p ↦ (pc p).hom
    P_hom_port := fun p ↦ (pc p).hom_port
    P_pot := fun p ↦ (pc p).pot
    P_pot_range := fun p ↦ (pc p).pot_range
    P_pot_port := fun p ↦ (pc p).pot_port
    P_pot_grad := fun p ↦ (pc p).pot_grad
    P_vertBound := colorSurgeryVertBound d (Fintype.card V)
    P_card_le_some := fun m ↦ (pc (some m)).card_le
    P_card_le_none := (pc none).card_le }

/-- Exact vertex-bound multiplier `colorSurgeryVertBound` of `colorAssembledCore`. -/
theorem colorAssembledCore_vertBound :
    (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth).P_vertBound = colorSurgeryVertBound d (Fintype.card V) := by
  dsimp only [colorAssembledCore]

/-- Proper 2-coloring of `AsmVert (colorAssembledCore ...)` agreeing with `col ∘ asmHom`. -/
noncomputable def asmBicol :
    AsmVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth) → Bool
  | Sum.inl (_, x) => col x.1
  | Sum.inr ⟨_, p, u⟩ =>
      (colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth p).bicol u

theorem asmBicol_eq_col_hom
    (u : AsmVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth)) :
    asmBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth u =
      col (asmHom hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
        hcol hbase hβ_bound hβ_den h_orth) u) := by
  rcases u with ⟨r, x⟩ | ⟨r, p, u⟩
  · rw [asmHom_inl]; rfl
  · rw [asmHom_inr]
    exact (colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth p).bicol_eq_col_hom u

theorem asmBicol_proper
    (u v : AsmVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth))
    (hadj : (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth)).Adj u v) :
    asmBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth u ≠
      asmBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth v := by
  rw [asmBicol_eq_col_hom, asmBicol_eq_col_hom]
  exact hcol _ _ ((asmHom hβ hD_n hβ_bound hβ_den _).map_rel hadj)

/-- Proper `d`-edge coloring on `asmGraph (colorAssembledCore ...)`. -/
noncomputable def asmEdgeColor :
    (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol
      hbase hβ_bound hβ_den h_orth)).EdgeLabeling (Fin d) := by
  classical
  let pc := colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  refine SimpleGraph.EdgeLabeling.mk (fun u v hadj ↦ match u, v, hadj with
    | Sum.inl (_, x), Sum.inl (_, y), h =>
        baseEdgeCol.get x.1 y.1
          (boxCopyGraph_adj.mp (boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h)).2).1
    | Sum.inl (_, _), Sum.inr ⟨_, _, _⟩, h =>
        let s := Classical.choose (asmGraph_adj_inl_inr.mp h).2
        baseEdgeCol.get s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1
    | Sum.inr ⟨_, _, _⟩, Sum.inl (_, _), h =>
        let s := Classical.choose (asmGraph_adj_inr_inl.mp h).2
        baseEdgeCol.get s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1
    | Sum.inr ⟨_, p₁, u₁⟩, Sum.inr ⟨_, p₂, u₂⟩, h =>
        have h' : ∃ hp : p₁ = p₂, (pc p₁).graph.Adj u₁ (hp ▸ u₂) :=
          (asmGraph_adj_inr_inr.mp h).2
        (pc p₁).edgeCol.get u₁ (h'.choose ▸ u₂) h'.choose_spec) ?_
  intro u v hadj
  rcases u with ⟨r₁, x⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases v with ⟨r₂, y⟩ | ⟨r₂, p₂, u₂⟩
  · exact congrArg baseEdgeCol (Subtype.ext Sym2.eq_swap)
  · rfl
  · rfl
  · rcases asmGraph_adj_inr_inr.mp hadj with ⟨rfl, rfl, _⟩
    exact congrArg (pc p₁).edgeCol (Subtype.ext Sym2.eq_swap)

private lemma edgeLabeling_get_eq {α γ : Type*} {H : SimpleGraph α} (L : H.EdgeLabeling γ)
    {u₁ v₁ u₂ v₂ : α} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) :
    L.get u₁ v₁ h₁ = L.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

lemma asmEdgeColor_inl_inl (r : ι → Fin (d ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (Sum.inl (r, x)) (Sum.inl (r, y))
        (asmGraph_adj_inl_inl.mpr (boxCopyUnionGraph_adj.mpr ⟨rfl, hadj⟩)) =
      baseEdgeCol.get x.1 y.1 (boxCopyGraph_adj.mp hadj).1 := by
  rw [asmEdgeColor, SimpleGraph.EdgeLabeling.get_mk]

private lemma asmEdgeColor_inl_inr (r r' : ι → Fin (d ^ 2)) (x : BoxVert V ι K M_n D_n)
    (p : PieceIdx K ι)
    (u : (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).P_Vert p)
    (hadj : (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth)).Adj (Sum.inl (r, x)) (Sum.inr ⟨r', p, u⟩)) :
    (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (Sum.inl (r, x)) (Sum.inr ⟨r', p, u⟩) hadj =
      let s := Classical.choose (asmGraph_adj_inl_inr.mp hadj).2
      baseEdgeCol.get s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1 := by
  dsimp only [asmEdgeColor]; rw [SimpleGraph.EdgeLabeling.get_mk]

private lemma asmEdgeColor_inr_inl (r' : ι → Fin (d ^ 2)) (p : PieceIdx K ι)
    (u : (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).P_Vert p)
    (r : ι → Fin (d ^ 2)) (x : BoxVert V ι K M_n D_n)
    (hadj : (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth)).Adj (Sum.inr ⟨r', p, u⟩) (Sum.inl (r, x))) :
    (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (Sum.inr ⟨r', p, u⟩) (Sum.inl (r, x)) hadj =
      let s := Classical.choose (asmGraph_adj_inr_inl.mp hadj).2
      baseEdgeCol.get s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1 := by
  dsimp only [asmEdgeColor]; rw [SimpleGraph.EdgeLabeling.get_mk]

private lemma asmEdgeColor_inr_inr (r : ι → Fin (d ^ 2)) (p : PieceIdx K ι)
    (u₁ u₂ : (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth).P_Vert p)
    (hadj : (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth)).Adj (Sum.inr ⟨r, p, u₁⟩) (Sum.inr ⟨r, p, u₂⟩))
    (hadj' : (colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth p).graph.Adj
      u₁ u₂) :
    (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (Sum.inr ⟨r, p, u₁⟩) (Sum.inr ⟨r, p, u₂⟩) hadj =
      (colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth p).edgeCol.get
        u₁ u₂ hadj' := by dsimp only [asmEdgeColor]; rw [SimpleGraph.EdgeLabeling.get_mk]

lemma asmEdgeColor_bridge (r : ι → Fin (d ^ 2)) (s : CopyStub G β K M_n D_n) :
    (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (asmBridgeLeft r s)
        (asmBridgeRight (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase
          hβ_bound hβ_den h_orth) hD_n hβ_bound hβ_den r s)
        (asmGraph_bridge_adj hβ hD_n hβ_bound hβ_den _ r s) =
      baseEdgeCol.get s.1.1.1 s.1.2 (isCopyStub_iff.mp s.2).1 := by
  let C := colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  let ec := asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  have hadj := asmGraph_bridge_adj hβ hD_n hβ_bound hβ_den C r s
  have hadj' : (asmGraph hβ hD_n hβ_bound hβ_den C).Adj (Sum.inl (r, s.1.1))
      (Sum.inr ⟨r, stubPiece s, asmPiecePort C hD_n hβ_bound hβ_den s⟩) := by
    rwa [← asmBridgeLeft_def (C := C) r s, ← asmBridgeRight_def C hD_n hβ_bound hβ_den r s]
  have h1 := edgeLabeling_get_eq ec (asmBridgeLeft_def r s)
    (asmBridgeRight_def C hD_n hβ_bound hβ_den r s) hadj hadj'
  rw [h1]
  dsimp only [ec]
  rw [asmEdgeColor_inl_inr]
  have hs_eq : Classical.choose (asmGraph_adj_inl_inr.mp hadj').2 = s :=
    asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den
      (Classical.choose_spec (asmGraph_adj_inl_inr.mp hadj').2).2.symm
  exact edgeLabeling_get_eq baseEdgeCol
    (congrArg (fun q : CopyStub G β K M_n D_n ↦ q.1.1.1) hs_eq)
    (congrArg (fun q : CopyStub G β K M_n D_n ↦ q.1.2) hs_eq) _ _

theorem isProperEdgeColoring_asmEdgeColor :
    (asmGraph hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol
      hbase hβ_bound hβ_den h_orth)).IsProperEdgeColoring
      (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth) := by
  classical
  let C := colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  let H := asmGraph hβ hD_n hβ_bound hβ_den C
  let ec := asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  let pc := colorPiece hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  have hbase_adj := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hbase
  have hbridge_hom : ∀ {r r' : ι → Fin (d ^ 2)} {p' : PieceIdx K ι} {u' : C.P_Vert p'}
      (s : CopyStub G β K M_n D_n), r = r' →
      (⟨p', u'⟩ : Σ q, C.P_Vert q) = ⟨stubPiece s, asmPiecePort C hD_n hβ_bound hβ_den s⟩ →
      asmHom hβ hD_n hβ_bound hβ_den C (Sum.inr ⟨r', p', u'⟩) = s.1.2 := by
    intro r r' p' u' s hr hsig; subst hr
    have hpt : (Sum.inr ⟨r, p', u'⟩ : AsmVert C) =
        asmBridgeRight C hD_n hβ_bound hβ_den r s := by
      rw [asmBridgeRight_def]
      exact congrArg (fun q : Σ q, C.P_Vert q ↦ (Sum.inr ⟨r, q.1, q.2⟩ : AsmVert C)) hsig
    rw [hpt, asmHom_bridgeRight]
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  rcases v with ⟨r, x⟩ | ⟨r, p, u⟩
  · have hcol_hom : ∀ w (hw : H.Adj (Sum.inl (r, x)) w),
        ∃ hg : G.Adj x.1 (asmHom hβ hD_n hβ_bound hβ_den C w),
          ec.get (Sum.inl (r, x)) w hw = baseEdgeCol.get x.1 _ hg := fun w hw ↦ by
      rcases w with ⟨r', y⟩ | ⟨r', p', u'⟩
      · have hg : G.Adj x.1 (asmHom hβ hD_n hβ_bound hβ_den C (Sum.inl (r', y))) := by
          simpa [asmHom_inl] using (asmHom hβ hD_n hβ_bound hβ_den C).map_rel hw
        refine ⟨hg, ?_⟩
        rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp hw) with ⟨rfl, hadj'⟩
        dsimp only at hadj'
        have hget := asmEdgeColor_inl_inl hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
          h_orth r hadj'
        have he1 := edgeLabeling_get_eq ec rfl rfl hw
          (asmGraph_adj_inl_inl.mpr (boxCopyUnionGraph_adj.mpr ⟨rfl, hadj'⟩))
        have he2 := edgeLabeling_get_eq baseEdgeCol rfl
          (asmHom_inl (C := C) r y).symm (boxCopyGraph_adj.mp hadj').1 hg
        exact he1.trans (hget.trans he2)
      · let s := Classical.choose (asmGraph_adj_inl_inr.mp hw).2
        have hs := Classical.choose_spec (asmGraph_adj_inl_inr.mp hw).2
        have hhom_w := hbridge_hom s (asmGraph_adj_inl_inr.mp hw).1 hs.2
        have hg : G.Adj x.1 (asmHom hβ hD_n hβ_bound hβ_den C (Sum.inr ⟨r', p', u'⟩)) := by
          simpa [asmHom_inl] using (asmHom hβ hD_n hβ_bound hβ_den C).map_rel hw
        refine ⟨hg, ?_⟩
        dsimp only [ec]
        rw [asmEdgeColor_inl_inr]
        exact edgeLabeling_get_eq baseEdgeCol (congrArg Prod.fst hs.1) hhom_w.symm _ hg
    obtain ⟨hg₁, hec₁⟩ := hcol_hom w₁ h₁
    obtain ⟨hg₂, hec₂⟩ := hcol_hom w₂ h₂
    have hhom_eq : asmHom hβ hD_n hβ_bound hβ_den C w₁ =
        asmHom hβ hD_n hβ_bound hβ_den C w₂ :=
      hbase_adj x.1 _ _ hg₁ hg₂ (hec₁.symm.trans (heq.trans hec₂))
    rcases w₁ with ⟨r₁, y₁⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases w₂ with ⟨r₂, y₂⟩ | ⟨r₂, p₂, u₂⟩
    · rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h₁) with ⟨rfl, hadj₁⟩
      rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h₂) with ⟨rfl, hadj₂⟩
      rw [asmHom_inl, asmHom_inl] at hhom_eq
      have hy_eq : y₁ = y₂ := Prod.ext hhom_eq (funext fun b ↦ BoxCoord.ext (by
        have ha1 := (boxCopyGraph_adj.mp hadj₁).2 b
        have ha2 := (boxCopyGraph_adj.mp hadj₂).2 b
        rw [hhom_eq] at ha1; linarith))
      rw [hy_eq]
    · rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h₁) with ⟨rfl, hadj₁⟩
      rcases (asmGraph_adj_inl_inr.mp h₂) with ⟨rfl, s₂, hx₂, hsig₂⟩
      rw [asmHom_inl, hbridge_hom s₂ rfl hsig₂] at hhom_eq
      exact absurd ⟨y₁, hhom_eq, hadj₁⟩
        ((isCopyStub_iff_no_lift (hβ := hβ) x s₂.1.2).mp (hx₂ ▸ s₂.2)).2
    · rcases (asmGraph_adj_inl_inr.mp h₁) with ⟨rfl, s₁, hx₁, hsig₁⟩
      rcases boxCopyUnionGraph_adj.mp (asmGraph_adj_inl_inl.mp h₂) with ⟨rfl, hadj₂⟩
      rw [asmHom_inl, hbridge_hom s₁ rfl hsig₁] at hhom_eq
      exact absurd ⟨y₂, hhom_eq.symm, hadj₂⟩
        ((isCopyStub_iff_no_lift (hβ := hβ) x s₁.1.2).mp (hx₁ ▸ s₁.2)).2
    · rcases (asmGraph_adj_inl_inr.mp h₁) with ⟨rfl, s₁, hx₁, hsig₁⟩
      rcases (asmGraph_adj_inl_inr.mp h₂) with ⟨rfl, s₂, hx₂, hsig₂⟩
      rw [hbridge_hom s₁ rfl hsig₁, hbridge_hom s₂ rfl hsig₂] at hhom_eq
      have hs_eq : s₁ = s₂ := Subtype.ext (Prod.ext (hx₁.trans hx₂.symm) hhom_eq)
      subst hs_eq
      exact congrArg (fun q : Σ q, C.P_Vert q ↦ (Sum.inr ⟨r, q.1, q.2⟩ : AsmVert C))
        (hsig₁.trans hsig₂.symm)
  · have h_inr_inl_inr : ∀ {r₁} {x₁} {r₂} {p₂} {u₂}
        (h₁' : H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inl (r₁, x₁)))
        (h₂' : H.Adj (Sum.inr ⟨r, p, u⟩) (Sum.inr ⟨r₂, p₂, u₂⟩)),
        ec.get (Sum.inr ⟨r, p, u⟩) (Sum.inl (r₁, x₁)) h₁' ≠
          ec.get (Sum.inr ⟨r, p, u⟩) (Sum.inr ⟨r₂, p₂, u₂⟩) h₂' := by
      intro r₁ x₁ r₂ p₂ u₂ h₁' h₂' heq'
      rcases (asmGraph_adj_inr_inl.mp h₁') with ⟨hr₁, s₁, _, hsig₁⟩
      rcases (asmGraph_adj_inr_inr.mp h₂') with ⟨hr₂, hp₂, hadj₂⟩
      subst r₁; subst r₂; subst p₂
      have hp : p = stubPiece s₁ := congrArg Sigma.fst hsig₁
      subst hp
      obtain rfl : u = asmPiecePort C hD_n hβ_bound hβ_den s₁ :=
        eq_of_heq (Sigma.mk.inj_iff.mp hsig₁).2
      have hs_eq : Classical.choose (asmGraph_adj_inr_inl.mp h₁').2 = s₁ :=
        asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den
          ((Classical.choose_spec (asmGraph_adj_inr_inl.mp h₁').2).2.symm.trans hsig₁)
      have hadj₂' : (pc (stubPiece s₁)).graph.Adj
          ((pc (stubPiece s₁)).port ⟨s₁, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s₁⟩) u₂ := by
        simpa [C, colorAssembledCore, asmPiecePort_def] using hadj₂
      have hne := (pc (stubPiece s₁)).edgeCol_port_ne
        ⟨s₁, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s₁⟩ u₂ hadj₂'
      dsimp only [ec] at heq'
      rw [asmEdgeColor_inr_inl, asmEdgeColor_inr_inr hβ hK hD_n hd hdeg hconn hcol hbase
        hβ_bound hβ_den h_orth r (stubPiece s₁) _ u₂ h₂' hadj₂] at heq'
      have hport_eq : asmPiecePort C hD_n hβ_bound hβ_den s₁ =
          (pc (stubPiece s₁)).port ⟨s₁, mem_pieceStubs_stubPiece hD_n hβ_bound hβ_den s₁⟩ := by
        rw [asmPiecePort_def]; rfl
      have h2 := edgeLabeling_get_eq (pc (stubPiece s₁)).edgeCol hport_eq rfl hadj₂ hadj₂'
      have hbase_eq := edgeLabeling_get_eq baseEdgeCol
        (congrArg (fun q : CopyStub G β K M_n D_n ↦ q.1.1.1) hs_eq)
        (congrArg (fun q : CopyStub G β K M_n D_n ↦ q.1.2) hs_eq)
        (isCopyStub_iff.mp (Classical.choose (asmGraph_adj_inr_inl.mp h₁').2).2).1
        (isCopyStub_iff.mp s₁.2).1
      exact hne (h2.symm.trans (heq'.symm.trans hbase_eq))
    rcases w₁ with ⟨r₁, x₁⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases w₂ with ⟨r₂, x₂⟩ | ⟨r₂, p₂, u₂⟩
    · rcases (asmGraph_adj_inr_inl.mp h₁) with ⟨rfl, s₁, rfl, hsig₁⟩
      rcases (asmGraph_adj_inr_inl.mp h₂) with ⟨rfl, s₂, rfl, hsig₂⟩
      have hs_eq := asmPiecePort_sigma_inj C hD_n hβ_bound hβ_den (hsig₁.symm.trans hsig₂)
      subst hs_eq; rfl
    · exact absurd heq (h_inr_inl_inr h₁ h₂)
    · exact absurd heq.symm (h_inr_inl_inr h₂ h₁)
    · rcases (asmGraph_adj_inr_inr.mp h₁) with ⟨hr₁, hp₁, hadj₁⟩
      rcases (asmGraph_adj_inr_inr.mp h₂) with ⟨hr₂, hp₂, hadj₂⟩
      subst r₁; subst p₁; subst r₂; subst p₂
      have heq1 := asmEdgeColor_inr_inr hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth r p u u₁ h₁ hadj₁
      have heq2 := asmEdgeColor_inr_inr hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth r p u u₂ h₂ hadj₂
      have hpc := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp (pc p).edgeCol_proper
      exact congrArg (fun q : C.P_Vert p ↦ (Sum.inr ⟨r, p, q⟩ : AsmVert C))
        (hpc u u₁ u₂ hadj₁ hadj₂ (heq1.symm.trans (heq.trans heq2)))

end ColorAssembly

end Papers.arxiv_2512_17071
