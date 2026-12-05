module

public import Papers.arxiv_2512_17071.ExtensionPieces
public import Papers.arxiv_2512_17071.ExtensionSwap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
# Combinatorial Structure Lifts Across Bridge Gadgets and Grid Cross-Swaps

Lifts all four combinatorial structures from `ExtensionPieces` across bridge-gadget subdivision
(`subdivGraph`) and grid cross-swapping (`swapGraph`) for Kun–Tóth (`arXiv:2512.17071`,
Section 3.3.2 and Section 4):
1. Untouched-edge preservation lemmas `iterEdgeSwapFlow_eq_of_not_mem`,
   `iterEdgeSwapFlow_eq_zero_of_not_adj`, and `iterEdgeSwapColoring_get_of_not_mem`.
2. General rational circulation lift (`swapFlow`, `isFiniteCirculation_swapFlow`,
   `swapFlow_eq_zero_of_not_adj`, `abs_swapFlow_le`, `swapFlow_denom`, `swapFlow_inl_inl`).
3. Balanced orientation lift (`swapBalancedOrient`, `isBalancedOrientation_swapBalancedOrient`,
   `swapBalancedOrient_eq_zero_of_not_adj`, `swapBalancedOrient_inl_inl`).
4. `d`-label Schreier decoration lift (`bridgeSchreierLbl`, `bridgeSchreierSgn`,
   `swapSchreierFlow`, `isFiniteSchreierDecoration_swapSchreierFlow`,
   `isFiniteCirculation_swapSchreierFlow`, `swapSchreierFlow_eq_zero_of_not_adj`,
   `swapSchreierFlow_inl_inl`).
5. Bipartite proper `d`-edge-coloring lift (`swapEdgeColor`, `isProperEdgeColoring_swapEdgeColor`,
   `swapEdgeColor_get_inl_inl`, `swapBicol`, `swapBicol_proper`,
   `isBipartiteGraph_swapGraph_color`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section SwapUntouchedHelpers

/-- Untouched edges retain their original flow value under `iterEdgeSwapFlow`. -/
lemma iterEdgeSwapFlow_eq_of_not_mem {V : Type*} [DecidableEq V] (f : V × V → ℝ)
    (swaps : List (V × V × V × V)) {x y : V} (hx : ∀ sw ∈ swaps, x ∉ swapVerts sw) :
    iterEdgeSwapFlow f swaps (x, y) = f (x, y) := by
  induction swaps generalizing f with
  | nil => rfl
  | cons sw rest ih =>
    rw [iterEdgeSwapFlow_cons, ih _ (fun s hs ↦ hx s (List.mem_cons_of_mem sw hs))]
    have hsw : x ∉ ({sw.1, sw.2.1, sw.2.2.1, sw.2.2.2} : Set V) := hx sw (List.mem_cons_self ..)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hsw
    rw [edgeSwapFlow_def]
    simp [hsw]

/-- Iterated valid 2-edge cross-swaps preserve vanishing on non-edges. -/
lemma iterEdgeSwapFlow_eq_zero_of_not_adj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
    (f : V × V → ℝ) (hf0 : ∀ u v, ¬ H.Adj u v → f (u, v) = 0)
    {x y : V} (hnot : ¬ (iterEdgeSwapGraph H swaps).Adj x y) :
    iterEdgeSwapFlow f swaps (x, y) = 0 := by
  induction swaps generalizing H f with
  | nil => exact hf0 x y hnot
  | cons sw rest ih =>
    have hsw := hlist.1 sw (List.mem_cons_self ..)
    rw [iterEdgeSwapGraph_cons] at hnot
    rw [iterEdgeSwapFlow_cons]
    exact ih (isValidEdgeSwapList_tail hlist) _
      (fun _ _ h ↦ edgeSwapFlow_eq_zero_of_not_adj hsw f hf0 h) hnot

/-- Untouched edges retain their original color under `iterEdgeSwapColoring`. -/
lemma iterEdgeSwapColoring_get_of_not_mem {V α : Type*} {H : SimpleGraph V}
    (col : H.EdgeLabeling α) :
    ∀ {swaps : List (V × V × V × V)} (hlist : IsValidEdgeSwapList H swaps)
      {x y : V}, (∀ sw ∈ swaps, x ∉ swapVerts sw) →
      ∀ (h_swap : (iterEdgeSwapGraph H swaps).Adj x y) (h_orig : H.Adj x y),
        (iterEdgeSwapColoring col hlist).get x y h_swap = col.get x y h_orig
  | [], _, _, _, _, _, _ => rfl
  | sw :: _, hlist, x, y, hx, h_swap, h_orig => by
    have hsw_not := hx sw (List.mem_cons_self ..)
    have h_step : (edgeSwapGraph H sw.1 sw.2.1 sw.2.2.1 sw.2.2.2).Adj x y :=
      (edgeSwapGraph_adj_of_not_mem hsw_not y).mpr h_orig
    refine (iterEdgeSwapColoring_get_of_not_mem
      (edgeSwapColoring (hlist.1 sw (List.mem_cons_self ..)) col)
      (isValidEdgeSwapList_tail hlist)
      (fun s hs ↦ hx s (List.mem_cons_of_mem sw hs)) h_swap h_step).trans ?_
    exact edgeSwapColoring_get_of_not_mem (hlist.1 sw (List.mem_cons_self ..)) col
      hsw_not h_step h_orig

private lemma not_mem_swapVerts_of_mem_swapList {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n deg : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n) (a : AsmVert C)
    {sw : SubdivVert C W × SubdivVert C W × SubdivVert C W × SubdivVert C W}
    (hsw : sw ∈ swapList C W hdeg3 hD) :
    Sum.inl a ∉ swapVerts sw := by
  obtain ⟨b, rs, h, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
  exact swapVerts_gridSwapTuple_not_inl C W hdeg3 hD b rs h a

private lemma asmGraph_inl_inl_surv {V : Type u₁} {ι : Type u₂}
    [Fintype V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n D_n deg : ℕ} (hD : 0 < D_n) [Fintype (CopyStub G β K M_n D_n)]
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (r : ι → Fin (deg ^ 2))
    {x y : BoxVert V ι K M_n D_n} (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (Sum.inl (r, x)) (Sum.inl (r, y)) ∧
      ∀ rs : BridgeIdx G β K M_n D_n deg,
        s(Sum.inl (r, x), Sum.inl (r, y)) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs) := by
  refine ⟨asmGraph_adj_inl_inl.mpr (boxCopyUnionGraph_adj.mpr ⟨rfl, hadj⟩), fun rs heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;>
    [rw [bridgeV_def] at h; rw [bridgeV_def] at h]
  all_goals cases h

private lemma edgeLabeling_get_congr {α γ : Type*} {H : SimpleGraph α} (L : H.EdgeLabeling γ)
    {u₁ v₁ u₂ v₂ : α} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) :
    L.get u₁ v₁ h₁ = L.get u₂ v₂ h₂ := by
  subst hu; subst hv; rfl

end SwapUntouchedHelpers

section FlowSwapLift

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
  (W : StubWalkData G ι)

/-- Lifted `k`-tuple of rational circulations on `swapGraph (flowAssembledCore ...) W`. -/
noncomputable def swapFlow (i : Fin k) :
    SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
      hα_den hβ_bound hβ_den h_orth) W ×
    SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
      hα_den hβ_bound hβ_den h_orth) W → ℝ :=
  @iterEdgeSwapFlow _ (Classical.decEq _)
    (gadSubdivFlow hd
      (asmGraph hβ hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb
        hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth))
      (bridgeU _) (bridgeV _ hD_n hβ_bound hβ_den)
      (asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i))
    (swapList _ W hd hD_n)

private lemma subdivFlow_swap_eq (i : Fin k)
    (sw : SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W ×
      SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W ×
      SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W ×
      SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W)
    (hsw : sw ∈ swapList _ W hd hD_n) :
    let C := flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth
    let f := gadSubdivFlow hd (asmGraph hβ hD_n hβ_bound hβ_den C)
      (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
      (asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth i)
    f (sw.1, sw.2.1) = f (sw.2.2.1, sw.2.2.2) := by
  let C := flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
    hβ_bound hβ_den h_orth
  obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hd hD_n sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', _, _, _, _, hsw_eq⟩ := gridSwapTuple_spec C W hd hD_n b rs hcan
  dsimp only
  rw [hsw_eq, gadSubdivFlow_inr_inr_same, gadSubdivFlow_inr_inr_same]
  rw [gadUnitFlow_layer_layer_ne_zero hd l₁ l₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (Or.inl (by simp)),
    gadUnitFlow_layer_layer_ne_zero hd l₁' l₂' ⟨1, by omega⟩ ⟨1, by omega⟩ (Or.inl (by simp))]
  simp

private lemma swapFlow_spec_all (i : Fin k) :
    let C := flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth
    let H := swapGraph hβ hd hD_n hβ_bound hβ_den C W
    let sf := swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
      hβ_den h_orth W i
    IsFiniteCirculation H sf ∧
      (∀ u v, ¬ H.Adj u v → sf (u, v) = 0) ∧
      (∀ e, |sf e| ≤ (M : ℝ)) ∧
      (∀ e, ∃ z : ℤ, sf e = (z : ℝ) / (D : ℝ)) := by
  let C := flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
    hβ_bound hβ_den h_orth
  have hlist := isValidEdgeSwapList_swapList hβ hd hD_n hβ_bound hβ_den C W
  have hcirc := isFiniteCirculation_gadSubdivFlow hd (asmGraph hβ hD_n hβ_bound hβ_den C)
    (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
    (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
    (bridge_sym2_injective C hD_n hβ_bound hβ_den) (bridgeLen_pos W)
    (isFiniteCirculation_asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
      hβ_bound hβ_den h_orth i)
  have hzero : ∀ u v, ¬ (subdivGraph hβ hD_n hβ_bound hβ_den C W).Adj u v →
      gadSubdivFlow hd (asmGraph hβ hD_n hβ_bound hβ_den C)
        (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
        (asmFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
          h_orth i) (u, v) = 0 :=
    fun _ _ h ↦ gadSubdivFlow_eq_zero_of_not_adj hd _ _ _ (bridgeLen_pos W) _ h
  have hspec := @iterEdgeSwapFlow_spec _ _ (Classical.decEq _) _ _ hlist _ hcirc hzero
    (subdivFlow_swap_eq hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
      hβ_den h_orth W i)
  refine ⟨hspec.1, hspec.2.1, ?_, ?_⟩
  · exact hspec.2.2.1 (Nat.cast_nonneg M) fun u v _ ↦
      abs_gadSubdivFlow_le hd _ _ _ (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
        (Nat.cast_nonneg M)
        (fun a b _ ↦ abs_asmFlow_le hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
          hα_den hβ_bound hβ_den h_orth i (a, b)) u v
  · exact hspec.2.2.2 fun u v _ ↦
      gadSubdivFlow_denom hd _ _ _ (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
        (fun a b _ ↦ asmFlow_denom hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
          hα_den hβ_bound hβ_den h_orth i (a, b)) u v

/-- Each lifted flow `swapFlow ... i` is a finite circulation on `swapGraph`. -/
theorem isFiniteCirculation_swapFlow (i : Fin k) :
    IsFiniteCirculation
      (swapGraph hβ hd hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn
        hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth) W)
      (swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth W i) :=
  (swapFlow_spec_all hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
    hβ_den h_orth W i).1

/-- `swapFlow ... i` vanishes on non-edges of `swapGraph`. -/
theorem swapFlow_eq_zero_of_not_adj (i : Fin k)
    {x y : SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
      hα_den hβ_bound hβ_den h_orth) W}
    (hnot : ¬ (swapGraph hβ hd hD_n hβ_bound hβ_den (flowAssembledCore hβ hK hι hM hD_n hd hdeg
      hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den h_orth) W).Adj x y) :
    swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
      h_orth W i (x, y) = 0 :=
  (swapFlow_spec_all hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
    hβ_den h_orth W i).2.1 x y hnot

/-- Uniform supremum bound `|swapFlow ... i e| ≤ M`. -/
theorem abs_swapFlow_le (i : Fin k)
    (e : SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W ×
      SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W) :
    |swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
      h_orth W i e| ≤ (M : ℝ) :=
  (swapFlow_spec_all hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
    hβ_den h_orth W i).2.2.1 e

/-- Common-denominator integrality `swapFlow ... i e ∈ (1 / D) ℤ`. -/
theorem swapFlow_denom (i : Fin k)
    (e : SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W ×
      SubdivVert (flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound
        hα_den hβ_bound hβ_den h_orth) W) :
    ∃ z : ℤ, swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
      hβ_den h_orth W i e = (z : ℝ) / (D : ℝ) :=
  (swapFlow_spec_all hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
    hβ_den h_orth W i).2.2.2 e

/-- On every internal box-copy edge, `swapFlow ... i` agrees with the base flow `α i`. -/
theorem swapFlow_inl_inl (i : Fin k) (r : ι → Fin (d ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    swapFlow hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound hβ_den
        h_orth W i (Sum.inl (Sum.inl (r, x)), Sum.inl (Sum.inl (r, y))) =
      α i (x.1, y.1) := by
  let C := flowAssembledCore hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den
    hβ_bound hβ_den h_orth
  dsimp only [swapFlow]
  rw [@iterEdgeSwapFlow_eq_of_not_mem _ (Classical.decEq _) _ _ _ _
    (fun sw hsw ↦ not_mem_swapVerts_of_mem_swapList C W hd hD_n (Sum.inl (r, x)) hsw)]
  rw [gadSubdivFlow_inl_inl hd _ _ _ (bridgeLen W) _
    (asmGraph_inl_inl_surv hβ hD_n hβ_bound hβ_den C r hadj)]
  exact asmFlow_inl_inl hβ hK hι hM hD_n hd hdeg hconn hnb hD hα_circ hα_bound hα_den hβ_bound
    hβ_den h_orth i r hadj

end FlowSwapLift

section BalancedSwapLift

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
  (W : StubWalkData G ι)

/-- Lifted balanced orientation on `swapGraph (balancedAssembledCore ...) W`. -/
noncomputable def swapBalancedOrient :
    SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
      hβ_den h_orth) W ×
    SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
      hβ_den h_orth) W → ℝ :=
  @iterEdgeSwapFlow _ (Classical.decEq _)
    (gadSubdivBalancedOrient (d := d)
      (asmGraph hβ hD_n hβ_bound hβ_den (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb
        hα_circ hα_mem hβ_bound hβ_den h_orth))
      (bridgeU _) (bridgeV _ hD_n hβ_bound hβ_den)
      (asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth))
    (swapList _ W (by omega) hD_n)

private lemma isBalancedOrientation_subdivBalancedOrient :
    let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
      h_orth
    (subdivGraph hβ hD_n hβ_bound hβ_den C W).IsBalancedOrientation
      (gadSubdivBalancedOrient (d := d) (asmGraph hβ hD_n hβ_bound hβ_den C)
        (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
        (asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth))
          := by
  classical
  let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
    h_orth
  have hasm := isBalancedOrientation_asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ
    hα_mem hβ_bound hβ_den h_orth
  have hasm' := (SimpleGraph.isBalancedOrientation_iff_locallyFinite _ _).mp hasm
  rw [SimpleGraph.isBalancedOrientation_iff_locallyFinite]
  refine ⟨fun x y ↦ gadSubdivBalancedOrient_antisymm _ _ _ _ (fun u v _ ↦ hasm'.1 u v) x y,
    fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · exact gadSubdivBalancedOrient_mem_pm_one _ _ _
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C) (bridgeLen_pos W)
      (fun u v huv ↦ by simpa using hasm'.2.1 u v huv) hxy
  · rw [← finiteVertexSum_eq_sum_neighborFinset]
    rcases x with a | ⟨rs, z⟩
    · rw [gadSubdivBalancedOrient_inl_sum _ _ _ (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
        (bridge_sym2_injective C hD_n hβ_bound hβ_den) (bridgeLen_pos W) _
        (fun u v _ ↦ hasm'.1 u v) a,
        finiteVertexSum_eq_sum_neighborFinset, hasm'.2.2 a]
    · exact gadSubdivBalancedOrient_inr_sum hd _ _ _
        (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C) (bridgeLen_pos W) _ rs z

private lemma subdivBalancedOrient_swap_eq
    (sw : SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
        hβ_den h_orth) W ×
      SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
        hβ_den h_orth) W ×
      SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
        hβ_den h_orth) W ×
      SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
        hβ_den h_orth) W)
    (hsw : sw ∈ swapList _ W (by omega) hD_n) :
    let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
      h_orth
    let o := gadSubdivBalancedOrient (d := d) (asmGraph hβ hD_n hβ_bound hβ_den C)
      (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
      (asmBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)
    o (sw.1, sw.2.1) = o (sw.2.2.1, sw.2.2.2) := by
  let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
    h_orth
  obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W (by omega) hD_n sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', he₁, hl₂, he₁', hl₂', hsw_eq⟩ :=
    gridSwapTuple_spec C W (by omega) hD_n b rs hcan
  have hsame := stepUpBridge_same_edge (by omega : 1 ≤ 2 * d) hD_n b rs hcan
  dsimp only
  rw [hsw_eq, gadSubdivBalancedOrient_inr_inr_same, gadSubdivBalancedOrient_inr_inr_same]
  rw [gadBalancedOrient_layer_layer, gadBalancedOrient_layer_layer]
  simp only [hl₂, hl₂', he₁, he₁', ↓reduceIte, iff_self]
  rw [asmBalancedOrient_bridge, asmBalancedOrient_bridge, hsame.1, hsame.2]

/-- `swapBalancedOrient` is a balanced orientation on `swapGraph (balancedAssembledCore ...) W`. -/
theorem isBalancedOrientation_swapBalancedOrient :
    (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
      (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)
      W).IsBalancedOrientation
      (swapBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth W) :=
  @isBalancedOrientation_iterEdgeSwapFlow _ (Classical.decEq _) _ _
    (isValidEdgeSwapList_swapList hβ (by omega) hD_n hβ_bound hβ_den _ W) _
    (isBalancedOrientation_subdivBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hβ_bound hβ_den h_orth W)
    (subdivBalancedOrient_swap_eq hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
      h_orth W)

/-- `swapBalancedOrient` vanishes on non-edges of `swapGraph`. -/
theorem swapBalancedOrient_eq_zero_of_not_adj
    {x y : SubdivVert (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound
      hβ_den h_orth) W}
    (hnot : ¬ (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
      (balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth)
      W).Adj x y) :
    swapBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth W
      (x, y) = 0 :=
  @iterEdgeSwapFlow_eq_zero_of_not_adj _ (Classical.decEq _) _ _
    (isValidEdgeSwapList_swapList hβ (by omega) hD_n hβ_bound hβ_den _ W) _
    (fun _ _ h ↦ gadSubdivBalancedOrient_eq_zero_of_not_adj _ _ _ (bridgeLen_pos W) _ h)
    x y hnot

/-- On every internal box-copy edge, `swapBalancedOrient` agrees with the base orientation `α`. -/
theorem swapBalancedOrient_inl_inl (r : ι → Fin ((2 * d) ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    swapBalancedOrient hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den h_orth W
        (Sum.inl (Sum.inl (r, x)), Sum.inl (Sum.inl (r, y))) =
      α (x.1, y.1) := by
  let C := balancedAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
    h_orth
  dsimp only [swapBalancedOrient]
  rw [@iterEdgeSwapFlow_eq_of_not_mem _ (Classical.decEq _) _ _ _ _
    (fun sw hsw ↦ not_mem_swapVerts_of_mem_swapList C W (by omega) hD_n (Sum.inl (r, x)) hsw)]
  rw [gadSubdivBalancedOrient_inl_inl d _ _ _ (bridgeLen W) _
    (asmGraph_inl_inl_surv hβ hD_n hβ_bound hβ_den C r hadj)]
  exact asmBalancedOrient_inl_inl hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hβ_bound hβ_den
    h_orth r hadj

end BalancedSwapLift

section SchreierSwapLift

/-- Unique active Schreier label on boundary bridge `rs`. -/
noncomputable def bridgeSchreierLbl {V : Type u₁} {ι : Type u₂} {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n d : ℕ} {α : Fin d → V × V → ℝ}
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (rs : BridgeIdx G β K M_n D_n (2 * d)) : Fin d :=
  Classical.choose (hα_disj rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1)

/-- Sign (`±1`) of the active Schreier label along boundary bridge `rs`. -/
noncomputable def bridgeSchreierSgn {V : Type u₁} {ι : Type u₂} {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n d : ℕ} {α : Fin d → V × V → ℝ}
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (rs : BridgeIdx G β K M_n D_n (2 * d)) : ℝ :=
  α (bridgeSchreierLbl hα_disj rs) (rs.2.1.1.1, rs.2.1.2)

private lemma bridgeSchreierSgn_pm {V : Type u₁} {ι : Type u₂} {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n d : ℕ} {α : Fin d → V × V → ℝ}
    (hα_mem : ∀ c u v, G.Adj u v → α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (rs : BridgeIdx G β K M_n D_n (2 * d)) :
    bridgeSchreierSgn hα_disj rs = 1 ∨ bridgeSchreierSgn hα_disj rs = -1 := by
  have hne : bridgeSchreierSgn hα_disj rs ≠ 0 :=
    (Classical.choose_spec (hα_disj rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1)).1
  have hm := hα_mem (bridgeSchreierLbl hα_disj rs) rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h | h
  exacts [Or.inr h, absurd h hne, Or.inl h]

private lemma bridgeSchreier_edge_eq {V : Type u₁} {ι : Type u₂} {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n d : ℕ} {α : Fin d → V × V → ℝ}
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (rs : BridgeIdx G β K M_n D_n (2 * d)) (c : Fin d) :
    α c (rs.2.1.1.1, rs.2.1.2) =
      if c = bridgeSchreierLbl hα_disj rs then bridgeSchreierSgn hα_disj rs else 0 := by
  by_cases hc : c = bridgeSchreierLbl hα_disj rs
  · subst hc; simp [bridgeSchreierSgn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    by_contra hne
    exact hc ((Classical.choose_spec
      (hα_disj rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1)).2 c hne)

private lemma bridgeSchreierLbl_stepUpBridge {V : Type u₁} {ι : Type u₂} [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n d : ℕ}
    (hdeg1 : 1 ≤ 2 * d) (hD_n : 0 < D_n) {α : Fin d → V × V → ℝ}
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (b : ι) (rs : BridgeIdx G β K M_n D_n (2 * d)) (hcan : CanStepUp hdeg1 hD_n b rs) :
    bridgeSchreierLbl hα_disj (stepUpBridge hdeg1 hD_n b rs hcan) =
      bridgeSchreierLbl hα_disj rs := by
  have hsame := stepUpBridge_same_edge hdeg1 hD_n b rs hcan
  have h0 : α (bridgeSchreierLbl hα_disj (stepUpBridge hdeg1 hD_n b rs hcan))
      ((stepUpBridge hdeg1 hD_n b rs hcan).2.1.1.1, (stepUpBridge hdeg1 hD_n b rs hcan).2.1.2) ≠
        0 :=
    (Classical.choose_spec (hα_disj (stepUpBridge hdeg1 hD_n b rs hcan).2.1.1.1
      (stepUpBridge hdeg1 hD_n b rs hcan).2.1.2
      (isCopyStub_iff.mp (stepUpBridge hdeg1 hD_n b rs hcan).2.2).1)).1
  have hne : α (bridgeSchreierLbl hα_disj (stepUpBridge hdeg1 hD_n b rs hcan))
      (rs.2.1.1.1, rs.2.1.2) ≠ 0 := by
    rwa [hsame.1, hsame.2] at h0
  exact (Classical.choose_spec
    (hα_disj rs.2.1.1.1 rs.2.1.2 (isCopyStub_iff.mp rs.2.2).1)).2 _ hne

private lemma bridgeSchreierSgn_stepUpBridge {V : Type u₁} {ι : Type u₂} [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n d : ℕ}
    (hdeg1 : 1 ≤ 2 * d) (hD_n : 0 < D_n) {α : Fin d → V × V → ℝ}
    (hα_disj : ∀ u v, G.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (b : ι) (rs : BridgeIdx G β K M_n D_n (2 * d)) (hcan : CanStepUp hdeg1 hD_n b rs) :
    bridgeSchreierSgn hα_disj (stepUpBridge hdeg1 hD_n b rs hcan) =
      bridgeSchreierSgn hα_disj rs := by
  have hsame := stepUpBridge_same_edge hdeg1 hD_n b rs hcan
  dsimp only [bridgeSchreierSgn]
  rw [bridgeSchreierLbl_stepUpBridge hdeg1 hD_n hα_disj b rs hcan, hsame.1, hsame.2]

private lemma gadSchreierFlow_layer_layer_even_eq_heq {d m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (c₀ c : Fin d) {l₁ l₂ : Fin (2 * m₁)} {l₁' l₂' : Fin (2 * m₂)}
    (he : Even l₁.1) (hl : l₂.1 = l₁.1 + 1) (he' : Even l₁'.1) (hl' : l₂'.1 = l₁'.1 + 1)
    (j₁ j₂ : Fin (2 * d - 1)) :
    gadSchreierFlow d m₁ c₀ c (gadLayer l₁ j₁) (gadLayer l₂ j₂) =
      gadSchreierFlow d m₂ c₀ c (gadLayer l₁' j₁) (gadLayer l₂' j₂) := by
  subst hm
  exact gadSchreierFlow_layer_layer_even_eq c₀ c he hl he' hl' j₁ j₂

private lemma gadSubdivSchreierFlow_inr_left_inl {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [Finite R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (hsgn : ∀ r c', α c' (eU r, eV r) = if c' = lbl r then sgn r else 0) (r : R) :
    gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩,
        Sum.inl (eU r)) =
      -(if c = lbl r then sgn r else 0) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite R
  have hsum := gadSubdivSchreierFlow_inr_sum hd H eU eV hadj hm lbl sgn α c hsgn r
    (gadLeft (2 * d) (m r))
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_sigma] at hsum
  have hinl : (∑ a : V,
      if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩) (Sum.inl a) then
        gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩, Sum.inl a)
      else 0) =
      gadSubdivSchreierFlow H eU eV lbl sgn α c
        (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩, Sum.inl (eU r)) := by
    rw [Finset.sum_eq_single (eU r)]
    · rw [ite_eq_left (by simp)]
    · intro a _ ha
      exact ite_eq_right (by simp [ha, gadLeft_ne_gadRight])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinr : (∑ r' : R, ∑ z' : GadVert (2 * d) (m r'),
      if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩) (Sum.inr ⟨r', z'⟩)
      then gadSubdivSchreierFlow H eU eV lbl sgn α c
        (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩, Sum.inr ⟨r', z'⟩)
      else 0) = if c = lbl r then sgn r else 0 := by
    rw [Finset.sum_eq_single r]
    · have hterm : ∀ z' : GadVert (2 * d) (m r),
          (if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩)
              (Sum.inr ⟨r, z'⟩) then
            gadSubdivSchreierFlow H eU eV lbl sgn α c
              (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩, Sum.inr ⟨r, z'⟩)
          else 0) = sgn r * gadSchreierFlow d (m r) (lbl r) c (gadLeft (2 * d) (m r)) z' := by
        intro z'
        by_cases hz : (gadGraph (2 * d) (m r) (hm r)).Adj (gadLeft (2 * d) (m r)) z'
        · rw [ite_eq_left ((gadSubdivGraph_adj_inr_inr_same hm r _ _).mpr hz),
            gadSubdivSchreierFlow_inr_inr_same]
        · rw [ite_eq_right (by simpa using hz),
            gadSchreierFlow_eq_zero_of_not_adj (hm r) (lbl r) c hz, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, gadSchreierFlow_left_sum (hm r) (lbl r) c]
      split_ifs <;> ring
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun z' _ ↦
        ite_eq_right (by simp [gadSubdivGraph_adj_inr_inr, hr'.symm])
    · intro h; exact absurd (Finset.mem_univ r) h
  have hsum' : gadSubdivSchreierFlow H eU eV lbl sgn α c
      (Sum.inr ⟨r, gadLeft (2 * d) (m r)⟩, Sum.inl (eU r)) +
      (if c = lbl r then sgn r else 0) = 0 := by
    have heq := congrArg₂ (· + ·) hinl hinr
    exact heq.symm.trans (by convert hsum)
  linarith

private lemma gadSubdivSchreierFlow_inr_right_inl {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [Finite R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (hsgn : ∀ r c', α c' (eU r, eV r) = if c' = lbl r then sgn r else 0) (r : R) :
    gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩,
        Sum.inl (eV r)) =
      if c = lbl r then sgn r else 0 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite R
  have hsum := gadSubdivSchreierFlow_inr_sum hd H eU eV hadj hm lbl sgn α c hsgn r
    (gadRight (2 * d) (m r))
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_sigma] at hsum
  have hinl : (∑ a : V,
      if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩) (Sum.inl a) then
        gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩, Sum.inl a)
      else 0) =
      gadSubdivSchreierFlow H eU eV lbl sgn α c
        (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩, Sum.inl (eV r)) := by
    rw [Finset.sum_eq_single (eV r)]
    · rw [ite_eq_left (by simp)]
    · intro a _ ha
      exact ite_eq_right (by simp [ha, gadRight_ne_gadLeft])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinr : (∑ r' : R, ∑ z' : GadVert (2 * d) (m r'),
      if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩) (Sum.inr ⟨r', z'⟩)
      then gadSubdivSchreierFlow H eU eV lbl sgn α c
        (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩, Sum.inr ⟨r', z'⟩)
      else 0) = -(if c = lbl r then sgn r else 0) := by
    rw [Finset.sum_eq_single r]
    · have hterm : ∀ z' : GadVert (2 * d) (m r),
          (if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩)
              (Sum.inr ⟨r, z'⟩) then
            gadSubdivSchreierFlow H eU eV lbl sgn α c
              (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩, Sum.inr ⟨r, z'⟩)
          else 0) = sgn r * gadSchreierFlow d (m r) (lbl r) c (gadRight (2 * d) (m r)) z' := by
        intro z'
        by_cases hz : (gadGraph (2 * d) (m r) (hm r)).Adj (gadRight (2 * d) (m r)) z'
        · rw [ite_eq_left ((gadSubdivGraph_adj_inr_inr_same hm r _ _).mpr hz),
            gadSubdivSchreierFlow_inr_inr_same]
        · rw [ite_eq_right (by simpa using hz),
            gadSchreierFlow_eq_zero_of_not_adj (hm r) (lbl r) c hz, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, gadSchreierFlow_right_sum (hm r) (lbl r) c]
      split_ifs <;> ring
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun z' _ ↦
        ite_eq_right (by simp [gadSubdivGraph_adj_inr_inr, hr'.symm])
    · intro h; exact absurd (Finset.mem_univ r) h
  have hsum' : gadSubdivSchreierFlow H eU eV lbl sgn α c
      (Sum.inr ⟨r, gadRight (2 * d) (m r)⟩, Sum.inl (eV r)) +
      (-(if c = lbl r then sgn r else 0)) = 0 := by
    have heq := congrArg₂ (· + ·) hinl hinr
    exact heq.symm.trans (by convert hsum)
  linarith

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
  (W : StubWalkData G ι)

/-- Lifted `d`-label Schreier flow on `swapGraph (schreierAssembledCore ...) W`. -/
noncomputable def swapSchreierFlow (c : Fin d) :
    SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth) W ×
    SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth) W → ℝ :=
  @iterEdgeSwapFlow _ (Classical.decEq _)
    (gadSubdivSchreierFlow
      (asmGraph hβ hD_n hβ_bound hβ_den (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb
        hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth))
      (bridgeU _) (bridgeV _ hD_n hβ_bound hβ_den)
      (bridgeSchreierLbl hα_disj) (bridgeSchreierSgn hα_disj)
      (asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
        h_orth) c)
    (swapList _ W (by omega) hD_n)

private lemma asmSchreierFlow_bridge_eq (rs : BridgeIdx G β K M_n D_n (2 * d)) (c : Fin d) :
    let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth
    asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth c
        (bridgeU C rs, bridgeV C hD_n hβ_bound hβ_den rs) =
      if c = bridgeSchreierLbl hα_disj rs then bridgeSchreierSgn hα_disj rs else 0 := by
  dsimp only
  rw [asmSchreierFlow_bridge]
  exact bridgeSchreier_edge_eq hα_disj rs c

private lemma isFiniteCirculation_subdivSchreierFlow (c : Fin d) :
    let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth
    IsFiniteCirculation (subdivGraph hβ hD_n hβ_bound hβ_den C W)
      (gadSubdivSchreierFlow (asmGraph hβ hD_n hβ_bound hβ_den C)
        (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
        (bridgeSchreierLbl hα_disj) (bridgeSchreierSgn hα_disj)
        (asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
          h_orth) c) := by
  let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  have hcirc := isFiniteCirculation_asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ
    hα_mem hα_disj hβ_bound hβ_den h_orth c
  have hanti := (isFiniteCirculation_iff.mp hcirc).1
  refine isFiniteCirculation_iff.mpr
    ⟨fun x y _ ↦ gadSubdivSchreierFlow_antisymm _ _ _ _ _ _ c hanti x y, fun x ↦ ?_⟩
  rcases x with a | ⟨rs, z⟩
  · rw [gadSubdivSchreierFlow_inl_sum _ _ _ (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
      (bridge_sym2_injective C hD_n hβ_bound hβ_den) (bridgeLen_pos W) _ _ _ c hanti a,
      (isFiniteCirculation_iff.mp hcirc).2 a]
  · exact gadSubdivSchreierFlow_inr_sum hd _ _ _ (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
      (bridgeLen_pos W) _ _ _ c
      (asmSchreierFlow_bridge_eq hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth) rs z

private lemma subdivSchreierFlow_swap_eq
    (sw : SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth) W ×
      SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth) W ×
      SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth) W ×
      SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth) W)
    (hsw : sw ∈ swapList _ W (by omega) hD_n) (c : Fin d) :
    let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth
    let f := gadSubdivSchreierFlow (asmGraph hβ hD_n hβ_bound hβ_den C)
      (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
      (bridgeSchreierLbl hα_disj) (bridgeSchreierSgn hα_disj)
      (asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
        h_orth) c
    f (sw.1, sw.2.1) = f (sw.2.2.1, sw.2.2.2) := by
  let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W (by omega) hD_n sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', he₁, hl₂, he₁', hl₂', hsw_eq⟩ :=
    gridSwapTuple_spec C W (by omega) hD_n b rs hcan
  have hm_eq := stepUpBridge_len_eq (by omega : 1 ≤ 2 * d) hD_n W b rs hcan
  dsimp only
  rw [hsw_eq, gadSubdivSchreierFlow_inr_inr_same, gadSubdivSchreierFlow_inr_inr_same]
  rw [bridgeSchreierLbl_stepUpBridge (by omega) hD_n hα_disj b rs hcan,
    bridgeSchreierSgn_stepUpBridge (by omega) hD_n hα_disj b rs hcan]
  congr 1
  exact gadSchreierFlow_layer_layer_even_eq_heq hm_eq.symm _ c he₁ hl₂ he₁' hl₂' _ _

private lemma isFiniteSchreierDecoration_subdivSchreierFlow
    (hα_pos : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = 1)
    (hα_neg : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = -1) :
    let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth
    IsFiniteSchreierDecoration (subdivGraph hβ hD_n hβ_bound hβ_den C W) d
      (gadSubdivSchreierFlow (asmGraph hβ hD_n hβ_bound hβ_den C)
        (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
        (bridgeSchreierLbl hα_disj) (bridgeSchreierSgn hα_disj)
        (asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
          h_orth)) := by
  let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  let H := asmGraph hβ hD_n hβ_bound hβ_den C
  let fl := asmSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
    h_orth
  let sf := gadSubdivSchreierFlow H (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
    (m := bridgeLen W) (bridgeSchreierLbl hα_disj) (bridgeSchreierSgn hα_disj) fl
  have hanti : ∀ c u v, H.Adj u v → fl c (v, u) = -fl c (u, v) :=
    fun c u v _ ↦ asmSchreierFlow_antisymm hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth c u v
  have hbr := asmSchreierFlow_bridge_eq hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  have hpm : ∀ rs : BridgeIdx G β K M_n D_n (2 * d),
      bridgeSchreierSgn hα_disj rs = 1 ∨ bridgeSchreierSgn hα_disj rs = -1 :=
    bridgeSchreierSgn_pm hα_mem hα_disj
  have hlink_L : ∀ c rs, sf c (Sum.inr ⟨rs, gadLeft (2 * d) (bridgeLen W rs)⟩,
      Sum.inl (bridgeU C rs)) = -(if c = bridgeSchreierLbl hα_disj rs then
        bridgeSchreierSgn hα_disj rs else 0) := fun c rs ↦
    gadSubdivSchreierFlow_inr_left_inl hd H (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C) (bridgeLen_pos W) _ _ fl c hbr rs
  have hlink_R : ∀ c rs, sf c (Sum.inr ⟨rs, gadRight (2 * d) (bridgeLen W rs)⟩,
      Sum.inl (bridgeV C hD_n hβ_bound hβ_den rs)) =
      if c = bridgeSchreierLbl hα_disj rs then bridgeSchreierSgn hα_disj rs else 0 := fun c rs ↦
    gadSubdivSchreierFlow_inr_right_inl hd H (bridgeU C) (bridgeV C hD_n hβ_bound hβ_den)
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C) (bridgeLen_pos W) _ _ fl c hbr rs
  have huniq_H : ∀ (c : Fin d) (a : AsmVert C) (v : ℝ), v = 1 ∨ v = -1 →
      ∃! b : AsmVert C, H.Adj a b ∧ fl c (a, b) = v := by
    rintro c a v (rfl | rfl)
    · exact asmSchreierFlow_unique_pos hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth hα_pos c a
    · exact asmSchreierFlow_unique_neg hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
        hβ_bound hβ_den h_orth hα_neg c a
  have hsf_anti : ∀ c x y, sf c (y, x) = -sf c (x, y) :=
    fun c x y ↦ gadSubdivSchreierFlow_antisymm H _ _ _ _ fl c (hanti c) x y
  change IsFiniteSchreierDecoration (subdivGraph hβ hD_n hβ_bound hβ_den C W) d sf
  refine ⟨hsf_anti,
    fun c x y hnot ↦ gadSubdivSchreierFlow_eq_zero_of_not_adj H _ _ (bridgeLen_pos W) _ _ fl c hnot,
    fun c x y ↦ ?_, fun x y hxy ↦ ?_,
    fun c x ↦ gadSubdivSchreierFlow_unique_val hd H _ _
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
      (bridge_sym2_injective C hD_n hβ_bound hβ_den) (bridgeLen_pos W) _ _ fl hanti hpm hbr
      huniq_H c x 1 (Or.inl rfl),
    fun c x ↦ gadSubdivSchreierFlow_unique_val hd H _ _
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
      (bridge_sym2_injective C hD_n hβ_bound hβ_den) (bridgeLen_pos W) _ _ fl hanti hpm hbr
      huniq_H c x (-1) (Or.inr rfl)⟩
  · by_cases hxy : (subdivGraph hβ hD_n hβ_bound hβ_den C W).Adj x y
    · rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
      · rw [gadSubdivGraph_adj_inl_inl] at hxy
        dsimp only [sf]
        rw [gadSubdivSchreierFlow_inl_inl _ _ _ (bridgeLen W) _ _ _ c hxy]
        exact asmSchreierFlow_mem hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
          hβ_den h_orth c a b
      · rcases (gadSubdivGraph_adj_inl_inr (bridgeLen_pos W) a r₂ z₂).mp hxy with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hsf_anti c, hlink_L c r₂, neg_neg]
          rcases hpm r₂ with h | h <;> split_ifs <;> simp [h]
        · rw [hsf_anti c, hlink_R c r₂]
          rcases hpm r₂ with h | h <;> split_ifs <;> simp [h]
      · rcases (gadSubdivGraph_adj_inr_inl (bridgeLen_pos W) r₁ z₁ b).mp hxy with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hlink_L c r₁]; rcases hpm r₁ with h | h <;> split_ifs <;> simp [h]
        · rw [hlink_R c r₁]; rcases hpm r₁ with h | h <;> split_ifs <;> simp [h]
      · rcases (gadSubdivGraph_adj_inr_inr (bridgeLen_pos W) r₁ r₂ z₁ z₂).mp hxy with ⟨rfl, _⟩
        dsimp only [sf]; rw [gadSubdivSchreierFlow_inr_inr_same]
        have h2 := gadSchreierFlow_mem_neg_one_zero_one d (bridgeLen W r₁)
          (bridgeSchreierLbl hα_disj r₁) c z₁ z₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 ⊢
        rcases hpm r₁ with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
    · dsimp only [sf]
      rw [gadSubdivSchreierFlow_eq_zero_of_not_adj H _ _ (bridgeLen_pos W) _ _ fl c hxy]
      simp
  · rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
    · rw [gadSubdivGraph_adj_inl_inl] at hxy
      have hval : ∀ c, sf c (Sum.inl a, Sum.inl b) = fl c (a, b) := fun c ↦
        gadSubdivSchreierFlow_inl_inl _ _ _ (bridgeLen W) _ _ _ c hxy
      simp_rw [hval]
      exact asmSchreierFlow_disj hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth hxy.1
    · have hsne : bridgeSchreierSgn hα_disj r₂ ≠ 0 := by
        rcases hpm r₂ with h | h <;> rw [h] <;> norm_num
      rcases (gadSubdivGraph_adj_inl_inr (bridgeLen_pos W) a r₂ z₂).mp hxy with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨bridgeSchreierLbl hα_disj r₂, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
        · dsimp only; rw [hsf_anti, hlink_L _ r₂, neg_neg, ite_eq_left rfl]; exact hsne
        · rw [hsf_anti, hlink_L c r₂, neg_neg, ite_eq_right hne]
      · refine ⟨bridgeSchreierLbl hα_disj r₂, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
        · dsimp only; rw [hsf_anti, hlink_R _ r₂, ite_eq_left rfl]; exact neg_ne_zero.mpr hsne
        · rw [hsf_anti, hlink_R c r₂, ite_eq_right hne, neg_zero]
    · have hsne : bridgeSchreierSgn hα_disj r₁ ≠ 0 := by
        rcases hpm r₁ with h | h <;> rw [h] <;> norm_num
      rcases (gadSubdivGraph_adj_inr_inl (bridgeLen_pos W) r₁ z₁ b).mp hxy with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨bridgeSchreierLbl hα_disj r₁, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
        · dsimp only; rw [hlink_L _ r₁, ite_eq_left rfl]; exact neg_ne_zero.mpr hsne
        · rw [hlink_L c r₁, ite_eq_right hne, neg_zero]
      · refine ⟨bridgeSchreierLbl hα_disj r₁, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
        · dsimp only; rw [hlink_R _ r₁, ite_eq_left rfl]; exact hsne
        · rw [hlink_R c r₁, ite_eq_right hne]
    · rcases (gadSubdivGraph_adj_inr_inr (bridgeLen_pos W) r₁ r₂ z₁ z₂).mp hxy with ⟨rfl, hz⟩
      dsimp only at hz
      have hsne : bridgeSchreierSgn hα_disj r₁ ≠ 0 := by
        rcases hpm r₁ with h | h <;> rw [h] <;> norm_num
      have hval : ∀ c, sf c (Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₁, z₂⟩) ≠ 0 ↔
          gadSchreierFlow d (bridgeLen W r₁) (bridgeSchreierLbl hα_disj r₁) c z₁ z₂ ≠ 0 := by
        intro c; dsimp only [sf]; rw [gadSubdivSchreierFlow_inr_inr_same, mul_ne_zero_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsne, h⟩⟩
      simp_rw [hval]
      exact gadSchreierFlow_existsUnique_ne_zero (bridgeLen_pos W r₁) _ hz

/-- `swapSchreierFlow` is a `d`-label finite Schreier decoration on
`swapGraph (schreierAssembledCore ...) W`. -/
theorem isFiniteSchreierDecoration_swapSchreierFlow
    (hα_pos : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = 1)
    (hα_neg : ∀ c u, ∃! v, G.Adj u v ∧ α c (u, v) = -1) :
    IsFiniteSchreierDecoration
      (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
        (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
          hβ_den h_orth) W)
      d
      (swapSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
        h_orth W) :=
  @isFiniteSchreierDecoration_iterEdgeSwapFlow _ (Classical.decEq _) _ _
    (isValidEdgeSwapList_swapList hβ (by omega) hD_n hβ_bound hβ_den _ W) d _
    (isFiniteSchreierDecoration_subdivSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem
      hα_disj hβ_bound hβ_den h_orth W hα_pos hα_neg)
    (subdivSchreierFlow_swap_eq hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
      hβ_den h_orth W)

/-- Each label component `swapSchreierFlow ... c` is a finite circulation on `swapGraph`. -/
theorem isFiniteCirculation_swapSchreierFlow (c : Fin d) :
    IsFiniteCirculation
      (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
        (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
          hβ_den h_orth) W)
      (swapSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den
        h_orth W c) :=
  (@iterEdgeSwapFlow_spec _ _ (Classical.decEq _) _ _
    (isValidEdgeSwapList_swapList hβ (by omega) hD_n hβ_bound hβ_den _ W) _
    (isFiniteCirculation_subdivSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth W c)
    (fun _ _ h ↦ gadSubdivSchreierFlow_eq_zero_of_not_adj _ _ _ (bridgeLen_pos W) _ _ _ c h)
    (fun sw hsw ↦ subdivSchreierFlow_swap_eq hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth W sw hsw c)).1

/-- `swapSchreierFlow ... c` vanishes on non-edges of `swapGraph`. -/
theorem swapSchreierFlow_eq_zero_of_not_adj (c : Fin d)
    {x y : SubdivVert (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
      hβ_bound hβ_den h_orth) W}
    (hnot : ¬ (swapGraph hβ (by omega : 3 ≤ 2 * d) hD_n hβ_bound hβ_den
      (schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
        hβ_den h_orth) W).Adj x y) :
    swapSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth
      W c (x, y) = 0 :=
  @iterEdgeSwapFlow_eq_zero_of_not_adj _ (Classical.decEq _) _ _
    (isValidEdgeSwapList_swapList hβ (by omega) hD_n hβ_bound hβ_den _ W) _
    (fun _ _ h ↦ gadSubdivSchreierFlow_eq_zero_of_not_adj _ _ _ (bridgeLen_pos W) _ _ _ c h)
    x y hnot

/-- On every internal box-copy edge, `swapSchreierFlow ... c` agrees with `α c`. -/
theorem swapSchreierFlow_inl_inl (c : Fin d) (r : ι → Fin ((2 * d) ^ 2))
    {x y : BoxVert V ι K M_n D_n} (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    swapSchreierFlow hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound hβ_den h_orth
        W c (Sum.inl (Sum.inl (r, x)), Sum.inl (Sum.inl (r, y))) =
      α c (x.1, y.1) := by
  let C := schreierAssembledCore hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj
    hβ_bound hβ_den h_orth
  dsimp only [swapSchreierFlow]
  rw [@iterEdgeSwapFlow_eq_of_not_mem _ (Classical.decEq _) _ _ _ _
    (fun sw hsw ↦ not_mem_swapVerts_of_mem_swapList C W (by omega) hD_n (Sum.inl (r, x)) hsw)]
  rw [gadSubdivSchreierFlow_inl_inl _ _ _ (bridgeLen W) _ _ _ c
    (asmGraph_inl_inl_surv hβ hD_n hβ_bound hβ_den C r hadj)]
  exact asmSchreierFlow_inl_inl hβ hK hD_n hd hdeg hconn hnb hα_circ hα_mem hα_disj hβ_bound
    hβ_den h_orth c r hadj

end SchreierSwapLift

section ColorSwapLift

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
  (W : StubWalkData G ι)

/-- Proper `d`-edge coloring on `swapGraph (colorAssembledCore ...) W`. -/
noncomputable def swapEdgeColor :
    (swapGraph hβ hd hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol
      hbase hβ_bound hβ_den h_orth) W).EdgeLabeling (Fin d) :=
  iterEdgeSwapColoring
    (gadSubdivEdgeColor
      (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
        hcol hbase hβ_bound hβ_den h_orth))
      (bridgeLen_pos W)
      (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth))
    (isValidEdgeSwapList_swapList hβ hd hD_n hβ_bound hβ_den _ W)

private lemma subdivEdgeColor_swap_eq
    (sw : SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth) W ×
      SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth) W ×
      SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth) W ×
      SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth) W)
    (hsw : sw ∈ swapList _ W hd hD_n) :
    let C := colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
    let hlist := isValidEdgeSwapList_swapList hβ hd hD_n hβ_bound hβ_den C W
    let ec := gadSubdivEdgeColor (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
      (bridgeLen_pos W) (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth)
    ec.get sw.1 sw.2.1 (hlist.1 sw hsw).adj_ab =
      ec.get sw.2.2.1 sw.2.2.2 (hlist.1 sw hsw).adj_a'b' := by
  let C := colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  let hlist := isValidEdgeSwapList_swapList hβ hd hD_n hβ_bound hβ_den C W
  let ec := gadSubdivEdgeColor (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C)
    (bridgeLen_pos W) (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth)
  obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hd hD_n sw).mp hsw
  obtain ⟨l₁, l₂, l₁', l₂', he₁, hl₂, he₁', hl₂', hsw_eq⟩ :=
    gridSwapTuple_spec C W hd hD_n b rs hcan
  let rs' := stepUpBridge (by omega : 1 ≤ d) hD_n b rs hcan
  let j1 : Fin (d - 1) := ⟨1, by omega⟩
  have h1 : (gridSwapTuple C W hd hD_n b rs hcan).1 = Sum.inr ⟨rs, gadLayer l₁ j1⟩ :=
    congrArg Prod.fst hsw_eq
  have h2 : (gridSwapTuple C W hd hD_n b rs hcan).2.1 = Sum.inr ⟨rs, gadLayer l₂ j1⟩ :=
    congrArg (fun t ↦ t.2.1) hsw_eq
  have h3 : (gridSwapTuple C W hd hD_n b rs hcan).2.2.1 = Sum.inr ⟨rs', gadLayer l₁' j1⟩ :=
    congrArg (fun t ↦ t.2.2.1) hsw_eq
  have h4 : (gridSwapTuple C W hd hD_n b rs hcan).2.2.2 = Sum.inr ⟨rs', gadLayer l₂' j1⟩ :=
    congrArg (fun t ↦ t.2.2.2) hsw_eq
  have hadj1 : (subdivGraph hβ hD_n hβ_bound hβ_den C W).Adj
      (Sum.inr ⟨rs, gadLayer l₁ j1⟩) (Sum.inr ⟨rs, gadLayer l₂ j1⟩) :=
    h1 ▸ h2 ▸ (hlist.1 _ hsw).adj_ab
  have hadj2 : (subdivGraph hβ hD_n hβ_bound hβ_den C W).Adj
      (Sum.inr ⟨rs', gadLayer l₁' j1⟩) (Sum.inr ⟨rs', gadLayer l₂' j1⟩) :=
    h3 ▸ h4 ▸ (hlist.1 _ hsw).adj_a'b'
  dsimp only
  rw [edgeLabeling_get_congr ec h1 h2 (hlist.1 _ hsw).adj_ab hadj1,
    edgeLabeling_get_congr ec h3 h4 (hlist.1 _ hsw).adj_a'b' hadj2]
  dsimp only [ec]
  rw [gadSubdivEdgeColor_get_inr_inr_same, gadSubdivEdgeColor_get_inr_inr_same]
  rw [gadEdgeColor_get_layer_layer_even (bridgeLen_pos W rs) _ he₁ hl₂ j1 j1,
    gadEdgeColor_get_layer_layer_even (bridgeLen_pos W rs') _ he₁' hl₂' j1 j1]
  have hsame := stepUpBridge_same_edge (by omega : 1 ≤ d) hD_n b rs hcan
  have hc_eq : (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (bridgeU C rs) (bridgeV C hD_n hβ_bound hβ_den rs)
        (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C rs) =
      (asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth).get
        (bridgeU C rs') (bridgeV C hD_n hβ_bound hβ_den rs')
        (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den C rs') := by
    rw [asmEdgeColor_bridge, asmEdgeColor_bridge]
    exact edgeLabeling_get_congr baseEdgeCol hsame.1.symm hsame.2.symm _ _
  rw [hc_eq]

/-- `swapEdgeColor` is a proper `d`-edge coloring on `swapGraph (colorAssembledCore ...) W`. -/
theorem isProperEdgeColoring_swapEdgeColor :
    (swapGraph hβ hd hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol
      hbase hβ_bound hβ_den h_orth) W).IsProperEdgeColoring
      (swapEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W) :=
  isProperEdgeColoring_iterEdgeSwapColoring _
    (isValidEdgeSwapList_swapList hβ hd hD_n hβ_bound hβ_den _ W)
    (isProperEdgeColoring_gadSubdivEdgeColor (bridgeU_adj_bridgeV hβ hD_n hβ_bound hβ_den _)
      (bridge_sym2_injective _ hD_n hβ_bound hβ_den) (bridgeLen_pos W)
      (isProperEdgeColoring_asmEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
        h_orth))
    (subdivEdgeColor_swap_eq hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W)

/-- On every internal box-copy edge, `swapEdgeColor` agrees with `baseEdgeCol`. -/
theorem swapEdgeColor_get_inl_inl (r : ι → Fin (d ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y)
    (h : (swapGraph hβ hd hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth) W).Adj
      (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, y)))) :
    (swapEdgeColor hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W).get
        (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, y))) h =
      baseEdgeCol.get x.1 y.1 (boxCopyGraph_adj.mp hadj).1 := by
  let C := colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth
  have hsurv := asmGraph_inl_inl_surv hβ hD_n hβ_bound hβ_den C r hadj
  have hsub : (subdivGraph hβ hD_n hβ_bound hβ_den C W).Adj
      (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, y))) :=
    (gadSubdivGraph_adj_inl_inl (bridgeLen_pos W) _ _).mpr hsurv
  dsimp only [swapEdgeColor]
  rw [iterEdgeSwapColoring_get_of_not_mem _ _
    (fun sw hsw ↦ not_mem_swapVerts_of_mem_swapList C W hd hD_n (Sum.inl (r, x)) hsw) h hsub]
  rw [gadSubdivEdgeColor_get_inl_inl]
  exact asmEdgeColor_inl_inl hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth r hadj

/-- Proper 2-coloring on `swapGraph (colorAssembledCore ...) W` pulled back along `swapHom`. -/
noncomputable def swapBicol :
    SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth) W →
      Bool :=
  fun x ↦ col (swapHom hβ hd hD_n hβ_bound hβ_den
    (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth) W x)

/-- `swapBicol` is a proper 2-coloring of `swapGraph (colorAssembledCore ...) W`. -/
theorem swapBicol_proper
    {x y : SubdivVert (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den
      h_orth) W}
    (hxy : (swapGraph hβ hd hD_n hβ_bound hβ_den (colorAssembledCore hβ hK hD_n hd hdeg hconn
      hcol hbase hβ_bound hβ_den h_orth) W).Adj x y) :
    swapBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W x ≠
      swapBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W y :=
  hcol _ _ ((swapHom hβ hd hD_n hβ_bound hβ_den _ W).map_rel hxy)

/-- `swapGraph (colorAssembledCore ...) W` is bipartite. -/
theorem isBipartiteGraph_swapGraph_color :
    IsBipartiteGraph (swapGraph hβ hd hD_n hβ_bound hβ_den
      (colorAssembledCore hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth) W) :=
  (isBipartiteGraph_iff _).mpr
    ⟨swapBicol hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W,
      fun _ _ h ↦ swapBicol_proper hβ hK hD_n hd hdeg hconn hcol hbase hβ_bound hβ_den h_orth W h⟩

end ColorSwapLift

end Papers.arxiv_2512_17071
