module

public import Papers.arxiv_2512_17071.Deficiency
public import Papers.arxiv_2512_17071.FlowSplittingTree

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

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
# Boundary Stubs, Parity Bounds, and Flow-Splitting Leaf Matchings

Formalizes the copy-0 boundary stub combinatorics and tree-leaf pairing used in the boundary
surgeries of Kun–Tóth (`arXiv:2512.17071`, Section 3.3.2, `\label{lemma:extension}`,
`\label{lemma:surgery}`, and `\label{lemma:surgery2}`):
1. Boundary stubs `IsCopyStub` / `CopyStub`, degree conservation, deficiency-sum duality
   (`sum_stubs_eq_neg_sum_deficiency`), and stub degree bounds (`card_astub_le_d_mul`).
2. Exact per-edge lift formula (`card_lifts_per_edge_eq`), edge-orientation symmetry and parity
   (`even_card_copyStub`, `even_card_oneTightStubs`, `even_card_geTwoTightStubs`), and the
   `O(1 / K)` total stub bound (`card_copyStub_le`).
3. Flow-splitting tree leaf sums (`sum_leafInflow_eq_root`) and balanced leaf pair matchings
   (`StubLeafMatching`, `exists_stubLeafMatching`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section CopyStubs

/-- A boundary stub `(x, w)` in copy `0` (`boxCopyGraph`): `G.Adj x.1 w` holds, while adding
the edge increment `β b (x.1, w)` leaves `boxCoords K M_n D_n` in some coordinate `b`. -/
def IsCopyStub {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    (p : BoxVert V ι K M_n D_n × V) : Prop :=
  G.Adj p.1.1 p.2 ∧ ∃ b : ι, (p.1.2 b).1 + β b (p.1.1, p.2) ∉ boxCoords K M_n D_n

lemma isCopyStub_def {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    (p : BoxVert V ι K M_n D_n × V) :
    IsCopyStub G β K M_n D_n p =
      (G.Adj p.1.1 p.2 ∧ ∃ b : ι, (p.1.2 b).1 + β b (p.1.1, p.2) ∉ boxCoords K M_n D_n) := by
  rfl

@[simp, grind =] lemma isCopyStub_iff {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n : ℕ} {p : BoxVert V ι K M_n D_n × V} :
    IsCopyStub G β K M_n D_n p ↔
      G.Adj p.1.1 p.2 ∧ ∃ b : ι, (p.1.2 b).1 + β b (p.1.1, p.2) ∉ boxCoords K M_n D_n := by
  rfl

instance instDecidablePredIsCopyStub {V ι : Type*} [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ι → V × V → ℚ) (K M_n D_n : ℕ) :
    DecidablePred (IsCopyStub G β K M_n D_n) := fun p ↦
  decidable_of_iff
    (G.Adj p.1.1 p.2 ∧ ∃ b : ι, (p.1.2 b).1 + β b (p.1.1, p.2) ∉ boxCoords K M_n D_n)
    isCopyStub_iff.symm

/-- Subtype of boundary stubs `(x, w)` of `boxCopyGraph`. -/
abbrev CopyStub {V ι : Type*} (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ) :
    Type _ :=
  {p : BoxVert V ι K M_n D_n × V // IsCopyStub G β K M_n D_n p}

/-- Characterization of boundary stubs `(x, w)` as base edges incident to `x.1` that fail to
lift to an adjacent vertex over `w` in `boxCopyGraph`. -/
theorem isCopyStub_iff_no_lift {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {K M_n D_n : ℕ}
    (x : BoxVert V ι K M_n D_n) (w : V) :
    IsCopyStub G β K M_n D_n (x, w) ↔
      G.Adj x.1 w ∧ ¬ ∃ y, y.1 = w ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x y := by
  rw [isCopyStub_iff]; refine and_congr_right fun huv ↦ ⟨?_, fun hno ↦ ?_⟩
  · rintro ⟨b, hb⟩ ⟨y, rfl, hadj⟩
    exact hb ((by linarith [(boxCopyGraph_adj.mp hadj).2 b] :
      (x.2 b).1 + β b (x.1, y.1) = (y.2 b).1) ▸ (y.2 b).2)
  · by_contra hall; push Not at hall
    exact hno ⟨(w, fun b ↦ ⟨(x.2 b).1 + β b (x.1, w), hall b⟩), rfl,
      boxCopyGraph_adj.mpr ⟨huv, fun b ↦ by simp only; ring⟩⟩

/-- Interior vertices of `boxCopyGraph` incident no boundary stubs. -/
theorem isCopyStub_false_of_interior {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ} (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {x : BoxVert V ι K M_n D_n} (hx : x ∈ interiorVerts K M_n D_n) (w : V) :
    ¬ IsCopyStub G β K M_n D_n (x, w) := by
  rcases mem_interiorVerts_iff.mp hx with ⟨m, hm, hint⟩
  rintro ⟨huv, b, hb⟩; rcases hβ_den b x.1 w huv with ⟨z, hz⟩
  exact hb (hz ▸ (boxCoords_add_intDiv_mem_iff (scale_pos_of_mem_boxCoords (x.2 b).2) hD
    dvd_rfl (x.2 b).2 z).mpr (hz ▸ interior_lift_bounds hint hm hβ_bound huv b))

private def boxNeighborEquiv {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {K M_n D_n : ℕ}
    (x : BoxVert V ι K M_n D_n) :
    (boxCopyGraph G β hβ K M_n D_n).neighborSet x ≃
      {w : G.neighborSet x.1 // ¬ IsCopyStub G β K M_n D_n (x, w.1)} where
  toFun y := ⟨⟨y.1.1, (boxCopyGraph_adj.mp y.2).1⟩, fun hs ↦
    ((isCopyStub_iff_no_lift (hβ := hβ) x y.1.1).mp hs).2 ⟨y.1, rfl, y.2⟩⟩
  invFun w := ⟨(w.1.1, fun b ↦ ⟨(x.2 b).1 + β b (x.1, w.1.1),
      by_contra fun hnot ↦ w.2 ⟨w.1.2, b, hnot⟩⟩),
    boxCopyGraph_adj.mpr ⟨w.1.2, fun b ↦ by simp only; ring⟩⟩
  left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun b ↦ BoxCoord.ext (by
    dsimp only; linarith [(boxCopyGraph_adj.mp hy).2 b])))
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def stubAtEquiv {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n : ℕ} (x : BoxVert V ι K M_n D_n) :
    {s : CopyStub G β K M_n D_n // s.1.1 = x} ≃
      {w : G.neighborSet x.1 // IsCopyStub G β K M_n D_n (x, w.1)} where
  toFun | ⟨⟨(_, w), h⟩, rfl⟩ => ⟨⟨w, h.1⟩, h⟩
  invFun w := ⟨⟨(x, w.1.1), w.2⟩, rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hs⟩ ↦ by subst hs; rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Degree conservation at `x`: the `boxCopyGraph`-degree plus incident copy-0 boundary stubs
equals the base degree `G.degree x.1`. -/
theorem boxCopyGraph_degree_add_stub_card {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (x : BoxVert V ι K M_n D_n)
    [Fintype ((boxCopyGraph G β hβ K M_n D_n).neighborSet x)]
    [Fintype (G.neighborSet x.1)] :
    (boxCopyGraph G β hβ K M_n D_n).degree x +
      (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x).card = G.degree x.1 := by
  classical
  let e : ↥(Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x) ⊕
      (boxCopyGraph G β hβ K M_n D_n).neighborSet x ≃ G.neighborSet x.1 :=
    (((Equiv.subtypeEquivRight fun _ ↦ by simp).trans (stubAtEquiv x)).sumCongr
      (boxNeighborEquiv x)).trans (Equiv.sumCompl _)
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_coe, add_comm]

/-- At each vertex `x`, the outflow deficiency in `boxCopyGraph` equals minus the sum of `α`
over copy-0 boundary stubs rooted at `x`. -/
theorem finiteVertexSum_boxCopy_eq_neg_stub_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (x : BoxVert V ι K M_n D_n) :
    finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x =
      - ∑ s ∈ Finset.univ.filter (fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x),
        α (s.1.1.1, s.1.2) := by
  classical
  have hG : (∑ w : G.neighborSet x.1, α (x.1, w.1)) = 0 := by
    have h0 := (isFiniteCirculation_iff.mp hα).2 x.1
    rwa [finiteVertexSum_eq_sum_neighborFinset, Finset.sum_subtype _
      (fun _ ↦ SimpleGraph.mem_neighborFinset _ _ _) (fun w ↦ α (x.1, w))] at h0
  have hbox : finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x =
      ∑ w : {w : G.neighborSet x.1 // ¬ IsCopyStub G β K M_n D_n (x, w.1)}, α (x.1, w.1.1) := by
    rw [finiteVertexSum_eq_sum_neighborFinset, Finset.sum_subtype _
      (fun _ ↦ SimpleGraph.mem_neighborFinset _ _ _) (fun y ↦ alphaLift α (x, y))]
    exact Fintype.sum_equiv (boxNeighborEquiv x) _ _ fun y ↦ alphaLift_apply α x y.1
  have hstub : (∑ s ∈ Finset.univ.filter (fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x),
        α (s.1.1.1, s.1.2)) =
      ∑ w : {w : G.neighborSet x.1 // IsCopyStub G β K M_n D_n (x, w.1)}, α (x.1, w.1.1) := by
    rw [Finset.sum_subtype _ (p := fun s ↦ s.1.1 = x) (fun _ ↦ by simp)]
    exact Fintype.sum_equiv (stubAtEquiv x) _ _ fun ⟨⟨(_, _), _⟩, hs⟩ ↦ by subst hs; rfl
  have hsplit := Fintype.sum_equiv
    (Equiv.sumCompl fun w : G.neighborSet x.1 ↦ IsCopyStub G β K M_n D_n (x, w.1))
    (Sum.elim (fun w ↦ α (x.1, w.1.1)) (fun w ↦ α (x.1, w.1.1)))
    (fun w ↦ α (x.1, w.1)) (by rintro (w | w) <;> rfl)
  rw [Fintype.sum_sum_type] at hsplit; simp only [Sum.elim_inl, Sum.elim_inr] at hsplit
  rw [hG, ← hbox, ← hstub] at hsplit; linarith

/-- Total `α`-sum over copy-0 boundary stubs rooted in `S` equals minus the total `boxCopyGraph`
deficiency on `S`. -/
theorem sum_stubs_eq_neg_sum_deficiency {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (S : Finset (BoxVert V ι K M_n D_n)) :
    ∑ s ∈ Finset.univ.filter (fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ S),
        α (s.1.1.1, s.1.2) =
      - ∑ x ∈ S, finiteVertexSum (boxCopyGraph G β hβ K M_n D_n) (alphaLift α) x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : CopyStub G β K M_n D_n ↦ s.1.1)
      (fun _ hs ↦ (Finset.mem_filter.mp hs).2), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.filter_filter, show (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
      s.1.1 ∈ S ∧ s.1.1 = x) = Finset.univ.filter fun s ↦ s.1.1 = x by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h ↦ ⟨h ▸ hx, h⟩⟩,
    finiteVertexSum_boxCopy_eq_neg_stub_sum hα x, neg_neg]

/-- If `G` is `d`-regular, the number of copy-0 boundary stubs rooted in `S` is at most
`d * S.card`. -/
theorem card_astub_le_d_mul {V ι : Type*} [DecidableEq V] [Fintype ι] {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n : ℕ} [Fintype (CopyStub G β K M_n D_n)] [G.LocallyFinite]
    {d : ℕ} (hdeg : ∀ u, G.degree u = d) (S : Finset (BoxVert V ι K M_n D_n)) :
    (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ S).card ≤ d * S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ S)
    (f := fun s : CopyStub G β K M_n D_n ↦ s.1.1) (t := S)
    fun _ hs ↦ (Finset.mem_filter.mp hs).2]
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  rw [← hdeg x.1, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun s ↦ s.1.2)
    (fun s hs ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hs ⊢
      exact congrArg Prod.fst hs.2 ▸ s.2.1)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hs₁).2.trans (Finset.mem_filter.mp hs₂).2.symm) heq))

end CopyStubs

section StubParityAndBounds

private lemma card_coord_lifts_eq {K M_n D_n : ℕ} (hD : 0 < D_n) {q₀ : ℚ} {z : ℤ}
    (hz : q₀ = (z : ℚ) / (D_n : ℚ)) :
    (Finset.univ.filter fun q : BoxCoord K M_n D_n ↦ q.1 + q₀ ∈ boxCoords K M_n D_n).card =
      K * M_n * D_n - z.natAbs := by
  let N := K * M_n * D_n; have hD_pos : (0 : ℚ) < D_n := Nat.cast_pos.mpr hD
  let lo := if 0 ≤ z then 1 else z.natAbs + 1; let hi := if 0 ≤ z then N - z.natAbs else N
  have hcond : ∀ a : ℕ,
      a ∈ Finset.Icc lo hi ↔ 1 ≤ a ∧ a ≤ N ∧ (0 : ℤ) < a + z ∧ (a : ℤ) + z ≤ N := fun a ↦ by
    rw [Finset.mem_Icc]; dsimp only [lo, hi]; split_ifs <;> omega
  have hq : ∀ q : BoxCoord K M_n D_n, q.1 + q₀ ∈ boxCoords K M_n D_n ↔
      (0 : ℤ) < (boxCoordNat q : ℤ) + z ∧ (boxCoordNat q : ℤ) + z ≤ N := fun q ↦ by
    rw [hz, boxCoords_add_intDiv_mem_iff hD hD dvd_rfl q.2 z, ← boxCoordNat_cast q, ← add_div,
      lt_div_iff₀ hD_pos, div_le_iff₀ hD_pos, zero_mul,
      show ((K * M_n : ℕ) : ℚ) * D_n = ((N : ℤ) : ℚ) by dsimp [N]; push_cast; ring]
    norm_cast
  rw [Finset.card_bij (fun q _ ↦ boxCoordNat q)
      (fun q hm ↦ (hcond _).mpr
        ⟨boxCoordNat_pos q, boxCoordNat_le q, (hq q).mp (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ _ _ h ↦ boxCoordNat_injective h) (fun a ha ↦ by
        obtain ⟨h1a, haN, hpos, hle⟩ := (hcond a).mp ha
        have hm : ((a : ℚ) / D_n) ∈ boxCoords K M_n D_n := mem_boxCoords_iff.mpr ⟨a, h1a, haN, rfl⟩
        have hn : boxCoordNat ⟨(a : ℚ) / D_n, hm⟩ = a :=
          Nat.cast_injective ((div_left_inj₀ hD_pos.ne').mp (boxCoordNat_cast ⟨_, hm⟩))
        exact ⟨⟨_, hm⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hq _).mpr (by rw [hn]; exact ⟨hpos, hle⟩)⟩, hn⟩),
    Nat.card_Icc]
  dsimp only [lo, hi]; split_ifs <;> omega

/-- Exact number of coordinate tuples in `([K * M_n]_{D_n})^ι` that lift across an edge `(u, w)`
with coordinate increments `β b (u, w) = z b / D_n`. -/
theorem card_lifts_per_edge_eq {V ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → V × V → ℚ} {K M_n D_n : ℕ} (_hK : 1 ≤ K) (hD : 0 < D_n) {u w : V}
    (_hbound : ∀ b : ι, |β b (u, w)| ≤ (M_n : ℚ)) {z : ι → ℤ}
    (hz : ∀ b : ι, β b (u, w) = (z b : ℚ) / (D_n : ℚ)) :
    (Finset.univ.filter fun coords : ι → BoxCoord K M_n D_n ↦
        ∀ b : ι, (coords b).1 + β b (u, w) ∈ boxCoords K M_n D_n).card =
      ∏ b : ι, (K * M_n * D_n - (z b).natAbs) := by
  let S (b : ι) := Finset.univ.filter fun q : BoxCoord K M_n D_n ↦
    q.1 + β b (u, w) ∈ boxCoords K M_n D_n
  rw [show (Finset.univ.filter fun coords : ι → BoxCoord K M_n D_n ↦
      ∀ b : ι, (coords b).1 + β b (u, w) ∈ boxCoords K M_n D_n) = Fintype.piFinset S by
      ext; simp [S], Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun b _ ↦ card_coord_lifts_eq hD (hz b)

private lemma card_stubs_at_edge_eq {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hK : 1 ≤ K) (hD : 0 < D_n) {u w : V} (huv : G.Adj u w)
    (hbound : ∀ b : ι, |β b (u, w)| ≤ (M_n : ℚ)) {z : ι → ℤ}
    (hz : ∀ b : ι, β b (u, w) = (z b : ℚ) / (D_n : ℚ)) :
    (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1.1 = u ∧ s.1.2 = w).card =
      (K * M_n * D_n) ^ Fintype.card ι - ∏ b : ι, (K * M_n * D_n - (z b).natAbs) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ι → BoxCoord K M_n D_n)))
    (p := fun coords ↦ ∀ b : ι, (coords b).1 + β b (u, w) ∈ boxCoords K M_n D_n)
  push Not at hpart
  rw [Finset.card_univ, Fintype.card_fun, card_boxCoord hD,
    card_lifts_per_edge_eq hK hD hbound hz] at hpart
  have hbij : (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
        s.1.1.1 = u ∧ s.1.2 = w).card =
      (Finset.univ.filter fun coords : ι → BoxCoord K M_n D_n ↦
        ∃ b : ι, (coords b).1 + β b (u, w) ∉ boxCoords K M_n D_n).card :=
    Finset.card_bij (fun s _ ↦ s.1.1.2)
      (fun s hs ↦ by
        rcases (Finset.mem_filter.mp hs).2 with ⟨rfl, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2.2⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        rw [Finset.mem_filter] at hs₁ hs₂
        exact Subtype.ext (Prod.ext (Prod.ext (hs₁.2.1.trans hs₂.2.1.symm) heq)
          (hs₁.2.2.trans hs₂.2.2.symm)))
      fun coords hc ↦ ⟨⟨((u, coords), w), ⟨huv, (Finset.mem_filter.mp hc).2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
  omega

/-- Edge-orientation symmetry of copy-0 boundary stub counts over each base edge `(u, w)`. -/
theorem card_stubs_at_edge_symm {V ι : Type*} [DecidableEq V] [Finite ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (_hK : 1 ≤ K) (hD : 0 < D_n)
    (_hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {u w : V} (huv : G.Adj u w) :
    (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1.1 = u ∧ s.1.2 = w).card =
      (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1.1 = w ∧ s.1.2 = u).card := by
  classical
  let _ := Fintype.ofFinite ι; choose z hz using fun b : ι ↦ hβ_den b u w huv
  have hzw : ∀ b : ι, β b (w, u) = ((-z b : ℤ) : ℚ) / D_n := fun b ↦ by
    rw [hβ b u w huv, hz b, Int.cast_neg, neg_div]
  have heq : ∏ b : ι, (K * M_n * D_n - (-z b).natAbs) = ∏ b : ι, (K * M_n * D_n - (z b).natAbs) :=
    Finset.prod_congr rfl fun b _ ↦ by rw [Int.natAbs_neg]
  convert (card_stubs_at_edge_eq _hK hD huv (fun b ↦ _hβ_bound b u w huv) hz).trans
    (heq ▸ card_stubs_at_edge_eq _hK hD huv.symm
      (fun b ↦ _hβ_bound b w u huv.symm) hzw).symm

private lemma card_copyStub_eq_sum_fiber {V ι : Type*} [DecidableEq V]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (t : Finset (V × V))
    (ht : ∀ s : CopyStub G β K M_n D_n, (s.1.1.1, s.1.2) ∈ t) :
    Fintype.card (CopyStub G β K M_n D_n) =
      ∑ p ∈ t, (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
        s.1.1.1 = p.1 ∧ s.1.2 = p.2).card := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun s : CopyStub G β K M_n D_n ↦ (s.1.1.1, s.1.2)) (t := t) (fun s _ ↦ ht s)]
  exact Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card (by ext s; simp [Prod.ext_iff])

/-- Total number of copy-0 boundary stubs is even. -/
theorem even_card_copyStub {V ι : Type*} [Finite V] [Finite ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hK : 1 ≤ K) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    Even (Fintype.card (CopyStub G β K M_n D_n)) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite ι
  let c (u w : V) := (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
    s.1.1.1 = u ∧ s.1.2 = w).card
  have h0 : ∀ a b, ¬ G.Adj a b → c a b = 0 := fun a b hnot ↦ Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun s _ h ↦ hnot (by rw [← h.1, ← h.2]; exact s.2.1))
  rw [card_copyStub_eq_sum_fiber Finset.univ (fun _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise (Finset.univ : Finset (V × V)) (fun p ↦ s(p.1, p.2))
      (fun p ↦ c p.1 p.2)]
  refine Finset.even_sum _ fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u w =>
  by_cases huw : u = w
  · subst huw
    rw [show (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = s(u, u)) = {(u, u)} by
        ext p; simp [Prod.ext_iff], Finset.sum_singleton, h0 u u (G.loopless.irrefl u)]
    exact Even.zero
  · rw [show (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} by
        ext p; simp [Prod.ext_iff], Finset.sum_pair (fun h ↦ huw (congrArg Prod.fst h))]
    by_cases hadj : G.Adj u w
    · dsimp only [c]; rw [card_stubs_at_edge_symm hβ hK hD hβ_bound hβ_den hadj]; exact ⟨c w u, rfl⟩
    · rw [h0 u w hadj, h0 w u (fun h ↦ hadj h.symm), add_zero]; exact Even.zero

/-- On any single-tight cube `V_m` (`m : ι → Fin K`) when `Even M_n` and `2 ≤ |ι|`, the number of
copy-0 boundary stubs rooted in `V_m` is even. -/
theorem even_card_oneTightStubs {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hK : 2 ≤ K) (hι : 2 ≤ Fintype.card ι) (hM : Even M_n)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    {m : ι → Fin K} (hm : oneTightBox K m) :
    Even (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ cubeFinset M_n m).card := by
  classical
  have hm' := hm; rw [oneTightBox_def, tightCount_def] at hm'
  obtain ⟨b₀, hb₀_m⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun b ↦ IsTightCoord K m b).card)
  have hb₀ : IsTightCoord K m b₀ := (Finset.mem_filter.mp hb₀_m).2
  rw [isTightCoord_def] at hb₀
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ι, b₁ ≠ b₀ := by_contra fun h ↦ by
    push Not at h; exact absurd (Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ (h a).trans (h b).symm⟩) (by omega)
  let cond : V → BoxCoord K M_n D_n → V → Prop := fun u q₀ w ↦
    if (m b₀).1 = 0 then -β b₀ (u, w) < q₀.1 else q₀.1 + β b₀ (u, w) ≤ (K * M_n : ℕ)
  have hstub : ∀ {x : BoxVert V ι K M_n D_n} {w : V}, x ∈ cubeFinset M_n m →
      (IsCopyStub G β K M_n D_n (x, w) ↔ G.Adj x.1 w ∧ ¬ cond x.1 (x.2 b₀) w) := fun {x w} hx ↦ by
    rw [isCopyStub_iff_no_lift (hβ := hβ), boxCopyGraph_def]
    refine and_congr_right fun huv ↦ not_congr (Iff.trans
      (show (∃ y, y.1 = w ∧ (boxGraph G β hβ K M_n D_n).Adj x y) ↔
          ∃! y, y.1 = w ∧ (boxGraph G β hβ K M_n D_n).Adj x y from ⟨fun ⟨y, h1, h2⟩ ↦
        ⟨y, ⟨h1, h2⟩, fun y' ⟨h1', h2'⟩ ↦ Prod.ext (h1'.trans h1.symm) (funext fun b ↦ BoxCoord.ext
          (by have := (boxGraph_adj.mp h2).2 b; have := (boxGraph_adj.mp h2').2 b
              rw [h1, h1'] at *; linarith))⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.1⟩⟩) ?_)
    rcases hb₀ with hz | ht
    · simp only [cond, ite_eq_left hz]
      exact boxGraph_lift_iff_of_oneTight_zero hK hD dvd_rfl hβ_bound hβ_den hm hz
        (mem_cubeFinset_iff.mp hx) huv
    · simp only [cond, ite_eq_right (by omega : (m b₀).1 ≠ 0)]
      exact boxGraph_lift_iff_of_oneTight_top hK hD dvd_rfl hβ_bound hβ_den hm ht
        (mem_cubeFinset_iff.mp hx) huv
  let rest := {b : ι // b ≠ b₁}
  let S_rest : Finset (V × (rest → BoxCoord K M_n D_n) × V) := Finset.univ.filter fun t ↦
    (∀ b : rest, t.2.1 b ∈ cubeCoordFinset K M_n D_n (m b.1)) ∧
    G.Adj t.1 t.2.2 ∧ ¬ cond t.1 (t.2.1 ⟨b₀, hb₁.symm⟩) t.2.2
  have hcard : (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
      s.1.1 ∈ cubeFinset M_n m).card = (cubeCoordFinset K M_n D_n (m b₁) ×ˢ S_rest).card := by
    refine Finset.card_bij
      (fun s _ ↦ (s.1.1.2 b₁, (s.1.1.1, fun b : rest ↦ s.1.1.2 b.1, s.1.2)))
      (fun s hs ↦ by
        rw [Finset.mem_filter] at hs; have hc := mem_cubeFinset_iff.mp hs.2
        rw [inCube_def] at hc; have hst := (hstub hs.2).mp s.2
        exact Finset.mem_product.mpr ⟨mem_cubeCoordFinset_iff.mpr (hc b₁), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun b ↦ mem_cubeCoordFinset_iff.mpr (hc b.1), hst.1, hst.2⟩⟩)
      (fun _ _ _ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hb1, hu, hf, hw⟩
        exact Subtype.ext (Prod.ext (Prod.ext hu (funext fun b ↦
          if h : b = b₁ then h ▸ hb1 else congrFun hf ⟨b, h⟩)) hw))
      (fun ⟨q₁, ⟨u, f, w⟩⟩ hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hq₁, hrest⟩
        rcases (Finset.mem_filter.mp hrest).2 with ⟨hf, hadj, hnc⟩
        let coords : ι → BoxCoord K M_n D_n := fun b ↦ if h : b = b₁ then q₁ else f ⟨b, h⟩
        have hxm : (u, coords) ∈ cubeFinset M_n m := by
          rw [mem_cubeFinset_iff, inCube_def]; intro b; by_cases h : b = b₁
          · subst h; simpa [coords, mem_cubeCoordFinset_iff] using hq₁
          · simpa [coords, h, mem_cubeCoordFinset_iff] using hf ⟨b, h⟩
        refine ⟨⟨((u, coords), w), (hstub hxm).mpr ⟨hadj, by
            simpa [show coords b₀ = f ⟨b₀, hb₁.symm⟩ from dite_eq_right hb₁.symm] using hnc⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩,
          Prod.ext (dite_eq_left rfl) (Prod.ext rfl (Prod.ext (funext fun b ↦ dite_eq_right b.2)
            rfl))⟩)
  rw [hcard, Finset.card_product, card_cubeCoordFinset hD (m b₁)]
  exact (hM.mul_right D_n).mul_right S_rest.card

/-- Total number of copy-0 boundary stubs rooted in `geTwoTightVerts` (`V_0^+`) is even. -/
theorem even_card_geTwoTightStubs {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hK : 2 ≤ K) (hι : 2 ≤ Fintype.card ι) (hM : Even M_n)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    Even (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
      s.1.1 ∈ geTwoTightVerts K M_n D_n).card := by
  classical
  let stubsOn (T : Finset (BoxVert V ι K M_n D_n)) :=
    Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ T
  have hdisj : ∀ {T₁ T₂ : Finset (BoxVert V ι K M_n D_n)} (h : Disjoint T₁ T₂),
      (stubsOn (T₁.disjUnion T₂ h)).card = (stubsOn T₁).card + (stubsOn T₂).card :=
    fun {T₁ T₂} h ↦ by
      rw [show stubsOn (T₁.disjUnion T₂ h) = (stubsOn T₁).disjUnion (stubsOn T₂)
          (Finset.disjoint_left.mpr fun s h₁ h₂ ↦ Finset.disjoint_left.mp h
            (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2) by ext; simp [stubsOn],
        Finset.card_disjUnion]
  have hsum := hdisj (interior_oneTight_disjoint_geTwoTight (V := V) (ι := ι) K M_n D_n)
  rw [disjUnion_tightVerts_eq_univ K M_n D_n,
    hdisj (interiorVerts_disjoint_oneTightVerts (V := V) (ι := ι) K M_n D_n)] at hsum
  have hint0 : (stubsOn (interiorVerts K M_n D_n)).card = 0 := Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun s _ hs ↦
      isCopyStub_false_of_interior hD hβ_bound hβ_den hs s.1.2 s.2)
  have hcard_one : (stubsOn (oneTightVerts K M_n D_n)).card =
      ∑ m ∈ Finset.univ.filter (oneTightBox K),
        (stubsOn (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m)).card := by
    rw [show stubsOn (oneTightVerts K M_n D_n) = (Finset.univ.filter (oneTightBox K)).biUnion
        (fun m ↦ stubsOn (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m)) by
        ext; simp [stubsOn, oneTightVerts_eq_biUnion]]
    exact Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Finset.disjoint_left.mp (cubeFinset_disjoint hne)
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hone : Even (stubsOn (oneTightVerts K M_n D_n)).card := by
    rw [hcard_one]; exact Finset.even_sum _ fun m hm ↦
      even_card_oneTightStubs hβ hK hι hM hD hβ_bound hβ_den (Finset.mem_filter.mp hm).2
  have hall := even_card_copyStub hβ (by omega : 1 ≤ K) hD hβ_bound hβ_den
  rw [show (stubsOn Finset.univ).card = Fintype.card (CopyStub G β K M_n D_n) by simp [stubsOn],
    hint0, zero_add] at hsum
  exact (Nat.even_add.mp (hsum ▸ hall)).mp hone

/-- Elementary union bound `B ^ |ι| - ∏ b, (B - f b) ≤ ∑ b, f b * B ^ (|ι| - 1)` for `f b ≤ B`. -/
theorem pow_card_sub_prod_le {ι : Type*} [Fintype ι] (B : ℕ) (f : ι → ℕ) (hf : ∀ b, f b ≤ B) :
    B ^ Fintype.card ι - ∏ b : ι, (B - f b) ≤ ∑ b : ι, f b * B ^ (Fintype.card ι - 1) := by
  classical
  have hgen : ∀ s : Finset ι,
      B ^ s.card - ∏ b ∈ s, (B - f b) ≤ ∑ b ∈ s, f b * B ^ (s.card - 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, Finset.sum_insert has]
      by_cases hs : s.card = 0
      · obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs; have := hf a; simp; omega
      · have hs_pos : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hs
        have hP : ∏ b ∈ s, (B - f b) ≤ B ^ s.card :=
          (Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _).trans_eq (by rw [Finset.prod_const])
        have hstep1 : B ^ (s.card + 1) - (B - f a) * ∏ b ∈ s, (B - f b) ≤
            B * (B ^ s.card - ∏ b ∈ s, (B - f b)) + f a * B ^ s.card := by
          zify [hf a, hP, Nat.mul_le_mul_left B hP,
            show (B - f a) * ∏ b ∈ s, (B - f b) ≤ B ^ (s.card + 1) by
              rw [pow_succ']; exact Nat.mul_le_mul (Nat.sub_le _ _) hP]
          rw [pow_succ']; nlinarith [hf a]
        have hstep2 : B * (∑ b ∈ s, f b * B ^ (s.card - 1)) = ∑ b ∈ s, f b * B ^ s.card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show B * (f b * B ^ (s.card - 1)) = f b * (B ^ (s.card - 1) * B) by ring,
            ← pow_succ, Nat.sub_add_cancel hs_pos]
        rw [Nat.add_sub_cancel]
        exact (hstep1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left B ih) _)).trans_eq
          (by rw [hstep2, add_comm])
  simpa only [Finset.card_univ] using hgen Finset.univ

/-- `O(1 / K)` upper bound on the total number of copy-0 boundary stubs:
`K * |CopyStub| ≤ |ι| * dirEdgeCount G * (K * M_n * D_n) ^ |ι|`. -/
theorem card_copyStub_le {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V}
    {β : ι → V × V → ℚ} {K M_n D_n : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    (hK : 1 ≤ K) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    K * Fintype.card (CopyStub G β K M_n D_n) ≤
      Fintype.card ι * dirEdgeCount G * (K * M_n * D_n) ^ Fintype.card ι := by
  classical
  by_cases hι : Fintype.card ι = 0
  · have h0 : Fintype.card (CopyStub G β K M_n D_n) = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun s ↦ (Fintype.card_eq_zero_iff.mp hι).false s.2.2.choose⟩
    simp [hι, h0]
  have hι_pos : 1 ≤ Fintype.card ι := Nat.one_le_iff_ne_zero.mpr hι
  let B := K * M_n * D_n; have hD_pos : (0 : ℚ) < D_n := Nat.cast_pos.mpr hD
  let adjE := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hper : ∀ p ∈ adjE, K * (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
        s.1.1.1 = p.1 ∧ s.1.2 = p.2).card ≤ Fintype.card ι * B ^ Fintype.card ι := fun p hp ↦ by
    have huv := (Finset.mem_filter.mp hp).2
    choose z hz using fun b : ι ↦ hβ_den b p.1 p.2 huv
    have hz_le : ∀ b : ι, (z b).natAbs ≤ M_n * D_n := fun b ↦ by
      have hb := hβ_bound b p.1 p.2 huv
      rw [hz b, abs_div, Nat.abs_cast, div_le_iff₀ hD_pos] at hb
      exact_mod_cast (show ((z b).natAbs : ℚ) ≤ ((M_n * D_n : ℕ) : ℚ) by
        rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul]; exact hb)
    have h2 := pow_card_sub_prod_le B (fun b ↦ (z b).natAbs) (fun b ↦ (hz_le b).trans
      (by rw [show B = K * (M_n * D_n) by dsimp [B]; ring]; exact Nat.le_mul_of_pos_left _ hK))
    have h3 : (∑ b : ι, (z b).natAbs * B ^ (Fintype.card ι - 1)) ≤
        Fintype.card ι * (M_n * D_n) * B ^ (Fintype.card ι - 1) :=
      (Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_right _ (hz_le b)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring)
    calc K * (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
          s.1.1.1 = p.1 ∧ s.1.2 = p.2).card
        ≤ K * (Fintype.card ι * (M_n * D_n) * B ^ (Fintype.card ι - 1)) :=
          Nat.mul_le_mul_left K ((card_stubs_at_edge_eq (K := K) (M_n := M_n) hK hD huv
            (fun b ↦ hβ_bound b p.1 p.2 huv) hz) ▸ h2.trans h3)
      _ = Fintype.card ι * B ^ Fintype.card ι := by
          rw [show K * (Fintype.card ι * (M_n * D_n) * B ^ (Fintype.card ι - 1)) =
            Fintype.card ι * (B ^ (Fintype.card ι - 1) * B) by dsimp [B]; ring,
            ← pow_succ, Nat.sub_add_cancel hι_pos]
  have hdir : adjE.card = dirEdgeCount G := by
    rw [dirEdgeCount_eq_ncard_adjSet, show {p : V × V | G.Adj p.1 p.2} = (adjE : Set (V × V)) by
      ext; simp [adjE], Set.ncard_coe_finset]
  rw [card_copyStub_eq_sum_fiber adjE (fun s ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2.1⟩),
    Finset.mul_sum]
  exact (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, hdir, smul_eq_mul]; ring)

end StubParityAndBounds

section StubLeafMatchings

/-- Total leaf inflow of `aryTreeFlow d L w` equals the root vector `w`. -/
theorem sum_leafInflow_eq_root {d L k : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (w : Fin k → ℤ)
    (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L) :
    ∑ idx : Fin ((d - 1) ^ L), ∑ y : AryTreeVert d L,
      aryTreeFlow d L w y ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩ = w := by
  have hin_neg : ∀ x : AryTreeVert d L, (∑ y : AryTreeVert d L, aryTreeFlow d L w y x) =
      -(∑ y : AryTreeVert d L, aryTreeFlow d L w x y) := fun x ↦ by
    ext i; simp only [Finset.sum_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [aryTreeFlow_antisymm, Pi.neg_apply]
  have htotal : (∑ x : AryTreeVert d L, ∑ y : AryTreeVert d L, aryTreeFlow d L w y x) = 0 := by
    have hswap : (∑ x : AryTreeVert d L, ∑ y : AryTreeVert d L, aryTreeFlow d L w y x) =
        -(∑ x : AryTreeVert d L, ∑ y : AryTreeVert d L, aryTreeFlow d L w y x) := calc
      _ = ∑ x, -(∑ y, aryTreeFlow d L w x y) := Finset.sum_congr rfl fun x _ ↦ hin_neg x
      _ = -(∑ y, ∑ x, aryTreeFlow d L w x y) := by rw [Finset.sum_neg_distrib, Finset.sum_comm]
    ext i; have := congrFun hswap i
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith
  have hsig := htotal; rw [Fintype.sum_sigma, Fin.sum_univ_castSucc] at hsig
  have hrest : (∑ t : Fin L, ∑ idx : Fin ((d - 1) ^ t.castSucc.1),
      ∑ y : AryTreeVert d L, aryTreeFlow d L w y ⟨t.castSucc, idx⟩) = -w := by
    let t0 : Fin L := ⟨0, hL⟩; rw [Finset.sum_eq_single t0]
    · have h0 : (d - 1) ^ t0.castSucc.1 = 1 := by simp [t0]
      let idx0 : Fin ((d - 1) ^ t0.castSucc.1) := ⟨0, by rw [h0]; exact Nat.one_pos⟩
      rw [Finset.sum_eq_single idx0]
      · have hrt : (⟨t0.castSucc, idx0⟩ : AryTreeVert d L) = aryTreeRoot d L := by
          rw [aryTreeRoot_def]; rfl
        rw [hrt, hin_neg, aryTreeFlow_root_sum hd hL w hw]
      · intro idx _ hidx; have := idx.2; simp only [t0, Fin.val_castSucc, pow_zero] at this
        exact absurd (Fin.ext (by omega)) hidx
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro t _ ht; refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have ht0 : 0 < t.castSucc.1 :=
        Nat.pos_of_ne_zero fun h0 ↦ ht (Fin.ext (by simpa [t0] using h0))
      rw [hin_neg, aryTreeFlow_internal_sum hd w hw ht0 t.2, neg_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hrest, show Fin.last L = ⟨L, Nat.lt_succ_self L⟩ from rfl] at hsig
  exact (by simpa only [neg_add_eq_zero] using hsig : w = _).symm

/-- Balanced partition of all flow-splitting tree leaves over `A` into opposing pairs
`(a_p, b_p)`, containing a same-stub zero-inflow pair whenever `A` is nonempty. -/
structure StubLeafMatching {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n d L k : ℕ} (A : Finset (CopyStub G β K M_n D_n)) (w : A → Fin k → ℤ) where
  /-- Number of matched leaf pairs. -/
  numPairs : ℕ
  /-- First member of each matched leaf pair. -/
  pairA : Fin numPairs → A × Fin ((d - 1) ^ L)
  /-- Second member of each matched leaf pair. -/
  pairB : Fin numPairs → A × Fin ((d - 1) ^ L)
  /-- Bijection enumerating all leaves via `Fin numPairs × Bool`. -/
  pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L)
  /-- On `false`, `pairEquiv` yields `pairA`. -/
  pairEquiv_false : ∀ p, pairEquiv (p, false) = pairA p
  /-- On `true`, `pairEquiv` yields `pairB`. -/
  pairEquiv_true : ∀ p, pairEquiv (p, true) = pairB p
  /-- Matched leaves have opposite tree inflows in every coordinate. -/
  inflow_eq_neg : ∀ p i,
    (∑ y : AryTreeVert d L,
      aryTreeFlow d L (w (pairA p).1) y ⟨⟨L, Nat.lt_succ_self L⟩, (pairA p).2⟩ i) =
    -(∑ y : AryTreeVert d L,
      aryTreeFlow d L (w (pairB p).1) y ⟨⟨L, Nat.lt_succ_self L⟩, (pairB p).2⟩ i)
  /-- Whenever `A` is nonempty, some pair pairs two zero-inflow leaves of the same stub. -/
  has_same_stub_zero_pair : A.Nonempty → ∃ p : Fin numPairs,
    (pairA p).1 = (pairB p).1 ∧
    (∀ i, (∑ y : AryTreeVert d L,
      aryTreeFlow d L (w (pairA p).1) y ⟨⟨L, Nat.lt_succ_self L⟩, (pairA p).2⟩ i) = 0)

private def boolProdEquivSum (α : Type*) : α × Bool ≃ α ⊕ α where
  toFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun a ↦ (a, false)) (fun a ↦ (a, true))
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  right_inv := by rintro (a | a) <;> rfl

private def finsetDisjUnionEquiv {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : ↥s ⊕ ↥t ≃ ↥(s ∪ t) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left t x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_right s y.2⟩)
  invFun z := if hz : z.1 ∈ s then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  left_inv := by
    rintro (x | y)
    · exact dite_eq_left x.2
    · exact dite_eq_right (Finset.disjoint_right.mp h y.2)
  right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl

private lemma sigma_mem_ext {ι α : Type*} {f : ι → Finset α} {i j : ι} {x : α}
    (hi : x ∈ f i) (hj : x ∈ f j) (heq : i = j) :
    (⟨i, ⟨x, hi⟩⟩ : Σ k, ↥(f k)) = ⟨j, ⟨x, hj⟩⟩ := by subst heq; rfl

private noncomputable def finsetBiUnionEquiv {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : ι → Finset α} (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    (Σ i : ι, ↥(f i)) ≃ ↥(Finset.univ.biUnion f) where
  toFun p := ⟨p.2.1, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.2⟩⟩
  invFun z := let h := Finset.mem_biUnion.mp z.2; ⟨h.choose, ⟨z.1, h.choose_spec.2⟩⟩
  left_inv := fun ⟨i, x, hx⟩ ↦ by
    dsimp only
    let h := Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
    exact sigma_mem_ext h.choose_spec.2 hx (by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj _ _ hne) h.choose_spec.2 hx)
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Existence of a balanced tree-leaf matching `StubLeafMatching A w` whenever `A.card` is even
and the integer root vectors `w s` satisfy `|(w s i)| ≤ M * D` and `∑ s, w s = 0`. -/
theorem exists_stubLeafMatching {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n : ℕ} {d : ℕ} (hd : 3 ≤ d) {k M D : ℕ} {L : ℕ}
    (hL : L = aryTreeDepth d k M D) (A : Finset (CopyStub G β K M_n D_n)) (hA : Even A.card)
    (w : A → Fin k → ℤ) (hw_bound : ∀ s i, (w s i).natAbs ≤ M * D)
    (hw_sum : ∀ i, ∑ s : A, w s i = 0) :
    Nonempty (StubLeafMatching (d := d) (L := L) A w) := by
  classical
  subst hL; let L := aryTreeDepth d k M D
  have hL_pos : 1 ≤ L := by have := two_le_aryTreeDepth d k M D; omega
  have hw_l1 : ∀ s : A, ∑ i : Fin k, (w s i).natAbs + 2 ≤ (d - 1) ^ L := fun s ↦ by
    have h1 : ∑ i : Fin k, (w s i).natAbs ≤ k * M * D :=
      (Finset.sum_le_sum fun i _ ↦ hw_bound s i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring)
    exact (Nat.add_le_add_right h1 2).trans (aryTreeDepth_bound hd k M D)
  let inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ := fun q i ↦
    ∑ y : AryTreeVert d L, aryTreeFlow d L (w q.1) y ⟨⟨L, Nat.lt_succ_self L⟩, q.2⟩ i
  by_cases hAne : A.Nonempty
  · have hleaf_cls : ∀ q : A × Fin ((d - 1) ^ L), (∀ i, inflow q i = 0) ∨
        ∃ i₀ : Fin k, (inflow q i₀ = 1 ∨ inflow q i₀ = -1) ∧ ∀ i, i ≠ i₀ → inflow q i = 0 :=
      fun q ↦ aryTreeFlow_leaf_unit_or_zero hd hL_pos (w q.1) (by have := hw_l1 q.1; omega) rfl
    let posLeaves (i : Fin k) := Finset.univ.filter fun q ↦ inflow q i = 1
    let negLeaves (i : Fin k) := Finset.univ.filter fun q ↦ inflow q i = -1
    let zeroLeaves := Finset.univ.filter fun q ↦ ∀ i, inflow q i = 0
    have hval : ∀ {c : ℤ}, (c = 1 ∨ c = -1) → ∀ {i₀ q}, inflow q i₀ = c →
        ∀ i, inflow q i = if i = i₀ then c else 0 := fun hc i₀ q hq i ↦ by
      rcases hleaf_cls q with hz | ⟨i₁, _, hoth⟩
      · have := hz i₀; rcases hc with rfl | rfl <;> omega
      · have hi0 : i₀ = i₁ := by_contra fun hne ↦ by
          have := hoth i₀ hne; rcases hc with rfl | rfl <;> omega
        subst hi0; split_ifs with h
        · exact h ▸ hq
        · exact hoth i h
    have hcard_eq : ∀ i : Fin k, (posLeaves i).card = (negLeaves i).card := fun i ↦ by
      have htot : (∑ q : A × Fin ((d - 1) ^ L), inflow q i) = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ s : A,
            (∑ idx : Fin ((d - 1) ^ L), inflow (s, idx) i) = w s i from fun s ↦ by
          simpa only [Finset.sum_apply, inflow] using
            congrFun (sum_leafInflow_eq_root hd hL_pos (w s) (by have := hw_l1 s; omega)) i,
          hw_sum i]
      have hterm : ∀ q, inflow q i = (if q ∈ posLeaves i then (1 : ℤ) else 0) -
          (if q ∈ negLeaves i then (1 : ℤ) else 0) := fun q ↦ by
        rcases hleaf_cls q with hz | ⟨i₀, hc, hoth⟩
        · simp [posLeaves, negLeaves, hz i]
        · by_cases hi : i = i₀
          · rcases hc with h1 | h1 <;> simp [posLeaves, negLeaves, hi, h1]
          · simp [posLeaves, negLeaves, hoth i hi]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at htot; omega
    obtain ⟨s₀, hs₀⟩ := hAne; let s₀' : A := ⟨s₀, hs₀⟩
    obtain ⟨idx₀, hidx₀, idx₁, hidx₁, hidx_ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le
      Nat.one_lt_two (aryTreeFlow_two_zero_leaves hd (w s₀') (hw_l1 s₀')))
    let q₀ : A × Fin ((d - 1) ^ L) := (s₀', idx₀); let q₁ : A × Fin ((d - 1) ^ L) := (s₀', idx₁)
    have hq₀_mem : q₀ ∈ zeroLeaves :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx₀).2⟩
    have hq₁_mem : q₁ ∈ zeroLeaves :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx₁).2⟩
    have hq_ne : q₀ ≠ q₁ := fun h ↦ hidx_ne (congrArg Prod.snd h)
    let restZero := zeroLeaves \ {q₀, q₁}
    have hdisj_pn : ∀ i : Fin k, Disjoint (posLeaves i) (negLeaves i) := fun i ↦
      Finset.disjoint_left.mpr fun q h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
    have hdisj_i : ∀ i j : Fin k, i ≠ j →
        Disjoint (posLeaves i ∪ negLeaves i) (posLeaves j ∪ negLeaves j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        have h1v : inflow q i ≠ 0 := by
          rcases Finset.mem_union.mp h1 with h | h <;> rw [Finset.mem_filter] at h <;> omega
        rcases Finset.mem_union.mp h2 with h | h
        · exact h1v (by simpa [hij] using hval (Or.inl rfl) (Finset.mem_filter.mp h).2 i)
        · exact h1v (by simpa [hij] using hval (Or.inr rfl) (Finset.mem_filter.mp h).2 i)
    have hpart_univ : (Finset.univ : Finset (A × Fin ((d - 1) ^ L))) =
        zeroLeaves ∪ Finset.univ.biUnion (fun i : Fin k ↦ posLeaves i ∪ negLeaves i) := by
      ext q; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
      rcases hleaf_cls q with hz | ⟨i₀, h1 | h1, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      · exact Or.inr ⟨i₀, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
      · exact Or.inr ⟨i₀, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
    have hdisj_z : Disjoint zeroLeaves
        (Finset.univ.biUnion (fun i : Fin k ↦ posLeaves i ∪ negLeaves i)) :=
      Finset.disjoint_left.mpr fun q hz hpn ↦ by
        rcases Finset.mem_biUnion.mp hpn with ⟨i, _, hi⟩
        have := (Finset.mem_filter.mp hz).2 i
        rcases Finset.mem_union.mp hi with hp | hn <;> rw [Finset.mem_filter] at * <;> omega
    have heven_z : Even zeroLeaves.card := by
      have hcard_univ : Fintype.card (A × Fin ((d - 1) ^ L)) =
          zeroLeaves.card + 2 * ∑ i : Fin k, (posLeaves i).card := by
        rw [← Finset.card_univ, hpart_univ, Finset.card_union_of_disjoint hdisj_z,
          Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_i i j hij), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_union_of_disjoint (hdisj_pn i), hcard_eq i]; omega
      obtain ⟨t, ht⟩ : Even (Fintype.card (A × Fin ((d - 1) ^ L))) := by
        rw [Fintype.card_prod, Fintype.card_coe]; exact hA.mul_right _
      exact ⟨t - ∑ i : Fin k, (posLeaves i).card, by omega⟩
    have hsub_two : ({q₀, q₁} : Finset (A × Fin ((d - 1) ^ L))) ⊆ zeroLeaves :=
      Finset.insert_subset_iff.mpr ⟨hq₀_mem, Finset.singleton_subset_iff.mpr hq₁_mem⟩
    let m₀ := restZero.card / 2
    have hm₀ : restZero.card = 2 * m₀ := by
      have hcr : restZero.card = zeroLeaves.card - 2 := by
        rw [Finset.card_sdiff_of_subset hsub_two, Finset.card_pair hq_ne]
      obtain ⟨t, ht⟩ := heven_z; omega
    let eTwo : Unit × Bool ≃ ↥({q₀, q₁} : Finset (A × Fin ((d - 1) ^ L))) :=
      { toFun := fun p ↦ if p.2 then ⟨q₁, by simp⟩ else ⟨q₀, by simp⟩
        invFun := fun q ↦ ((), decide (q.1 = q₁))
        left_inv := fun ⟨(), b⟩ ↦ by cases b <;> simp [hq_ne]
        right_inv := fun ⟨q, hq⟩ ↦ by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · simp [hq_ne]
          · simp [Finset.mem_singleton.mp hq] }
    let eRest : Fin m₀ × Bool ≃ restZero := (Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]; omega)).symm
    let eZero : (Unit ⊕ Fin m₀) × Bool ≃ ↥zeroLeaves :=
      (Equiv.sumProdDistrib Unit (Fin m₀) Bool).trans ((eTwo.sumCongr eRest).trans
        ((finsetDisjUnionEquiv Finset.disjoint_sdiff).trans
          (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_of_subset hsub_two])))
    let ePN (i : Fin k) : Fin (posLeaves i).card × Bool ≃ ↥(posLeaves i ∪ negLeaves i) :=
      (boolProdEquivSum _).trans (((posLeaves i).equivFin.symm.sumCongr
        ((negLeaves i).equivFin.trans (finCongr (hcard_eq i).symm)).symm).trans
        (finsetDisjUnionEquiv (hdisj_pn i)))
    let eAllPN := (Equiv.sigmaProdDistrib _ _).trans
      ((Equiv.sigmaCongrRight ePN).trans (finsetBiUnionEquiv hdisj_i))
    let I := (Unit ⊕ Fin m₀) ⊕ (Σ i : Fin k, Fin (posLeaves i).card)
    let eqv : Fin (Fintype.card I) × Bool ≃ A × Fin ((d - 1) ^ L) :=
      ((Fintype.equivFin I).symm.prodCongr (Equiv.refl Bool)).trans
        ((Equiv.sumProdDistrib _ _ _).trans ((eZero.sumCongr eAllPN).trans
          ((finsetDisjUnionEquiv hdisj_z).trans ((Equiv.subtypeEquivRight fun _ ↦ by
            rw [← hpart_univ]; simp).trans (Equiv.Set.univ _)))))
    have heqv_l : ∀ x b, eqv (Fintype.equivFin I (Sum.inl x), b) = (eZero (x, b)).1 :=
      fun _ _ ↦ by
        simp only [eqv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply, Equiv.symm_apply_apply]; rfl
    have heqv_r : ∀ i₀ j b, eqv (Fintype.equivFin I (Sum.inr ⟨i₀, j⟩), b) =
        (ePN i₀ (j, b)).1 := fun _ _ _ ↦ by
      simp only [eqv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Equiv.symm_apply_apply]; rfl
    have h0 : eqv (Fintype.equivFin I (Sum.inl (Sum.inl ())), false) = q₀ := by rw [heqv_l]; rfl
    have h1 : eqv (Fintype.equivFin I (Sum.inl (Sum.inl ())), true) = q₁ := by rw [heqv_l]; rfl
    refine ⟨{
      numPairs := Fintype.card I, pairA := fun p ↦ eqv (p, false), pairB := fun p ↦ eqv (p, true)
      pairEquiv := eqv, pairEquiv_false := fun _ ↦ rfl, pairEquiv_true := fun _ ↦ rfl
      inflow_eq_neg := fun p i ↦ ?_, has_same_stub_zero_pair := fun _ ↦ ?_ }⟩
    · change inflow (eqv (p, false)) i = -inflow (eqv (p, true)) i
      rcases hp : (Fintype.equivFin I).symm p with x | ⟨i₀, j⟩
      · have hp' : p = Fintype.equivFin I (Sum.inl x) := (Equiv.symm_apply_eq _).mp hp
        rw [hp', heqv_l, heqv_l]
        have h0' := (Finset.mem_filter.mp (eZero (x, false)).2).2 i
        have h1' := (Finset.mem_filter.mp (eZero (x, true)).2).2 i; omega
      · have hp' : p = Fintype.equivFin I (Sum.inr ⟨i₀, j⟩) := (Equiv.symm_apply_eq _).mp hp
        rw [hp', heqv_r, heqv_r]
        have hpos := (Finset.mem_filter.mp ((posLeaves i₀).equivFin.symm j).2).2
        have hneg := (Finset.mem_filter.mp (((negLeaves i₀).equivFin.trans
          (finCongr (hcard_eq i₀).symm)).symm j).2).2
        rw [show (ePN i₀ (j, false)).1 = ((posLeaves i₀).equivFin.symm j).1 from rfl,
          show (ePN i₀ (j, true)).1 = (((negLeaves i₀).equivFin.trans
            (finCongr (hcard_eq i₀).symm)).symm j).1 from rfl,
          hval (Or.inl rfl) hpos i, hval (Or.inr rfl) hneg i]
        split_ifs <;> ring
    · exact ⟨Fintype.equivFin I (Sum.inl (Sum.inl ())), by rw [h0, h1],
        fun i ↦ by rw [h0]; exact (Finset.mem_filter.mp hq₀_mem).2 i⟩
  · have hP_empty : IsEmpty (A × Fin ((d - 1) ^ L)) := ⟨fun p ↦ hAne ⟨p.1.1, p.1.2⟩⟩
    exact ⟨{
      numPairs := 0, pairA := fun p ↦ Fin.elim0 p, pairB := fun p ↦ Fin.elim0 p
      pairEquiv := ⟨fun p ↦ Fin.elim0 p.1, hP_empty.elim, fun p ↦ Fin.elim0 p.1, hP_empty.elim⟩
      pairEquiv_false := fun p ↦ Fin.elim0 p, pairEquiv_true := fun p ↦ Fin.elim0 p
      inflow_eq_neg := fun p _ ↦ Fin.elim0 p, has_same_stub_zero_pair := fun h ↦ absurd h hAne }⟩

end StubLeafMatchings

end Papers.arxiv_2512_17071
