module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2512_05300.TwoHopRouting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Expander Decomposition and Weak Expander Hierarchy (Section 3)

Unconditional formalization of directed cut-expander decomposition, directed weak flow-expander
decomposition (Theorem 3.2 / `thm:DirectedED`), and weak expander hierarchy construction
(Theorem 3.4 / `thm:ExpanderHierarchy`) under standard Lean axioms.

## Main definitions

* `edPsi`: cut-expansion parameter `ln 2 / (4 · ln(2 + 2 n² W))`.
* `edPhi`: flow-expansion parameter `edPsi n W / (36 · ln(1 + n) + 16)`.

## Main results

* `exists_cutExpanderDecomposition`: potential-function proof that every weighted digraph admits
  a cut-expander decomposition with `c(B) ≤ c(E*) / 2` and cut expansion `edPsi n W`.
* `exists_directedExpanderDecomposition`: unconditional proof of Theorem 3.2 (`thm:DirectedED`)
  with `φ = edPhi n W = Ω(1 / (log n · log(nW)))` and `c(B) ≤ c(E*) / 2`.
* `expanderHierarchy_of_edStep`: parametric proof of Theorem 3.4 (`thm:ExpanderHierarchy`) from
  any directed expander decomposition step, yielding `L ≤ ⌊log₂ c(E)⌋ + 1` levels.
* `exists_expanderHierarchy`: unconditional existence of a `φ`-expanding hierarchy with
  `L ≤ ⌊log₂ c(E)⌋ + 1` levels and `φ = edPhi n W`.
-/

public section

namespace Papers.arxiv_2512_05300

/-! ### Explicit Expansion Parameters -/

/-- Cut-expansion parameter `ψ(n, W) = ln 2 / (4 · ln(2 + 2 n² W))` achieved by the
potential-function cut-expander decomposition. -/
noncomputable def edPsi (n W : ℕ) : ℝ :=
  Real.log 2 / (4 * Real.log (2 + 2 * (n : ℝ) ^ 2 * (W : ℝ)))

/-- Flow-expansion parameter `φ(n, W) = ψ(n, W) / (36 · ln(1 + n) + 16)` achieved by combining
cut-expander decomposition with directed Leighton–Rao flow-cut duality and 2-hop routing. -/
noncomputable def edPhi (n W : ℕ) : ℝ :=
  edPsi n W / (36 * Real.log (1 + (n : ℝ)) + 16)

/-- Formula for `edPsi`. -/
theorem edPsi_eq (n W : ℕ) :
    edPsi n W = Real.log 2 / (4 * Real.log (2 + 2 * (n : ℝ) ^ 2 * (W : ℝ))) := by
  unfold edPsi; rfl

/-- Formula for `edPhi`. -/
theorem edPhi_eq (n W : ℕ) :
    edPhi n W = edPsi n W / (36 * Real.log (1 + (n : ℝ)) + 16) := by
  unfold edPhi; rfl

/-- `edPsi n W` is strictly positive for all `n, W : ℕ`. -/
theorem edPsi_pos (n W : ℕ) : 0 < edPsi n W := by
  rw [edPsi_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : (1 : ℝ) < 2 + 2 * (n : ℝ) ^ 2 * (W : ℝ) := by
    have hnn : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (W : ℝ) := by positivity
    linarith
  exact div_pos hlog2 (mul_pos (by norm_num) (Real.log_pos harg))

/-- `edPhi n W` is strictly positive for all `n, W : ℕ`. -/
theorem edPhi_pos (n W : ℕ) : 0 < edPhi n W := by
  rw [edPhi_eq]
  have hlogn : 0 ≤ Real.log (1 + (n : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  exact div_pos (edPsi_pos n W) (by linarith)

/-! ### SCC Refinement Helpers for Potential-Function Expander Decomposition -/

section PotentialED

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Any path in `D` whose endpoints belong to an SCC `C ∈ [D]` stays entirely inside `C`. -/
private theorem mem_scc_of_between {D : Digraph V} {C : Finset V} (hC : C ∈ sccs D)
    {u v z : V} (hu : u ∈ C) (hv : v ∈ C)
    (huz : Relation.ReflTransGen D.Adj u z) (hzv : Relation.ReflTransGen D.Adj z v) :
    z ∈ C := by
  have hEq : sccOf D u = C := sccOf_eq_of_mem_sccs hC hu
  rw [← hEq, mem_sccOf_iff]
  have hvu : Relation.ReflTransGen D.Adj v u :=
    ((mem_sccOf_iff D u v).mp (hEq.symm ▸ hv)).reach_symm
  exact (sameSCC_iff D u z).mpr ⟨huz, hzv.trans hvu⟩

/-- If every deleted edge in `F` has at least one endpoint outside an SCC `C` of `G \ B`, then
`C` remains an SCC of `G \ (B ∪ F)`. -/
private theorem scc_preserved_of_disjoint_cut {G : Digraph V} {B F : Finset (V × V)}
    {D : Finset V} (hD : D ∈ sccs (deleteEdges G B))
    (hdisj : ∀ e ∈ F, e.1 ∉ D ∨ e.2 ∉ D) {v : V} (hv : v ∈ D) :
    sccOf (deleteEdges G (B ∪ F)) v = D := by
  have hsub : sccOf (deleteEdges G (B ∪ F)) v ⊆ D := by
    rw [← sccOf_eq_of_mem_sccs hD hv]
    exact sccOf_deleteEdges_subset_of_subset G Finset.subset_union_left v
  refine Finset.Subset.antisymm hsub fun w hw ↦ ?_
  rw [mem_sccOf_iff]
  have hsame : SameSCC (deleteEdges G B) v w := by
    have := sccOf_eq_of_mem_sccs hD hv
    exact (mem_sccOf_iff _ v w).mp (this.symm ▸ hw)
  have hlift : ∀ {x y : V},
      Relation.ReflTransGen (deleteEdges G B).Adj x y →
      Relation.ReflTransGen (deleteEdges G B).Adj v x →
      Relation.ReflTransGen (deleteEdges G B).Adj y v →
      Relation.ReflTransGen (deleteEdges G (B ∪ F)).Adj x y := by
    intro x y hxy hvx hyv
    induction hxy with
    | refl => exact .refl
    | tail hxa hab ih =>
      rename_i a b
      have haD : a ∈ D := mem_scc_of_between hD hv hv (hvx.trans hxa)
        ((Relation.ReflTransGen.single hab).trans hyv)
      have hbD : b ∈ D := mem_scc_of_between hD hv hv
        (hvx.trans (hxa.tail hab)) hyv
      have hnotF : (a, b) ∉ F := fun hmem ↦ by
        rcases hdisj (a, b) hmem with h1 | h2
        · exact h1 haD
        · exact h2 hbD
      have hadj : (deleteEdges G (B ∪ F)).Adj a b := by
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨hab.1, by simp [Finset.mem_union, hab.2, hnotF]⟩
      exact (ih ((Relation.ReflTransGen.single hab).trans hyv)).tail hadj
  exact (sameSCC_iff _ v w).mpr
    ⟨hlift hsame.reach .refl hsame.reach_symm,
     hlift hsame.reach_symm hsame.reach .refl⟩

/-- If `F` cuts every edge of `G` from `S` to `C \ S` (or from `C \ S` to `S`), then no vertex in
`S` shares an SCC in `G \ (B ∪ F)` with any vertex in `C \ S`. -/
private theorem not_sameSCC_across_cut {G : Digraph V} {B F : Finset (V × V)}
    {C S : Finset V} (hC : C ∈ sccs (deleteEdges G B)) (hSC : S ⊆ C)
    (hcut : (∀ a ∈ S, ∀ b ∈ C \ S, G.Adj a b → (a, b) ∈ F) ∨
            (∀ a ∈ C \ S, ∀ b ∈ S, G.Adj a b → (a, b) ∈ F))
    {u w : V} (hu : u ∈ S) (hw : w ∈ C \ S) :
    ¬ SameSCC (deleteEdges G (B ∪ F)) u w := by
  intro hsame
  have hle : deleteEdges G (B ∪ F) ≤ deleteEdges G B :=
    deleteEdges_le_of_subset G Finset.subset_union_left
  have hstay : ∀ {a b : V} (P : V → Prop),
      (∀ x y, x ∈ C → y ∈ C → P x → ¬ P y → (deleteEdges G (B ∪ F)).Adj x y → False) →
      Relation.ReflTransGen (deleteEdges G (B ∪ F)).Adj a b →
      Relation.ReflTransGen (deleteEdges G B).Adj u a →
      Relation.ReflTransGen (deleteEdges G B).Adj b u →
      P a → P b := by
    intro a b P hblock hab hua hbu hPa
    induction hab with
    | refl => exact hPa
    | tail hax hxy ih =>
      rename_i x y
      have hxb : Relation.ReflTransGen (deleteEdges G B).Adj x u :=
        (Relation.ReflTransGen.single (hle hxy)).trans hbu
      have hPx : P x := ih hxb
      by_contra hPy
      have hxC : x ∈ C := mem_scc_of_between hC (hSC hu) (hSC hu)
        (hua.trans (Relation.ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ hax)) hxb
      have hyC : y ∈ C := mem_scc_of_between hC (hSC hu) (hSC hu)
        (hua.trans (Relation.ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ (hax.tail hxy))) hbu
      exact hblock x y hxC hyC hPx hPy hxy
  rcases hcut with hout | hin
  · have hwS : w ∈ S := hstay (fun x ↦ x ∈ S) (fun x y _ hyC hxS hyS hadj ↦ by
      rw [deleteEdges_adj] at hadj
      exact hadj.2 (Finset.mem_union_right B
        (hout x hxS y (Finset.mem_sdiff.mpr ⟨hyC, hyS⟩) hadj.1)))
      hsame.reach .refl
      (Relation.ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ hsame.reach_symm) hu
    exact (Finset.mem_sdiff.mp hw).2 hwS
  · have huCS : u ∉ S := hstay (fun x ↦ x ∉ S) (fun x y hxC _ hxNS hyNS hadj ↦ by
      rw [deleteEdges_adj] at hadj
      exact hadj.2 (Finset.mem_union_right B
        (hin x (Finset.mem_sdiff.mpr ⟨hxC, hxNS⟩) y (not_not.mp hyNS) hadj.1)))
      hsame.reach_symm
      (Relation.ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ hsame.reach) .refl
      (Finset.mem_sdiff.mp hw).2
    exact huCS hu

/-- Inside an SCC `C` of `D`, any nonempty proper split `(S, C \ S)` is crossed in both
directions by edges of `D` with both endpoints in `C`. -/
private theorem exists_crossing_edge_in_scc {D : Digraph V} {C S : Finset V}
    (hC : C ∈ sccs D) (hSC : S ⊆ C) (hSne : S.Nonempty) (hCSne : (C \ S).Nonempty) :
    ∃ a ∈ S, ∃ b ∈ C \ S, D.Adj a b := by
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨w, hw⟩ := hCSne
  have hsame : SameSCC D u w := by
    have hEq := sccOf_eq_of_mem_sccs hC (hSC hu)
    exact (mem_sccOf_iff D u w).mp (hEq.symm ▸ (Finset.mem_sdiff.mp hw).1)
  have hfind : ∀ {a b : V},
      Relation.ReflTransGen D.Adj a b →
      Relation.ReflTransGen D.Adj u a →
      Relation.ReflTransGen D.Adj b u →
      a ∈ S → b ∈ C \ S → ∃ x ∈ S, ∃ y ∈ C \ S, D.Adj x y := by
    intro a b hab hua hbu haS hbCS
    induction hab with
    | refl => exact absurd haS (Finset.mem_sdiff.mp hbCS).2
    | tail hax hxy ih =>
      rename_i x y
      by_cases hxS : x ∈ S
      · exact ⟨x, hxS, y, hbCS, hxy⟩
      · have hxC : x ∈ C := mem_scc_of_between hC (hSC hu) (hSC hu)
          (hua.trans hax) ((Relation.ReflTransGen.single hxy).trans hbu)
        exact ih ((Relation.ReflTransGen.single hxy).trans hbu)
          (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)
  exact hfind hsame.reach .refl hsame.reach_symm hu hw

/-- Sum of `G.vol E*` over all SCCs of `D` that lie inside `A` equals `G.vol E* A`, whenever `A`
is a union of SCCs of `D`. -/
private theorem sum_vol_sccs_filter_subset (G : WeightedDigraph V) (E_star : Finset (V × V))
    (D : Digraph V) {A : Finset V} (hclosed : ∀ v ∈ A, sccOf D v ⊆ A) :
    ∑ C ∈ (sccs D).filter (fun C ↦ C ⊆ A), G.vol E_star C = G.vol E_star A := by
  have hbi : ((sccs D).filter fun C ↦ C ⊆ A).biUnion id = A := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨C, ⟨_, hCA⟩, hvC⟩
      exact hCA hvC
    · intro hvA
      exact ⟨sccOf D v, ⟨sccOf_mem_sccs D v, hclosed v hvA⟩, self_mem_sccOf D v⟩
  have hdisj : Set.PairwiseDisjoint ((sccs D).filter fun C ↦ C ⊆ A : Set (Finset V)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
    obtain ⟨u, rfl⟩ := (mem_sccs_iff D C₁).mp hC₁.1
    obtain ⟨v, rfl⟩ := (mem_sccs_iff D C₂).mp hC₂.1
    exact sccOf_disjoint_of_ne D hne
  conv_rhs => rw [← hbi]
  simp only [WeightedDigraph.vol_eq_sum]
  rw [Finset.sum_biUnion hdisj]
  rfl

/-- **Cut-Expander Decomposition** (potential-function proof): for any weighted digraph `G` and
edge set `E* ⊆ E(G)`, there exists `B ⊆ E(G)` with `c(B) ≤ c(E*) / 2` such that every SCC
`C ∈ [G \ B]` induces a `ψ`-cut-expanding subdigraph `G[C]` with respect to `deg_{E*}`, where
`ψ = edPsi n W = ln 2 / (4 · ln(2 + 2 n² W))`. -/
theorem exists_cutExpanderDecomposition (G : WeightedDigraph V)
    {E_star : Finset (V × V)} (hE : E_star ⊆ G.edgeFinset) :
    ∃ B ⊆ G.edgeFinset,
      G.edgeWeight B ≤ G.edgeWeight E_star / 2 ∧
      ∀ C ∈ sccs (deleteEdges G.digraph B),
        IsCutExpanding (G.induced C) (fun v ↦ (G.deg E_star v.1 : ℝ))
          (edPsi (Fintype.card V) G.maxCap) := by
  let ψ : ℝ := edPsi (Fintype.card V) G.maxCap
  have hψ_pos : 0 < ψ := edPsi_pos (Fintype.card V) G.maxCap
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let φ : Finset V → ℝ := fun A ↦
    (G.vol E_star A : ℝ) * Real.log (max 1 (G.vol E_star A : ℝ))
  have hφ_nonneg : ∀ A : Finset V, 0 ≤ φ A := fun A ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _))
  let Φ : Finset (V × V) → ℝ := fun X ↦
    ∑ C ∈ sccs (deleteEdges G.digraph X), φ C
  have hΦ_nonneg : ∀ X, 0 ≤ Φ X := fun X ↦ Finset.sum_nonneg fun C _ ↦ hφ_nonneg C
  -- Main inductive loop: starting from any B ⊆ E(G), maintain c(B) + (ψ/ln 2) Φ(B) ≤ ...
  have hloop : ∀ (k : ℕ) (B : Finset (V × V)),
      B ⊆ G.edgeFinset →
      (G.edgeFinset \ B).card ≤ k →
      ∃ B' ⊆ G.edgeFinset,
        (G.edgeWeight B' : ℝ) + (ψ / Real.log 2) * Φ B' ≤
          (G.edgeWeight B : ℝ) + (ψ / Real.log 2) * Φ B ∧
        ∀ C ∈ sccs (deleteEdges G.digraph B'),
          IsCutExpanding (G.induced C) (fun v ↦ (G.deg E_star v.1 : ℝ)) ψ := by
    intro k
    induction k with
    | zero =>
      intro B hB hcard0
      have hEq : B = G.edgeFinset := by
        have hsd : G.edgeFinset \ B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
        exact Finset.Subset.antisymm hB (Finset.sdiff_eq_empty_iff_subset.mp hsd)
      refine ⟨B, hB, le_rfl, fun C hC ↦ ?_⟩
      refine ⟨hψ_pos, fun _ ↦ Nat.cast_nonneg _, fun S hS ↦ ?_⟩
      -- Every SCC in G \ E(G) is a singleton, so S = ∅ or S = univ
      obtain ⟨v, rfl⟩ := (mem_sccs_iff _ C).mp hC
      have hsing : sccOf (deleteEdges G.digraph B) v = {v} := by
        rw [hEq]; exact sccOf_deleteEdges_edgeFinset G v
      have hcard1 : Fintype.card { x : V // x ∈ sccOf (deleteEdges G.digraph B) v } = 1 := by
        rw [Fintype.card_coe, hsing, Finset.card_singleton]
      have hsub : Subsingleton { x : V // x ∈ sccOf (deleteEdges G.digraph B) v } :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      by_cases hS0 : S = ∅
      · simp [hS0]
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        obtain ⟨a, ha⟩ := hne
        have hSuniv : S = Finset.univ := by
          ext x; simp [Subsingleton.elim x a, ha]
        rw [hSuniv] at hS
        have htot0 : (∑ x : { x : V // x ∈ sccOf (deleteEdges G.digraph B) v },
            (G.deg E_star x.1 : ℝ)) = 0 := by
          have hnn : 0 ≤ ∑ x : { x : V // x ∈ sccOf (deleteEdges G.digraph B) v },
              (G.deg E_star x.1 : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith
        rw [hSuniv, htot0, mul_zero]
        exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | succ k ih =>
      intro B hB hcard
      by_cases hall : ∀ C ∈ sccs (deleteEdges G.digraph B),
          IsCutExpanding (G.induced C) (fun v ↦ (G.deg E_star v.1 : ℝ)) ψ
      · exact ⟨B, hB, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨C, hC, hnot⟩ := hall
        have hex : ∃ S : Finset { v : V // v ∈ C },
            (∑ v ∈ S, (G.deg E_star v.1 : ℝ)) ≤
              (∑ v : { v : V // v ∈ C }, (G.deg E_star v.1 : ℝ)) / 2 ∧
            min (((G.induced C).outCutSize S : ℝ)) (((G.induced C).inCutSize S : ℝ)) <
              ψ * ∑ v ∈ S, (G.deg E_star v.1 : ℝ) := by
          by_contra hno
          push Not at hno
          exact hnot ⟨hψ_pos, fun _ ↦ Nat.cast_nonneg _, hno⟩
        obtain ⟨S_sub, hS_half, hS_viol⟩ := hex
        let S : Finset V := S_sub.image Subtype.val
        have hSC : S ⊆ C := by
          intro x hx
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx
          exact hy
        have hvolS : (∑ v ∈ S_sub, (G.deg E_star v.1 : ℝ)) = (G.vol E_star S : ℝ) := by
          rw [WeightedDigraph.vol_eq_sum, Nat.cast_sum,
            Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        have hvolC : (∑ v : { v : V // v ∈ C }, (G.deg E_star v.1 : ℝ)) =
            (G.vol E_star C : ℝ) := by
          rw [WeightedDigraph.vol_eq_sum, Nat.cast_sum]
          exact Finset.sum_coe_sort C (fun v ↦ (G.deg E_star v : ℝ))
        rw [hvolS, hvolC] at hS_half
        rw [hvolS] at hS_viol
        have hvolS_pos : 0 < G.vol E_star S := by
          by_contra h0
          have hzero : G.vol E_star S = 0 := Nat.eq_zero_of_not_pos h0
          rw [hzero, Nat.cast_zero, mul_zero] at hS_viol
          have hnn : (0 : ℝ) ≤ min ((G.induced C).outCutSize S_sub : ℝ)
              ((G.induced C).inCutSize S_sub : ℝ) :=
            le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith
        have hvolC_split : G.vol E_star S + G.vol E_star (C \ S) = G.vol E_star C := by
          rw [← G.vol_union_of_disjoint E_star disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hSC]
        have hvolCS_pos : 0 < G.vol E_star (C \ S) := by
          have : (G.vol E_star S : ℝ) ≤ (G.vol E_star C : ℝ) / 2 := hS_half
          have h1 : 2 * G.vol E_star S ≤ G.vol E_star C := by
            have : (2 * G.vol E_star S : ℝ) ≤ (G.vol E_star C : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hSne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, WeightedDigraph.vol_eq_sum, Finset.sum_empty] at hvolS_pos
          omega
        have hCSne : (C \ S).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, WeightedDigraph.vol_eq_sum, Finset.sum_empty] at hvolCS_pos
          omega
        -- Lift the smaller of outCutSize/inCutSize of S_sub in G[C] to F ⊆ E(G)
        let F_out : Finset (V × V) := G.edgeFinset.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ C \ S
        let F_in : Finset (V × V) := G.edgeFinset.filter fun e ↦ e.1 ∈ C \ S ∧ e.2 ∈ S
        have hF_out_wt : G.edgeWeight F_out = (G.induced C).outCutSize S_sub := by
          rw [(G.induced C).outCutSize_eq, WeightedDigraph.edgeWeight_eq_sum,
            WeightedDigraph.edgeWeight_eq_sum]
          symm
          refine Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) ?_ ?_ ?_ ?_
          · intro e he
            rw [WeightedDigraph.mem_outEdges, WeightedDigraph.induced_adj] at he
            refine Finset.mem_filter.mpr ⟨(G.mem_edgeFinset _).mpr he.1,
              Finset.mem_image_of_mem _ he.2.1,
              Finset.mem_sdiff.mpr ⟨e.2.2, fun hmem ↦ ?_⟩⟩
            obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hmem
            exact he.2.2 ((Subtype.ext hyEq) ▸ hy)
          · intro e₁ _ e₂ _ h
            ext
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
          · intro e he
            simp only [F_out, Finset.mem_filter, WeightedDigraph.mem_edgeFinset,
              Finset.mem_sdiff] at he
            obtain ⟨⟨a, ha⟩, haS, haEq⟩ := Finset.mem_image.mp he.2.1
            refine ⟨(⟨a, ha⟩, ⟨e.2, he.2.2.1⟩), ?_, Prod.ext haEq rfl⟩
            rw [WeightedDigraph.mem_outEdges, WeightedDigraph.induced_adj]
            exact ⟨haEq.symm ▸ he.1, haS,
              fun hbS ↦ he.2.2.2 (Finset.mem_image_of_mem Subtype.val hbS)⟩
          · intro e _
            exact (G.induced_cap C e.1 e.2)
        have hF_in_wt : G.edgeWeight F_in = (G.induced C).inCutSize S_sub := by
          rw [(G.induced C).inCutSize_eq, WeightedDigraph.edgeWeight_eq_sum,
            WeightedDigraph.edgeWeight_eq_sum]
          symm
          refine Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) ?_ ?_ ?_ ?_
          · intro e he
            rw [WeightedDigraph.mem_inEdges, WeightedDigraph.induced_adj] at he
            refine Finset.mem_filter.mpr ⟨(G.mem_edgeFinset _).mpr he.1,
              Finset.mem_sdiff.mpr ⟨e.1.2, fun hmem ↦ ?_⟩,
              Finset.mem_image_of_mem _ he.2.2⟩
            obtain ⟨x, hx, hxEq⟩ := Finset.mem_image.mp hmem
            exact he.2.1 ((Subtype.ext hxEq) ▸ hx)
          · intro e₁ _ e₂ _ h
            ext
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
          · intro e he
            simp only [F_in, Finset.mem_filter, WeightedDigraph.mem_edgeFinset,
              Finset.mem_sdiff] at he
            obtain ⟨⟨b, hb⟩, hbS, hbEq⟩ := Finset.mem_image.mp he.2.2
            refine ⟨(⟨e.1, he.2.1.1⟩, ⟨b, hb⟩), ?_, Prod.ext rfl hbEq⟩
            rw [WeightedDigraph.mem_inEdges, WeightedDigraph.induced_adj]
            exact ⟨hbEq.symm ▸ he.1,
              fun haS ↦ he.2.1.2 (Finset.mem_image_of_mem Subtype.val haS), hbS⟩
          · intro e _
            exact (G.induced_cap C e.1 e.2)
        let F : Finset (V × V) :=
          if (G.induced C).outCutSize S_sub ≤ (G.induced C).inCutSize S_sub then F_out else F_in
        have hF_sub : F ⊆ G.edgeFinset := by
          dsimp only [F]; split_ifs <;> exact Finset.filter_subset _ _
        have hF_in_C : ∀ e ∈ F, e.1 ∈ C ∧ e.2 ∈ C := by
          intro e he
          dsimp only [F] at he
          split_ifs at he
          · simp only [F_out, Finset.mem_filter, Finset.mem_sdiff] at he
            exact ⟨hSC he.2.1, he.2.2.1⟩
          · simp only [F_in, Finset.mem_filter, Finset.mem_sdiff] at he
            exact ⟨he.2.1.1, hSC he.2.2⟩
        have hF_wt : (G.edgeWeight F : ℝ) < ψ * (G.vol E_star S : ℝ) := by
          have hmin : (G.edgeWeight F : ℝ) =
              min ((G.induced C).outCutSize S_sub : ℝ) ((G.induced C).inCutSize S_sub : ℝ) := by
            dsimp only [F]
            split_ifs with hle
            · rw [hF_out_wt, min_eq_left (Nat.cast_le.mpr hle)]
            · rw [hF_in_wt, min_eq_right (Nat.cast_le.mpr (le_of_not_ge hle))]
          rw [hmin]; exact hS_viol
        have hF_cut : (∀ a ∈ S, ∀ b ∈ C \ S, G.digraph.Adj a b → (a, b) ∈ F) ∨
            (∀ a ∈ C \ S, ∀ b ∈ S, G.digraph.Adj a b → (a, b) ∈ F) := by
          dsimp only [F]
          split_ifs
          · left
            intro a ha b hb hadj
            exact Finset.mem_filter.mpr ⟨(G.mem_edgeFinset _).mpr hadj, ha, hb⟩
          · right
            intro a ha b hb hadj
            exact Finset.mem_filter.mpr ⟨(G.mem_edgeFinset _).mpr hadj, ha, hb⟩
        -- Strict decrease in |E(G) \ B|
        have hnew_edge : ∃ e ∈ F, e ∈ G.edgeFinset ∧ e ∉ B := by
          rcases hF_cut with hout | hin
          · obtain ⟨a, ha, b, hb, hadj⟩ := exists_crossing_edge_in_scc hC hSC hSne hCSne
            rw [deleteEdges_adj] at hadj
            exact ⟨(a, b), hout a ha b hb hadj.1, (G.mem_edgeFinset _).mpr hadj.1, hadj.2⟩
          · have hCS_sub : C \ S ⊆ C := Finset.sdiff_subset
            have hCS_compl : C \ (C \ S) = S := Finset.sdiff_sdiff_eq_self hSC
            obtain ⟨a, ha, b, hb, hadj⟩ :=
              exists_crossing_edge_in_scc hC hCS_sub hCSne (hCS_compl.symm ▸ hSne)
            rw [hCS_compl] at hb
            rw [deleteEdges_adj] at hadj
            exact ⟨(a, b), hin a ha b hb hadj.1, (G.mem_edgeFinset _).mpr hadj.1, hadj.2⟩
        let B₁ : Finset (V × V) := B ∪ F
        have hB₁_sub : B₁ ⊆ G.edgeFinset := Finset.union_subset hB hF_sub
        have hcard_lt : (G.edgeFinset \ B₁).card < (G.edgeFinset \ B).card := by
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro e he
            simp only [Finset.mem_sdiff, B₁, Finset.mem_union, not_or] at he ⊢
            exact ⟨he.1, he.2.1⟩
          · intro hsub
            obtain ⟨e, heF, heG, heB⟩ := hnew_edge
            have := hsub (Finset.mem_sdiff.mpr ⟨heG, heB⟩)
            simp only [Finset.mem_sdiff, B₁, Finset.mem_union, not_or] at this
            exact this.2.2 heF
        -- Potential drop: Φ(B) - Φ(B₁) ≥ ln 2 · vol_{E*}(S)
        have hdrop : Real.log 2 * (G.vol E_star S : ℝ) ≤ Φ B - Φ B₁ := by
          let comps₁ := sccs (deleteEdges G.digraph B₁)
          let other := (sccs (deleteEdges G.digraph B)).erase C
          let inC := comps₁.filter fun D ↦ D ⊆ C
          have hpart : comps₁ = other ∪ inC := by
            ext D
            simp only [Finset.mem_union, other, Finset.mem_erase, inC, Finset.mem_filter, comps₁]
            constructor
            · intro hD
              obtain ⟨v, rfl⟩ := (mem_sccs_iff _ D).mp hD
              let D₀ := sccOf (deleteEdges G.digraph B) v
              have hD₀ : D₀ ∈ sccs (deleteEdges G.digraph B) := sccOf_mem_sccs _ v
              have hsubD : sccOf (deleteEdges G.digraph B₁) v ⊆ D₀ :=
                sccOf_deleteEdges_subset_of_subset G.digraph Finset.subset_union_left v
              by_cases hEqC : D₀ = C
              · right; exact ⟨hD, hEqC ▸ hsubD⟩
              · left
                have hdisj : Disjoint D₀ C := by
                  obtain ⟨u, rfl⟩ := (mem_sccs_iff _ C).mp hC
                  exact sccOf_disjoint_of_ne _ hEqC
                have hpres : sccOf (deleteEdges G.digraph B₁) v = D₀ :=
                  scc_preserved_of_disjoint_cut hD₀ (fun e he ↦ by
                    left; exact Finset.disjoint_right.mp hdisj (hF_in_C e he).1)
                    (self_mem_sccOf _ v)
                rw [hpres]; exact ⟨hEqC, hD₀⟩
            · rintro (⟨hne, hD₀⟩ | ⟨hD₁, _⟩)
              · obtain ⟨v, rfl⟩ := (mem_sccs_iff _ D).mp hD₀
                have hdisj : Disjoint (sccOf (deleteEdges G.digraph B) v) C := by
                  obtain ⟨u, rfl⟩ := (mem_sccs_iff _ C).mp hC
                  exact sccOf_disjoint_of_ne _ hne
                have hpres : sccOf (deleteEdges G.digraph B₁) v =
                    sccOf (deleteEdges G.digraph B) v :=
                  scc_preserved_of_disjoint_cut hD₀ (fun e he ↦ by
                    left; exact Finset.disjoint_right.mp hdisj (hF_in_C e he).1)
                    (self_mem_sccOf _ v)
                rw [← hpres]; exact sccOf_mem_sccs _ v
              · exact hD₁
          have hdisj_oi : Disjoint other inC := by
            rw [Finset.disjoint_left]
            intro D hDo hDi
            simp only [other, Finset.mem_erase] at hDo
            simp only [inC, Finset.mem_filter] at hDi
            obtain ⟨v, rfl⟩ := (mem_sccs_iff _ D).mp hDo.2
            have hvC : v ∈ C := hDi.2 (self_mem_sccOf _ v)
            exact hDo.1 (sccOf_eq_of_mem_sccs hC hvC)
          have hΦB : Φ B = φ C + ∑ D ∈ other, φ D := (Finset.add_sum_erase _ _ hC).symm
          have hΦB₁ : Φ B₁ = (∑ D ∈ other, φ D) + ∑ D ∈ inC, φ D := by
            change ∑ D ∈ comps₁, φ D = _
            rw [hpart, Finset.sum_union hdisj_oi]
          -- Every D ∈ inC lies either inside S or inside C \ S
          have hclosedS : ∀ v ∈ S, sccOf (deleteEdges G.digraph B₁) v ⊆ S := by
            intro v hv w hw
            have hsame := (mem_sccOf_iff _ v w).mp hw
            have hwC : w ∈ C := by
              have hsubv : sccOf (deleteEdges G.digraph B₁) v ⊆ C := by
                rw [← sccOf_eq_of_mem_sccs hC (hSC hv)]
                exact sccOf_deleteEdges_subset_of_subset G.digraph Finset.subset_union_left v
              exact hsubv hw
            by_contra hwS
            exact not_sameSCC_across_cut hC hSC hF_cut hv
              (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hsame
          have hclosedCS : ∀ v ∈ C \ S, sccOf (deleteEdges G.digraph B₁) v ⊆ C \ S := by
            intro v hv w hw
            have hsame := (mem_sccOf_iff _ v w).mp hw
            have hwC : w ∈ C := by
              have hsubv : sccOf (deleteEdges G.digraph B₁) v ⊆ C := by
                rw [← sccOf_eq_of_mem_sccs hC (Finset.mem_sdiff.mp hv).1]
                exact sccOf_deleteEdges_subset_of_subset G.digraph Finset.subset_union_left v
              exact hsubv hw
            refine Finset.mem_sdiff.mpr ⟨hwC, fun hwS ↦ ?_⟩
            exact not_sameSCC_across_cut hC hSC hF_cut hwS hv (sameSCC_symm hsame)
          let inS := comps₁.filter fun D ↦ D ⊆ S
          let inCS := comps₁.filter fun D ↦ D ⊆ C \ S
          have hinC_eq : inC = inS ∪ inCS := by
            ext D
            simp only [Finset.mem_union, inC, inS, inCS, Finset.mem_filter]
            constructor
            · rintro ⟨hD, hDC⟩
              obtain ⟨v, rfl⟩ := (mem_sccs_iff _ D).mp hD
              have hvC : v ∈ C := hDC (self_mem_sccOf _ v)
              by_cases hvS : v ∈ S
              · exact Or.inl ⟨hD, hclosedS v hvS⟩
              · exact Or.inr ⟨hD, hclosedCS v (Finset.mem_sdiff.mpr ⟨hvC, hvS⟩)⟩
            · rintro (⟨hD, hDS⟩ | ⟨hD, hDCS⟩)
              · exact ⟨hD, hDS.trans hSC⟩
              · exact ⟨hD, hDCS.trans Finset.sdiff_subset⟩
          have hdisj_S : Disjoint inS inCS := by
            rw [Finset.disjoint_left]
            intro D h1 h2
            simp only [inS, inCS, Finset.mem_filter] at h1 h2
            obtain ⟨v, rfl⟩ := (mem_sccs_iff _ D).mp h1.1
            have hv1 : v ∈ S := h1.2 (self_mem_sccOf _ v)
            have hv2 : v ∈ C \ S := h2.2 (self_mem_sccOf _ v)
            exact (Finset.mem_sdiff.mp hv2).2 hv1
          have hsumS_le : ∑ D ∈ inS, φ D ≤
              (G.vol E_star S : ℝ) * Real.log (G.vol E_star S : ℝ) := by
            have h1 : ∑ D ∈ inS, φ D ≤
                ∑ D ∈ inS, (G.vol E_star D : ℝ) * Real.log (G.vol E_star S : ℝ) := by
              refine Finset.sum_le_sum fun D hD ↦ ?_
              have hDS : D ⊆ S := (Finset.mem_filter.mp hD).2
              have hvol_le : (G.vol E_star D : ℝ) ≤ (G.vol E_star S : ℝ) :=
                Nat.cast_le.mpr (G.vol_mono_subset E_star hDS)
              have hS1 : (1 : ℝ) ≤ (G.vol E_star S : ℝ) := by exact_mod_cast hvolS_pos
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact Real.log_le_log (by positivity) (max_le hS1 hvol_le)
            have htot : (∑ D ∈ inS, (G.vol E_star D : ℝ)) = (G.vol E_star S : ℝ) := by
              rw [← Nat.cast_sum, sum_vol_sccs_filter_subset G E_star _ hclosedS]
            calc ∑ D ∈ inS, φ D
                ≤ ∑ D ∈ inS, (G.vol E_star D : ℝ) * Real.log (G.vol E_star S : ℝ) := h1
              _ = (∑ D ∈ inS, (G.vol E_star D : ℝ)) * Real.log (G.vol E_star S : ℝ) := by
                  rw [Finset.sum_mul]
              _ = (G.vol E_star S : ℝ) * Real.log (G.vol E_star S : ℝ) := by rw [htot]
          have hsumCS_le : ∑ D ∈ inCS, φ D ≤
              (G.vol E_star (C \ S) : ℝ) * Real.log (G.vol E_star C : ℝ) := by
            have h1 : ∑ D ∈ inCS, φ D ≤
                ∑ D ∈ inCS, (G.vol E_star D : ℝ) * Real.log (G.vol E_star C : ℝ) := by
              refine Finset.sum_le_sum fun D hD ↦ ?_
              have hDC : D ⊆ C := (Finset.mem_filter.mp hD).2.trans Finset.sdiff_subset
              have hvol_le : (G.vol E_star D : ℝ) ≤ (G.vol E_star C : ℝ) :=
                Nat.cast_le.mpr (G.vol_mono_subset E_star hDC)
              have hC1 : (1 : ℝ) ≤ (G.vol E_star C : ℝ) := by
                have : 1 ≤ G.vol E_star C := by omega
                exact_mod_cast this
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact Real.log_le_log (by positivity) (max_le hC1 hvol_le)
            have htot : (∑ D ∈ inCS, (G.vol E_star D : ℝ)) = (G.vol E_star (C \ S) : ℝ) := by
              rw [← Nat.cast_sum, sum_vol_sccs_filter_subset G E_star _ hclosedCS]
            calc ∑ D ∈ inCS, φ D
                ≤ ∑ D ∈ inCS, (G.vol E_star D : ℝ) * Real.log (G.vol E_star C : ℝ) := h1
              _ = (∑ D ∈ inCS, (G.vol E_star D : ℝ)) * Real.log (G.vol E_star C : ℝ) := by
                  rw [Finset.sum_mul]
              _ = (G.vol E_star (C \ S) : ℝ) * Real.log (G.vol E_star C : ℝ) := by rw [htot]
          have hφC_eq : φ C = (G.vol E_star C : ℝ) * Real.log (G.vol E_star C : ℝ) := by
            have hC1 : (1 : ℝ) ≤ (G.vol E_star C : ℝ) := by
              have : 1 ≤ G.vol E_star C := by omega
              exact_mod_cast this
            dsimp only [φ]
            rw [max_eq_right hC1]
          have hlog_diff : Real.log 2 ≤
              Real.log (G.vol E_star C : ℝ) - Real.log (G.vol E_star S : ℝ) := by
            have hS_posR : (0 : ℝ) < (G.vol E_star S : ℝ) := Nat.cast_pos.mpr hvolS_pos
            have hC_posR : (0 : ℝ) < (G.vol E_star C : ℝ) := by linarith
            rw [← Real.log_div (ne_of_gt hC_posR) (ne_of_gt hS_posR)]
            refine Real.log_le_log (by norm_num) ?_
            rw [le_div_iff₀ hS_posR]
            linarith
          have hsplitR : (G.vol E_star S : ℝ) + (G.vol E_star (C \ S) : ℝ) =
              (G.vol E_star C : ℝ) := by exact_mod_cast hvolC_split
          have hΦ_diff : Φ B - Φ B₁ = φ C - ∑ D ∈ inC, φ D := by
            rw [hΦB, hΦB₁]; ring
          have hinC_sum : ∑ D ∈ inC, φ D = (∑ D ∈ inS, φ D) + ∑ D ∈ inCS, φ D := by
            rw [hinC_eq, Finset.sum_union hdisj_S]
          have h1 : (G.vol E_star S : ℝ) *
                (Real.log (G.vol E_star C : ℝ) - Real.log (G.vol E_star S : ℝ)) ≤
              Φ B - Φ B₁ := by
            have hmul : (G.vol E_star C : ℝ) * Real.log (G.vol E_star C : ℝ) =
                (G.vol E_star S : ℝ) * Real.log (G.vol E_star C : ℝ) +
                (G.vol E_star (C \ S) : ℝ) * Real.log (G.vol E_star C : ℝ) := by
              rw [← hsplitR, add_mul]
            rw [hΦ_diff, hinC_sum, hφC_eq]
            linarith [hsumS_le, hsumCS_le, hmul]
          nlinarith [hlog_diff, show (0 : ℝ) ≤ (G.vol E_star S : ℝ) from Nat.cast_nonneg _]
        -- Combine edge weight increase with potential drop
        have hwt_inc : (G.edgeWeight B₁ : ℝ) ≤ (G.edgeWeight B : ℝ) + (G.edgeWeight F : ℝ) := by
          exact_mod_cast G.edgeWeight_union_le B F
        have hstep_inv : (G.edgeWeight B₁ : ℝ) + (ψ / Real.log 2) * Φ B₁ ≤
            (G.edgeWeight B : ℝ) + (ψ / Real.log 2) * Φ B := by
          have h1 : ψ * (G.vol E_star S : ℝ) ≤ (ψ / Real.log 2) * (Φ B - Φ B₁) := by
            have hEq : ψ * (G.vol E_star S : ℝ) =
                (ψ / Real.log 2) * (Real.log 2 * (G.vol E_star S : ℝ)) := by
              field_simp [ne_of_gt hlog2_pos]
            rw [hEq]
            exact mul_le_mul_of_nonneg_left hdrop
              (div_nonneg (le_of_lt hψ_pos) (le_of_lt hlog2_pos))
          linarith
        obtain ⟨B', hB'sub, hB'inv, hB'cut⟩ := ih B₁ hB₁_sub (by omega)
        exact ⟨B', hB'sub, hB'inv.trans hstep_inv, hB'cut⟩
  obtain ⟨B, hB_sub, hB_inv, hB_cut⟩ :=
    hloop (G.edgeFinset \ ∅).card ∅ (Finset.empty_subset _) le_rfl
  refine ⟨B, hB_sub, ?_, hB_cut⟩
  -- Bound Φ(∅) ≤ 2 c(E*) · ln(2 + 2 n² W)
  have hΦ0_le : Φ ∅ ≤ (2 * G.edgeWeight E_star : ℝ) *
      Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) := by
    have hsum_vol : ∑ C ∈ sccs (deleteEdges G.digraph ∅), G.vol E_star C =
        2 * G.edgeWeight E_star := by
      have h1 := sum_vol_sccs_filter_subset G E_star (deleteEdges G.digraph ∅)
        (A := Finset.univ) (fun _ _ ↦ Finset.subset_univ _)
      have hfilt : (sccs (deleteEdges G.digraph ∅)).filter (fun C ↦ C ⊆ Finset.univ) =
          sccs (deleteEdges G.digraph ∅) := Finset.filter_true_of_mem fun _ _ ↦ Finset.subset_univ _
      rw [hfilt, G.vol_univ E_star] at h1
      exact h1
    have hE_le : (G.edgeWeight E_star : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ) := by
      have h1 : G.edgeWeight E_star ≤ G.edgeWeight G.edgeFinset := G.edgeWeight_mono hE
      have h2 := h1.trans G.edgeWeight_edgeFinset_le
      have h2R : (G.edgeWeight E_star : ℝ) ≤
          (Fintype.card V : ℝ) * (Fintype.card V : ℝ) * (G.maxCap : ℝ) := by exact_mod_cast h2
      linarith [sq (Fintype.card V : ℝ)]
    have hper : ∀ C ∈ sccs (deleteEdges G.digraph ∅),
        φ C ≤ (G.vol E_star C : ℝ) *
          Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) := by
      intro C _
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hC_le : (G.vol E_star C : ℝ) ≤ (2 * G.edgeWeight E_star : ℝ) := by
        have h1 : G.vol E_star C ≤ G.vol E_star Finset.univ :=
          G.vol_mono_subset E_star (Finset.subset_univ C)
        rw [G.vol_univ E_star] at h1
        exact_mod_cast h1
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · have hnn : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ) := by positivity
        linarith
      · linarith
    calc Φ ∅ ≤ ∑ C ∈ sccs (deleteEdges G.digraph ∅), (G.vol E_star C : ℝ) *
            Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) :=
          Finset.sum_le_sum hper
      _ = (∑ C ∈ sccs (deleteEdges G.digraph ∅), (G.vol E_star C : ℝ)) *
            Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) := by
          rw [Finset.sum_mul]
      _ = (2 * G.edgeWeight E_star : ℝ) *
            Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) := by
          rw [← Nat.cast_sum, hsum_vol]; push_cast; rfl
  have hB_real : (G.edgeWeight B : ℝ) ≤ (G.edgeWeight E_star : ℝ) / 2 := by
    have hlog_pos : 0 < Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ)) := by
      refine Real.log_pos ?_
      have hnn : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ) := by positivity
      linarith
    have hcoeff : ψ / Real.log 2 =
        1 / (4 * Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ))) := by
      dsimp only [ψ]; rw [edPsi_eq]; field_simp [ne_of_gt hlog2_pos, ne_of_gt hlog_pos]
    have h0 : (G.edgeWeight ∅ : ℝ) = 0 := by simp
    have hB_le : (G.edgeWeight B : ℝ) ≤ (ψ / Real.log 2) * Φ ∅ := by
      have h1 : 0 ≤ (ψ / Real.log 2) * Φ B :=
        mul_nonneg (div_nonneg (le_of_lt hψ_pos) (le_of_lt hlog2_pos)) (hΦ_nonneg B)
      linarith
    calc (G.edgeWeight B : ℝ)
        ≤ (ψ / Real.log 2) * Φ ∅ := hB_le
      _ ≤ (ψ / Real.log 2) * ((2 * G.edgeWeight E_star : ℝ) *
            Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ))) :=
          mul_le_mul_of_nonneg_left hΦ0_le (div_nonneg (le_of_lt hψ_pos) (le_of_lt hlog2_pos))
      _ = (G.edgeWeight E_star : ℝ) / 2 := by
          rw [hcoeff]
          set Lval := Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (G.maxCap : ℝ))
          have hLne : Lval ≠ 0 := ne_of_gt hlog_pos
          field_simp [hLne]
          ring
  have h2B : 2 * G.edgeWeight B ≤ G.edgeWeight E_star := by
    have : (2 * G.edgeWeight B : ℝ) ≤ (G.edgeWeight E_star : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **Theorem 3.2 (`thm:DirectedED`, `main.tex:314–325`)**: unconditional directed weak
flow-expander decomposition under standard Lean axioms. For any weighted digraph `G` and terminal
edge set `E* ⊆ E(G)`, there exists `B ⊆ E(G)` such that `E*` is `[G \ B]`-component-constrained
`edPhi n W`-expanding in `G` and `c(B) ≤ c(E*) / 2`. -/
theorem exists_directedExpanderDecomposition (G : WeightedDigraph V)
    {E_star : Finset (V × V)} (hE : E_star ⊆ G.edgeFinset) :
    ∃ B ⊆ G.edgeFinset,
      IsFlowExpanding G E_star B (edPhi (Fintype.card V) G.maxCap) ∧
      G.edgeWeight B ≤ G.edgeWeight E_star / 2 := by
  obtain ⟨B, hB_sub, hB_wt, hB_cut⟩ := exists_cutExpanderDecomposition G hE
  refine ⟨B, hB_sub, ?_, hB_wt⟩
  rw [edPhi_eq]
  exact flowExpanding_of_scc_cutExpanding hB_cut (edPsi_pos (Fintype.card V) G.maxCap)

end PotentialED

/-! ### Weak Expander Hierarchy Construction (Theorem 3.4, `thm:ExpanderHierarchy`) -/

section HierarchyConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recursive halving loop constructing the list of hierarchy levels `E₁, E₂, …, E_L` from an
arbitrary directed expander decomposition step (Theorem 3.4 proof, `main.tex:340–365`). -/
private theorem build_levels_of_edStep (G : WeightedDigraph V) {φ : ℝ}
    (hstep : ∀ E_star ⊆ G.edgeFinset,
      ∃ B ⊆ G.edgeFinset, IsFlowExpanding G E_star B φ ∧ G.edgeWeight B ≤ G.edgeWeight E_star / 2) :
    ∀ (w : ℕ) (E_cur : Finset (V × V)),
      E_cur ⊆ G.edgeFinset →
      G.edgeWeight E_cur ≤ w →
      ∃ ls : List (Finset (V × V)),
        (E_cur = ∅ → ls = []) ∧
        (E_cur ≠ ∅ → ls.head? = some E_cur) ∧
        (∀ X ∈ ls, X ⊆ G.edgeFinset) ∧
        ls.length ≤ (if G.edgeWeight E_cur = 0 then 0 else Nat.log 2 (G.edgeWeight E_cur) + 1) ∧
        (∀ (i : ℕ) (hi : i < ls.length),
          IsFlowExpanding G ls[i] (if h : i + 1 < ls.length then ls[i + 1] else ∅) φ) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro E_cur hE hw
    by_cases hEmpty : E_cur = ∅
    · subst hEmpty
      refine ⟨[], fun _ ↦ rfl, fun h ↦ absurd rfl h, fun _ h ↦ by simp at h, by simp, ?_⟩
      intro i hi; simp at hi
    · have hwt_pos : 0 < G.edgeWeight E_cur := by
        by_contra h0
        exact hEmpty (G.eq_empty_of_edgeWeight_eq_zero hE (Nat.eq_zero_of_not_pos h0))
      obtain ⟨E_next, hEnext_sub, hexp, hhalf⟩ := hstep E_cur hE
      have hlt : G.edgeWeight E_next < w := by omega
      obtain ⟨rest, hrest_empty, hrest_head, hrest_sub, hrest_len, hrest_exp⟩ :=
        ih (G.edgeWeight E_next) hlt E_next hEnext_sub le_rfl
      refine ⟨E_cur :: rest, fun h ↦ absurd h hEmpty, fun _ ↦ rfl, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hXr
        · exact hE
        · exact hrest_sub X hXr
      · simp only [List.length_cons, Nat.ne_of_gt hwt_pos, ↓reduceIte]
        by_cases hwn : G.edgeWeight E_next = 0
        · simp only [hwn, ↓reduceIte] at hrest_len
          omega
        · simp only [hwn, ↓reduceIte] at hrest_len
          have hge2 : 2 ≤ G.edgeWeight E_cur := by omega
          have hlog_le : Nat.log 2 (G.edgeWeight E_next) ≤ Nat.log 2 (G.edgeWeight E_cur / 2) :=
            Nat.log_mono_right hhalf
          have hlog_div : Nat.log 2 (G.edgeWeight E_cur) =
              Nat.log 2 (G.edgeWeight E_cur / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) hge2
          omega
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          by_cases hrest_nil : rest = []
          · have hEnext_empty : E_next = ∅ := by
              by_contra hne
              have := hrest_head hne
              simp [hrest_nil] at this
            have hnotlt : ¬ (0 + 1 < (E_cur :: rest).length) := by simp [hrest_nil]
            simp only [hnotlt, ↓reduceDIte]
            exact hEnext_empty ▸ hexp
          · have hlt1 : 0 + 1 < (E_cur :: rest).length := by
              have : 0 < rest.length := List.length_pos_of_ne_nil hrest_nil
              simp; omega
            simp only [hlt1, ↓reduceDIte, List.getElem_cons_succ]
            have hEnext_ne : E_next ≠ ∅ := fun h ↦ hrest_nil (hrest_empty h)
            have hhead := hrest_head hEnext_ne
            have h0 : rest[0]'(List.length_pos_of_ne_nil hrest_nil) = E_next := by
              rw [List.head?_eq_some_head (hrest_nil)] at hhead
              have := Option.some.inj hhead
              simpa [List.head_eq_getElem_zero] using this
            rw [h0]
            exact hexp
        | succ j =>
          have hj : j < rest.length := by simpa using hi
          have h1 := hrest_exp j hj
          simp only [List.getElem_cons_succ]
          by_cases hj1 : j + 1 < rest.length
          · have hj1' : j + 1 + 1 < (E_cur :: rest).length := by simp; omega
            simp only [hj1', ↓reduceDIte]
            simpa [hj1] using h1
          · have hj1' : ¬ (j + 1 + 1 < (E_cur :: rest).length) := by simp; omega
            simp only [hj1', ↓reduceDIte]
            simpa [hj1] using h1

/-- **Theorem 3.4 (`thm:ExpanderHierarchy`, parametric form, `main.tex:336–365`)**: given any
directed expander decomposition step with expansion parameter `φ > 0` and cut halving
`c(B) ≤ c(E*) / 2`, iterative application produces an `L`-level `φ`-expanding hierarchy of `G`
with `L ≤ ⌊log₂ c(E(G))⌋ + 1` levels (and `L = 0` when `E(G) = ∅`). -/
theorem expanderHierarchy_of_edStep (G : WeightedDigraph V) {φ : ℝ} (hφ : 0 < φ)
    (hstep : ∀ E_star ⊆ G.edgeFinset,
      ∃ B ⊆ G.edgeFinset, IsFlowExpanding G E_star B φ ∧ G.edgeWeight B ≤ G.edgeWeight E_star / 2) :
    ∃ (L : ℕ) (H : ExpanderHierarchy G L),
      L ≤ Nat.log 2 (G.edgeWeight G.edgeFinset) + 1 ∧ H.IsExpanding φ := by
  obtain ⟨ls, hls_empty, hls_head, hls_sub, hls_len, hls_exp⟩ :=
    build_levels_of_edStep G hstep (G.edgeWeight G.edgeFinset) G.edgeFinset
      (Finset.Subset.refl _) le_rfl
  let H : ExpanderHierarchy G ls.length :=
    { level := fun i ↦ ls[i.1]
      level_subset := fun i ↦ hls_sub ls[i.1] (List.getElem_mem i.2)
      cover := fun e he ↦ by
        have hne : G.edgeFinset ≠ ∅ := Finset.ne_empty_of_mem he
        have hhead := hls_head hne
        have hpos : 0 < ls.length := by
          cases ls with
          | nil => simp at hhead
          | cons _ _ => simp
        refine ⟨⟨0, hpos⟩, ?_⟩
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos)] at hhead
        have h0 : ls[0] = G.edgeFinset := by
          have := Option.some.inj hhead
          simpa [List.head_eq_getElem_zero] using this
        exact h0.symm ▸ he }
  refine ⟨ls.length, H, ?_, ?_⟩
  · split_ifs at hls_len <;> omega
  · rw [ExpanderHierarchy.isExpanding_iff]
    refine ⟨hφ, fun i ↦ ?_⟩
    have hstep_i := hls_exp i.1 i.2
    have hsub_cut : (if h : i.1 + 1 < ls.length then ls[i.1 + 1] else ∅) ⊆
        H.aboveEdges (i.1 + 1) := by
      split_ifs with hi1
      · intro e he
        exact (H.mem_aboveEdges (i.1 + 1) e).mpr ⟨⟨i.1 + 1, hi1⟩, Nat.lt_succ_self (i.1 + 1), he⟩
      · exact Finset.empty_subset _
    exact hstep_i.mono_cut hsub_cut

/-- **Theorem 3.4 (`thm:ExpanderHierarchy`, unconditional form, `main.tex:336–365`)**: every
weighted digraph `G = (V, E, c)` admits a `φ`-expanding hierarchy with
`L ≤ ⌊log₂ c(E(G))⌋ + 1 ≤ ⌊log₂(n² W)⌋ + 1` levels and
`φ = edPhi n W = Ω(1 / (log n · log(nW)))`. -/
theorem exists_expanderHierarchy (G : WeightedDigraph V) :
    ∃ (L : ℕ) (H : ExpanderHierarchy G L),
      L ≤ Nat.log 2 (G.edgeWeight G.edgeFinset) + 1 ∧
      L ≤ Nat.log 2 (Fintype.card V * Fintype.card V * G.maxCap) + 1 ∧
      H.IsExpanding (edPhi (Fintype.card V) G.maxCap) := by
  obtain ⟨L, H, hL, hexp⟩ := expanderHierarchy_of_edStep G
    (edPhi_pos (Fintype.card V) G.maxCap)
    (fun E_star hE ↦ exists_directedExpanderDecomposition G hE)
  exact ⟨L, H, hL,
    hL.trans (Nat.add_le_add_right (Nat.log_mono_right G.edgeWeight_edgeFinset_le) 1), hexp⟩

/-- Unweighted specialization (`W = 1`): every loopless digraph `G` on `n` vertices admits a
`φ`-expanding hierarchy with `L ≤ ⌊log₂ |E(G)|⌋ + 1 ≤ ⌊log₂(n²)⌋ + 1` levels and
`φ = edPhi n 1 = Ω(1 / log² n)`. -/
theorem exists_expanderHierarchy_unweighted (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) :
    ∃ (L : ℕ) (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L),
      L ≤ Nat.log 2 ((WeightedDigraph.unweighted G hloop).edgeFinset.card) + 1 ∧
      L ≤ Nat.log 2 (Fintype.card V * Fintype.card V) + 1 ∧
      H.IsExpanding (edPhi (Fintype.card V) 1) := by
  obtain ⟨L, H, hL1, hL2, hexp⟩ :=
    exists_expanderHierarchy (WeightedDigraph.unweighted G hloop)
  rw [WeightedDigraph.unweighted_edgeWeight_eq_card G hloop (Finset.Subset.refl _)] at hL1
  rw [WeightedDigraph.unweighted_maxCap, mul_one] at hL2
  rw [WeightedDigraph.unweighted_maxCap] at hexp
  exact ⟨L, H, hL1, hL2, hexp⟩

end HierarchyConstruction

end Papers.arxiv_2512_05300
