module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03903.Basic
public import Papers.arxiv_2505_03903.Entropy
public import Papers.arxiv_2505_03903.PathEntropy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Concrete Three-Edge Alternating Path Forests and Entropy Examples

This module formalizes the two concrete edge-colored forests constructed as warm-up candidates for
bounding the homomorphism density of the three-edge alternating path `altPath 3`, together with
their exact vertex and edge counts, uniform covering homomorphisms onto `altPath 3`, glued entropy
distributions, and lower and upper homomorphism-density inequalities.

## Main declarations

- `H3FirstVert`, `h3FirstForest`, `h3FirstCoverHom`: the 12-vertex, 9-edge acyclic red/blue forest
  and its 3-fold column-projection covering homomorphism onto `altPath 3`.
- `homDensity_altPath_three_le_h3FirstForest`, `homCount_h3FirstForest`,
  `homCount_h3FirstForest_le`, `homDensity_h3FirstForest_le`: entropy lower bound, exact
  degree-sum formula, and AM-GM upper bounds for `h3FirstForest`.
- `H3SecondVert`, `h3SecondForest`, `h3SecondCoverHom`: the 28-vertex, 21-edge acyclic red/blue
  forest and its 7-fold column-projection covering homomorphism onto `altPath 3`.
- `entropy2_uniform_altPath_three`, `exists_h3SecondForest_pmf_entropy2`: uniform path entropy
  identity and existence of a homomorphism-supported distribution on `H3SecondVert → W` with
  seven times the uniform `altPath 3` entropy.
- `homCount_altPath_three_pow_seven_le`, `homDensity_altPath_three_le_h3SecondForest`,
  `homCount_h3SecondForest`, `homDensity_h3SecondForest_le`: homomorphism count and density bounds
  for `h3SecondForest`.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`,
`arXiv:2505.03903`):
- `\label{fig:H3}` and Section 2 (`\label{sec:sketch}`, lines 147–257,
  `\label{eq:HP}` for `k = 1`): `H3FirstVert`, `h3FirstForest`, `h3FirstCoverHom`,
  `homDensity_altPath_three_le_h3FirstForest`, `homCount_h3FirstForest`,
  `homCount_h3FirstForest_le`, `homDensity_h3FirstForest_le`, `H3SecondVert`, `h3SecondForest`,
  `h3SecondCoverHom`, `homDensity_h3SecondForest_le`.
- `\label{ex:entropyEx}` (`\label{eq:unifEx}`,
  lines 554–580): `entropy2_uniform_altPath_three`, `exists_h3SecondForest_pmf_entropy2`,
  `homCount_altPath_three_pow_seven_le`, `homDensity_altPath_three_le_h3SecondForest`.

All results in this module are proved under **standard Lean axioms**.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2505_03903

/-! ### Shared construction helper for disjoint red and blue simple graphs -/

private def mkEdgeColoredGraph {V : Type*} (R B : SimpleGraph V) [DecidableRel R.Adj] :
    EdgeColoredGraph V where
  graph := R ⊔ B
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ => if R.Adj u v then EdgeColor.red else EdgeColor.blue)
    (fun u v _ => by simp [R.adj_comm])

private theorem mkEdgeColoredGraph_redGraph {V : Type*} {R B : SimpleGraph V}
    [DecidableRel R.Adj] :
    (mkEdgeColoredGraph R B).redGraph = R := by
  ext u v
  rw [EdgeColoredGraph.redGraph_adj]
  constructor
  · rintro ⟨_, hc⟩
    change (if R.Adj u v then EdgeColor.red else EdgeColor.blue) = EdgeColor.red at hc
    split_ifs at hc with hr
    exact hr
  · intro hr
    refine ⟨Or.inl hr, ?_⟩
    change (if R.Adj u v then EdgeColor.red else EdgeColor.blue) = EdgeColor.red
    simp [hr]

private theorem mkEdgeColoredGraph_blueGraph {V : Type*} {R B : SimpleGraph V}
    [DecidableRel R.Adj] (hdisj : Disjoint R B) :
    (mkEdgeColoredGraph R B).blueGraph = B := by
  ext u v
  rw [EdgeColoredGraph.blueGraph_adj]
  constructor
  · rintro ⟨hadj, hc⟩
    change (if R.Adj u v then EdgeColor.red else EdgeColor.blue) = EdgeColor.blue at hc
    split_ifs at hc with hr
    rcases hadj with hr' | hb
    · exact False.elim (hr hr')
    · exact hb
  · intro hb
    have hnr : ¬ R.Adj u v := fun hr => SimpleGraph.disjoint_left.mp hdisj u v hr hb
    refine ⟨Or.inr hb, ?_⟩
    change (if R.Adj u v then EdgeColor.red else EdgeColor.blue) = EdgeColor.blue
    simp [hnr]

private def altPathThreeEdgeIdx (e : (altPath 3).graph.edgeSet) : Fin 3 :=
  ⟨e.1.lift ⟨fun u v => min u.val v.val, fun _ _ => min_comm _ _⟩, by
    rcases e with ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    change (altPath 3).graph.Adj u v at he
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    dsimp only [Sym2.lift_mk]
    rcases altPath_adj.mp he with huv | hvu <;> omega⟩

private lemma altPathThreeEdgeIdx_spec (e : (altPath 3).graph.edgeSet) :
    s((altPathThreeEdgeIdx e).castSucc, (altPathThreeEdgeIdx e).succ) = e.1 := by
  rcases e with ⟨e, he⟩
  revert he
  induction e using Sym2.ind with | _ u v =>
  intro he
  change (altPath 3).graph.Adj u v at he
  rcases altPath_adj.mp he with huv | hvu
  · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
    have h1 : (altPathThreeEdgeIdx ⟨s(u, v), he⟩).castSucc = u :=
      Fin.ext (by change min u.val v.val = u.val; exact hmin)
    have h2 : (altPathThreeEdgeIdx ⟨s(u, v), he⟩).succ = v :=
      Fin.ext (by change min u.val v.val + 1 = v.val; rw [hmin, huv])
    rw [h1, h2]
  · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
    have h1 : (altPathThreeEdgeIdx ⟨s(u, v), he⟩).castSucc = v :=
      Fin.ext (by change min u.val v.val = v.val; exact hmin)
    have h2 : (altPathThreeEdgeIdx ⟨s(u, v), he⟩).succ = u :=
      Fin.ext (by change min u.val v.val + 1 = u.val; rw [hmin, hvu])
    rw [h1, h2, Sym2.eq_swap]

private lemma sym2_castSucc_succ_inj {m : ℕ} {i j : Fin m}
    (h : s(i.castSucc, i.succ) = s(j.castSucc, j.succ)) : i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_inj.mp h1
  · have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

/-! ### First 12-vertex forest candidate for the 3-edge alternating path -/

/-- Vertex type of the 12-vertex red/blue forest candidate for `altPath 3`, consisting of a base
path `v0, v1, v2, v3`, four pendant red leaves `x11, x12, x21, x22`, two pendant blue leaves
`x'1, x'2`, and two isolated vertices `w1, w2`. -/
inductive H3FirstVert : Type
  | v0 | v1 | v2 | v3
  | x11 | x12 | x21 | x22
  | x'1 | x'2
  | w1 | w2
  deriving DecidableEq, Repr

private def h3FirstVertCoverEquiv : Fin 3 × Fin 4 ≃ H3FirstVert where
  toFun
    | (0, 0) => .v0 | (1, 0) => .x11 | (2, 0) => .x12
    | (0, 1) => .v1 | (1, 1) => .x'2 | (2, 1) => .w1
    | (0, 2) => .v2 | (1, 2) => .x'1 | (2, 2) => .w2
    | (0, 3) => .v3 | (1, 3) => .x21 | (2, 3) => .x22
  invFun
    | .v0 => (0, 0) | .x11 => (1, 0) | .x12 => (2, 0)
    | .v1 => (0, 1) | .x'2 => (1, 1) | .w1 => (2, 1)
    | .v2 => (0, 2) | .x'1 => (1, 2) | .w2 => (2, 2)
    | .v3 => (0, 3) | .x21 => (1, 3) | .x22 => (2, 3)
  left_inv := by rintro ⟨c, v⟩; fin_cases c <;> fin_cases v <;> rfl
  right_inv u := by cases u <;> rfl

instance instFiniteH3FirstVert : Finite H3FirstVert :=
  Finite.of_equiv (Fin 3 × Fin 4) h3FirstVertCoverEquiv

noncomputable instance instFintypeH3FirstVert : Fintype H3FirstVert :=
  Fintype.ofFinite H3FirstVert

instance instNonemptyH3FirstVert : Nonempty H3FirstVert := ⟨.v0⟩

/-- The first forest candidate has 12 vertices. -/
@[simp]
theorem card_h3FirstVert : Fintype.card H3FirstVert = 12 := by
  rw [Fintype.card_congr h3FirstVertCoverEquiv.symm]
  decide

private def h3FirstRedDir : H3FirstVert → H3FirstVert → Bool
  | .v0, .v1 | .v2, .v3 | .v1, .x11 | .v1, .x12 | .v2, .x21 | .v2, .x22 => true
  | _, _ => false

private def h3FirstBlueDir : H3FirstVert → H3FirstVert → Bool
  | .v1, .v2 | .v1, .x'1 | .v2, .x'2 => true
  | _, _ => false

private def h3FirstRedGraph : SimpleGraph H3FirstVert where
  Adj u v := h3FirstRedDir u v = true ∨ h3FirstRedDir v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by cases u <;> decide⟩

private instance : DecidableRel h3FirstRedGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3FirstRedDir u v = true ∨ h3FirstRedDir v u = true))

private def h3FirstBlueGraph : SimpleGraph H3FirstVert where
  Adj u v := h3FirstBlueDir u v = true ∨ h3FirstBlueDir v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by cases u <;> decide⟩

private instance : DecidableRel h3FirstBlueGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3FirstBlueDir u v = true ∨ h3FirstBlueDir v u = true))

private theorem disjoint_h3FirstRed_blue : Disjoint h3FirstRedGraph h3FirstBlueGraph := by
  rw [SimpleGraph.disjoint_left]
  intro u v hr hb
  revert hr hb
  cases u <;> cases v <;> decide

/-- The 12-vertex, 9-edge red/blue forest candidate for `altPath 3`. -/
def h3FirstForest : EdgeColoredGraph H3FirstVert :=
  mkEdgeColoredGraph h3FirstRedGraph h3FirstBlueGraph

private instance : DecidableRel h3FirstForest.graph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3FirstRedGraph.Adj u v ∨ h3FirstBlueGraph.Adj u v))

private theorem h3FirstForest_redGraph_eq : h3FirstForest.redGraph = h3FirstRedGraph :=
  mkEdgeColoredGraph_redGraph

private theorem h3FirstForest_blueGraph_eq : h3FirstForest.blueGraph = h3FirstBlueGraph :=
  mkEdgeColoredGraph_blueGraph disjoint_h3FirstRed_blue

private def h3FirstRank : H3FirstVert → ℕ
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  | _ => 4

/-- The underlying simple graph of `h3FirstForest` is acyclic. -/
theorem h3FirstForest_isAcyclic : h3FirstForest.graph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq h3FirstRank fun v u w hu hw hfu hfw => ?_
  revert hu hw hfu hfw
  cases v <;> cases u <;> cases w <;> decide

private def h3FirstCoverFun : H3FirstVert → Fin 4
  | .v0 | .x11 | .x12 => 0
  | .v1 | .x'2 | .w1 => 1
  | .v2 | .x'1 | .w2 => 2
  | .v3 | .x21 | .x22 => 3

/-- The 3-fold column-projection homomorphism from `h3FirstForest` onto `altPath 3`. -/
def h3FirstCoverHom : ColoredHom h3FirstForest (altPath 3) :=
  (ColoredHom.equivSubtype h3FirstForest (altPath 3)).symm
    ⟨h3FirstCoverFun, fun u v => by
      rw [h3FirstForest_redGraph_eq, h3FirstForest_blueGraph_eq]
      constructor
      · intro hr
        rw [altPath_redGraph_adj]
        revert hr
        cases u <;> cases v <;> decide
      · intro hb
        rw [altPath_blueGraph_adj]
        revert hb
        cases u <;> cases v <;> decide⟩

private lemma h3FirstCoverHom_apply (u : H3FirstVert) :
    h3FirstCoverHom u = h3FirstCoverFun u :=
  rfl

/-- Every vertex of `altPath 3` is covered 3 times by `h3FirstCoverHom`. -/
theorem coversVertexTimes_h3FirstCoverHom (v : Fin 4) :
    coversVertexTimes h3FirstCoverHom v 3 := by
  rw [coversVertexTimes_def]
  have hproj : ∀ p : Fin 3 × Fin 4, h3FirstCoverHom (h3FirstVertCoverEquiv p) = p.2 := by
    rintro ⟨c, i⟩; rw [h3FirstCoverHom_apply]; fin_cases c <;> fin_cases i <;> rfl
  have hfib : {p : Fin 3 × Fin 4 // p.2 = v} ≃ {u : H3FirstVert // h3FirstCoverHom u = v} :=
    Equiv.subtypeEquiv h3FirstVertCoverEquiv fun p => by rw [hproj]
  have hfin3 : Fin 3 ≃ {p : Fin 3 × Fin 4 // p.2 = v} :=
    { toFun := fun c => ⟨(c, v), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin3.trans hfib), Nat.card_fin]

private def h3FirstEdgeOfCover : Fin 3 × Fin 3 → h3FirstForest.graph.edgeSet
  | (0, 0) => ⟨s(.v0, .v1), Or.inl (Or.inl rfl)⟩
  | (1, 0) => ⟨s(.v1, .x11), Or.inl (Or.inl rfl)⟩
  | (2, 0) => ⟨s(.v1, .x12), Or.inl (Or.inl rfl)⟩
  | (0, 1) => ⟨s(.v1, .v2), Or.inr (Or.inl rfl)⟩
  | (1, 1) => ⟨s(.v1, .x'1), Or.inr (Or.inl rfl)⟩
  | (2, 1) => ⟨s(.v2, .x'2), Or.inr (Or.inl rfl)⟩
  | (0, 2) => ⟨s(.v2, .v3), Or.inl (Or.inl rfl)⟩
  | (1, 2) => ⟨s(.v2, .x21), Or.inl (Or.inl rfl)⟩
  | (2, 2) => ⟨s(.v2, .x22), Or.inl (Or.inl rfl)⟩

private theorem h3FirstEdgeOfCover_bijective : Function.Bijective h3FirstEdgeOfCover := by
  constructor
  · rintro ⟨c1, i1⟩ ⟨c2, i2⟩ h
    revert h
    fin_cases c1 <;> fin_cases i1 <;> fin_cases c2 <;> fin_cases i2 <;> decide
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    have hex : ∃ c i : Fin 3, (h3FirstEdgeOfCover (c, i)).1 = s(u, v) := by
      revert he
      cases u <;> cases v <;> decide
    obtain ⟨c, i, hci⟩ := hex
    exact ⟨(c, i), Subtype.ext hci⟩

/-- Every edge of `altPath 3` is covered 3 times by `h3FirstCoverHom`. -/
theorem coversEdgeTimes_h3FirstCoverHom (e : (altPath 3).graph.edgeSet) :
    coversEdgeTimes h3FirstCoverHom e 3 := by
  rw [coversEdgeTimes_def]
  let eqE := Equiv.ofBijective h3FirstEdgeOfCover h3FirstEdgeOfCover_bijective
  let i₀ := altPathThreeEdgeIdx e
  have hi₀ : s(i₀.castSucc, i₀.succ) = e.1 := altPathThreeEdgeIdx_spec e
  have hmap : ∀ p : Fin 3 × Fin 3,
      Sym2.map h3FirstCoverHom (eqE p).1 = s(p.2.castSucc, p.2.succ) := by
    rintro ⟨c, i⟩
    change Sym2.map h3FirstCoverFun (h3FirstEdgeOfCover (c, i)).1 = s(i.castSucc, i.succ)
    fin_cases c <;> fin_cases i <;> decide
  have hiff : ∀ p : Fin 3 × Fin 3, Sym2.map h3FirstCoverHom (eqE p).1 = e.1 ↔ p.2 = i₀ := by
    intro p
    rw [hmap p, ← hi₀]
    exact ⟨sym2_castSucc_succ_inj, fun h => by rw [h]⟩
  have hfib : {p : Fin 3 × Fin 3 // p.2 = i₀} ≃
      {e' : h3FirstForest.graph.edgeSet // Sym2.map h3FirstCoverHom e'.1 = e.1} :=
    Equiv.subtypeEquiv eqE fun p => (hiff p).symm
  have hfin3 : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.2 = i₀} :=
    { toFun := fun c => ⟨(c, i₀), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin3.trans hfib), Nat.card_fin]

/-- `h3FirstForest` has 6 red edges. -/
@[simp]
theorem h3FirstForest_redEdgeCount : h3FirstForest.redEdgeCount = 6 := by
  have h := redEdgeCount_eq_mul_of_coversEdgeTimes coversEdgeTimes_h3FirstCoverHom
  have hp : (altPath 3).redEdgeCount = 2 := altPath_redEdgeCount_odd 1
  omega

/-- `h3FirstForest` has 3 blue edges. -/
@[simp]
theorem h3FirstForest_blueEdgeCount : h3FirstForest.blueEdgeCount = 3 := by
  have h := blueEdgeCount_eq_mul_of_coversEdgeTimes coversEdgeTimes_h3FirstCoverHom
  have hp : (altPath 3).blueEdgeCount = 1 := altPath_blueEdgeCount_odd 1
  omega

/-- `h3FirstForest` has 9 edges in total. -/
@[simp]
theorem h3FirstForest_edgeCount : h3FirstForest.edgeCount = 9 := by
  rw [EdgeColoredGraph.edgeCount_eq_red_add_blue, h3FirstForest_redEdgeCount,
    h3FirstForest_blueEdgeCount]

/-- Homomorphism count lower bound `homCount (altPath 3) G ^ 3 ≤ homCount h3FirstForest G`. -/
theorem homCount_altPath_three_pow_three_le {W : Type*} [Finite W] (G : EdgeColoredGraph W) :
    homCount (altPath 3) G ^ 3 ≤ homCount h3FirstForest G :=
  homCount_altPath_pow_le_of_covers h3FirstForest h3FirstForest_isAcyclic (by omega) G
    h3FirstCoverHom 3 coversVertexTimes_h3FirstCoverHom coversEdgeTimes_h3FirstCoverHom

/-- Entropy-derived homomorphism-density lower bound relating `altPath 3` and `h3FirstForest`. -/
theorem homDensity_altPath_three_le_h3FirstForest {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G ^ (1 / 3 : ℝ) ≤ homDensity h3FirstForest G ^ (1 / 9 : ℝ) := by
  have h := homDensity_altPath_le_of_covers_mul h3FirstForest h3FirstForest_isAcyclic
    (by omega : 1 ≤ 3) G h3FirstCoverHom 3
    coversVertexTimes_h3FirstCoverHom coversEdgeTimes_h3FirstCoverHom
  simpa [altPath_edgeCount, h3FirstForest_edgeCount] using h

private def h3FirstPathEmb : ColoredHom (altPath 3) h3FirstForest :=
  (ColoredHom.equivSubtype (altPath 3) h3FirstForest).symm
    ⟨fun
      | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3,
    fun u v => by
      rw [h3FirstForest_redGraph_eq, h3FirstForest_blueGraph_eq]
      constructor
      · intro hr
        rw [altPath_redGraph_adj] at hr
        revert hr
        fin_cases u <;> fin_cases v <;> decide
      · intro hb
        rw [altPath_blueGraph_adj] at hb
        revert hb
        fin_cases u <;> fin_cases v <;> decide⟩

private def homH3FirstEquiv {W : Type*} (G : EdgeColoredGraph W) :
    ColoredHom h3FirstForest G ≃
      Σ f : ColoredHom (altPath 3) G,
        (Fin 2 → W) ×
        (Fin 2 → G.redGraph.neighborSet (f 1)) ×
        G.blueGraph.neighborSet (f 1) ×
        (Fin 2 → G.redGraph.neighborSet (f 2)) ×
        G.blueGraph.neighborSet (f 2) where
  toFun h :=
    let f := h.comp h3FirstPathEmb
    have hr11 : G.redGraph.Adj (f 1) (h .x11) :=
      h.map_red_adj (by rw [h3FirstForest_redGraph_eq]; decide)
    have hr12 : G.redGraph.Adj (f 1) (h .x12) :=
      h.map_red_adj (by rw [h3FirstForest_redGraph_eq]; decide)
    have hb1 : G.blueGraph.Adj (f 1) (h .x'1) :=
      h.map_blue_adj (by rw [h3FirstForest_blueGraph_eq]; decide)
    have hr21 : G.redGraph.Adj (f 2) (h .x21) :=
      h.map_red_adj (by rw [h3FirstForest_redGraph_eq]; decide)
    have hr22 : G.redGraph.Adj (f 2) (h .x22) :=
      h.map_red_adj (by rw [h3FirstForest_redGraph_eq]; decide)
    have hb2 : G.blueGraph.Adj (f 2) (h .x'2) :=
      h.map_blue_adj (by rw [h3FirstForest_blueGraph_eq]; decide)
    ⟨f,
      (fun | 0 => h .w1 | 1 => h .w2),
      (fun | 0 => ⟨h .x11, hr11⟩ | 1 => ⟨h .x12, hr12⟩),
      ⟨h .x'1, hb1⟩,
      (fun | 0 => ⟨h .x21, hr21⟩ | 1 => ⟨h .x22, hr22⟩),
      ⟨h .x'2, hb2⟩⟩
  invFun p :=
    let f := p.1
    let w := p.2.1
    let r1 := p.2.2.1
    let b1 := p.2.2.2.1
    let r2 := p.2.2.2.2.1
    let b2 := p.2.2.2.2.2
    (ColoredHom.equivSubtype h3FirstForest G).symm
      ⟨fun
        | .v0 => f 0 | .v1 => f 1 | .v2 => f 2 | .v3 => f 3
        | .x11 => (r1 0).1 | .x12 => (r1 1).1
        | .x21 => (r2 0).1 | .x22 => (r2 1).1
        | .x'1 => b1.1 | .x'2 => b2.1
        | .w1 => w 0 | .w2 => w 1,
      fun u v => by
        rw [h3FirstForest_redGraph_eq, h3FirstForest_blueGraph_eq]
        have hf01 : G.redGraph.Adj (f 0) (f 1) :=
          f.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, Even.zero⟩))
        have hf12 : G.blueGraph.Adj (f 1) (f 2) :=
          f.map_blue_adj (altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ⟨0, rfl⟩⟩))
        have hf23 : G.redGraph.Adj (f 2) (f 3) :=
          f.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, ⟨1, rfl⟩⟩))
        constructor
        · intro hr
          cases u <;> cases v <;>
            first
            | exact False.elim (by revert hr; decide)
            | exact hf01 | exact hf01.symm | exact hf23 | exact hf23.symm
            | exact (r1 0).2 | exact (r1 0).2.symm | exact (r1 1).2 | exact (r1 1).2.symm
            | exact (r2 0).2 | exact (r2 0).2.symm | exact (r2 1).2 | exact (r2 1).2.symm
        · intro hb
          cases u <;> cases v <;>
            first
            | exact False.elim (by revert hb; decide)
            | exact hf12 | exact hf12.symm
            | exact b1.2 | exact b1.2.symm | exact b2.2 | exact b2.2.symm⟩
  left_inv h := by
    ext u
    cases u <;> rfl
  right_inv p := by
    rcases p with ⟨f, w, r1, b1, r2, b2⟩
    refine Sigma.ext (by ext i; fin_cases i <;> rfl) (heq_of_eq ?_)
    refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
      (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (Prod.ext rfl
          (Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl)))

/-- Exact degree-counting identity for homomorphisms from `h3FirstForest` into any finite
edge-colored graph `G`. -/
theorem homCount_h3FirstForest {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homCount h3FirstForest G =
      ∑ f : ColoredHom (altPath 3) G,
        Fintype.card W ^ 2 * G.redDeg (f 1) ^ 2 * G.blueDeg (f 1) *
          G.redDeg (f 2) ^ 2 * G.blueDeg (f 2) := by
  classical
  rw [homCount_def, Nat.card_congr (homH3FirstEquiv G), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    EdgeColoredGraph.redDeg_def, EdgeColoredGraph.blueDeg_def, Nat.card_eq_fintype_card]
  ring

/-- Local degree-product inequality `d_R(u)^2 * d_B(u) ≤ (|W| - 1)^3 * (1 / 3) * (2 / 3)^2`. -/
theorem redDeg_sq_mul_blueDeg_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) (u : W) :
    (G.redDeg u : ℝ) ^ 2 * (G.blueDeg u : ℝ) ≤
      ((Fintype.card W - 1 : ℕ) : ℝ) ^ 3 * (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 := by
  have hsum : (G.redDeg u : ℝ) + (G.blueDeg u : ℝ) ≤ ((Fintype.card W - 1 : ℕ) : ℝ) := by
    exact_mod_cast G.redDeg_add_blueDeg_le u
  have h := pow_mul_pow_le_of_add_le' (a := 2) (b := 1) (by omega)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsum
  norm_num at h ⊢
  linarith

/-- Upper bound on the homomorphism count `homCount h3FirstForest G` in terms of
`homCount (altPath 3) G`. -/
theorem homCount_h3FirstForest_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    (homCount h3FirstForest G : ℝ) ≤
      (Fintype.card W : ℝ) ^ 8 * (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 *
        (homCount (altPath 3) G : ℝ) := by
  classical
  rw [homCount_h3FirstForest, homCount_def, Nat.card_eq_fintype_card]
  push_cast
  have hvert : ∀ u : W,
      (G.redDeg u : ℝ) ^ 2 * (G.blueDeg u : ℝ) ≤
        (Fintype.card W : ℝ) ^ 3 * (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 := fun u => by
    have h1 := redDeg_sq_mul_blueDeg_le G u
    have hle : ((Fintype.card W - 1 : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card W) 1
    have hpow : ((Fintype.card W - 1 : ℕ) : ℝ) ^ 3 ≤ (Fintype.card W : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
    nlinarith
  calc
    ∑ f : ColoredHom (altPath 3) G,
        (Fintype.card W : ℝ) ^ 2 * (G.redDeg (f 1) : ℝ) ^ 2 * (G.blueDeg (f 1) : ℝ) *
          (G.redDeg (f 2) : ℝ) ^ 2 * (G.blueDeg (f 2) : ℝ)
      ≤ ∑ _f : ColoredHom (altPath 3) G,
          (Fintype.card W : ℝ) ^ 8 * (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 := by
        refine Finset.sum_le_sum fun f _ => ?_
        have h1 := hvert (f 1)
        have h2 := hvert (f 2)
        have h2_rhs_nonneg : 0 ≤ (Fintype.card W : ℝ) ^ 3 * (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 := by
          positivity
        have hprod :
            ((G.redDeg (f 1) : ℝ) ^ 2 * (G.blueDeg (f 1) : ℝ)) *
              ((G.redDeg (f 2) : ℝ) ^ 2 * (G.blueDeg (f 2) : ℝ)) ≤
            ((Fintype.card W : ℝ) ^ 3 * (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2) *
              ((Fintype.card W : ℝ) ^ 3 * (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2) :=
          mul_le_mul h1 h2 (by positivity) h2_rhs_nonneg
        have hw2 : 0 ≤ (Fintype.card W : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hprod hw2
        linarith
    _ = (Fintype.card W : ℝ) ^ 8 * (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 *
          (Fintype.card (ColoredHom (altPath 3) G) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem rpow_const_six_eq :
    ((1 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ)⁻¹) ^ 6 =
      (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 := by
  rw [Real.one_rpow, one_mul, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 6,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (2 / 3 : ℝ) * (6 : ℕ) = (4 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  norm_num

/-- Homomorphism-density upper bound for `h3FirstForest` in terms of
`homDensity (altPath 3) G`. -/
theorem homDensity_h3FirstForest_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homDensity h3FirstForest G ≤
      ((1 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ)⁻¹) ^ 6 *
        homDensity (altPath 3) G := by
  rw [rpow_const_six_eq, homDensity_def, homDensity_def, card_h3FirstVert, Fintype.card_fin]
  by_cases hn : Fintype.card W = 0
  · simp [hn]
  · have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcnt := homCount_h3FirstForest_le G
    have hdiv := div_le_div_of_nonneg_right hcnt
      (by positivity : (0 : ℝ) ≤ (Fintype.card W : ℝ) ^ 12)
    have hrhs :
        (Fintype.card W : ℝ) ^ 8 * (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 *
          (homCount (altPath 3) G : ℝ) / (Fintype.card W : ℝ) ^ 12 =
        (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 *
          ((homCount (altPath 3) G : ℝ) / (Fintype.card W : ℝ) ^ 4) := by
      have hp : (Fintype.card W : ℝ) ^ 12 =
          (Fintype.card W : ℝ) ^ 8 * (Fintype.card W : ℝ) ^ 4 := by ring
      rw [hp]
      field_simp [hn_pos.ne']
    rwa [hrhs] at hdiv

/-! ### Second 28-vertex forest candidate and glued entropy construction -/

/-- Vertex type of the 28-vertex red/blue forest candidate for `altPath 3`, consisting of a base
path `v : Fin 4`, six red leaves `x1 : Fin 6` at `v 1`, four red leaves `x2 : Fin 4` at `v 2`,
three blue leaves `x'1 : Fin 3` at `v 1`, two blue leaves `x'2 : Fin 2` at `v 2`, three isolated
vertices `w1 : Fin 3`, one isolated blue edge `y1—y2`, and two isolated red edges `y3—y4` and
`y5—y6`. -/
inductive H3SecondVert : Type
  | v (i : Fin 4)
  | x1 (i : Fin 6)
  | x2 (i : Fin 4)
  | x'1 (i : Fin 3)
  | x'2 (i : Fin 2)
  | w1 (i : Fin 3)
  | y1 | y2 | y3 | y4 | y5 | y6
  deriving DecidableEq, Repr

private def h3SecondVertCoverEquiv : Fin 7 × Fin 4 ≃ H3SecondVert where
  toFun
    | (0, 0) => .v 0
    | (1, 0) => .x1 0 | (2, 0) => .x1 1 | (3, 0) => .x1 2
    | (4, 0) => .x1 3 | (5, 0) => .x1 4 | (6, 0) => .x1 5
    | (0, 1) => .v 1
    | (1, 1) => .x'2 0 | (2, 1) => .x'2 1
    | (3, 1) => .w1 0 | (4, 1) => .w1 1 | (5, 1) => .w1 2
    | (6, 1) => .y1
    | (0, 2) => .v 2
    | (1, 2) => .x'1 0 | (2, 2) => .x'1 1 | (3, 2) => .x'1 2
    | (4, 2) => .y2 | (5, 2) => .y3 | (6, 2) => .y5
    | (0, 3) => .v 3
    | (1, 3) => .x2 0 | (2, 3) => .x2 1 | (3, 3) => .x2 2 | (4, 3) => .x2 3
    | (5, 3) => .y4 | (6, 3) => .y6
  invFun
    | .v i => (0, i)
    | .x1 0 => (1, 0) | .x1 1 => (2, 0) | .x1 2 => (3, 0)
    | .x1 3 => (4, 0) | .x1 4 => (5, 0) | .x1 5 => (6, 0)
    | .x'2 0 => (1, 1) | .x'2 1 => (2, 1)
    | .w1 0 => (3, 1) | .w1 1 => (4, 1) | .w1 2 => (5, 1)
    | .y1 => (6, 1)
    | .x'1 0 => (1, 2) | .x'1 1 => (2, 2) | .x'1 2 => (3, 2)
    | .y2 => (4, 2) | .y3 => (5, 2) | .y5 => (6, 2)
    | .x2 0 => (1, 3) | .x2 1 => (2, 3) | .x2 2 => (3, 3) | .x2 3 => (4, 3)
    | .y4 => (5, 3) | .y6 => (6, 3)
  left_inv := by rintro ⟨c, col⟩; fin_cases c <;> fin_cases col <;> rfl
  right_inv u := by
    cases u with
    | v i | x1 i | x2 i | x'1 i | x'2 i | w1 i => fin_cases i <;> rfl
    | _ => rfl

instance instFiniteH3SecondVert : Finite H3SecondVert :=
  Finite.of_equiv (Fin 7 × Fin 4) h3SecondVertCoverEquiv

noncomputable instance instFintypeH3SecondVert : Fintype H3SecondVert :=
  Fintype.ofFinite H3SecondVert

instance instNonemptyH3SecondVert : Nonempty H3SecondVert := ⟨.v 0⟩

/-- The second forest candidate has 28 vertices. -/
@[simp]
theorem card_h3SecondVert : Fintype.card H3SecondVert = 28 := by
  rw [Fintype.card_congr h3SecondVertCoverEquiv.symm]
  decide

private def h3SecondRedDir : H3SecondVert → H3SecondVert → Bool
  | .v 0, .v 1 | .v 2, .v 3 => true
  | .v 1, .x1 _ | .v 2, .x2 _ => true
  | .y3, .y4 | .y5, .y6 => true
  | _, _ => false

private def h3SecondBlueDir : H3SecondVert → H3SecondVert → Bool
  | .v 1, .v 2 => true
  | .v 1, .x'1 _ | .v 2, .x'2 _ => true
  | .y1, .y2 => true
  | _, _ => false

private lemma h3SecondRedDir_eq_true_iff {u v : H3SecondVert} :
    h3SecondRedDir u v = true ↔
      (u = .v 0 ∧ v = .v 1) ∨ (u = .v 2 ∧ v = .v 3) ∨
      (∃ i, u = .v 1 ∧ v = .x1 i) ∨ (∃ i, u = .v 2 ∧ v = .x2 i) ∨
      (u = .y3 ∧ v = .y4) ∨ (u = .y5 ∧ v = .y6) := by
  constructor
  · intro h
    cases u with
    | v a =>
      fin_cases a
      · cases v with
        | v b =>
          fin_cases b
          · cases h
          · exact Or.inl ⟨rfl, rfl⟩
          · cases h
          · cases h
        | _ => cases h
      · cases v with
        | x1 i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
        | v b => fin_cases b <;> cases h
        | _ => cases h
      · cases v with
        | v b =>
          fin_cases b
          · cases h
          · cases h
          · cases h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | x2 i => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))
        | _ => cases h
      · cases h
    | y3 =>
      cases v with
      | y4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | _ => cases h
    | y5 =>
      cases v with
      | y6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      | _ => cases h
    | _ => cases h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rfl

private lemma h3SecondBlueDir_eq_true_iff {u v : H3SecondVert} :
    h3SecondBlueDir u v = true ↔
      (u = .v 1 ∧ v = .v 2) ∨
      (∃ i, u = .v 1 ∧ v = .x'1 i) ∨ (∃ i, u = .v 2 ∧ v = .x'2 i) ∨
      (u = .y1 ∧ v = .y2) := by
  constructor
  · intro h
    cases u with
    | v a =>
      fin_cases a
      · cases h
      · cases v with
        | v b =>
          fin_cases b
          · cases h
          · cases h
          · exact Or.inl ⟨rfl, rfl⟩
          · cases h
        | x'1 i => exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
        | _ => cases h
      · cases v with
        | x'2 i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
        | v b => fin_cases b <;> cases h
        | _ => cases h
      · cases h
    | y1 =>
      cases v with
      | y2 => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | _ => cases h
    | _ => cases h
  · rintro (⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

private def h3SecondRedGraph : SimpleGraph H3SecondVert where
  Adj u v := h3SecondRedDir u v = true ∨ h3SecondRedDir v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;>
      rcases h3SecondRedDir_eq_true_iff.mp h with
        ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨_, rfl, h'⟩ | ⟨_, rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      cases h'⟩

private instance : DecidableRel h3SecondRedGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3SecondRedDir u v = true ∨ h3SecondRedDir v u = true))

private def h3SecondBlueGraph : SimpleGraph H3SecondVert where
  Adj u v := h3SecondBlueDir u v = true ∨ h3SecondBlueDir v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;>
      rcases h3SecondBlueDir_eq_true_iff.mp h with
        ⟨rfl, h'⟩ | ⟨_, rfl, h'⟩ | ⟨_, rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      cases h'⟩

private instance : DecidableRel h3SecondBlueGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3SecondBlueDir u v = true ∨ h3SecondBlueDir v u = true))

private theorem disjoint_h3SecondRed_blue : Disjoint h3SecondRedGraph h3SecondBlueGraph := by
  rw [SimpleGraph.disjoint_left]
  intro u v hr hb
  suffices ∀ a b : H3SecondVert, h3SecondRedDir a b = true →
      h3SecondBlueDir a b ≠ true ∧ h3SecondBlueDir b a ≠ true by
    rcases hr with hr | hr <;> rcases hb with hb | hb
    · exact (this u v hr).1 hb
    · exact (this u v hr).2 hb
    · exact (this v u hr).2 hb
    · exact (this v u hr).1 hb
  intro a b hr'
  rcases h3SecondRedDir_eq_true_iff.mp hr' with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [h3SecondBlueDir]

/-- The 28-vertex, 21-edge red/blue forest candidate for `altPath 3`. -/
def h3SecondForest : EdgeColoredGraph H3SecondVert :=
  mkEdgeColoredGraph h3SecondRedGraph h3SecondBlueGraph

private instance : DecidableRel h3SecondForest.graph.Adj :=
  fun u v => inferInstanceAs (Decidable (h3SecondRedGraph.Adj u v ∨ h3SecondBlueGraph.Adj u v))

private theorem h3SecondForest_redGraph_eq : h3SecondForest.redGraph = h3SecondRedGraph :=
  mkEdgeColoredGraph_redGraph

private theorem h3SecondForest_blueGraph_eq : h3SecondForest.blueGraph = h3SecondBlueGraph :=
  mkEdgeColoredGraph_blueGraph disjoint_h3SecondRed_blue

private def h3SecondParent : H3SecondVert → H3SecondVert
  | .v 0 => .v 0
  | .v 1 => .v 0
  | .v 2 => .v 1
  | .v 3 => .v 2
  | .x1 _ | .x'1 _ => .v 1
  | .x2 _ | .x'2 _ => .v 2
  | .w1 i => .w1 i
  | .y1 | .y2 => .y1
  | .y3 | .y4 => .y3
  | .y5 | .y6 => .y5

private def h3SecondRank : H3SecondVert → ℕ
  | .v i => i.val
  | .y1 | .y3 | .y5 => 0
  | _ => 4

private lemma h3Second_adj_rank_le_eq_parent {z u : H3SecondVert}
    (h : h3SecondForest.graph.Adj z u) (hfu : h3SecondRank u ≤ h3SecondRank z) :
    u = h3SecondParent z := by
  have hdir : ∀ {a b : H3SecondVert},
      (h3SecondRedDir a b = true ∨ h3SecondBlueDir a b = true) →
        h3SecondRank a < h3SecondRank b ∧ h3SecondParent b = a := by
    intro a b hab
    rcases hab with hr | hb
    · rcases h3SecondRedDir_eq_true_iff.mp hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by dsimp [h3SecondRank]; omega, rfl⟩
    · rcases h3SecondBlueDir_eq_true_iff.mp hb with
        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by dsimp [h3SecondRank]; omega, rfl⟩
  rcases h with (hr | hr) | (hb | hb)
  · exact False.elim (Nat.not_lt.mpr hfu (hdir (Or.inl hr)).1)
  · exact (hdir (Or.inl hr)).2.symm
  · exact False.elim (Nat.not_lt.mpr hfu (hdir (Or.inr hb)).1)
  · exact (hdir (Or.inr hb)).2.symm

/-- The underlying simple graph of `h3SecondForest` is acyclic. -/
theorem h3SecondForest_isAcyclic : h3SecondForest.graph.IsAcyclic :=
  SimpleGraph.isAcyclic_of_forall_adj_le_eq h3SecondRank fun _ _ _ hu hw hfu hfw =>
    (h3Second_adj_rank_le_eq_parent hu hfu).trans (h3Second_adj_rank_le_eq_parent hw hfw).symm

private def h3SecondCoverFun : H3SecondVert → Fin 4
  | .v i => i
  | .x1 _ => 0
  | .x'2 _ | .w1 _ | .y1 => 1
  | .x'1 _ | .y2 | .y3 | .y5 => 2
  | .x2 _ | .y4 | .y6 => 3

/-- The 7-fold column-projection homomorphism from `h3SecondForest` onto `altPath 3`. -/
def h3SecondCoverHom : ColoredHom h3SecondForest (altPath 3) :=
  (ColoredHom.equivSubtype h3SecondForest (altPath 3)).symm
    ⟨h3SecondCoverFun, fun u v => by
      rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
      have hred_dir : ∀ {a b}, h3SecondRedDir a b = true →
          (altPath 3).redGraph.Adj (h3SecondCoverFun a) (h3SecondCoverFun b) := by
        intro a b hr
        rw [altPath_redGraph_adj]
        rcases h3SecondRedDir_eq_true_iff.mp hr with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp only [h3SecondCoverFun]; decide)
      have hblue_dir : ∀ {a b}, h3SecondBlueDir a b = true →
          (altPath 3).blueGraph.Adj (h3SecondCoverFun a) (h3SecondCoverFun b) := by
        intro a b hb
        rw [altPath_blueGraph_adj]
        rcases h3SecondBlueDir_eq_true_iff.mp hb with
          ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp only [h3SecondCoverFun]; decide)
      exact ⟨fun hr => hr.elim hred_dir fun h => (hred_dir h).symm,
        fun hb => hb.elim hblue_dir fun h => (hblue_dir h).symm⟩⟩

private lemma h3SecondCoverHom_apply (u : H3SecondVert) :
    h3SecondCoverHom u = h3SecondCoverFun u :=
  rfl

/-- Every vertex of `altPath 3` is covered 7 times by `h3SecondCoverHom`. -/
theorem coversVertexTimes_h3SecondCoverHom (v : Fin 4) :
    coversVertexTimes h3SecondCoverHom v 7 := by
  rw [coversVertexTimes_def]
  have hproj : ∀ p : Fin 7 × Fin 4, h3SecondCoverHom (h3SecondVertCoverEquiv p) = p.2 := by
    rintro ⟨c, col⟩; rw [h3SecondCoverHom_apply]; fin_cases c <;> fin_cases col <;> rfl
  have hfib : {p : Fin 7 × Fin 4 // p.2 = v} ≃ {u : H3SecondVert // h3SecondCoverHom u = v} :=
    Equiv.subtypeEquiv h3SecondVertCoverEquiv fun p => by rw [hproj]
  have hfin7 : Fin 7 ≃ {p : Fin 7 × Fin 4 // p.2 = v} :=
    { toFun := fun c => ⟨(c, v), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin7.trans hfib), Nat.card_fin]

private def h3SecondEdgeOfCover : Fin 7 × Fin 3 → h3SecondForest.graph.edgeSet
  | (0, 0) => ⟨s(.v 0, .v 1), Or.inl (Or.inl rfl)⟩
  | (1, 0) => ⟨s(.v 1, .x1 0), Or.inl (Or.inl rfl)⟩
  | (2, 0) => ⟨s(.v 1, .x1 1), Or.inl (Or.inl rfl)⟩
  | (3, 0) => ⟨s(.v 1, .x1 2), Or.inl (Or.inl rfl)⟩
  | (4, 0) => ⟨s(.v 1, .x1 3), Or.inl (Or.inl rfl)⟩
  | (5, 0) => ⟨s(.v 1, .x1 4), Or.inl (Or.inl rfl)⟩
  | (6, 0) => ⟨s(.v 1, .x1 5), Or.inl (Or.inl rfl)⟩
  | (0, 1) => ⟨s(.v 1, .v 2), Or.inr (Or.inl rfl)⟩
  | (1, 1) => ⟨s(.v 1, .x'1 0), Or.inr (Or.inl rfl)⟩
  | (2, 1) => ⟨s(.v 1, .x'1 1), Or.inr (Or.inl rfl)⟩
  | (3, 1) => ⟨s(.v 1, .x'1 2), Or.inr (Or.inl rfl)⟩
  | (4, 1) => ⟨s(.v 2, .x'2 0), Or.inr (Or.inl rfl)⟩
  | (5, 1) => ⟨s(.v 2, .x'2 1), Or.inr (Or.inl rfl)⟩
  | (6, 1) => ⟨s(.y1, .y2), Or.inr (Or.inl rfl)⟩
  | (0, 2) => ⟨s(.v 2, .v 3), Or.inl (Or.inl rfl)⟩
  | (1, 2) => ⟨s(.v 2, .x2 0), Or.inl (Or.inl rfl)⟩
  | (2, 2) => ⟨s(.v 2, .x2 1), Or.inl (Or.inl rfl)⟩
  | (3, 2) => ⟨s(.v 2, .x2 2), Or.inl (Or.inl rfl)⟩
  | (4, 2) => ⟨s(.v 2, .x2 3), Or.inl (Or.inl rfl)⟩
  | (5, 2) => ⟨s(.y3, .y4), Or.inl (Or.inl rfl)⟩
  | (6, 2) => ⟨s(.y5, .y6), Or.inl (Or.inl rfl)⟩

private theorem h3SecondEdgeOfCover_bijective : Function.Bijective h3SecondEdgeOfCover := by
  constructor
  · rintro ⟨c1, i1⟩ ⟨c2, i2⟩ h
    revert h
    fin_cases c1 <;> fin_cases i1 <;> fin_cases c2 <;> fin_cases i2 <;> decide
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    have hdir : ∀ {a b},
        (h3SecondRedDir a b = true ∨ h3SecondBlueDir a b = true) →
          ∃ p : Fin 7 × Fin 3, (h3SecondEdgeOfCover p).1 = s(a, b) := by
      intro a b hab
      rcases hab with hr | hb
      · rcases h3SecondRedDir_eq_true_iff.mp hr with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(0, 0), rfl⟩
        · exact ⟨(0, 2), rfl⟩
        · fin_cases i
          · exact ⟨(1, 0), rfl⟩
          · exact ⟨(2, 0), rfl⟩
          · exact ⟨(3, 0), rfl⟩
          · exact ⟨(4, 0), rfl⟩
          · exact ⟨(5, 0), rfl⟩
          · exact ⟨(6, 0), rfl⟩
        · fin_cases i
          · exact ⟨(1, 2), rfl⟩
          · exact ⟨(2, 2), rfl⟩
          · exact ⟨(3, 2), rfl⟩
          · exact ⟨(4, 2), rfl⟩
        · exact ⟨(5, 2), rfl⟩
        · exact ⟨(6, 2), rfl⟩
      · rcases h3SecondBlueDir_eq_true_iff.mp hb with
          ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(0, 1), rfl⟩
        · fin_cases i
          · exact ⟨(1, 1), rfl⟩
          · exact ⟨(2, 1), rfl⟩
          · exact ⟨(3, 1), rfl⟩
        · fin_cases i
          · exact ⟨(4, 1), rfl⟩
          · exact ⟨(5, 1), rfl⟩
        · exact ⟨(6, 1), rfl⟩
    have hex : ∃ p : Fin 7 × Fin 3, (h3SecondEdgeOfCover p).1 = s(u, v) := by
      rcases (show h3SecondForest.graph.Adj u v from he) with (hr | hr) | (hb | hb)
      · exact hdir (Or.inl hr)
      · obtain ⟨p, hp⟩ := hdir (Or.inl hr); exact ⟨p, hp.trans Sym2.eq_swap⟩
      · exact hdir (Or.inr hb)
      · obtain ⟨p, hp⟩ := hdir (Or.inr hb); exact ⟨p, hp.trans Sym2.eq_swap⟩
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, Subtype.ext hp⟩

/-- Every edge of `altPath 3` is covered 7 times by `h3SecondCoverHom`. -/
theorem coversEdgeTimes_h3SecondCoverHom (e : (altPath 3).graph.edgeSet) :
    coversEdgeTimes h3SecondCoverHom e 7 := by
  rw [coversEdgeTimes_def]
  let eqE := Equiv.ofBijective h3SecondEdgeOfCover h3SecondEdgeOfCover_bijective
  let i₀ := altPathThreeEdgeIdx e
  have hi₀ : s(i₀.castSucc, i₀.succ) = e.1 := altPathThreeEdgeIdx_spec e
  have hmap : ∀ p : Fin 7 × Fin 3,
      Sym2.map h3SecondCoverHom (eqE p).1 = s(p.2.castSucc, p.2.succ) := by
    rintro ⟨c, i⟩
    change Sym2.map h3SecondCoverFun (h3SecondEdgeOfCover (c, i)).1 = s(i.castSucc, i.succ)
    fin_cases c <;> fin_cases i <;> decide
  have hiff : ∀ p : Fin 7 × Fin 3, Sym2.map h3SecondCoverHom (eqE p).1 = e.1 ↔ p.2 = i₀ := by
    intro p
    rw [hmap p, ← hi₀]
    exact ⟨sym2_castSucc_succ_inj, fun h => by rw [h]⟩
  have hfib : {p : Fin 7 × Fin 3 // p.2 = i₀} ≃
      {e' : h3SecondForest.graph.edgeSet // Sym2.map h3SecondCoverHom e'.1 = e.1} :=
    Equiv.subtypeEquiv eqE fun p => (hiff p).symm
  have hfin7 : Fin 7 ≃ {p : Fin 7 × Fin 3 // p.2 = i₀} :=
    { toFun := fun c => ⟨(c, i₀), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin7.trans hfib), Nat.card_fin]

/-- `h3SecondForest` has 14 red edges. -/
@[simp]
theorem h3SecondForest_redEdgeCount : h3SecondForest.redEdgeCount = 14 := by
  have h := redEdgeCount_eq_mul_of_coversEdgeTimes coversEdgeTimes_h3SecondCoverHom
  have hp : (altPath 3).redEdgeCount = 2 := altPath_redEdgeCount_odd 1
  omega

/-- `h3SecondForest` has 7 blue edges. -/
@[simp]
theorem h3SecondForest_blueEdgeCount : h3SecondForest.blueEdgeCount = 7 := by
  have h := blueEdgeCount_eq_mul_of_coversEdgeTimes coversEdgeTimes_h3SecondCoverHom
  have hp : (altPath 3).blueEdgeCount = 1 := altPath_blueEdgeCount_odd 1
  omega

/-- `h3SecondForest` has 21 edges in total. -/
@[simp]
theorem h3SecondForest_edgeCount : h3SecondForest.edgeCount = 21 := by
  rw [EdgeColoredGraph.edgeCount_eq_red_add_blue, h3SecondForest_redEdgeCount,
    h3SecondForest_blueEdgeCount]

/-- Base-2 entropy of a uniformly random homomorphism `f : ColoredHom (altPath 3) G` equals
`log_2 (homCount (altPath 3) G)`. -/
theorem entropy2_uniform_altPath_three {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath 3) G)]
    [MeasurableSingletonClass (ColoredHom (altPath 3) G)]
    (hpos : 0 < homCount (altPath 3) G) :
    entropy2 (uniformHomPMF (altPath 3) G hpos).toMeasure id =
      Real.logb 2 (homCount (altPath 3) G : ℝ) := by
  let _ : Nonempty (ColoredHom (altPath 3) G) := (Nat.card_pos_iff.mp hpos).1
  rw [uniformHomPMF_eq_uniformFintype, entropy2_uniformFintype, homCount_def,
    Nat.card_eq_fintype_card]

/-- The 4-tuple `(f 0, f 1, f 2, f 3)` of vertex images under a uniformly random homomorphism
`f : ColoredHom (altPath 3) G` has base-2 entropy `log_2 (homCount (altPath 3) G)`. -/
theorem entropy2_uniform_altPath_three_tuple {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath 3) G)]
    [MeasurableSingletonClass (ColoredHom (altPath 3) G)]
    (hpos : 0 < homCount (altPath 3) G) :
    entropy2 (uniformHomPMF (altPath 3) G hpos).toMeasure
        (fun f : ColoredHom (altPath 3) G => (f 0, f 1, f 2, f 3)) =
      Real.logb 2 (homCount (altPath 3) G : ℝ) := by
  let P := uniformHomPMF (altPath 3) G hpos
  let g : ColoredHom (altPath 3) G → W × W × W × W := fun f => (f 0, f 1, f 2, f 3)
  have hg_inj : Function.Injective g := by
    intro f₁ f₂ h
    rcases Prod.mk.inj h with ⟨h0, h123⟩
    rcases Prod.mk.inj h123 with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    ext i
    fin_cases i <;> assumption
  have hmeas : Measurable g := fun _ _ => (Set.toFinite _).measurableSet
  have hmap : entropy2 P.toMeasure g = entropy2 (P.map g).toMeasure id := by
    refine entropy2_eq_of_map_eq ?_
    rw [Measure.map_id, PMF.toMeasure_map g P hmeas]
  rw [hmap, entropy2_toMeasure_pmf,
    InformationTheory.pmfShannonEntropyReal_map_of_injective P hg_inj,
    ← entropy2_toMeasure_pmf, entropy2_uniform_altPath_three G hpos]

/-- Glued probability distribution on `H3SecondVert → W`: when `0 < homCount (altPath 3) G`, there
exists `Y : PMF (H3SecondVert → W)` supported exclusively on valid `ColoredHom h3SecondForest G`
vertex maps (hence assigning probability `1` to homomorphisms) whose base-2 entropy is seven times
that of the uniform distribution on `ColoredHom (altPath 3) G`. -/
theorem exists_h3SecondForest_pmf_entropy2 {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath 3) G)]
    [MeasurableSingletonClass (ColoredHom (altPath 3) G)]
    (hpos : 0 < homCount (altPath 3) G) :
    ∃ Y : PMF (H3SecondVert → W),
      (∀ g ∈ Y.support, ∃ h : ColoredHom h3SecondForest G, (h : H3SecondVert → W) = g) ∧
      Y.toMeasure {g | ∃ h : ColoredHom h3SecondForest G, (h : H3SecondVert → W) = g} = 1 ∧
      entropy2 Y.toMeasure id =
        7 * entropy2 (uniformHomPMF (altPath 3) G hpos).toMeasure id := by
  obtain ⟨Y, hsupp, hent⟩ :=
    entropy2_uniform_altPath_mul h3SecondForest h3SecondForest_isAcyclic (by omega : 1 ≤ 3) G hpos
      h3SecondCoverHom 7 coversVertexTimes_h3SecondCoverHom coversEdgeTimes_h3SecondCoverHom
  refine ⟨Y, hsupp, ?_, by simpa using hent⟩
  let S : Set (H3SecondVert → W) :=
    {g | ∃ h : ColoredHom h3SecondForest G, (h : H3SecondVert → W) = g}
  have hSm : MeasurableSet S := (Set.toFinite S).measurableSet
  have hcompl0 : Y.toMeasure Sᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff Y hSm.compl, Set.disjoint_compl_right_iff_subset]
    exact hsupp
  exact prob_compl_eq_zero_iff hSm |>.mp hcompl0

/-- Homomorphism count bound `homCount (altPath 3) G ^ 7 ≤ homCount h3SecondForest G`. -/
theorem homCount_altPath_three_pow_seven_le {W : Type*} [Finite W] (G : EdgeColoredGraph W) :
    homCount (altPath 3) G ^ 7 ≤ homCount h3SecondForest G :=
  homCount_altPath_pow_le_of_covers h3SecondForest h3SecondForest_isAcyclic (by omega) G
    h3SecondCoverHom 7 coversVertexTimes_h3SecondCoverHom coversEdgeTimes_h3SecondCoverHom

/-- Entropy-derived homomorphism-density lower bound relating `altPath 3` and `h3SecondForest`. -/
theorem homDensity_altPath_three_le_h3SecondForest {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G ^ (1 / 3 : ℝ) ≤ homDensity h3SecondForest G ^ (1 / 21 : ℝ) := by
  have h := homDensity_altPath_le_of_covers_mul h3SecondForest h3SecondForest_isAcyclic
    (by omega : 1 ≤ 3) G h3SecondCoverHom 7
    coversVertexTimes_h3SecondCoverHom coversEdgeTimes_h3SecondCoverHom
  simpa [altPath_edgeCount, h3SecondForest_edgeCount] using h

private def h3SecondPathEmb : ColoredHom (altPath 3) h3SecondForest :=
  (ColoredHom.equivSubtype (altPath 3) h3SecondForest).symm
    ⟨H3SecondVert.v, fun u v => by
      rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
      constructor
      · intro hr; rw [altPath_redGraph_adj] at hr
        revert hr; fin_cases u <;> fin_cases v <;> decide
      · intro hb; rw [altPath_blueGraph_adj] at hb
        revert hb; fin_cases u <;> fin_cases v <;> decide⟩

private def h3SecondBlueEdgeEmb : ColoredHom (edgeGraph EdgeColor.blue) h3SecondForest :=
  (ColoredHom.equivSubtype (edgeGraph EdgeColor.blue) h3SecondForest).symm
    ⟨fun | 0 => .y1 | 1 => .y2, fun u v => by
      rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
      constructor
      · intro hr
        obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.blue).redGraph_adj u v).mp hr
        cases hc
      · intro hb
        have hne := ((edgeGraph EdgeColor.blue).blueGraph_adj u v).mp hb |>.1
        fin_cases u <;> fin_cases v
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne rfl)⟩

private def h3SecondRedEdgeEmb1 : ColoredHom (edgeGraph EdgeColor.red) h3SecondForest :=
  (ColoredHom.equivSubtype (edgeGraph EdgeColor.red) h3SecondForest).symm
    ⟨fun | 0 => .y3 | 1 => .y4, fun u v => by
      rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
      constructor
      · intro hr
        have hne := ((edgeGraph EdgeColor.red).redGraph_adj u v).mp hr |>.1
        fin_cases u <;> fin_cases v
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne rfl)
      · intro hb
        obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.red).blueGraph_adj u v).mp hb
        cases hc⟩

private def h3SecondRedEdgeEmb2 : ColoredHom (edgeGraph EdgeColor.red) h3SecondForest :=
  (ColoredHom.equivSubtype (edgeGraph EdgeColor.red) h3SecondForest).symm
    ⟨fun | 0 => .y5 | 1 => .y6, fun u v => by
      rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
      constructor
      · intro hr
        have hne := ((edgeGraph EdgeColor.red).redGraph_adj u v).mp hr |>.1
        fin_cases u <;> fin_cases v
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne rfl)
      · intro hb
        obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.red).blueGraph_adj u v).mp hb
        cases hc⟩

private def homH3SecondEquiv {W : Type*} (G : EdgeColoredGraph W) :
    ColoredHom h3SecondForest G ≃
      (Fin 3 → W) ×
      ColoredHom (edgeGraph EdgeColor.blue) G ×
      ColoredHom (edgeGraph EdgeColor.red) G ×
      ColoredHom (edgeGraph EdgeColor.red) G ×
      Σ f : ColoredHom (altPath 3) G,
        (Fin 6 → G.redGraph.neighborSet (f 1)) ×
        (Fin 3 → G.blueGraph.neighborSet (f 1)) ×
        (Fin 4 → G.redGraph.neighborSet (f 2)) ×
        (Fin 2 → G.blueGraph.neighborSet (f 2)) where
  toFun h :=
    let f := h.comp h3SecondPathEmb
    (fun i => h (.w1 i),
      h.comp h3SecondBlueEdgeEmb,
      h.comp h3SecondRedEdgeEmb1,
      h.comp h3SecondRedEdgeEmb2,
      ⟨f,
        fun i => ⟨h (.x1 i), h.map_red_adj (by rw [h3SecondForest_redGraph_eq]; left; rfl)⟩,
        fun i => ⟨h (.x'1 i), h.map_blue_adj (by rw [h3SecondForest_blueGraph_eq]; left; rfl)⟩,
        fun i => ⟨h (.x2 i), h.map_red_adj (by rw [h3SecondForest_redGraph_eq]; left; rfl)⟩,
        fun i => ⟨h (.x'2 i), h.map_blue_adj (by rw [h3SecondForest_blueGraph_eq]; left; rfl)⟩⟩)
  invFun p :=
    let w := p.1
    let eb := p.2.1
    let er1 := p.2.2.1
    let er2 := p.2.2.2.1
    let f := p.2.2.2.2.1
    let r1 := p.2.2.2.2.2.1
    let b1 := p.2.2.2.2.2.2.1
    let r2 := p.2.2.2.2.2.2.2.1
    let b2 := p.2.2.2.2.2.2.2.2
    let fn : H3SecondVert → W := fun
      | .v i => f i
      | .x1 i => (r1 i).1
      | .x2 i => (r2 i).1
      | .x'1 i => (b1 i).1
      | .x'2 i => (b2 i).1
      | .w1 i => w i
      | .y1 => eb 0 | .y2 => eb 1
      | .y3 => er1 0 | .y4 => er1 1
      | .y5 => er2 0 | .y6 => er2 1
    (ColoredHom.equivSubtype h3SecondForest G).symm
      ⟨fn, fun u v => by
        rw [h3SecondForest_redGraph_eq, h3SecondForest_blueGraph_eq]
        have hred_dir : ∀ {a b}, h3SecondRedDir a b = true →
            G.redGraph.Adj (fn a) (fn b) := by
          intro a b hr
          rcases h3SecondRedDir_eq_true_iff.mp hr with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact f.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, Even.zero⟩))
          · exact f.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, ⟨1, rfl⟩⟩))
          · exact (r1 i).2
          · exact (r2 i).2
          · exact er1.map_red_adj
              (((edgeGraph EdgeColor.red).redGraph_adj 0 1).mpr ⟨Fin.zero_ne_one, rfl⟩)
          · exact er2.map_red_adj
              (((edgeGraph EdgeColor.red).redGraph_adj 0 1).mpr ⟨Fin.zero_ne_one, rfl⟩)
        have hblue_dir : ∀ {a b}, h3SecondBlueDir a b = true →
            G.blueGraph.Adj (fn a) (fn b) := by
          intro a b hb
          rcases h3SecondBlueDir_eq_true_iff.mp hb with
            ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact f.map_blue_adj (altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ⟨0, rfl⟩⟩))
          · exact (b1 i).2
          · exact (b2 i).2
          · exact eb.map_blue_adj
              (((edgeGraph EdgeColor.blue).blueGraph_adj 0 1).mpr ⟨Fin.zero_ne_one, rfl⟩)
        exact ⟨fun hr => hr.elim hred_dir fun h => (hred_dir h).symm,
          fun hb => hb.elim hblue_dir fun h => (hblue_dir h).symm⟩⟩
  left_inv h := by
    ext u
    cases u <;> rfl
  right_inv p := by
    rcases p with ⟨w, eb, er1, er2, f, r1, b1, r2, b2⟩
    refine Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;> rfl)
      (Prod.ext (by ext i; fin_cases i <;> rfl)
        (Prod.ext (by ext i; fin_cases i <;> rfl) ?_)))
    refine Sigma.ext (by ext i; rfl) ?_
    rfl

/-- Exact degree-and-edge counting formula for homomorphisms from `h3SecondForest` into `G`. -/
theorem homCount_h3SecondForest {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homCount h3SecondForest G =
      Fintype.card W ^ 3 * (2 * G.blueEdgeCount) * (2 * G.redEdgeCount) ^ 2 *
        ∑ f : ColoredHom (altPath 3) G,
          G.redDeg (f 1) ^ 6 * G.blueDeg (f 1) ^ 3 *
            G.redDeg (f 2) ^ 4 * G.blueDeg (f 2) ^ 2 := by
  classical
  have hred : Fintype.card (ColoredHom (edgeGraph EdgeColor.red) G) = 2 * G.redEdgeCount := by
    rw [← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_red]
  have hblue : Fintype.card (ColoredHom (edgeGraph EdgeColor.blue) G) = 2 * G.blueEdgeCount := by
    rw [← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_blue]
  rw [homCount_def, Nat.card_congr (homH3SecondEquiv G), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hred, hblue,
    Fintype.card_sigma, EdgeColoredGraph.redDeg_def, EdgeColoredGraph.blueDeg_def,
    Nat.card_eq_fintype_card]
  ring_nf

/-- Upper bound on `homCount h3SecondForest G` in terms of `homCount (altPath 3) G`. -/
theorem homCount_h3SecondForest_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    (homCount h3SecondForest G : ℝ) ≤
      (Fintype.card W : ℝ) ^ 24 * (1 / 3 : ℝ) ^ 6 * (2 / 3 : ℝ) ^ 12 *
        (homCount (altPath 3) G : ℝ) := by
  classical
  let n : ℝ := Fintype.card W
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hdeg_le : ∀ u : W, (G.redDeg u : ℝ) + (G.blueDeg u : ℝ) ≤ n := fun u => by
    have h1 : (G.redDeg u : ℝ) + (G.blueDeg u : ℝ) ≤ ((Fintype.card W - 1 : ℕ) : ℝ) := by
      exact_mod_cast G.redDeg_add_blueDeg_le u
    have h2 : ((Fintype.card W - 1 : ℕ) : ℝ) ≤ n := by
      dsimp [n]
      exact_mod_cast Nat.sub_le (Fintype.card W) 1
    exact h1.trans h2
  have hv1 : ∀ u : W,
      (G.redDeg u : ℝ) ^ 6 * (G.blueDeg u : ℝ) ^ 3 ≤
        n ^ 9 * (2 / 3 : ℝ) ^ 6 * (1 / 3 : ℝ) ^ 3 := fun u => by
    have h := pow_mul_pow_le_of_add_le' (a := 6) (b := 3) (by omega)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn0 (hdeg_le u)
    norm_num at h ⊢
    linarith
  have hv2 : ∀ u : W,
      (G.redDeg u : ℝ) ^ 4 * (G.blueDeg u : ℝ) ^ 2 ≤
        n ^ 6 * (2 / 3 : ℝ) ^ 4 * (1 / 3 : ℝ) ^ 2 := fun u => by
    have h := pow_mul_pow_le_of_add_le' (a := 4) (b := 2) (by omega)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn0 (hdeg_le u)
    norm_num at h ⊢
    linarith
  have hedge_sum : (2 * G.redEdgeCount : ℝ) + (2 * G.blueEdgeCount : ℝ) ≤ n ^ 2 := by
    have h1 : (2 * G.redEdgeCount : ℝ) + (2 * G.blueEdgeCount : ℝ) ≤
        ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) := by
      exact_mod_cast G.two_mul_redEdgeCount_add_two_mul_blueEdgeCount_le
    have h2 : Fintype.card W * (Fintype.card W - 1) ≤ Fintype.card W ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have h2R : ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) ≤ n ^ 2 := by
      dsimp [n]
      exact_mod_cast h2
    exact h1.trans h2R
  have hedge :
      (2 * G.redEdgeCount : ℝ) ^ 2 * (2 * G.blueEdgeCount : ℝ) ≤
        n ^ 6 * (2 / 3 : ℝ) ^ 2 * (1 / 3 : ℝ) := by
    have h := pow_mul_pow_le_of_add_le' (a := 2) (b := 1) (by omega)
      (by positivity) (by positivity) (sq_nonneg n) hedge_sum
    have hp : (n ^ 2) ^ (2 + 1) = n ^ 6 := by ring
    rw [hp] at h
    norm_num at h ⊢
    linarith
  have hsum_le :
      ∑ f : ColoredHom (altPath 3) G,
          (G.redDeg (f 1) : ℝ) ^ 6 * (G.blueDeg (f 1) : ℝ) ^ 3 *
            (G.redDeg (f 2) : ℝ) ^ 4 * (G.blueDeg (f 2) : ℝ) ^ 2 ≤
        (n ^ 15 * (2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 5) *
          (Fintype.card (ColoredHom (altPath 3) G) : ℝ) := by
    calc
      ∑ f : ColoredHom (altPath 3) G,
          (G.redDeg (f 1) : ℝ) ^ 6 * (G.blueDeg (f 1) : ℝ) ^ 3 *
            (G.redDeg (f 2) : ℝ) ^ 4 * (G.blueDeg (f 2) : ℝ) ^ 2
        ≤ ∑ _f : ColoredHom (altPath 3) G,
            (n ^ 15 * (2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 5) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hp := mul_le_mul (hv1 (f 1)) (hv2 (f 2)) (by positivity) (by positivity)
          linarith
      _ = (n ^ 15 * (2 / 3 : ℝ) ^ 10 * (1 / 3 : ℝ) ^ 5) *
            (Fintype.card (ColoredHom (altPath 3) G) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  rw [homCount_h3SecondForest, homCount_def, Nat.card_eq_fintype_card]
  push_cast
  have hpre :
      n ^ 3 * (2 * (G.blueEdgeCount : ℝ)) * (2 * (G.redEdgeCount : ℝ)) ^ 2 ≤
        n ^ 9 * (2 / 3 : ℝ) ^ 2 * (1 / 3 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hedge (pow_nonneg hn0 3)
    linarith
  have hmul := mul_le_mul hpre hsum_le
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  dsimp [n] at hmul
  linarith

private theorem rpow_const_eighteen_eq :
    ((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ 18 =
      (1 / 3 : ℝ) ^ 6 * (2 / 3 : ℝ) ^ 12 := by
  rw [mul_pow, ← Real.rpow_natCast ((1 / 3 : ℝ) ^ (1 / 3 : ℝ)) 18,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
    ← Real.rpow_natCast ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) 18,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have h1 : (1 / 3 : ℝ) * (18 : ℕ) = (6 : ℕ) := by norm_num
  have h2 : (2 / 3 : ℝ) * (18 : ℕ) = (12 : ℕ) := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]

/-- Homomorphism-density upper bound for `h3SecondForest` in terms of
`homDensity (altPath 3) G`. -/
theorem homDensity_h3SecondForest_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homDensity h3SecondForest G ≤
      ((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ 18 *
        homDensity (altPath 3) G := by
  rw [rpow_const_eighteen_eq, homDensity_def, homDensity_def, card_h3SecondVert, Fintype.card_fin]
  by_cases hn : Fintype.card W = 0
  · simp [hn]
  · have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcnt := homCount_h3SecondForest_le G
    have hdiv := div_le_div_of_nonneg_right hcnt
      (by positivity : (0 : ℝ) ≤ (Fintype.card W : ℝ) ^ 28)
    have hrhs :
        (Fintype.card W : ℝ) ^ 24 * (1 / 3 : ℝ) ^ 6 * (2 / 3 : ℝ) ^ 12 *
          (homCount (altPath 3) G : ℝ) / (Fintype.card W : ℝ) ^ 28 =
        (1 / 3 : ℝ) ^ 6 * (2 / 3 : ℝ) ^ 12 *
          ((homCount (altPath 3) G : ℝ) / (Fintype.card W : ℝ) ^ 4) := by
      have hp : (Fintype.card W : ℝ) ^ 28 =
          (Fintype.card W : ℝ) ^ 24 * (Fintype.card W : ℝ) ^ 4 := by ring
      rw [hp]
      field_simp [hn_pos.ne']
    rwa [hrhs] at hdiv

/-- Combining the lower and upper bounds for `h3FirstForest` yields the tight `4 / 27` density
bound for the three-edge alternating path `altPath 3`. -/
theorem homDensity_altPath_three_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G ≤ 4 / 27 := by
  by_cases h0 : homCount (altPath 3) G = 0
  · rw [homDensity_def, h0]
    norm_num
  · have hpos : 0 < homCount (altPath 3) G := Nat.pos_of_ne_zero h0
    have hW_ne : Nonempty W := by obtain ⟨f⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨f 0⟩
    have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcnt3 : (homCount (altPath 3) G : ℝ) ^ 3 ≤ (homCount h3FirstForest G : ℝ) := by
      exact_mod_cast homCount_altPath_three_pow_three_le G
    have hlow : homDensity (altPath 3) G ^ 3 ≤ homDensity h3FirstForest G := by
      rw [homDensity_def, homDensity_def, card_h3FirstVert, Fintype.card_fin, div_pow,
        show ((Fintype.card W : ℝ) ^ 4) ^ 3 = (Fintype.card W : ℝ) ^ 12 by ring]
      exact div_le_div_of_nonneg_right hcnt3 (by positivity)
    have hupp := homDensity_h3FirstForest_le G
    rw [rpow_const_six_eq] at hupp
    have ht_pos : 0 < homDensity (altPath 3) G := by
      rw [homDensity_def]
      positivity
    have hcomb : homDensity (altPath 3) G ^ 3 ≤
        (16 / 729 : ℝ) * homDensity (altPath 3) G := by
      calc homDensity (altPath 3) G ^ 3
          ≤ homDensity h3FirstForest G := hlow
        _ ≤ (1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 4 * homDensity (altPath 3) G := hupp
        _ = (16 / 729 : ℝ) * homDensity (altPath 3) G := by norm_num
    have hsq : homDensity (altPath 3) G ^ 2 ≤ (4 / 27 : ℝ) ^ 2 := by
      have hmul : homDensity (altPath 3) G ^ 2 * homDensity (altPath 3) G ≤
          (4 / 27 : ℝ) ^ 2 * homDensity (altPath 3) G := by
        norm_num
        linarith
      exact le_of_mul_le_mul_right hmul ht_pos
    exact (sq_le_sq₀ ht_pos.le (by norm_num)).mp hsq

/-- Non-vacuity witness: `altPath 3` admits at least one color-preserving homomorphism into itself,
witnessing `0 < homCount (altPath 3) G` for `G = altPath 3`. -/
theorem homCount_altPath_three_self_pos : 0 < homCount (altPath 3) (altPath 3) := by
  rw [homCount_def]
  have : Nonempty (ColoredHom (altPath 3) (altPath 3)) := ⟨ColoredHom.id (altPath 3)⟩
  exact Nat.card_pos

end Papers.arxiv_2505_03903
