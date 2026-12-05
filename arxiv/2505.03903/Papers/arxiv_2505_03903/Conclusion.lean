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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2505_03903.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Papers.arxiv_2505_03903.PathEntropy

/-!
# Algebraic Expansion and Domination Proofs for Short Alternating Graphs

This module formalizes the concluding algebraic-expansion and graph-domination arguments for
two-edge-colored graphs:
1. An alternative self-contained proof of the upper bound `(1 / 3) * (2 / 3) ^ 2` on the
   homomorphism density of the three-edge alternating path `altPath 3`, combining an explicit
   algebraic-expansion injection into pairs of red darts with Sidorenko's inequality for the
   three-edge path `SimpleGraph.pathGraph 4` and maximization of `x ^ 2 - x ^ 3`.
2. The upper bound `(1 / 4) * (3 / 4) ^ 3` on the homomorphism density of any edge-colored
   four-cycle with one blue edge and three red edges, combining an algebraic-expansion injection
   into red three-edge paths with the weakly-norming domination inequality
   `t(P_3, R) ^ (4 / 3) ≤ t(C_4, R)` and maximization of `x - x ^ (4 / 3)`.

## Main declarations

- `homCount_altPath_three_add_card_pathGraph_four_le`,
  `homDensity_altPath_three_add_homDensityFin_pathGraph_four_le`: algebraic-expansion inequalities
  relating `altPath 3` in `G` and `SimpleGraph.pathGraph 4` in `G.redGraph`.
- `card_dart_pow_three_le_mul_card_pathGraph_four_hom`,
  `homDensityFin_top_fin_two_pow_three_le_pathGraph_four`: Sidorenko's inequality for the
  three-edge path `SimpleGraph.pathGraph 4`.
- `homDensity_altPath_three_le_sq_sub_cube`, `homDensity_altPath_three_le_algebraic`: the
  resulting polynomial bound and sharp `(1 / 3) * (2 / 3) ^ 2` upper bound for `altPath 3`.
- `oneBlueFourCycle`, `oneBlueFourCycle_redGraph`, `oneBlueFourCycle_redEdgeCount`,
  `oneBlueFourCycle_blueEdgeCount`: canonical edge-colored `4`-cycle on `Fin 4` with one blue edge
  and three red edges.
- `homCount_fourCycle_one_blue_eq`, `homDensity_fourCycle_one_blue_eq`: isomorphism invariance
  identifying any edge-colored `4`-cycle having `blueEdgeCount = 1` with `oneBlueFourCycle`.
- `homCount_oneBlueFourCycle_add_card_cycleGraph_four_le`,
  `homDensity_oneBlueFourCycle_add_homDensityFin_cycleGraph_four_le`: algebraic-expansion bounds
  relating `oneBlueFourCycle` in `G` and `SimpleGraph.cycleGraph 4` in `G.redGraph`.
- `card_pathGraph_four_hom_pow_four_le`,
  `homDensityFin_pathGraph_four_rpow_le_cycleGraph_four`: the weakly-norming `4`-cycle domination
  inequality `t(P_3, R) ^ (4 / 3) ≤ t(C_4, R)`.
- `homDensity_oneBlueFourCycle_le_sub_rpow`, `homDensity_oneBlueFourCycle_le`,
  `homDensity_fourCycle_one_blue_le`, `homDensity_oneBlueFourCycle_self_pos`: upper bound
  `(1 / 4) * (3 / 4) ^ 3` for edge-colored `4`-cycles with one blue edge and non-vacuity witness.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`,
`arXiv:2505.03903`, Section 5):
- Alternative proof of `\label{thm:paths}` for `k = 1` (L1033–1046):
  `homCount_altPath_three_add_card_pathGraph_four_le`,
  `homDensity_altPath_three_add_homDensityFin_pathGraph_four_le`,
  `homDensityFin_top_fin_two_pow_three_le_pathGraph_four`,
  `homDensity_altPath_three_le_sq_sub_cube`, `homDensity_altPath_three_le_algebraic`.
- Unlabelled theorem on the edge-colored `4`-cycle with one blue edge (citing Basit et al.,
  L1048–1060): `oneBlueFourCycle`, `homDensity_fourCycle_one_blue_eq`,
  `homDensity_oneBlueFourCycle_add_homDensityFin_cycleGraph_four_le`,
  `homDensityFin_pathGraph_four_rpow_le_cycleGraph_four`,
  `homDensity_oneBlueFourCycle_le`, `homDensity_fourCycle_one_blue_le`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.DenseGraphLimits

namespace Papers.arxiv_2505_03903

/-! ### Section 1: Alternative algebraic-expansion and Sidorenko proof for `altPath 3` -/

section AltPathThreeAlgebraic

private def topFinTwoHomEquivDart {W : Type*} (R : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin 2)) →g R) ≃ R.Dart where
  toFun f := ⟨(f 0, f 1), f.map_rel (by decide)⟩
  invFun d :=
    { toFun := fun i ↦ if i = 0 then d.fst else d.snd
      map_rel' := fun {u v} huv ↦ by
        fin_cases u <;> fin_cases v <;>
          first | exact d.adj | exact d.adj.symm | exact False.elim (huv rfl) }
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv d := by ext <;> rfl

private lemma card_top_fin_two_hom_eq_card_dart {W : Type*} (R : SimpleGraph W) :
    Nat.card ((⊤ : SimpleGraph (Fin 2)) →g R) = Nat.card R.Dart :=
  Nat.card_congr (topFinTwoHomEquivDart R)

private def altPathThreeSumPathFourToDartPair {W : Type*} (G : EdgeColoredGraph W) :
    ColoredHom (altPath 3) G ⊕ (SimpleGraph.pathGraph 4 →g G.redGraph) →
      G.redGraph.Dart × G.redGraph.Dart
  | Sum.inl φ =>
    (⟨(φ 0, φ 1), φ.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, ⟨0, rfl⟩⟩))⟩,
     ⟨(φ 2, φ 3), φ.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, ⟨1, rfl⟩⟩))⟩)
  | Sum.inr ψ =>
    (⟨(ψ 0, ψ 1), ψ.map_rel (by decide)⟩,
     ⟨(ψ 2, ψ 3), ψ.map_rel (by decide)⟩)

private lemma altPathThreeSumPathFourToDartPair_injective {W : Type*} (G : EdgeColoredGraph W) :
    Function.Injective (altPathThreeSumPathFourToDartPair G) := by
  have hcross : ∀ (φ : ColoredHom (altPath 3) G) (ψ : SimpleGraph.pathGraph 4 →g G.redGraph),
      altPathThreeSumPathFourToDartPair G (Sum.inl φ) ≠
        altPathThreeSumPathFourToDartPair G (Sum.inr ψ) := by
    intro φ ψ hab
    have h1 := congrArg (fun p ↦ p.1.toProd) hab
    have h2 := congrArg (fun p ↦ p.2.toProd) hab
    dsimp [altPathThreeSumPathFourToDartPair] at h1 h2
    injection h1 with _ h11; injection h2 with h22 _
    have hblue : G.blueGraph.Adj (φ 1) (φ 2) :=
      φ.map_blue_adj (altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, odd_one⟩))
    have hred : G.redGraph.Adj (φ 1) (φ 2) := h11 ▸ h22 ▸ ψ.map_rel (by decide)
    exact SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph (φ 1) (φ 2) hred hblue
  intro a b hab
  rcases a with φ₁ | ψ₁ <;> rcases b with φ₂ | ψ₂
  · have h1 := congrArg (fun p ↦ p.1.toProd) hab
    have h2 := congrArg (fun p ↦ p.2.toProd) hab
    dsimp [altPathThreeSumPathFourToDartPair] at h1 h2
    injection h1 with h00 h11; injection h2 with h22 h33
    congr 1; ext i; fin_cases i <;> assumption
  · exact False.elim (hcross φ₁ ψ₂ hab)
  · exact False.elim (hcross φ₂ ψ₁ hab.symm)
  · have h1 := congrArg (fun p ↦ p.1.toProd) hab
    have h2 := congrArg (fun p ↦ p.2.toProd) hab
    dsimp [altPathThreeSumPathFourToDartPair] at h1 h2
    injection h1 with h00 h11; injection h2 with h22 h33
    congr 1; ext i; fin_cases i <;> assumption

/-- For any finite red/blue edge-colored graph `G`, the number of color-preserving homomorphisms
from `altPath 3` into `G` plus the number of homomorphisms from `SimpleGraph.pathGraph 4` into
`G.redGraph` is at most the square of the number of red edge homomorphisms into `G.redGraph`. -/
theorem homCount_altPath_three_add_card_pathGraph_four_le {W : Type*} [Finite W]
    (G : EdgeColoredGraph W) :
    homCount (altPath 3) G + Nat.card (SimpleGraph.pathGraph 4 →g G.redGraph) ≤
      Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G.redGraph) ^ 2 := by
  classical
  have := Fintype.ofFinite W
  rw [homCount_def, ← Nat.card_sum, card_top_fin_two_hom_eq_card_dart, sq, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective (altPathThreeSumPathFourToDartPair G)
    (altPathThreeSumPathFourToDartPair_injective G)

/-- Algebraic-expansion density bound for `altPath 3`: for any finite edge-colored graph `G`,
`homDensity (altPath 3) G + homDensityFin (SimpleGraph.pathGraph 4) G.redGraph ≤
homDensityFin (⊤ : SimpleGraph (Fin 2)) G.redGraph ^ 2`. -/
theorem homDensity_altPath_three_add_homDensityFin_pathGraph_four_le {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G + homDensityFin (SimpleGraph.pathGraph 4) G.redGraph ≤
      homDensityFin (⊤ : SimpleGraph (Fin 2)) G.redGraph ^ 2 := by
  rw [homDensity_def, homDensityFin_def, homDensityFin_def]
  simp only [Fintype.card_fin, div_pow, ← pow_mul]
  change (homCount (altPath 3) G : ℝ) / (Fintype.card W : ℝ) ^ 4 +
      (Nat.card (SimpleGraph.pathGraph 4 →g G.redGraph) : ℝ) / (Fintype.card W : ℝ) ^ 4 ≤
    (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G.redGraph) : ℝ) ^ 2 / (Fintype.card W : ℝ) ^ 4
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast homCount_altPath_three_add_card_pathGraph_four_le G

private abbrev allRedGraph {U : Type*} (S : SimpleGraph U) : EdgeColoredGraph U where
  graph := S
  coloring := SimpleGraph.EdgeLabeling.mk (fun _ _ _ ↦ EdgeColor.red) (fun _ _ _ ↦ rfl)

private def coloredHomAllRedEquiv {U W : Type*} (S : SimpleGraph U) (R : SimpleGraph W) :
    ColoredHom (allRedGraph S) (allRedGraph R) ≃ (S →g R) where
  toFun f := f.toHom
  invFun g := ⟨g, fun _ ↦ rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pathFourToTopFinTwo :
    ColoredHom (allRedGraph (SimpleGraph.pathGraph 4))
      (allRedGraph (⊤ : SimpleGraph (Fin 2))) where
  toHom :=
    { toFun := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
      map_rel' := fun {u v} huv ↦ by
        change (⟨u.val % 2, _⟩ : Fin 2) ≠ ⟨v.val % 2, _⟩
        rcases SimpleGraph.pathGraph_adj.mp huv with h | h <;> intro heq <;>
          have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega }
  map_color' _ := rfl

private lemma entropy2_pmf_comp_injective {Ω α : Type*} [Fintype Ω] [Fintype α]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF Ω) {g : Ω → α} (hg : Function.Injective g) :
    entropy2 p.toMeasure g = entropy2 p.toMeasure id := by
  have hmap : entropy2 (p.map g).toMeasure id = entropy2 p.toMeasure g := by
    refine entropy2_eq_of_map_eq ?_
    rw [Measure.map_id, PMF.toMeasure_map g p (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  rw [← hmap, entropy2_toMeasure_pmf, entropy2_toMeasure_pmf,
    pmfShannonEntropyReal_map_of_injective p hg]

private lemma eval_pair_allRed_top_injective {W : Type*} {R : SimpleGraph W}
    {a b : Fin 2} (hab : a ≠ b) :
    Function.Injective
      (fun f : ColoredHom (allRedGraph (⊤ : SimpleGraph (Fin 2))) (allRedGraph R) ↦
        (f a, f b)) := by
  intro f₁ f₂ heq
  injection heq with ha hb
  ext i
  fin_cases a <;> fin_cases b <;>
    first | exact False.elim (hab rfl) | (fin_cases i <;> assumption)

/-- Exact count form of Sidorenko's inequality for the three-edge path `SimpleGraph.pathGraph 4`:
for every finite simple graph `R` on `W`,
`Nat.card R.Dart ^ 3 ≤ Fintype.card W ^ 2 * Nat.card (SimpleGraph.pathGraph 4 →g R)`. -/
theorem card_dart_pow_three_le_mul_card_pathGraph_four_hom {W : Type*} [Fintype W]
    (R : SimpleGraph W) :
    Nat.card R.Dart ^ 3 ≤ Fintype.card W ^ 2 * Nat.card (SimpleGraph.pathGraph 4 →g R) := by
  by_cases h0 : Nat.card R.Dart = 0
  · rw [h0]
    simp
  · have hpos : 0 < Nat.card R.Dart := Nat.pos_of_ne_zero h0
    let H := allRedGraph (SimpleGraph.pathGraph 4)
    let F := allRedGraph (⊤ : SimpleGraph (Fin 2))
    let G := allRedGraph R
    let eFG : ColoredHom F G ≃ R.Dart :=
      (coloredHomAllRedEquiv _ R).trans (topFinTwoHomEquivDart R)
    let eHG : ColoredHom H G ≃ (SimpleGraph.pathGraph 4 →g R) :=
      coloredHomAllRedEquiv (SimpleGraph.pathGraph 4) R
    have hcard_FG : Fintype.card (ColoredHom F G) = Nat.card R.Dart := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr eFG
    have _ : Nonempty (ColoredHom F G) :=
      Fintype.card_pos_iff.mp (hcard_FG.symm ▸ hpos)
    have _ : Nonempty W :=
      let ⟨d⟩ := (Nat.card_pos_iff.mp hpos).1
      ⟨d.fst⟩
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let _ : MeasurableSpace W := ⊤
    let _ : MeasurableSpace (ColoredHom F G) := ⊤
    let P_F : PMF (ColoredHom F G) := PMF.uniformFintype (ColoredHom F G)
    obtain ⟨Y, hsupp, hent⟩ :=
      exists_forest_pmf_entropy2 H (SimpleGraph.isAcyclic_pathGraph 4) F G pathFourToTopFinTwo P_F
    have hunif : entropy2 P_F.toMeasure id = Real.logb 2 (Nat.card R.Dart : ℝ) := by
      rw [entropy2_uniformFintype, hcard_FG]
    have hEdgeTerm : ∀ e ∈ H.graph.edgeFinset,
        edgePairEntropy P_F.toMeasure (fun v f ↦ f (pathFourToTopFinTwo v)) e =
          entropy2 P_F.toMeasure id := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [edgePairEntropy_mk]
      have hadj : (SimpleGraph.pathGraph 4).Adj u v := H.graph.mem_edgeFinset.mp he
      have hne : pathFourToTopFinTwo u ≠ pathFourToTopFinTwo v :=
        pathFourToTopFinTwo.toHom.map_rel hadj
      exact entropy2_pmf_comp_injective P_F (eval_pair_allRed_top_injective hne)
    have hEdgeCard : H.graph.edgeFinset.card = 3 := by
      decide
    have hEdgeSum :
        ∑ e ∈ H.graph.edgeFinset,
            edgePairEntropy P_F.toMeasure (fun v f ↦ f (pathFourToTopFinTwo v)) e =
          3 * Real.logb 2 (Nat.card R.Dart : ℝ) := by
      rw [Finset.sum_congr rfl hEdgeTerm, Finset.sum_const, nsmul_eq_mul, hEdgeCard,
        Nat.cast_ofNat, hunif]
    have hVertBound : ∀ i : Fin 2,
        entropy2 P_F.toMeasure (fun f ↦ f i) ≤ Real.logb 2 (Fintype.card W : ℝ) := by
      intro i
      have hmeas : AEMeasurable (fun f : ColoredHom F G ↦ f i) P_F.toMeasure :=
        Measurable.aemeasurable (fun _ _ ↦ (Set.toFinite _).measurableSet)
      have hle1 := entropy2_le_logb2_card_rvRange hmeas
      have hrv_ne := rvRange_nonempty hmeas
      have hle2 : Real.logb 2 ((rvRange P_F.toMeasure (fun f ↦ f i)).card : ℝ) ≤
          Real.logb 2 (Fintype.card W : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hrv_ne.card_pos)
          (by exact_mod_cast Finset.card_le_univ _)
      exact hle1.trans hle2
    have hd0 : H.graph.degree 0 = 1 := by decide
    have hd1 : H.graph.degree 1 = 2 := by decide
    have hd2 : H.graph.degree 2 = 2 := by decide
    have hd3 : H.graph.degree 3 = 1 := by decide
    have hVertSum :
        ∑ v : Fin 4, ((H.graph.degree v : ℝ) - 1) *
            entropy2 P_F.toMeasure (fun f ↦ f (pathFourToTopFinTwo v)) ≤
          2 * Real.logb 2 (Fintype.card W : ℝ) := by
      rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]
      have hb1 := hVertBound (pathFourToTopFinTwo 1)
      have hb2 := hVertBound (pathFourToTopFinTwo 2)
      push_cast
      linarith
    have hY_le : entropy2 Y.toMeasure id ≤ Real.logb 2 ((rvRange Y.toMeasure id).card : ℝ) :=
      entropy2_le_logb2_card_rvRange aemeasurable_id
    have hcard_Y : (rvRange Y.toMeasure id).card ≤ Nat.card (SimpleGraph.pathGraph 4 →g R) := by
      classical
      have hinj : ∀ g ∈ rvRange Y.toMeasure id, ∃ h : ColoredHom H G, (h : Fin 4 → W) = g := by
        intro g hg
        rw [mem_rvRange_iff_ne_zero] at hg
        change Y.toMeasure {g} ≠ 0 at hg
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g)] at hg
        exact hsupp g ((Y.mem_support_iff g).2 hg)
      let liftHom : {g : Fin 4 → W // g ∈ rvRange Y.toMeasure id} →
          (SimpleGraph.pathGraph 4 →g R) :=
        fun g ↦ eHG (Classical.choose (hinj g.1 g.2))
      have hlift_inj : Function.Injective liftHom := fun g₁ g₂ heq ↦ Subtype.ext <| by
        have hc := eHG.injective heq
        have h1 := Classical.choose_spec (hinj g₁.1 g₁.2)
        have h2 := Classical.choose_spec (hinj g₂.1 g₂.2)
        rw [← h1, ← h2, hc]
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective liftHom hlift_inj
    have hrvY_ne : (rvRange Y.toMeasure id).Nonempty := rvRange_nonempty aemeasurable_id
    have hrvY_pos : (0 : ℝ) < (rvRange Y.toMeasure id).card := Nat.cast_pos.mpr hrvY_ne.card_pos
    have hP3_pos : (0 : ℝ) < (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hrvY_ne.card_pos hcard_Y)
    have hY_log : entropy2 Y.toMeasure id ≤
        Real.logb 2 (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) :=
      hY_le.trans (Real.logb_le_logb_of_le (by norm_num) hrvY_pos (by exact_mod_cast hcard_Y))
    rw [hEdgeSum] at hent
    have hlogb_ineq :
        3 * Real.logb 2 (Nat.card R.Dart : ℝ) ≤
          2 * Real.logb 2 (Fintype.card W : ℝ) +
            Real.logb 2 (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) := by
      linarith [hent, hVertSum, hY_log]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Real.logb] at hlogb_ineq
    have hlog_ineq :
        3 * Real.log (Nat.card R.Dart : ℝ) ≤
          2 * Real.log (Fintype.card W : ℝ) +
            Real.log (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) := by
      have hdiv :
          (3 * Real.log (Nat.card R.Dart : ℝ)) / Real.log 2 ≤
            (2 * Real.log (Fintype.card W : ℝ) +
              Real.log (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ)) / Real.log 2 := by
        calc (3 * Real.log (Nat.card R.Dart : ℝ)) / Real.log 2
            = 3 * (Real.log (Nat.card R.Dart : ℝ) / Real.log 2) := by ring
          _ ≤ 2 * (Real.log (Fintype.card W : ℝ) / Real.log 2) +
              Real.log (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) / Real.log 2 := hlogb_ineq
          _ = (2 * Real.log (Fintype.card W : ℝ) +
              Real.log (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ)) / Real.log 2 := by ring
      exact (div_le_div_iff_of_pos_right hlog2).mp hdiv
    have hdart_pos : (0 : ℝ) < (Nat.card R.Dart : ℝ) := Nat.cast_pos.mpr hpos
    have hlhs_eq : ((3 : ℕ) : ℝ) * Real.log (Nat.card R.Dart : ℝ) =
        Real.log ((Nat.card R.Dart : ℝ) ^ 3) := (Real.log_pow _ 3).symm
    have hrhs_eq :
        ((2 : ℕ) : ℝ) * Real.log (Fintype.card W : ℝ) +
          Real.log (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) =
        Real.log ((Fintype.card W : ℝ) ^ 2 *
          (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ)) := by
      rw [← Real.log_pow, ← Real.log_mul (pow_ne_zero 2 hW_pos.ne') hP3_pos.ne']
    push_cast at hlhs_eq hrhs_eq
    rw [hlhs_eq, hrhs_eq] at hlog_ineq
    have hreal := (Real.log_le_log_iff (pow_pos hdart_pos 3) (mul_pos (sq_pos_of_pos hW_pos)
      hP3_pos)).mp hlog_ineq
    exact_mod_cast hreal

/-- Sidorenko's inequality for the three-edge path `SimpleGraph.pathGraph 4`: for every finite
simple graph `R`,
`homDensityFin (⊤ : SimpleGraph (Fin 2)) R ^ 3 ≤ homDensityFin (SimpleGraph.pathGraph 4) R`. -/
theorem homDensityFin_top_fin_two_pow_three_le_pathGraph_four {W : Type*} [Fintype W]
    (R : SimpleGraph W) :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) R ^ 3 ≤
      homDensityFin (SimpleGraph.pathGraph 4) R := by
  rw [homDensityFin_def, homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
    card_top_fin_two_hom_eq_card_dart, div_pow, ← pow_mul]
  by_cases hW : Fintype.card W = 0
  · simp [hW]
  · have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
    have hcnt :
        (Nat.card R.Dart : ℝ) ^ 3 ≤
          (Fintype.card W : ℝ) ^ 2 * (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) := by
      exact_mod_cast card_dart_pow_three_le_mul_card_pathGraph_four_hom R
    calc (Nat.card R.Dart : ℝ) ^ 3 / (Fintype.card W : ℝ) ^ 6
        ≤ ((Fintype.card W : ℝ) ^ 2 *
            (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ)) / (Fintype.card W : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right hcnt (by positivity)
      _ = (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) / (Fintype.card W : ℝ) ^ 4 := by
          have hpow : (Fintype.card W : ℝ) ^ 6 =
              (Fintype.card W : ℝ) ^ 2 * (Fintype.card W : ℝ) ^ 4 := by ring
          rw [hpow, mul_div_mul_left _ _ (pow_ne_zero 2 hW_pos.ne')]

private lemma sq_sub_cube_le {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 - x ^ 3 ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 := by
  have hid : (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 - (x ^ 2 - x ^ 3) =
      (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by ring
  have hnn : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by positivity
  linarith

/-- Combining algebraic expansion with Sidorenko's inequality for `SimpleGraph.pathGraph 4` bounds
`homDensity (altPath 3) G` above by `x ^ 2 - x ^ 3`, where `x` is the edge density of
`G.redGraph`. -/
theorem homDensity_altPath_three_le_sq_sub_cube {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G ≤
      homDensityFin (⊤ : SimpleGraph (Fin 2)) G.redGraph ^ 2 -
        homDensityFin (⊤ : SimpleGraph (Fin 2)) G.redGraph ^ 3 := by
  have hexp := homDensity_altPath_three_add_homDensityFin_pathGraph_four_le G
  have hsid := homDensityFin_top_fin_two_pow_three_le_pathGraph_four G.redGraph
  linarith

/-- Algebraic-expansion and Sidorenko proof that for every finite red/blue edge-colored graph `G`,
the homomorphism density of `altPath 3` in `G` is at most `(1 / 3) * (2 / 3) ^ 2`. -/
theorem homDensity_altPath_three_le_algebraic {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath 3) G ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 2 :=
  (homDensity_altPath_three_le_sq_sub_cube G).trans
    (sq_sub_cube_le (homDensityFin_nonneg _ G.redGraph))

end AltPathThreeAlgebraic

/-! ### Section 2: Edge-colored `4`-cycle with one blue edge via `C_4` domination -/

section OneBlueFourCycle

/-- The canonical red/blue edge-colored `4`-cycle on `Fin 4`, whose underlying graph is
`SimpleGraph.cycleGraph 4` with edge `s(3, 0)` colored blue and edges `s(0, 1)`, `s(1, 2)`,
`s(2, 3)` colored red. -/
def oneBlueFourCycle : EdgeColoredGraph (Fin 4) where
  graph := SimpleGraph.cycleGraph 4
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ if s(u, v) = s((3 : Fin 4), (0 : Fin 4)) then EdgeColor.blue else EdgeColor.red)
    (fun u v _ ↦ by simp only [Sym2.eq_swap])

/-- The underlying simple graph of `oneBlueFourCycle` is `SimpleGraph.cycleGraph 4`. -/
@[simp]
theorem oneBlueFourCycle_graph : oneBlueFourCycle.graph = SimpleGraph.cycleGraph 4 := by
  exact id rfl

/-- The red subgraph of `oneBlueFourCycle` is `SimpleGraph.pathGraph 4`. -/
theorem oneBlueFourCycle_redGraph :
    oneBlueFourCycle.redGraph = SimpleGraph.pathGraph 4 := by
  ext u v
  rw [EdgeColoredGraph.redGraph_adj]
  change (∃ h : (SimpleGraph.cycleGraph 4).Adj u v,
    (if s(u, v) = s((3 : Fin 4), (0 : Fin 4)) then EdgeColor.blue else EdgeColor.red) =
      EdgeColor.red) ↔ (SimpleGraph.pathGraph 4).Adj u v
  revert u v
  decide

/-- Two vertices of `oneBlueFourCycle` are adjacent in `blueGraph` iff they form `s(3, 0)`. -/
theorem oneBlueFourCycle_blueGraph_adj (u v : Fin 4) :
    oneBlueFourCycle.blueGraph.Adj u v ↔ s(u, v) = s((3 : Fin 4), (0 : Fin 4)) := by
  rw [EdgeColoredGraph.blueGraph_adj]
  change (∃ h : (SimpleGraph.cycleGraph 4).Adj u v,
    (if s(u, v) = s((3 : Fin 4), (0 : Fin 4)) then EdgeColor.blue else EdgeColor.red) =
      EdgeColor.blue) ↔ s(u, v) = s((3 : Fin 4), (0 : Fin 4))
  revert u v
  decide

/-- `oneBlueFourCycle` has exactly `3` red edges. -/
@[simp]
theorem oneBlueFourCycle_redEdgeCount : oneBlueFourCycle.redEdgeCount = 3 := by
  rw [EdgeColoredGraph.redEdgeCount_def, oneBlueFourCycle_redGraph, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet]
  decide

/-- `oneBlueFourCycle` has exactly `1` blue edge. -/
@[simp]
theorem oneBlueFourCycle_blueEdgeCount : oneBlueFourCycle.blueEdgeCount = 1 := by
  rw [EdgeColoredGraph.blueEdgeCount_def]
  have hbij : Function.Bijective (fun _ : Unit ↦
      (⟨s((3 : Fin 4), (0 : Fin 4)), (oneBlueFourCycle_blueGraph_adj 3 0).mpr rfl⟩ :
        oneBlueFourCycle.blueGraph.edgeSet)) := by
    refine ⟨fun _ _ _ ↦ rfl, ?_⟩
    rintro ⟨e, he⟩
    refine ⟨(), Subtype.ext ?_⟩
    induction e using Sym2.ind with | _ u v =>
    exact ((oneBlueFourCycle_blueGraph_adj u v).mp he).symm
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_unique]

/-- `oneBlueFourCycle` has `4` edges in total. -/
@[simp]
theorem oneBlueFourCycle_edgeCount : oneBlueFourCycle.edgeCount = 4 := by
  rw [EdgeColoredGraph.edgeCount_eq_red_add_blue, oneBlueFourCycle_redEdgeCount,
    oneBlueFourCycle_blueEdgeCount]

private def cycleFourRot (k : Fin 4) :
    SimpleGraph.cycleGraph 4 ≃g SimpleGraph.cycleGraph 4 where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro a b
    change (SimpleGraph.cycleGraph 4).Adj (a + k) (b + k) ↔ (SimpleGraph.cycleGraph 4).Adj a b
    revert k a b
    decide

private lemma exists_cycleFourRot_map_edge {a b : Fin 4}
    (hab : (SimpleGraph.cycleGraph 4).Adj a b) :
    ∃ k : Fin 4, s(a + k, b + k) = s((3 : Fin 4), (0 : Fin 4)) := by
  revert a b hab
  decide

private lemma nonempty_coloredHomEquivOneBlueFourCycle {V W : Type*}
    (H : EdgeColoredGraph V) (e₀ : H.graph ≃g SimpleGraph.cycleGraph 4)
    (hblue : H.blueEdgeCount = 1) (G : EdgeColoredGraph W) :
    Nonempty (ColoredHom H G ≃ ColoredHom oneBlueFourCycle G) := by
  have hcard1 : Nat.card H.blueGraph.edgeSet = 1 := hblue
  obtain ⟨eb₀, heb₀_uniq⟩ := Nat.card_eq_one_iff_exists.mp hcard1
  have hex_uv : ∃ p : V × V, s(p.1, p.2) = eb₀.1 ∧ H.blueGraph.Adj p.1 p.2 := by
    rcases eb₀ with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨(u, v), rfl, he⟩
  obtain ⟨⟨u₀, v₀⟩, huv_eq, huv_blue⟩ := hex_uv
  have huv_adj : (SimpleGraph.cycleGraph 4).Adj (e₀ u₀) (e₀ v₀) :=
    e₀.map_rel_iff.mpr (H.blueGraph_le huv_blue)
  obtain ⟨k, hk⟩ := exists_cycleFourRot_map_edge huv_adj
  let e : H.graph ≃g SimpleGraph.cycleGraph 4 := (cycleFourRot k).comp e₀
  have he_edge : ∀ u v : V, s(e u, e v) = s((3 : Fin 4), (0 : Fin 4)) ↔ s(u, v) = eb₀.1 := by
    intro u v
    rw [← hk, ← huv_eq]
    change Sym2.map e s(u, v) = Sym2.map e s(u₀, v₀) ↔ s(u, v) = s(u₀, v₀)
    exact (Sym2.map.injective e.injective).eq_iff
  have hblue_iff : ∀ u v : V,
      H.blueGraph.Adj u v ↔ oneBlueFourCycle.blueGraph.Adj (e u) (e v) := by
    intro u v
    rw [oneBlueFourCycle_blueGraph_adj, he_edge]
    constructor
    · intro h
      exact congrArg Subtype.val (heb₀_uniq ⟨s(u, v), h⟩)
    · intro h
      change s(u, v) ∈ H.blueGraph.edgeSet
      rw [h]
      exact eb₀.2
  have hred_iff : ∀ u v : V,
      H.redGraph.Adj u v ↔ oneBlueFourCycle.redGraph.Adj (e u) (e v) := by
    intro u v
    constructor
    · intro h
      have hadj : oneBlueFourCycle.graph.Adj (e u) (e v) := by
        rw [oneBlueFourCycle_graph]
        exact e.map_rel_iff.mpr (H.redGraph_le h)
      have hnb : ¬ oneBlueFourCycle.blueGraph.Adj (e u) (e v) := by
        rw [← hblue_iff]
        exact SimpleGraph.disjoint_left.mp H.disjoint_redGraph_blueGraph u v h
      rw [← oneBlueFourCycle.redGraph_sup_blueGraph, SimpleGraph.sup_adj] at hadj
      rcases hadj with hr | hb
      · exact hr
      · exact False.elim (hnb hb)
    · intro h
      have hadjC : oneBlueFourCycle.graph.Adj (e u) (e v) := oneBlueFourCycle.redGraph_le h
      rw [oneBlueFourCycle_graph] at hadjC
      have hadj : H.graph.Adj u v := e.map_rel_iff.mp hadjC
      have hnb : ¬ H.blueGraph.Adj u v := by
        rw [hblue_iff]
        exact SimpleGraph.disjoint_left.mp oneBlueFourCycle.disjoint_redGraph_blueGraph
          (e u) (e v) h
      rw [← H.redGraph_sup_blueGraph, SimpleGraph.sup_adj] at hadj
      rcases hadj with hr | hb
      · exact hr
      · exact False.elim (hnb hb)
  let eSub :
      {f : V → W // ∀ u v,
        (H.redGraph.Adj u v → G.redGraph.Adj (f u) (f v)) ∧
        (H.blueGraph.Adj u v → G.blueGraph.Adj (f u) (f v))} ≃
      {g : Fin 4 → W // ∀ a b,
        (oneBlueFourCycle.redGraph.Adj a b → G.redGraph.Adj (g a) (g b)) ∧
        (oneBlueFourCycle.blueGraph.Adj a b → G.blueGraph.Adj (g a) (g b))} :=
    { toFun := fun f ↦
        ⟨fun a ↦ f.1 (e.symm a), fun a b ↦
          ⟨fun hr ↦ (f.2 (e.symm a) (e.symm b)).1
            ((hred_iff (e.symm a) (e.symm b)).mpr
              (by simpa [e.apply_symm_apply] using hr)),
           fun hb ↦ (f.2 (e.symm a) (e.symm b)).2
            ((hblue_iff (e.symm a) (e.symm b)).mpr
              (by simpa [e.apply_symm_apply] using hb))⟩⟩
      invFun := fun g ↦
        ⟨fun u ↦ g.1 (e u), fun u v ↦
          ⟨fun hr ↦ (g.2 (e u) (e v)).1 ((hred_iff u v).mp hr),
           fun hb ↦ (g.2 (e u) (e v)).2 ((hblue_iff u v).mp hb)⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun u ↦ congrArg f.1 (e.symm_apply_apply u))
      right_inv := fun g ↦ Subtype.ext (funext fun a ↦ congrArg g.1 (e.apply_symm_apply a)) }
  exact ⟨(ColoredHom.equivSubtype H G).trans
    (eSub.trans (ColoredHom.equivSubtype oneBlueFourCycle G).symm)⟩

/-- Any edge-colored `4`-cycle `H` with `H.blueEdgeCount = 1` has the same homomorphism count into
`G` as `oneBlueFourCycle`. -/
theorem homCount_fourCycle_one_blue_eq {V W : Type*}
    (H : EdgeColoredGraph V) (hcycle : Nonempty (H.graph ≃g SimpleGraph.cycleGraph 4))
    (hblue : H.blueEdgeCount = 1) (G : EdgeColoredGraph W) :
    homCount H G = homCount oneBlueFourCycle G := by
  obtain ⟨e₀⟩ := hcycle
  obtain ⟨eHom⟩ := nonempty_coloredHomEquivOneBlueFourCycle H e₀ hblue G
  rw [homCount_def, homCount_def]
  exact Nat.card_congr eHom

/-- Any finite edge-colored `4`-cycle `H` with `H.blueEdgeCount = 1` has the same homomorphism
density in `G` as `oneBlueFourCycle`. -/
theorem homDensity_fourCycle_one_blue_eq {V W : Type*} [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (hcycle : Nonempty (H.graph ≃g SimpleGraph.cycleGraph 4))
    (hblue : H.blueEdgeCount = 1) (G : EdgeColoredGraph W) :
    homDensity H G = homDensity oneBlueFourCycle G := by
  obtain ⟨e₀⟩ := hcycle
  have hcardV : Fintype.card V = Fintype.card (Fin 4) := Fintype.card_congr e₀.toEquiv
  rw [homDensity_def, homDensity_def, homCount_fourCycle_one_blue_eq H ⟨e₀⟩ hblue G, hcardV]

private def oneBlueSumRedCycleToRedPath {W : Type*} (G : EdgeColoredGraph W) :
    ColoredHom oneBlueFourCycle G ⊕ (SimpleGraph.cycleGraph 4 →g G.redGraph) →
      (SimpleGraph.pathGraph 4 →g G.redGraph)
  | Sum.inl φ =>
    { toFun := φ
      map_rel' := fun huv ↦ φ.map_red_adj (oneBlueFourCycle_redGraph.symm ▸ huv) }
  | Sum.inr ψ =>
    { toFun := ψ
      map_rel' := fun huv ↦ ψ.map_rel (SimpleGraph.pathGraph_le_cycleGraph huv) }

private lemma oneBlueSumRedCycleToRedPath_injective {W : Type*} (G : EdgeColoredGraph W) :
    Function.Injective (oneBlueSumRedCycleToRedPath G) := by
  have hcross : ∀ (φ : ColoredHom oneBlueFourCycle G)
      (ψ : SimpleGraph.cycleGraph 4 →g G.redGraph),
      oneBlueSumRedCycleToRedPath G (Sum.inl φ) ≠
        oneBlueSumRedCycleToRedPath G (Sum.inr ψ) := by
    intro φ ψ hab
    have h3 : φ 3 = ψ 3 := DFunLike.congr_fun hab 3
    have h0 : φ 0 = ψ 0 := DFunLike.congr_fun hab 0
    have hblue : G.blueGraph.Adj (φ 3) (φ 0) :=
      φ.map_blue_adj ((oneBlueFourCycle_blueGraph_adj 3 0).mpr rfl)
    have hred : G.redGraph.Adj (φ 3) (φ 0) := h3 ▸ h0 ▸ ψ.map_rel (by decide)
    exact SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph (φ 3) (φ 0) hred hblue
  intro a b hab
  rcases a with φ₁ | ψ₁ <;> rcases b with φ₂ | ψ₂
  · congr 1; ext i; exact DFunLike.congr_fun hab i
  · exact False.elim (hcross φ₁ ψ₂ hab)
  · exact False.elim (hcross φ₂ ψ₁ hab.symm)
  · congr 1; ext i; exact DFunLike.congr_fun hab i

/-- Algebraic-expansion count inequality for `oneBlueFourCycle`: for any finite edge-colored
graph `G`, the number of color-preserving homomorphisms from `oneBlueFourCycle` into `G` plus the
number of homomorphisms from `SimpleGraph.cycleGraph 4` into `G.redGraph` is at most the number of
homomorphisms from `SimpleGraph.pathGraph 4` into `G.redGraph`. -/
theorem homCount_oneBlueFourCycle_add_card_cycleGraph_four_le {W : Type*} [Finite W]
    (G : EdgeColoredGraph W) :
    homCount oneBlueFourCycle G + Nat.card (SimpleGraph.cycleGraph 4 →g G.redGraph) ≤
      Nat.card (SimpleGraph.pathGraph 4 →g G.redGraph) := by
  rw [homCount_def, ← Nat.card_sum]
  exact Nat.card_le_card_of_injective (oneBlueSumRedCycleToRedPath G)
    (oneBlueSumRedCycleToRedPath_injective G)

/-- Algebraic-expansion density inequality for `oneBlueFourCycle`: for any finite edge-colored
graph `G`,
`homDensity oneBlueFourCycle G + homDensityFin (SimpleGraph.cycleGraph 4) G.redGraph ≤
homDensityFin (SimpleGraph.pathGraph 4) G.redGraph`. -/
theorem homDensity_oneBlueFourCycle_add_homDensityFin_cycleGraph_four_le {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity oneBlueFourCycle G + homDensityFin (SimpleGraph.cycleGraph 4) G.redGraph ≤
      homDensityFin (SimpleGraph.pathGraph 4) G.redGraph := by
  rw [homDensity_def, homDensityFin_def, homDensityFin_def, Fintype.card_fin, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast homCount_oneBlueFourCycle_add_card_cycleGraph_four_le G

private def finFourEquivQuad (W : Type*) : (Fin 4 → W) ≃ W × W × W × W where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun
    | (a, _, _, _), 0 => a
    | (_, b, _, _), 1 => b
    | (_, _, c, _), 2 => c
    | (_, _, _, d), 3 => d
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

private lemma pathGraph_four_hom_iff {W : Type*} (R : SimpleGraph W) (f : Fin 4 → W) :
    (∀ i j : Fin 4, (SimpleGraph.pathGraph 4).Adj i j → R.Adj (f i) (f j)) ↔
      R.Adj (f 0) (f 1) ∧ R.Adj (f 1) (f 2) ∧ R.Adj (f 2) (f 3) := by
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide)⟩, ?_⟩
  rintro ⟨h01, h12, h23⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
      exact h23 | exact h23.symm | exact False.elim (by revert hij; decide)

private lemma cycleGraph_four_hom_iff {W : Type*} (R : SimpleGraph W) (f : Fin 4 → W) :
    (∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j → R.Adj (f i) (f j)) ↔
      R.Adj (f 0) (f 1) ∧ R.Adj (f 1) (f 2) ∧ R.Adj (f 2) (f 3) ∧ R.Adj (f 0) (f 3) := by
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide), h 0 3 (by decide)⟩,
    ?_⟩
  rintro ⟨h01, h12, h23, h03⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
      exact h23 | exact h23.symm | exact h03 | exact h03.symm |
      exact False.elim (by revert hij; decide)

private lemma card_pathGraph_four_hom_eq_sum {W : Type*} [Fintype W] (R : SimpleGraph W)
    [DecidableRel R.Adj] :
    (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) =
      ∑ u₀ : W, ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
        (if R.Adj u₀ u₁ then (1 : ℝ) else 0) *
          (if R.Adj u₁ u₂ then (1 : ℝ) else 0) *
          (if R.Adj u₂ u₃ then (1 : ℝ) else 0) := by
  rw [SimpleGraph.card_hom_eq_card_adjPreservingMaps]
  let eQuad :
      {f : Fin 4 → W // ∀ i j, (SimpleGraph.pathGraph 4).Adj i j → R.Adj (f i) (f j)} ≃
      {t : W × W × W × W // R.Adj t.1 t.2.1 ∧ R.Adj t.2.1 t.2.2.1 ∧ R.Adj t.2.2.1 t.2.2.2} :=
    (Equiv.subtypeEquiv (finFourEquivQuad W) fun f ↦ pathGraph_four_hom_iff R f)
  rw [Nat.card_congr eQuad, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
    Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun u₃ _ ↦ ?_
  split_ifs <;> simp_all

private lemma card_cycleGraph_four_hom_eq_sum {W : Type*} [Fintype W] (R : SimpleGraph W)
    [DecidableRel R.Adj] :
    (Nat.card (SimpleGraph.cycleGraph 4 →g R) : ℝ) =
      ∑ u₀ : W, ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
        (if R.Adj u₀ u₁ then (1 : ℝ) else 0) *
          (if R.Adj u₁ u₂ then (1 : ℝ) else 0) *
          (if R.Adj u₂ u₃ then (1 : ℝ) else 0) *
          (if R.Adj u₀ u₃ then (1 : ℝ) else 0) := by
  rw [SimpleGraph.card_hom_eq_card_adjPreservingMaps]
  let eQuad :
      {f : Fin 4 → W // ∀ i j, (SimpleGraph.cycleGraph 4).Adj i j → R.Adj (f i) (f j)} ≃
      {t : W × W × W × W //
        R.Adj t.1 t.2.1 ∧ R.Adj t.2.1 t.2.2.1 ∧ R.Adj t.2.2.1 t.2.2.2 ∧ R.Adj t.1 t.2.2.2} :=
    (Equiv.subtypeEquiv (finFourEquivQuad W) fun f ↦ cycleGraph_four_hom_iff R f)
  rw [Nat.card_congr eQuad, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
    Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun u₃ _ ↦ ?_
  split_ifs <;> simp_all

/-- Exact count form of the `4`-cycle domination inequality: for every finite simple graph `R` on
`W`, `Nat.card (SimpleGraph.pathGraph 4 →g R) ^ 4 ≤ Fintype.card W ^ 4 *
Nat.card (SimpleGraph.cycleGraph 4 →g R) ^ 3`. -/
theorem card_pathGraph_four_hom_pow_four_le {W : Type*} [Fintype W] (R : SimpleGraph W) :
    Nat.card (SimpleGraph.pathGraph 4 →g R) ^ 4 ≤
      Fintype.card W ^ 4 * Nat.card (SimpleGraph.cycleGraph 4 →g R) ^ 3 := by
  classical
  let A : W → W → ℝ := fun u v ↦ if R.Adj u v then 1 else 0
  have hA_symm : ∀ u v : W, A u v = A v u := fun u v ↦ by
    dsimp [A]
    simp only [R.adj_comm]
  let d : W → ℝ := fun u ↦ ∑ v : W, A u v
  let c : W → W → ℝ := fun u x ↦ ∑ v : W, A u v * A v x
  let w2 : W → ℝ := fun x ↦ ∑ u : W, c u x
  let N : ℝ := Fintype.card W
  let P2 : ℝ := ∑ x : W, d x ^ 2
  let P3 : ℝ := ∑ x : W, d x * w2 x
  let P4 : ℝ := ∑ x : W, w2 x ^ 2
  let C4 : ℝ := ∑ x : W, ∑ u : W, c u x ^ 2
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hP4_nn : 0 ≤ P4 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hones : ∑ _x : W, (1 : ℝ) ^ 2 = N := by
    simp [N]
  have hw2_eq : ∀ x : W, w2 x = ∑ v : W, d v * A v x := fun x ↦ by
    dsimp [w2, c, d]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ hA_symm u v
  have hP2_sum_w2 : ∑ x : W, (1 : ℝ) * w2 x = P2 := by
    simp_rw [one_mul, hw2_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum, ← sq]
  have hP3_eq : (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) = P3 := by
    rw [card_pathGraph_four_hom_eq_sum]
    change (∑ u₀ : W, ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
      A u₀ u₁ * A u₁ u₂ * A u₂ u₃) = ∑ x : W, d x * w2 x
    have hstep1 : ∀ u₀ u₁ u₂ : W,
        ∑ u₃ : W, A u₀ u₁ * A u₁ u₂ * A u₂ u₃ = (A u₀ u₁ * A u₁ u₂) * d u₂ := fun u₀ u₁ u₂ ↦ by
      rw [← Finset.mul_sum]
    simp_rw [hstep1]
    have hstep2 : ∀ u₀ : W,
        ∑ u₁ : W, ∑ u₂ : W, (A u₀ u₁ * A u₁ u₂) * d u₂ =
          ∑ u₂ : W, c u₀ u₂ * d u₂ := fun u₀ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [← Finset.sum_mul]
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, mul_comm]
  have hC4_eq : (Nat.card (SimpleGraph.cycleGraph 4 →g R) : ℝ) = C4 := by
    rw [card_cycleGraph_four_hom_eq_sum]
    change (∑ u₀ : W, ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
      A u₀ u₁ * A u₁ u₂ * A u₂ u₃ * A u₀ u₃) = ∑ x : W, ∑ u : W, c u x ^ 2
    have hstep1 : ∀ u₀ u₁ u₂ : W,
        ∑ u₃ : W, A u₀ u₁ * A u₁ u₂ * A u₂ u₃ * A u₀ u₃ =
          (A u₀ u₁ * A u₁ u₂) * c u₀ u₂ := fun u₀ u₁ u₂ ↦ by
      have hcomm3 : ∀ u₃ : W,
          A u₀ u₁ * A u₁ u₂ * A u₂ u₃ * A u₀ u₃ =
            (A u₀ u₁ * A u₁ u₂) * (A u₀ u₃ * A u₃ u₂) := fun u₃ ↦ by
        rw [hA_symm u₂ u₃]
        ring
      simp_rw [hcomm3]
      rw [← Finset.mul_sum]
    simp_rw [hstep1]
    have hstep2 : ∀ u₀ : W,
        ∑ u₁ : W, ∑ u₂ : W, (A u₀ u₁ * A u₁ u₂) * c u₀ u₂ =
          ∑ u₂ : W, c u₀ u₂ ^ 2 := fun u₀ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [← Finset.sum_mul, ← sq]
    simp_rw [hstep2]
    exact Finset.sum_comm
  have hCS1 : P3 ^ 2 ≤ P2 * P4 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d w2
  have hCS2 : P2 ^ 2 ≤ N * P4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : W ↦ (1 : ℝ)) w2
    rwa [hP2_sum_w2, hones] at h
  have hCS3 : P4 ≤ N * C4 := by
    have hx : ∀ x : W, w2 x ^ 2 ≤ N * ∑ u : W, c u x ^ 2 := fun x ↦ by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : W ↦ (1 : ℝ)) (fun u ↦ c u x)
      simpa [w2, hones] using h
    calc P4 = ∑ x : W, w2 x ^ 2 := rfl
      _ ≤ ∑ x : W, N * ∑ u : W, c u x ^ 2 := Finset.sum_le_sum fun x _ ↦ hx x
      _ = N * C4 := by rw [← Finset.mul_sum]
  have hreal : P3 ^ 4 ≤ N ^ 4 * C4 ^ 3 := by
    calc P3 ^ 4 = (P3 ^ 2) ^ 2 := by ring
      _ ≤ (P2 * P4) ^ 2 := pow_le_pow_left₀ (sq_nonneg P3) hCS1 2
      _ = P2 ^ 2 * P4 ^ 2 := by ring
      _ ≤ (N * P4) * P4 ^ 2 := mul_le_mul_of_nonneg_right hCS2 (sq_nonneg P4)
      _ = N * P4 ^ 3 := by ring
      _ ≤ N * (N * C4) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP4_nn hCS3 3) hN_nn
      _ = N ^ 4 * C4 ^ 3 := by ring
  rw [← hP3_eq, ← hC4_eq] at hreal
  dsimp only [N] at hreal
  exact_mod_cast hreal

/-- Weakly-norming `4`-cycle domination inequality: for every finite simple graph `R`,
`homDensityFin (SimpleGraph.pathGraph 4) R ^ (4 / 3) ≤
homDensityFin (SimpleGraph.cycleGraph 4) R`. -/
theorem homDensityFin_pathGraph_four_rpow_le_cycleGraph_four {W : Type*} [Fintype W]
    (R : SimpleGraph W) :
    homDensityFin (SimpleGraph.pathGraph 4) R ^ ((4 : ℝ) / 3) ≤
      homDensityFin (SimpleGraph.cycleGraph 4) R := by
  let p := homDensityFin (SimpleGraph.pathGraph 4) R
  let c := homDensityFin (SimpleGraph.cycleGraph 4) R
  have hp_nn : 0 ≤ p := homDensityFin_nonneg _ R
  have hc_nn : 0 ≤ c := homDensityFin_nonneg _ R
  have hp4_le_c3 : p ^ 4 ≤ c ^ 3 := by
    dsimp [p, c]
    rw [homDensityFin_def, homDensityFin_def, Fintype.card_fin, div_pow, div_pow,
      ← pow_mul, ← pow_mul]
    by_cases hW : Fintype.card W = 0
    · simp [hW]
    · have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
      have hcnt :
          (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) ^ 4 ≤
            (Fintype.card W : ℝ) ^ 4 *
              (Nat.card (SimpleGraph.cycleGraph 4 →g R) : ℝ) ^ 3 := by
        exact_mod_cast card_pathGraph_four_hom_pow_four_le R
      calc (Nat.card (SimpleGraph.pathGraph 4 →g R) : ℝ) ^ 4 / (Fintype.card W : ℝ) ^ 16
          ≤ ((Fintype.card W : ℝ) ^ 4 *
              (Nat.card (SimpleGraph.cycleGraph 4 →g R) : ℝ) ^ 3) /
                (Fintype.card W : ℝ) ^ 16 :=
            div_le_div_of_nonneg_right hcnt (by positivity)
        _ = (Nat.card (SimpleGraph.cycleGraph 4 →g R) : ℝ) ^ 3 / (Fintype.card W : ℝ) ^ 12 := by
            have hpow : (Fintype.card W : ℝ) ^ 16 =
                (Fintype.card W : ℝ) ^ 4 * (Fintype.card W : ℝ) ^ 12 := by ring
            rw [hpow, mul_div_mul_left _ _ (pow_ne_zero 4 hW_pos.ne')]
  have hrpow := Real.rpow_le_rpow (pow_nonneg hp_nn 4) hp4_le_c3 (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hlhs : (p ^ 4) ^ ((1 : ℝ) / 3) = p ^ ((4 : ℝ) / 3) := by
    have hexp : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (4 : ℝ) / 3 := by norm_num
    rw [← Real.rpow_natCast p 4, ← Real.rpow_mul hp_nn, hexp]
  have hrhs : (c ^ 3) ^ ((1 : ℝ) / 3) = c := by
    have hexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc_nn, hexp, Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

private lemma sub_rpow_four_div_three_le {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ ((4 : ℝ) / 3) ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 3 := by
  let s : ℝ := x ^ ((1 : ℝ) / 3)
  have hs_nn : 0 ≤ s := Real.rpow_nonneg hx _
  have hs3 : s ^ 3 = x := by
    have hexp : ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hx, hexp, Real.rpow_one]
  have hs4 : s ^ 4 = x ^ ((4 : ℝ) / 3) := by
    have hexp : ((1 : ℝ) / 3) * ((4 : ℕ) : ℝ) = (4 : ℝ) / 3 := by norm_num
    rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hx, hexp]
  rw [← hs4, ← hs3]
  have hid : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 3 - (s ^ 3 - s ^ 4) =
      (4 * s - 3) ^ 2 * (16 * s ^ 2 + 8 * s + 3) / 256 := by ring
  have hnn : 0 ≤ (4 * s - 3) ^ 2 * (16 * s ^ 2 + 8 * s + 3) / 256 := by positivity
  linarith

/-- Combining algebraic expansion with the `4`-cycle domination inequality bounds
`homDensity oneBlueFourCycle G` above by `x - x ^ (4 / 3)`, where `x` is the `pathGraph 4`
homomorphism density in `G.redGraph`. -/
theorem homDensity_oneBlueFourCycle_le_sub_rpow {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity oneBlueFourCycle G ≤
      homDensityFin (SimpleGraph.pathGraph 4) G.redGraph -
        homDensityFin (SimpleGraph.pathGraph 4) G.redGraph ^ ((4 : ℝ) / 3) := by
  have hexp := homDensity_oneBlueFourCycle_add_homDensityFin_cycleGraph_four_le G
  have hdom := homDensityFin_pathGraph_four_rpow_le_cycleGraph_four G.redGraph
  linarith

/-- For every finite red/blue edge-colored graph `G`, the homomorphism density of
`oneBlueFourCycle` in `G` is at most `(1 / 4) * (3 / 4) ^ 3`. -/
theorem homDensity_oneBlueFourCycle_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homDensity oneBlueFourCycle G ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 3 :=
  (homDensity_oneBlueFourCycle_le_sub_rpow G).trans
    (sub_rpow_four_div_three_le (homDensityFin_nonneg _ G.redGraph))

/-- If `H` is any finite red/blue edge-colored `4`-cycle with `H.blueEdgeCount = 1`, then for
every finite edge-colored graph `G`, `homDensity H G ≤ (1 / 4) * (3 / 4) ^ 3`. -/
theorem homDensity_fourCycle_one_blue_le {V W : Type*} [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (hcycle : Nonempty (H.graph ≃g SimpleGraph.cycleGraph 4))
    (hblue : H.blueEdgeCount = 1) (G : EdgeColoredGraph W) :
    homDensity H G ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 3 := by
  rw [homDensity_fourCycle_one_blue_eq H hcycle hblue G]
  exact homDensity_oneBlueFourCycle_le G

/-- Non-vacuity witness: `oneBlueFourCycle` admits a color-preserving homomorphism into itself,
so `0 < homDensity oneBlueFourCycle oneBlueFourCycle`. -/
theorem homDensity_oneBlueFourCycle_self_pos :
    0 < homDensity oneBlueFourCycle oneBlueFourCycle := by
  rw [homDensity_def]
  have hpos : 0 < homCount oneBlueFourCycle oneBlueFourCycle := by
    rw [homCount_def]
    have _ : Nonempty (ColoredHom oneBlueFourCycle oneBlueFourCycle) :=
      ⟨ColoredHom.id oneBlueFourCycle⟩
    exact Nat.card_pos
  have hposR : (0 : ℝ) < (homCount oneBlueFourCycle oneBlueFourCycle : ℝ) :=
    Nat.cast_pos.mpr hpos
  positivity

end OneBlueFourCycle

end Papers.arxiv_2505_03903

end
