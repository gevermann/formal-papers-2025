module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2512_08138.GamesAndEquilibria
public import TauCeti.Analysis.Convex.Intrinsic

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Strategic Robustness, Tangent/Polar Cones, and Solid Cone Approximation

Formalization under standard Lean axioms of tangent and polar cones with canonical bridges to
`Optimization.radialCone`, `Optimization.bouligandTangentCone`, `Optimization.polarCone`, and
`Optimization.normalCone`, the payoff-gradient game distance, strategic robustness and its
three-way geometric characterization, the intrinsic-interior impossibility result, the solid cone
approximation lemma and polyhedral outer cone cover, and 2-player quadratic game witnesses from
Section 3.2, Appendix A.1, and Appendix B of Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas
Bambos, and Jose Blanchet, *Robust equilibria in continuous games: From strategic to dynamic
robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **Cones & `Optimization` bridges**: `tangentCone`, `polarCone`,
  `tangentCone_eq_closure_radialCone`, `tangentCone_eq_bouligandTangentCone`,
  `polarCone_eq_optimization_polarCone`, `polarCone_eq_normalCone`,
  `ContinuousGame.mem_tangentCone_feasibleSet_iff`.
- **Strategic robustness** (§3.2 & Appendix B): `ContinuousGame.gradGameDist`,
  `ContinuousGame.IsStrategicallyRobust`, `ContinuousGame.isStrategicallyRobust_tfae`,
  `ContinuousGame.isStrategicallyRobust_tfae_normalCone`,
  `ContinuousGame.isStrategicallyRobust_iff_mem_interior_normalCone`,
  `ContinuousGame.isStrategicallyRobust_iff_bouligandTangentCone`,
  `ContinuousGame.inner_neg_of_isStrategicallyRobust`,
  `ContinuousGame.not_isStrategicallyRobust_of_mem_intrinsicInterior`.
- **Solid cone & polyhedral cover** (Appendix A.1): `exists_fgCone_interior_subset_interior`,
  `exists_fgCone_interior_subset_pointedCone`,
  `not_fgCone_subset_interior_of_zero_notMem_interior`,
  `exists_finset_unit_tangentCone_subset_hull_and_neg_inner`.
- **Quadratic game witnesses**: `unitBox2D`, `robustQuadraticGame`,
  `exists_robustQuadraticGame_witness`, `interiorQuadraticGame`,
  `exists_interiorQuadraticGame_witness`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Metric Set
open scoped BigOperators InnerProductSpace Topology

/-! ### Section 1: Tangent and Polar Cones & Canonical `Optimization` Bridges -/

section ConesAndBridges

section NormedCones
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ray-closure tangent cone `closure {d | ∃ t > 0, x + t • d ∈ X}` of `X` at `x`. -/
def tangentCone (X : Set F) (x : F) : Set F := closure {d : F | ∃ t : ℝ, 0 < t ∧ x + t • d ∈ X}
/-- Definitional unfolding of `tangentCone`. -/
theorem tangentCone_def (X : Set F) (x : F) :
    tangentCone X x = closure {d : F | ∃ t : ℝ, 0 < t ∧ x + t • d ∈ X} := by rfl
@[simp, grind =] theorem mem_tangentCone_iff {X : Set F} {x d : F} :
    d ∈ tangentCone X x ↔ d ∈ closure {d : F | ∃ t : ℝ, 0 < t ∧ x + t • d ∈ X} := by rfl
/-- Topological closedness of `tangentCone X x`. -/
theorem isClosed_tangentCone (X : Set F) (x : F) : IsClosed (tangentCone X x) := by
  rw [tangentCone_def]; exact isClosed_closure
/-- Zero belongs to `tangentCone X x` whenever `x ∈ X`. -/
theorem zero_mem_tangentCone {X : Set F} {x : F} (hx : x ∈ X) : (0 : F) ∈ tangentCone X x := by
  rw [mem_tangentCone_iff]; exact subset_closure ⟨1, one_pos, by simpa using hx⟩
/-- Every chord `y - x` with `y ∈ X` belongs to `tangentCone X x`. -/
theorem sub_mem_tangentCone {X : Set F} {x y : F} (hy : y ∈ X) : y - x ∈ tangentCone X x := by
  rw [mem_tangentCone_iff]; exact subset_closure ⟨1, one_pos, by simpa using hy⟩
/-- Positive scalar invariance of `tangentCone X x`. -/
theorem smul_mem_tangentCone_of_pos {X : Set F} {x d : F} {c : ℝ} (hc : 0 < c)
    (hd : d ∈ tangentCone X x) : c • d ∈ tangentCone X x := by
  rw [mem_tangentCone_iff] at hd ⊢; let S : Set F := {w : F | ∃ t : ℝ, 0 < t ∧ x + t • w ∈ X}
  let h : F ≃ₜ F := Homeomorph.smulOfNeZero c hc.ne'
  have himg : h '' S = S := Set.ext fun w ↦ ⟨by
    rintro ⟨u, ⟨t, ht, hmem⟩, rfl⟩; refine ⟨t * c⁻¹, mul_pos ht (inv_pos.2 hc), ?_⟩
    change x + (t * c⁻¹) • (c • u) ∈ X; rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one],
    fun ⟨t, ht, hmem⟩ ↦ ⟨c⁻¹ • w, ⟨t * c, mul_pos ht hc, by
      rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]⟩, smul_inv_smul₀ hc.ne' w⟩⟩
  have hmem_img : h d ∈ h '' closure S := ⟨d, hd, rfl⟩
  rw [h.image_closure, himg] at hmem_img; exact hmem_img
/-- Nonnegative scalar invariance of `tangentCone X x` when `x ∈ X`. -/
theorem smul_mem_tangentCone_of_nonneg {X : Set F} {x d : F} (hx : x ∈ X) {c : ℝ} (hc : 0 ≤ c)
    (hd : d ∈ tangentCone X x) : c • d ∈ tangentCone X x := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [zero_smul]; exact zero_mem_tangentCone hx
  · exact smul_mem_tangentCone_of_pos hpos hd
/-- Convexity of `tangentCone X x` when `X` is convex. -/
theorem convex_tangentCone {X : Set F} {x : F} (hX : Convex ℝ X) : Convex ℝ (tangentCone X x) := by
  rw [tangentCone_def]; refine Convex.closure ?_
  intro d₁ ⟨t₁, ht₁, h1⟩ d₂ ⟨t₂, ht₂, h2⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using ⟨t₂, ht₂, h2⟩
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using ⟨t₁, ht₁, h1⟩
    · let t : ℝ := (a / t₁ + b / t₂)⁻¹; have ht_pos : 0 < t := inv_pos.2 (by positivity)
      let l₁ : ℝ := t * (a / t₁); let l₂ : ℝ := t * (b / t₂)
      have hl_sum : l₁ + l₂ = 1 := by dsimp only [l₁, l₂, t]; field_simp
      refine ⟨t, ht_pos, ?_⟩
      rw [show x + t • (a • d₁ + b • d₂) = l₁ • (x + t₁ • d₁) + l₂ • (x + t₂ • d₂) from by
        have h1' : l₁ * t₁ = t * a := by dsimp only [l₁]; field_simp
        have h2' : l₂ * t₂ = t * b := by dsimp only [l₂]; field_simp
        calc x + t • (a • d₁ + b • d₂) = (l₁ + l₂) • x + (t * a) • d₁ + (t * b) • d₂ := by
              rw [hl_sum, one_smul]; module
          _ = l₁ • (x + t₁ • d₁) + l₂ • (x + t₂ • d₂) := by rw [← h1', ← h2']; module]
      exact hX h1 h2 (by positivity) (by positivity) hl_sum
end NormedCones

section InnerCones
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Polar cone `{y | ∀ d ∈ tangentCone X x, ⟪y, d⟫_ℝ ≤ 0}` of `X` at `x`. -/
def polarCone (X : Set F) (x : F) : Set F := {y : F | ∀ d ∈ tangentCone X x, ⟪y, d⟫_ℝ ≤ 0}
/-- Definitional unfolding of `polarCone`. -/
theorem polarCone_def (X : Set F) (x : F) :
    polarCone X x = {y : F | ∀ d ∈ tangentCone X x, ⟪y, d⟫_ℝ ≤ 0} := by rfl
@[simp, grind =] theorem mem_polarCone_iff {X : Set F} {x y : F} :
    y ∈ polarCone X x ↔ ∀ d ∈ tangentCone X x, ⟪y, d⟫_ℝ ≤ 0 := by rfl
/-- Topological closedness of `polarCone X x`. -/
theorem isClosed_polarCone (X : Set F) (x : F) : IsClosed (polarCone X x) := by
  rw [show polarCone X x = ⋂ d ∈ tangentCone X x, {y : F | ⟪y, d⟫_ℝ ≤ 0} from by ext y; simp]
  exact isClosed_biInter fun d _ ↦ isClosed_le (continuous_id.inner continuous_const)
    continuous_const
/-- Convexity of `polarCone X x`. -/
theorem convex_polarCone (X : Set F) (x : F) : Convex ℝ (polarCone X x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _; rw [mem_polarCone_iff] at hy₁ hy₂ ⊢; intro d hd
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy₁ d hd))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy₂ d hd))
/-- Bundled `ConvexCone ℝ F` with carrier `polarCone X x`. -/
def polarConvexCone (X : Set F) (x : F) : ConvexCone ℝ F where
  carrier := polarCone X x
  smul_mem' c hc y hy := by
    rw [mem_polarCone_iff] at hy ⊢; intro d hd; rw [inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hy d hd)
  add_mem' y₁ hy₁ y₂ hy₂ := by
    rw [mem_polarCone_iff] at hy₁ hy₂ ⊢; intro d hd; rw [inner_add_left]
    exact add_nonpos (hy₁ d hd) (hy₂ d hd)
@[simp] theorem coe_polarConvexCone (X : Set F) (x : F) :
    (polarConvexCone X x : Set F) = polarCone X x := by rfl

/-- Bridge identifying `tangentCone X x` with `closure (Optimization.radialCone X x)`. -/
theorem tangentCone_eq_closure_radialCone {X : Set F} {x : F} (hx : x ∈ X) :
    tangentCone X x = closure (Optimization.radialCone X x) := by
  rw [tangentCone_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, Optimization.mem_radialCone_iff]
  refine ⟨fun ⟨t, ht, hmem⟩ ↦ ⟨hx, t⁻¹, inv_nonneg.2 ht.le, x + t • d, hmem, ?_⟩,
    fun ⟨_, s, hs, y, hy, hd⟩ ↦ ?_⟩
  · rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  · subst hd; rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact ⟨1, one_pos, by simpa using hx⟩
    · refine ⟨s⁻¹, inv_pos.2 hs_pos, ?_⟩; rw [inv_smul_smul₀ hs_pos.ne', add_sub_cancel]; exact hy
/-- Bridge identifying `tangentCone X x` with `Optimization.bouligandTangentCone X x`. -/
theorem tangentCone_eq_bouligandTangentCone {X : Set F} (hX : Convex ℝ X) {x : F} (hx : x ∈ X) :
    tangentCone X x = Optimization.bouligandTangentCone X x := by
  rw [tangentCone_eq_closure_radialCone hx,
    Optimization.bouligandTangentCone_eq_closure_radialCone hX hx]
/-- Bridge identifying `polarCone X x` with `Optimization.polarCone (tangentCone X x)`. -/
theorem polarCone_eq_optimization_polarCone (X : Set F) (x : F) :
    polarCone X x = Optimization.polarCone (tangentCone X x) := by
  ext y; simp [mem_polarCone_iff, Optimization.mem_polarCone_iff]
/-- Bridge identifying `polarCone X x` with `Optimization.normalCone X x` for `x ∈ X`. -/
theorem polarCone_eq_normalCone {X : Set F} {x : F} (hx : x ∈ X) :
    polarCone X x = Optimization.normalCone X x := by
  rw [polarCone_eq_optimization_polarCone, tangentCone_eq_closure_radialCone hx,
    Optimization.polarCone_closure, Optimization.polarCone_radialCone_eq_normalCone hx]
end InnerCones

end ConesAndBridges

/-! ### Section 2: Gradient Distance, Strategic Robustness, and Geometric Characterization -/

section StrategicRobustnessTheory

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Coordinate projection of the joint tangent cone. -/
theorem ContinuousGame.tangentCone_feasibleSet_coord (G : ContinuousGame N E) {xStar d : PiLp 2 E}
    (hd : d ∈ tangentCone G.feasibleSet xStar) (i : Fin N) :
    d i ∈ tangentCone (G.X i) (xStar i) := by
  rw [mem_tangentCone_iff] at hd ⊢
  exact (closure_mono (by
    rintro _ ⟨w, ⟨t, ht, hw⟩, rfl⟩; exact ⟨t, ht, ContinuousGame.mem_feasibleSet_iff.1 hw i⟩ :
    (fun y : PiLp 2 E ↦ y i) '' {w : PiLp 2 E | ∃ t : ℝ, 0 < t ∧ xStar + t • w ∈ G.feasibleSet} ⊆
      {w : E i | ∃ t : ℝ, 0 < t ∧ xStar i + t • w ∈ G.X i}))
    (image_closure_subset_closure_image (PiLp.continuous_apply 2 E i) ⟨d, hd, rfl⟩)

/-- Product decomposition of `tangentCone G.feasibleSet xStar` at `xStar ∈ G.feasibleSet`. -/
theorem ContinuousGame.mem_tangentCone_feasibleSet_iff (G : ContinuousGame N E)
    {xStar d : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet) :
    d ∈ tangentCone G.feasibleSet xStar ↔ ∀ i, d i ∈ tangentCone (G.X i) (xStar i) := by
  have : ∀ i, CompleteSpace (E i) := fun i ↦ FiniteDimensional.completeSpace ℝ (E i)
  rw [tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar, G.feasibleSet_eq_productSet]
  have hxProd : xStar ∈ Optimization.productSet G.X := by rwa [← G.feasibleSet_eq_productSet]
  rw [Optimization.bouligandTangentCone_productSet G.convex_X hxProd,
    Optimization.mem_productSet_iff]
  exact forall_congr' fun i ↦ by
    rw [← tangentCone_eq_bouligandTangentCone (G.convex_X i)
      (ContinuousGame.mem_feasibleSet_iff.1 hxStar i)]

/-- Payoff-gradient game distance `sup_{x ∈ G.feasibleSet} ‖G.payField x - G'.payField x‖`. -/
noncomputable def ContinuousGame.gradGameDist (G G' : ContinuousGame N E) : ℝ :=
  sSup ((fun x ↦ ‖G.payField x - G'.payField x‖) '' G.feasibleSet)
/-- Definitional unfolding of `ContinuousGame.gradGameDist`. -/
theorem ContinuousGame.gradGameDist_def (G G' : ContinuousGame N E) :
    G.gradGameDist G' = sSup ((fun x ↦ ‖G.payField x - G'.payField x‖) '' G.feasibleSet) := by rfl
private lemma ContinuousGame.bddAbove_grad_sub_image (G G' : ContinuousGame N E) :
    BddAbove ((fun x ↦ ‖G.payField x - G'.payField x‖) '' G.feasibleSet) :=
  (G.isCompact_feasibleSet.image (G.continuous_payField.sub G'.continuous_payField).norm).bddAbove
/-- Nonnegativity of `ContinuousGame.gradGameDist`. -/
theorem ContinuousGame.gradGameDist_nonneg (G G' : ContinuousGame N E) : 0 ≤ G.gradGameDist G' := by
  obtain ⟨x, hx⟩ := G.nonempty_feasibleSet
  exact (norm_nonneg _).trans (le_csSup (G.bddAbove_grad_sub_image G') ⟨x, hx, rfl⟩)
/-- Pointwise bound `‖G.payField x - G'.payField x‖ ≤ G.gradGameDist G'` for `x ∈ G.feasibleSet`. -/
theorem ContinuousGame.norm_payField_sub_le_gradGameDist {G G' : ContinuousGame N E}
    {x : PiLp 2 E} (hx : x ∈ G.feasibleSet) : ‖G.payField x - G'.payField x‖ ≤ G.gradGameDist G' :=
  le_csSup (G.bddAbove_grad_sub_image G') ⟨x, hx, rfl⟩
/-- Upper bound on `ContinuousGame.gradGameDist` from a uniform pointwise gradient bound. -/
theorem ContinuousGame.gradGameDist_le_of_forall {G G' : ContinuousGame N E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ G.feasibleSet, ‖G.payField x - G'.payField x‖ ≤ C) :
    G.gradGameDist G' ≤ C := by
  rw [ContinuousGame.gradGameDist_def]
  refine Real.sSup_le ?_ hC; rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Strategic robustness of `xStar` in `G` under `gradGameDist` perturbations. -/
def ContinuousGame.IsStrategicallyRobust (G : ContinuousGame N E) (xStar : PiLp 2 E) : Prop :=
  G.IsLocalNashEquilibrium xStar ∧
    ∃ ε > 0, ∀ G' : ContinuousGame N E, G'.X = G.X → G.gradGameDist G' < ε →
      G'.IsLocalNashEquilibrium xStar
/-- Definitional unfolding of `ContinuousGame.IsStrategicallyRobust`. -/
theorem ContinuousGame.isStrategicallyRobust_def (G : ContinuousGame N E) (xStar : PiLp 2 E) :
    G.IsStrategicallyRobust xStar ↔ G.IsLocalNashEquilibrium xStar ∧
      ∃ ε > 0, ∀ G' : ContinuousGame N E, G'.X = G.X → G.gradGameDist G' < ε →
        G'.IsLocalNashEquilibrium xStar := by rfl
@[simp, grind =] theorem ContinuousGame.isStrategicallyRobust_iff (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsStrategicallyRobust xStar ↔ G.IsLocalNashEquilibrium xStar ∧
      ∃ ε > 0, ∀ G' : ContinuousGame N E, G'.X = G.X → G.gradGameDist G' < ε →
        G'.IsLocalNashEquilibrium xStar := by rfl
/-- Every strategically robust profile is a local Nash equilibrium. -/
theorem ContinuousGame.IsStrategicallyRobust.isLocalNashEquilibrium {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (h : G.IsStrategicallyRobust xStar) : G.IsLocalNashEquilibrium xStar := h.1
/-- Feasibility of a strategically robust equilibrium. -/
theorem ContinuousGame.IsStrategicallyRobust.mem_feasibleSet {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (h : G.IsStrategicallyRobust xStar) : xStar ∈ G.feasibleSet :=
  h.isLocalNashEquilibrium.mem_feasibleSet

private lemma ContinuousGame.payField_mem_polarCone_of_isStampacchiaVI
    {G : ContinuousGame N E} {xStar : PiLp 2 E} (hvi : G.IsStampacchiaVI xStar) :
    G.payField xStar ∈ polarCone G.feasibleSet xStar := by
  rwa [polarCone_eq_normalCone hvi.mem_feasibleSet, ← G.isStampacchiaVI_iff_mem_normalCone]

private lemma ContinuousGame.isLocalNashEquilibrium_of_mem_interior_polarCone
    {G : ContinuousGame N E} {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet)
    (hint : G.payField xStar ∈ interior (polarCone G.feasibleSet xStar)) :
    G.IsLocalNashEquilibrium xStar := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hgrowth : ∀ d ∈ tangentCone G.feasibleSet xStar, ⟪G.payField xStar, d⟫_ℝ ≤ -(r / 2) * ‖d‖ :=
    fun d hd ↦ by
      by_cases hd0 : d = 0; · simp [hd0]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
        have hy_polar := (mem_polarCone_iff.1 (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
          exact half_lt_self hr :
          G.payField xStar + ((r / 2) * ‖d‖⁻¹) • d ∈ Metric.ball (G.payField xStar) r))) d hd
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq] at hy_polar
        simp only [starRingEnd_apply, star_trivial] at hy_polar
        rw [show (r / 2) * ‖d‖⁻¹ * ‖d‖ ^ 2 = (r / 2) * ‖d‖ from by field_simp] at hy_polar
        linarith
  let g : ∀ i, E i → ℝ := fun i z ↦ G.u i (updateProfile xStar i z)
  have hex : ∀ i : Fin N, ∃ δ > 0, ∀ z ∈ G.X i, ‖z - xStar i‖ < δ →
      G.u i (updateProfile xStar i z) ≤ G.u i xStar := fun i ↦ by
    obtain ⟨δ, hδ, hball_i⟩ := Metric.mem_nhds_iff.1 ((hasFDerivAt_iff_isLittleO.1
      (G.hasGradientAt_comp_updateProfile i xStar).hasFDerivAt).bound (by positivity) :
      ∀ᶠ z in 𝓝 (xStar i), ‖g i z - g i (xStar i) - ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ‖ ≤
        (r / 4) * ‖z - xStar i‖)
    refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
    have hbound : ‖g i z - g i (xStar i) - ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ‖ ≤
        (r / 4) * ‖z - xStar i‖ := hball_i (by rwa [Metric.mem_ball, dist_eq_norm])
    rw [Real.norm_eq_abs] at hbound
    have hlin_le : ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ ≤ -(r / 2) * ‖z - xStar i‖ := by
      have h := hgrowth (updateProfile xStar i z - xStar)
        (sub_mem_tangentCone (G.updateProfile_mem_feasibleSet hxStar hz))
      rwa [updateProfile_sub_eq_single, inner_piLp_single, G.payField_apply, PiLp.norm_single] at h
    have hgx : g i (xStar i) = G.u i xStar := by dsimp only [g]; rw [updateProfile_self]
    change G.u i (updateProfile xStar i z) ≤ G.u i xStar
    linarith [(le_abs_self (g i z - g i (xStar i) - ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ)).trans
      hbound, mul_nonpos_of_nonpos_of_nonneg (by linarith : -(r / 4) ≤ 0)
        (norm_nonneg (z - xStar i))]
  choose δ hδ_pos hδ_le using hex; rw [ContinuousGame.isLocalNashEquilibrium_iff]
  refine ⟨hxStar, ⋂ i : Fin N, {x : PiLp 2 E | ‖x i - xStar i‖ < δ i},
    IsOpen.mem_nhds (isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((PiLp.continuous_apply 2 E i).sub continuous_const).norm continuous_const)
      (by simp only [mem_iInter, mem_ofPred_eq, sub_self, norm_zero]; exact hδ_pos),
    fun x ⟨hx, hxU⟩ i ↦ by
      simp only [mem_iInter, mem_ofPred_eq] at hxU
      exact hδ_le i (x i) (ContinuousGame.mem_feasibleSet_iff.1 hx i) (hxU i)⟩

private lemma ContinuousGame.strict_inner_of_isStrategicallyRobust
    {G : ContinuousGame N E} {xStar : PiLp 2 E} (hrob : G.IsStrategicallyRobust xStar)
    {d : PiLp 2 E} (hd : d ∈ tangentCone G.feasibleSet xStar) (hd0 : d ≠ 0) :
    ⟪G.payField xStar, d⟫_ℝ < 0 := by
  by_contra hnot; push Not at hnot
  have hzero : ⟪G.payField xStar, d⟫_ℝ = 0 := le_antisymm
    (mem_polarCone_iff.1 (G.payField_mem_polarCone_of_isStampacchiaVI hrob.1.isStampacchiaVI) d hd)
    hnot
  obtain ⟨i, hi0⟩ : ∃ i : Fin N, d i ≠ 0 := by
    by_contra hno; push Not at hno; exact hd0 (PiLp.ext hno)
  obtain ⟨ε, hε, hpert⟩ := (G.isStrategicallyRobust_iff xStar).1 hrob |>.2
  let y_i : E i := d i; let c : ℝ := (ε / 2) * ‖y_i‖⁻¹
  have hy_pos : 0 < ‖y_i‖ := norm_pos_iff.2 hi0; have hc_pos : 0 < c := by positivity
  let G' : ContinuousGame N E :=
    { X := G.X, nonempty_X := G.nonempty_X, isCompact_X := G.isCompact_X, convex_X := G.convex_X,
      u := Function.update G.u i (fun x ↦ G.u i x + c * ⟪y_i, x i - xStar i⟫_ℝ),
      contDiff_u := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using (G.contDiff_u j).add
            ((contDiff_linear_inner y_i (xStar j) c).comp (contDiff_coord_proj j))
        · simpa [Function.update_of_ne hji] using G.contDiff_u j }
  have hpf_eq : ∀ x : PiLp 2 E, G'.payField x = G.payField x + PiLp.single 2 i (c • y_i) :=
    fun x ↦ by
      rw [G.payField_update G' i (fun z ↦ c * ⟪y_i, z - xStar i⟫_ℝ)
        (contDiff_linear_inner y_i (xStar i) c) rfl x,
        (hasGradientAt_linear_inner y_i (xStar i) (x i) c).gradient]
  have hle' := mem_polarCone_iff.1 (G'.payField_mem_polarCone_of_isStampacchiaVI (hpert G' rfl (by
    refine (G.gradGameDist_le_of_forall (half_pos hε).le fun x _ ↦ ?_).trans_lt (half_lt_self hε)
    rw [hpf_eq x, sub_add_cancel_left, norm_neg, PiLp.norm_single, norm_smul,
      Real.norm_of_nonneg hc_pos.le]; dsimp only [c]; field_simp; rfl)).isStampacchiaVI) d
    (by have hfeas_eq : G'.feasibleSet = G.feasibleSet := Set.ext fun x ↦ by simp [G']
        rwa [hfeas_eq])
  have hinner : ⟪PiLp.single 2 i (c • y_i), d⟫_ℝ = c * ⟪y_i, y_i⟫_ℝ := by
    rw [real_inner_comm, inner_piLp_single, inner_smul_right]
  rw [hpf_eq xStar, inner_add_left, hinner, real_inner_self_eq_norm_sq, hzero, zero_add] at hle'
  linarith [mul_pos hc_pos (sq_pos_of_pos hy_pos)]

/-- Three-way geometric characterization of strategic robustness on `tangentCone` & `polarCone`. -/
theorem ContinuousGame.isStrategicallyRobust_tfae (G : ContinuousGame N E) {xStar : PiLp 2 E}
    (hxStar : xStar ∈ G.feasibleSet) :
    List.TFAE [
      G.IsStrategicallyRobust xStar,
      ∃ c > 0, ∀ d ∈ tangentCone G.feasibleSet xStar, ⟪G.payField xStar, d⟫_ℝ ≤ -c * ‖d‖,
      G.payField xStar ∈ interior (polarCone G.feasibleSet xStar)
    ] := by
  tfae_have 1 → 2 := by
    intro hrob; let S : Set (PiLp 2 E) := tangentCone G.feasibleSet xStar ∩ Metric.sphere 0 1
    by_cases hS : S.Nonempty
    · obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := ((isCompact_sphere (0 : PiLp 2 E) 1).inter_left
        (isClosed_tangentCone G.feasibleSet xStar)).exists_isMaxOn hS
        (innerSL ℝ (G.payField xStar)).continuous.continuousOn
      refine ⟨-⟪G.payField xStar, d₀⟫_ℝ, neg_pos.2 (G.strict_inner_of_isStrategicallyRobust
        hrob hd₀_mem.1 fun h ↦ by simp [h] at hd₀_mem), fun d hd ↦ ?_⟩
      by_cases hd0 : d = 0; · simp [hd0]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0; let u : PiLp 2 E := ‖d‖⁻¹ • d
        have hu_mem : u ∈ S := ⟨smul_mem_tangentCone_of_pos (inv_pos.2 hd_pos) hd, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']⟩
        have hu_le' : ⟪G.payField xStar, ‖d‖⁻¹ • d⟫_ℝ ≤ ⟪G.payField xStar, d₀⟫_ℝ := hd₀_max hu_mem
        rw [(smul_inv_smul₀ hd_pos.ne' d).symm, inner_smul_right, norm_smul,
          Real.norm_of_nonneg hd_pos.le, show ‖u‖ = 1 from by simpa [S] using hu_mem.2, mul_one]
        nlinarith [norm_nonneg d]
    · rw [Set.not_nonempty_iff_eq_empty] at hS; refine ⟨1, zero_lt_one, fun d hd ↦ ?_⟩
      by_cases hd0 : d = 0; · simp [hd0]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
        have huS : ‖d‖⁻¹ • d ∈ S := ⟨smul_mem_tangentCone_of_pos (inv_pos.2 hd_pos) hd, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']⟩
        rw [hS] at huS; exact False.elim huS
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, hbound⟩; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨c, hc, fun y hy ↦ mem_polarCone_iff.2 fun d hd ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [show ⟪y, d⟫_ℝ = ⟪G.payField xStar, d⟫_ℝ + ⟪y - G.payField xStar, d⟫_ℝ from by
      rw [inner_sub_left, add_sub_cancel]]
    linarith [hbound d hd, mul_le_mul_of_nonneg_right hy.le (norm_nonneg d),
      real_inner_le_norm (y - G.payField xStar) d]
  tfae_have 3 → 1 := by
    intro hint; rw [ContinuousGame.isStrategicallyRobust_iff]
    refine ⟨G.isLocalNashEquilibrium_of_mem_interior_polarCone hxStar hint, ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    refine ⟨ε, hε, fun G' hX hdist ↦ ?_⟩
    have hfeas_eq : G'.feasibleSet = G.feasibleSet :=
      Set.ext fun x ↦ by simp [ContinuousGame.mem_feasibleSet_iff, hX]
    exact G'.isLocalNashEquilibrium_of_mem_interior_polarCone (hfeas_eq ▸ hxStar)
      ((by rw [hfeas_eq] : polarCone G'.feasibleSet xStar = polarCone G.feasibleSet xStar) ▸
        (interior_maximal hball Metric.isOpen_ball) (by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm]
          exact (G.norm_payField_sub_le_gradGameDist hxStar).trans_lt hdist))
  tfae_finish

/-- Canonical `Optimization` form of `isStrategicallyRobust_tfae`. -/
theorem ContinuousGame.isStrategicallyRobust_tfae_normalCone (G : ContinuousGame N E)
    {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet) :
    List.TFAE [
      G.IsStrategicallyRobust xStar,
      ∃ c > 0, ∀ d ∈ Optimization.bouligandTangentCone G.feasibleSet xStar,
        ⟪G.payField xStar, d⟫_ℝ ≤ -c * ‖d‖,
      G.payField xStar ∈ interior (Optimization.normalCone G.feasibleSet xStar)
    ] := by
  rw [← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar,
    ← polarCone_eq_normalCone hxStar]
  exact G.isStrategicallyRobust_tfae hxStar
/-- Equivalence between strategic robustness and `G.payField xStar ∈ interior (normalCone)`. -/
theorem ContinuousGame.isStrategicallyRobust_iff_mem_interior_normalCone (G : ContinuousGame N E)
    {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet) : G.IsStrategicallyRobust xStar ↔
      G.payField xStar ∈ interior (Optimization.normalCone G.feasibleSet xStar) := by
  exact (G.isStrategicallyRobust_tfae_normalCone hxStar).out 1 3
/-- Equivalence between strategic robustness and coercivity on `bouligandTangentCone`. -/
theorem ContinuousGame.isStrategicallyRobust_iff_bouligandTangentCone (G : ContinuousGame N E)
    {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet) : G.IsStrategicallyRobust xStar ↔
      ∃ c > 0, ∀ d ∈ Optimization.bouligandTangentCone G.feasibleSet xStar,
        ⟪G.payField xStar, d⟫_ℝ ≤ -c * ‖d‖ := by
  exact (G.isStrategicallyRobust_tfae_normalCone hxStar).out 1 2

/-- Every nonzero tangent direction at a strategically robust equilibrium has strictly negative
inner product with `G.payField xStar`. -/
theorem ContinuousGame.inner_neg_of_isStrategicallyRobust {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (hrob : G.IsStrategicallyRobust xStar) {d : PiLp 2 E}
    (hd : d ∈ tangentCone G.feasibleSet xStar) (hd0 : d ≠ 0) : ⟪G.payField xStar, d⟫_ℝ < 0 :=
  G.strict_inner_of_isStrategicallyRobust hrob hd hd0

/-- No point in `intrinsicInterior ℝ G.feasibleSet` is strategically robust when nontrivial. -/
theorem ContinuousGame.not_isStrategicallyRobust_of_mem_intrinsicInterior {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet)
    (h_nontriv : ∃ i : Fin N, ∃ p_i ∈ G.X i, p_i ≠ xStar i) : ¬ G.IsStrategicallyRobust xStar := by
  intro hrob; obtain ⟨i, p_i, hp_mem, hp_ne⟩ := h_nontriv; let p := updateProfile xStar i p_i
  have hp_feas : p ∈ G.feasibleSet := G.updateProfile_mem_feasibleSet hrob.mem_feasibleSet hp_mem
  have hsub_ne : p - xStar ≠ 0 :=
    sub_ne_zero.2 fun heq ↦ hp_ne (by simpa [p] using congrArg (fun q ↦ q i) heq)
  have hsub_dir : p - xStar ∈ (affineSpan ℝ G.feasibleSet).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hp_feas (intrinsicInterior_subset hx_int)
  obtain ⟨t, ht_mem, ht_neg⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hsub_dir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have hneg_cone : -(p - xStar) ∈ tangentCone G.feasibleSet xStar :=
    mem_tangentCone_iff.2 (subset_closure ⟨-t, neg_pos.2 (mem_Iio.1 ht_neg), by
      rwa [show xStar + (-t) • (-(p - xStar)) = xStar + t • (p - xStar) from by module]⟩)
  have h1 := G.inner_neg_of_isStrategicallyRobust hrob (sub_mem_tangentCone hp_feas) hsub_ne
  have h2 := G.inner_neg_of_isStrategicallyRobust hrob hneg_cone (neg_ne_zero.2 hsub_ne)
  rw [inner_neg_right] at h2; linarith

end StrategicRobustnessTheory

/-! ### Section 3: Solid Cone Approximation and Polyhedral Outer Cone Cover -/

section SolidConeAndPolyhedralCover

private lemma convexCone_hull_sdiff_zero_subset_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : ConvexCone ℝ F) {G : Finset F}
    (hG : ∀ g ∈ G, g ∈ interior (K : Set F)) :
    (PointedCone.hull ℝ (G : Set F) : Set F) \ {0} ⊆ interior (K : Set F) := by
  rintro z ⟨hz_hull, hz0⟩; change z ≠ 0 at hz0
  change z ∈ Submodule.span (Nonneg ℝ) (G : Set F) at hz_hull
  induction hz_hull using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => exact False.elim (hz0 rfl)
  | add x y _ _ hx hy =>
      by_cases hx0 : x = 0; · subst hx0; rw [zero_add] at hz0 ⊢; exact hy hz0
      · by_cases hy0 : y = 0; · subst hy0; rw [add_zero] at hz0 ⊢; exact hx hx0
        · exact interior_maximal (fun z hz ↦ by
            rcases hz with ⟨w, hw, rfl⟩
            exact K.add_mem (interior_subset hw) (interior_subset (hy hy0)))
            ((Homeomorph.addRight y).isOpenMap _ isOpen_interior) ⟨x, hx hx0, rfl⟩
  | smul c x _ hx =>
      have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2
        (Ne.symm fun h ↦ hz0 (by change (c : ℝ) • x = 0; rw [h, zero_smul]))
      exact interior_maximal (fun z hz ↦ by
          rcases hz with ⟨w, hw, rfl⟩; exact K.smul_mem hc_pos (interior_subset hw))
        ((Homeomorph.smulOfNeZero (c : ℝ) hc_pos.ne').isOpenMap _ isOpen_interior)
        ⟨x, hx fun h ↦ hz0 (by change (c : ℝ) • x = 0; rw [h, smul_zero]), rfl⟩

private lemma convexCone_interior_hull_subset_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : ConvexCone ℝ F) {G : Finset F} (hG : ∀ g ∈ G, g ∈ interior (K : Set F))
    (hK_ne : (interior (K : Set F)).Nonempty) :
    interior (PointedCone.hull ℝ (G : Set F) : Set F) ⊆ interior (K : Set F) := by
  intro w hw; by_cases hw0 : w = 0
  · subst hw0; rcases subsingleton_or_nontrivial F with hsub | _
    · obtain ⟨y, hy⟩ := hK_ne; rwa [Subsingleton.elim (0 : F) y]
    · obtain ⟨u, hu0⟩ := exists_ne (0 : F)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
      let v : F := ((δ / 2) * ‖u‖⁻¹) • u; have hv_ne : v ≠ 0 := smul_ne_zero (by positivity) hu0
      have hv_norm : ‖v‖ = δ / 2 := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
          inv_mul_cancel₀ (norm_pos_iff.2 hu0).ne', mul_one]
      have hv_mem := hball (by
        rw [Metric.mem_ball, dist_zero_right, hv_norm]; exact half_lt_self hδ)
      have hnv_mem := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, hv_norm]; exact half_lt_self hδ)
      refine interior_mono (fun z hz ↦ ?_) hw; by_cases hz0 : z = 0
      · subst hz0; simpa using K.add_mem
          (interior_subset (convexCone_hull_sdiff_zero_subset_interior K hG ⟨hv_mem, hv_ne⟩))
          (interior_subset (convexCone_hull_sdiff_zero_subset_interior K hG
            ⟨hnv_mem, neg_ne_zero.2 hv_ne⟩))
      · exact interior_subset (convexCone_hull_sdiff_zero_subset_interior K hG ⟨hz, hz0⟩)
  · exact convexCone_hull_sdiff_zero_subset_interior K hG ⟨interior_subset hw, hw0⟩

/-- Solid cone inner approximation around an interior point `y₀ ∈ interior (K : Set F)`. -/
theorem exists_fgCone_interior_subset_interior {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (K : ConvexCone ℝ F) {y₀ : F}
    (hy₀ : y₀ ∈ interior (K : Set F)) :
    ∃ G : Finset F, y₀ ∈ interior (PointedCone.hull ℝ (G : Set F) : Set F) ∧
      interior (PointedCone.hull ℝ (G : Set F) : Set F) ⊆ interior (K : Set F) ∧
      (PointedCone.hull ℝ (G : Set F) : Set F) \ {0} ⊆ interior (K : Set F) := by
  classical
  obtain ⟨r, hr, hball_K⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy₀)
  let d : ℕ := Module.finrank ℝ F; by_cases hd0 : d = 0
  · have hsub : Subsingleton F := Module.finrank_zero_iff.1 hd0
    refine ⟨∅, ?_, convexCone_interior_hull_subset_interior K (fun g hg ↦ by simp at hg) ⟨y₀, hy₀⟩,
      convexCone_hull_sdiff_zero_subset_interior K (fun g hg ↦ by simp at hg)⟩
    rw [show (PointedCone.hull ℝ ((∅ : Finset F) : Set F) : Set F) = Set.univ from by
      ext z; simp [hsub.elim z 0], interior_univ]; exact mem_univ y₀
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
    let e : OrthonormalBasis (Fin d) ℝ F := stdOrthonormalBasis ℝ F; let ρ : ℝ := r / 2
    let pPos : Fin d → F := fun i ↦ y₀ + ρ • e i; let pNeg : Fin d → F := fun i ↦ y₀ - ρ • e i
    let G : Finset F := Finset.univ.image pPos ∪ Finset.univ.image pNeg
    have hG_int : ∀ g ∈ G, g ∈ interior (K : Set F) := fun g hg ↦ by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hg
      rcases hg with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> refine (interior_maximal hball_K isOpen_ball) ?_
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, e.orthonormal.1 i, mul_one]; exact half_lt_self hr
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, e.orthonormal.1 i, mul_one]; exact half_lt_self hr
    refine ⟨G, mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2
      ⟨ρ / (2 * (d : ℝ)), by positivity, fun y hy ↦ ?_⟩),
      convexCone_interior_hull_subset_interior K hG_int ⟨y₀, hy₀⟩,
      convexCone_hull_sdiff_zero_subset_interior K hG_int⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy; let c : Fin d → ℝ := fun i ↦ ⟪e i, y - y₀⟫_ℝ
    have hc_div : ∀ i : Fin d, |c i / (2 * ρ)| < 1 / (4 * (d : ℝ)) := fun i ↦ by
      have hcs := abs_real_inner_le_norm (e i) (y - y₀); rw [e.orthonormal.1 i, one_mul] at hcs
      have h2rho : (0 : ℝ) < 2 * ρ := mul_pos two_pos (half_pos hr)
      rw [abs_div, abs_of_pos h2rho, div_lt_iff₀ h2rho,
        show (1 / (4 * (d : ℝ))) * (2 * ρ) = ρ / (2 * (d : ℝ)) from by ring]; exact hcs.trans_lt hy
    let aPos : Fin d → ℝ := fun i ↦ 1 / (2 * (d : ℝ)) + c i / (2 * ρ)
    let aNeg : Fin d → ℝ := fun i ↦ 1 / (2 * (d : ℝ)) - c i / (2 * ρ)
    have hsum_y : y = ∑ i : Fin d, (aPos i • pPos i + aNeg i • pNeg i) := by
      simp_rw [show ∀ i : Fin d, aPos i • pPos i + aNeg i • pNeg i =
          (1 / (d : ℝ)) • y₀ + c i • e i from fun i ↦ by
        have h1 : aPos i + aNeg i = 1 / (d : ℝ) := by dsimp only [aPos, aNeg]; ring
        have h2 : (aPos i - aNeg i) * ρ = c i := by dsimp only [aPos, aNeg, ρ]; field_simp; ring
        calc aPos i • (y₀ + ρ • e i) + aNeg i • (y₀ - ρ • e i)
            = (aPos i + aNeg i) • y₀ + ((aPos i - aNeg i) * ρ) • e i := by module
          _ = (1 / (d : ℝ)) • y₀ + c i • e i := by rw [h1, h2],
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ d, smul_smul, mul_one_div_cancel hd_real.ne', one_smul,
        e.sum_repr' (y - y₀), add_sub_cancel]
    have h14 : (0 : ℝ) < 1 / (4 * (d : ℝ)) := by positivity
    have h12 : 1 / (2 * (d : ℝ)) = 2 * (1 / (4 * (d : ℝ))) := by ring
    exact hsum_y ▸ Submodule.sum_mem (PointedCone.hull ℝ (G : Set F)) fun i _ ↦
      Submodule.add_mem _ (PointedCone.smul_mem _ (by
        have := (abs_lt.1 (hc_div i)).1; dsimp only [aPos]; linarith)
        (PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_image_of_mem pPos (Finset.mem_univ i))))))
      (PointedCone.smul_mem _ (by have := (abs_lt.1 (hc_div i)).2; dsimp only [aNeg]; linarith)
        (PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image_of_mem pNeg (Finset.mem_univ i))))))

/-- Pointed-cone inner approximation around an interior point `y₀ ∈ interior (K : Set F)`. -/
theorem exists_fgCone_interior_subset_pointedCone {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (K : PointedCone ℝ F) {y₀ : F}
    (hy₀ : y₀ ∈ interior (K : Set F)) :
    ∃ G : Finset F, y₀ ∈ interior (PointedCone.hull ℝ (G : Set F) : Set F) ∧
      PointedCone.hull ℝ (G : Set F) ≤ K := by
  obtain ⟨G, hy₀', _, hsdiff⟩ := exists_fgCone_interior_subset_interior (K : ConvexCone ℝ F) hy₀
  refine ⟨G, hy₀', fun z hz ↦ ?_⟩; by_cases hz0 : z = 0
  · subst hz0; exact K.zero_mem
  · exact interior_subset (hsdiff ⟨hz, hz0⟩)

/-- No pointed conic hull lies in `interior K` when `0 ∉ interior K`. -/
theorem not_fgCone_subset_interior_of_zero_notMem_interior {F : Type*} [AddCommMonoid F]
    [Module ℝ F] [TopologicalSpace F] (K : Set F) (h0 : (0 : F) ∉ interior K) (G : Finset F) :
    ¬ ((PointedCone.hull ℝ (G : Set F) : Set F) ⊆ interior K) :=
  fun hsub ↦ h0 (hsub (PointedCone.hull ℝ (G : Set F)).zero_mem)

/-- Polyhedral outer cone cover of `tangentCone G.feasibleSet xStar` by unit vectors `D`. -/
theorem exists_finset_unit_tangentCone_subset_hull_and_neg_inner {N : ℕ} {E : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (G : ContinuousGame N E) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) :
    ∃ D : Finset (PiLp 2 E), (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆ (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      ∀ z ∈ D, ⟪G.payField xStar, z⟫_ℝ < 0 := by
  have hint_polar : G.payField xStar ∈ interior (polarCone G.feasibleSet xStar) := by
    rw [polarCone_eq_normalCone hrob.mem_feasibleSet]
    exact (G.isStrategicallyRobust_iff_mem_interior_normalCone hrob.mem_feasibleSet).1 hrob
  obtain ⟨H, hv₀, hHP⟩ := exists_fgCone_interior_subset_pointedCone
    ({ carrier := polarCone G.feasibleSet xStar
       zero_mem' := mem_polarCone_iff.2 fun d _ ↦ by rw [inner_zero_left]
       add_mem' := fun hy₁ hy₂ ↦ mem_polarCone_iff.2 fun d hd ↦ by
         rw [inner_add_left]; exact add_nonpos (mem_polarCone_iff.1 hy₁ d hd)
           (mem_polarCone_iff.1 hy₂ d hd)
       smul_mem' := fun c y hy ↦ mem_polarCone_iff.2 fun d hd ↦ by
         change ⟪(c : ℝ) • y, d⟫_ℝ ≤ 0; rw [inner_smul_left]
         exact mul_nonpos_of_nonneg_of_nonpos c.2 (mem_polarCone_iff.1 hy d hd) } :
      PointedCone ℝ (PiLp 2 E)) hint_polar
  let f : H → (PiLp 2 E →ₗ[ℝ] ℝ) := fun h ↦ (innerSL ℝ (h : PiLp 2 E)).toLinearMap
  obtain ⟨D, hD_unit, hD_eq⟩ :=
    VariationalAnalysis.exists_finset_unit_hull_eq_setOf_forall_le_zero f
  refine ⟨D, hD_unit, fun d hd ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hD_eq]; rintro ⟨h, hh⟩
    exact mem_polarCone_iff.1 (hHP (PointedCone.subset_hull (Finset.mem_coe.2 hh)) :
      h ∈ polarCone G.feasibleSet xStar) d hd
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv₀)
    have hy_le : ⟪G.payField xStar + (r / 2) • z, z⟫_ℝ ≤ 0 := by
      have hz_mem := hD_eq ▸ PointedCone.subset_hull (Finset.mem_coe.2 hz)
      change z ∈ {d : PiLp 2 E | ∀ h : H, f h d ≤ 0} at hz_mem
      have hspan : ∀ y ∈ Submodule.span (Nonneg ℝ) (H : Set (PiLp 2 E)), ⟪y, z⟫_ℝ ≤ 0 :=
        fun y hy ↦ by
          induction hy using Submodule.span_induction with
          | mem h hh => exact hz_mem ⟨h, hh⟩
          | zero => rw [inner_zero_left]
          | add u v _ _ hu hv => rw [inner_add_left]; exact add_nonpos hu hv
          | smul c u _ hu =>
              change ⟪(c : ℝ) • u, z⟫_ℝ ≤ 0; rw [inner_smul_left]
              exact mul_nonpos_of_nonneg_of_nonpos c.2 hu
      exact hspan _ (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hD_unit z hz, mul_one]; exact half_lt_self hr))
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hD_unit z hz, one_pow,
      mul_one] at hy_le
    simp only [starRingEnd_apply, star_trivial] at hy_le; linarith

end SolidConeAndPolyhedralCover

/-! ### Section 4: Non-Degenerate 2-Player Quadratic Game Witnesses -/

section GameWitnesses

/-- The 2-dimensional unit box `[0, 1] × [0, 1]` inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional unfolding of `unitBox2D`. -/
theorem unitBox2D_def : unitBox2D =
    {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_unitBox2D_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unitBox2D ↔ z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- Nonemptiness of `unitBox2D`. -/
theorem nonempty_unitBox2D : unitBox2D.Nonempty := ⟨0, by simp⟩
/-- Convexity of `unitBox2D`. -/
theorem convex_unitBox2D : Convex ℝ unitBox2D := fun _ hx _ hy _ _ ha hb hab ↦ by
  rw [mem_unitBox2D_iff] at hx hy ⊢
  exact ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab, convex_Icc (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
/-- Compactness of `unitBox2D`. -/
theorem isCompact_unitBox2D : IsCompact unitBox2D := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  rw [show unitBox2D = e.toHomeomorph ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) from
    Set.ext fun z ↦ by rw [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two]; simp [e]]
  exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma contDiff_coord2D (i k : Fin 2) :
    ContDiff ℝ 1 (fun x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ x i k) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap))).contDiff
private lemma contDiff_const2D (c : ℝ) :
    ContDiff ℝ 1 (fun _ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ c) := contDiff_const

/-- Coupled 2-player quadratic game on `[0, 1]² × [0, 1]²` with strategically robust corner NE. -/
noncomputable def robustQuadraticGame :
    ContinuousGame 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) where
  X _ := unitBox2D; nonempty_X _ := nonempty_unitBox2D
  isCompact_X _ := isCompact_unitBox2D; convex_X _ := convex_unitBox2D
  u i x := -2 * (x i 0 + x i 1) + (x 0 0 * x 1 0 + x 0 1 * x 1 1)
  contDiff_u i := ((contDiff_const2D (-2)).mul
    ((contDiff_coord2D i 0).add (contDiff_coord2D i 1))).add
    (((contDiff_coord2D 0 0).mul (contDiff_coord2D 1 0)).add
      ((contDiff_coord2D 0 1).mul (contDiff_coord2D 1 1)))
@[simp] theorem robustQuadraticGame_X (i : Fin 2) : robustQuadraticGame.X i = unitBox2D := by rfl
@[simp] theorem robustQuadraticGame_u (i : Fin 2)
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) :
    robustQuadraticGame.u i x = -2 * (x i 0 + x i 1) + (x 0 0 * x 1 0 + x 0 1 * x 1 1) := by rfl

/-- Witness of a non-degenerate strategically robust Nash equilibrium at `0`. -/
theorem exists_robustQuadraticGame_witness :
    let xStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := 0
    robustQuadraticGame.IsNashEquilibrium xStar ∧ robustQuadraticGame.IsStrategicallyRobust xStar ∧
      (∃ i : Fin 2, ∃ p_i ∈ robustQuadraticGame.X i, p_i ≠ xStar i) := by
  let xStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := 0
  have hxStar : xStar ∈ robustQuadraticGame.feasibleSet :=
    ContinuousGame.mem_feasibleSet_iff.2 fun i ↦ by simp [xStar]
  refine ⟨(robustQuadraticGame.isNashEquilibrium_iff xStar).2 ⟨hxStar, fun i z hz ↦ by
    rw [robustQuadraticGame_X, mem_unitBox2D_iff] at hz
    fin_cases i <;> simp [xStar] <;> linarith [hz.1.1, hz.2.1]⟩, ?_,
    ⟨0, WithLp.toLp 2 ![1, 0], by simp, fun heq ↦ by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq; simp at h0⟩⟩
  rw [robustQuadraticGame.isStrategicallyRobust_iff_bouligandTangentCone hxStar,
    ← tangentCone_eq_bouligandTangentCone robustQuadraticGame.convex_feasibleSet hxStar]
  refine ⟨2, by norm_num, fun d hd ↦ ?_⟩
  have hnonneg : ∀ (i k : Fin 2), 0 ≤ d i k := fun i k ↦
    ((isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k)).closure_subset_iff.2 (by
      rintro w ⟨t, ht, hw⟩; rw [mem_unitBox2D_iff] at hw
      have hwk : 0 ≤ (0 + t • w) k := by fin_cases k <;> [exact hw.1.1; exact hw.2.1]
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hwk
      exact nonneg_of_mul_nonneg_right hwk ht)) (mem_tangentCone_iff.1 (by
      simpa [xStar] using robustQuadraticGame.tangentCone_feasibleSet_coord hd i :
      d i ∈ tangentCone unitBox2D 0))
  have hpf : ∀ i : Fin 2, robustQuadraticGame.payFieldCoord i xStar = WithLp.toLp 2 ![-2, -2] :=
    fun i ↦ by
      rw [ContinuousGame.payFieldCoord_def]
      exact ((hasGradientAt_linear_inner (WithLp.toLp 2 ![-2, -2]) 0 0 1).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          fin_cases i <;> (
            simp [xStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
            ring))).gradient.trans (one_smul ℝ _)
  have hsq : ‖d‖ ^ 2 ≤ (d 0 0 + d 0 1 + d 1 0 + d 1 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq (d 0), EuclideanSpace.norm_sq_eq (d 1)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [hnonneg 0 0, hnonneg 0 1, hnonneg 1 0, hnonneg 1 1]
  have hsum_nn : 0 ≤ d 0 0 + d 0 1 + d 1 0 + d 1 1 := by
    linarith [hnonneg 0 0, hnonneg 0 1, hnonneg 1 0, hnonneg 1 1]
  have hnorm_le : ‖d‖ ≤ d 0 0 + d 0 1 + d 1 0 + d 1 1 := by nlinarith [norm_nonneg d]
  rw [PiLp.inner_apply, Fin.sum_univ_two, robustQuadraticGame.payField_apply,
    robustQuadraticGame.payField_apply, hpf 0, hpf 1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
  linarith

/-- Coupled 2-player quadratic game on `[0, 1]² × [0, 1]²` with non-robust interior NE. -/
noncomputable def interiorQuadraticGame :
    ContinuousGame 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) where
  X _ := unitBox2D; nonempty_X _ := nonempty_unitBox2D
  isCompact_X _ := isCompact_unitBox2D; convex_X _ := convex_unitBox2D
  u i x := -(1 / 2 : ℝ) * ((x i 0 - 1 / 2) ^ 2 + (x i 1 - 1 / 2) ^ 2) +
    (1 / 4 : ℝ) * ((x 0 0 - 1 / 2) * (x 1 0 - 1 / 2) + (x 0 1 - 1 / 2) * (x 1 1 - 1 / 2))
  contDiff_u i :=
    ((contDiff_const2D (-(1 / 2))).mul
      (((contDiff_coord2D i 0).sub (contDiff_const2D (1 / 2))).pow 2 |>.add
        (((contDiff_coord2D i 1).sub (contDiff_const2D (1 / 2))).pow 2))).add
      ((contDiff_const2D (1 / 4)).mul
        (((contDiff_coord2D 0 0).sub (contDiff_const2D (1 / 2))).mul
          ((contDiff_coord2D 1 0).sub (contDiff_const2D (1 / 2))) |>.add
          (((contDiff_coord2D 0 1).sub (contDiff_const2D (1 / 2))).mul
            ((contDiff_coord2D 1 1).sub (contDiff_const2D (1 / 2))))))
@[simp] theorem interiorQuadraticGame_X (i : Fin 2) : interiorQuadraticGame.X i = unitBox2D := by
  rfl
@[simp] theorem interiorQuadraticGame_u (i : Fin 2)
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) :
    interiorQuadraticGame.u i x = -(1 / 2 : ℝ) * ((x i 0 - 1 / 2) ^ 2 + (x i 1 - 1 / 2) ^ 2) +
      (1 / 4 : ℝ) * ((x 0 0 - 1 / 2) * (x 1 0 - 1 / 2) + (x 0 1 - 1 / 2) * (x 1 1 - 1 / 2)) := by
  rfl

/-- Witness of an interior non-robust Nash equilibrium at `(1/2, 1/2; 1/2, 1/2)`. -/
theorem exists_interiorQuadraticGame_witness :
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let xStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ c₀)
    interiorQuadraticGame.IsNashEquilibrium xStar ∧
      xStar ∈ intrinsicInterior ℝ interiorQuadraticGame.feasibleSet ∧
      ¬ interiorQuadraticGame.IsStrategicallyRobust xStar ∧
      (∀ ε > 0, ∃ G' : ContinuousGame 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)),
        G'.X = interiorQuadraticGame.X ∧ interiorQuadraticGame.uniformGameDist G' < ε ∧
        ¬ G'.IsLocalNashEquilibrium xStar) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let xStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ c₀)
  have hne : interiorQuadraticGame.IsNashEquilibrium xStar :=
    (interiorQuadraticGame.isNashEquilibrium_iff xStar).2
      ⟨ContinuousGame.mem_feasibleSet_iff.2 fun i ↦ by
          simp only [interiorQuadraticGame_X, mem_unitBox2D_iff]; norm_num [xStar, c₀],
        fun i z _ ↦ by
          fin_cases i <;> (
            simp [xStar, c₀]
            nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1 - 1 / 2)])⟩
  have hint_intr : xStar ∈ intrinsicInterior ℝ interiorQuadraticGame.feasibleSet := by
    refine interior_subset_intrinsicInterior (mem_interior_iff_mem_nhds.2
      (Metric.mem_nhds_iff.2 ⟨1 / 4, by norm_num,
        fun x hx ↦ ContinuousGame.mem_feasibleSet_iff.2 fun i ↦ ?_⟩))
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord_le : ∀ k : Fin 2, |x i k - 1 / 2| ≤ ‖x - xStar‖ := fun k ↦ by
      have hxsk : xStar i k = 1 / 2 := by fin_cases k <;> simp [xStar, c₀]
      exact (by simpa [Real.norm_eq_abs, hxsk] using
        (PiLp.norm_apply_le ((x - xStar) i) k) : |x i k - 1 / 2| ≤ ‖(x - xStar) i‖).trans
        (PiLp.norm_apply_le (x - xStar) i)
    have h0 := abs_lt.1 ((hcoord_le 0).trans_lt hx); have h1 := abs_lt.1 ((hcoord_le 1).trans_lt hx)
    simp only [interiorQuadraticGame_X, mem_unitBox2D_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hnontriv : ∃ i : Fin 2, ∃ p_i ∈ interiorQuadraticGame.X i, p_i ≠ xStar i :=
    ⟨0, 0, by simp, fun heq ↦ by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
      norm_num [xStar, c₀] at h0⟩
  exact ⟨hne, hint_intr,
    interiorQuadraticGame.not_isStrategicallyRobust_of_mem_intrinsicInterior hint_intr hnontriv,
    fun ε hε ↦ by
      obtain ⟨G', hX, hdist, _, hlne'⟩ := exists_uniformGameDist_lt_not_isLocalNashEquilibrium
        interiorQuadraticGame hne.isLocalNashEquilibrium hnontriv hε
      exact ⟨G', hX, hdist, hlne'⟩⟩

end GameWitnesses

end Papers.arxiv_2512_08138
