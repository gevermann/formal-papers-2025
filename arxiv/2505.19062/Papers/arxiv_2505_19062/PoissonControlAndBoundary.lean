module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Papers.arxiv_2505_19062.Constraints
public import Papers.arxiv_2505_19062.Defs
public import Papers.arxiv_2505_19062.PoissonApplication
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Poisson Control Cost Bounds, Box Constraints, Dirichlet Boundary Control, and 1D Benchmarks

This module continues the PDE application formalization of Langer, Löscher, Steinbach, and Yang
(`arXiv:2505.19062`, Sections 1, 3.5, 3.7, 3.8.1, and 4.1) on canonical Sobolev spaces
`TauCeti.W1p0 volume Omega 2`, `TauCeti.W1p volume Omega 2`,
`MeasureTheory.Lp ℝ 2 (volume.restrict Omega)`, and the 1D finite element spaces
`MeasureTheory.UnitIntervalL2` / `MeasureTheory.unitP1Submodule N` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_19062.dirichletLaplacianOp_discrete_infSup_one`,
  `Papers.arxiv_2505_19062.laplacian_control_cost_bounds`,
  `Papers.arxiv_2505_19062.laplacian_cost_bound_uninverted_counterexample`: Section 3.5 control
  cost bounds `\eqref{Eqn:Application:cost bounds laplacian}` and counterexample to the uninverted
  factor `c_S` at line 2881.
* `Papers.arxiv_2505_19062.stateBoxConstraintSet`,
  `Papers.arxiv_2505_19062.weakControlBoxConstraintSet`,
  `Papers.arxiv_2505_19062.existsUnique_poissonStateConstrainedVI`,
  `Papers.arxiv_2505_19062.existsUnique_poissonControlConstrainedVI`: Section 3.7 state and
  control box constraints `K_s` and `K_c`.
* `Papers.arxiv_2505_19062.harmonicSubspace`, `Papers.arxiv_2505_19062.harmonicDirichletForm`,
  `Papers.arxiv_2505_19062.dirichletBoundaryState`,
  `Papers.arxiv_2505_19062.existsUnique_dirichletBoundaryVI`,
  `Papers.arxiv_2505_19062.IsDirichletBoundaryMixedSolution`,
  `Papers.arxiv_2505_19062.isDirichletBoundaryMixedSolution_iff`: Section 4.1 Dirichlet boundary
  control on harmonic `H¹(Ω)` functions, constrained VI, and saddle-point mixed equivalence.
* `Papers.arxiv_2505_19062.smoothTarget1D`, `Papers.arxiv_2505_19062.hatTarget1D`,
  `Papers.arxiv_2505_19062.stepTarget1D`, `Papers.arxiv_2505_19062.greensFunction1D`,
  `Papers.arxiv_2505_19062.unitP1_nonvacuity_witness`,
  `Papers.arxiv_2505_19062.w1p0_ball_nonvacuity_witness`: Sections 1 and 3.8.1 benchmark targets,
  1D Green's function, and concrete infinite-dimensional non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2505_19062

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma convex_lp_box {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g_m g_p : Lp ℝ 2 ν) : Convex ℝ {f : Lp ℝ 2 ν | g_m ≤ᵐ[ν] f ∧ f ≤ᵐ[ν] g_p} := by
  intro f₁ ⟨hm1, hp1⟩ f₂ ⟨hm2, hp2⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
      hm1, hm2] with x hadd ha1 hb2 h1 h2
    simp only [hadd, Pi.add_apply, ha1, hb2, Pi.smul_apply, smul_eq_mul]
    have hmul : g_m x = a * g_m x + b * g_m x := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
      hp1, hp2] with x hadd ha1 hb2 h1 h2
    simp only [hadd, Pi.add_apply, ha1, hb2, Pi.smul_apply, smul_eq_mul]
    have hmul : g_p x = a * g_p x + b * g_p x := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-! ### 1. Control Recovering, Cost Bounds `\eqref{Eqn:Application:cost bounds laplacian}`, and
Erratum Counterexample (Section 3.5) -/

section ControlCostBounds

section PoissonCost

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "grad₀" => w1p0GradientL mu Omega
local notation "Δ₀" => dirichletLaplacianOp mu Omega

/-- Dual `H⁻¹(Ω)` energy norm duality bound `|u v| ≤ ‖u‖_{(-Δ)⁻¹} * ‖∇v‖_{L²(Ω)}`. -/
theorem abs_apply_le_dualEnergyNorm_dirichletLaplacianOp (hLap : IsCoercive Δ₀)
    (u : StrongDual ℝ W10) (v : W10) :
    |u v| ≤ dualEnergyNorm Δ₀ hLap u * ‖grad₀ v‖ := by
  have heq : u v = ⟪grad₀ (hLap.solutionOfFunctional u), grad₀ v⟫_ℝ := by
    rw [← dirichletLaplacianOp_apply, hLap.apply_solutionOfFunctional_eq]
  rw [heq, dualEnergyNorm_dirichletLaplacianOp]
  exact abs_real_inner_le_norm _ _

/-- Self-testing discrete inf-sup identity `\widetilde{c}_S = 1` on `Y_h` (L2874–2878):
for `y_h ∈ Y_h` with `∇y_h ≠ 0`, `sup_{∇x_h ≠ 0} |⟨∇y_h, ∇x_h⟩| / ‖∇x_h‖ = ‖∇y_h‖`. -/
theorem dirichletLaplacianOp_discrete_infSup_one (Y_h : Submodule ℝ W10)
    {y_h : W10} (hy_h : y_h ∈ Y_h) (hne : grad₀ y_h ≠ 0) :
    sSup ((fun x_h : Y_h ↦ |Δ₀ y_h x_h.1| / ‖grad₀ x_h.1‖) ''
      {x_h : Y_h | grad₀ x_h.1 ≠ 0}) = ‖grad₀ y_h‖ := by
  have hle : ∀ r ∈ (fun x_h : Y_h ↦ |Δ₀ y_h x_h.1| / ‖grad₀ x_h.1‖) ''
      {x_h : Y_h | grad₀ x_h.1 ≠ 0}, r ≤ ‖grad₀ y_h‖ := by
    rintro _ ⟨x_h, hx_h, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hx_h), dirichletLaplacianOp_apply]
    exact abs_real_inner_le_norm _ _
  refine le_antisymm (csSup_le ⟨_, ⟨⟨y_h, hy_h⟩, hne, rfl⟩⟩ hle) (le_csSup ⟨‖grad₀ y_h‖, hle⟩ ?_)
  refine ⟨⟨y_h, hy_h⟩, hne, ?_⟩
  dsimp only
  rw [dirichletLaplacianOp_self, abs_of_nonneg (sq_nonneg _), sq,
    mul_div_cancel_right₀ _ (norm_pos_iff.mpr hne).ne']

/-- Repaired two-sided Laplacian control cost estimate
`\eqref{Eqn:Application:cost bounds laplacian}` (L2874–2882):
`‖∇y_{ρh}‖_{L²(Ω)} ≤ ‖\widetilde{u}_{ρh}‖_{H⁻¹(Ω)} ≤ c_S⁻¹ * ‖∇y_{ρh}‖_{L²(Ω)}`. -/
theorem laplacian_control_cost_bounds (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    {y_h : W10} (hy_h : y_h ∈ Y_h) {u_h : StrongDual ℝ W10}
    (hvf : ∀ x_h ∈ Y_h, u_h x_h = Δ₀ y_h x_h) {c_S : ℝ} (hc_S_pos : 0 < c_S)
    (hne_set : {x_h : Y_h | grad₀ x_h.1 ≠ 0}.Nonempty)
    (hc_S : c_S * dualEnergyNorm Δ₀ hLap u_h ≤
      sSup ((fun x_h : Y_h ↦ |u_h x_h.1| / ‖grad₀ x_h.1‖) ''
        {x_h : Y_h | grad₀ x_h.1 ≠ 0})) :
    ‖grad₀ y_h‖ ≤ dualEnergyNorm Δ₀ hLap u_h ∧
      dualEnergyNorm Δ₀ hLap u_h ≤ c_S⁻¹ * ‖grad₀ y_h‖ := by
  refine ⟨?_, ?_⟩
  · by_cases hy0 : ‖grad₀ y_h‖ = 0
    · rw [hy0]; exact dualEnergyNorm_nonneg _ _ _
    · have hy_pos : 0 < ‖grad₀ y_h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have hsq : ‖grad₀ y_h‖ ^ 2 ≤ dualEnergyNorm Δ₀ hLap u_h * ‖grad₀ y_h‖ := by
        rw [← dirichletLaplacianOp_self, ← hvf y_h hy_h]
        exact (le_abs_self _).trans
          (abs_apply_le_dualEnergyNorm_dirichletLaplacianOp hLap u_h y_h)
      nlinarith
  · have hsup_le : sSup ((fun x_h : Y_h ↦ |u_h x_h.1| / ‖grad₀ x_h.1‖) ''
        {x_h : Y_h | grad₀ x_h.1 ≠ 0}) ≤ ‖grad₀ y_h‖ := by
      refine csSup_le (hne_set.image _) ?_
      rintro _ ⟨x_h, hx_h, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hx_h), hvf x_h.1 x_h.2, dirichletLaplacianOp_apply]
      exact abs_real_inner_le_norm _ _
    rw [inv_mul_eq_div, le_div_iff₀' hc_S_pos]
    exact hc_S.trans hsup_le

end PoissonCost

/-- Concrete 2D Hilbert-space counterexample refuting the printed uninverted `c_S` in
`\eqref{Eqn:Application:cost bounds laplacian}` (L2881): for `Y_h = span {(1, 0)}` and
`U_h = span {(3/5, 4/5)}`, the exact discrete inf-sup constant is `c_S = 3/5 ∈ (0, 1)`,
`y_h = (1, 0)` has `‖y_h‖ = 1 ≠ 0`, and the reconstructed control `u_h ∈ U_h` has
`‖u_h‖ = 5/3 = c_S⁻¹ * ‖y_h‖`, strictly violating `‖u_h‖ ≤ c_S * ‖y_h‖ = 3/5`. -/
theorem laplacian_cost_bound_uninverted_counterexample :
    ∃ (Y_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (U_h : Submodule ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))))
      (y_h : EuclideanSpace ℝ (Fin 2)) (u_h : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (c_S : ℝ),
      0 < c_S ∧ c_S < 1 ∧ y_h ∈ Y_h ∧ y_h ≠ 0 ∧ u_h ∈ U_h ∧
      (∀ x_h ∈ Y_h, u_h x_h = ⟪y_h, x_h⟫_ℝ) ∧
      (∀ v_h ∈ U_h, c_S * ‖v_h‖ ≤ sSup ((fun x_h : Y_h ↦ |v_h x_h.1| / ‖x_h.1‖) ''
        {x_h : Y_h | x_h.1 ≠ 0})) ∧
      ‖y_h‖ ≤ ‖u_h‖ ∧ ‖u_h‖ ≤ c_S⁻¹ * ‖y_h‖ ∧ ¬ (‖u_h‖ ≤ c_S * ‖y_h‖) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 5 : ℝ), (4 / 5 : ℝ)]
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_two]
  have hw_norm : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i : Fin 2, ‖w i‖ ^ 2 = 1 := by simp [w, Fin.sum_univ_two]; norm_num
    rw [hs, Real.sqrt_one]
  have hwe0 : ⟪w, e0⟫_ℝ = 3 / 5 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [w, e0, Fin.sum_univ_two, dotProduct]
  let Y_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  let U_h : Submodule ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.span ℝ {(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w}
  let u_h : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (5 / 3 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w
  have he0_ne : e0 ≠ 0 := by intro h; rw [h, norm_zero] at he0_norm; norm_num at he0_norm
  have hu_norm : ‖u_h‖ = 5 / 3 := by
    simp only [u_h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3),
      innerSL_apply_norm, hw_norm, mul_one]
  refine ⟨Y_h, U_h, e0, u_h, 3 / 5, by norm_num, by norm_num,
    Submodule.subset_span (Set.mem_singleton e0), he0_ne,
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x_h hx_h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx_h
    simp only [u_h, smul_apply, innerSL_apply_apply, inner_smul_right,
      hwe0, smul_eq_mul, real_inner_self_eq_norm_sq, he0_norm]
    ring
  · intro v_h hv_h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_h
    have hv_norm : ‖c • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w‖ = |c| := by
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, hw_norm, mul_one]
    have hmem : |c| * (3 / 5) ∈ (fun x_h : Y_h ↦
        |(c • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w) x_h.1| / ‖x_h.1‖) ''
        {x_h : Y_h | x_h.1 ≠ 0} := by
      refine ⟨⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩, he0_ne, ?_⟩
      simp only [smul_apply, innerSL_apply_apply, hwe0, smul_eq_mul,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), he0_norm, div_one]
    have hbdd : BddAbove ((fun x_h : Y_h ↦
        |(c • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w) x_h.1| / ‖x_h.1‖) ''
        {x_h : Y_h | x_h.1 ≠ 0}) := by
      refine ⟨|c|, ?_⟩
      rintro _ ⟨x_h, hx_h, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hx_h)]
      have hle := (c • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w).le_opNorm x_h.1
      rwa [Real.norm_eq_abs, hv_norm] at hle
    calc (3 / 5 : ℝ) * ‖c • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) w‖
        = |c| * (3 / 5) := by rw [hv_norm]; ring
      _ ≤ _ := le_csSup hbdd hmem
  · rw [he0_norm, hu_norm]; norm_num
  · rw [he0_norm, hu_norm]; norm_num
  · rw [he0_norm, hu_norm]; norm_num

end ControlCostBounds

/-! ### 2. State and Control Box Constraint Sets `K_s` and `K_c` (Section 3.7) -/

section BoxConstraints

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
  (Omega : Opens E)

local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)
local notation "val₀" => TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad₀" => w1p0GradientL mu Omega

/-- State box constraint set `K_s = {y ∈ H¹₀(Ω) : g_- ≤ y ≤ g_+ a.e. in Ω}` (L3143–3144). -/
def stateBoxConstraintSet (g_m g_p : L2Ω) : Set W10 :=
  {y | g_m ≤ᵐ[mu.restrict Omega] val₀ y ∧ val₀ y ≤ᵐ[mu.restrict Omega] g_p}

/-- Membership characterization for `stateBoxConstraintSet`. -/
@[simp]
theorem mem_stateBoxConstraintSet (g_m g_p : L2Ω) (y : W10) :
    y ∈ stateBoxConstraintSet mu Omega g_m g_p ↔ g_m ≤ val₀ y ∧ val₀ y ≤ g_p := by
  simp only [stateBoxConstraintSet, Set.mem_ofPred_eq, Lp.coeFn_le]

/-- Closedness of `stateBoxConstraintSet` in `H¹₀(Ω)`. -/
theorem isClosed_stateBoxConstraintSet (g_m g_p : L2Ω) :
    IsClosed (stateBoxConstraintSet mu Omega g_m g_p) := by
  have heq : stateBoxConstraintSet mu Omega g_m g_p = val₀ ⁻¹' Set.Icc g_m g_p := by
    ext y; simp [Set.mem_Icc]
  rw [heq]; exact isClosed_Icc.preimage (val₀).continuous

/-- Convexity of `stateBoxConstraintSet` in `H¹₀(Ω)`. -/
theorem convex_stateBoxConstraintSet (g_m g_p : L2Ω) :
    Convex ℝ (stateBoxConstraintSet mu Omega g_m g_p) :=
  (convex_lp_box g_m g_p).linear_preimage (val₀).toLinearMap

/-- Nonemptiness (`0 ∈ K_s`) when `g_- ≤ 0 ≤ g_+` a.e. on `Ω` (L3146). -/
theorem zero_mem_stateBoxConstraintSet {g_m g_p : L2Ω}
    (hm : g_m ≤ᵐ[mu.restrict Omega] (0 : L2Ω)) (hp : (0 : L2Ω) ≤ᵐ[mu.restrict Omega] g_p) :
    (0 : W10) ∈ stateBoxConstraintSet mu Omega g_m g_p := by
  rw [mem_stateBoxConstraintSet, map_zero, ← Lp.coeFn_le, ← Lp.coeFn_le]; exact ⟨hm, hp⟩

/-- Weak control box constraint set `K_c` on `H¹₀(Ω)` (L3234–3240):
`⟨f_-, φ⟩_{L²(Ω)} ≤ ⟨∇y, ∇φ⟩_{L²(Ω)} ≤ ⟨f_+, φ⟩_{L²(Ω)}` for all `φ ∈ H¹₀(Ω)` with `φ ≥ 0` a.e. -/
def weakControlBoxConstraintSet (f_m f_p : L2Ω) : Set W10 :=
  {y | ∀ φ : W10, (0 : L2Ω) ≤ᵐ[mu.restrict Omega] val₀ φ →
    ⟪f_m, val₀ φ⟫_ℝ ≤ ⟪grad₀ y, grad₀ φ⟫_ℝ ∧ ⟪grad₀ y, grad₀ φ⟫_ℝ ≤ ⟪f_p, val₀ φ⟫_ℝ}

private lemma weakControlBoxConstraintSet_eq_iInter (f_m f_p : L2Ω) :
    weakControlBoxConstraintSet mu Omega f_m f_p =
      ⋂ (φ : W10) (_ : (0 : L2Ω) ≤ᵐ[mu.restrict Omega] val₀ φ),
        ((innerSL ℝ (grad₀ φ)).comp grad₀) ⁻¹' Set.Icc ⟪f_m, val₀ φ⟫_ℝ ⟪f_p, val₀ φ⟫_ℝ := by
  ext y
  simp only [weakControlBoxConstraintSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
    Set.mem_Icc, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (grad₀ y)]

/-- Closedness of `weakControlBoxConstraintSet` in `H¹₀(Ω)`. -/
theorem isClosed_weakControlBoxConstraintSet (f_m f_p : L2Ω) :
    IsClosed (weakControlBoxConstraintSet mu Omega f_m f_p) := by
  rw [weakControlBoxConstraintSet_eq_iInter]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦
    isClosed_Icc.preimage ((innerSL ℝ (grad₀ φ)).comp grad₀).continuous

/-- Convexity of `weakControlBoxConstraintSet` in `H¹₀(Ω)`. -/
theorem convex_weakControlBoxConstraintSet (f_m f_p : L2Ω) :
    Convex ℝ (weakControlBoxConstraintSet mu Omega f_m f_p) := by
  rw [weakControlBoxConstraintSet_eq_iInter]
  exact convex_iInter fun φ ↦ convex_iInter fun _ ↦
    (convex_Icc _ _).linear_preimage ((innerSL ℝ (grad₀ φ)).comp grad₀).toLinearMap

/-- Nonemptiness (`0 ∈ K_c`) when `f_- ≤ 0 ≤ f_+` a.e. on `Ω`. -/
theorem zero_mem_weakControlBoxConstraintSet {f_m f_p : L2Ω}
    (hm : f_m ≤ᵐ[mu.restrict Omega] (0 : L2Ω)) (hp : (0 : L2Ω) ≤ᵐ[mu.restrict Omega] f_p) :
    (0 : W10) ∈ weakControlBoxConstraintSet mu Omega f_m f_p := by
  intro φ hφ
  rw [map_zero, inner_zero_left]
  have hφ_nn : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ (val₀ φ) x := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega), hφ] with x hx0 hx; rwa [hx0] at hx
  refine ⟨?_, ?_⟩
  · rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega), hm, hφ_nn] with x hx0 hxm hxφ
    rw [hx0] at hxm; simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hxφ hxm
  · rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega), hp, hφ_nn] with x hx0 hxp hxφ
    rw [hx0] at hxp; simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg hxφ hxp

/-- Existence and uniqueness for the state-constrained Poisson VI on `K_s` (L3147–3158). -/
theorem existsUnique_poissonStateConstrainedVI
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {ρ : ℝ} (hρ : 0 < ρ)
    {g_m g_p : L2Ω} (hKne : (stateBoxConstraintSet mu Omega g_m g_p).Nonempty) (yBar : L2Ω) :
    ∃! y_ρ : W10, y_ρ ∈ stateBoxConstraintSet mu Omega g_m g_p ∧
      ∀ y ∈ stateBoxConstraintSet mu Omega g_m g_p,
        ⟪yBar, val₀ (y - y_ρ)⟫_ℝ ≤
          ⟪val₀ y_ρ, val₀ (y - y_ρ)⟫_ℝ + ρ * ⟪grad₀ y_ρ, grad₀ (y - y_ρ)⟫_ℝ := by
  simpa only [dirichletLaplacianOp_apply] using
    existsUnique_viSolution val₀ hLap (dirichletLaplacianOp_symm mu Omega) hρ
      hKne (isClosed_stateBoxConstraintSet mu Omega g_m g_p)
      (convex_stateBoxConstraintSet mu Omega g_m g_p) yBar

/-- Existence and uniqueness for the control-constrained Poisson VI on `K_c` (L3231–3241). -/
theorem existsUnique_poissonControlConstrainedVI
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {ρ : ℝ} (hρ : 0 < ρ)
    {f_m f_p : L2Ω} (hKne : (weakControlBoxConstraintSet mu Omega f_m f_p).Nonempty)
    (yBar : L2Ω) :
    ∃! y_ρ : W10, y_ρ ∈ weakControlBoxConstraintSet mu Omega f_m f_p ∧
      ∀ y ∈ weakControlBoxConstraintSet mu Omega f_m f_p,
        ⟪yBar, val₀ (y - y_ρ)⟫_ℝ ≤
          ⟪val₀ y_ρ, val₀ (y - y_ρ)⟫_ℝ + ρ * ⟪grad₀ y_ρ, grad₀ (y - y_ρ)⟫_ℝ := by
  simpa only [dirichletLaplacianOp_apply] using
    existsUnique_viSolution val₀ hLap (dirichletLaplacianOp_symm mu Omega) hρ
      hKne (isClosed_weakControlBoxConstraintSet mu Omega f_m f_p)
      (convex_weakControlBoxConstraintSet mu Omega f_m f_p) yBar

end BoxConstraints

/-! ### 3. Dirichlet Boundary Control on Harmonic `H¹(Ω)` Functions & Saddle-Point Mixed
Formulation (Section 4.1) -/

section DirichletBoundaryControl

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
  (Omega : Opens E)

local notation "W1" => TauCeti.W1p mu Omega 2
local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)
local notation "val1" => TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad1" => TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad₀" => w1p0GradientL mu Omega

/-- The subspace `Y = {y ∈ H¹(Ω) : ⟨∇y, ∇v⟩_{L²(Ω)} = 0 ∀ v ∈ H¹₀(Ω)}` of weakly harmonic
`H¹(Ω)` functions (Section 4.1, L3869–3871). -/
def harmonicSubspace : Submodule ℝ W1 :=
  ⨅ v : W10, LinearMap.ker (((innerSL ℝ (grad₀ v)).comp grad1).toLinearMap)

/-- Membership characterization for `harmonicSubspace`. -/
@[simp]
theorem mem_harmonicSubspace_iff (y : W1) :
    y ∈ harmonicSubspace mu Omega ↔ ∀ v : W10, ⟪TauCeti.W1p.gradient y, grad₀ v⟫_ℝ = 0 := by
  simp only [harmonicSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.gradientL_apply, real_inner_comm]

/-- `harmonicSubspace` is closed in `H¹(Ω)`. -/
theorem isClosed_harmonicSubspace : IsClosed (harmonicSubspace mu Omega : Set W1) := by
  have heq : (harmonicSubspace mu Omega : Set W1) =
      ⋂ v : W10, {y : W1 | ((innerSL ℝ (grad₀ v)).comp grad1) y = 0} := by
    ext y; simp [real_inner_comm]
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_eq ((innerSL ℝ (grad₀ v)).comp grad1).continuous
    continuous_const

private local instance instCompleteHarmonic : CompleteSpace (harmonicSubspace mu Omega) :=
  (isClosed_harmonicSubspace mu Omega).completeSpace_coe

/-- Dirichlet energy form on `harmonicSubspace` (`|u_ρ|²_{H^{1/2}(Γ)} = ‖∇y_ρ‖²_{L²(Ω)}`,
`\eqref{Eqn:Dirichlet OCP reduced Functional}`). -/
def harmonicDirichletForm :
    harmonicSubspace mu Omega →L[ℝ] StrongDual ℝ (harmonicSubspace mu Omega) :=
  (innerSL ℝ).bilinearComp ((grad1).comp (harmonicSubspace mu Omega).subtypeL)
    ((grad1).comp (harmonicSubspace mu Omega).subtypeL)

/-- Evaluation of `harmonicDirichletForm`. -/
@[simp]
theorem harmonicDirichletForm_apply (y z : harmonicSubspace mu Omega) :
    harmonicDirichletForm mu Omega y z =
      ⟪TauCeti.W1p.gradient y.1, TauCeti.W1p.gradient z.1⟫_ℝ := by
  unfold harmonicDirichletForm
  rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

/-- Unconditional coercivity of `regularizedBilin` on `harmonicSubspace` for any `ρ > 0`. -/
theorem isCoercive_harmonicRegularizedBilin {ρ : ℝ} (hρ : 0 < ρ) :
    IsCoercive (regularizedBilin ((val1).comp (harmonicSubspace mu Omega).subtypeL)
      (harmonicDirichletForm mu Omega) ρ) := by
  refine ⟨min 1 ρ, lt_min zero_lt_one hρ, fun y ↦ ?_⟩
  have hval : ((val1).comp (harmonicSubspace mu Omega).subtypeL) y = TauCeti.W1p.value y.1 := by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply]
  have hreg : regularizedBilin ((val1).comp (harmonicSubspace mu Omega).subtypeL)
      (harmonicDirichletForm mu Omega) ρ y y =
      ‖TauCeti.W1p.value y.1‖ ^ 2 + ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 := by
    rw [regularizedBilin_apply, hval, harmonicDirichletForm_apply,
      real_inner_self_eq_norm_sq (TauCeti.W1p.value y.1),
      real_inner_self_eq_norm_sq (TauCeti.W1p.gradient y.1)]
  rw [hreg]
  have hnorm : ‖y‖ ^ 2 = ‖TauCeti.W1p.value y.1‖ ^ 2 + ‖TauCeti.W1p.gradient y.1‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq y.1
  have h1 : min 1 ρ * ‖TauCeti.W1p.value y.1‖ ^ 2 ≤ 1 * ‖TauCeti.W1p.value y.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min 1 ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 ≤ ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  calc min 1 ρ * ‖y‖ * ‖y‖
      = min 1 ρ * (‖TauCeti.W1p.value y.1‖ ^ 2 + ‖TauCeti.W1p.gradient y.1‖ ^ 2) := by
        rw [← hnorm]; ring
    _ = min 1 ρ * ‖TauCeti.W1p.value y.1‖ ^ 2 + min 1 ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 := by
        ring
    _ ≤ 1 * ‖TauCeti.W1p.value y.1‖ ^ 2 + ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 := add_le_add h1 h2
    _ = ‖TauCeti.W1p.value y.1‖ ^ 2 + ρ * ‖TauCeti.W1p.gradient y.1‖ ^ 2 := by ring

/-- Unique harmonic state solution `y_ρ ∈ Y` of `\eqref{Eqn:Dirichlet OCP gradient equation}`. -/
def dirichletBoundaryState {ρ : ℝ} (hρ : 0 < ρ) (yBar : L2Ω) : harmonicSubspace mu Omega :=
  (isCoercive_harmonicRegularizedBilin mu Omega hρ).solutionOfFunctional
    (((val1).comp (harmonicSubspace mu Omega).subtypeL).gelfandDual yBar)

/-- Variational equation `\eqref{Eqn:Dirichlet OCP gradient equation}` for
`dirichletBoundaryState`. -/
theorem dirichletBoundaryState_vf {ρ : ℝ} (hρ : 0 < ρ) (yBar : L2Ω)
    (y : harmonicSubspace mu Omega) :
    ⟪TauCeti.W1p.value (dirichletBoundaryState mu Omega hρ yBar).1, TauCeti.W1p.value y.1⟫_ℝ +
      ρ * ⟪TauCeti.W1p.gradient (dirichletBoundaryState mu Omega hρ yBar).1,
        TauCeti.W1p.gradient y.1⟫_ℝ = ⟪yBar, TauCeti.W1p.value y.1⟫_ℝ := by
  have h := (isCoercive_harmonicRegularizedBilin mu Omega hρ).apply_solutionOfFunctional_eq
    (((val1).comp (harmonicSubspace mu Omega).subtypeL).gelfandDual yBar) y
  unfold dirichletBoundaryState
  simpa only [regularizedBilin_apply, ContinuousLinearMap.gelfandDual_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply,
    harmonicDirichletForm_apply] using h

/-- Uniqueness for `\eqref{Eqn:Dirichlet OCP gradient equation}` on `harmonicSubspace`. -/
theorem eq_dirichletBoundaryState {ρ : ℝ} (hρ : 0 < ρ) {yBar : L2Ω}
    {y_ρ : harmonicSubspace mu Omega}
    (hvf : ∀ y : harmonicSubspace mu Omega,
      ⟪TauCeti.W1p.value y_ρ.1, TauCeti.W1p.value y.1⟫_ℝ +
        ρ * ⟪TauCeti.W1p.gradient y_ρ.1, TauCeti.W1p.gradient y.1⟫_ℝ =
        ⟪yBar, TauCeti.W1p.value y.1⟫_ℝ) :
    y_ρ = dirichletBoundaryState mu Omega hρ yBar :=
  (isCoercive_harmonicRegularizedBilin mu Omega hρ).eq_solutionOfFunctional fun y ↦ by
    simpa only [regularizedBilin_apply, ContinuousLinearMap.gelfandDual_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply,
      harmonicDirichletForm_apply] using hvf y

/-- Existence and uniqueness for the constrained Dirichlet boundary VI
`\eqref{Eqn:Dirichlet OCP VI}` on `Y_{s/c} = {y ∈ harmonicSubspace : g_- ≤ y ≤ g_+ a.e.}`
(L3909–3920). -/
theorem existsUnique_dirichletBoundaryVI {ρ : ℝ} (hρ : 0 < ρ) (g_m g_p : L2Ω)
    (hKne : {y : harmonicSubspace mu Omega |
      g_m ≤ᵐ[mu.restrict Omega] TauCeti.W1p.value y.1 ∧
      TauCeti.W1p.value y.1 ≤ᵐ[mu.restrict Omega] g_p}.Nonempty) (yBar : L2Ω) :
    ∃! y_ρ : harmonicSubspace mu Omega,
      (g_m ≤ᵐ[mu.restrict Omega] TauCeti.W1p.value y_ρ.1 ∧
        TauCeti.W1p.value y_ρ.1 ≤ᵐ[mu.restrict Omega] g_p) ∧
      ∀ y : harmonicSubspace mu Omega,
        (g_m ≤ᵐ[mu.restrict Omega] TauCeti.W1p.value y.1 ∧
          TauCeti.W1p.value y.1 ≤ᵐ[mu.restrict Omega] g_p) →
        ⟪yBar, TauCeti.W1p.value (y.1 - y_ρ.1)⟫_ℝ ≤
          ⟪TauCeti.W1p.value y_ρ.1, TauCeti.W1p.value (y.1 - y_ρ.1)⟫_ℝ +
            ρ * ⟪TauCeti.W1p.gradient y_ρ.1, TauCeti.W1p.gradient (y.1 - y_ρ.1)⟫_ℝ := by
  let ι_h : harmonicSubspace mu Omega →L[ℝ] L2Ω :=
    (val1).comp (harmonicSubspace mu Omega).subtypeL
  let K : Set (harmonicSubspace mu Omega) :=
    {y | g_m ≤ᵐ[mu.restrict Omega] TauCeti.W1p.value y.1 ∧
      TauCeti.W1p.value y.1 ≤ᵐ[mu.restrict Omega] g_p}
  have hKcl : IsClosed K := by
    have heq : K = ι_h ⁻¹' Set.Icc g_m g_p := by
      ext y; simp [K, ι_h, Set.mem_Icc]
    rw [heq]; exact isClosed_Icc.preimage ι_h.continuous
  have hKcvx : Convex ℝ K := by
    have heq : K = ι_h.toLinearMap ⁻¹'
        {f : L2Ω | g_m ≤ᵐ[mu.restrict Omega] f ∧ f ≤ᵐ[mu.restrict Omega] g_p} := by
      ext y; simp [K, ι_h]
    rw [heq]; exact (convex_lp_box g_m g_p).linear_preimage _
  have hsym : ∀ u v : harmonicSubspace mu Omega,
      regularizedBilin ι_h (harmonicDirichletForm mu Omega) ρ u v =
      regularizedBilin ι_h (harmonicDirichletForm mu Omega) ρ v u := fun u v ↦ by
    simp only [regularizedBilin_apply, real_inner_comm, harmonicDirichletForm_apply]
  have hvi := existsUnique_variationalInequality (isCoercive_harmonicRegularizedBilin mu Omega hρ)
    hsym (ι_h.gelfandDual yBar) hKne hKcl hKcvx
  simpa only [K, ι_h, Set.mem_ofPred_eq, regularizedBilin_apply,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply, harmonicDirichletForm_apply,
    AddSubgroupClass.coe_sub] using hvi

/-- Saddle-point mixed formulation `\eqref{Eqn:Dirichlet OCP Mixed}` on `H¹(Ω) × H¹₀(Ω)`
(L3928–3938). -/
def IsDirichletBoundaryMixedSolution (ρ : ℝ) (yBar : L2Ω) (y_ρ : W1) (p_ρ : W10) : Prop :=
  (∀ y : W1,
    ⟪TauCeti.W1p.value y_ρ, TauCeti.W1p.value y⟫_ℝ +
      ρ * ⟪TauCeti.W1p.gradient y_ρ, TauCeti.W1p.gradient y⟫_ℝ +
      ⟪grad₀ p_ρ, TauCeti.W1p.gradient y⟫_ℝ = ⟪yBar, TauCeti.W1p.value y⟫_ℝ) ∧
  (∀ q : W10, ⟪TauCeti.W1p.gradient y_ρ, grad₀ q⟫_ℝ = 0)

private lemma isDirichletBoundaryMixedSolution_mp
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : Lp ℝ 2 (mu.restrict Omega)) (y_ρ : TauCeti.W1p mu Omega 2)
    (p_ρ : TauCeti.W1p0 mu Omega 2)
    (h : IsDirichletBoundaryMixedSolution mu Omega ρ yBar y_ρ p_ρ) :
    y_ρ = (dirichletBoundaryState mu Omega hρ yBar).1 ∧
    p_ρ = dirichletPoissonSolver hLap (yBar - TauCeti.W1p.value y_ρ) := by
  obtain ⟨heq1, heq2⟩ := h
  have hy_harm : y_ρ ∈ harmonicSubspace mu Omega :=
    (mem_harmonicSubspace_iff mu Omega y_ρ).mpr heq2
  have hy_vf : ∀ y : harmonicSubspace mu Omega,
      ⟪TauCeti.W1p.value y_ρ, TauCeti.W1p.value y.1⟫_ℝ +
        ρ * ⟪TauCeti.W1p.gradient y_ρ, TauCeti.W1p.gradient y.1⟫_ℝ =
        ⟪yBar, TauCeti.W1p.value y.1⟫_ℝ := fun y ↦ by
    have hp_orth : ⟪w1p0GradientL mu Omega p_ρ, TauCeti.W1p.gradient y.1⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (mem_harmonicSubspace_iff mu Omega y.1).mp y.2 p_ρ
    linarith [heq1 y.1]
  have hy_eq : (⟨y_ρ, hy_harm⟩ : harmonicSubspace mu Omega) =
      dirichletBoundaryState mu Omega hρ yBar :=
    eq_dirichletBoundaryState mu Omega hρ hy_vf
  refine ⟨congrArg Subtype.val hy_eq, ?_⟩
  let p_sol := dirichletPoissonSolver hLap (yBar - TauCeti.W1p.value y_ρ)
  have hdiff : ∀ q : TauCeti.W1p0 mu Omega 2,
      dirichletLaplacianOp mu Omega (p_ρ - p_sol) q = 0 := fun q ↦ by
    rw [map_sub, sub_apply, dirichletLaplacianOp_dirichletPoissonSolver,
      dirichletLaplacianOp_apply_gradient, ContinuousLinearMap.gelfandDual_apply,
      TauCeti.W1p0.valueL_apply, inner_sub_left]
    have hq := heq1 q.1
    rw [w1p0GradientL_apply] at hq
    have hq_harm : ⟪TauCeti.W1p.gradient y_ρ, w1p0GradientL mu Omega q⟫_ℝ = 0 := heq2 q
    rw [w1p0GradientL_apply] at hq_harm
    rw [hq_harm, mul_zero, add_zero] at hq
    linarith
  obtain ⟨c, hc, hcoer⟩ := hLap
  have h0 := hcoer (p_ρ - p_sol)
  rw [hdiff (p_ρ - p_sol)] at h0
  have hnorm0 : ‖p_ρ - p_sol‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p_ρ - p_sol‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < c * ‖p_ρ - p_sol‖ * ‖p_ρ - p_sol‖ := mul_pos (mul_pos hc hpos) hpos
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma w1p_value_eq_sub_add_w1p0
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (y : TauCeti.W1p mu Omega 2) (q : TauCeti.W1p0 mu Omega 2) :
    TauCeti.W1p.value y =
      TauCeti.W1p.value (y - q.1) +
        TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) q := by
  have h := (TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).map_sub y q.1
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply] at h
  rw [TauCeti.W1p0.valueL_apply, h, sub_add_cancel]

private lemma exists_harmonic_decomp
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) (y : TauCeti.W1p mu Omega 2) :
    ∃ q : TauCeti.W1p0 mu Omega 2, y - q.1 ∈ harmonicSubspace mu Omega := by
  let ℓ_y : StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
    (innerSL ℝ (TauCeti.W1p.gradient y)).comp (w1p0GradientL mu Omega)
  refine ⟨hLap.solutionOfFunctional ℓ_y, (mem_harmonicSubspace_iff mu Omega _).mpr fun v ↦ ?_⟩
  have hproj : ⟪w1p0GradientL mu Omega (hLap.solutionOfFunctional ℓ_y),
      w1p0GradientL mu Omega v⟫_ℝ =
      ⟪TauCeti.W1p.gradient y, w1p0GradientL mu Omega v⟫_ℝ := by
    rw [← dirichletLaplacianOp_apply, hLap.apply_solutionOfFunctional_eq ℓ_y v]
    simp only [ℓ_y, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [TauCeti.W1p.gradient_sub, inner_sub_left, ← w1p0GradientL_apply, hproj, sub_self]

private lemma isDirichletBoundaryMixedSolution_of_vf
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {ρ : ℝ}
    (yBar : Lp ℝ 2 (mu.restrict Omega))
    (y_sol : harmonicSubspace mu Omega) (p_sol : TauCeti.W1p0 mu Omega 2)
    (hvf : ∀ z : harmonicSubspace mu Omega,
      ⟪TauCeti.W1p.value y_sol.1, TauCeti.W1p.value z.1⟫_ℝ +
        ρ * ⟪TauCeti.W1p.gradient y_sol.1, TauCeti.W1p.gradient z.1⟫_ℝ =
        ⟪yBar, TauCeti.W1p.value z.1⟫_ℝ)
    (hp : ∀ q : TauCeti.W1p0 mu Omega 2,
      ⟪w1p0GradientL mu Omega p_sol, w1p0GradientL mu Omega q⟫_ℝ =
        ⟪yBar, TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) q⟫_ℝ -
          ⟪TauCeti.W1p.value y_sol.1,
            TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) q⟫_ℝ) :
    IsDirichletBoundaryMixedSolution mu Omega ρ yBar y_sol.1 p_sol := by
  refine ⟨fun y ↦ ?_, (mem_harmonicSubspace_iff mu Omega y_sol.1).mp y_sol.2⟩
  obtain ⟨q_y, hy_harm⟩ := exists_harmonic_decomp hLap y
  have hvf_harm := hvf ⟨y - q_y.1, hy_harm⟩
  have hp_eq := hp q_y
  have hy_grad : TauCeti.W1p.gradient y =
      TauCeti.W1p.gradient (y - q_y.1) + w1p0GradientL mu Omega q_y := by
    rw [TauCeti.W1p.gradient_sub, w1p0GradientL_apply, sub_add_cancel]
  have hy_val := w1p_value_eq_sub_add_w1p0 y q_y
  have hy_sol_qy : ⟪TauCeti.W1p.gradient y_sol.1, w1p0GradientL mu Omega q_y⟫_ℝ = 0 :=
    (mem_harmonicSubspace_iff mu Omega y_sol.1).mp y_sol.2 q_y
  have hp_sol_harm : ⟪w1p0GradientL mu Omega p_sol, TauCeti.W1p.gradient (y - q_y.1)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (mem_harmonicSubspace_iff mu Omega (y - q_y.1)).mp hy_harm p_sol
  have hadd1 : ⟪TauCeti.W1p.value y_sol.1, TauCeti.W1p.value y⟫_ℝ =
      ⟪TauCeti.W1p.value y_sol.1, TauCeti.W1p.value (y - q_y.1)⟫_ℝ +
        ⟪TauCeti.W1p.value y_sol.1,
          TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) q_y⟫_ℝ := by
    rw [hy_val, inner_add_right (𝕜 := ℝ)]
  have hadd2 : ⟪TauCeti.W1p.gradient y_sol.1, TauCeti.W1p.gradient y⟫_ℝ =
      ⟪TauCeti.W1p.gradient y_sol.1, TauCeti.W1p.gradient (y - q_y.1)⟫_ℝ := by
    rw [hy_grad, inner_add_right (𝕜 := ℝ), hy_sol_qy, add_zero]
  have hadd3 : ⟪w1p0GradientL mu Omega p_sol, TauCeti.W1p.gradient y⟫_ℝ =
      ⟪w1p0GradientL mu Omega p_sol, w1p0GradientL mu Omega q_y⟫_ℝ := by
    rw [hy_grad, inner_add_right (𝕜 := ℝ), hp_sol_harm, zero_add]
  have hadd4 : ⟪yBar, TauCeti.W1p.value y⟫_ℝ =
      ⟪yBar, TauCeti.W1p.value (y - q_y.1)⟫_ℝ +
        ⟪yBar, TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) q_y⟫_ℝ := by
    rw [hy_val, inner_add_right (𝕜 := ℝ)]
  rw [hadd1, hadd2, hadd3, hadd4]
  linarith [hvf_harm, hp_eq]

/-- Equivalence between the saddle-point mixed system `\eqref{Eqn:Dirichlet OCP Mixed}` on
`H¹(Ω) × H¹₀(Ω)` and the harmonic variational equation `\eqref{Eqn:Dirichlet OCP gradient equation}`
(Section 4.1, L3923–3938). -/
theorem isDirichletBoundaryMixedSolution_iff
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : Lp ℝ 2 (mu.restrict Omega)) (y_ρ : TauCeti.W1p mu Omega 2)
    (p_ρ : TauCeti.W1p0 mu Omega 2) :
    IsDirichletBoundaryMixedSolution mu Omega ρ yBar y_ρ p_ρ ↔
      y_ρ = (dirichletBoundaryState mu Omega hρ yBar).1 ∧
      p_ρ = dirichletPoissonSolver hLap (yBar - TauCeti.W1p.value y_ρ) :=
  ⟨isDirichletBoundaryMixedSolution_mp hLap hρ yBar y_ρ p_ρ, by
    rintro ⟨rfl, rfl⟩
    refine isDirichletBoundaryMixedSolution_of_vf hLap yBar
      (dirichletBoundaryState mu Omega hρ yBar)
      (dirichletPoissonSolver hLap (yBar - TauCeti.W1p.value
        (dirichletBoundaryState mu Omega hρ yBar).1))
      (dirichletBoundaryState_vf mu Omega hρ yBar) (fun q ↦ ?_)
    have h1 : dirichletLaplacianOp mu Omega
        (dirichletPoissonSolver hLap (yBar - TauCeti.W1p.value
          (dirichletBoundaryState mu Omega hρ yBar).1)) q =
        ((TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (yBar - TauCeti.W1p.value (dirichletBoundaryState mu Omega hρ yBar).1)) q :=
      congrArg (fun (f : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) ↦ f q)
        (dirichletLaplacianOp_dirichletPoissonSolver hLap _)
    rw [dirichletLaplacianOp_apply, ContinuousLinearMap.gelfandDual_apply,
      inner_sub_left (𝕜 := ℝ)] at h1
    exact h1⟩

end DirichletBoundaryControl

/-! ### 4. 1D Benchmark Targets, Green's Function, and Concrete Non-Vacuity Witnesses
(Sections 1 & 3.8.1) -/

section UnitIntervalBenchmark

/-- Smooth 1D target `\overline{y}_1(x) = 4 x (1 - x)` (`\eqref{Eqn:Introduction:target-u1}`). -/
def smoothTarget1D (x : ℝ) : ℝ := 4 * x * (1 - x)

/-- Piecewise linear hat target `\overline{y}_2(x)` (`\eqref{Eqn:Introduction:target-u2}`). -/
def hatTarget1D (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then 0
  else if x ≤ 1 / 2 then 4 * x - 1
  else if x ≤ 3 / 4 then 3 - 4 * x
  else 0

/-- Discontinuous step target `\overline{y}_3(x)` (`\eqref{Eqn:Introduction:target-u3}`). -/
def stepTarget1D (x : ℝ) : ℝ :=
  if 1 / 4 < x ∧ x < 3 / 4 then 1 else 0

/-- 1D Dirichlet Green's function `G(x, y)` on `(0, 1)` (Section 3.8.1, L3331–3335). -/
def greensFunction1D (x y : ℝ) : ℝ :=
  if y ≤ x then y * (1 - x) else x * (1 - y)

/-- Symmetry `G(x, y) = G(y, x)` of the 1D Dirichlet Green's function. -/
theorem greensFunction1D_symm (x y : ℝ) : greensFunction1D x y = greensFunction1D y x := by
  simp only [greensFunction1D]
  split_ifs with h1 h2 h3
  · have heq : x = y := le_antisymm h2 h1; subst heq; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h3

/-- Nonnegativity `0 ≤ G(x, y)` on `[0, 1] × [0, 1]`. -/
theorem greensFunction1D_nonneg {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ greensFunction1D x y := by
  simp only [greensFunction1D]
  split_ifs
  · exact mul_nonneg hy.1 (sub_nonneg.mpr hx.2)
  · exact mul_nonneg hx.1 (sub_nonneg.mpr hy.2)

/-- Boundary vanishing `G(0, y) = 0` and `G(1, y) = 0` for `y ∈ [0, 1]`. -/
theorem greensFunction1D_boundary {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    greensFunction1D 0 y = 0 ∧ greensFunction1D 1 y = 0 := by
  simp only [greensFunction1D]
  refine ⟨?_, ?_⟩
  · split_ifs with h <;> linarith [hy.1]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]; ring

/-- `L²(0, 1)` membership of `smoothTarget1D`. -/
theorem memLp_smoothTarget1D : MemLp smoothTarget1D 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn (by unfold smoothTarget1D; fun_prop)

/-- Bilinear stiffness form `(u, v) ↦ ⟪unitP1Laplacian N u, v⟫` on `unitP1Submodule N`. -/
def unitP1LaplacianForm (N : ℕ) :
    unitP1Submodule N →L[ℝ] StrongDual ℝ (unitP1Submodule N) :=
  (innerSL ℝ).comp (unitP1Laplacian N)

/-- Coercivity of `unitP1LaplacianForm N` with uniform Poincaré constant `π² > 0` for all `N`. -/
theorem isCoercive_unitP1LaplacianForm (N : ℕ) : IsCoercive (unitP1LaplacianForm N) := by
  refine ⟨Real.pi ^ 2, sq_pos_of_pos Real.pi_pos, fun u ↦ ?_⟩
  have h := pi_sq_mul_norm_sq_le_inner_unitP1Laplacian N u
  simpa only [unitP1LaplacianForm, ContinuousLinearMap.comp_apply, innerSL_apply_apply, sq,
    mul_assoc] using h

/-- Concrete infinite-dimensional non-vacuity witness on `UnitIntervalL2 = L²(0, 1)` and
`unitP1Submodule N` (`N ≥ 1`), verifying `finrank = N`, nontriviality, uniform Poincaré coercivity
`c₁ = π²`, benchmark values, and the `O((1/(N+1))²)` Ritz approximation bound. -/
theorem unitP1_nonvacuity_witness {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (unitP1Submodule N) = N ∧
    Nontrivial (unitP1Submodule N) ∧
    IsCoercive (unitP1LaplacianForm N) ∧
    smoothTarget1D (1 / 2) = 1 ∧
    ‖dirichletSineL2 0‖ = 1 ∧
    ‖(unitP1LaplacianInv N (unitP1Proj N (dirichletSineL2 0)) : UnitIntervalL2) -
        dirichletLaplacianInv (dirichletSineL2 0)‖ ≤
      (1 / ((N : ℝ) + 1)) ^ 2 := by
  have hfin : Module.finrank ℝ (unitP1Submodule N) = N := finrank_unitP1Submodule N
  have hpos : 0 < Module.finrank ℝ (unitP1Submodule N) := hfin.symm ▸ by omega
  have hnt : Nontrivial (unitP1Submodule N) := Module.nontrivial_of_finrank_pos hpos
  have hsin_norm : ‖dirichletSineL2 0‖ = 1 := by
    have h1 := inner_dirichletSineL2 0 0
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (dirichletSineL2 0)]
  have hritz :=
    norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le N (dirichletSineL2 0)
  rw [hsin_norm, mul_one] at hritz
  exact ⟨hfin, hnt, isCoercive_unitP1LaplacianForm N, by unfold smoothTarget1D; norm_num,
    hsin_norm, hritz⟩

private lemma poissonEnergyState_ne_zero_of_value_ne_zero {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hLap : IsCoercive (dirichletLaplacianOp mu Omega)) {w : TauCeti.W1p0 mu Omega 2}
    (hw_val : TauCeti.W1p.value w.1 ≠ 0) :
    w ≠ 0 ∧ poissonEnergyState hLap 1 one_pos
      (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) w) ≠ 0 := by
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0
    have h0v : TauCeti.W1p.value (0 : TauCeti.W1p0 mu Omega 2).1 = 0 := by
      simpa only [TauCeti.W1p0.valueL_apply] using
        map_zero (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))
    exact hw_val h0v
  refine ⟨hw_ne, fun hsol ↦ ?_⟩
  have hvf := poissonEnergyState_vf hLap 1 one_pos
    (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) w) w
  rw [hsol, map_zero, map_zero, inner_zero_left, inner_zero_left, mul_zero, add_zero,
    TauCeti.W1p0.valueL_apply] at hvf
  exact hw_val (inner_self_eq_zero.mp hvf.symm)

/-- Open unit ball `B(0, 1) ⊆ ℝ¹` for Sobolev non-vacuity instantiation. -/
def unitBall1DOpen : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Concrete non-vacuity witness on `TauCeti.W1p0 volume unitBall1DOpen 2`:
`dirichletLaplacianOp` is coercive and there exists a nonzero state `w ∈ H¹₀(B(0, 1))`
whose `H⁻¹`-regularized Poisson state solution `poissonEnergyState` is nonzero. -/
theorem w1p0_ball_nonvacuity_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let mu1 : Measure E1 := volume
    ∃ (hLap : IsCoercive (dirichletLaplacianOp mu1 unitBall1DOpen))
      (w : TauCeti.W1p0 mu1 unitBall1DOpen 2),
      w ≠ 0 ∧ poissonEnergyState hLap 1 one_pos
        (TauCeti.W1p0.valueL (mu := mu1) (Omega := unitBall1DOpen) (p := 2) w) ≠ 0 := by
  intro E1 mu1
  have hLap : IsCoercive (dirichletLaplacianOp mu1 unitBall1DOpen) :=
    isCoercive_dirichletLaplacianOp_of_subset_ball (d := 0) (Omega := unitBall1DOpen)
      (z := 0) (R := 1) one_pos (by intro x hx; exact hx)
  have hne : (unitBall1DOpen : Set E1).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  obtain ⟨w, hw_val⟩ := TauCeti.W1p0.exists_value_ne_zero
    (mu := mu1) (Omega := unitBall1DOpen) (p := 2) hne
  exact ⟨hLap, w, poissonEnergyState_ne_zero_of_value_ne_zero hLap hw_val⟩

end UnitIntervalBenchmark

end Papers.arxiv_2505_19062

end
