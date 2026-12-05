module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.SimilarityODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3 (Part 1): Dirichlet Similarity Solutions and Remark 3.2 (`arXiv:2501.08746`)

Formalizes Theorem 3.1 and Remark 3.2 (`main.tex:660-729`) under standard Lean axioms on top of
`SimilarityODE`:
1. Theorem 3.1 existence, uniqueness, and PDE uniqueness for `(P_1)` under `(20)`.
2. Remark 3.2 parametric expressions `(16)`–`(18)`, the `t = 0` boundary singularity (`w_m(0) = 0`
   and non-integrability of `(13d)`), the formal disproof `remark_3_2_not_isProblemP4Solution` with
   standing-hypothesis witness `remark_3_2_hypotheses_inhabited`, and shifted `(P_4)` on `[t_0, t]`
   (`t_0 > 0`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

private theorem neg_sq_similarityEta (z : ℝ) {t : ℝ} (ht : 0 < t) :
    -(z / (2 * Real.sqrt t)) ^ 2 = -z ^ 2 / (4 * t) := by
  rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring

/-! ### 1. Theorem 3.1: Particular Case with a Dirichlet Condition -/

private theorem dirichletGammaG_zero (v₀ : ℝ) : dirichletGammaG v₀ 0 = v₀ := by
  simp [dirichletGammaG_apply]

private theorem dirichletGammaF_zero (L₀ w_m₀ : ℝ) : dirichletGammaF L₀ w_m₀ 0 = w_m₀ := by
  simp [dirichletGammaF_apply]

/-- Derivative of `dirichletGammaG v₀`. -/
theorem hasDerivAt_dirichletGammaG (v₀ γ : ℝ) :
    HasDerivAt (dirichletGammaG v₀) (-2 * v₀ * γ * Real.exp (-γ ^ 2)) γ := by
  rw [dirichletGammaG_def]
  exact (((hasDerivAt_pow 2 γ).neg).exp.const_mul v₀).congr_deriv (by dsimp; ring)

/-- Derivative of `dirichletGammaF L₀ w_m₀`. -/
theorem hasDerivAt_dirichletGammaF (L₀ w_m₀ γ : ℝ) :
    HasDerivAt (dirichletGammaF L₀ w_m₀) (2 * L₀ * γ) γ := by
  rw [dirichletGammaF_def]
  exact (((hasDerivAt_pow 2 γ).const_mul L₀).add_const w_m₀).congr_deriv (by ring)

/-- Strict negativity of `deriv (dirichletGammaG v₀) γ` for `v₀ > 0` and `γ > 0`. -/
theorem deriv_dirichletGammaG_neg {v₀ γ : ℝ} (hv₀ : 0 < v₀) (hγ : 0 < γ) :
    deriv (dirichletGammaG v₀) γ < 0 := by
  rw [(hasDerivAt_dirichletGammaG v₀ γ).deriv]
  linarith [show 0 < 2 * v₀ * γ * Real.exp (-γ ^ 2) by positivity]

/-- Strict positivity of `deriv (dirichletGammaF L₀ w_m₀) γ` for `L₀ > 0` and `γ > 0`. -/
theorem deriv_dirichletGammaF_pos {L₀ w_m₀ γ : ℝ} (hL₀ : 0 < L₀) (hγ : 0 < γ) :
    0 < deriv (dirichletGammaF L₀ w_m₀) γ := by
  rw [(hasDerivAt_dirichletGammaF L₀ w_m₀ γ).deriv]; positivity

/-- Limit of `dirichletGammaG v₀ γ` as `γ → +∞`. -/
theorem tendsto_dirichletGammaG_atTop (v₀ : ℝ) : Tendsto (dirichletGammaG v₀) atTop (𝓝 0) := by
  rw [dirichletGammaG_def]
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))).const_mul v₀

/-- Divergence of `dirichletGammaF L₀ w_m₀ γ` to `+∞` as `γ → +∞` when `L₀ > 0`. -/
theorem tendsto_dirichletGammaF_atTop {L₀ : ℝ} (hL₀ : 0 < L₀) (w_m₀ : ℝ) :
    Tendsto (dirichletGammaF L₀ w_m₀) atTop atTop := by
  rw [dirichletGammaF_def]
  exact ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hL₀).atTop_add tendsto_const_nhds

/-- Strict antitonicity of `G(γ) - F(γ)` on `[0, ∞)` for `L₀ > 0` and `v₀ > 0`. -/
theorem strictAntiOn_dirichletGammaDiff {L₀ v₀ w_m₀ : ℝ} (hL₀ : 0 < L₀) (hv₀_pos : 0 < v₀) :
    StrictAntiOn (fun γ ↦ dirichletGammaG v₀ γ - dirichletGammaF L₀ w_m₀ γ) (Ici 0) := by
  have hderiv : ∀ γ, HasDerivAt (fun x ↦ dirichletGammaG v₀ x - dirichletGammaF L₀ w_m₀ x)
      (-2 * v₀ * γ * Real.exp (-γ ^ 2) - 2 * L₀ * γ) γ :=
    fun γ ↦ (hasDerivAt_dirichletGammaG v₀ γ).sub (hasDerivAt_dirichletGammaF L₀ w_m₀ γ)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun γ ↦ (hderiv γ).continuousAt).continuousOn fun γ hγ ↦ ?_
  rw [interior_Ici] at hγ; have hγ0 : 0 < γ := hγ; rw [(hderiv γ).deriv]
  linarith [show 0 < 2 * v₀ * γ * Real.exp (-γ ^ 2) by positivity,
    show 0 < 2 * L₀ * γ by positivity]

/-- Existence and uniqueness of a positive root `γ > 0` to `v₀ exp(-γ^2) = L₀ γ^2 + w_{m₀}`. -/
theorem existsUnique_dirichlet_gamma {L₀ v₀ w_m₀ : ℝ}
    (hL₀ : 0 < L₀) (hwm₀ : 0 ≤ w_m₀) (hv₀ : w_m₀ < v₀) :
    ∃! γ : ℝ, 0 < γ ∧ dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ := by
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt hwm₀ hv₀
  let H : ℝ → ℝ := fun γ ↦ dirichletGammaG v₀ γ - dirichletGammaF L₀ w_m₀ γ
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun γ ↦
    ((hasDerivAt_dirichletGammaG v₀ γ).sub (hasDerivAt_dirichletGammaF L₀ w_m₀ γ)).continuousAt
  have hH0 : 0 < H 0 := by dsimp only [H]; rw [dirichletGammaG_zero, dirichletGammaF_zero]; linarith
  let M : ℝ := Real.sqrt (v₀ / L₀) + 1
  have hHM : H M < 0 := by
    dsimp only [H]; rw [dirichletGammaG_apply, dirichletGammaF_apply]
    have hsq := Real.sq_sqrt (div_nonneg hv₀_pos.le hL₀.le)
    have hrt := Real.sqrt_nonneg (v₀ / L₀)
    have hM2 : v₀ / L₀ < M ^ 2 := by dsimp only [M]; nlinarith
    have hLM2 := mul_lt_mul_of_pos_left hM2 hL₀; rw [mul_div_cancel₀ _ hL₀.ne'] at hLM2
    have hexp_le : Real.exp (-M ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  obtain ⟨γ, hγ_mem, hHγ⟩ := intermediate_value_Icc' (show 0 ≤ M by positivity)
    hH_cont.continuousOn ⟨hHM.le, hH0.le⟩
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_mem.1 (by rintro rfl; linarith)
  exact ⟨γ, ⟨hγ_pos, sub_eq_zero.mp hHγ⟩, fun γ' ⟨hγ'_pos, hEq'⟩ ↦
    (strictAntiOn_dirichletGammaDiff (w_m₀ := w_m₀) hL₀ hv₀_pos).injOn hγ'_pos.le hγ_pos.le
      ((sub_eq_zero.mpr hEq').trans hHγ.symm)⟩

/-- Algebraic characterization of Dirichlet similarity ODE solutions within `similarityFuncT A B`.
-/
theorem theorem_3_1_dirichlet_ode_iff {L₀ v₀ w_m₀ A B γ : ℝ} (hγ : 0 < γ) :
    IsDirichletSimilarityODESolution L₀ v₀ w_m₀ (similarityFuncT A B) γ ↔
      A = v₀ ∧ B = -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ ∧
        dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ := by
  rw [isDirichletSimilarityODESolution_iff, dirichletGammaG_apply, dirichletGammaF_apply]
  constructor
  · rintro ⟨_, _, hderiv, hγval, h0val⟩
    rw [similarityFuncT_zero] at h0val; rw [deriv_similarityFuncT, h0val] at hderiv
    have hB : B = -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ := by linarith
    rw [similarityFuncT_apply, similarityBasisPhi_apply, h0val, hB] at hγval
    exact ⟨h0val, hB, by linarith⟩
  · rintro ⟨rfl, rfl, htrans⟩
    refine ⟨hγ, fun η _ _ ↦ similarityFuncT_ode _ _ η, by rw [deriv_similarityFuncT]; ring,
      by rw [similarityFuncT_apply, similarityBasisPhi_apply]; linarith, similarityFuncT_zero _ _⟩

/-- Bridge identity rewriting `dirichletSimilarityW` in terms of `similarityFuncT` for `t > 0`. -/
theorem dirichletSimilarityW_eq_similarityFuncT (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    dirichletSimilarityW v₀ L₀ γ z t =
      2 * Real.sqrt t *
        similarityFuncT v₀ (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) (similarityEta z t) := by
  rw [dirichletSimilarityW_apply, similarityFuncT_apply, similarityBasisPhi_apply,
    similarityEta_apply, neg_sq_similarityEta z ht]
  field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

/-- Explicit first spatial derivative of `dirichletSimilarityW` for `t > 0`. -/
theorem dirichletSimilarityW_partialSpace (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    partialSpace (dirichletSimilarityW v₀ L₀ γ) z t =
      v₀ * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) -
        L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ := by
  rw [partialSpace_congr_space (v := fun ξ τ ↦ 2 * Real.sqrt τ *
      similarityFuncT v₀ (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) (similarityEta ξ τ))
      (fun ξ ↦ dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ ξ ht),
    similarity_partialSpace ht (differentiable_similarityFuncT _ _ _),
    deriv_similarityFuncT, similarityEta_apply]; ring

/-- Explicit second spatial derivative of `dirichletSimilarityW` for `t > 0`. -/
theorem dirichletSimilarityW_partialSpace2 (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    partialSpace2 (dirichletSimilarityW v₀ L₀ γ) z t =
      (v₀ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) := by
  rw [partialSpace2_congr_space (v := fun ξ τ ↦ 2 * Real.sqrt τ *
      similarityFuncT v₀ (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) (similarityEta ξ τ))
      (fun ξ ↦ dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ ξ ht),
    similarity_partialSpace2 ht (differentiable_similarityFuncT _ _)
      (differentiable_deriv_similarityFuncT _ _ _),
    deriv2_similarityFuncT, similarityEta_apply, neg_sq_similarityEta z ht]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Theorem 3.1 (sufficiency): if `γ > 0` solves `v₀ exp(-γ^2) = L₀ γ^2 + w_{m₀}`, then
`(dirichletSimilarityW v₀ L₀ γ, dirichletSimilarityS γ)` solves `(P_1)`. -/
theorem theorem_3_1_dirichlet_similarity_solution {L₀ v₀ w_m₀ γ : ℝ}
    (hγ : 0 < γ) (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ) :
    IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
      (specialMeltingTemp w_m₀) (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ) := by
  let B : ℝ := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
  let T : ℝ → ℝ := similarityFuncT v₀ B
  obtain ⟨_, _, hT'γ, hTγ, hT0⟩ := isDirichletSimilarityODESolution_iff.mp
    ((theorem_3_1_dirichlet_ode_iff hγ).mpr ⟨rfl, rfl, htrans⟩)
  let W : ℝ → ℝ → ℝ := fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)
  have hW_eq : ∀ ξ τ, 0 < τ → dirichletSimilarityW v₀ L₀ γ ξ τ = W ξ τ :=
    fun ξ _ hτ ↦ dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ ξ hτ
  have hw_reg : IsClassicalHeatRegOn (dirichletSimilarityW v₀ L₀ γ)
      (movingDomain (dirichletSimilarityS γ)) := by
    let Ω := movingDomain (dirichletSimilarityS γ)
    have hΩ_pos : ∀ p ∈ Ω, (0 : ℝ) < p.2 := fun p hp ↦ (mem_movingDomain_iff.mp hp).1
    have hη_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / (2 * Real.sqrt p.2)) Ω :=
      continuousOn_fst.div ((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2)
        fun p hp ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
    have hT_c : ContinuousOn T univ := (differentiable_similarityFuncT v₀ B).continuous.continuousOn
    have hinv_s : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / Real.sqrt p.2) Ω :=
      continuousOn_const.div (continuous_sqrt.comp continuous_snd).continuousOn
        fun p hp ↦ (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
    rw [isClassicalHeatRegOn_iff]
    refine ⟨?_, ?_, ?_, ?_, fun p hp ↦ ?_⟩
    · refine (((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2).mul
        (hT_c.comp hη_cont (mapsTo_univ _ _))).congr fun p hp ↦ ?_
      dsimp only [Function.uncurry]; rw [hW_eq p.1 p.2 (hΩ_pos p hp)]
      simp only [W, similarityEta_apply, Pi.mul_apply, Function.comp_apply]
    · refine ((((continuous_erf.continuousOn.comp hη_cont (mapsTo_univ _ _)).const_mul
        (v₀ * Real.sqrt Real.pi)).sub continuousOn_const).sub continuousOn_const).congr
        fun p hp ↦ dirichletSimilarityW_partialSpace v₀ L₀ γ p.1 (hΩ_pos p hp)
    · have hη_s : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2) Ω :=
        hη_cont.div (continuous_sqrt.comp continuous_snd).continuousOn
          fun p hp ↦ (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
      refine ((hinv_s.mul (hT_c.comp hη_cont (mapsTo_univ _ _))).sub
        (hη_s.mul ((differentiable_deriv_similarityFuncT v₀ B).continuous.continuousOn.comp
          hη_cont (mapsTo_univ _ _)))).congr fun p hp ↦ ?_
      have hp2 := hΩ_pos p hp; dsimp only [Function.uncurry]
      rw [partialTime_congr_nhds (v := W) (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hp2, fun τ hτ ↦ hW_eq p.1 τ hτ⟩),
        similarity_partialTime hp2 (differentiable_similarityFuncT v₀ B _)]
      simp only [T, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, similarityEta_apply]
    · exact ((hinv_s.const_mul v₀).mul (Real.continuous_exp.continuousOn.comp
        (((continuous_pow 2).comp continuous_fst).neg.continuousOn.div
          (continuous_snd.continuousOn.const_mul 4) fun p hp ↦ by linarith [hΩ_pos p hp])
        (mapsTo_univ _ _))).congr fun p hp ↦ by
          dsimp only [Function.uncurry]; rw [dirichletSimilarityW_partialSpace2 v₀ L₀ γ p.1
            (hΩ_pos p hp)]
          simp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply, Pi.neg_apply,
            div_eq_mul_inv, one_mul]
    · have hp2 := hΩ_pos p hp
      have h2sqrt : DifferentiableAt ℝ (fun τ ↦ 2 * Real.sqrt τ) p.2 :=
        ((Real.hasDerivAt_sqrt hp2.ne').const_mul 2).differentiableAt
      have hη_t : DifferentiableAt ℝ (fun τ ↦ similarityEta p.1 τ) p.2 := by
        rw [show (fun τ ↦ similarityEta p.1 τ) = fun τ ↦ p.1 / (2 * Real.sqrt τ) from
          funext fun τ ↦ similarityEta_apply p.1 τ]
        exact (differentiableAt_const p.1).div h2sqrt
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hp2).ne')
      refine ⟨?_, (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, isOpen_Ioi.mem_nhds hp2, fun τ hτ ↦ hW_eq p.1 τ hτ⟩).differentiableAt_iff.mpr
          (h2sqrt.mul ((differentiable_similarityFuncT v₀ B _).comp p.2 hη_t)), ?_⟩
      · rw [show (fun ξ ↦ dirichletSimilarityW v₀ L₀ γ ξ p.2) = fun ξ ↦ W ξ p.2 from
          funext fun ξ ↦ hW_eq ξ p.2 hp2]
        exact ((differentiable_similarityFuncT v₀ B _).comp p.1
          (hasDerivAt_similarityEta_space p.1 p.2).differentiableAt).const_mul _
      · have hfn : (fun ξ ↦ partialSpace (dirichletSimilarityW v₀ L₀ γ) ξ p.2) =
            fun ξ ↦ deriv T (ξ / (2 * Real.sqrt p.2)) := by
          ext ξ; rw [partialSpace_congr_space (v := W) (fun η ↦ hW_eq η p.2 hp2),
            similarity_partialSpace hp2 (differentiable_similarityFuncT v₀ B _),
              similarityEta_apply]
        rw [hfn]; exact (differentiable_deriv_similarityFuncT v₀ B _).comp p.1
          ((hasDerivAt_id' p.1).div_const (2 * Real.sqrt p.2)).differentiableAt
  rw [isProblemP1Solution_iff]
  refine ⟨fun t ht ↦ by rw [dirichletSimilarityS_apply]; positivity,
    fun t ht ↦ by rw [dirichletSimilarityS_def]; exact ((Real.hasDerivAt_sqrt ht.ne').const_mul
      (2 * γ)).differentiableAt,
    hw_reg, ?_, ?_, ?_, ?_, by rw [dirichletSimilarityS_apply, Real.sqrt_zero, mul_zero]⟩
  · intro z t ht _ _
    rw [partialSpace2_congr_space (v := W) (fun ξ ↦ hW_eq ξ t ht),
      partialTime_congr_nhds (v := W) (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds ht, fun τ hτ ↦ hW_eq z τ hτ⟩)]
    exact (similarity_heat_eq_iff_ode ht (differentiable_similarityFuncT v₀ B)
      (differentiable_deriv_similarityFuncT v₀ B (similarityEta z t))).mpr
      (similarityFuncT_ode v₀ B (similarityEta z t))
  · intro t ht; refine ⟨?_, ?_⟩
    · rw [show (fun ξ ↦ dirichletSimilarityW v₀ L₀ γ ξ t) = fun ξ ↦ W ξ t from
        funext fun ξ ↦ hW_eq ξ t ht]
      exact ((differentiable_similarityFuncT v₀ B _).comp (dirichletSimilarityS γ t)
        (hasDerivAt_similarityEta_space (dirichletSimilarityS γ t) t).differentiableAt).const_mul _
    · rw [partialSpace_congr_space (fun ξ ↦ hW_eq ξ t ht),
        similarity_partialSpace ht (differentiable_similarityFuncT v₀ B _),
        similarityEta_at_boundary γ ht, hT'γ,
        specialLatentHeat_apply, deriv_dirichletSimilarityS γ ht]
      field_simp [(Real.sqrt_pos.mpr ht).ne']
  · intro t ht; rw [hW_eq _ t ht]; dsimp only [W, T]
    rw [similarityEta_at_boundary γ ht, hTγ, specialMeltingTemp_apply]; ring
  · intro t ht; rw [hW_eq 0 t ht]; dsimp only [W, T]
    rw [similarityEta_apply, zero_div, hT0, specialFixedFaceTemp_apply]; ring

/-- Theorem 3.1 (existence and uniqueness). -/
theorem theorem_3_1_existsUnique_dirichlet_similarity
    {L₀ v₀ w_m₀ : ℝ} (hL₀ : 0 < L₀) (hwm₀ : 0 ≤ w_m₀) (hv₀ : w_m₀ < v₀) :
    ∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧
      IsDirichletSimilarityODESolution L₀ v₀ w_m₀ (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
        (specialMeltingTemp w_m₀) (dirichletSimilarityW v₀ L₀ p.2.2)
        (dirichletSimilarityS p.2.2) := by
  obtain ⟨γ, ⟨hγ_pos, htrans⟩, huniq⟩ := existsUnique_dirichlet_gamma hL₀ hwm₀ hv₀
  refine ⟨(v₀, -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ, γ),
    ⟨hγ_pos, (theorem_3_1_dirichlet_ode_iff hγ_pos).mpr ⟨rfl, rfl, htrans⟩,
      theorem_3_1_dirichlet_similarity_solution hγ_pos htrans⟩, ?_⟩
  rintro ⟨A', B', γ'⟩ ⟨hγ'_pos, hode', _⟩
  obtain ⟨hA', hB', htrans'⟩ := (theorem_3_1_dirichlet_ode_iff hγ'_pos).mp hode'
  have hγ_eq : γ' = γ := huniq γ' ⟨hγ'_pos, htrans'⟩
  subst hγ_eq; exact Prod.ext hA' (Prod.ext hB' rfl)

/-- Uniqueness of any regular Dirichlet similarity ODE profile on `[0, γ]`. -/
theorem theorem_3_1_dirichlet_profile_unique
    {L₀ v₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} (hode : IsDirichletSimilarityODESolution L₀ v₀ w_m₀ T γ)
    (hT_cont : ContinuousOn T (Icc 0 γ)) (hT_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η)
    (hT'_cont : ContinuousOn (deriv T) (Icc 0 γ))
    (hT'_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ (deriv T) η) :
    dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ ∧
      (∀ η ∈ Icc 0 γ,
        T η = similarityFuncT v₀ (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) η) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γ t →
        2 * Real.sqrt t * T (similarityEta z t) = dirichletSimilarityW v₀ L₀ γ z t) := by
  obtain ⟨hγ, heq, hT'γ, hTγ, hT0⟩ := isDirichletSimilarityODESolution_iff.mp hode
  obtain ⟨B, hTeq, hT'eq⟩ := similarity_ode_unique_on_Icc hγ hT_cont hT_diff hT'_cont hT'_diff heq
  have hode_AB : IsDirichletSimilarityODESolution L₀ v₀ w_m₀ (similarityFuncT (T 0) B) γ :=
    isDirichletSimilarityODESolution_iff.mpr ⟨hγ, fun η _ _ ↦ similarityFuncT_ode _ _ η,
      by rw [← hT'eq γ ⟨hγ.le, le_rfl⟩, hT'γ], by rw [← hTeq γ ⟨hγ.le, le_rfl⟩, hTγ],
      by rw [similarityFuncT_zero, hT0]⟩
  obtain ⟨hA, hB, htrans⟩ := (theorem_3_1_dirichlet_ode_iff hγ).mp hode_AB
  refine ⟨htrans, fun η hη ↦ by rw [hTeq η hη, hA, hB], fun z t ht hz hzs ↦ ?_⟩
  have hη_mem : similarityEta z t ∈ Icc 0 γ := by
    rw [similarityEta_apply]; rw [dirichletSimilarityS_apply] at hzs
    exact ⟨div_nonneg hz (by positivity),
      (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr ht))).mpr (by linarith)⟩
  rw [hTeq _ hη_mem, hA, hB, ← dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ z ht]

/-- PDE-level uniqueness for Theorem 3.1. -/
theorem theorem_3_1_pde_similarity_unique
    {L₀ v₀ w_m₀ γ γStar : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hL₀ : 0 < L₀) (hv₀ : 0 < v₀) (hγ : 0 < γ) (hγStar : 0 < γStar)
    (htransStar : dirichletGammaG v₀ γStar = dirichletGammaF L₀ w_m₀ γStar)
    (hT_cont : ContinuousOn T (Icc 0 γ)) (hT'_cont : ContinuousOn (deriv T) (Icc 0 γ))
    (hT_gamma : DifferentiableAt ℝ T γ)
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
      (specialMeltingTemp w_m₀) w (dirichletSimilarityS γ)) :
    γ = γStar ∧
      (∀ η ∈ Icc 0 γ,
        T η = similarityFuncT v₀ (-L₀ * γStar - v₀ * Real.sqrt Real.pi * erf γStar) η) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γStar t →
        w z t = dirichletSimilarityW v₀ L₀ γStar z t) := by
  have hode := isProblemP1Solution_similarity_to_ode hγ hT_gamma hw hp1
  obtain ⟨hT_Ioo, hT'_Ioo⟩ := similarity_profile_diff_Ioo hw hp1
  obtain ⟨htrans, hT_prof, hw_prof⟩ :=
    theorem_3_1_dirichlet_profile_unique hode hT_cont hT_Ioo hT'_cont hT'_Ioo
  have hγ_eq : γ = γStar := (strictAntiOn_dirichletGammaDiff (w_m₀ := w_m₀) hL₀ hv₀).injOn
    hγ.le hγStar.le (by rw [htrans, htransStar, sub_self, sub_self])
  subst hγ_eq; exact ⟨rfl, hT_prof, fun z t ht hz hzs ↦ by rw [hw z t ht hz hzs,
    hw_prof z t ht hz hzs]⟩

/-! ### 2. Remark 3.2: Parametric Expressions, `t = 0` Singularity, and Shifted `(P_4)` -/

/-- Sign and monotonicity of `dirichletSimilarityW` on `0 ≤ z ≤ s(t)` under `L₀ > 0`,
`0 ≤ w_m₀ < v₀`, `γ > 0`. -/
theorem dirichletSimilarityW_pos_and_partialSpace_neg
    {L₀ v₀ w_m₀ γ z t : ℝ} (hL₀ : 0 < L₀) (hv₀ : 0 < v₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ dirichletSimilarityS γ t) :
    partialSpace (dirichletSimilarityW v₀ L₀ γ) z t < 0 ∧
      w_m₀ * (2 * Real.sqrt t) ≤ dirichletSimilarityW v₀ L₀ γ z t ∧
      (z < dirichletSimilarityS γ t → 0 ≤ w_m₀ → 0 < dirichletSimilarityW v₀ L₀ γ z t) := by
  let B : ℝ := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
  let T : ℝ → ℝ := similarityFuncT v₀ B
  have hη_le : similarityEta z t ≤ γ := by
    rw [← similarityEta_at_boundary γ ht, similarityEta_apply, similarityEta_apply]
    exact div_le_div_of_nonneg_right hzs (mul_pos two_pos (Real.sqrt_pos.mpr ht)).le
  have hη_mem : similarityEta z t ∈ Icc 0 γ :=
    ⟨by rw [similarityEta_apply]; exact div_nonneg hz0 (by positivity), hη_le⟩
  have h_deriv_neg : ∀ η, η ≤ γ → deriv T η ≤ -L₀ * γ := fun η hηγ ↦ by
    rw [deriv_similarityFuncT]; dsimp only [B]
    linarith [mul_le_mul_of_nonneg_left (strictMono_erf.monotone hηγ)
      (mul_nonneg hv₀.le (Real.sqrt_nonneg Real.pi))]
  have h_anti : StrictAntiOn T (Icc 0 γ) := strictAntiOn_of_deriv_neg (convex_Icc 0 γ)
    (differentiable_similarityFuncT v₀ B).continuous.continuousOn fun η hη ↦ by
      rw [interior_Icc] at hη; exact lt_of_le_of_lt (h_deriv_neg η hη.2.le) (by nlinarith)
  have hTγ : T γ = w_m₀ := (isDirichletSimilarityODESolution_iff.mp
    ((theorem_3_1_dirichlet_ode_iff hγ).mpr ⟨rfl, rfl, htrans⟩)).2.2.2.1
  have hw_eq := dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ z ht
  have hwz_eq : partialSpace (dirichletSimilarityW v₀ L₀ γ) z t = deriv T (similarityEta z t) := by
    rw [dirichletSimilarityW_partialSpace v₀ L₀ γ z ht, deriv_similarityFuncT, similarityEta_apply]
    dsimp only [B]; ring
  refine ⟨by rw [hwz_eq]; exact lt_of_le_of_lt (h_deriv_neg _ hη_le) (by nlinarith), ?_, ?_⟩
  · rw [hw_eq, mul_comm w_m₀, ← hTγ]
    exact mul_le_mul_of_nonneg_left (h_anti.antitoneOn hη_mem ⟨hγ.le, le_rfl⟩ hη_le)
      (mul_nonneg two_pos.le (Real.sqrt_nonneg t))
  · intro hz_lt _
    have hη_lt : similarityEta z t < γ := by
      rw [← similarityEta_at_boundary γ ht, similarityEta_apply, similarityEta_apply]
      exact div_lt_div_of_pos_right hz_lt (mul_pos two_pos (Real.sqrt_pos.mpr ht))
    rw [hw_eq]; exact mul_pos (by positivity)
      (by have := h_anti hη_mem ⟨hγ.le, le_rfl⟩ hη_lt; linarith [hTγ])

/-- Positivity of `1 - 2 m w_z / (σ w)` on `0 ≤ z ≤ s(t)`. -/
theorem dirichletSimilarityW_one_add_mul_coleHopf_pos
    {σ m L₀ v₀ w_m₀ γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hwm₀ : 0 < w_m₀) (hv₀ : w_m₀ < v₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ dirichletSimilarityS γ t) :
    0 < 1 - 2 * m * partialSpace (dirichletSimilarityW v₀ L₀ γ) z t /
      (σ * dirichletSimilarityW v₀ L₀ γ z t) := by
  obtain ⟨hwz_neg, hw_ge, _⟩ :=
    dirichletSimilarityW_pos_and_partialSpace_neg hL₀ (lt_trans hwm₀ hv₀) hγ ht htrans hz0 hzs
  have hw_pos : 0 < dirichletSimilarityW v₀ L₀ γ z t :=
    lt_of_lt_of_le (mul_pos hwm₀ (by positivity)) hw_ge
  have hneg : 2 * m * partialSpace (dirichletSimilarityW v₀ L₀ γ) z t /
      (σ * dirichletSimilarityW v₀ L₀ γ z t) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hwz_neg) (mul_pos hσ hw_pos)
  linarith

private theorem dirichletSimilarityW_zero_vals (v₀ L₀ γ : ℝ) {t : ℝ} (ht : 0 < t) :
    dirichletSimilarityW v₀ L₀ γ 0 t = 2 * v₀ * Real.sqrt t ∧
      partialSpace (dirichletSimilarityW v₀ L₀ γ) 0 t =
        -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ ∧
      partialSpace2 (dirichletSimilarityW v₀ L₀ γ) 0 t = v₀ / Real.sqrt t :=
  ⟨by rw [dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ 0 ht, similarityEta_apply, zero_div,
     similarityFuncT_zero]; ring,
   by rw [dirichletSimilarityW_partialSpace v₀ L₀ γ 0 ht, zero_div, erf_zero]; ring,
   by rw [dirichletSimilarityW_partialSpace2 v₀ L₀ γ 0 ht, zero_pow two_ne_zero, neg_zero, zero_div,
     Real.exp_zero, mul_one]⟩

private theorem dirichletSimilarityW_boundary_vals {L₀ v₀ w_m₀ γ t : ℝ} (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ) :
    dirichletSimilarityW v₀ L₀ γ (dirichletSimilarityS γ t) t = 2 * w_m₀ * Real.sqrt t ∧
      partialSpace (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ t) t = -L₀ * γ ∧
      partialSpace2 (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ t) t =
        (L₀ * γ ^ 2 + w_m₀) / Real.sqrt t := by
  have harg : dirichletSimilarityS γ t / (2 * Real.sqrt t) = γ := by
    simpa [similarityEta_apply] using similarityEta_at_boundary γ ht
  rw [dirichletGammaG_apply, dirichletGammaF_apply] at htrans
  refine ⟨?_, by rw [dirichletSimilarityW_partialSpace v₀ L₀ γ _ ht, harg]; ring, ?_⟩
  · rw [dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ _ ht, similarityEta_at_boundary γ ht,
      similarityFuncT_apply, similarityBasisPhi_apply,
      show v₀ * (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * erf γ) +
        (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) * γ = w_m₀ by linarith]; ring
  · rw [dirichletSimilarityW_partialSpace2 v₀ L₀ γ _ ht,
      show -(dirichletSimilarityS γ t) ^ 2 / (4 * t) = -γ ^ 2 by
        rw [dirichletSimilarityS_apply, mul_pow, mul_pow, Real.sq_sqrt ht.le]
        field_simp [ht.ne']; ring, div_mul_eq_mul_div, htrans]

private theorem parametricY0_val {σ m L₀ v₀ γ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (hv₀ : 0 < v₀) (ht : 0 < t) :
    parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) t = (1 / m) * Real.log
      (1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) / (σ * v₀ * Real.sqrt t)) := by
  obtain ⟨hw0, hwz0, _⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ ht
  apply mul_left_cancel₀ hm
  rw [parametricY0FromW_apply, parametricYFromW_apply, hw0, hwz0]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hv₀.ne', (Real.sqrt_pos.mpr ht).ne']; ring

private theorem parametricY1_val {σ m L₀ v₀ w_m₀ γ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (hwm₀ : 0 < w_m₀) (ht : 0 < t) (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ) :
    parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ) t =
      (1 / m) * Real.log (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) := by
  obtain ⟨hws, hwzs, _⟩ := dirichletSimilarityW_boundary_vals ht htrans
  apply mul_left_cancel₀ hm
  rw [parametricY1FromW_apply, parametricYFromW_apply, hws, hwzs]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hwm₀.ne', (Real.sqrt_pos.mpr ht).ne']; ring

/-- Remark 3.2: explicit derivatives and parametric free-boundary formulas `Y_0(t)` and `Y_1(t)`
for `(P_4)` evaluated on `(dirichletSimilarityW, dirichletSimilarityS)` with strictly positive
logarithm arguments (`> 1`). -/
theorem remark_3_2_dirichlet_parametric_P4
    {σ m L₀ v₀ w_m₀ γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hv₀ : 0 < v₀) (hwm₀ : 0 < w_m₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ) :
    partialSpace (dirichletSimilarityW v₀ L₀ γ) z t =
        v₀ * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) -
          L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ ∧
      partialSpace2 (dirichletSimilarityW v₀ L₀ γ) z t =
        (v₀ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) ∧
      parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) t =
        (1 / m) * Real.log (1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) /
          (σ * v₀ * Real.sqrt t)) ∧
      parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ) t =
        (1 / m) * Real.log (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) ∧
      1 < 1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) / (σ * v₀ * Real.sqrt t) ∧
      1 < 1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t) := by
  have herf := erf_pos hγ
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hrt := Real.sqrt_pos.mpr ht
  exact ⟨dirichletSimilarityW_partialSpace v₀ L₀ γ z ht,
    dirichletSimilarityW_partialSpace2 v₀ L₀ γ z ht,
    parametricY0_val hσ.ne' hm.ne' hv₀ ht,
    parametricY1_val hσ.ne' hm.ne' hwm₀ ht htrans,
    lt_add_of_pos_right 1 (by positivity),
    lt_add_of_pos_right 1 (by positivity)⟩

/-- Explicit parametric formula (16) (`\label{sol_1}`, `main.tex:550, 728`) for `θ(y, t)`. -/
theorem remark_3_2_dirichlet_parametric_theta
    {σ m L₀ v₀ γ z t : ℝ} (ht : 0 < t) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let η := z / (2 * Real.sqrt t)
    let B := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
    parametricThetaFromW σ m w z t =
      (m * (v₀ * Real.sqrt Real.pi * erf η + B) * (2 * Real.sqrt t * (v₀ * similarityBasisPhi η +
        B * η)) -
        (σ / 2) * (2 * Real.sqrt t * (v₀ * similarityBasisPhi η + B * η)) ^ 2) /
      (((v₀ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t))) *
        (2 * Real.sqrt t * (v₀ * similarityBasisPhi η + B * η)) -
        (v₀ * Real.sqrt Real.pi * erf η + B) ^ 2) := by
  dsimp only
  rw [parametricThetaFromW_apply, dirichletSimilarityW_partialSpace v₀ L₀ γ z ht,
    dirichletSimilarityW_partialSpace2 v₀ L₀ γ z ht,
    dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ z ht,
    similarityFuncT_apply, similarityEta_apply]; ring

/-- Boundary singularity at `t = 0` under (20): `w_m(0) = 0` and `(coleHopfTransform σ w 0 τ)^2`
scales as `c / τ` for `τ > 0` with `c > 0`, so it is not `IntervalIntegrable` on `0..t`. -/
theorem remark_3_2_singularity_at_zero
    {σ L₀ v₀ w_m₀ γ t : ℝ} (hσ : σ ≠ 0) (hL₀ : 0 < L₀)
    (hv₀ : 0 < v₀) (hγ : 0 < γ) (ht : 0 < t) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let c := (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) ^ 2 / (σ ^ 2 * v₀ ^ 2)
    specialMeltingTemp w_m₀ 0 = 0 ∧ 0 < c ∧
      (∀ τ, 0 < τ → (coleHopfTransform σ w 0 τ) ^ 2 = c * τ⁻¹) ∧
      ¬ IntervalIntegrable (fun τ ↦ (coleHopfTransform σ w 0 τ) ^ 2) volume 0 t := by
  dsimp only
  set c := (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) ^ 2 / (σ ^ 2 * v₀ ^ 2)
  have h1 := erf_pos hγ; have h2 := Real.sqrt_pos.mpr Real.pi_pos
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos (by positivity))
    (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_pos hv₀))
  have hscale : ∀ τ, 0 < τ → (coleHopfTransform σ (dirichletSimilarityW v₀ L₀ γ) 0 τ) ^ 2 =
      c * τ⁻¹ := fun τ hτ ↦ by
    obtain ⟨hw0, hwz0, _⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ hτ
    rw [coleHopfTransform_apply, hw0, hwz0]
    dsimp only [c]; field_simp [hσ, hv₀.ne', (Real.sqrt_pos.mpr hτ).ne']
    rw [Real.sq_sqrt hτ.le]; ring
  refine ⟨by simp [specialMeltingTemp_apply], hc_pos, hscale, fun hint ↦ ?_⟩
  have hint_c : IntervalIntegrable (fun τ ↦ c * τ⁻¹) volume 0 t :=
    hint.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦
        hscale τ (by rw [uIoc_of_le ht.le] at hτ; exact hτ.1)))
  have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 t := by
    simpa [hc_pos.ne'] using hint_c.const_mul c⁻¹
  rcases intervalIntegrable_inv_iff.mp hint_inv with h0 | hmem
  · exact ht.ne h0
  · exact hmem left_mem_uIcc

private theorem dirichlet_P4_integrand_eq_half_inv
    {σ m L₀ v₀ γ τ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (hv₀ : 0 < v₀) (hτ : 0 < τ)
    (hdom : 0 < 1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) /
      (σ * v₀ * Real.sqrt τ)) :
    σ ^ 2 * (Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) - 1) ^ 2 /
        (4 * m ^ 2) -
      σ * Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) /
        (2 * parametricThetaFromW σ m (dirichletSimilarityW v₀ L₀ γ) 0 τ) = (1 / 2) * τ⁻¹ := by
  set B := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
  have hsqrt_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  obtain ⟨hw0, hwz0, hwzz0⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ hτ
  have hexpY0 : Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) =
      1 - m * B / (σ * v₀ * Real.sqrt τ) := by
    rw [parametricY0_val hσ hm hv₀ hτ, ← mul_assoc, mul_one_div_cancel hm, one_mul,
      Real.exp_log hdom]
    dsimp only [B]; ring
  have hfact : 2 * m * B * v₀ * Real.sqrt τ - 2 * σ * v₀ ^ 2 * τ =
      -(2 * v₀ * Real.sqrt τ) * (σ * v₀ * Real.sqrt τ - m * B) := by
    rw [show 2 * σ * v₀ ^ 2 * τ = 2 * σ * v₀ ^ 2 * (Real.sqrt τ) ^ 2 by rw [hsq] ]
    ring
  have hθ0 : parametricThetaFromW σ m (dirichletSimilarityW v₀ L₀ γ) 0 τ =
      (-(2 * v₀ * Real.sqrt τ) * (σ * v₀ * Real.sqrt τ - m * B)) / (2 * v₀ ^ 2 - B ^ 2) := by
    rw [← hfact, parametricThetaFromW_apply, hw0, hwz0, hwzz0,
      show v₀ / Real.sqrt τ * (2 * v₀ * Real.sqrt τ) -
          (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) ^ 2 = 2 * v₀ ^ 2 - B ^ 2 by
        dsimp only [B]; field_simp [hsqrt_ne] ]
    congr 1; dsimp only [B]
    rw [show (2 * v₀ * Real.sqrt τ) ^ 2 = 4 * v₀ ^ 2 * (Real.sqrt τ) ^ 2 by ring, hsq]
    ring
  have hlin : σ * v₀ * Real.sqrt τ - m * B ≠ 0 := by
    have hpos : 0 < (σ * v₀ * Real.sqrt τ - m * B) / (σ * v₀ * Real.sqrt τ) := by
      rw [show (σ * v₀ * Real.sqrt τ - m * B) / (σ * v₀ * Real.sqrt τ) =
          1 - m * B / (σ * v₀ * Real.sqrt τ) by field_simp [hσ, hv₀.ne', hsqrt_ne] ]
      convert hdom using 1; dsimp only [B]; ring
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  rw [hexpY0, hθ0]
  field_simp [hσ, hm, hv₀.ne', hsqrt_ne, hlin, hτ.ne']
  rw [hsq]; ring

/-- Formal disproof of Remark 3.2 (`main.tex:727-729`): under all standing and local hypotheses
of Theorem 3.1 and `(20)`, `w_m(0) = 0`, and no `θ` matching `(16)` along the fixed face `z = 0`
satisfies `(P_4)` (`IsProblemP4Core`, `IsProblemP4Solution`, or `IsProblemP4PrintedSolution`) for
any `c₀`, `c₁`, `rhsLog`, or `v`. -/
theorem remark_3_2_not_isProblemP4Solution
    {σ m L₀ v₀ w_m₀ γ : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hwm₀ : 0 ≤ w_m₀) (hv₀ : w_m₀ < v₀) (hγ : 0 < γ)
    (_htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ)
    {θ : ℝ → ℝ → ℝ}
    (hθ0 : ∀ τ, 0 < τ →
      θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) τ =
        parametricThetaFromW σ m (dirichletSimilarityW v₀ L₀ γ) 0 τ) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let s := dirichletSimilarityS γ
    let Y₀ := parametricY0FromW σ m w
    let Y₁ := parametricY1FromW σ m w s
    let L := specialLatentHeat L₀
    let w_m := specialMeltingTemp w_m₀
    w_m 0 = 0 ∧
      (∀ c₀ c₁ rhsLog, ¬ IsProblemP4Core c₀ c₁ σ m L w_m rhsLog θ Y₀ Y₁) ∧
      (∀ v : ℝ → ℝ,
        ¬ IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ∧
          ¬ IsProblemP4PrintedSolution σ m L v w_m θ Y₀ Y₁) := by
  dsimp only
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt hwm₀ hv₀
  have hwm0 : specialMeltingTemp w_m₀ 0 = 0 := by simp [specialMeltingTemp_apply]
  have hnotcore : ∀ c₀ c₁ rhsLog,
      ¬ IsProblemP4Core c₀ c₁ σ m (specialLatentHeat L₀) (specialMeltingTemp w_m₀) rhsLog θ
        (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ))
        (parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ)) := by
    intro c₀ c₁ rhsLog hcore
    rcases isProblemP4Core_iff.mp hcore with ⟨hord, hne, _, _, _, _, _, h13d, _⟩
    set B := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
    by_cases hden : 2 * v₀ ^ 2 - B ^ 2 = 0
    · have hzero : θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) 1) 1 = 0 := by
        rw [hθ0 1 one_pos, parametricThetaFromW_apply]
        obtain ⟨hw1, hwz1, hwzz1⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ one_pos
        rw [hw1, hwz1, hwzz1, Real.sqrt_one, div_one]
        have hden1 : v₀ * (2 * v₀ * 1) - (-L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ) ^ 2 =
            2 * v₀ ^ 2 - B ^ 2 := by
          dsimp only [B]; ring
        rw [hden1, hden, div_zero]
      exact hne _ 1 one_pos le_rfl (hord 1 one_pos).le hzero
    · have hint : IntervalIntegrable (fun τ ↦
          σ ^ 2 * (Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) - 1) ^ 2 /
            (4 * m ^ 2) -
          σ * Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) /
            (2 * θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) τ)) volume 0 1 :=
        (h13d 1 one_pos).1
      have herf := erf_pos hγ
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      have h_eq : ∀ τ, 0 < τ →
          σ ^ 2 * (Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) - 1) ^ 2 /
            (4 * m ^ 2) -
          σ * Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) /
            (2 * θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) τ) =
          (1 / 2) * τ⁻¹ := fun τ hτ ↦ by
        rw [hθ0 τ hτ]
        have hrt := Real.sqrt_pos.mpr hτ
        exact dirichlet_P4_integrand_eq_half_inv hσ.ne' hm.ne' hv₀_pos hτ (by positivity)
      have hint_half : IntervalIntegrable (fun τ : ℝ ↦ (1 / 2) * τ⁻¹) volume 0 1 :=
        hint.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun τ hτ ↦
            h_eq τ (by rw [uIoc_of_le zero_le_one] at hτ; exact hτ.1)))
      have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 1 := by
        simpa using hint_half.const_mul 2
      rcases intervalIntegrable_inv_iff.mp hint_inv with h0 | hmem
      · exact one_ne_zero h0.symm
      · exact hmem left_mem_uIcc
  refine ⟨hwm0, hnotcore, fun v ↦ ⟨fun hsol ↦ ?_, fun hpr ↦ ?_⟩⟩
  · exact hnotcore 0 0 _ (isProblemP4Solution_iff.mp hsol)
  · exact hnotcore 0 0 _ (isProblemP4PrintedSolution_iff.mp hpr)

/-- Unconditional non-vacuity witness inhabiting all hypotheses of
`remark_3_2_not_isProblemP4Solution` (`σ = 1`, `m = 1`, `L₀ = 1`, `v₀ = 4`, `w_m₀ = 3`). -/
theorem remark_3_2_hypotheses_inhabited :
    ∃ (σ m L₀ v₀ w_m₀ γ : ℝ) (θ : ℝ → ℝ → ℝ),
      0 < σ ∧ 0 < m ∧ 0 < L₀ ∧ 0 < w_m₀ ∧ w_m₀ < v₀ ∧ 0 < γ ∧
      dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ ∧
      IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
        (specialMeltingTemp w_m₀) (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ) ∧
      (∀ τ, 0 < τ →
        θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) τ =
          parametricThetaFromW σ m (dirichletSimilarityW v₀ L₀ γ) 0 τ) ∧
      specialMeltingTemp w_m₀ 0 = 0 ∧
      (∀ c₀ c₁ rhsLog,
        ¬ IsProblemP4Core c₀ c₁ σ m (specialLatentHeat L₀) (specialMeltingTemp w_m₀) rhsLog
          θ (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ))
          (parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ))) ∧
      (∀ v : ℝ → ℝ,
        ¬ IsProblemP4Solution σ m (specialLatentHeat L₀) v (specialMeltingTemp w_m₀) θ
            (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ))
            (parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ)) ∧
          ¬ IsProblemP4PrintedSolution σ m (specialLatentHeat L₀) v (specialMeltingTemp w_m₀) θ
            (parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ))
            (parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ) (dirichletSimilarityS γ))) := by
  obtain ⟨γ, ⟨hγ_pos, htrans⟩, _⟩ :=
    existsUnique_dirichlet_gamma (L₀ := 1) (v₀ := 4) (w_m₀ := 3) one_pos (by norm_num) (by norm_num)
  let θ : ℝ → ℝ → ℝ := fun _ τ ↦ parametricThetaFromW 1 1 (dirichletSimilarityW 4 1 γ) 0 τ
  have hθ0 : ∀ τ, 0 < τ →
      θ (parametricY0FromW 1 1 (dirichletSimilarityW 4 1 γ) τ) τ =
        parametricThetaFromW 1 1 (dirichletSimilarityW 4 1 γ) 0 τ := fun _ _ ↦ rfl
  obtain ⟨hwm0, hnotcore, hnotp4⟩ := remark_3_2_not_isProblemP4Solution
    (σ := 1) (m := 1) (L₀ := 1) (v₀ := 4) (w_m₀ := 3) (γ := γ)
    one_pos one_pos one_pos (by norm_num) (by norm_num) hγ_pos htrans hθ0
  exact ⟨1, 1, 1, 4, 3, γ, θ, one_pos, one_pos, one_pos, by norm_num, by norm_num, hγ_pos,
    htrans, theorem_3_1_dirichlet_similarity_solution hγ_pos htrans, hθ0, hwm0, hnotcore, hnotp4⟩

/-! #### Local `(13a)` and `(13c)` verification for `parametricThetaFromW` / `parametricYFromW` -/

private def simB (v₀ L₀ γ : ℝ) : ℝ := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
private def simW1 (v₀ L₀ γ z t : ℝ) : ℝ :=
  v₀ * Real.sqrt Real.pi * erf (similarityEta z t) + simB v₀ L₀ γ
private def simW2 (v₀ z t : ℝ) : ℝ := (v₀ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t))
private def simW3 (v₀ z t : ℝ) : ℝ :=
  -(v₀ * z / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t))
private def simW4 (v₀ z t : ℝ) : ℝ :=
  v₀ * (z ^ 2 / (4 * t ^ 2 * Real.sqrt t) - 1 / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t))
private def simD (v₀ L₀ γ z t : ℝ) : ℝ :=
  simW2 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t - (simW1 v₀ L₀ γ z t) ^ 2
private def simN (σ m L₀ v₀ γ z t : ℝ) : ℝ :=
  m * simW1 v₀ L₀ γ z t * dirichletSimilarityW v₀ L₀ γ z t -
    (σ / 2) * (dirichletSimilarityW v₀ L₀ γ z t) ^ 2
private def simDz (v₀ L₀ γ z t : ℝ) : ℝ :=
  simW3 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t - simW1 v₀ L₀ γ z t * simW2 v₀ z t
private def simDzz (v₀ z t : ℝ) (w : ℝ → ℝ → ℝ) : ℝ := simW4 v₀ z t * w z t - (simW2 v₀ z t) ^ 2
private def simDt (v₀ L₀ γ z t : ℝ) : ℝ :=
  simW4 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t + (simW2 v₀ z t) ^ 2 -
    2 * simW1 v₀ L₀ γ z t * simW3 v₀ z t
private def simNz (σ m L₀ v₀ γ z t : ℝ) : ℝ :=
  m * (simW2 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t + (simW1 v₀ L₀ γ z t) ^ 2) -
    σ * dirichletSimilarityW v₀ L₀ γ z t * simW1 v₀ L₀ γ z t
private def simNzz (σ m L₀ v₀ γ z t : ℝ) : ℝ :=
  m * (simW3 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t + 3 * simW1 v₀ L₀ γ z t * simW2 v₀ z t) -
    σ * (simW2 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t + (simW1 v₀ L₀ γ z t) ^ 2)
private def simNt (σ m L₀ v₀ γ z t : ℝ) : ℝ :=
  m * (simW3 v₀ z t * dirichletSimilarityW v₀ L₀ γ z t + simW1 v₀ L₀ γ z t * simW2 v₀ z t) -
    σ * dirichletSimilarityW v₀ L₀ γ z t * simW2 v₀ z t

private theorem simW1_eq (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    simW1 v₀ L₀ γ z t = partialSpace (dirichletSimilarityW v₀ L₀ γ) z t := by
  rw [dirichletSimilarityW_partialSpace v₀ L₀ γ z ht, simW1, simB, similarityEta_apply]; ring

private theorem simW2_eq (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    simW2 v₀ z t = partialSpace2 (dirichletSimilarityW v₀ L₀ γ) z t := by
  rw [dirichletSimilarityW_partialSpace2 v₀ L₀ γ z ht, simW2]

private theorem hasStrictFDerivAt_div_comp {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ}
    {p : ℝ × ℝ} (hf : HasStrictFDerivAt f f' p) (hg : HasStrictFDerivAt g g' p) (hp : g p ≠ 0) :
    HasStrictFDerivAt (fun q ↦ f q / g q) ((g p)⁻¹ • f' - (f p / g p ^ 2) • g') p := by
  convert hf.mul ((hasStrictDerivAt_inv hp).comp_hasStrictFDerivAt p hg) using 1
  · ext q; exact div_eq_mul_inv (f q) (g q)
  · apply ContinuousLinearMap.ext; intro v
    simp [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private theorem hasStrictFDerivAt_simEta {z t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun p : ℝ × ℝ ↦ similarityEta p.1 p.2) L (z, t) ∧
      L (1, 0) = 1 / (2 * Real.sqrt t) ∧ L (0, 1) = -z / (4 * t * Real.sqrt t) := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2s := ((Real.hasStrictDerivAt_sqrt ht.ne').const_mul 2).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hdiv := (hasStrictFDerivAt_div_comp (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    h2s (mul_ne_zero two_ne_zero hsqrt_ne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ (similarityEta_apply p.1 p.2).symm)
  refine ⟨_, hdiv, by simp [smul_eq_mul], ?_⟩
  simp [smul_eq_mul]; field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]; ring

private theorem hasStrictFDerivAt_simW (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (Function.uncurry (dirichletSimilarityW v₀ L₀ γ)) L (z, t) ∧
      L (1, 0) = simW1 v₀ L₀ γ z t ∧ L (0, 1) = simW2 v₀ z t := by
  let T := similarityFuncT v₀ (simB v₀ L₀ γ)
  obtain ⟨Lη, hη, hηz, hηt⟩ := hasStrictFDerivAt_simEta (z := z) ht
  have hT_d : HasStrictDerivAt T (v₀ * Real.sqrt Real.pi * erf (similarityEta z t) +
      simB v₀ L₀ γ) (similarityEta z t) := by
    convert hasStrictDerivAt_similarityFuncT v₀ (simB v₀ L₀ γ) (similarityEta z t) using 1
  have h2s := ((Real.hasStrictDerivAt_sqrt ht.ne').const_mul 2).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hev : (fun p : ℝ × ℝ ↦ 2 * Real.sqrt p.2 * T (similarityEta p.1 p.2)) =ᶠ[𝓝 (z, t)]
      Function.uncurry (dirichletSimilarityW v₀ L₀ γ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with p hp
    exact (dirichletSimilarityW_eq_similarityFuncT v₀ L₀ γ p.1 hp).symm
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨_, (h2s.mul (hT_d.comp_hasStrictFDerivAt (z, t) hη)).congr_of_eventuallyEq hev, ?_, ?_⟩
  · simp [add_apply, smul_apply, smul_eq_mul, hηz, simW1]; field_simp [hsqrt_ne]
  · simp [add_apply, smul_apply, smul_eq_mul, hηt, simW2, similarityEta_apply,
      similarityFuncT_apply, similarityBasisPhi_apply, neg_sq_similarityEta z ht]
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]; ring

private theorem hasStrictFDerivAt_simW1 (v₀ L₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (Function.uncurry (simW1 v₀ L₀ γ)) L (z, t) ∧
      L (1, 0) = simW2 v₀ z t ∧ L (0, 1) = simW3 v₀ z t := by
  obtain ⟨Lη, hη, hηz, hηt⟩ := hasStrictFDerivAt_simEta (z := z) ht
  have hmain := (((hasStrictDerivAt_erf (similarityEta z t)).comp_hasStrictFDerivAt (z, t)
    hη).const_mul (v₀ * Real.sqrt Real.pi)).add (hasStrictFDerivAt_const (simB v₀ L₀ γ) (z, t))
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨_, hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl), ?_, ?_⟩
  · simp [smul_apply, smul_eq_mul, hηz, simW2, similarityEta_apply, neg_sq_similarityEta z ht]
    field_simp [hpi, hrt]
  · simp [smul_apply, smul_eq_mul, hηt, simW3, similarityEta_apply, neg_sq_similarityEta z ht]
    field_simp [hpi, hrt]; ring

private theorem hasStrictFDerivAt_simW2 (v₀ z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (Function.uncurry (simW2 v₀)) L (z, t) ∧
      L (1, 0) = simW3 v₀ z t ∧ L (0, 1) = simW4 v₀ z t := by
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hcoeff := hasStrictFDerivAt_div_comp (hasStrictFDerivAt_const v₀ (z, t))
    ((Real.hasStrictDerivAt_sqrt ht.ne').comp_hasStrictFDerivAt (z, t)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))) hrt
  have hnum : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2)
      ((-(2 * z)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, t) := by
    convert ((hasStrictDerivAt_pow 2 z).comp_hasStrictFDerivAt (z, t)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).neg using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro v; simp [smul_apply, smul_eq_mul]
  have hexp := (Real.hasStrictDerivAt_exp (-z ^ 2 / (4 * t))).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_div_comp hnum
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 4) (by linarith))
  refine ⟨_, hcoeff.mul hexp, ?_, ?_⟩
  · simp [sub_apply, add_apply, smul_apply, smul_eq_mul, simW3]; field_simp [hrt, ht.ne']; ring
  · simp [sub_apply, add_apply, smul_apply, smul_eq_mul, simW4]
    field_simp [hrt, ht.ne']; rw [Real.sq_sqrt ht.le]; ring

private theorem hasDerivAt_simW3_space (v₀ z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ simW3 v₀ ξ t) (simW4 v₀ z t) z := by
  have h1 : HasDerivAt (fun ξ ↦ -(v₀ * ξ / (2 * t * Real.sqrt t)))
      (-(v₀ / (2 * t * Real.sqrt t))) z := by
    convert (((hasDerivAt_id' z).const_mul v₀).div_const (2 * t * Real.sqrt t)).neg using 1; ring
  have harg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * t)) (-2 * z / (4 * t)) z := by
    convert ((hasDerivAt_pow 2 z).neg).div_const (4 * t) using 1; ring
  convert h1.mul harg.exp using 1
  · ext ξ; simp only [Pi.mul_apply, simW3]
  · dsimp only [simW4]; field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; ring

private theorem hasStrictFDerivAt_parametricY_of_simW
    {σ m L₀ v₀ γ z t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (ht : 0 < t)
    (hw_ne : dirichletSimilarityW v₀ L₀ γ z t ≠ 0)
    (hdom : 0 < 1 - 2 * m * simW1 v₀ L₀ γ z t / (σ * dirichletSimilarityW v₀ L₀ γ z t)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (Function.uncurry (parametricYFromW σ m (dirichletSimilarityW v₀ L₀ γ)))
        L (z, t) ∧
      L (1, 0) = simD v₀ L₀ γ z t / simN σ m L₀ v₀ γ z t ∧
      L (0, 1) = simDz v₀ L₀ γ z t / simN σ m L₀ v₀ γ z t := by
  let w := dirichletSimilarityW v₀ L₀ γ
  obtain ⟨Lw, hw_fd, hw_z, hw_t⟩ := hasStrictFDerivAt_simW v₀ L₀ γ z ht
  obtain ⟨Lw1, hw1_fd, hw1_z, hw1_t⟩ := hasStrictFDerivAt_simW1 v₀ L₀ γ z ht
  have hw1_fd' : HasStrictFDerivAt (Function.uncurry (partialSpace w)) Lw1 (z, t) :=
    hw1_fd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{p | 0 < p.2},
      (isOpen_lt continuous_const continuous_snd).mem_nhds ht,
      fun p hp ↦ simW1_eq v₀ L₀ γ p.1 hp⟩)
  have harg := (hasStrictFDerivAt_const (1 : ℝ) (z, t)).sub (hasStrictFDerivAt_div_comp
    (hw1_fd'.const_mul (2 * m)) (hw_fd.const_mul σ) (mul_ne_zero hσ hw_ne))
  have hdom' : 1 - 2 * m * partialSpace w z t / (σ * w z t) =
      -2 * simN σ m L₀ v₀ γ z t / (σ * (w z t) ^ 2) := by
    rw [← simW1_eq v₀ L₀ γ z ht]; dsimp only [simN, w]; field_simp [hσ, hw_ne]; ring
  have hN_ne : simN σ m L₀ v₀ γ z t ≠ 0 := by
    rw [show simN σ m L₀ v₀ γ z t = -(σ / 2) * (w z t) ^ 2 *
        (1 - 2 * m * simW1 v₀ L₀ γ z t / (σ * w z t)) by
      dsimp only [simN, w]; field_simp [hσ, hw_ne]; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hσ two_ne_zero))
      (pow_ne_zero 2 hw_ne)) hdom.ne'
  have hlog_pos : 0 < ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun q ↦
      2 * m * Function.uncurry (partialSpace w) q / (σ * Function.uncurry w q)) (z, t) := by
    change 0 < 1 - 2 * m * partialSpace w z t / (σ * w z t); rwa [← simW1_eq v₀ L₀ γ z ht]
  have hY_eq : Function.uncurry (parametricYFromW σ m w) = fun p ↦ (1 / m) * (Real.log ∘
      ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun q ↦
        2 * m * Function.uncurry (partialSpace w) q / (σ * Function.uncurry w q))) p := by
    ext ⟨ξ, τ⟩; exact parametricYFromW_apply σ m w ξ τ
  refine ⟨_, by
      rw [hY_eq]
      exact ((Real.hasStrictDerivAt_log_of_pos hlog_pos).comp_hasStrictFDerivAt
        (z, t) harg).const_mul (1 / m), ?_, ?_⟩
  · simp only [one_div, Pi.sub_apply, Function.uncurry_apply_pair, hdom', neg_mul, inv_div,
      mul_inv_rev, zero_sub, neg_sub, smul_apply, sub_apply, hw_z, smul_eq_mul, hw1_z]
    dsimp only [simD, simN, w]; rw [simW1_eq v₀ L₀ γ z ht]
    field_simp [hσ, hm, hw_ne, hN_ne]; ring
  · simp only [one_div, Pi.sub_apply, Function.uncurry_apply_pair, hdom', neg_mul, inv_div,
      mul_inv_rev, zero_sub, neg_sub, smul_apply, sub_apply, hw_t, smul_eq_mul, hw1_t]
    dsimp only [simDz, simN, w]; rw [simW1_eq v₀ L₀ γ z ht]
    field_simp [hσ, hm, hw_ne, hN_ne]; ring

private def triEquiv (a b : ℝ) (ha : a ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let fwd := (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bwd := ((1 / a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-b / a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun ⟨_, _⟩ ↦ by ext <;> simp [fwd, bwd, smul_eq_mul]; field_simp [ha]; ring)
    (fun ⟨_, _⟩ ↦ by ext <;> simp [fwd, bwd, smul_eq_mul]; field_simp [ha]; ring)

private theorem triEquiv_eq {L : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ} (ha : a ≠ 0)
    (h1 : L (1, 0) = a) (h2 : L (0, 1) = b) :
    (triEquiv a b ha : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  apply ContinuousLinearMap.ext; rintro ⟨dz, dt⟩
  have hLeval : L (dz, dt) = a * dz + b * dt := by
    rw [show (dz, dt) = dz • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      L.map_add, L.map_smul, L.map_smul, h1, h2, smul_eq_mul, smul_eq_mul]; ring
  ext <;> simp [triEquiv, hLeval, smul_eq_mul]

private theorem hasDerivAt_space_of_fderiv {f : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {z t : ℝ}
    (hf : HasStrictFDerivAt (Function.uncurry f) L (z, t)) :
    HasDerivAt (fun ξ ↦ f ξ t) (L (1, 0)) z := by
  simpa [Function.comp_def, Function.uncurry] using
    hf.hasFDerivAt.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))

private theorem hasStrictFDerivAt_simDN (σ m L₀ v₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ (LD LN : ℝ × ℝ →L[ℝ] ℝ),
      HasStrictFDerivAt (Function.uncurry (simD v₀ L₀ γ)) LD (z, t) ∧
      LD (1, 0) = simDz v₀ L₀ γ z t ∧ LD (0, 1) = simDt v₀ L₀ γ z t ∧
      HasStrictFDerivAt (Function.uncurry (simN σ m L₀ v₀ γ)) LN (z, t) ∧
      LN (1, 0) = simNz σ m L₀ v₀ γ z t ∧ LN (0, 1) = simNt σ m L₀ v₀ γ z t := by
  obtain ⟨Lw, hw_fd, hw_z, hw_t⟩ := hasStrictFDerivAt_simW v₀ L₀ γ z ht
  obtain ⟨Lw1, hw1_fd, hw1_z, hw1_t⟩ := hasStrictFDerivAt_simW1 v₀ L₀ γ z ht
  obtain ⟨Lw2, hw2_fd, hw2_z, hw2_t⟩ := hasStrictFDerivAt_simW2 v₀ z ht
  refine ⟨_, _,
    ((hw2_fd.mul hw_fd).sub ((hasStrictDerivAt_pow 2 (simW1 v₀ L₀ γ z t)).comp_hasStrictFDerivAt
    (z, t) hw1_fd)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl),
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_z, hw1_z, hw2_z, simDz]; ring,
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_t, hw1_t, hw2_t, simDt]; ring,
    (((hw1_fd.const_mul m).mul hw_fd).sub (((hasStrictDerivAt_pow 2
      (dirichletSimilarityW v₀ L₀ γ z t)).comp_hasStrictFDerivAt (z, t) hw_fd).const_mul (σ / 2))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry, simN]),
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_z, hw1_z, simNz]; ring,
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_t, hw1_t, simNt]; ring⟩

private theorem hasDerivAt_simDN_space (σ m L₀ v₀ γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ simD v₀ L₀ γ ξ t) (simDz v₀ L₀ γ z t) z ∧
      HasDerivAt (fun ξ ↦ simDz v₀ L₀ γ ξ t) (simDzz v₀ z t (dirichletSimilarityW v₀ L₀ γ)) z ∧
      HasDerivAt (fun ξ ↦ simN σ m L₀ v₀ γ ξ t) (simNz σ m L₀ v₀ γ z t) z ∧
      HasDerivAt (fun ξ ↦ simNz σ m L₀ v₀ γ ξ t) (simNzz σ m L₀ v₀ γ z t) z := by
  obtain ⟨_, _, hD_fd, hDz1, _, hN_fd, hNz1, _⟩ := hasStrictFDerivAt_simDN σ m L₀ v₀ γ z ht
  obtain ⟨_, hw_fd, hw_z, _⟩ := hasStrictFDerivAt_simW v₀ L₀ γ z ht
  obtain ⟨_, hw1_fd, hw1_z, _⟩ := hasStrictFDerivAt_simW1 v₀ L₀ γ z ht
  obtain ⟨_, hw2_fd, hw2_z, _⟩ := hasStrictFDerivAt_simW2 v₀ z ht
  have hw_d := (hasDerivAt_space_of_fderiv hw_fd).congr_deriv hw_z
  have hw1_d := (hasDerivAt_space_of_fderiv hw1_fd).congr_deriv hw1_z
  have hw2_d := (hasDerivAt_space_of_fderiv hw2_fd).congr_deriv hw2_z
  refine ⟨(hasDerivAt_space_of_fderiv hD_fd).congr_deriv hDz1, ?_,
    (hasDerivAt_space_of_fderiv hN_fd).congr_deriv hNz1, ?_⟩
  · convert ((hasDerivAt_simW3_space v₀ z ht).mul hw_d).sub (hw1_d.mul hw2_d) using 1
    · ext ξ; simp only [Pi.sub_apply, Pi.mul_apply, simDz]
    · dsimp only [simDzz]; ring
  · convert (((hw2_d.mul hw_d).add (hw1_d.pow 2)).const_mul m).sub
      ((hw_d.mul hw1_d).const_mul σ) using 1
    · ext ξ; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, simNz]; ring
    · dsimp only [simNzz]; ring

private theorem pde13a_algebra {σ m w w1 w2 w3 w4 : ℝ} (hσ : σ ≠ 0) (hw : w ≠ 0)
    (hD : w2 * w - w1 ^ 2 ≠ 0) (hN : m * w1 * w - (σ / 2) * w ^ 2 ≠ 0) :
    let D := w2 * w - w1 ^ 2; let N := m * w1 * w - (σ / 2) * w ^ 2
    let Dz := w3 * w - w1 * w2; let Dzz := w4 * w - w2 ^ 2
    let Dt := w4 * w + w2 ^ 2 - 2 * w1 * w3; let Nz := m * (w2 * w + w1 ^ 2) - σ * w * w1
    let Nzz := m * (w3 * w + 3 * w1 * w2) - σ * (w2 * w + w1 ^ 2)
    let Nt := m * (w3 * w + w1 * w2) - σ * w * w2
    ((Nz * (-Dz / D) + Nt) * D - N * (Dz * (-Dz / D) + Dt)) / D ^ 2 =
      -(((Dzz * D - Dz ^ 2) / D ^ 2 - (Nzz * N - Nz ^ 2) / N ^ 2) * (N / D)) -
        m * (Dz / D - Nz / N) + σ * (-2 * N / (σ * w ^ 2)) := by
  intro D N Dz Dzz Dt Nz Nzz Nt
  have hD' : D ≠ 0 := hD; have hN' : N ≠ 0 := hN
  field_simp [hσ, hw, hD', hN']; dsimp only [D, N, Dz, Dzz, Dt, Nz, Nzz, Nt]; ring

private theorem isOpen_sim_pde_domain (σ m L₀ v₀ γ : ℝ) (hσ : σ ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ dirichletSimilarityW v₀ L₀ γ p.1 p.2 ≠ 0 ∧
      0 < 1 - 2 * m * simW1 v₀ L₀ γ p.1 p.2 / (σ * dirichletSimilarityW v₀ L₀ γ p.1 p.2) ∧
      simD v₀ L₀ γ p.1 p.2 ≠ 0} := by
  let w := dirichletSimilarityW v₀ L₀ γ; let S := {p : ℝ × ℝ | (0 : ℝ) < p.2}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hw_c : ContinuousOn (Function.uncurry w) S := hS.continuousOn_iff.mpr fun ⟨z, t⟩ ht ↦
    (hasStrictFDerivAt_simW v₀ L₀ γ z ht).choose_spec.1.continuousAt
  have hw1_c : ContinuousOn (Function.uncurry (simW1 v₀ L₀ γ)) S := hS.continuousOn_iff.mpr
    fun ⟨z, t⟩ ht ↦ (hasStrictFDerivAt_simW1 v₀ L₀ γ z ht).choose_spec.1.continuousAt
  have hw2_c : ContinuousOn (Function.uncurry (simW2 v₀)) S := hS.continuousOn_iff.mpr
    fun ⟨z, t⟩ ht ↦ (hasStrictFDerivAt_simW2 v₀ z ht).choose_spec.1.continuousAt
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 - 2 * m * simW1 v₀ L₀ γ p.1 p.2 / (σ * w p.1 p.2)
  have hf_c : ContinuousOn f (S ∩ (Function.uncurry w) ⁻¹' {x | x ≠ 0}) :=
    (continuousOn_const (c := (1 : ℝ))).sub (((hw1_c.mono inter_subset_left).const_mul (2 * m)).div
      ((hw_c.mono inter_subset_left).const_mul σ) fun _ hp ↦ mul_ne_zero hσ hp.2)
  have hD_c : ContinuousOn (Function.uncurry (simD v₀ L₀ γ))
      ((S ∩ (Function.uncurry w) ⁻¹' {x | x ≠ 0}) ∩ f ⁻¹' Ioi 0) :=
    ((hw2_c.mono (inter_subset_left.trans inter_subset_left)).mul
      (hw_c.mono (inter_subset_left.trans inter_subset_left))).sub
      ((hw1_c.mono (inter_subset_left.trans inter_subset_left)).pow 2)
  rw [show {p : ℝ × ℝ | 0 < p.2 ∧ w p.1 p.2 ≠ 0 ∧ 0 < f p ∧ simD v₀ L₀ γ p.1 p.2 ≠ 0} =
      ((S ∩ (Function.uncurry w) ⁻¹' {x | x ≠ 0}) ∩ f ⁻¹' Ioi 0) ∩
        (Function.uncurry (simD v₀ L₀ γ)) ⁻¹' {x | x ≠ 0} by
    ext p; simp only [S, f, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi,
      Function.uncurry]; tauto]
  exact hD_c.isOpen_inter_preimage
    (hf_c.isOpen_inter_preimage (hw_c.isOpen_inter_preimage hS isOpen_ne) isOpen_Ioi) isOpen_ne

/-- Local verification of PDE `(13a)` (`main.tex:427`) for
`(parametricThetaFromW, parametricYFromW)` of `dirichletSimilarityW`. -/
theorem remark_3_2_parametric_P4_pde_local
    {σ m L₀ v₀ γ z₀ t₀ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (ht₀ : 0 < t₀)
    (hw₀ : dirichletSimilarityW v₀ L₀ γ z₀ t₀ ≠ 0)
    (hdom₀ : 0 < 1 - 2 * m * partialSpace (dirichletSimilarityW v₀ L₀ γ) z₀ t₀ /
      (σ * dirichletSimilarityW v₀ L₀ γ z₀ t₀))
    (hden₀ : partialSpace2 (dirichletSimilarityW v₀ L₀ γ) z₀ t₀ *
        dirichletSimilarityW v₀ L₀ γ z₀ t₀ -
      (partialSpace (dirichletSimilarityW v₀ L₀ γ) z₀ t₀) ^ 2 ≠ 0) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let y₀ := parametricYFromW σ m w z₀ t₀
    ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
      IsOpen V ∧ (y₀, t₀) ∈ V ∧ ψ y₀ t₀ = z₀ ∧
      (∀ q ∈ V, parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 ∧
        θ q.1 q.2 = parametricThetaFromW σ m w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
      (∀ y t, (y, t) ∈ V →
        partialTime θ y t =
          -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y t -
            m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y t + σ * Real.exp (m * y)) := by
  let w := dirichletSimilarityW v₀ L₀ γ; let y := parametricYFromW σ m w; let y₀ := y z₀ t₀
  let D := simD v₀ L₀ γ; let N := simN σ m L₀ v₀ γ
  let Dz := simDz v₀ L₀ γ; let Nz := simNz σ m L₀ v₀ γ
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ w p.1 p.2 ≠ 0 ∧
    0 < 1 - 2 * m * simW1 v₀ L₀ γ p.1 p.2 / (σ * w p.1 p.2) ∧ D p.1 p.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_sim_pde_domain σ m L₀ v₀ γ hσ
  have hp₀_U : (z₀, t₀) ∈ U := ⟨ht₀, hw₀, by rwa [simW1_eq v₀ L₀ γ z₀ ht₀],
    by dsimp only [D, simD]; rwa [simW1_eq v₀ L₀ γ z₀ ht₀, simW2_eq v₀ L₀ γ z₀ ht₀]⟩
  obtain ⟨Ly₀, hy₀_fd, hy₀_z, hy₀_t⟩ :=
    hasStrictFDerivAt_parametricY_of_simW hσ hm ht₀ hw₀ (by rwa [simW1_eq v₀ L₀ γ z₀ ht₀])
  have h_U_props : ∀ z t, (z, t) ∈ U →
      N z t ≠ 0 ∧ parametricThetaFromW σ m w z t = N z t / D z t ∧
      parametricThetaFromW σ m w z t ≠ 0 ∧
        Real.exp (m * y z t) = -2 * N z t / (σ * (w z t) ^ 2) := by
    rintro z t ⟨ht, hwn, hdm, hDn⟩
    have hwn' : dirichletSimilarityW v₀ L₀ γ z t ≠ 0 := hwn
    have hN_ne : N z t ≠ 0 := by
      rw [show N z t = -(σ / 2) * (w z t) ^ 2 * (1 - 2 * m * simW1 v₀ L₀ γ z t / (σ * w z t)) by
        dsimp only [N, simN, w]; field_simp [hσ, hwn']; ring]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hσ two_ne_zero))
        (pow_ne_zero 2 hwn')) hdm.ne'
    have hθ_eq : parametricThetaFromW σ m w z t = N z t / D z t := by
      rw [parametricThetaFromW_apply]; dsimp only [N, D, simN, simD, w]
      rw [simW1_eq v₀ L₀ γ z ht, simW2_eq v₀ L₀ γ z ht]
    refine ⟨hN_ne, hθ_eq, by rw [hθ_eq]; exact div_ne_zero hN_ne hDn, ?_⟩
    rw [show y z t = parametricYFromW σ m w z t from rfl, parametricYFromW_apply, ← mul_assoc,
      mul_one_div_cancel hm, one_mul, show w = dirichletSimilarityW v₀ L₀ γ from rfl,
      ← simW1_eq v₀ L₀ γ z ht, Real.exp_log hdm]
    dsimp only [N, simN, w]; field_simp [hσ, hwn']; ring
  have hy₀_z_ne : D z₀ t₀ / N z₀ t₀ ≠ 0 := div_ne_zero hp₀_U.2.2.2 (h_U_props z₀ t₀ hp₀_U).1
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (y p.1 p.2, p.2)
  let E₀ := triEquiv (D z₀ t₀ / N z₀ t₀) (Dz z₀ t₀ / N z₀ t₀) hy₀_z_ne
  have hF_fd : HasStrictFDerivAt F (E₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀, t₀) := by
    rw [triEquiv_eq hy₀_z_ne hy₀_z hy₀_t]
    exact hy₀_fd.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₀, t₀)))
  let e := hF_fd.toOpenPartialHomeomorph F
  have hF_coe : (e : ℝ × ℝ → ℝ × ℝ) = F := hF_fd.toOpenPartialHomeomorph_coe
  let ψ : ℝ → ℝ → ℝ := fun η τ ↦ (e.symm (η, τ)).1
  let θ : ℝ → ℝ → ℝ := fun η τ ↦ parametricThetaFromW σ m w (ψ η τ) τ
  let V : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' U
  have he_snd : ∀ q ∈ e.target, e.symm q = (ψ q.1 q.2, q.2) := fun q hq ↦ by
    have hr := e.right_inv hq; rw [hF_coe] at hr
    exact Prod.ext rfl (by simpa [F] using congrArg Prod.snd hr)
  have hleft : e.symm (F (z₀, t₀)) = (z₀, t₀) := by
    rw [← hF_coe, e.left_inv hF_fd.mem_toOpenPartialHomeomorph_source]
  refine ⟨V, ψ, θ, e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open,
    ⟨by simpa [e, F, y₀, y] using hF_fd.image_mem_toOpenPartialHomeomorph_target,
      by change e.symm (F (z₀, t₀)) ∈ U; rw [hleft]; exact hp₀_U⟩,
    by change (e.symm (F (z₀, t₀))).1 = z₀; rw [hleft], fun q hq ↦ ?_, fun y' t' hV' ↦ ?_⟩
  · have hr := e.right_inv hq.1; rw [hF_coe, he_snd q hq.1] at hr
    exact ⟨congrArg Prod.fst hr, rfl, (h_U_props _ _ (by rw [← he_snd q hq.1]; exact hq.2)).2.2.1⟩
  · have h_inv_derivs : ∀ η τ, (η, τ) ∈ V →
        HasDerivAt (fun ξ ↦ ψ ξ τ) (N (ψ η τ) τ / D (ψ η τ) τ) η ∧
        HasDerivAt (fun τ' ↦ ψ η τ') (-Dz (ψ η τ) τ / D (ψ η τ) τ) τ := fun η τ hmem ↦ by
      set z := ψ η τ
      have hz_U : (z, τ) ∈ U := by rw [← he_snd (η, τ) hmem.1]; exact hmem.2
      have hN_ne : simN σ m L₀ v₀ γ z τ ≠ 0 := (h_U_props z τ hz_U).1
      have hD_ne : simD v₀ L₀ γ z τ ≠ 0 := hz_U.2.2.2
      obtain ⟨L, hy_fd, hy_z, hy_t⟩ :=
        hasStrictFDerivAt_parametricY_of_simW hσ hm hz_U.1 hz_U.2.1 hz_U.2.2.1
      have hr := e.right_inv hmem.1; rw [hF_coe, he_snd (η, τ) hmem.1] at hr
      have hy_at : parametricYFromW σ m (dirichletSimilarityW v₀ L₀ γ) z τ = η :=
        congrArg Prod.fst hr
      have hψ_c : ContinuousAt (Function.uncurry ψ) (η, τ) := continuousAt_fst.comp
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hmem.1))
      have hev_inv : ∀ᶠ q : ℝ × ℝ in 𝓝 (η, τ),
          parametricYFromW σ m (dirichletSimilarityW v₀ L₀ γ) (ψ q.1 q.2) q.2 = q.1 := by
        filter_upwards [e.open_target.mem_nhds hmem.1] with q hq
        have hrq := e.right_inv hq; rw [hF_coe, he_snd q hq] at hrq; exact congrArg Prod.fst hrq
      rw [← hy_at] at hψ_c hev_inv
      have hz_ne : D z τ / N z τ ≠ 0 := div_ne_zero hD_ne hN_ne
      have hd_x := hasDerivAt_triangular_inv_space hy_fd hy_z hy_t hz_ne (by rw [hy_at])
        hψ_c hev_inv
      have hd_t := hasDerivAt_triangular_inv_time hy_fd hy_z hy_t hz_ne (by rw [hy_at])
        hψ_c hev_inv
      rw [hy_at] at hd_x hd_t; refine ⟨?_, ?_⟩
      · convert hd_x using 1; dsimp only [D, N]; field_simp [hN_ne, hD_ne]
      · convert hd_t using 1; dsimp only [D, N, Dz]; field_simp [hN_ne, hD_ne]
    have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
    have h_inv_y_eq : ∀ η, (η, t') ∈ V →
        partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t' =
          Dz (ψ η t') t' / D (ψ η t') t' - Nz (ψ η t') t' / N (ψ η t') t' := fun η hηV ↦ by
      set z := ψ η t'
      have hz_U : (z, t') ∈ U := by rw [← he_snd (η, t') hηV.1]; exact hηV.2
      have ht' : 0 < t' := hz_U.1
      obtain ⟨hD_d, _, hN_d, _⟩ := hasDerivAt_simDN_space σ m L₀ v₀ γ z ht'
      have hN_ne := (h_U_props z t' hz_U).1; have hD_ne : D z t' ≠ 0 := hz_U.2.2.2
      have hU_z : (fun ξ ↦ D ξ t' / N ξ t') =ᶠ[𝓝 z]
          fun ξ ↦ (parametricThetaFromW σ m w ξ t')⁻¹ := by
        filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hz_U]
          with ξ hξ; rw [(h_U_props ξ t' hξ).2.1, inv_div]
      have hcomp := (((hD_d.fun_div hN_d hN_ne).congr_of_eventuallyEq hU_z.symm).comp η
        (h_inv_derivs η t' hηV).1).deriv
      change deriv (fun ξ ↦ (parametricThetaFromW σ m w (ψ ξ t') t')⁻¹) η = _ at hcomp
      rw [partialSpace_apply]
      change deriv (fun ξ ↦ (parametricThetaFromW σ m w (ψ ξ t') t')⁻¹) η = _
      rw [hcomp]; dsimp only [D, N, Dz, Nz, z] at hN_ne hD_ne ⊢; field_simp [hN_ne, hD_ne]
    set z := ψ y' t'
    have hz_U : (z, t') ∈ U := by rw [← he_snd (y', t') hV'.1]; exact hV'.2
    have ht' : 0 < t' := hz_U.1
    obtain ⟨hN_ne, _, _, hexp_eq⟩ := h_U_props z t' hz_U
    have hD_ne : D z t' ≠ 0 := hz_U.2.2.2; have hD_ne' : simD v₀ L₀ γ z t' ≠ 0 := hD_ne
    obtain ⟨hψ_dx, hψ_dt⟩ := h_inv_derivs y' t' hV'
    obtain ⟨LD, LN, hD_fd, hDz_1, hDt_1, hN_fd, hNz_1, hNt_1⟩ :=
      hasStrictFDerivAt_simDN σ m L₀ v₀ γ z ht'
    have hθ_t_deriv : HasDerivAt (fun τ ↦ θ y' τ)
        (((Nz z t' * (-Dz z t' / D z t') + simNt σ m L₀ v₀ γ z t') * D z t' -
          N z t' * (Dz z t' * (-Dz z t' / D z t') + simDt v₀ L₀ γ z t')) / (D z t') ^ 2) t' := by
      have hev_θ : (fun τ ↦ θ y' τ) =ᶠ[𝓝 t'] fun τ ↦ N (ψ y' τ) τ / D (ψ y' τ) τ := by
        filter_upwards [(hV_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hV']
          with τ hτ; exact (h_U_props (ψ y' τ) τ (by rw [← he_snd (y', τ) hτ.1]; exact hτ.2)).2.1
      have hcomp := (hasStrictFDerivAt_div_comp hN_fd hD_fd hD_ne').hasFDerivAt.comp_hasDerivAt
        (f := fun τ ↦ (ψ y' τ, τ)) t' (HasDerivAt.prodMk hψ_dt (hasDerivAt_id' t'))
      refine (hcomp.congr_of_eventuallyEq hev_θ).congr_deriv ?_
      have h_vec : (-Dz (ψ y' t') t' / D (ψ y' t') t', (1 : ℝ)) =
          (-Dz z t' / D z t') • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        change (-Dz z t' / D z t', (1 : ℝ)) = _; ext <;> simp
      rw [h_vec]; simp only [sub_apply, smul_apply, smul_eq_mul, Function.uncurry, map_add,
        map_smul, hNz_1, hNt_1, hDz_1, hDt_1]
      dsimp only [D, N, Dz, Nz]; field_simp [hD_ne']; ring
    have h_inv_yy_deriv : HasDerivAt (fun η ↦ partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t')
        (((simDzz v₀ z t' w * D z t' - (Dz z t') ^ 2) / (D z t') ^ 2 -
          (simNzz σ m L₀ v₀ γ z t' * N z t' - (Nz z t') ^ 2) / (N z t') ^ 2) *
          (N z t' / D z t')) y' := by
      obtain ⟨hD_d, hDz_d, hN_d, hNz_d⟩ := hasDerivAt_simDN_space σ m L₀ v₀ γ z ht'
      have hq_z : HasDerivAt (fun ξ ↦ Dz ξ t' / D ξ t' - Nz ξ t' / N ξ t')
          ((simDzz v₀ z t' w * D z t' - (Dz z t') ^ 2) / (D z t') ^ 2 -
            (simNzz σ m L₀ v₀ γ z t' * N z t' - (Nz z t') ^ 2) / (N z t') ^ 2) z := by
        convert (hDz_d.fun_div hD_d hD_ne).sub (hNz_d.fun_div hN_d hN_ne) using 1; ring
      have hev_space : (fun η ↦ partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t') =ᶠ[𝓝 y']
          (fun ξ ↦ Dz ξ t' / D ξ t' - Nz ξ t' / N ξ t') ∘ fun ξ ↦ ψ ξ t' :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,
          (hV_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hV',
          fun η hηV ↦ h_inv_y_eq η hηV⟩
      exact (hq_z.comp y' hψ_dx).congr_of_eventuallyEq hev_space
    have hr := e.right_inv hV'.1; rw [hF_coe, he_snd (y', t') hV'.1] at hr
    have hy_eq : y' = y z t' := (congrArg Prod.fst hr).symm
    rw [partialTime_apply, hθ_t_deriv.deriv, partialSpace2_apply,
      show deriv (fun η ↦ (θ η t')⁻¹) = fun η ↦ partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t' from
        funext fun η ↦ (partialSpace_apply (fun ξ τ ↦ (θ ξ τ)⁻¹) η t').symm,
      h_inv_yy_deriv.deriv, h_inv_y_eq y' hV', show ψ y' t' = z from rfl, hy_eq, hexp_eq]
    dsimp only [D, N, Dz, Nz]
    exact pde13a_algebra (w := w z t') (w1 := simW1 v₀ L₀ γ z t') (w2 := simW2 v₀ z t')
      (w3 := simW3 v₀ z t') (w4 := simW4 v₀ z t') hσ hz_U.2.1 hD_ne hN_ne

/-- Boundary condition `(13c)` (`\label{P4-3}`, `main.tex:429`) at `Y₁(t)`. -/
theorem remark_3_2_parametric_P4_bc1
    {σ m L₀ v₀ w_m₀ γ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (hL₀ : L₀ ≠ 0)
    (hwm₀ : 0 < w_m₀) (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ)
    (hdom : 0 < 1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let s := dirichletSimilarityS γ
    let Y₁ := parametricY1FromW σ m w s
    let L := specialLatentHeat L₀
    let w_m := specialMeltingTemp w_m₀
    parametricThetaFromW σ m w (s t) t = Real.exp (m * Y₁ t) *
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹ := by
  dsimp only
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hexpY1 : Real.exp (m * parametricY1FromW σ m (dirichletSimilarityW v₀ L₀ γ)
      (dirichletSimilarityS γ) t) = 1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t) := by
    rw [parametricY1_val hσ hm hwm₀ ht htrans, ← mul_assoc, mul_one_div_cancel hm, one_mul,
      Real.exp_log hdom]
  have hdwm : deriv (specialMeltingTemp w_m₀) t = w_m₀ / Real.sqrt t := by
    rw [specialMeltingTemp_def, ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * w_m₀)).deriv]
    field_simp [hsqrt_ne]
  obtain ⟨hws, hwzs, hwzzs⟩ := dirichletSimilarityW_boundary_vals ht htrans
  rw [parametricThetaFromW_apply, hws, hwzs, hwzzs, hexpY1, hdwm, specialMeltingTemp_apply,
    specialLatentHeat_apply]
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  set Dγ := 2 * w_m₀ ^ 2 + 2 * L₀ * w_m₀ * γ ^ 2 - L₀ ^ 2 * γ ^ 2
  have h_lhs : (m * (-L₀ * γ) * (2 * w_m₀ * Real.sqrt t) -
      σ / 2 * (2 * w_m₀ * Real.sqrt t) ^ 2) /
      ((L₀ * γ ^ 2 + w_m₀) / Real.sqrt t * (2 * w_m₀ * Real.sqrt t) - (-L₀ * γ) ^ 2) =
      (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) * (-(2 * σ * w_m₀ ^ 2 * t) / Dγ) := by
    by_cases hD : Dγ = 0
    · rw [show (L₀ * γ ^ 2 + w_m₀) / Real.sqrt t * (2 * w_m₀ * Real.sqrt t) - (-L₀ * γ) ^ 2 = Dγ
        by dsimp only [Dγ]; field_simp [hsqrt_ne]; ring, hD, div_zero, div_zero, mul_zero]
    · dsimp only [Dγ] at hD ⊢; field_simp [hσ, hwm₀.ne', hsqrt_ne, hD]; rw [hsq]; ring
  have h_rhs_inv : (-(2 / σ) * (w_m₀ / Real.sqrt t / (2 * w_m₀ * Real.sqrt t)) +
      σ * (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t) - 1) ^ 2 / (2 * m ^ 2) *
        (1 - 2 * w_m₀ * Real.sqrt t / (L₀ * Real.sqrt t))) = -(Dγ / (2 * σ * w_m₀ ^ 2 * t)) := by
    field_simp [hσ, hm, hL₀, hwm₀.ne', hsqrt_ne]; rw [hsq]; dsimp only [Dγ]; ring
  rw [h_lhs, h_rhs_inv, inv_neg, inv_div, ← neg_div]

/-- Shifted integral identity for `(13d)` on `[t₀, t]` (`0 < t₀ ≤ t`) away from `t = 0`. -/
theorem remark_3_2_shifted_P4_integral
    {σ m L₀ v₀ γ t₀ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (hv₀ : 0 < v₀)
    (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
    (hden0 : partialSpace2 (dirichletSimilarityW v₀ L₀ γ) 0 1 *
        dirichletSimilarityW v₀ L₀ γ 0 1 -
      (partialSpace (dirichletSimilarityW v₀ L₀ γ) 0 1) ^ 2 ≠ 0) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let Y₀ := parametricY0FromW σ m w
    let θ₀ := fun τ ↦ parametricThetaFromW σ m w 0 τ
    let f := fun τ ↦ σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ₀ τ)
    (∀ τ, 0 < τ → 0 < 1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) /
        (σ * v₀ * Real.sqrt τ) → f τ = (1 / 2) * τ⁻¹) ∧
      ((∀ τ ∈ Icc t₀ t, 0 < 1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) /
          (σ * v₀ * Real.sqrt τ)) →
        IntervalIntegrable f volume t₀ t ∧
          (∫ τ in t₀..t, f τ) = Real.log (specialFixedFaceTemp v₀ t /
            specialFixedFaceTemp v₀ t₀)) := by
  intro w Y₀ θ₀ f
  set B := -L₀ * γ - v₀ * Real.sqrt Real.pi * erf γ
  have hden_const : 2 * v₀ ^ 2 - B ^ 2 ≠ 0 := by
    obtain ⟨hw1, hwz1, hwzz1⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ one_pos
    rw [hw1, hwz1, hwzz1, Real.sqrt_one, div_one] at hden0
    convert hden0 using 1; dsimp only [B]; ring
  have hpt : ∀ τ, 0 < τ → 0 < 1 + m * (L₀ * γ + v₀ * Real.sqrt Real.pi * erf γ) /
      (σ * v₀ * Real.sqrt τ) → f τ = (1 / 2) * τ⁻¹ := fun τ hτ hdom ↦ by
    dsimp only [f, Y₀, θ₀, w]
    have hsqrt_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
    obtain ⟨hw0, hwz0, hwzz0⟩ := dirichletSimilarityW_zero_vals v₀ L₀ γ hτ
    have hexpY0 : Real.exp (m * parametricY0FromW σ m (dirichletSimilarityW v₀ L₀ γ) τ) =
        1 - m * B / (σ * v₀ * Real.sqrt τ) := by
      rw [parametricY0_val hσ hm hv₀ hτ, ← mul_assoc, mul_one_div_cancel hm, one_mul,
        Real.exp_log hdom]; dsimp only [B]; ring
    have hfact : 2 * m * B * v₀ * Real.sqrt τ - 2 * σ * v₀ ^ 2 * τ =
        -(2 * v₀ * Real.sqrt τ) * (σ * v₀ * Real.sqrt τ - m * B) := by
      rw [show 2 * σ * v₀ ^ 2 * τ = 2 * σ * v₀ ^ 2 * (Real.sqrt τ) ^ 2 by rw [hsq] ]; ring
    have hθ0 : parametricThetaFromW σ m (dirichletSimilarityW v₀ L₀ γ) 0 τ =
        (-(2 * v₀ * Real.sqrt τ) * (σ * v₀ * Real.sqrt τ - m * B)) / (2 * v₀ ^ 2 - B ^ 2) := by
      rw [← hfact, parametricThetaFromW_apply, hw0, hwz0, hwzz0,
        show v₀ / Real.sqrt τ * (2 * v₀ * Real.sqrt τ) - (-L₀ * γ - v₀ * Real.sqrt Real.pi *
          erf γ) ^ 2 = 2 * v₀ ^ 2 - B ^ 2 by dsimp only [B]; field_simp [hsqrt_ne] ]
      congr 1; dsimp only [B]
      rw [show (2 * v₀ * Real.sqrt τ) ^ 2 = 4 * v₀ ^ 2 * (Real.sqrt τ) ^ 2 by ring, hsq]; ring
    have hlin : σ * v₀ * Real.sqrt τ - m * B ≠ 0 := by
      have hpos : 0 < (σ * v₀ * Real.sqrt τ - m * B) / (σ * v₀ * Real.sqrt τ) := by
        rw [show (σ * v₀ * Real.sqrt τ - m * B) / (σ * v₀ * Real.sqrt τ) =
            1 - m * B / (σ * v₀ * Real.sqrt τ) by field_simp [hσ, hv₀.ne', hsqrt_ne] ]
        convert hdom using 1; dsimp only [B]; ring
      intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
    rw [hexpY0, hθ0]; field_simp [hσ, hm, hv₀.ne', hsqrt_ne, hden_const, hlin, hτ.ne']
    rw [hsq]; ring
  refine ⟨hpt, fun hdom_all ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ hle
  have hcongr_Icc : ∀ τ ∈ uIcc t₀ t, f τ = (1 / 2) * τ⁻¹ := fun τ hτ ↦ by
    rw [uIcc_of_le hle] at hτ; exact hpt τ (lt_of_lt_of_le ht₀ hτ.1) (hdom_all τ hτ)
  refine ⟨((intervalIntegrable_inv_iff.mpr (Or.inr fun h0 ↦ by
      rw [uIcc_of_le hle] at h0; linarith [h0.1])).const_mul (1 / 2)).congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦ (hcongr_Icc τ (uIoc_subset_uIcc hτ)).symm)), ?_⟩
  rw [intervalIntegral.integral_congr hcongr_Icc, intervalIntegral.integral_const_mul,
    integral_inv (fun h0 ↦ by rw [uIcc_of_le hle] at h0; linarith [h0.1]),
    specialFixedFaceTemp_apply, specialFixedFaceTemp_apply,
    show 2 * v₀ * Real.sqrt t / (2 * v₀ * Real.sqrt t₀) = Real.sqrt (t / t₀) by
      rw [Real.sqrt_div ht_pos.le]; field_simp [hv₀.ne', (Real.sqrt_pos.mpr ht₀).ne'],
    Real.sqrt_eq_rpow, Real.log_rpow (div_pos ht_pos ht₀)]

/-- Remark 3.2 (shifted `(P_4)` equations): under `0 < σ`, `0 < m`, `0 < L₀`, `0 < w_m₀ < v₀`,
`0 < γ` solving `v₀ exp(-γ^2) = L₀ γ^2 + w_{m₀}`, and `0 ≤ z ≤ s(t)` with `t > 0`. -/
theorem remark_3_2_shifted_P4_eqs
    {σ m L₀ v₀ w_m₀ γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hL₀ : 0 < L₀)
    (hwm₀ : 0 < w_m₀) (hv₀ : w_m₀ < v₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : dirichletGammaG v₀ γ = dirichletGammaF L₀ w_m₀ γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ dirichletSimilarityS γ t)
    (hden : partialSpace2 (dirichletSimilarityW v₀ L₀ γ) z t *
        dirichletSimilarityW v₀ L₀ γ z t -
      (partialSpace (dirichletSimilarityW v₀ L₀ γ) z t) ^ 2 ≠ 0) :
    let w := dirichletSimilarityW v₀ L₀ γ
    let s := dirichletSimilarityS γ
    let y₀ := parametricYFromW σ m w z t
    let Y₁ := parametricY1FromW σ m w s
    let L := specialLatentHeat L₀
    let w_m := specialMeltingTemp w_m₀
    0 < 1 - 2 * m * partialSpace w z t / (σ * w z t) ∧
      parametricThetaFromW σ m w (s t) t =
        Real.exp (m * Y₁ t) *
          (-(2 / σ) * (deriv w_m t / w_m t) +
            (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹ ∧
      ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
        IsOpen V ∧ (y₀, t) ∈ V ∧ ψ y₀ t = z ∧
        (∀ q ∈ V, parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 ∧
          θ q.1 q.2 = parametricThetaFromW σ m w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V →
          partialTime θ y τ =
            -partialSpace2 (fun η ξ ↦ (θ η ξ)⁻¹) y τ -
              m * partialSpace (fun η ξ ↦ (θ η ξ)⁻¹) y τ + σ * Real.exp (m * y)) := by
  have hdom := dirichletSimilarityW_one_add_mul_coleHopf_pos hσ hm hL₀ hwm₀ hv₀ hγ ht htrans hz0 hzs
  obtain ⟨_, hw_ge, _⟩ :=
    dirichletSimilarityW_pos_and_partialSpace_neg hL₀ (lt_trans hwm₀ hv₀) hγ ht htrans hz0 hzs
  have hw_ne : dirichletSimilarityW v₀ L₀ γ z t ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hwm₀ (by positivity)) hw_ge).ne'
  refine ⟨hdom,
    remark_3_2_parametric_P4_bc1 hσ.ne' hm.ne' hL₀.ne' hwm₀ ht htrans (by positivity),
    remark_3_2_parametric_P4_pde_local hσ.ne' hm.ne' ht hw_ne hdom hden⟩

/-- Unconditional non-vacuity witness inhabiting all hypotheses of `remark_3_2_shifted_P4_integral`
and `remark_3_2_shifted_P4_eqs` at `σ = 1`, `m = 1`, `L₀ = 1`, `w_m₀ = 3`, `v₀ = 4`, `t₀ = 1`,
`t = 2`, `z = 0`. -/
theorem remark_3_2_shifted_P4_nonvacuous :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 / 2 ∧
      dirichletGammaG 4 γ = dirichletGammaF 1 3 γ ∧
      (∀ τ ∈ Icc (1 : ℝ) 2,
        0 < 1 + (1 : ℝ) * (1 * γ + 4 * Real.sqrt Real.pi * erf γ) /
          (1 * 4 * Real.sqrt τ)) ∧
      partialSpace2 (dirichletSimilarityW 4 1 γ) 0 1 *
          dirichletSimilarityW 4 1 γ 0 1 -
        (partialSpace (dirichletSimilarityW 4 1 γ) 0 1) ^ 2 ≠ 0 ∧
      partialSpace2 (dirichletSimilarityW 4 1 γ) 0 2 *
          dirichletSimilarityW 4 1 γ 0 2 -
        (partialSpace (dirichletSimilarityW 4 1 γ) 0 2) ^ 2 ≠ 0 ∧
      (0 : ℝ) ≤ dirichletSimilarityS γ 2 ∧
      IntervalIntegrable (fun τ ↦
        (1 : ℝ) ^ 2 *
          (Real.exp (1 * parametricY0FromW 1 1 (dirichletSimilarityW 4 1 γ) τ) - 1) ^ 2 /
            (4 * 1 ^ 2) -
        1 * Real.exp (1 * parametricY0FromW 1 1 (dirichletSimilarityW 4 1 γ) τ) /
          (2 * parametricThetaFromW 1 1 (dirichletSimilarityW 4 1 γ) 0 τ)) volume 1 2 ∧
      (∫ τ in (1 : ℝ)..2,
        ((1 : ℝ) ^ 2 *
          (Real.exp (1 * parametricY0FromW 1 1 (dirichletSimilarityW 4 1 γ) τ) - 1) ^ 2 /
            (4 * 1 ^ 2) -
        1 * Real.exp (1 * parametricY0FromW 1 1 (dirichletSimilarityW 4 1 γ) τ) /
          (2 * parametricThetaFromW 1 1 (dirichletSimilarityW 4 1 γ) 0 τ))) =
        Real.log (specialFixedFaceTemp 4 2 / specialFixedFaceTemp 4 1) ∧
      let w := dirichletSimilarityW 4 1 γ
      let s := dirichletSimilarityS γ
      let y₀ := parametricYFromW 1 1 w 0 2
      let Y₁ := parametricY1FromW 1 1 w s
      let L := specialLatentHeat 1
      let w_m := specialMeltingTemp 3
      0 < 1 - 2 * 1 * partialSpace w 0 2 / (1 * w 0 2) ∧
      parametricThetaFromW 1 1 w (s 2) 2 =
        Real.exp (1 * Y₁ 2) *
          (-(2 / 1) * (deriv w_m 2 / w_m 2) +
            (1 * (Real.exp (1 * Y₁ 2) - 1) ^ 2 / (2 * 1 ^ 2)) * (1 - w_m 2 / L 2))⁻¹ ∧
      ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
        IsOpen V ∧ (y₀, (2 : ℝ)) ∈ V ∧ ψ y₀ 2 = 0 ∧
        (∀ q ∈ V, parametricYFromW 1 1 w (ψ q.1 q.2) q.2 = q.1 ∧
          θ q.1 q.2 = parametricThetaFromW 1 1 w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
        (∀ y τ, (y, τ) ∈ V →
          partialTime θ y τ =
            -partialSpace2 (fun η ξ ↦ (θ η ξ)⁻¹) y τ -
              1 * partialSpace (fun η ξ ↦ (θ η ξ)⁻¹) y τ + 1 * Real.exp (1 * y)) := by
  obtain ⟨γ, ⟨hγ_pos, htrans⟩, _⟩ :=
    existsUnique_dirichlet_gamma (L₀ := 1) (v₀ := 4) (w_m₀ := 3) one_pos (by norm_num) (by norm_num)
  have hexp_quarter : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hG_half : dirichletGammaG 4 (1 / 2) ≤ 16 / 5 := by
    rw [dirichletGammaG_apply, show -((1 / 2 : ℝ) ^ 2) = -(1 / 4 : ℝ) by norm_num, Real.exp_neg]
    have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_quarter
    linarith
  have hF_half : dirichletGammaF 1 3 (1 / 2) = 13 / 4 := by
    rw [dirichletGammaF_apply]; norm_num
  have hγ_lt : γ < 1 / 2 := by
    by_contra hle
    push Not at hle
    have hanti := (strictAntiOn_dirichletGammaDiff (L₀ := 1) (v₀ := 4) (w_m₀ := 3)
      one_pos (by norm_num)).antitoneOn (by norm_num : (1 / 2 : ℝ) ∈ Ici 0) hγ_pos.le hle
    linarith [sub_eq_zero.mpr htrans]
  have herf_bound : erf γ ≤ (2 / Real.sqrt Real.pi) * γ := by
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope erf
      (fun x ↦ 2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) hγ_pos continuous_erf.continuousOn
      fun x _ ↦ hasDerivAt_erf x
    rw [erf_zero, sub_zero, sub_zero] at hslope
    have hdiv_le : erf γ / γ ≤ 2 / Real.sqrt Real.pi := by
      rw [← hslope]
      have hexp_le : Real.exp (-c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
      nlinarith
    exact (div_le_iff₀ hγ_pos).mp hdiv_le
  set B : ℝ := -1 * γ - 4 * Real.sqrt Real.pi * erf γ
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herf_pos : 0 < erf γ := erf_pos hγ_pos
  have hB_upper : 4 * Real.sqrt Real.pi * erf γ ≤ 8 * γ := by
    have hmul := mul_le_mul_of_nonneg_left herf_bound (by positivity : 0 ≤ 4 * Real.sqrt Real.pi)
    calc 4 * Real.sqrt Real.pi * erf γ
        ≤ 4 * Real.sqrt Real.pi * ((2 / Real.sqrt Real.pi) * γ) := hmul
      _ = 8 * γ := by field_simp [hpi_ne]; ring
  have hB_abs : |B| < 9 / 2 := by
    have h1 : B < 0 := by
      dsimp only [B]
      have h0 : 0 < 4 * Real.sqrt Real.pi * erf γ := by positivity
      linarith
    have h2 : -(9 / 2 : ℝ) < B := by dsimp only [B]; linarith
    exact abs_lt.mpr ⟨h2, by linarith⟩
  have hB2_lt : B ^ 2 < 2 * (4 : ℝ) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [(abs_lt.mp hB_abs).1]) (abs_lt.mp hB_abs).2
    nlinarith
  have hden_at : ∀ t : ℝ, 0 < t →
      partialSpace2 (dirichletSimilarityW 4 1 γ) 0 t * dirichletSimilarityW 4 1 γ 0 t -
        (partialSpace (dirichletSimilarityW 4 1 γ) 0 t) ^ 2 ≠ 0 := by
    intro t ht
    obtain ⟨hw0, hwz0, hwzz0⟩ := dirichletSimilarityW_zero_vals 4 1 γ ht
    rw [hw0, hwz0, hwzz0]
    have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hval : 4 / Real.sqrt t * (2 * 4 * Real.sqrt t) -
        (-1 * γ - 4 * Real.sqrt Real.pi * erf γ) ^ 2 = 2 * (4 : ℝ) ^ 2 - B ^ 2 := by
      dsimp only [B]; field_simp [hrt]
    rw [hval]
    linarith
  have hden1 := hden_at 1 one_pos
  have hden2 := hden_at 2 (by norm_num)
  have hdom_all : ∀ τ ∈ Icc (1 : ℝ) 2,
      0 < 1 + (1 : ℝ) * (1 * γ + 4 * Real.sqrt Real.pi * erf γ) / (1 * 4 * Real.sqrt τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le one_pos hτ.1
    positivity
  have hzs2 : (0 : ℝ) ≤ dirichletSimilarityS γ 2 := by
    rw [dirichletSimilarityS_apply]; positivity
  obtain ⟨_, hint⟩ := remark_3_2_shifted_P4_integral (σ := 1) (m := 1) (L₀ := 1) (v₀ := 4)
    (γ := γ) (t₀ := 1) (t := 2) one_ne_zero one_ne_zero (by norm_num) one_pos (by norm_num) hden1
  obtain ⟨hInt, hIntEq⟩ := hint hdom_all
  obtain ⟨hdom2, hbc1, hpde⟩ := remark_3_2_shifted_P4_eqs (σ := 1) (m := 1) (L₀ := 1)
    (w_m₀ := 3) (v₀ := 4) (γ := γ) (z := 0) (t := 2) one_pos one_pos one_pos (by norm_num)
    (by norm_num) hγ_pos (by norm_num) htrans le_rfl hzs2 hden2
  exact ⟨γ, hγ_pos, hγ_lt, htrans, hdom_all, hden1, hden2, hzs2, hInt, hIntEq, hdom2, hbc1, hpde⟩

end Papers.arxiv_2501_08746

end
