module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.PseudosphereUniformity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End Pseudosphere Joint Witnesses

This module assembles end-to-end joint witnesses instantiating the main theorems of Pedrini and
Virga, *Surface Nematic Uniformity* (`arXiv:2505.06037v1`), on Beltrami's pseudosphere (`psShell`
and `pseudosphereR`):

1. `exists_pseudosphere_nivEfrati_and_isometry_witness`: directly applies
   `nivEfrati_gaussianCurvature_eq_of_contDiff` (yielding `(-sin α)² + (-cos α)² = -K` and
   `K = -1 ≤ 0`) and `isUniformNematicFieldWith_of_contDiff_isometry` (propagating uniformity of
   `psAmbientMeridian α` across a non-trivial `SO(3)` isometry `R₀ ≠ 1` with
   `R₀ '' psShell ≠ psShell`), with zero raw `VecIntegrabilityCond` assumptions.
2. `exists_pseudosphere_right_uniform_geodesic_ambient_witness`: explicitly constructs an ambient
   smooth geodesic tangent congruence `t` and conormal `t_⊥` on ℝ³ realizing the `m = 0` right
   uniform family (`u₀ = ρ = id`) at `(φ, ϑ) = (2, π / 2)` (`x = pseudosphereR 2 2`), verifying
   the chart bridge `psGradGeodesicTangent_eq_psGrad_chart`, geodesic uniformity (`0` and `-1`),
   `HasGlidingLaws`, and reconstructed uniform director splay `cos α` and bend `-sin α` via
   `pseudosphere_uniform_director_splay_bend`.

## Main declarations

* `Papers.arxiv_2505_06037.exists_pseudosphere_nivEfrati_and_isometry_witness`,
  `Papers.arxiv_2505_06037.exists_pseudosphere_right_uniform_geodesic_ambient_witness`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:uniform}`,
  `\label{sec:pseudosphere}`: end-to-end non-vacuity and joint theorem instantiation on
  Beltrami's pseudosphere for `nivEfrati_gaussianCurvature_eq_of_contDiff`,
  `isUniformNematicFieldWith_of_contDiff_isometry`, `psGradGeodesicTangent_eq_psGrad_chart`, and
  `pseudosphere_uniform_director_splay_bend`.

## Formalization notes

None (uses the repaired bend-curl identity `duality_splay_and_bend` from `UniformGeodesics.lean`).
-/

public section

open Matrix TangentialCalculus Filter
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

section EndToEndPseudosphereWitnesses

private lemma differentiableAt_psAmbientCurv {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ psAmbientCurvU p ∧ DifferentiableAt ℝ psAmbientCurvV p := by
  have hp' := (mem_psShell_iff p).mp hp
  have h0 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) p :=
    differentiableAt_pi.mp differentiableAt_id 0
  have h1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) p :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hr2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (h0.pow 2).add (h1.pow 2)
  have hr : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p :=
    hr2.sqrt hp'.1.ne'
  have hs : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p :=
    ((differentiableAt_const (1 : ℝ)).sub hr2).sqrt (sub_pos.mpr hp'.2).ne'
  obtain ⟨heu, hev, _⟩ := contDiffAt_psAmbientFrame hp
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp'.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp'.2)).ne'
  have hU_eq : psAmbientCurvU = fun q ↦
      -(Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) •
        psAmbientEu q := by
    ext q i; simp [psAmbientCurvU_def, div_eq_mul_inv]
  have hV_eq : psAmbientCurvV = fun q ↦
      (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * (Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)))⁻¹) •
        psAmbientEv q := by
    ext q i; simp [psAmbientCurvV_def, div_eq_mul_inv]
  rw [hU_eq, hV_eq]
  exact ⟨((hs.mul (hr.inv hr_ne)).neg).smul (heu.differentiableAt (by norm_num)),
    (hr.mul (hs.inv hs_ne)).smul (hev.differentiableAt (by norm_num))⟩

private lemma hasGlidingLaws_conj_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ p : Fin 3 → ℝ}
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ p)
    (he₁ : DifferentiableAt ℝ e₁ p) (he₂ : DifferentiableAt ℝ e₂ p)
    (hν : DifferentiableAt ℝ νField p) :
    let e₁' : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R *ᵥ e₁ (Rᵀ *ᵥ w)
    let e₂' : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R *ᵥ e₂ (Rᵀ *ᵥ w)
    let ν' : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R *ᵥ νField (Rᵀ *ᵥ w)
    DifferentiableAt ℝ e₁' (R *ᵥ p) ∧ DifferentiableAt ℝ e₂' (R *ᵥ p) ∧
      DifferentiableAt ℝ ν' (R *ᵥ p) ∧
      HasGlidingLaws e₁' e₂' ν' (R *ᵥ c) (R *ᵥ d₁) (R *ᵥ d₂) (R *ᵥ p) := by
  intro e₁' e₂' ν'
  have horth1 : Rᵀ * R = 1 := hR.1.1
  have horth2 : R * Rᵀ = 1 := hR.1.2
  have hp_rt : Rᵀ *ᵥ (R *ᵥ p) = p := by rw [mulVec_mulVec, horth1, one_mulVec]
  let LR : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin R).toContinuousLinearMap
  let LRT : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin Rᵀ).toContinuousLinearMap
  have hconj (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hF : DifferentiableAt ℝ F p) :
      DifferentiableAt ℝ (fun w ↦ R *ᵥ F (Rᵀ *ᵥ w)) (R *ᵥ p) ∧
        dirVecSurfaceGrad (R *ᵥ νField p) (fun w ↦ R *ᵥ F (Rᵀ *ᵥ w)) (R *ᵥ p) =
          R * dirVecSurfaceGrad (νField p) F p * Rᵀ := by
    have hF' : HasFDerivAt F (fderiv ℝ F p) (LRT (R *ᵥ p)) := by
      change HasFDerivAt F (fderiv ℝ F p) (Rᵀ *ᵥ (R *ᵥ p))
      rw [hp_rt]
      exact hF.hasFDerivAt
    have hfd : HasFDerivAt (fun w ↦ R *ᵥ F (Rᵀ *ᵥ w)) (LR.comp ((fderiv ℝ F p).comp LRT))
        (R *ᵥ p) :=
      LR.hasFDerivAt.comp (R *ᵥ p) (hF'.comp (R *ᵥ p) LRT.hasFDerivAt)
    refine ⟨hfd.differentiableAt, ?_⟩
    have hJ : ambientJacobian (fun w ↦ R *ᵥ F (Rᵀ *ᵥ w)) (R *ᵥ p) =
        R * ambientJacobian F p * Rᵀ := by
      ext i j
      have hfd_i : fderiv ℝ (fun y ↦ (R *ᵥ F (Rᵀ *ᵥ y)) i) (R *ᵥ p) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
            (LR.comp ((fderiv ℝ F p).comp LRT)) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
          i).hasFDerivAt.comp (R *ᵥ p) hfd).fderiv
      rw [ambientJacobian_apply, hfd_i]
      change (R *ᵥ fderiv ℝ F p (Rᵀ *ᵥ Pi.single j 1)) i = _
      rw [fderiv_apply_eq_ambientJacobian_mulVec hF, mulVec_mulVec, mulVec_mulVec]
      simp [Matrix.mulVec_single, Matrix.mul_assoc]
    have hP : tangentProj (R *ᵥ νField p) = R * tangentProj (νField p) * Rᵀ := by
      rw [tangentProj_def, tangentProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, horth2,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    rw [dirVecSurfaceGrad_def, dirVecSurfaceGrad_def, hJ, hP]
    calc R * ambientJacobian F p * Rᵀ * (R * tangentProj (νField p) * Rᵀ)
        = R * (ambientJacobian F p * (Rᵀ * R) * tangentProj (νField p)) * Rᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R * (ambientJacobian F p * tangentProj (νField p)) * Rᵀ := by
            rw [horth1, Matrix.mul_one]
  have hr_dyad (a b : Fin 3 → ℝ) :
      R * Matrix.vecMulVec a b * Rᵀ = Matrix.vecMulVec (R *ᵥ a) (R *ᵥ b) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  obtain ⟨h1d, h1g⟩ := hconj e₁ he₁
  obtain ⟨h2d, h2g⟩ := hconj e₂ he₂
  obtain ⟨_, hνg⟩ := hconj νField hν
  have hν_eq : ν' (R *ᵥ p) = R *ᵥ νField p := by dsimp [ν']; rw [hp_rt]
  have he1_eq : e₁' (R *ᵥ p) = R *ᵥ e₁ p := by dsimp [e₁']; rw [hp_rt]
  have he2_eq : e₂' (R *ᵥ p) = R *ᵥ e₂ p := by dsimp [e₂']; rw [hp_rt]
  refine ⟨h1d, h2d, (hconj νField hν).1,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, h1d, h2d, (hconj νField hν).1⟩⟩
  · rw [hν_eq]; exact (dotProduct_mulVec_of_mem_specialOrthogonalGroup hR _ _).trans hg.tang_c
  · rw [hν_eq]; exact (dotProduct_mulVec_of_mem_specialOrthogonalGroup hR _ _).trans hg.tang_d₁
  · rw [hν_eq]; exact (dotProduct_mulVec_of_mem_specialOrthogonalGroup hR _ _).trans hg.tang_d₂
  · rw [hν_eq, h1g, hg.grad_e₁, Matrix.mul_add, Matrix.add_mul, hr_dyad, hr_dyad, he2_eq]
  · rw [hν_eq, h2g, hg.grad_e₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      hr_dyad, hr_dyad, he1_eq]
  · change dirVecSurfaceGrad (ν' (R *ᵥ p)) ν' (R *ᵥ p) = _
    rw [hν_eq, hνg, ← weingartenMap_def, hg.grad_ν, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul, hr_dyad, hr_dyad, he1_eq, he2_eq]

private lemma differentiableAt_psEu_loc (u : ℝ) : DifferentiableAt ℝ psEu u := by
  rw [show psEu = fun t ↦ ![-Real.sin t, Real.cos t, 0] from funext psEu_def,
    differentiableAt_pi]
  intro i; fin_cases i
  · exact Real.differentiable_sin.differentiableAt.neg
  · exact Real.differentiable_cos.differentiableAt
  · exact differentiableAt_const (0 : ℝ)

private lemma differentiableAt_u_psEv_loc (u v : ℝ) :
    DifferentiableAt ℝ (fun s ↦ psEv s v) u := by
  rw [show (fun s ↦ psEv s v) =
      fun s ↦ ![-(Real.cos s / v), -(Real.sin s / v), Real.sqrt (v ^ 2 - 1) / v] from
    funext fun s ↦ psEv_def s v, differentiableAt_pi]
  intro i; fin_cases i
  · exact (Real.differentiable_cos.differentiableAt.div_const v).neg
  · exact (Real.differentiable_sin.differentiableAt.div_const v).neg
  · exact differentiableAt_const _

private lemma differentiableAt_v_psEv_loc (u : ℝ) {v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (fun t ↦ psEv u t) v := by
  have hv_ne : v ≠ 0 := by linarith
  have hvsq : v ^ 2 - 1 ≠ 0 := by nlinarith
  have hid : DifferentiableAt ℝ (fun t : ℝ ↦ t) v := differentiableAt_id
  have hsqrt : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) v :=
    ((hid.pow 2).sub (differentiableAt_const 1)).sqrt hvsq
  rw [show (fun t ↦ psEv u t) =
      fun t ↦ ![-(Real.cos u / t), -(Real.sin u / t), Real.sqrt (t ^ 2 - 1) / t] from
    funext fun t ↦ psEv_def u t, differentiableAt_pi]
  intro i; fin_cases i
  · exact ((differentiableAt_const (Real.cos u)).fun_div hid hv_ne).neg
  · exact ((differentiableAt_const (Real.sin u)).fun_div hid hv_ne).neg
  · exact hsqrt.fun_div hid hv_ne

private lemma psGradGeodesicTangent_eq_gliding_loc {u v u₀' ρ' θ : ℝ} (hv : 1 < v) :
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    let c_hat := psEu u + psGradTheta u v u₀' ρ' θ
    let d_hat₁ := (Real.sqrt (v ^ 2 - 1) * Real.sin θ) • psEu u +
      (Real.cos θ / Real.sqrt (v ^ 2 - 1)) • psEv u v
    psGradGeodesicTangent u v u₀' ρ' θ =
      Matrix.vecMulVec t_perp c_hat + Matrix.vecMulVec (psNormal u v) d_hat₁ := by
  intro t_perp c_hat d_hat₁
  rw [psGradGeodesicTangent_def, psGrad_psEu u hv, psGrad_psEv u hv]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    t_perp, c_hat, d_hat₁]
  ring

/-- **End-to-End Pseudosphere Niv–Efrati & Isometric Invariance Witness**: for every `α : ℝ`, on
the open cylindrical shell `psShell` under the non-trivial rotation `R₀ ∈ SO(3)` (`R₀ ≠ 1`,
`R₀ '' psShell ≠ psShell`):
1. `nivEfrati_gaussianCurvature_eq_of_contDiff` applies directly (without raw
   `VecIntegrabilityCond` assumptions) to `psAmbientMeridian α` on `psShell`, giving
   `(-sin α)² + (-cos α)² = -K` and `K = -1 ≤ 0`.
2. `isUniformNematicFieldWith_of_contDiff_isometry` propagates uniformity across the `C²` isometry
   `y p := R₀ *ᵥ p` to the differentiable pushforward frame `(n_ast, n_perp_ast, ν_ast)` on
   `y '' psShell`, satisfying `n_ast (y p) = R₀ *ᵥ psAmbientMeridian α p`,
   `n_perp_ast (y p) = R₀ *ᵥ psAmbientMeridianPerp α p`, `ν_ast (y p) = R₀ *ᵥ psAmbientNormal p`,
   and `IsUniformNematicFieldWith n_ast n_perp_ast ν_ast (y '' psShell) (-sin α) (-cos α)`. -/
theorem exists_pseudosphere_nivEfrati_and_isometry_witness (α : ℝ) :
    ∃ (y n_ast n_perp_ast ν_ast : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (R₀ : Matrix (Fin 3) (Fin 3) ℝ),
      R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R₀ ≠ 1 ∧
      (∀ p, y p = R₀ *ᵥ p) ∧
      (![0, (1 / 2 : ℝ), 0] ∈ psShell ∧ y ![0, (1 / 2 : ℝ), 0] ∉ psShell) ∧
      (∀ p ∈ psShell,
        (-Real.sin α) ^ 2 + (-Real.cos α) ^ 2 =
          -gaussianCurvatureFromConnectors (psAmbientNormal p)
            (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
            (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) ∧
        gaussianCurvatureFromConnectors (psAmbientNormal p)
          (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
          (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) = -1 ∧
        gaussianCurvatureFromConnectors (psAmbientNormal p)
          (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
          (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) ≤ 0) ∧
      (∀ p ∈ psShell,
        n_ast (y p) = R₀ *ᵥ psAmbientMeridian α p ∧
        n_perp_ast (y p) = R₀ *ᵥ psAmbientMeridianPerp α p ∧
        ν_ast (y p) = R₀ *ᵥ psAmbientNormal p) ∧
      (∀ w ∈ y '' psShell,
        DifferentiableAt ℝ n_ast w ∧
        DifferentiableAt ℝ n_perp_ast w ∧
        DifferentiableAt ℝ ν_ast w) ∧
      IsUniformNematicFieldWith n_ast n_perp_ast ν_ast (y '' psShell)
        (-Real.sin α) (-Real.cos α) := by
  let R₀ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  have hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [R₀, Matrix.det_fin_three]
  have horth1 : R₀ᵀ * R₀ = 1 := hR₀.1.1
  have hR₀_ne : R₀ ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [R₀] at h11
  let y : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ R₀ *ᵥ p
  let n_ast : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R₀ *ᵥ psAmbientMeridian α (R₀ᵀ *ᵥ w)
  let n_perp_ast : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R₀ *ᵥ psAmbientMeridianPerp α (R₀ᵀ *ᵥ w)
  let ν_ast : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ R₀ *ᵥ psAmbientNormal (R₀ᵀ *ᵥ w)
  have hmem_witness : ![0, (1 / 2 : ℝ), 0] ∈ psShell ∧ y ![0, (1 / 2 : ℝ), 0] ∉ psShell := by
    rw [mem_psShell_iff, mem_psShell_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun h ↦ ?_⟩
    have h0 := h.1
    simp [y, R₀, dotProduct, Fin.sum_univ_three] at h0
  have hspin : ∀ z, psAmbientEu z =
      (-(-Real.sin α)) • psAmbientMeridian α z + (-Real.cos α) • psAmbientMeridianPerp α z := by
    intro z; ext i
    simp only [psAmbientMeridian_def, psAmbientMeridianPerp_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination -(psAmbientEu z i * Real.sin_sq_add_cos_sq α)
  have hniv : ∀ p ∈ psShell,
      (-Real.sin α) ^ 2 + (-Real.cos α) ^ 2 =
        -gaussianCurvatureFromConnectors (psAmbientNormal p)
          (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
          (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) ∧
      gaussianCurvatureFromConnectors (psAmbientNormal p)
        (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
        (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) = -1 ∧
      gaussianCurvatureFromConnectors (psAmbientNormal p)
        (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
        (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) ≤ 0 := by
    intro p hp
    obtain ⟨hdu, hdv⟩ := differentiableAt_psAmbientCurv hp
    obtain ⟨hK1, hK2⟩ := nivEfrati_gaussianCurvature_eq_of_contDiff
      (d₁ := fun z ↦ Real.sin α • psAmbientCurvU z + Real.cos α • psAmbientCurvV z)
      (d₂ := fun z ↦ Real.sin α • psAmbientCurvV z - Real.cos α • psAmbientCurvU z)
      (b_perp := -Real.sin α) (S := -Real.cos α)
      (isOrientedSurfaceFrame_psAmbientMeridian α hp) (transpose_weingartenMap_psAmbientNormal hp)
      (contDiffAt_psAmbientMeridian α hp) (differentiableAt_psAmbientMeridianPerp α hp)
      ((contDiffAt_psAmbientFrame hp).2.2.differentiableAt (by norm_num))
      (Filter.eventually_of_mem (isOpen_psShell.mem_nhds hp) fun z hz ↦
        (isOrientedSurfaceFrame_psAmbientFrame hz).unit_ν)
      ((hdu.const_smul (Real.sin α)).add (hdv.const_smul (Real.cos α)))
      (Filter.eventually_of_mem (isOpen_psShell.mem_nhds hp) fun z hz ↦ by
        simpa only [← hspin z] using hasGlidingLaws_psAmbientMeridian α hz)
    have hsc := Real.sin_sq_add_cos_sq α
    exact ⟨hK1, by linarith, hK2⟩
  let LR₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin R₀).toContinuousLinearMap
  have hy_cd : ∀ p ∈ psShell, ContDiffAt ℝ 2 y p := fun p _ ↦
    (LR₀.contDiff (n := 2)).contDiffAt
  have hfr_rot : ∀ p ∈ psShell,
      IsOrientedSurfaceFrame (n_ast (y p)) (n_perp_ast (y p)) (ν_ast (y p)) ∧
        R₀ = frameRotation (psAmbientMeridian α p) (psAmbientMeridianPerp α p)
          (psAmbientNormal p) (n_ast (y p)) (n_perp_ast (y p)) (ν_ast (y p)) := by
    intro p hp
    have hp_rt : R₀ᵀ *ᵥ y p = p := by dsimp [y]; rw [mulVec_mulVec, horth1, one_mulVec]
    have hf := isOrientedSurfaceFrame_psAmbientMeridian α hp
    have hna : n_ast (y p) = R₀ *ᵥ psAmbientMeridian α p := by dsimp [n_ast]; rw [hp_rt]
    have hνa : ν_ast (y p) = R₀ *ᵥ psAmbientNormal p := by dsimp [ν_ast]; rw [hp_rt]
    have hnpa : n_perp_ast (y p) = crossProduct (ν_ast (y p)) (n_ast (y p)) := by
      dsimp [n_perp_ast]
      rw [hp_rt, hna, hνa, crossProduct_mulVec_of_mem_specialOrthogonalGroup hR₀, hf.cross_ν_e₁]
    obtain ⟨_, hf_ast, hReq⟩ :=
      frameRotation_eq_of_mem_specialOrthogonalGroup hf hR₀ hna.symm hνa.symm
    exact ⟨hnpa ▸ hf_ast, hnpa ▸ hReq⟩
  have hconj_all : ∀ p ∈ psShell,
      DifferentiableAt ℝ n_ast (y p) ∧ DifferentiableAt ℝ n_perp_ast (y p) ∧
        DifferentiableAt ℝ ν_ast (y p) ∧
        ∃ c' d₁' d₂', HasGlidingLaws n_ast n_perp_ast ν_ast c' d₁' d₂' (y p) := by
    intro p hp
    have hg := hasGlidingLaws_psAmbientMeridian α hp
    obtain ⟨hn_d, hnp_d, hν_d, hg_ast⟩ := hasGlidingLaws_conj_so3 hR₀ hg
      ((contDiffAt_psAmbientMeridian α hp).differentiableAt (by norm_num))
      (differentiableAt_psAmbientMeridianPerp α hp)
      ((contDiffAt_psAmbientFrame hp).2.2.differentiableAt (by norm_num))
    exact ⟨hn_d, hnp_d, hν_d, _, _, _, hg_ast⟩
  have hiso_ev : ∀ p ∈ psShell, ∀ᶠ z in 𝓝 p,
      dirVecSurfaceGrad (psAmbientNormal z) y z =
        frameRotation (psAmbientMeridian α z) (psAmbientMeridianPerp α z) (psAmbientNormal z)
          (n_ast (y z)) (n_perp_ast (y z)) (ν_ast (y z)) * tangentProj (psAmbientNormal z) ∧
        IsOrientedSurfaceFrame (psAmbientMeridian α z) (psAmbientMeridianPerp α z)
          (psAmbientNormal z) := by
    intro p hp
    refine Filter.eventually_of_mem (isOpen_psShell.mem_nhds hp) fun z hz ↦ ?_
    have hJ : ambientJacobian y z = R₀ := by
      ext i j
      have hfd_i : fderiv ℝ (fun q ↦ (R₀ *ᵥ q) i) z =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp LR₀ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
          i).hasFDerivAt.comp z LR₀.hasFDerivAt).fderiv
      rw [ambientJacobian_apply, hfd_i]
      change (R₀ *ᵥ Pi.single j 1) i = R₀ i j
      simp [Matrix.mulVec_single]
    rw [dirVecSurfaceGrad_def, hJ, ← (hfr_rot z hz).2]
    exact ⟨rfl, isOrientedSurfaceFrame_psAmbientMeridian α hz⟩
  have hunif_ast := isUniformNematicFieldWith_of_contDiff_isometry
    (isUniformNematicFieldWith_psAmbientMeridian α) hy_cd
    (fun p hp ↦ (contDiffAt_psAmbientFrame hp).2.2.differentiableAt (by norm_num))
    (fun p hp ↦ transpose_weingartenMap_psAmbientNormal hp)
    (fun p hp ↦ (contDiffAt_psAmbientMeridian α hp).differentiableAt (by norm_num))
    (fun p hp ↦ differentiableAt_psAmbientMeridianPerp α hp)
    (fun p hp ↦ (hfr_rot p hp).1) (fun p hp ↦ (hconj_all p hp).2.2.2)
    (fun p hp ↦ (hconj_all p hp).1) (fun p hp ↦ (hconj_all p hp).2.1) hiso_ev
  have hpush : ∀ p ∈ psShell,
      n_ast (y p) = R₀ *ᵥ psAmbientMeridian α p ∧
      n_perp_ast (y p) = R₀ *ᵥ psAmbientMeridianPerp α p ∧
      ν_ast (y p) = R₀ *ᵥ psAmbientNormal p := by
    intro p _
    have hp_rt : R₀ᵀ *ᵥ y p = p := by dsimp [y]; rw [mulVec_mulVec, horth1, one_mulVec]
    exact ⟨by dsimp [n_ast]; rw [hp_rt], by dsimp [n_perp_ast]; rw [hp_rt],
      by dsimp [ν_ast]; rw [hp_rt]⟩
  have hdiff_ast : ∀ w ∈ y '' psShell,
      DifferentiableAt ℝ n_ast w ∧ DifferentiableAt ℝ n_perp_ast w ∧
        DifferentiableAt ℝ ν_ast w := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hn_d, hnp_d, hν_d, _⟩ := hconj_all p hp
    exact ⟨hn_d, hnp_d, hν_d⟩
  exact ⟨y, n_ast, n_perp_ast, ν_ast, R₀, hR₀, hR₀_ne, fun _ ↦ rfl, hmem_witness, hniv,
    hpush, hdiff_ast, hunif_ast⟩

/-- **End-to-End Pseudosphere Geodesic Uniformity Witness**: for any constant angle `α : ℝ`,
the `m = 0` right uniform family (`u₀ = ρ = id`) at `(φ, ϑ) = (2, π / 2)` (`(u, v) = (2, 2)`,
`x = pseudosphereR 2 2 ∈ psShell`) realizes differentiable ambient fields `t`, `t_⊥`, `n`, `n_⊥`,
and `νField` on ℝ³ satisfying:
1. `geodesicCoordU id id 2 (π / 2) = 2`, `geodesicCoordV id 2 (π / 2) = 2`, and
   `IsClairautAdmissible 2 (π / 2)`;
2. a differentiable local inverse chart `(φChart, θChart)` with `φChart 2 2 = 2`,
   `θChart 2 2 = π / 2`, right-inversing `(geodesicCoordU id id, geodesicCoordV id)` on
   `(0, ∞) × (0, ∞)` and realizing `psGradGeodesicTangent_eq_psGrad_chart`;
3. ambient frame coupling `(t x, t_perp x, νField x) = (psGeodesicTangent 2 2 (π / 2),
   psGeodesicNormal 2 2 (π / 2), psNormal 2 2)`, differentiability of `t, t_perp, n, n_perp, νField`
   at `x`, geodesic uniformity `t_⊥ · (∇_s t) t = 0` and `t_⊥ · (∇_s t) t_⊥ = -1`, and
   `HasGlidingLaws`;
4. reconstructed uniform director `n = -(cos α t - sin α t_⊥)` (`n_perp = -(sin α t + cos α t_⊥)`)
   satisfying `IsOrientedSurfaceFrame (n x) (n_perp x) (νField x)`, `div_s n x = cos α`, and
   `curl_s n x · ν x = -sin α` via `pseudosphere_uniform_director_splay_bend`. -/
theorem exists_pseudosphere_right_uniform_geodesic_ambient_witness (α : ℝ) :
    ∃ (t t_perp n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (φChart θChart : ℝ → ℝ → ℝ) (d_hat₁ d_hat₂ : Fin 3 → ℝ),
      let x := pseudosphereR 2 2
      x ∈ psShell ∧
      geodesicCoordU id id 2 (Real.pi / 2) = 2 ∧
      geodesicCoordV id 2 (Real.pi / 2) = 2 ∧
      IsClairautAdmissible 2 (Real.pi / 2) ∧
      φChart 2 2 = 2 ∧ θChart 2 2 = Real.pi / 2 ∧
      DifferentiableAt ℝ (fun s ↦ φChart s 2) 2 ∧
      DifferentiableAt ℝ (fun t_ ↦ φChart 2 t_) 2 ∧
      DifferentiableAt ℝ (fun s ↦ θChart s 2) 2 ∧
      DifferentiableAt ℝ (fun t_ ↦ θChart 2 t_) 2 ∧
      (∀ s t_, 0 < s → 0 < t_ →
        geodesicCoordU id id (φChart s t_) (θChart s t_) = s ∧
        geodesicCoordV id (φChart s t_) (θChart s t_) = t_) ∧
      psGrad 2 2 (fun s t_ ↦ -Real.sin (θChart s t_) • psEu s +
        Real.cos (θChart s t_) • psEv s t_) =
        psGradGeodesicTangent 2 2 (deriv id (φChart 2 2)) (deriv id (φChart 2 2)) (θChart 2 2) ∧
      t x = psGeodesicTangent 2 2 (Real.pi / 2) ∧
      t_perp x = psGeodesicNormal 2 2 (Real.pi / 2) ∧
      νField x = psNormal 2 2 ∧
      n x = (-1 : ℝ) • (Real.cos α • t x - Real.sin α • t_perp x) ∧
      n_perp x = (-1 : ℝ) • (Real.sin α • t x + Real.cos α • t_perp x) ∧
      DifferentiableAt ℝ t x ∧ DifferentiableAt ℝ t_perp x ∧ DifferentiableAt ℝ n x ∧
      DifferentiableAt ℝ n_perp x ∧ DifferentiableAt ℝ νField x ∧
      dotProduct (t_perp x)
        (psGradGeodesicTangent 2 2 1 1 (Real.pi / 2) *ᵥ t x) = 0 ∧
      dotProduct (t_perp x)
        (psGradGeodesicTangent 2 2 1 1 (Real.pi / 2) *ᵥ t_perp x) = -1 ∧
      HasGlidingLaws t t_perp νField ((-1 : ℝ) • t_perp x) d_hat₁ d_hat₂ x ∧
      IsOrientedSurfaceFrame (n x) (n_perp x) (νField x) ∧
      divs (νField x) n x = Real.cos α ∧
      dotProduct (curls (νField x) n x) (νField x) = -Real.sin α := by
  let x := pseudosphereR 2 2
  have hx : x ∈ psShell := pseudosphereR_mem_psShell 2 (by norm_num : (1 : ℝ) < 2)
  have hx' := (mem_psShell_iff x).mp hx
  have h2_pi : (2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  let φChart : ℝ → ℝ → ℝ := fun s t_ ↦ (s ^ 2 + t_ ^ 2) / (2 * s)
  let θChart : ℝ → ℝ → ℝ := fun s t_ ↦ Real.arccos ((s ^ 2 - t_ ^ 2) / (s ^ 2 + t_ ^ 2))
  let uAmb : (Fin 3 → ℝ) → ℝ := fun p ↦ Real.arccos (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
  let vAmb : (Fin 3 → ℝ) → ℝ := fun p ↦ (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))⁻¹
  let θAmb : (Fin 3 → ℝ) → ℝ := fun p ↦ θChart (uAmb p) (vAmb p)
  let tAmb : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ -Real.sin (θAmb p) • psAmbientEu p + Real.cos (θAmb p) • psAmbientEv p
  let tpAmb : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ -Real.cos (θAmb p) • psAmbientEu p - Real.sin (θAmb p) • psAmbientEv p
  let nAmb : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ (-1 : ℝ) • (Real.cos α • tAmb p - Real.sin α • tpAmb p)
  let npAmb : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ (-1 : ℝ) • (Real.sin α • tAmb p + Real.cos α • tpAmb p)
  let d_hat₁ : Fin 3 → ℝ := Real.sqrt (2 ^ 2 - 1) • psEu 2
  let d_hat₂ : Fin 3 → ℝ := -(1 / Real.sqrt (2 ^ 2 - 1)) • psEv 2 2
  have hinv_chart : ∀ s t_, 0 < s → 0 < t_ →
      geodesicCoordU id id (φChart s t_) (θChart s t_) = s ∧
      geodesicCoordV id (φChart s t_) (θChart s t_) = t_ := by
    intro s t_ hs ht_
    have hden : 0 < s ^ 2 + t_ ^ 2 := by positivity
    have hmem : (s ^ 2 - t_ ^ 2) / (s ^ 2 + t_ ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hden, div_le_one hden]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin : Real.sin (θChart s t_) = (2 * s * t_) / (s ^ 2 + t_ ^ 2) := by
      dsimp [θChart]
      rw [Real.sin_arccos]
      have hdiff : 1 - ((s ^ 2 - t_ ^ 2) / (s ^ 2 + t_ ^ 2)) ^ 2 =
          ((2 * s * t_) / (s ^ 2 + t_ ^ 2)) ^ 2 := by field_simp [hden.ne']; ring
      rw [hdiff, Real.sqrt_sq (by positivity)]
    refine ⟨?_, ?_⟩
    · simp only [geodesicCoordU_def, id_eq, φChart, θChart, Real.cos_arccos hmem.1 hmem.2]
      field_simp [hden.ne', hs.ne']; ring
    · simp only [geodesicCoordV_def, id_eq, φChart, hsin]
      field_simp [hden.ne', hs.ne']
  have hφ_u : DifferentiableAt ℝ (fun s ↦ φChart s 2) 2 :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const _)).fun_div
      (differentiableAt_id.const_mul 2) (by norm_num)
  have hφ_v : DifferentiableAt ℝ (fun t_ ↦ φChart 2 t_) 2 :=
    (((differentiableAt_const _).add (differentiableAt_id.pow 2)).div_const _)
  have hθ_u : DifferentiableAt ℝ (fun s ↦ θChart s 2) 2 := by
    have hq : DifferentiableAt ℝ (fun s : ℝ ↦ (s ^ 2 - 2 ^ 2) / (s ^ 2 + 2 ^ 2)) 2 :=
      ((differentiableAt_id.pow 2).sub (differentiableAt_const _)).fun_div
        ((differentiableAt_id.pow 2).add (differentiableAt_const _)) (by norm_num)
    exact (Real.differentiableAt_arccos.mpr ⟨by norm_num, by norm_num⟩).comp 2 hq
  have hθ_v : DifferentiableAt ℝ (fun t_ ↦ θChart 2 t_) 2 := by
    have hq : DifferentiableAt ℝ (fun t_ : ℝ ↦ (2 ^ 2 - t_ ^ 2) / (2 ^ 2 + t_ ^ 2)) 2 :=
      ((differentiableAt_const _).sub (differentiableAt_id.pow 2)).fun_div
        ((differentiableAt_const _).add (differentiableAt_id.pow 2)) (by norm_num)
    exact (Real.differentiableAt_arccos.mpr ⟨by norm_num, by norm_num⟩).comp 2 hq
  have hθ22 : θChart 2 2 = Real.pi / 2 := by
    have hz : ((2 : ℝ) ^ 2 - 2 ^ 2) / (2 ^ 2 + 2 ^ 2) = 0 := by norm_num
    rw [show θChart 2 2 = Real.arccos (((2 : ℝ) ^ 2 - 2 ^ 2) / (2 ^ 2 + 2 ^ 2)) by rfl, hz,
      Real.arccos_zero]
  have hφ22 : φChart 2 2 = 2 := by dsimp [φChart]; norm_num
  have hjac : deriv id (φChart 2 2) * Real.cos (θChart 2 2) + deriv id (φChart 2 2) ≠ 0 := by
    rw [deriv_id, hθ22, Real.cos_pi_div_two]; norm_num
  have hU_u : (fun s ↦ geodesicCoordU id id (φChart s 2) (θChart s 2)) =ᶠ[𝓝 2] fun s ↦ s :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 2)) fun s hs ↦
      (hinv_chart s 2 hs (by norm_num)).1
  have hV_u : (fun s ↦ geodesicCoordV id (φChart s 2) (θChart s 2)) =ᶠ[𝓝 2] fun _ ↦ 2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 2)) fun s hs ↦
      (hinv_chart s 2 hs (by norm_num)).2
  have hU_v : (fun t_ ↦ geodesicCoordU id id (φChart 2 t_) (θChart 2 t_)) =ᶠ[𝓝 2] fun _ ↦ 2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 2)) fun t_ ht_ ↦
      (hinv_chart 2 t_ (by norm_num) ht_).1
  have hV_v : (fun t_ ↦ geodesicCoordV id (φChart 2 t_) (θChart 2 t_)) =ᶠ[𝓝 2] fun t_ ↦ t_ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 2)) fun t_ ht_ ↦
      (hinv_chart 2 t_ (by norm_num) ht_).2
  have hpg := psGradGeodesicTangent_eq_psGrad_chart (u₀ := id) (ρ := id) (φChart := φChart)
    (θChart := θChart) (u := 2) (v := 2) (by norm_num) hφ_u hφ_v hθ_u hθ_v
    differentiableAt_id differentiableAt_id hU_u hV_u hU_v hV_v hjac
  have hgradθ := (psGradTheta_eq_psGrad_chart (u₀ := id) (ρ := id) (φChart := φChart)
    (θChart := θChart) (u := 2) (v := 2) (by norm_num) hφ_u hφ_v hθ_u hθ_v
    differentiableAt_id differentiableAt_id hU_u hV_u hU_v hV_v hjac).2
  have huv_amb : ∀ s t_, s ∈ Set.Ioo 0 Real.pi → 1 < t_ →
      uAmb (pseudosphereR s t_) = s ∧ vAmb (pseudosphereR s t_) = t_ := by
    intro s t_ hs ht_
    have ht_pos : 0 < t_ := by linarith
    have hr : Real.sqrt (pseudosphereR s t_ 0 ^ 2 + pseudosphereR s t_ 1 ^ 2) = 1 / t_ := by
      have hsq : pseudosphereR s t_ 0 ^ 2 + pseudosphereR s t_ 1 ^ 2 = (1 / t_) ^ 2 := by
        simp only [pseudosphereR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ht_pos.ne']; exact Real.cos_sq_add_sin_sq s
      rw [hsq, Real.sqrt_sq (by positivity)]
    refine ⟨?_, ?_⟩
    · dsimp [uAmb]
      rw [hr, pseudosphereR_apply, Matrix.cons_val_zero,
        show (Real.cos s / t_) / (1 / t_) = Real.cos s by field_simp [ht_pos.ne'],
        Real.arccos_cos hs.1.le hs.2.le]
    · dsimp [vAmb]; rw [hr, one_div, inv_inv]
  have hTu : (fun s ↦ tAmb (pseudosphereR s 2)) =ᶠ[𝓝 2]
      fun s ↦ -Real.sin (θChart s 2) • psEu s + Real.cos (θChart s 2) • psEv s 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h2_pi) fun s hs ↦ by
      obtain ⟨hu_s, hv_s⟩ := huv_amb s 2 hs (by norm_num)
      dsimp only [tAmb, θAmb]
      rw [hu_s, hv_s, psAmbientEu_pseudosphereR s (by norm_num),
        psAmbientEv_pseudosphereR s (by norm_num)]
  have hTv : (fun t_ ↦ tAmb (pseudosphereR 2 t_)) =ᶠ[𝓝 2]
      fun t_ ↦ -Real.sin (θChart 2 t_) • psEu 2 + Real.cos (θChart 2 t_) • psEv 2 t_ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)) fun t_ ht_ ↦ by
      obtain ⟨hu_t, hv_t⟩ := huv_amb 2 t_ h2_pi ht_
      dsimp only [tAmb, θAmb]
      rw [hu_t, hv_t, psAmbientEu_pseudosphereR 2 ht_, psAmbientEv_pseudosphereR 2 ht_]
  have hTpu : (fun s ↦ tpAmb (pseudosphereR s 2)) =ᶠ[𝓝 2]
      fun s ↦ -Real.cos (θChart s 2) • psEu s - Real.sin (θChart s 2) • psEv s 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h2_pi) fun s hs ↦ by
      obtain ⟨hu_s, hv_s⟩ := huv_amb s 2 hs (by norm_num)
      dsimp only [tpAmb, θAmb]
      rw [hu_s, hv_s, psAmbientEu_pseudosphereR s (by norm_num),
        psAmbientEv_pseudosphereR s (by norm_num)]
  have hTpv : (fun t_ ↦ tpAmb (pseudosphereR 2 t_)) =ᶠ[𝓝 2]
      fun t_ ↦ -Real.cos (θChart 2 t_) • psEu 2 - Real.sin (θChart 2 t_) • psEv 2 t_ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)) fun t_ ht_ ↦ by
      obtain ⟨hu_t, hv_t⟩ := huv_amb 2 t_ h2_pi ht_
      dsimp only [tpAmb, θAmb]
      rw [hu_t, hv_t, psAmbientEu_pseudosphereR 2 ht_, psAmbientEv_pseudosphereR 2 ht_]
  have h0x : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have h1x : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hr2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) x :=
    (h0x.pow 2).add (h1x.pow 2)
  have hr_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) x :=
    hr2.sqrt hx'.1.ne'
  have hr_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx'.1).ne'
  have hcos2_ne : x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ -1 ∧
      x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 1 := by
    have hsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 1 / 2 := by
      have h1 : x 0 ^ 2 + x 1 ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        simp only [x, pseudosphereR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; exact Real.cos_sq_add_sin_sq 2
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsq]; simp only [x, pseudosphereR_apply, Matrix.cons_val_zero]
    have hdiv : Real.cos 2 / 2 / (1 / 2) = Real.cos 2 := by ring
    rw [hdiv]
    have hsc := Real.sin_sq_add_cos_sq 2
    have hsin2 : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi h2_pi.1 h2_pi.2
    exact ⟨fun h ↦ by rw [h] at hsc; nlinarith, fun h ↦ by rw [h] at hsc; nlinarith⟩
  have hratio_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
      q 0 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) x := by
    rw [show (fun q : Fin 3 → ℝ ↦ q 0 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) =
        fun q ↦ q 0 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹ from funext fun q ↦ div_eq_mul_inv _ _]
    exact h0x.fun_mul (hr_diff.inv hr_ne)
  have hu_diff : DifferentiableAt ℝ uAmb x :=
    DifferentiableAt.comp (g := Real.arccos) x (Real.differentiableAt_arccos.mpr hcos2_ne)
      hratio_diff
  have hv_diff : DifferentiableAt ℝ vAmb x := hr_diff.inv hr_ne
  obtain ⟨hu_x, hv_x⟩ := huv_amb 2 2 h2_pi (by norm_num)
  have hθ_diff : DifferentiableAt ℝ θAmb x := by
    have hden_x : uAmb x ^ 2 + vAmb x ^ 2 ≠ 0 := by rw [hu_x, hv_x]; norm_num
    have hq_diff : DifferentiableAt ℝ
        (fun q ↦ (uAmb q ^ 2 - vAmb q ^ 2) / (uAmb q ^ 2 + vAmb q ^ 2)) x := by
      rw [show (fun q : Fin 3 → ℝ ↦ (uAmb q ^ 2 - vAmb q ^ 2) / (uAmb q ^ 2 + vAmb q ^ 2)) =
          fun q ↦ (uAmb q ^ 2 - vAmb q ^ 2) * (uAmb q ^ 2 + vAmb q ^ 2)⁻¹ from
        funext fun q ↦ div_eq_mul_inv _ _]
      exact ((hu_diff.pow 2).sub (hv_diff.pow 2)).fun_mul
        (((hu_diff.pow 2).add (hv_diff.pow 2)).inv hden_x)
    have hq_val : (uAmb x ^ 2 - vAmb x ^ 2) / (uAmb x ^ 2 + vAmb x ^ 2) = 0 := by
      rw [hu_x, hv_x]; norm_num
    exact DifferentiableAt.comp (g := Real.arccos) x
      (Real.differentiableAt_arccos.mpr ⟨by rw [hq_val]; norm_num, by rw [hq_val]; norm_num⟩)
      hq_diff
  obtain ⟨heu_cd, hev_cd, _⟩ := contDiffAt_psAmbientFrame hx
  have ht_diff : DifferentiableAt ℝ tAmb x :=
    ((hθ_diff.sin.neg).smul (heu_cd.differentiableAt (by norm_num))).add
      ((hθ_diff.cos).smul (hev_cd.differentiableAt (by norm_num)))
  have htp_diff : DifferentiableAt ℝ tpAmb x :=
    ((hθ_diff.cos.neg).smul (heu_cd.differentiableAt (by norm_num))).sub
      ((hθ_diff.sin).smul (hev_cd.differentiableAt (by norm_num)))
  have ht_x : tAmb x = -Real.sin (Real.pi / 2) • psEu 2 + Real.cos (Real.pi / 2) • psEv 2 2 := by
    dsimp [tAmb, θAmb]
    rw [hu_x, hv_x, hθ22, psAmbientEu_pseudosphereR 2 (by norm_num),
      psAmbientEv_pseudosphereR 2 (by norm_num)]
  have htp_x : tpAmb x = -Real.cos (Real.pi / 2) • psEu 2 - Real.sin (Real.pi / 2) • psEv 2 2 := by
    dsimp [tpAmb, θAmb]
    rw [hu_x, hv_x, hθ22, psAmbientEu_pseudosphereR 2 (by norm_num),
      psAmbientEv_pseudosphereR 2 (by norm_num)]
  have hν_x : psAmbientNormal x = psNormal 2 2 := psAmbientNormal_pseudosphereR 2 (by norm_num)
  have hθ_chart_val : psGradTheta 2 2 1 1 (Real.pi / 2) = -psEu 2 + psEv 2 2 := by
    simp [psGradTheta_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hc_eq : psEu 2 + psGradTheta 2 2 1 1 (Real.pi / 2) = (-1 : ℝ) • tpAmb x := by
    rw [htp_x, hθ_chart_val, Real.cos_pi_div_two, Real.sin_pi_div_two]; module
  have hd1_eq : (Real.sqrt (2 ^ 2 - 1) * Real.sin (Real.pi / 2)) • psEu 2 +
      (Real.cos (Real.pi / 2) / Real.sqrt (2 ^ 2 - 1)) • psEv 2 2 = d_hat₁ := by
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; simp [d_hat₁]
  have hgrad_e₁ : dirVecSurfaceGrad (psAmbientNormal x) tAmb x =
      Matrix.vecMulVec (tpAmb x) ((-1 : ℝ) • tpAmb x) +
        Matrix.vecMulVec (psAmbientNormal x) d_hat₁ := by
    rw [hν_x, dirVecSurfaceGrad_eq_psGrad (f := fun s t_ ↦
        -Real.sin (θChart s t_) • psEu s + Real.cos (θChart s t_) • psEv s t_)
        (by norm_num) ht_diff hTu hTv,
      hpg, deriv_id, hθ22, psGradGeodesicTangent_eq_gliding_loc (by norm_num), ← htp_x,
      hc_eq, hd1_eq]
  have hgrad_e₂ : dirVecSurfaceGrad (psAmbientNormal x) tpAmb x =
      -Matrix.vecMulVec (tAmb x) ((-1 : ℝ) • tpAmb x) +
        Matrix.vecMulVec (psAmbientNormal x) d_hat₂ := by
    rw [hν_x, dirVecSurfaceGrad_eq_psGrad (f := fun s t_ ↦
        -Real.cos (θChart s t_) • psEu s - Real.sin (θChart s t_) • psEv s t_)
        (by norm_num) htp_diff hTpu hTpv]
    set θu := deriv (fun s ↦ θChart s 2) 2
    set θv := deriv (fun t_ ↦ θChart 2 t_) 2
    have hdu : deriv (fun s ↦ -Real.cos (θChart s 2) • psEu s -
        Real.sin (θChart s 2) • psEv s 2) 2 = θu • psEu 2 - deriv (fun s ↦ psEv s 2) 2 := by
      have hc1 : HasDerivAt (fun s ↦ -Real.cos (θChart s 2)) θu 2 := by
        convert (hθ_u.hasDerivAt.cos).neg using 1
        simp [θu, hθ22, Real.sin_pi_div_two]
      have hs1 : HasDerivAt (fun s ↦ Real.sin (θChart s 2)) 0 2 := by
        convert hθ_u.hasDerivAt.sin using 1
        simp [hθ22, Real.cos_pi_div_two]
      have ht1 := hc1.smul (differentiableAt_psEu_loc 2).hasDerivAt
      have ht2 := hs1.smul (differentiableAt_u_psEv_loc 2 2).hasDerivAt
      change deriv (((fun s ↦ -Real.cos (θChart s 2)) • psEu) -
        ((fun s ↦ Real.sin (θChart s 2)) • fun s ↦ psEv s 2)) 2 = _
      rw [(ht1.sub ht2).deriv, hθ22, Real.cos_pi_div_two, Real.sin_pi_div_two]
      module
    have hdv : deriv (fun t_ ↦ -Real.cos (θChart 2 t_) • psEu 2 -
        Real.sin (θChart 2 t_) • psEv 2 t_) 2 =
        θv • psEu 2 - deriv (fun t_ ↦ psEv 2 t_) 2 := by
      have hc2 : HasDerivAt (fun t_ ↦ -Real.cos (θChart 2 t_)) θv 2 := by
        convert (hθ_v.hasDerivAt.cos).neg using 1
        simp [θv, hθ22, Real.sin_pi_div_two]
      have hs2 : HasDerivAt (fun t_ ↦ Real.sin (θChart 2 t_)) 0 2 := by
        convert hθ_v.hasDerivAt.sin using 1
        simp [hθ22, Real.cos_pi_div_two]
      have ht1 := hc2.smul (hasDerivAt_const 2 (psEu 2))
      have ht2 := hs2.smul (differentiableAt_v_psEv_loc 2 (by norm_num)).hasDerivAt
      change deriv (((fun t_ ↦ -Real.cos (θChart 2 t_)) • fun _ ↦ psEu 2) -
        ((fun t_ ↦ Real.sin (θChart 2 t_)) • fun t_ ↦ psEv 2 t_)) 2 = _
      rw [(ht1.sub ht2).deriv, hθ22, Real.cos_pi_div_two, Real.sin_pi_div_two]
      module
    have hcomb : (2 * θu) • psEu 2 + (2 * θv) • psEv 2 2 = -psEu 2 + psEv 2 2 := by
      rw [hgradθ, deriv_id, hθ22, hθ_chart_val]
    have hgrad_ev := psGrad_psEv 2 (by norm_num : (1 : ℝ) < 2)
    rw [ht_x, htp_x, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i j
    have hcj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcj
    have hev_ij := congrFun (congrFun hgrad_ev i) j
    simp only [psGrad_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul] at hev_ij
    simp only [psGrad_apply, hdu, hdv, Matrix.add_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d_hat₂]
    linear_combination psEu 2 i * hcj - hev_ij
  have hgrad_ν : weingartenMap psAmbientNormal x =
      -Matrix.vecMulVec (tAmb x) d_hat₁ - Matrix.vecMulVec (tpAmb x) d_hat₂ := by
    have hgl_amb := (hasGlidingLaws_psAmbientFrame hx).2.2.1
    rw [hgl_amb, psAmbientEu_pseudosphereR 2 (by norm_num),
      psAmbientEv_pseudosphereR 2 (by norm_num),
      psAmbientCurvU_pseudosphereR 2 (by norm_num),
      psAmbientCurvV_pseudosphereR 2 (by norm_num),
      psCurvConnectorU_def, psCurvConnectorV_def, ht_x, htp_x,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ext i j
    simp [d_hat₁, d_hat₂]
  have hf_ps := isOrientedSurfaceFrame_psFrame 2 (by norm_num : (1 : ℝ) < 2)
  have hν_diff : DifferentiableAt ℝ psAmbientNormal x :=
    (contDiffAt_psAmbientFrame hx).2.2.differentiableAt (by norm_num)
  have hg : HasGlidingLaws tAmb tpAmb psAmbientNormal ((-1 : ℝ) • tpAmb x) d_hat₁ d_hat₂ x := by
    refine ⟨?_, ?_, ?_, hgrad_e₁, hgrad_e₂, hgrad_ν, ht_diff, htp_diff, hν_diff⟩
    · rw [hν_x, htp_x, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simpa using hf_ps.tang_e₂
    · rw [hν_x]; exact hf_ps.tang_e₁.smul _
    · rw [hν_x]; exact hf_ps.tang_e₂.smul _
  have hn_ev : nAmb =ᶠ[𝓝 x]
      fun y ↦ (-1 : ℝ) • (Real.cos α • tAmb y - Real.sin α • tpAmb y) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hnp_ev : npAmb =ᶠ[𝓝 x]
      fun y ↦ (-1 : ℝ) • (Real.sin α • tAmb y + Real.cos α • tpAmb y) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  obtain ⟨hf_n, hdivs, hcurls⟩ := pseudosphere_uniform_director_splay_bend
    (u := 2) (v := 2) (θ := Real.pi / 2) (sgn := -1) (α := α)
    (by norm_num) (Or.inr rfl) ht_x htp_x hν_x hg ht_diff htp_diff hn_ev hnp_ev
  rw [← hν_x] at hf_n hdivs hcurls
  have hjac1 : (1 : ℝ) * Real.cos (Real.pi / 2) + 1 ≠ 0 := by
    rw [Real.cos_pi_div_two]; norm_num
  have hgeo_tan : dotProduct (tpAmb x)
      (psGradGeodesicTangent 2 2 1 1 (Real.pi / 2) *ᵥ tAmb x) = 0 := by
    rw [ht_x, htp_x]
    exact dotProduct_conormal_psGradGeodesicTangent_tangent (u := 2) (v := 2) (by norm_num) hjac1
  have hgeo_con : dotProduct (tpAmb x)
      (psGradGeodesicTangent 2 2 1 1 (Real.pi / 2) *ᵥ tpAmb x) = -1 := by
    rw [htp_x, dotProduct_conormal_psGradGeodesicTangent_conormal (u := 2) (v := 2)
      (by norm_num) hjac1, Real.cos_pi_div_two]
    norm_num
  have hn_diff : DifferentiableAt ℝ nAmb x :=
    ((ht_diff.const_smul (Real.cos α)).sub (htp_diff.const_smul (Real.sin α))).const_smul
      (-1 : ℝ)
  have hnp_diff : DifferentiableAt ℝ npAmb x :=
    ((ht_diff.const_smul (Real.sin α)).add (htp_diff.const_smul (Real.cos α))).const_smul
      (-1 : ℝ)
  refine ⟨tAmb, tpAmb, nAmb, npAmb, psAmbientNormal, φChart, θChart, d_hat₁, d_hat₂,
    hx, ?_, ?_, ?_, hφ22, hθ22, hφ_u, hφ_v, hθ_u, hθ_v, hinv_chart, hpg,
    ht_x.trans (psGeodesicTangent_def 2 2 (Real.pi / 2)).symm,
    htp_x.trans (psGeodesicNormal_def 2 2 (Real.pi / 2)).symm, hν_x,
    rfl, rfl, ht_diff, htp_diff, hn_diff, hnp_diff, hν_diff,
    hgeo_tan, hgeo_con, hg, hf_n, hdivs, hcurls⟩
  · simp [Real.cos_pi_div_two]
  · simp [Real.sin_pi_div_two]
  · simp [Real.sin_pi_div_two]

end EndToEndPseudosphereWitnesses

end Papers.arxiv_2505_06037
