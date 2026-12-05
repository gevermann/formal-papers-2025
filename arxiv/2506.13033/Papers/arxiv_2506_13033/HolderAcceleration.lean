module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.HolderAccelerationAdaptive
public import Papers.arxiv_2506_13033.LocalAcceleration

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Local Acceleration of Adaptive NAG-Free under Hölder-Continuous Hessian (`γ > 1`)

Re-exports the locally Hölder-smooth Hessian local acceleration results from
`HolderAccelerationAdaptive` (and transitively `HolderAccelerationThm`, `HolderAccelerationBase`,
`HolderPerturbedLyapunov`, `HolderReachNeighborhood`) and establishes the concrete non-quadratic
joint non-vacuity witness and standalone hypothesis witnesses under standard Lean axioms:

- `nonQuadExample_satisfiesEigenvalueSeparation`: concrete witness showing
  `SatisfiesEigenvalueSeparation` holds for `nonQuadExample` with `nagFreeAdaptiveM` starting
  from `EuclideanSpace.single (0 : Fin 2) (1 : ℝ)`.
- `nonQuadExample_satisfiesInitialModeBound`: concrete witness showing `SatisfiesInitialModeBound`
  holds for `nonQuadExample` at `EuclideanSpace.single (0 : Fin 2) (1 : ℝ)`.
- `nonQuadExample_local_acceleration_v3_witness`: concrete non-quadratic joint non-vacuity
  witness instantiating `nagFreeAdaptive_local_acceleration` in `\mathcal{S}(6, 1)`.
-/

namespace Papers.arxiv_2506_13033

open Set

public section

private lemma gradient_nonQuadExample (x : EuclideanSpace ℝ (Fin 2)) :
    gradient nonQuadExample x =
      x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (5 * x 1 + Real.sin (x 1) / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let g : EuclideanSpace ℝ (Fin 2) :=
    x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (5 * x 1 + Real.sin (x 1) / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hf0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (z 0) ^ 2) (x 0 • p0) x := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2) ((2 * x 0) • p0) x := by
      simpa [p0, smul_smul, mul_comm] using (p0.hasFDerivAt (x := x)).pow 2
    simpa [smul_smul] using h1.const_mul (1 / 2 : ℝ)
  have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 5 / 2 * (z 1) ^ 2)
      ((5 * x 1) • p1) x := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) ((2 * x 1) • p1) x := by
      simpa [p1, smul_smul, mul_comm] using (p1.hasFDerivAt (x := x)).pow 2
    convert h1.const_mul (5 / 2 : ℝ) using 1
    rw [smul_smul]
    congr 1
    ring
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (z 1)) / 2)
      ((Real.sin (x 1) / 2) • p1) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) / 2) (Real.sin (x 1) / 2) (x 1) := by
      have h1 := ((hasDerivAt_const (x 1) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 1))).div_const 2
      exact h1.congr_deriv (by ring)
    exact hd.comp_hasFDerivAt x p1.hasFDerivAt
  have hfun : nonQuadExample = fun z : EuclideanSpace ℝ (Fin 2) ↦
      1 / 2 * (z 0) ^ 2 + 5 / 2 * (z 1) ^ 2 + (1 - Real.cos (z 1)) / 2 := by
    funext z; exact nonQuadExample_apply z
  have hfd : HasFDerivAt nonQuadExample (x 0 • p0 + (5 * x 1 + Real.sin (x 1) / 2) • p1) x := by
    rw [hfun]
    convert (hf0.add hf1).add hf2 using 1
    ext h
    simp [add_smul]
    ring
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g =
      x 0 • p0 + (5 * x 1 + Real.sin (x 1) / 2) • p1 := by
    ext h
    simp [g, p0, p1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      conj_trivial]
  rw [← hdual] at hfd
  exact ((hasGradientAt_iff_hasFDerivAt).mpr hfd).gradient

private lemma hessianOp_nonQuadExample_single0 :
    hessianOp nonQuadExample 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hg : gradient nonQuadExample = fun z : EuclideanSpace ℝ (Fin 2) ↦
      z 0 • e0 + (5 * z 1 + Real.sin (z 1) / 2) • e1 := by
    funext z; exact gradient_nonQuadExample z
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 • e0) (p0.smulRight e0) 0 :=
    p0.hasFDerivAt.smul_const e0
  have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 1) / 2)
      ((Real.cos 0 / 2) • p1) 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sin u / 2) (Real.cos 0 / 2) 0 :=
      (Real.hasDerivAt_sin (0 : ℝ)).div_const 2
    exact hd.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) p1.hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (5 * z 1 + Real.sin (z 1) / 2) • e1)
      (((5 : ℝ) • p1 + (Real.cos 0 / 2) • p1).smulRight e1) 0 :=
    ((p1.hasFDerivAt.const_mul 5).add hs).smul_const e1
  have hfd : HasFDerivAt (gradient nonQuadExample)
      (p0.smulRight e0 + (((5 : ℝ) • p1 + (Real.cos 0 / 2) • p1).smulRight e1)) 0 := by
    rw [hg]; exact h0.add h1
  rw [hessianOp_def, hfd.fderiv]
  ext i
  fin_cases i <;> simp [p0, p1, e0, e1]

private lemma norm_single0_eq_one : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

private lemma nonQuadExample_hasInitialModeBound_single0 (c : ℝ) (hc : 0 < c) :
    HasInitialModeBound 1 nonQuadExample (minimizer nonQuadExample)
      (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hf := isSmoothStronglyConvex_nonQuadExample
  have hH := hasLocallyLipschitzHessianAt_nonQuadExample.to_hasLocallyHolderHessianAt
  have hmin := minimizer_nonQuadExample
  have heig := hessianEigenvalues_nonQuadExample
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx₀_norm : ‖c • e0‖ = c := by
    rw [norm_smul, norm_single0_eq_one, Real.norm_of_nonneg (le_of_lt hc), mul_one]
  have hSym : (hessianOp nonQuadExample 0).toLinearMap.IsSymmetric :=
    isSymmetric_hessianOp hf.differentiable (by rw [← hmin]; exact hH.differentiableAt_grad)
  have he0_coord1 : eigenCoord nonQuadExample 0 e0 1 = 0 := by
    have h1 := eigenCoord_hessianOp hSym e0 1
    rw [hessianOp_nonQuadExample_single0, heig.2] at h1
    linarith
  have he0_coord0_sq : eigenCoord nonQuadExample 0 e0 0 ^ 2 = 1 := by
    have hsum := sum_eigenCoord_sq_eq_norm_sq nonQuadExample 0 e0
    rw [Fin.sum_univ_two, he0_coord1, norm_single0_eq_one] at hsum
    linarith
  rw [hasInitialModeBound_def, hmin, sub_zero, hx₀_norm, one_mul]
  refine ⟨one_pos, ?_⟩
  rw [eigenCoord_smul_eq, mul_pow, he0_coord0_sq, mul_one]

private lemma nonQuadExample_hasEigenvalueSeparation_single0 (c : ℝ) (hc : 0 < c) :
    HasEigenvalueSeparation (1 / 6) 6 1 nonQuadExample (minimizer nonQuadExample)
      (nagFreeAdaptiveM nonQuadExample 2 2
        (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 7) := by
  have hf := isSmoothStronglyConvex_nonQuadExample
  have hmin := minimizer_nonQuadExample
  have heig := hessianEigenvalues_nonQuadExample
  have hδLam : (1 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set x₀ : EuclideanSpace ℝ (Fin 2) := c • e0
  have hgrad_line : ∀ s : ℝ, gradient nonQuadExample (s • e0) = s • e0 := by
    intro s
    rw [gradient_nonQuadExample]
    ext i
    fin_cases i <;> simp [e0]
  have hx_line : ∀ t : ℕ, ∃ a b : ℝ,
      nagFreeGeomX nonQuadExample 7 2 x₀ 7 t = a • e0 ∧
      nagFreeGeomY nonQuadExample 7 2 x₀ 7 t = b • e0 := by
    intro t
    induction t with
    | zero =>
      exact ⟨c, c, by rw [nagFreeGeomX_zero], by rw [nagFreeGeomY_zero]⟩
    | succ t ih =>
      rcases ih with ⟨a, b, hax, hby⟩
      have hy_next : nagFreeGeomY nonQuadExample 7 2 x₀ 7 (t + 1) = (a - a / 7) • e0 := by
        rw [nagFreeGeomY_succ, hax, nagFreeDescentStep_def, hgrad_line, smul_smul, ← sub_smul]
        congr 1; ring
      refine ⟨(a - a / 7) +
        nagFreeMomentum 7 (nagFreeGeomM nonQuadExample 7 2 x₀ 7 t) * ((a - a / 7) - b),
        a - a / 7, ?_, hy_next⟩
      rw [nagFreeGeomX_succ, hy_next, hby, nagFreeExtrapStep_def, ← sub_smul, smul_smul, ← add_smul]
  have hcurv_line : ∀ s₁ s₂ : ℝ, s₁ ≠ s₂ →
      effectiveCurvature nonQuadExample (s₁ • e0) (s₂ • e0) = 1 := by
    intro s₁ s₂ hs
    rw [effectiveCurvature_def, hgrad_line, hgrad_line, ← sub_smul, norm_smul,
      norm_single0_eq_one, mul_one, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs))]
  have hmEst_vals : ∀ t : ℕ, nagFreeAdaptiveM nonQuadExample 2 2 x₀ 7 t =
      if t = 0 then 7 else 1 := by
    have heq := fun k ↦ hf.nagFreeAdaptive_eq_nagFreeGeom_of_le 2 2 x₀ (by norm_num : (6 : ℝ) ≤ 7) k
    have hx1_eq : nagFreeGeomX nonQuadExample 7 2 x₀ 7 1 = (6 / 7 * c) • e0 := by
      rw [nagFreeGeomX_succ, nagFreeGeomY_succ, nagFreeGeomX_zero, nagFreeGeomY_zero,
        nagFreeGeomM_zero, nagFreeExtrapStep_def, nagFreeMomentum_self, zero_smul, add_zero,
        nagFreeDescentStep_def, show x₀ = c • e0 from rfl, hgrad_line, smul_smul, ← sub_smul]
      congr 1; ring
    have hx1_ne0 : nagFreeGeomX nonQuadExample 7 2 x₀ 7 1 ≠
        nagFreeGeomX nonQuadExample 7 2 x₀ 7 0 := by
      rw [hx1_eq, nagFreeGeomX_zero]
      intro h
      have h0 : ‖(6 / 7 * c) • e0 - c • e0‖ = 0 := by rw [h, sub_self, norm_zero]
      rw [← sub_smul, norm_smul, norm_single0_eq_one, mul_one, Real.norm_eq_abs, abs_eq_zero] at h0
      linarith
    have hm1_eq : nagFreeGeomM nonQuadExample 7 2 x₀ 7 1 = 1 := by
      rw [nagFreeGeomM_succ]
      simp only [hx1_ne0, ↓reduceIte]
      rw [hx1_eq, nagFreeGeomX_zero, nagFreeGeomM_zero, hcurv_line (6 / 7 * c) c (by linarith)]
      norm_num
    have hgm : ∀ k : ℕ, nagFreeGeomM nonQuadExample 7 2 x₀ 7 (k + 1) = 1 := by
      intro k
      induction k with
      | zero => exact hm1_eq
      | succ k ih =>
        rw [nagFreeGeomM_succ, ih]
        split_ifs with h1 h2
        · rfl
        · rcases hx_line (k + 2) with ⟨a₂, _, ha₂, _⟩
          rcases hx_line (k + 1) with ⟨a₁, _, ha₁, _⟩
          rw [ha₂, ha₁] at h1 h2
          have hne_a : a₂ ≠ a₁ := fun h ↦ h1 (by rw [h])
          rw [hcurv_line a₂ a₁ hne_a] at h2
          linarith
        · rfl
    intro t
    rw [(heq t).2.2.1]
    rcases t with _ | t
    · simp only [↓reduceIte, nagFreeGeomM_zero]
    · simp [hgm t]
  rw [hasEigenvalueSeparation_def, hmin]
  refine ⟨hδLam, heig.1, fun t i hi ↦ ?_⟩
  fin_cases i <;> dsimp at hi ⊢
  · rw [heig.1] at hi; linarith
  · rw [heig.2, hmEst_vals t]
    split_ifs <;> norm_num

/-- Concrete witness that `nonQuadExample` with adaptive curvature sequence
`nagFreeAdaptiveM nonQuadExample 2 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 7` satisfies
`SatisfiesEigenvalueSeparation 6 1` at `minimizer nonQuadExample`. -/
theorem nonQuadExample_satisfiesEigenvalueSeparation :
    SatisfiesEigenvalueSeparation 6 1 nonQuadExample (minimizer nonQuadExample)
      (nagFreeAdaptiveM nonQuadExample 2 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 7) := by
  rw [satisfiesEigenvalueSeparation_def]
  refine ⟨1 / 6, ?_⟩
  have h := nonQuadExample_hasEigenvalueSeparation_single0 1 one_pos
  rwa [one_smul] at h

/-- Concrete witness that `nonQuadExample` at `EuclideanSpace.single (0 : Fin 2) (1 : ℝ)`
satisfies `SatisfiesInitialModeBound` relative to `minimizer nonQuadExample`. -/
theorem nonQuadExample_satisfiesInitialModeBound :
    SatisfiesInitialModeBound nonQuadExample (minimizer nonQuadExample)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [satisfiesInitialModeBound_def]
  refine ⟨1, ?_⟩
  have h := nonQuadExample_hasInitialModeBound_single0 1 one_pos
  rwa [one_smul] at h

/-- Joint non-vacuity witness instantiating `nagFreeAdaptive_local_acceleration` on the
non-quadratic objective `nonQuadExample` with `L = 6`, `m = 1`, `L₀ = 7`, `γ = 2`, `γL = 2`. -/
theorem nonQuadExample_local_acceleration_v3_witness :
    let L : ℝ := 6
    let m : ℝ := 1
    let L₀ : ℝ := 7
    let γ : ℝ := 2
    let γL : ℝ := 2
    let f := nonQuadExample
    IsSmoothStronglyConvex L m f ∧
      ¬ IsQuadraticObjective f ∧
      4 ≤ L / m ∧ L < L₀ ∧ 1 < γ ∧ 1 < γL ∧
      HasLocallyHolderHessianAt f (minimizer f) ∧
      ∃ C > 0, ∃ ε > 0, ∃ x₀ : EuclideanSpace ℝ (Fin 2),
        x₀ ≠ minimizer f ∧
        ‖x₀ - minimizer f‖ ≤ ε ∧
        SatisfiesEigenvalueSeparation L m f (minimizer f) (nagFreeAdaptiveM f γ γL x₀ L₀) ∧
        SatisfiesInitialModeBound f (minimizer f) x₀ ∧
        ∀ t : ℕ,
          ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
            C * accRate (localAccSigmaV3 γ * (L₀ / m)) ^ t * ‖x₀ - minimizer f‖ := by
  have hf := isSmoothStronglyConvex_nonQuadExample
  have hnq := not_isQuadraticObjective_nonQuadExample
  have hH := hasLocallyLipschitzHessianAt_nonQuadExample.to_hasLocallyHolderHessianAt
  have hmin := minimizer_nonQuadExample
  have hδLam : (1 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨C, hC, ε, hε, hacc⟩ :=
    nagFreeAdaptive_local_acceleration hf hH (L₀ := 7) (γ := 2) (γL := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδLam (by norm_num : (0 : ℝ) < 1)
  set c := min ε 1
  have hc_pos : 0 < c := lt_min hε one_pos
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set x₀ : EuclideanSpace ℝ (Fin 2) := c • e0
  have hx₀_norm : ‖x₀‖ = c := by
    rw [norm_smul, norm_single0_eq_one, Real.norm_of_nonneg (le_of_lt hc_pos), mul_one]
  have hx₀_ne : x₀ ≠ minimizer nonQuadExample := by
    rw [hmin]
    intro h
    have h0 : ‖x₀‖ = 0 := by rw [h, norm_zero]
    linarith
  have hx₀_eps : ‖x₀ - minimizer nonQuadExample‖ ≤ ε := by
    rw [hmin, sub_zero, hx₀_norm]
    exact min_le_left _ _
  have hinit1 : HasInitialModeBound 1 nonQuadExample (minimizer nonQuadExample) x₀ :=
    nonQuadExample_hasInitialModeBound_single0 c hc_pos
  have hsep : HasEigenvalueSeparation (1 / 6) 6 1 nonQuadExample (minimizer nonQuadExample)
      (nagFreeAdaptiveM nonQuadExample 2 2 x₀ 7) :=
    nonQuadExample_hasEigenvalueSeparation_single0 c hc_pos
  have hsep_sat : SatisfiesEigenvalueSeparation 6 1 nonQuadExample (minimizer nonQuadExample)
      (nagFreeAdaptiveM nonQuadExample 2 2 x₀ 7) := by
    rw [satisfiesEigenvalueSeparation_def]; exact ⟨1 / 6, hsep⟩
  have hinit_sat : SatisfiesInitialModeBound nonQuadExample (minimizer nonQuadExample) x₀ := by
    rw [satisfiesInitialModeBound_def]; exact ⟨1, hinit1⟩
  refine ⟨hf, hnq, by norm_num, by norm_num, by norm_num, by norm_num, hH,
    C, hC, ε, hε, x₀, hx₀_ne, hx₀_eps, hsep_sat, hinit_sat, hacc x₀ hsep hinit1 hx₀_eps⟩

end

end Papers.arxiv_2506_13033
