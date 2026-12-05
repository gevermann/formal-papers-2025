module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_18461.ConjugatedManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# $C^1$ Regularity of the Inertial Manifold (Step 5 of Theorems 4.1 & 4.2)

Formalizes Step 5 of Theorems 4.1 and 4.2 of Wu and Shu (`arXiv:2511.18461v1`): `ContDiff ℝ 1`
regularity of `lpFixedPointWeighted`, `lpGraphMap`, and `conjGraphMap` when $F \in C^1$,
together with `(3-4.1)` and `(3-4.14)` (`inertial_manifolds251010.tex` lines 669–785, 829–830).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Step 5 (lines 669–785, 829–830): `conjDriftFDeriv`, `lpLinearOp`, `lpInitOp`,
    `hasFDerivAt_lpFixedPointWeighted`, `contDiff_lpFixedPointWeighted`, `fderiv_lpFixedPoint_eq`,
    `contDiff_lpGraphMap`, `fderiv_lpGraphMap_eq_integral`, `contDiff_conjGraphMap`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Fréchet Derivative of `conjDrift` and Mean Value Bound -/

section ConjDriftFDeriv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : DiscretePositiveOperator H} {σ L : ℝ}

/-- Fréchet derivative $D_u G(s, u) = D_u F(e^{z(s)} u)$ of `conjDrift z F s`. -/
noncomputable def conjDriftFDeriv (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H) (s : ℝ)
    (u : FractionalPowerSpace A σ) : FractionalPowerSpace A σ →L[ℝ] H :=
  fderiv ℝ F (Real.exp (z s) • u)

lemma conjDriftFDeriv_def (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H) (s : ℝ)
    (u : FractionalPowerSpace A σ) :
    conjDriftFDeriv z F s u = fderiv ℝ F (Real.exp (z s) • u) := by rfl

theorem hasFDerivAt_conjDrift {F : FractionalPowerSpace A σ → H} (hF_diff : Differentiable ℝ F)
    (z : ℝ → ℝ) (s : ℝ) (u : FractionalPowerSpace A σ) :
    HasFDerivAt (conjDrift z F s) (conjDriftFDeriv z F s u) u := by
  have hd := ((hF_diff _).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul
    (Real.exp (z s)))).const_smul (Real.exp (-z s))
  refine (show conjDrift z F s = _ from funext (conjDrift_def z F s)) ▸ hd.congr_fderiv ?_
  ext h; simp [conjDriftFDeriv_def, smul_smul, ← Real.exp_add]

theorem norm_fderiv_le_of_isNonlinearDrift {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (u : FractionalPowerSpace A σ) : ‖fderiv ℝ F u‖ ≤ L :=
  norm_fderiv_le_of_lipschitz ℝ hF.lipschitzWith

theorem norm_conjDriftFDeriv_le {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (z : ℝ → ℝ) (s : ℝ) (u : FractionalPowerSpace A σ) :
    ‖conjDriftFDeriv z F s u‖ ≤ L := norm_fderiv_le_of_isNonlinearDrift hF _

theorem continuous_conjDriftFDeriv {F : FractionalPowerSpace A σ → H} (hFC1 : ContDiff ℝ 1 F)
    (z : ℝ → ℝ) (s : ℝ) : Continuous (conjDriftFDeriv z F s) :=
  (hFC1.continuous_fderiv one_ne_zero).comp (continuous_const_smul (Real.exp (z s)))

theorem norm_conjDrift_sub_sub_conjDriftFDeriv_le_two_mul {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (z : ℝ → ℝ) (s : ℝ) (u₁ u₀ : FractionalPowerSpace A σ) :
    ‖conjDrift z F s u₁ - conjDrift z F s u₀ - conjDriftFDeriv z F s u₀ (u₁ - u₀)‖ ≤
      (2 * L) * ‖u₁ - u₀‖ :=
  (norm_sub_le _ _).trans ((add_le_add ((hF.conjDrift z s).lipschitz u₁ u₀)
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_conjDriftFDeriv_le hF z s u₀) _)).trans_eq
    (by ring))

theorem norm_conjDrift_sub_sub_conjDriftFDeriv_le {F : FractionalPowerSpace A σ → H}
    (hF_diff : Differentiable ℝ F) (z : ℝ → ℝ) (s : ℝ) {u₀ u₁ : FractionalPowerSpace A σ}
    {ε : ℝ} (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖conjDriftFDeriv z F s (u₀ + τ • (u₁ - u₀)) - conjDriftFDeriv z F s u₀‖ ≤ ε) :
    ‖conjDrift z F s u₁ - conjDrift z F s u₀ - conjDriftFDeriv z F s u₀ (u₁ - u₀)‖ ≤
      ε * ‖u₁ - u₀‖ :=
  (convex_segment u₀ u₁).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ ↦ (hasFDerivAt_conjDrift hF_diff z s x).hasFDerivWithinAt)
    (fun x hx ↦ by
      rcases hx with ⟨a, b, _, hb, _, rfl⟩
      have heq : a • u₀ + b • u₁ = u₀ + b • (u₁ - u₀) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
      exact heq ▸ hε b ⟨hb, by linarith⟩)
    (left_mem_segment ℝ u₀ u₁) (right_mem_segment ℝ u₀ u₁)
end ConjDriftFDeriv

/-! ### 2. Linearized Operator $\mathcal{G}_{\beta, u_*}$ and Initial Map $\mathcal{S}_\beta$ -/

section LinearOperator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section LinDrift
variable {A : DiscretePositiveOperator H} {σ L : ℝ}

/-- Clamped linearized weighted drift $s \mapsto D_u G(s, u_*(s)) v(s)$ on $\mathbb{R}$. -/
noncomputable def linWeightedDrift (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_star v : BackCurveSpace A σ) (s : ℝ) : H :=
  conjDriftFDeriv z F s (fromWeightedBack β z u_star (min s 0)) (v ⟨min s 0, min_le_right s 0⟩)

lemma linWeightedDrift_def (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_star v : BackCurveSpace A σ) (s : ℝ) : linWeightedDrift β z F u_star v s =
      conjDriftFDeriv z F s (fromWeightedBack β z u_star (min s 0))
        (v ⟨min s 0, min_le_right s 0⟩) := by rfl
lemma linWeightedDrift_of_nonpos (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_star v : BackCurveSpace A σ) {s : ℝ} (hs : s ≤ 0) : linWeightedDrift β z F u_star v s =
      conjDriftFDeriv z F s (fromWeightedBack β z u_star s) (v ⟨s, hs⟩) := by
  simp [linWeightedDrift_def, min_eq_left hs]
lemma linWeightedDrift_add (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_star v₁ v₂ : BackCurveSpace A σ) (s : ℝ) : linWeightedDrift β z F u_star (v₁ + v₂) s =
      linWeightedDrift β z F u_star v₁ s + linWeightedDrift β z F u_star v₂ s := by
  simp [linWeightedDrift_def, map_add]
lemma linWeightedDrift_smul (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_star : BackCurveSpace A σ) (c : ℝ) (v : BackCurveSpace A σ) (s : ℝ) :
    linWeightedDrift β z F u_star (c • v) s = c • linWeightedDrift β z F u_star v s := by
  simp [linWeightedDrift_def, map_smul]

theorem aestronglyMeasurable_linWeightedDrift {F : FractionalPowerSpace A σ → H}
    (hFC1 : ContDiff ℝ 1 F) (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    (u_star v : BackCurveSpace A σ) :
    AEStronglyMeasurable (linWeightedDrift β z F u_star v) volume :=
  let hsub : Continuous fun s : ℝ ↦ (⟨min s 0, min_le_right s 0⟩ : Set.Iic (0 : ℝ)) :=
    Continuous.subtype_mk (continuous_id.min continuous_const) _
  have hcont : Continuous (fun s : Set.Iic (0 : ℝ) ↦ fromWeightedBack β z u_star s.1) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_fromWeightedBack β hz u_star)
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (((hFC1.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
      ((Real.continuous_exp.comp_aestronglyMeasurable hz.aestronglyMeasurable).smul
        (hcont.comp hsub).aestronglyMeasurable)).prodMk
      (v.continuous.comp hsub).aestronglyMeasurable)

theorem norm_linWeightedDrift_le {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (β : ℝ) (z : ℝ → ℝ) (u_star v : BackCurveSpace A σ) (s : ℝ) :
    ‖linWeightedDrift β z F u_star v s‖ ≤ L * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_conjDriftFDeriv_le hF z s _)
    (v.norm_coe_le_norm _) (norm_nonneg _) hF.L_pos.le)
end LinDrift

theorem norm_oneSub_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) {μ' : ℝ} (hT : ‖T‖ ≤ μ') (hμ' : μ' < 1) :
    ‖(↑((Units.oneSub T (hT.trans_lt hμ'))⁻¹) : E →L[ℝ] E)‖ ≤ (1 - μ')⁻¹ := by
  set U := Units.oneSub T (hT.trans_lt hμ'); have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1μ.le) fun v ↦ ?_
  have hid : (↑(U⁻¹) : E →L[ℝ] E) v - T ((↑(U⁻¹) : E →L[ℝ] E) v) = v := by
    simpa [U, Units.val_oneSub, ContinuousLinearMap.mul_def] using congrArg (· v) U.val_inv
  have h1 : (1 - μ') * ‖(↑(U⁻¹) : E →L[ℝ] E) v‖ ≤ ‖v‖ := by
    nlinarith [norm_nonneg ((↑(U⁻¹) : E →L[ℝ] E) v), mul_le_mul_of_nonneg_right hT
      (norm_nonneg ((↑(U⁻¹) : E →L[ℝ] E) v)), (congrArg norm (eq_add_of_sub_eq hid)).trans_le
        ((norm_add_le _ _).trans (add_le_add le_rfl (T.le_opNorm _)))]
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1μ.le)).trans_eq' (by field_simp [h1μ.ne'])

section LinOps
variable (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}

private noncomputable abbrev lpSum (σ : ℝ) (N : ℕ) (β : ℝ) (g : ℝ → H) (t : ℝ) :
    FractionalPowerSpace A σ := lowModeBackIntegral A σ N β g t + highModeIntegral A σ N β g t
private lemma lpSum_add (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {β : ℝ} (hβ : β < A.eig N)
    (t : ℝ) {g₁ g₂ : ℝ → H} {M₁ M₂ : ℝ} (hm₁ : AEStronglyMeasurable g₁ volume)
    (hb₁ : ∀ s, ‖g₁ s‖ ≤ M₁) (hm₂ : AEStronglyMeasurable g₂ volume) (hb₂ : ∀ s, ‖g₂ s‖ ≤ M₂) :
    lpSum A σ N β g₁ t + lpSum A σ N β g₂ t = lpSum A σ N β (fun s ↦ g₁ s + g₂ s) t := by
  simp only [lpSum, lowModeBackIntegral_def, highModeIntegral_def, map_add, smul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_lowIntegrand A hN hσ0 β t hm₁ hb₁ 0 t)
      (intervalIntegrable_lowIntegrand A hN hσ0 β t hm₂ hb₂ 0 t), integral_add
      (integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hm₁ hb₁)
      (integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hm₂ hb₂)]; abel
private lemma lpSum_sub (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {β : ℝ} (hβ : β < A.eig N)
    (t : ℝ) {g₁ g₂ : ℝ → H} {M₁ M₂ : ℝ} (hm₁ : AEStronglyMeasurable g₁ volume)
    (hb₁ : ∀ s, ‖g₁ s‖ ≤ M₁) (hm₂ : AEStronglyMeasurable g₂ volume) (hb₂ : ∀ s, ‖g₂ s‖ ≤ M₂) :
    lpSum A σ N β g₁ t - lpSum A σ N β g₂ t = lpSum A σ N β (fun s ↦ g₁ s - g₂ s) t := by
  simp only [lpSum, lowModeBackIntegral_def, highModeIntegral_def, map_sub, smul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_lowIntegrand A hN hσ0 β t hm₁ hb₁ 0 t)
      (intervalIntegrable_lowIntegrand A hN hσ0 β t hm₂ hb₂ 0 t), integral_sub
      (integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hm₁ hb₁)
      (integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hm₂ hb₂)]; abel
private lemma norm_lpSum_le (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L) {β t : ℝ}
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (ht : t ≤ 0) {g : ℝ → H}
    (hg_m : AEStronglyMeasurable g volume) {C : ℝ} (hg_b : ∀ s, ‖g s‖ ≤ L * C) :
    ‖lpSum A σ N β g t‖ ≤ lpContractionConst A σ L N β * C :=
  (norm_add_le _ _).trans ((add_le_add (norm_lowModeBackIntegral_le A hN hF.σ_nonneg hβ.1 hg_m hg_b
    ht) (norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b t)).trans_eq
    (by rw [lpContractionConst_def]; ring))

/-- Bounded linear Lyapunov–Perron operator $\mathcal{G}_{\beta, u_*}$ on `BackCurveSpace A σ`. -/
noncomputable def lpLinearOp (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) {β : ℝ}
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (u_star : BackCurveSpace A σ) :
    BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ :=
  let hm := aestronglyMeasurable_linWeightedDrift hFC1 β hz u_star
  let hb := norm_linWeightedDrift_le hF β z u_star
  LinearMap.mkContinuous
    { toFun := fun v ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Set.Iic (0 : ℝ) ↦ lpSum A σ N β (linWeightedDrift β z F u_star v) t.1)
        (((continuous_lowModeBackIntegral A hN hF.σ_nonneg β (hm v) (hb v)).add
          (continuous_highModeIntegral A N hF.σ_nonneg hF.σ_lt_one hβ.2 (hm v) (hb v))).comp
          continuous_subtype_val) (lpContractionConst A σ L N β * ‖v‖)
        fun ⟨_, ht⟩ ↦ norm_lpSum_le A hN hF hβ ht (hm v) (hb v)
      map_add' := fun v₁ v₂ ↦ by
        ext ⟨t, _⟩ : 1; change lpSum A σ N β _ t = lpSum A σ N β _ t + lpSum A σ N β _ t
        rw [show linWeightedDrift β z F u_star (v₁ + v₂) = fun s ↦ _ from funext
          (linWeightedDrift_add β z F u_star v₁ v₂), ← lpSum_add A hN hF.σ_nonneg hF.σ_lt_one
          hβ.2 t (hm v₁) (hb v₁) (hm v₂) (hb v₂)]
      map_smul' := fun c v ↦ by
        ext ⟨t, _⟩ : 1; change lpSum A σ N β _ t = c • lpSum A σ N β _ t
        simp only [lpSum, lowModeBackIntegral_def, highModeIntegral_def, smul_add,
          ← intervalIntegral.integral_smul, ← integral_smul]
        refine congrArg₂ (· + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
          (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_) <;>
          rw [linWeightedDrift_smul, map_smul, smul_comm] }
    (lpContractionConst A σ L N β) fun v ↦ (BoundedContinuousFunction.norm_le (mul_nonneg
      (lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ) (norm_nonneg v))).mpr
      fun ⟨_, ht⟩ ↦ norm_lpSum_le A hN hF hβ ht (hm v) (hb v)

@[simp] theorem lpLinearOp_apply (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hFC1 : ContDiff ℝ 1 F) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) {β : ℝ}
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (u_star v : BackCurveSpace A σ)
    (t : Set.Iic (0 : ℝ)) : lpLinearOp A hN hF hFC1 hz hβ u_star v t =
      lowModeBackIntegral A σ N β (linWeightedDrift β z F u_star v) t.1 +
      highModeIntegral A σ N β (linWeightedDrift β z F u_star v) t.1 := by rfl
theorem norm_lpLinearOp_le (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) {β : ℝ}
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (u_star : BackCurveSpace A σ) :
    ‖lpLinearOp A hN hF hFC1 hz hβ u_star‖ ≤ lpContractionConst A σ L N β := by
  dsimp only [lpLinearOp]; exact LinearMap.mkContinuous_norm_le _
    (lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ) _

/-- Weighted initial-value operator $\mathcal{S}_\beta(\xi)(t) = e^{\beta t} e^{-At} P_N \xi$. -/
noncomputable def lpInitOp (hN : 1 ≤ N) {β : ℝ} (hβ : A.eig (N - 1) < β) :
    FractionalPowerSpace A σ →L[ℝ] BackCurveSpace A σ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Set.Iic (0 : ℝ) ↦ Real.exp (β * t.1) • expNegALow A σ N t.1 h)
        ((((continuous_const.mul continuous_id).rexp).smul (continuous_expNegALow_apply A σ N
          h)).comp continuous_subtype_val) ‖h‖ fun ⟨_, ht⟩ ↦ norm_exp_mul_expNegALow_le A hN hβ ht h
      map_add' := fun h₁ h₂ ↦ by
        ext ⟨t, _⟩ : 1; change Real.exp (β * t) • expNegALow A σ N t (h₁ + h₂) = _ + _
        rw [map_add, smul_add]; rfl
      map_smul' := fun c h ↦ by
        ext ⟨t, _⟩ : 1; change Real.exp (β * t) • expNegALow A σ N t (c • h) = c • _
        rw [map_smul, smul_comm]; rfl }
    1 fun h ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ⟨_, ht⟩ ↦
      (norm_exp_mul_expNegALow_le A hN hβ ht h).trans_eq (one_mul _).symm

@[simp] theorem lpInitOp_apply (hN : 1 ≤ N) {β : ℝ} (hβ : A.eig (N - 1) < β)
    (h : FractionalPowerSpace A σ) (t : Set.Iic (0 : ℝ)) :
    lpInitOp A hN hβ h t = Real.exp (β * t.1) • expNegALow A σ N t.1 h := by rfl
theorem norm_lpInitOp_le_one (hN : 1 ≤ N) {β : ℝ} (hβ : A.eig (N - 1) < β) :
    ‖(lpInitOp A hN hβ : FractionalPowerSpace A σ →L[ℝ] BackCurveSpace A σ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
end LinOps
end LinearOperator

/-! ### 3. $C^1$ Smoothness of $\bar{u}$, $\psi$, and $\tilde{\psi}$ (Step 5) -/

section C1Smoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section ShiftedWeights
variable {μ' β₁ β₂ : ℝ} (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
  {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
  (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
  (hβle : β₂ ≤ β₁) (hcontr₁ : lpContractionConst A σ L N β₁ < 1)
  (hcontr₂ : lpContractionConst A σ L N β₂ < 1)

include hβ₂ hβle hcontr₂ in
private lemma lpFixedPointWeighted_eq_smul (ξ : FractionalPowerSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ ⟨t, ht⟩ =
      Real.exp ((β₁ - β₂) * t) • lpFixedPointWeighted A hN hF hz hβ₂ hcontr₂ ξ ⟨t, ht⟩ := by
  have hx := lpFixedPoint_eq_of_le_beta A hN hF hz hβ₂ hβ₁ hcontr₂ hcontr₁ hβle ξ ht
  simp only [lpFixedPoint_def, fromWeightedBack_of_nonpos _ z _ ht] at hx
  have h := congrArg (lpWeight β₁ z t • ·) hx.symm
  rw [smul_smul, mul_inv_cancel₀ (lpWeight_ne_zero β₁ z t), one_smul, smul_smul, lpWeight_def,
    lpWeight_def, ← Real.exp_neg, ← Real.exp_add] at h; exact h.trans (by congr 2; ring)

include hβ₂ hβle hcontr₂ in
private lemma norm_lpFixedPointWeighted_apply_sub_le (hle₂ : lpContractionConst A σ L N β₂ ≤ μ')
    (hμ'1 : μ' < 1) (ξ₁ ξ₀ : FractionalPowerSpace A σ) {s : ℝ} (hs : s ≤ 0) :
    ‖lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ₁ ⟨s, hs⟩ -
      lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ₀ ⟨s, hs⟩‖ ≤
      Real.exp ((β₁ - β₂) * s) * ((1 - μ')⁻¹ * ‖ξ₁ - ξ₀‖) := by
  rw [lpFixedPointWeighted_eq_smul A hN hF hz hβ₁ hβ₂ hβle hcontr₁ hcontr₂ ξ₁ hs,
    lpFixedPointWeighted_eq_smul A hN hF hz hβ₁ hβ₂ hβle hcontr₁ hcontr₂ ξ₀ hs, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (((_ : BackCurveSpace A σ).norm_coe_le_norm _).trans
    (norm_lpFixedPointWeighted_sub_le A hN hF hz hβ₂ hcontr₂ hle₂ hμ'1 ξ₁ ξ₀)) (Real.exp_nonneg _)

include hβ₂ hβle hcontr₂ in
/-- Shifted-weight pointwise decay bound $\|D_\xi \bar{u}(t, z, \xi) h\|_{\beta_1} \le
e^{(\beta_1 - \beta_2) t} (1 - \mu')^{-1} \|h\|$. -/
theorem norm_fderiv_lpFixedPointWeighted_apply_le_of_le_beta
    (hle₂ : lpContractionConst A σ L N β₂ ≤ μ') (hμ'1 : μ' < 1) {ξ₀ : FractionalPowerSpace A σ}
    (hdiff : DifferentiableAt ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ₀)
    (h : FractionalPowerSpace A σ) (t : Set.Iic (0 : ℝ)) :
    ‖(fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ₀ h) t‖ ≤
      Real.exp ((β₁ - β₂) * t.1) * (1 - μ')⁻¹ * ‖h‖ := by
  refine le_of_tendsto (((BoundedContinuousFunction.evalCLM ℝ t).continuous.norm.tendsto _).comp
      (hdiff.hasFDerivAt.hasLineDerivAt h).tendsto_slope_zero_right)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_))
  have hb := norm_lpFixedPointWeighted_apply_sub_le A hN hF hz hβ₁ hβ₂ hβle hcontr₁ hcontr₂
    hle₂ hμ'1 (ξ₀ + r • h) ξ₀ t.2
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at hb
  simpa [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply, smul_apply, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le] using
    (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.le)).trans_eq (by field_simp [hr.ne'])

include hβle in
/-- Shifted-weight relation between derivatives of `lpFixedPointWeighted`, $\beta_2 \le \beta_1$. -/
theorem fderiv_lpFixedPointWeighted_eq_of_le_beta {ξ : FractionalPowerSpace A σ}
    (hd₂ : DifferentiableAt ℝ (lpFixedPointWeighted A hN hF hz hβ₂ hcontr₂) ξ)
    (h : FractionalPowerSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    fromWeightedBack β₁ z (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ h) t =
      fromWeightedBack β₂ z (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₂ hcontr₂) ξ h) t := by
  have hbnd (ψ : BackCurveSpace A σ) {s : ℝ} (hs : s ≤ 0) :
      ‖Real.exp ((β₁ - β₂) * s) • ψ ⟨s, hs⟩‖ ≤ ‖ψ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hβle) hs)) (ψ.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  let shift : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ := LinearMap.mkContinuous
    { toFun := fun ψ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s : Set.Iic (0 : ℝ) ↦ Real.exp ((β₁ - β₂) * s.1) • ψ s)
        (((continuous_const.mul continuous_subtype_val).rexp).smul ψ.continuous) ‖ψ‖
        fun ⟨_, hs⟩ ↦ hbnd ψ hs
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨s, _⟩ : 1; change Real.exp _ • (ψ₁ + ψ₂) ⟨s, _⟩ = _ + _; rw [add_apply, smul_add]; rfl
      map_smul' := fun c ψ ↦ by
        ext ⟨s, _⟩ : 1; change Real.exp _ • (c • ψ) ⟨s, _⟩ = c • _
        rw [smul_apply, smul_comm]; rfl }
    1 fun ψ ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ⟨_, hs⟩ ↦
      (hbnd ψ hs).trans_eq (one_mul _).symm
  have heq : lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ =
      shift ∘ lpFixedPointWeighted A hN hF hz hβ₂ hcontr₂ := funext fun x ↦
    BoundedContinuousFunction.ext fun ⟨_, hs⟩ ↦
      lpFixedPointWeighted_eq_smul A hN hF hz hβ₁ hβ₂ hβle hcontr₁ hcontr₂ x hs
  rw [(shift.hasFDerivAt.comp ξ hd₂.hasFDerivAt |>.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ congrFun heq x)).fderiv, ContinuousLinearMap.comp_apply,
    fromWeightedBack_of_nonpos β₁ z _ ht, fromWeightedBack_of_nonpos β₂ z _ ht]
  change (lpWeight β₁ z t)⁻¹ • (Real.exp ((β₁ - β₂) * t) •
    (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₂ hcontr₂) ξ h) ⟨t, ht⟩) = _
  rw [smul_smul, lpWeight_def, lpWeight_def, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
  congr 2; ring
end ShiftedWeights

section OneBeta
variable (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
  (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F) {z : ℝ → ℝ}
  (hz : LocallyIntegrable z volume) {β : ℝ} (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
  (hcontr : lpContractionConst A σ L N β < 1)

/-- Explicit Fréchet derivative operator
$D_\xi \bar{u}(\cdot, z, \xi) = (I - \mathcal{G}_{\beta, \bar{u}(\xi)})^{-1} \mathcal{S}_\beta$. -/
noncomputable def lpFixedPointFDeriv (ξ : FractionalPowerSpace A σ) :
    FractionalPowerSpace A σ →L[ℝ] BackCurveSpace A σ :=
  let G := lpLinearOp A hN hF hFC1 hz hβ (lpFixedPointWeighted A hN hF hz hβ hcontr ξ)
  (↑((Units.oneSub G ((norm_lpLinearOp_le A hN hF hFC1 hz hβ _).trans_lt hcontr))⁻¹) :
    BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ).comp (lpInitOp A hN hβ.1)

theorem lpFixedPointFDeriv_oneSub_comp (ξ : FractionalPowerSpace A σ) :
    (ContinuousLinearMap.id ℝ (BackCurveSpace A σ) -
      lpLinearOp A hN hF hFC1 hz hβ (lpFixedPointWeighted A hN hF hz hβ hcontr ξ)).comp
      (lpFixedPointFDeriv A hN hF hFC1 hz hβ hcontr ξ) = lpInitOp A hN hβ.1 :=
  ContinuousLinearMap.ext fun h ↦ by
    set U := Units.oneSub (lpLinearOp A hN hF hFC1 hz hβ
      (lpFixedPointWeighted A hN hF hz hβ hcontr ξ))
      ((norm_lpLinearOp_le A hN hF hFC1 hz hβ _).trans_lt hcontr)
    simpa [U, Units.val_oneSub, ContinuousLinearMap.mul_def, lpFixedPointFDeriv] using
      congrArg (· (lpInitOp A hN hβ.1 h)) U.val_inv

theorem lpFixedPointFDeriv_apply_eq_add (ξ h : FractionalPowerSpace A σ) :
    lpFixedPointFDeriv A hN hF hFC1 hz hβ hcontr ξ h = lpInitOp A hN hβ.1 h +
      lpLinearOp A hN hF hFC1 hz hβ (lpFixedPointWeighted A hN hF hz hβ hcontr ξ)
        (lpFixedPointFDeriv A hN hF hFC1 hz hβ hcontr ξ h) := by
  have hsub := congrArg (· h) (lpFixedPointFDeriv_oneSub_comp A hN hF hFC1 hz hβ hcontr ξ)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at hsub
  exact sub_eq_iff_eq_add.mp hsub

theorem norm_lpFixedPointFDeriv_le {μ' : ℝ} (hle : lpContractionConst A σ L N β ≤ μ')
    (hμ'1 : μ' < 1) (ξ : FractionalPowerSpace A σ) :
    ‖lpFixedPointFDeriv A hN hF hFC1 hz hβ hcontr ξ‖ ≤ (1 - μ')⁻¹ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_oneSub_inv_le _
    ((norm_lpLinearOp_le A hN hF hFC1 hz hβ _).trans hle) hμ'1) (norm_lpInitOp_le_one A hN hβ.1)
    (ContinuousLinearMap.opNorm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hμ'1).le)).trans_eq
    (mul_one _))

/-- Global operator-norm bound $\|D_\xi \bar{u}(\cdot, z, \xi)\| \le (1 - \mu')^{-1}$. -/
theorem norm_fderiv_lpFixedPointWeighted_le {μ' : ℝ}
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1) (ξ : FractionalPowerSpace A σ) :
    ‖fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ hcontr) ξ‖ ≤ (1 - μ')⁻¹ :=
  norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_lpFixedPointWeighted_sub_le A hN hF hz hβ hcontr hle hμ'1 ξ₁ ξ₂ :
    LipschitzWith ⟨(1 - μ')⁻¹, inv_nonneg.mpr (sub_pos.mpr hμ'1).le⟩ _)
end OneBeta

/-- $C^1$ regularity of `conjGraphMap z₀ ψ` (Step 5, line 830). -/
theorem contDiff_conjGraphMap {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ} (z₀ : ℝ)
    {ψ : lowModeSubspace A σ N → highModeSubspace A σ N} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (conjGraphMap z₀ ψ) :=
  (show conjGraphMap z₀ ψ = (Real.exp z₀ • ContinuousLinearMap.id ℝ (highModeSubspace A σ N)) ∘
      ψ ∘ (Real.exp (-z₀) • ContinuousLinearMap.id ℝ (lowModeSubspace A σ N)) from
    funext fun _ ↦ conjGraphMap_def z₀ ψ _) ▸
    (hψ.continuousLinearMap_comp _).comp_continuousLinearMap

theorem fderiv_conjGraphMap_eq {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ} (z₀ : ℝ)
    {ψ : lowModeSubspace A σ N → highModeSubspace A σ N} {ξ : lowModeSubspace A σ N}
    (hψ : DifferentiableAt ℝ ψ (Real.exp (-z₀) • ξ)) :
    fderiv ℝ (conjGraphMap z₀ ψ) ξ = fderiv ℝ ψ (Real.exp (-z₀) • ξ) := by
  let Li := Real.exp (-z₀) • ContinuousLinearMap.id ℝ (lowModeSubspace A σ N)
  let Lo := Real.exp z₀ • ContinuousLinearMap.id ℝ (highModeSubspace A σ N)
  have hd : HasFDerivAt (⇑Lo ∘ ψ ∘ ⇑Li)
      ((Lo.comp (fderiv ℝ ψ (Real.exp (-z₀) • ξ))).comp Li) ξ :=
    Lo.hasFDerivAt.comp _ (hψ.hasFDerivAt.comp ξ Li.hasFDerivAt)
  rw [show conjGraphMap z₀ ψ = Lo ∘ ψ ∘ Li from funext fun _ ↦ conjGraphMap_def z₀ ψ _, hd.fderiv]
  ext h; simp [Lo, Li, smul_smul, ← Real.exp_add]

section WithSpectralParams
variable {μ' β₁ β₂ : ℝ} (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
  (hFC1 : ContDiff ℝ 1 F) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
  (hz_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z t|) '' Set.Icc (-T) 0))
  (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
  (hβ_lt : β₂ < β₁) (hcontr₁ : lpContractionConst A σ L N β₁ < 1)
  (hle₁ : lpContractionConst A σ L N β₁ ≤ μ') (hle₂ : lpContractionConst A σ L N β₂ ≤ μ')
  (hμ'1 : μ' < 1)

include hFC1 hz_bdd hβ₂ hβ_lt hle₁ hle₂ hμ'1

omit hβ₂ hle₁ hle₂ in
include hN hF hz hβ₁ in
private lemma exists_rho_lpSum_eps (ψ₀ : BackCurveSpace A σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ 0, ∃ ε₁ > 0, ∃ ρ > 0,
      (∀ (ψ : BackCurveSpace A σ), ‖ψ - ψ₀‖ ≤ ρ → ∀ s ∈ Set.Icc (-M) (0 : ℝ),
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖conjDriftFDeriv z F s (fromWeightedBack β₁ z ψ₀ s +
            τ • (fromWeightedBack β₁ z ψ s - fromWeightedBack β₁ z ψ₀ s)) -
          conjDriftFDeriv z F s (fromWeightedBack β₁ z ψ₀ s)‖ ≤ ε₁) ∧
      (∀ {C : ℝ} {g : ℝ → H} {t : ℝ}, 0 ≤ C → t ≤ 0 → AEStronglyMeasurable g volume →
        (∀ s ≤ -M, ‖g s‖ ≤ (2 * L) * (Real.exp ((β₁ - β₂) * s) * ((1 - μ')⁻¹ * C))) →
        (∀ s ∈ Set.Ioc (-M) 0,
          ‖g s‖ ≤ ε₁ * (Real.exp ((β₁ - β₂) * s) * ((1 - μ')⁻¹ * C))) →
        ‖lpSum A σ N β₁ g t‖ ≤ (ε * (1 - μ')) * C) := by
  have hL := hF.L_pos; have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'1
  set K_tot := max (lpContractionConst A σ L N β₁ / L) 1
  have hK_pos : 0 < K_tot := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C₀ := 2 * L * (1 - μ')⁻¹ * K_tot; set α := ε * (1 - μ') / 2
  set M := max 0 (Real.log (C₀ / α) / (β₁ - β₂)); have hM0 : 0 ≤ M := le_max_left _ _
  have hM_exp : C₀ * Real.exp (-(β₁ - β₂) * M) ≤ α := by
    have h1 : Real.log (C₀ / α) ≤ M * (β₁ - β₂) :=
      (div_le_iff₀ (sub_pos.mpr hβ_lt)).mp (le_max_right _ _)
    calc C₀ * Real.exp (-(β₁ - β₂) * M) ≤ C₀ * Real.exp (-Real.log (C₀ / α)) := by gcongr; linarith
      _ = α := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
                  dsimp only [C₀]; field_simp [hL.ne', h1μ.ne', hK_pos.ne']
  set ε₁ := α / ((1 - μ')⁻¹ * K_tot); have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨B₀, hB₀⟩ := hz_bdd M hM0; set B : ℝ := max B₀ 0; set u₀ := fromWeightedBack β₁ z ψ₀
  have hzB : ∀ s ∈ Set.Icc (-M) (0 : ℝ), z s ∈ Set.Icc (-B) B :=
    fun s hs ↦ abs_le.mp ((hB₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _))
  have hK : IsCompact ((fun p : ℝ × FractionalPowerSpace A σ ↦ Real.exp p.1 • p.2) ''
      (Set.Icc (-B) B ×ˢ (u₀ '' Set.Icc (-M) 0))) :=
    (isCompact_Icc.prod (isCompact_Icc.image_of_continuousOn
      ((continuousOn_fromWeightedBack β₁ hz ψ₀).mono Set.Icc_subset_Iic_self))).image
      ((Real.continuous_exp.comp continuous_fst).smul continuous_snd)
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.mem_uniformity_dist.mp (hK.uniformContinuousAt_of_continuousAt
    (fderiv ℝ F) (fun _ _ ↦ (hFC1.continuous_fderiv one_ne_zero).continuousAt)
    (Metric.dist_mem_uniformity hε₁_pos))
  obtain ⟨Cw₀, hCw₀⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_lpWeight β₁ hz).inv₀ (lpWeight_ne_zero β₁ z)).continuousOn).bddAbove
  set Cw : ℝ := max Cw₀ 1; have hCw_pos : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ρ := ((δ / 2) / Real.exp B) / Cw
  refine ⟨M, hM0, ε₁, hε₁_pos, ρ, by positivity, fun ψ hψ s hs τ hτ ↦ ?_,
      fun {C g t} hC ht hm htail hhead ↦ ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    refine (hδ_le ?_ ⟨(z s, u₀ s), ⟨hzB s hs, ⟨s, hs, rfl⟩⟩, rfl⟩).le
    have hw_pos : 0 < (lpWeight β₁ z s)⁻¹ := inv_pos.mpr (lpWeight_pos β₁ z s); have hτ0 := hτ.1
    rw [dist_eq_norm, ← smul_sub, sub_add_cancel_left, smul_neg, norm_neg, show fromWeightedBack β₁
        z ψ s - u₀ s = (lpWeight β₁ z s)⁻¹ • (ψ - ψ₀) ⟨s, hs.2⟩ by
        simp [u₀, fromWeightedBack_of_nonpos β₁ z _ hs.2, smul_sub], norm_smul, norm_smul,
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hw_pos.le,
      Real.norm_of_nonneg hτ0]
    exact (mul_le_mul (Real.exp_le_exp.mpr (hzB s hs).2) (mul_le_mul hτ.2 (mul_le_mul
      ((hCw₀ ⟨s, hs, rfl⟩).trans (le_max_left Cw₀ 1)) (((ψ - ψ₀).norm_coe_le_norm _).trans hψ)
      (norm_nonneg _) hCw_pos.le) (mul_nonneg hw_pos.le (norm_nonneg _)) zero_le_one)
      (mul_nonneg hτ0 (mul_nonneg hw_pos.le (norm_nonneg _))) (Real.exp_nonneg _)).trans_lt
      (by rw [show Real.exp B * (1 * (Cw * ρ)) = δ / 2 by
        dsimp only [ρ]; field_simp [hCw_pos.ne', (Real.exp_pos B).ne']]; exact half_lt_self hδ)
  · let g₁ := Set.indicator (Set.Iic (-M)) g; let g₂ := Set.indicator (Set.Ioc (-M) 0) g
    have hind : ∀ {S : Set ℝ} {R : ℝ}, MeasurableSet S → 0 ≤ R → (∀ s ∈ S, ‖g s‖ ≤ R) →
        (∀ s, ‖Set.indicator S g s‖ ≤ R) ∧
          ‖lpSum A σ N β₁ (Set.indicator S g) t‖ ≤ R * K_tot := by
      intro S R hS hR0 hR
      have hb : ∀ s, ‖Set.indicator S g s‖ ≤ R := fun s ↦ by
        by_cases hs : s ∈ S <;> [simpa [hs] using hR s hs; simpa [hs] using hR0]
      exact ⟨hb, (norm_lpSum_le A hN hF hβ₁ ht (hm.indicator hS) (C := R / L) fun s ↦
        (hb s).trans_eq (by field_simp [hL.ne'])).trans ((mul_le_mul_of_nonneg_left
        (le_max_left _ _) hR0).trans_eq' (by ring))⟩
    obtain ⟨h1b, h1s⟩ := hind (S := Set.Iic (-M)) measurableSet_Iic (R := 2 * L * (1 - μ')⁻¹ *
      Real.exp (-(β₁ - β₂) * M) * C) (by positivity) fun s hs ↦ (htail s hs).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (show (β₁ - β₂) * s ≤ -(β₁ - β₂) * M by nlinarith [Set.mem_Iic.mp hs, hβ_lt]))
        (by positivity)) (by positivity)).trans_eq (by ring))
    obtain ⟨h2b, h2s⟩ := hind (S := Set.Ioc (-M) 0) measurableSet_Ioc (R := ε₁ * (1 - μ')⁻¹ * C)
      (by positivity) fun s hs ↦ (hhead s hs).trans ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (sub_pos.mpr hβ_lt).le hs.2)) (by positivity)).trans_eq (one_mul _)) hε₁_pos.le).trans_eq
      (by ring))
    have hsplit : lpSum A σ N β₁ g t = lpSum A σ N β₁ g₁ t + lpSum A σ N β₁ g₂ t := by
      have hsum : ∀ s ≤ 0, g s = g₁ s + g₂ s := fun s hs0 ↦ by
        by_cases hsm : s ≤ -M <;> simp [g₁, g₂, hsm, hs0, not_le.mp]
      rw [lpSum_add A hN hF.σ_nonneg hF.σ_lt_one hβ₁.2 t (hm.indicator measurableSet_Iic) h1b
        (hm.indicator measurableSet_Ioc) h2b]
      simp only [lpSum, lowModeBackIntegral_def, highModeIntegral_def]
      refine congrArg₂ (· + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_)
      · rw [hsum s (by rcases Set.mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)]
      · rw [hsum s (hs.trans ht)]
    calc ‖lpSum A σ N β₁ g t‖ ≤ 2 * L * (1 - μ')⁻¹ * Real.exp (-(β₁ - β₂) * M) * C * K_tot +
          ε₁ * (1 - μ')⁻¹ * C * K_tot := hsplit ▸ (norm_add_le _ _).trans (add_le_add h1s h2s)
      _ = (C₀ * Real.exp (-(β₁ - β₂) * M) + α) * C := by
          dsimp only [C₀, ε₁]; field_simp [h1μ.ne', hK_pos.ne']
      _ ≤ (α + α) * C := by gcongr
      _ = (ε * (1 - μ')) * C := by dsimp only [α]; ring

/-- Fréchet differentiability of `lpFixedPointWeighted` in `BackCurveSpace A σ`
(Step 5, lines 670–761). -/
theorem hasFDerivAt_lpFixedPointWeighted (ξ₀ : FractionalPowerSpace A σ) :
    HasFDerivAt (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁)
      (lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ₀) ξ₀ := by
  have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'1; set ψ₁ := lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁
  set G₀ := lpLinearOp A hN hF hFC1 hz hβ₁ (ψ₁ ξ₀)
  have hG₀ : ‖G₀‖ ≤ μ' := (norm_lpLinearOp_le A hN hF hFC1 hz hβ₁ (ψ₁ ξ₀)).trans hle₁
  set U₀ := Units.oneSub G₀ (hG₀.trans_lt hμ'1)
  let U₀L : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ := U₀
  set D₀ := lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨M, _, ε₁, hε₁_pos, ρ_ψ, _, hρψ, hsplit⟩ :=
    exists_rho_lpSum_eps A hN hF hFC1 hz hz_bdd hβ₁ hβ_lt hμ'1 (ψ₁ ξ₀) hε
  refine Metric.eventually_nhds_iff.mpr ⟨ρ_ψ * (1 - μ'), by positivity, fun dx hdx ↦ ?_⟩
  rw [dist_zero_right] at hdx; set ξ := ξ₀ + dx
  have hψ₁_lip : ‖ψ₁ ξ - ψ₁ ξ₀‖ ≤ ρ_ψ := (norm_lpFixedPointWeighted_sub_le A hN hF hz hβ₁ hcontr₁
    hle₁ hμ'1 ξ ξ₀).trans ((mul_le_mul_of_nonneg_left (by simpa [ξ] using hdx.le)
    (inv_nonneg.mpr h1μ.le)).trans_eq (by field_simp [h1μ.ne']))
  let u₁ := fromWeightedBack β₁ z (ψ₁ ξ); let u₀ := fromWeightedBack β₁ z (ψ₁ ξ₀)
  have hm := fun ψ ↦ aestronglyMeasurable_backWeightedDrift hF β₁ hz ψ
  have hb := fun ψ ↦ norm_backWeightedDrift_le hF β₁ z ψ
  let rem : ℝ → H := fun s ↦ (backWeightedDrift β₁ z F (ψ₁ ξ) s -
    backWeightedDrift β₁ z F (ψ₁ ξ₀) s) - linWeightedDrift β₁ z F (ψ₁ ξ₀) (ψ₁ ξ - ψ₁ ξ₀) s
  have hrem_bnd : ∀ {s : ℝ} (hs : s ≤ 0) {κ : ℝ}, 0 ≤ κ → ‖conjDrift z F s (u₁ s) -
      conjDrift z F s (u₀ s) - conjDriftFDeriv z F s (u₀ s) (u₁ s - u₀ s)‖ ≤ κ * ‖u₁ s - u₀ s‖ →
      ‖rem s‖ ≤ κ * (Real.exp ((β₁ - β₂) * s) * ((1 - μ')⁻¹ * ‖dx‖)) := fun {s} hs {κ} hκ h1 ↦ by
    have hrem_eq : rem s = lpWeight β₁ z s • (conjDrift z F s (u₁ s) - conjDrift z F s (u₀ s) -
        conjDriftFDeriv z F s (u₀ s) (u₁ s - u₀ s)) := by
      simp only [rem, backWeightedDrift_of_nonpos β₁ z F _ hs, weightedDrift_def,
        linWeightedDrift_of_nonpos β₁ z F _ _ hs, u₁, u₀, fromWeightedBack_of_nonpos β₁ z _ hs,
        sub_apply, smul_sub]
      rw [← smul_sub (lpWeight β₁ z s)⁻¹, map_smul, smul_smul,
        mul_inv_cancel₀ (lpWeight_ne_zero β₁ z s), one_smul]
    rw [hrem_eq, norm_smul, Real.norm_of_nonneg (lpWeight_pos _ _ _).le]
    refine (mul_le_mul_of_nonneg_left h1 (lpWeight_pos _ _ _).le).trans ?_
    rw [show lpWeight β₁ z s * (κ * ‖u₁ s - u₀ s‖) = κ * ‖ψ₁ ξ ⟨s, hs⟩ - ψ₁ ξ₀ ⟨s, hs⟩‖ by
      simp only [u₁, u₀, fromWeightedBack_of_nonpos β₁ z _ hs, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (lpWeight_pos β₁ z s)).le]
      field_simp [lpWeight_ne_zero β₁ z s], ← add_sub_cancel_left ξ₀ dx]
    exact mul_le_mul_of_nonneg_left (norm_lpFixedPointWeighted_apply_sub_le A hN hF hz hβ₁ hβ₂
      hβ_lt.le hcontr₁ (hle₂.trans_lt hμ'1) hle₂ hμ'1 ξ ξ₀ hs) hκ
  have hU_bound : ‖U₀L (ψ₁ ξ - ψ₁ ξ₀ - D₀ dx)‖ ≤ (ε * (1 - μ')) * ‖dx‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
    have hU_t : U₀L (ψ₁ ξ - ψ₁ ξ₀ - D₀ dx) ⟨t, ht⟩ = lpSum A σ N β₁ rem t := by
      have hU_dx : U₀L (D₀ dx) = lpInitOp A hN hβ₁.1 dx := by
        simpa [U₀L, U₀, D₀, G₀, Units.val_oneSub, ContinuousLinearMap.comp_apply] using
          congrArg (· dx) (lpFixedPointFDeriv_oneSub_comp A hN hF hFC1 hz hβ₁ hcontr₁ ξ₀)
      rw [map_sub, hU_dx]; simp only [U₀L, U₀, Units.val_oneSub, sub_apply]
      change ((ψ₁ ξ) ⟨t, ht⟩ - (ψ₁ ξ₀) ⟨t, ht⟩ - G₀ (ψ₁ ξ - ψ₁ ξ₀) ⟨t, ht⟩) -
          lpInitOp A hN hβ₁.1 dx ⟨t, ht⟩ = _
      have hfp := lpFixedPointWeighted_isFixedPt A hN hF hz hβ₁ hcontr₁
      rw [← DFunLike.congr_fun (hfp ξ) ⟨t, ht⟩, ← DFunLike.congr_fun (hfp ξ₀) ⟨t, ht⟩,
        lpOperator_apply, lpOperator_apply, lpLinearOp_apply, lpInitOp_apply]; dsimp only
      simp only [add_assoc]
      rw [show ∀ a₁ b₁ a₀ b₀ l d : FractionalPowerSpace A σ, a₁ + b₁ - (a₀ + b₀) - l - d =
          a₁ - a₀ - d + (b₁ - b₀ - l) from fun _ _ _ _ _ _ ↦ by abel, show Real.exp (β₁ * t) •
          expNegALow A σ N t ξ - Real.exp (β₁ * t) • expNegALow A σ N t ξ₀ - Real.exp (β₁ * t) •
          expNegALow A σ N t dx = 0 by rw [← add_sub_cancel_left ξ₀ dx, map_sub, smul_sub]; abel,
        zero_add]
      exact (congrArg (· - lpSum A σ N β₁ _ t) (lpSum_sub A hN hF.σ_nonneg hF.σ_lt_one hβ₁.2 t
        (hm (ψ₁ ξ)) (hb (ψ₁ ξ)) (hm (ψ₁ ξ₀)) (hb (ψ₁ ξ₀)))).trans (lpSum_sub A hN hF.σ_nonneg
        hF.σ_lt_one hβ₁.2 t ((hm (ψ₁ ξ)).sub (hm (ψ₁ ξ₀))) (fun s ↦ (norm_sub_le _ _).trans
        (add_le_add (hb (ψ₁ ξ) s) (hb (ψ₁ ξ₀) s))) (aestronglyMeasurable_linWeightedDrift hFC1 β₁
        hz _ _) (norm_linWeightedDrift_le hF β₁ z _ _))
    exact hU_t ▸ hsplit (norm_nonneg _) ht (((hm (ψ₁ ξ)).sub (hm (ψ₁ ξ₀))).sub
        (aestronglyMeasurable_linWeightedDrift hFC1 β₁ hz _ _))
      (fun s hsM ↦ hrem_bnd (hsM.trans (by linarith)) (mul_nonneg zero_le_two hF.L_pos.le)
        (norm_conjDrift_sub_sub_conjDriftFDeriv_le_two_mul hF z s _ _))
      (fun s hs ↦ hrem_bnd hs.2 hε₁_pos.le (norm_conjDrift_sub_sub_conjDriftFDeriv_le
        (hFC1.differentiable one_ne_zero) z s (hρψ (ψ₁ ξ) hψ₁_lip s ⟨hs.1.le, hs.2⟩)))
  rw [show ψ₁ ξ - ψ₁ ξ₀ - D₀ dx = (↑(U₀⁻¹) : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ)
      (U₀L (ψ₁ ξ - ψ₁ ξ₀ - D₀ dx)) by
    change _ = ((↑(U₀⁻¹) : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ) * U₀) _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_oneSub_inv_le G₀ hG₀ hμ'1)
    hU_bound (norm_nonneg _) (inv_nonneg.mpr h1μ.le))).trans_eq (by field_simp [h1μ.ne'])

theorem fderiv_lpFixedPointWeighted_eq (ξ : FractionalPowerSpace A σ) :
    fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ =
      lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ :=
  (hasFDerivAt_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂
    hμ'1 ξ).fderiv

/-- Continuity of `ξ ↦ lpFixedPointFDeriv ... ξ` via the resolvent identity `(3-4.14)`. -/
theorem continuous_lpFixedPointFDeriv :
    Continuous (lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁) := by
  have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'1; set ψ₁ := lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁
  set D := lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁
  rw [continuous_iff_continuousAt]; intro ξ₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M, _, ε₁, hε₁_pos, ρ_ψ, _, hρψ, hsplit⟩ :=
    exists_rho_lpSum_eps A hN hF hFC1 hz hz_bdd hβ₁ hβ_lt hμ'1 (ψ₁ ξ₀) (half_pos hε)
  refine ⟨ρ_ψ * (1 - μ'), by positivity, fun ξ hξ ↦ ?_⟩; rw [dist_eq_norm] at hξ ⊢
  have hψ₁_lip : ‖ψ₁ ξ - ψ₁ ξ₀‖ ≤ ρ_ψ := (norm_lpFixedPointWeighted_sub_le A hN hF hz hβ₁ hcontr₁
    hle₁ hμ'1 ξ ξ₀).trans ((mul_le_mul_of_nonneg_left hξ.le (inv_nonneg.mpr h1μ.le)).trans_eq
    (by field_simp [h1μ.ne']))
  set G_ξ := lpLinearOp A hN hF hFC1 hz hβ₁ (ψ₁ ξ); set G₀ := lpLinearOp A hN hF hFC1 hz hβ₁ (ψ₁ ξ₀)
  have hG_ξ : ‖G_ξ‖ ≤ μ' := (norm_lpLinearOp_le A hN hF hFC1 hz hβ₁ (ψ₁ ξ)).trans hle₁
  have hG₀ : ‖G₀‖ ≤ μ' := (norm_lpLinearOp_le A hN hF hFC1 hz hβ₁ (ψ₁ ξ₀)).trans hle₁
  set U_ξ := Units.oneSub G_ξ (hG_ξ.trans_lt hμ'1); set U₀ := Units.oneSub G₀ (hG₀.trans_lt hμ'1)
  have hid : (↑(U_ξ⁻¹) : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ) - ↑(U₀⁻¹) =
      ↑(U_ξ⁻¹) * (G_ξ - G₀) * ↑(U₀⁻¹) := by
    rw [show G_ξ - G₀ = (U₀ : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ) - U_ξ by
      simp only [U₀, U_ξ, Units.val_oneSub]; abel, mul_sub, sub_mul]
    conv_rhs => lhs; rw [mul_assoc]
    simp only [← Units.val_mul, mul_inv_cancel, inv_mul_cancel, Units.val_one, mul_one, one_mul]
  have hd₀ := hasFDerivAt_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
    hle₁ hle₂ hμ'1 ξ₀
  have hGdiff_bound : ‖(G_ξ - G₀).comp (D ξ₀)‖ ≤ (ε / 2) * (1 - μ') := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
    let g_h : ℝ → H := fun s ↦
      linWeightedDrift β₁ z F (ψ₁ ξ) (D ξ₀ h) s - linWeightedDrift β₁ z F (ψ₁ ξ₀) (D ξ₀ h) s
    have hml := fun u ↦ aestronglyMeasurable_linWeightedDrift hFC1 β₁ hz u (D ξ₀ h)
    have hbl := fun u ↦ norm_linWeightedDrift_le hF β₁ z u (D ξ₀ h)
    have hgh_bnd : ∀ {s : ℝ} (hs : s ≤ 0) {κ : ℝ}, 0 ≤ κ →
        ‖conjDriftFDeriv z F s (fromWeightedBack β₁ z (ψ₁ ξ) s) -
          conjDriftFDeriv z F s (fromWeightedBack β₁ z (ψ₁ ξ₀) s)‖ ≤ κ →
        ‖g_h s‖ ≤ κ * (Real.exp ((β₁ - β₂) * s) * ((1 - μ')⁻¹ * ‖h‖)) := fun {s} hs {κ} hκ hop ↦ by
      simp only [g_h, linWeightedDrift_of_nonpos β₁ z F _ _ hs]
      refine (ContinuousLinearMap.le_opNorm (_ - _) _).trans (mul_le_mul hop ?_ (norm_nonneg _) hκ)
      dsimp only [D]; rw [← hd₀.fderiv]; simpa [mul_assoc] using
        norm_fderiv_lpFixedPointWeighted_apply_le_of_le_beta A hN hF hz hβ₁ hβ₂ hβ_lt.le hcontr₁
          (hle₂.trans_lt hμ'1) hle₂ hμ'1 hd₀.differentiableAt h ⟨s, hs⟩
    have hGsub : (G_ξ (D ξ₀ h) - G₀ (D ξ₀ h)) ⟨t, ht⟩ = lpSum A σ N β₁ g_h t := by
      simpa [sub_apply, G_ξ, G₀, lpLinearOp_apply] using lpSum_sub A hN hF.σ_nonneg
        hF.σ_lt_one hβ₁.2 t (hml (ψ₁ ξ)) (hbl (ψ₁ ξ)) (hml (ψ₁ ξ₀)) (hbl (ψ₁ ξ₀))
    rw [ContinuousLinearMap.comp_apply, sub_apply, hGsub]
    exact hsplit (norm_nonneg _) ht ((hml (ψ₁ ξ)).sub (hml (ψ₁ ξ₀))) (fun s hsM ↦ hgh_bnd (hsM.trans
      (by linarith)) (mul_nonneg zero_le_two hF.L_pos.le) ((norm_sub_le _ _).trans ((add_le_add
        (norm_conjDriftFDeriv_le hF z s _) (norm_conjDriftFDeriv_le hF z s _)).trans_eq (by ring))))
      (fun s hs ↦ by have hop := hρψ (ψ₁ ξ) hψ₁_lip s ⟨hs.1.le, hs.2⟩ 1 ⟨zero_le_one, le_rfl⟩
                     simp only [one_smul, add_sub_cancel] at hop; exact hgh_bnd hs.2 hε₁_pos.le hop)
  rw [show D ξ - D ξ₀ = (↑(U_ξ⁻¹) : BackCurveSpace A σ →L[ℝ] BackCurveSpace A σ).comp
      ((G_ξ - G₀).comp (D ξ₀)) from congrArg (·.comp (lpInitOp A hN hβ₁.1)) hid]
  exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_oneSub_inv_le G_ξ hG_ξ
    hμ'1) hGdiff_bound (ContinuousLinearMap.opNorm_nonneg _) (inv_nonneg.mpr h1μ.le))).trans_eq
    (by field_simp [h1μ.ne'])).trans_lt (half_lt_self hε)

/-- $C^1$ regularity of `lpFixedPointWeighted` into `BackCurveSpace A σ`
(Step 5, lines 675 & 784). -/
theorem contDiff_lpFixedPointWeighted :
    ContDiff ℝ 1 (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁,
    continuous_lpFixedPointFDeriv A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂ hμ'1,
    hasFDerivAt_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂ hμ'1⟩
theorem continuous_fderiv_lpFixedPointWeighted :
    Continuous (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁)) :=
  (contDiff_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂
    hμ'1).continuous_fderiv one_ne_zero
theorem hasFDerivAt_lpFixedPoint_eval (ξ : FractionalPowerSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    HasFDerivAt (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' t)
      (((lpWeight β₁ z t)⁻¹ • BoundedContinuousFunction.evalCLM ℝ ⟨t, ht⟩).comp
        (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ)) ξ := by
  have hd := hasFDerivAt_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
    hle₁ hle₂ hμ'1 ξ
  rw [show (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' t) = fun ξ' ↦ ((lpWeight β₁ z t)⁻¹ •
      BoundedContinuousFunction.evalCLM ℝ ⟨t, ht⟩) (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ')
    from funext fun _ ↦ by simp [lpFixedPoint_def, fromWeightedBack_of_nonpos β₁ z _ ht], hd.fderiv]
  exact ((lpWeight β₁ z t)⁻¹ • BoundedContinuousFunction.evalCLM ℝ ⟨t, ht⟩).hasFDerivAt.comp ξ hd
theorem fderiv_lpFixedPoint_eval_eq_fromWeightedBack (ξ h : FractionalPowerSpace A σ) {t : ℝ}
    (ht : t ≤ 0) : fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' t) ξ h =
      fromWeightedBack β₁ z (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ h) t := by
  simpa [ContinuousLinearMap.comp_apply, smul_apply, fromWeightedBack_of_nonpos β₁ z _ ht] using
    congrArg (· h) (hasFDerivAt_lpFixedPoint_eval A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
      hle₁ hle₂ hμ'1 ξ ht).fderiv

private lemma linWeightedDrift_fderiv_eval (ξ h : FractionalPowerSpace A σ) {s : ℝ} (hs : s ≤ 0) :
    linWeightedDrift β₁ z F (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ)
        (lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ h) s =
      lpWeight β₁ z s • conjDriftFDeriv z F s (lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ s)
        (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ h) := by
  have hev : (lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ h) ⟨s, hs⟩ = lpWeight β₁ z s •
      fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ h := by
    rw [fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
        hle₁ hle₂ hμ'1 ξ h hs, fderiv_lpFixedPointWeighted_eq A hN hF hFC1 hz hz_bdd hβ₁ hβ₂
        hβ_lt hcontr₁ hle₁ hle₂ hμ'1 ξ, fromWeightedBack_of_nonpos β₁ z _ hs, smul_smul,
      mul_inv_cancel₀ (lpWeight_ne_zero β₁ z s), one_smul]
  rw [linWeightedDrift_of_nonpos β₁ z F _ _ hs, lpFixedPoint_def, hev, map_smul]

/-- Unweighted differentiated integral equation `(3-4.1)` (Step 5, lines 763–766). -/
theorem fderiv_lpFixedPoint_eq (ξ h : FractionalPowerSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' t) ξ h =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t h +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) • expNegALowFromH A σ N (t - s)
        (conjDriftFDeriv z F s (lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ s)
          (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ h))) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) • expNegAHighFromH A σ N (t - s)
        (conjDriftFDeriv z F s (lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ s)
          (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ h))) := by
  have hsm := fun {s : ℝ} (hs : s ≤ 0) ↦ linWeightedDrift_fderiv_eval A hN hF hFC1 hz hz_bdd hβ₁
    hβ₂ hβ_lt hcontr₁ hle₁ hle₂ hμ'1 ξ h hs
  rw [fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
      hle₁ hle₂ hμ'1 ξ h ht, fderiv_lpFixedPointWeighted_eq A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt
      hcontr₁ hle₁ hle₂ hμ'1 ξ, fromWeightedBack_of_nonpos β₁ z _ ht, DFunLike.congr_fun
      (lpFixedPointFDeriv_apply_eq_add A hN hF hFC1 hz hβ₁ hcontr₁ ξ h) ⟨t, ht⟩, add_apply,
    lpInitOp_apply, lpLinearOp_apply, smul_add, smul_add, ← add_assoc, lowModeBackIntegral_def,
    ← intervalIntegral.integral_smul, highModeIntegral_def, ← integral_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (by rw [smul_smul, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring)
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [hsm (by rcases Set.mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith), map_smul,
          smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz s t]))
    (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
      rw [hsm (hs.trans ht), map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz s t])

/-- $C^1$ regularity of `lpGraphMap` (Step 5, line 784). -/
theorem contDiff_lpGraphMap : ContDiff ℝ 1 (lpGraphMap A hN hF hz hβ₁ hcontr₁) :=
  (show lpGraphMap A hN hF hz hβ₁ hcontr₁ =
      ((projQSub A σ N).comp (BoundedContinuousFunction.evalCLM ℝ
        (⟨0, le_rfl⟩ : Set.Iic (0 : ℝ)))) ∘ lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ∘
      (lowModeSubspace A σ N).subtypeL from funext fun _ ↦ by
        simp [lpGraphMap_def, lpFixedPoint_def]) ▸
    ((contDiff_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂
      hμ'1).continuousLinearMap_comp _).comp_continuousLinearMap
theorem fderiv_lpGraphMap_apply (ξ h : lowModeSubspace A σ N) :
    fderiv ℝ (lpGraphMap A hN hF hz hβ₁ hcontr₁) ξ h = projQSub A σ N
      ((fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ.1 h.1) ⟨0, le_rfl⟩) := by
  let ev0 := (projQSub A σ N).comp
    (BoundedContinuousFunction.evalCLM ℝ (⟨0, le_rfl⟩ : Set.Iic (0 : ℝ)))
  have hd := hasFDerivAt_lpFixedPointWeighted A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
    hle₁ hle₂ hμ'1 ξ.1
  have hcomp : HasFDerivAt (lpGraphMap A hN hF hz hβ₁ hcontr₁) ((ev0.comp (fderiv ℝ
      (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ.1)).comp (lowModeSubspace A σ N).subtypeL)
      ξ := by
    rw [show lpGraphMap A hN hF hz hβ₁ hcontr₁ = fun ζ ↦ ev0 (lpFixedPointWeighted A hN hF hz hβ₁
        hcontr₁ ((lowModeSubspace A σ N).subtypeL ζ)) from
      funext fun _ ↦ by simp [ev0, lpGraphMap_def, lpFixedPoint_def], hd.fderiv]
    exact ev0.hasFDerivAt.comp _ (hd.comp ξ (lowModeSubspace A σ N).subtypeL.hasFDerivAt)
  rw [hcomp.fderiv]; rfl

/-- Integral representation of $D_\xi \psi(z, \xi) h$ used in Theorem 4.3 Step 3. -/
theorem fderiv_lpGraphMap_eq_integral (ξ h : lowModeSubspace A σ N) :
    (fderiv ℝ (lpGraphMap A hN hF hz hβ₁ hcontr₁) ξ h : FractionalPowerSpace A σ) =
      ∫ s in Set.Iic (0 : ℝ), Real.exp (∫ r in s..(0 : ℝ), z r) • expNegAHighFromH A σ N (-s)
        (conjDriftFDeriv z F s (lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ.1 s)
          (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ.1 h.1)) := by
  have heq0 := fderiv_lpFixedPoint_eq A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂ hμ'1
    ξ.1 h.1 le_rfl
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_smul, expNegALow_zero, add_zero,
    zero_sub] at heq0
  have hint : IntegrableOn (fun s ↦ Real.exp (∫ r in s..(0 : ℝ), z r) • expNegAHighFromH A σ N
      (-s) (conjDriftFDeriv z F s (lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ.1 s)
        (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' s) ξ.1 h.1)))
      (Set.Iic 0) volume := (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ₁.2 0
    (aestronglyMeasurable_linWeightedDrift hFC1 β₁ hz _ _) (norm_linWeightedDrift_le hF β₁ z _
      (lpFixedPointFDeriv A hN hF hFC1 hz hβ₁ hcontr₁ ξ.1 h.1))).congr_fun (fun s hs ↦ by
    dsimp only; rw [linWeightedDrift_fderiv_eval A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁
      hle₂ hμ'1 ξ.1 h.1 hs, map_smul, smul_smul, ← lpWeight_mul_exp β₁ hz s 0, lpWeight_zero,
      one_mul, zero_sub]) measurableSet_Iic
  have hev0 : (fderiv ℝ (lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁) ξ.1 h.1) ⟨0, le_rfl⟩ =
      fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ' 0) ξ.1 h.1 := by
    rw [fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁
      hle₁ hle₂ hμ'1 ξ.1 h.1 le_rfl, fromWeightedBack_zero]
  rw [fderiv_lpGraphMap_apply A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁ hle₂ hμ'1 ξ h,
    coe_projQSub, hev0, heq0, map_add, projQ_projP, zero_add, ← (projQ A σ N).integral_comp_comm
    hint]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [map_smul, projQ_expNegAHighFromH]

/-- $C^1$ regularity of `conjGraphMap z₀ (lpGraphMap ...)`. -/
theorem contDiff_conjGraphMap_lpGraphMap (z₀ : ℝ) :
    ContDiff ℝ 1 (conjGraphMap z₀ (lpGraphMap A hN hF hz hβ₁ hcontr₁)) :=
  contDiff_conjGraphMap z₀ (contDiff_lpGraphMap A hN hF hFC1 hz hz_bdd hβ₁ hβ₂ hβ_lt hcontr₁ hle₁
    hle₂ hμ'1)
end WithSpectralParams

section SpectralBeta
variable {μ : ℝ} (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
  (hgap : HasSpectralGap A σ L μ N) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
  (hz_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z t|) '' Set.Icc (-T) 0))
include hFC1 hz_bdd in
/-- `HasSpectralGap` corollary: $C^1$ regularity of `lpFixedPointWeighted` at `spectralBeta`. -/
theorem contDiff_lpFixedPointWeighted_spectralBeta : ContDiff ℝ 1 (lpFixedPointWeighted A
    hgap.N_pos hF hz (spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) (lt_of_le_of_lt
      (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2)) := by
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hδ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  have h0 := hδ 0 ⟨le_rfl, by linarith⟩; have h1 := hδ δ ⟨hδ_pos.le, by linarith⟩
  rw [sub_zero] at h0; exact contDiff_lpFixedPointWeighted A hgap.N_pos hF hFC1 hz hz_bdd h0.1
    h1.1 (by linarith) (h0.2.trans_lt hμ'_mem.2) h0.2 h1.2 hμ'_mem.2
include hFC1 hz_bdd in
/-- `HasSpectralGap` corollary: $C^1$ regularity of `lpGraphMap` at canonical `spectralBeta`. -/
theorem contDiff_lpGraphMap_spectralBeta : ContDiff ℝ 1 (lpGraphMap A hgap.N_pos hF hz
    (spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) (lt_of_le_of_lt
      (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2)) := by
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hδ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  have h0 := hδ 0 ⟨le_rfl, by linarith⟩; have h1 := hδ δ ⟨hδ_pos.le, by linarith⟩
  rw [sub_zero] at h0; exact contDiff_lpGraphMap A hgap.N_pos hF hFC1 hz hz_bdd h0.1
    h1.1 (by linarith) (h0.2.trans_lt hμ'_mem.2) h0.2 h1.2 hμ'_mem.2
include hFC1 hz_bdd in
/-- `HasSpectralGap` corollary: $C^1$ regularity of `conjGraphMap` at canonical `spectralBeta`. -/
theorem contDiff_conjGraphMap_spectralBeta (z₀ : ℝ) : ContDiff ℝ 1 (conjGraphMap z₀ (lpGraphMap A
    hgap.N_pos hF hz (spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) (lt_of_le_of_lt
      (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2))) :=
  contDiff_conjGraphMap z₀ (contDiff_lpGraphMap_spectralBeta A hF hFC1 hgap hz hz_bdd)
end SpectralBeta
end C1Smoothness

end Papers.arxiv_2511_18461
