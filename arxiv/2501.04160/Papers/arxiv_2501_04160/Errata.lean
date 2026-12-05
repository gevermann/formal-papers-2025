module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.LbDNN
public import Papers.arxiv_2501_04160.LbDNNStability
public import Papers.arxiv_2501_04160.ObserverAndProjection
public import Papers.arxiv_2501_04160.SpacecraftDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2501.04160v1`

This module formalizes compiling counterexamples on genuine carriers for the source discrepancies
in `main.tex` (`arXiv:2501.04160v1`):

1. **Smooth Krstic projection unexpanded-ball exit (`eq:adaptive update law`, lines 686 & 837)**:
   `krsticProj_outward_deriv_at_boundary` and `krsticProj_exits_unexpanded_ball` exhibit an
   explicit `C^1` solution `\hat{\theta}` of the smooth Krstic projection ODE with
   `\Vert \hat{\theta}(0) \Vert = \overline{\theta} = 1` that satisfies
   `\Vert \hat{\theta}(t) \Vert > 1` for all `t \in (0, \eta)`, confirming that forward invariance
   holds for `\sqrt{1 + \varepsilon}\,\overline{\theta}` rather than `\overline{\theta}`.
2. **Lyapunov cross-term specialization (`eq:Vdot` line 917 vs `eq:Vdot-1` line 939)**:
   `lyapunov_cross_term_nonzero_of_k1_ne_one` shows `(1 - k_1^2) \langle r, e \rangle \ne 0`
   whenever `k_1 \notin \{1, -1\}` (e.g., `-3` at `k_1 = 2`, and `+3/4 > 0` at `k_1 = 1/2`),
   confirming that `eq:Vdot-1` specializes `eq:Vdot` to `k_1 = 1`, whereas Theorem 1 retains
   `(1 - k_1^2)\langle r, e \rangle` via Young's inequality for general `0 < k_1`.
3. **Decay rates (`α₁`–`α₅`), disturbance bounds (`Δ̄`, `δ`), and domain radius (`Υ`)
   (lines 838–866, 953, 963–980, 1022–1027)**:
   `decayRate_and_domain_discrepancies` separates the source paper's stated formulas for
   `\alpha_1`–`\alpha_5`, `\overline{\Delta}`,
   `k_6 \overline{\theta}^2 \overline{\lambda}_{\mathcal{J}}`, and `\Upsilon` from the repaired
   expressions `alpha1Rate`–`alpha5Rate` (evaluated at `k_1 = 1`), `deltaBar`,
   `uubDisturbanceBound`, and `upsilonRadius`.
4. **Radar coordinates and Hessian codomain (`eq:drift`, `eq:Disturbances`, line 608)**:
   `radarDrift_coriolis_and_hessian_codomain_notes` verifies exact evaluations of `radarDrift` and
   `radarDisturbance` and confirms that `iteratedFDeriv ℝ 2` of `LbDNN.eval` takes values in
   `EuclideanSpace ℝ (Fin 3)` (`outDim = 3`) rather than `\mathbb{R}^6`.
5. **Unscaled `LbDNN` output-bias Jacobian lower bound (`eq:DNN`, lines 861–862, 973–974)**:
   `unscaled_lbDNN_jacobian_ge_one` proves `1 ≤ ‖∇_θ Φ(κ, θ)‖` for every unscaled `LbDNN`
   (since the output-layer bias enters linearly with coefficient `1`), and
   `unscaled_lbDNN_alpha1_alpha2_incompatible` proves that `α_1 > 0 ∧ α_2 > 0` is impossible for
   any unscaled `LbDNN` and any `0 < k_1` under both the source paper's and repaired decay
   formulas.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Smooth Krstic Projection Unexpanded-Ball Exit Counterexample -/

section KrsticProjectionCounterexample

private noncomputable def krstic1DVec (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 x

private lemma krstic1DVec_apply (x : ℝ) : krstic1DVec x 0 = x := by
  simp [krstic1DVec]

private lemma norm_krstic1DVec (x : ℝ) : ‖krstic1DVec x‖ = |x| := by
  simp [krstic1DVec]

private lemma inner_krstic1DVec (x y : ℝ) :
    ⟪krstic1DVec x, krstic1DVec y⟫_ℝ = x * y := by
  rw [krstic1DVec, krstic1DVec, EuclideanSpace.inner_single_left]
  simp

private lemma one_toEuclideanLin_krstic1DVec (x : ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (krstic1DVec x) = krstic1DVec x := by
  ext a
  fin_cases a
  simp [krstic1DVec, Matrix.toEuclideanLin]

private lemma krsticProj_unfold {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (θbar eps : ℝ)
    (τ θhat : EuclideanSpace ℝ (Fin p)) :
    krsticProj Γ θbar eps τ θhat =
      let pVal := (‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)
      let gτ := Γ.toEuclideanLin τ
      if pVal ≤ 0 ∨ ⟪θhat, gτ⟫_ℝ ≤ 0 then gτ
      else
        let gθ := Γ.toEuclideanLin θhat
        gτ - (Real.smoothTransition pVal * (⟪θhat, gτ⟫_ℝ / ⟪θhat, gθ⟫_ℝ)) • gθ := rfl

private lemma krsticProj_1D_eq {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < Real.sqrt 2) :
    krsticProj (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (krstic1DVec 1) (krstic1DVec x) =
      krstic1DVec (1 - Real.smoothTransition (x ^ 2 - 1)) := by
  have hx_pos : 0 < x := by linarith
  have hnorm : ‖krstic1DVec x‖ = x := by
    rw [norm_krstic1DVec, abs_of_pos hx_pos]
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · have hst0 : Real.smoothTransition ((1 : ℝ) ^ 2 - 1) = 0 := by
      norm_num
    rw [krsticProj_eq_self_of_norm_le _ zero_lt_one zero_lt_one _ _ (by rw [hnorm]),
      one_toEuclideanLin_krstic1DVec, hst0, sub_zero]
  · have hp_pos : 0 < (‖krstic1DVec x‖ ^ 2 - 1 ^ 2) / (1 * 1 ^ 2) := by
      rw [hnorm]
      nlinarith
    have hgτ :
        ⟪krstic1DVec x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (krstic1DVec 1)⟫_ℝ = x := by
      rw [one_toEuclideanLin_krstic1DVec, inner_krstic1DVec, mul_one]
    have hgθ :
        ⟪krstic1DVec x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (krstic1DVec x)⟫_ℝ =
          x ^ 2 := by
      rw [one_toEuclideanLin_krstic1DVec, inner_krstic1DVec]
      ring
    have hnot : ¬ (((‖krstic1DVec x‖ ^ 2 - 1 ^ 2) / (1 * 1 ^ 2)) ≤ 0 ∨
        ⟪krstic1DVec x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (krstic1DVec 1)⟫_ℝ ≤ 0) := by
      rw [hgτ]
      push Not
      exact ⟨hp_pos, hx_pos⟩
    ext a
    fin_cases a
    rw [krsticProj_unfold]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
    rw [hgτ, hgθ]
    simp only [one_toEuclideanLin_krstic1DVec, hnorm,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hsimp : (x ^ 2 - 1 ^ 2) / (1 * 1 ^ 2) = x ^ 2 - 1 := by ring
    have h0_1 : (krstic1DVec 1).ofLp ⟨0, by decide⟩ = 1 := by simp [krstic1DVec]
    have h0_x : (krstic1DVec x).ofLp ⟨0, by decide⟩ = x := by simp [krstic1DVec]
    have h0_rhs :
        (krstic1DVec (1 - Real.smoothTransition (x ^ 2 - 1))).ofLp ⟨0, by decide⟩ =
          1 - Real.smoothTransition (x ^ 2 - 1) := by simp [krstic1DVec]
    rw [hsimp, h0_1, h0_x, h0_rhs]
    field_simp [hx_ne]

private noncomputable def krstic1DSpeed (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (u ^ 2 - 1)

private lemma continuous_krstic1DSpeed : Continuous krstic1DSpeed :=
  continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_id.pow 2).sub continuous_const))

private lemma krstic1DSpeed_pos {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) (5 / 4)) :
    0 < krstic1DSpeed u := by
  have hlt1 : u ^ 2 - 1 < 1 := by
    nlinarith [hu.1, hu.2]
  have hst : Real.smoothTransition (u ^ 2 - 1) < 1 := by
    by_contra! hge
    have hone : Real.smoothTransition (u ^ 2 - 1) = 1 :=
      le_antisymm (Real.smoothTransition.le_one _) hge
    have hle1 : 1 ≤ u ^ 2 - 1 := by
      by_contra! hlt
      exact (Real.smoothTransition.lt_one_of_lt_one hlt).ne hone
    linarith
  dsimp [krstic1DSpeed]
  linarith

private lemma krstic1DSpeed_eq_one_of_le_one {u : ℝ} (hu : u ≤ 1) (hu0 : -1 ≤ u) :
    krstic1DSpeed u = 1 := by
  have hnonpos : u ^ 2 - 1 ≤ 0 := by nlinarith
  simp [krstic1DSpeed, Real.smoothTransition.zero_of_nonpos hnonpos]

private noncomputable def krstic1DTime (u : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..u, (krstic1DSpeed s)⁻¹

private lemma hasDerivAt_krstic1DTime {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) (5 / 4)) :
    HasDerivAt krstic1DTime (krstic1DSpeed u)⁻¹ u := by
  have hcont_inv : ContinuousOn (fun s ↦ (krstic1DSpeed s)⁻¹) (Ioo (1 / 2 : ℝ) (5 / 4)) :=
    continuous_krstic1DSpeed.continuousOn.inv₀ fun s hs ↦ (krstic1DSpeed_pos hs).ne'
  have hsub : Set.uIcc 1 u ⊆ Ioo (1 / 2 : ℝ) (5 / 4) :=
    ordConnected_Ioo.uIcc_subset (by constructor <;> norm_num) hu
  have hint : IntervalIntegrable (fun s ↦ (krstic1DSpeed s)⁻¹) MeasureTheory.volume 1 u :=
    (hcont_inv.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ (krstic1DSpeed s)⁻¹) (𝓝 u)
      MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont_inv u hu
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont_inv.continuousAt (Ioo_mem_nhds hu.1 hu.2))

private lemma hasStrictDerivAt_krstic1DTime {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) (5 / 4)) :
    HasStrictDerivAt krstic1DTime (krstic1DSpeed u)⁻¹ u := by
  have hcont_inv : ContinuousOn (fun s ↦ (krstic1DSpeed s)⁻¹) (Ioo (1 / 2 : ℝ) (5 / 4)) :=
    continuous_krstic1DSpeed.continuousOn.inv₀ fun s hs ↦ (krstic1DSpeed_pos hs).ne'
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_
    (hcont_inv.continuousAt (Ioo_mem_nhds hu.1 hu.2))
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
  exact hasDerivAt_krstic1DTime hs

private lemma krstic1DTime_le_zero_of_le_one {u : ℝ} (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) :
    krstic1DTime u ≤ 0 := by
  have heq : Set.EqOn (fun s ↦ (krstic1DSpeed s)⁻¹) (fun _ ↦ 1) (Set.uIcc u 1) := fun s hs ↦ by
    rw [Set.uIcc_of_le hu1] at hs
    have hs1 : s ≤ 1 := hs.2
    have hs0 : -1 ≤ s := by linarith [hs.1]
    dsimp only
    rw [krstic1DSpeed_eq_one_of_le_one hs1 hs0, inv_one]
  have hint : ∫ s in u..1, (krstic1DSpeed s)⁻¹ = ∫ _ in u..1, (1 : ℝ) :=
    intervalIntegral.integral_congr heq
  rw [krstic1DTime, intervalIntegral.integral_symm, hint, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  linarith

/-- At the boundary `\Vert \hat{\theta}(0) \Vert = \overline{\theta} = 1` with `\Gamma = I_1`,
`\varepsilon = 1`, and `\tau = e_1`, Krstic's smooth projection equals `e_1` and produces a
strictly positive outward radial derivative
`\frac{d}{dt}\Vert \hat{\theta}(t) \Vert^2 |_{t=0} = 2`. -/
theorem krsticProj_outward_deriv_at_boundary :
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let τ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let θ0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ‖θ0‖ = 1 ∧
      krsticProj Γ 1 1 τ θ0 = τ ∧
      ∀ θhat : ℝ → EuclideanSpace ℝ (Fin 1),
        θhat 0 = θ0 →
        HasDerivWithinAt θhat (krsticProj Γ 1 1 τ (θhat 0)) (Ici 0) 0 →
        HasDerivWithinAt (fun t ↦ ‖θhat t‖ ^ 2) 2 (Ici 0) 0 := by
  dsimp only
  have hθ0_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    simp
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hproj0 :
      krsticProj (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
    simpa [krstic1DVec, krstic1DSpeed] using krsticProj_1D_eq le_rfl h1_lt_sqrt2
  refine ⟨hθ0_norm, hproj0, fun θhat h0 hderiv ↦ ?_⟩
  rw [h0, hproj0] at hderiv
  have hcoord : HasDerivWithinAt (fun t ↦ θhat t 0) 1 (Ici 0) 0 := by
    have h0' := (hasDerivWithinAt_euclid_iff θhat (EuclideanSpace.single 0 1) (Ici 0) 0).mp hderiv 0
    simpa [PiLp.single_apply] using h0'
  have hsq_eq : (fun t ↦ ‖θhat t‖ ^ 2) = fun t ↦ (θhat t 0) ^ 2 := by
    ext t
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq_eq]
  have h0_coord : θhat 0 0 = 1 := by
    simp [h0]
  have hmul : HasDerivWithinAt (fun t ↦ θhat t 0 * θhat t 0)
      (1 * θhat 0 0 + θhat 0 0 * 1) (Ici 0) 0 :=
    hcoord.mul hcoord
  have hmul' : HasDerivWithinAt (fun t ↦ (θhat t 0) ^ 2) 2 (Ici 0) 0 := by
    convert hmul using 1
    · ext t; ring
    · rw [h0_coord]; norm_num
  exact hmul'

/-- Counterexample to `arXiv:2501.04160v1` lines 686 & 837
(`\hat{\theta}(t) \in \mathcal{B}_{\overline{\theta}}`): with `p = 1`, `\Gamma = I_1`,
`\overline{\theta} = 1`, `\varepsilon = 1`, and constant gradient `\tau = e_1`, there exist
`\eta > 0` and an exact `C^1` solution `\hat{\theta}` of the smooth Krstic projection ODE on
`(-\eta, \eta)` with `\Vert \hat{\theta}(0) \Vert = 1 \le \overline{\theta}` such that
`\Vert \hat{\theta}(t) \Vert > 1` for every `t \in (0, \eta)` (while remaining inside the
expanded ball `\Vert \hat{\theta}(t) \Vert \le \sqrt{1 + \varepsilon}\,\overline{\theta}`). -/
theorem krsticProj_exits_unexpanded_ball :
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let τ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ∃ (η : ℝ) (θhat : ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < η ∧
      ‖θhat 0‖ = 1 ∧
      (∀ t ∈ Ioo (-η) η, HasDerivAt θhat (krsticProj Γ 1 1 τ (θhat t)) t) ∧
      (∀ t ∈ Ioo 0 η, 1 < ‖θhat t‖) ∧
      (∀ t ∈ Ico 0 η, ‖θhat t‖ ≤ Real.sqrt (1 + 1) * 1) := by
  dsimp only
  have h1_mem : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (5 / 4) := by constructor <;> norm_num
  have hinv_ne : (krstic1DSpeed 1)⁻¹ ≠ 0 := by
    simp [krstic1DSpeed]
  let e1 : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (krstic1DSpeed 1)⁻¹ hinv_ne).toContinuousLinearEquiv
  have hstrict1 : HasStrictFDerivAt krstic1DTime (e1 : ℝ →L[ℝ] ℝ) 1 := by
    have hsmul : (e1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (krstic1DSpeed 1)⁻¹ := by
      ext
      simp [e1, mul_comm]
    rw [hsmul]
    exact (hasStrictDerivAt_krstic1DTime h1_mem).hasStrictFDerivAt
  let φ := hstrict1.toOpenPartialHomeomorph krstic1DTime
  have h1_src : (1 : ℝ) ∈ φ.source :=
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hφ1 : φ 1 = 0 := by
    simp [φ, krstic1DTime]
  have h0_tgt : (0 : ℝ) ∈ φ.target := by
    rw [← hφ1]
    exact φ.map_source h1_src
  obtain ⟨δ1, hδ1_pos, hball_tgt⟩ := Metric.isOpen_iff.mp φ.open_target 0 h0_tgt
  let x : ℝ → ℝ := φ.symm
  have hx0 : x 0 = 1 := by
    dsimp [x]
    rw [← hφ1]
    exact φ.left_inv h1_src
  have hx_cont0 : ContinuousAt x 0 :=
    φ.continuousAt_symm h0_tgt
  have hev_bounds : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ Ioo (3 / 4 : ℝ) (5 / 4) :=
    hx_cont0.preimage_mem_nhds
      (Ioo_mem_nhds (by rw [hx0]; norm_num) (by rw [hx0]; norm_num))
  obtain ⟨δ2, hδ2_pos, hball_bounds⟩ := Metric.eventually_nhds_iff.mp hev_bounds
  let η : ℝ := min δ1 δ2
  have hη_pos : 0 < η := lt_min hδ1_pos hδ2_pos
  let θhat : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ krstic1DVec (x t)
  have hsqrt2 : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_mem_tgt : ∀ {t : ℝ}, t ∈ Ioo (-η) η → t ∈ φ.target := fun {t} ht ↦ by
    apply hball_tgt
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht_mem_bnds : ∀ {t : ℝ}, t ∈ Ioo (-η) η → x t ∈ Ioo (3 / 4 : ℝ) (5 / 4) := fun {t} ht ↦ by
    apply hball_bounds
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  refine ⟨η, θhat, hη_pos, ?_, ?_, ?_, ?_⟩
  · dsimp [θhat]
    rw [hx0, norm_krstic1DVec]
    norm_num
  · intro t ht
    have hxt_tgt : t ∈ φ.target := ht_mem_tgt ht
    have hxt_bnds : x t ∈ Ioo (3 / 4 : ℝ) (5 / 4) := ht_mem_bnds ht
    have hxt_Ioo : x t ∈ Ioo (1 / 2 : ℝ) (5 / 4) :=
      ⟨by linarith [hxt_bnds.1], hxt_bnds.2⟩
    have hderiv_T : HasStrictDerivAt krstic1DTime (krstic1DSpeed (x t))⁻¹ (x t) :=
      hasStrictDerivAt_krstic1DTime hxt_Ioo
    have hinv_xt_ne : (krstic1DSpeed (x t))⁻¹ ≠ 0 :=
      inv_ne_zero (krstic1DSpeed_pos hxt_Ioo).ne'
    have hleft_inv : ∀ᶠ s in 𝓝 t, krstic1DTime (x s) = s := by
      filter_upwards [φ.open_target.mem_nhds hxt_tgt] with s hs
      exact φ.right_inv hs
    have hderiv_x : HasStrictDerivAt x ((krstic1DSpeed (x t))⁻¹)⁻¹ t :=
      hderiv_T.of_local_left_inverse (φ.continuousAt_symm hxt_tgt) hinv_xt_ne hleft_inv
    have hderiv_x' : HasDerivAt x (krstic1DSpeed (x t)) t := by
      simpa [inv_inv] using hderiv_x.hasDerivAt
    have hderiv_vec : HasDerivAt θhat (krstic1DVec (krstic1DSpeed (x t))) t := by
      rw [hasDerivAt_euclid_iff]
      intro a
      fin_cases a
      simpa [θhat, krstic1DVec_apply] using hderiv_x'
    have hproj_eq :
        krsticProj (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (EuclideanSpace.single 0 1) (θhat t) =
          krstic1DVec (krstic1DSpeed (x t)) := by
      by_cases hge1 : 1 ≤ x t
      · simpa [θhat, krstic1DVec, krstic1DSpeed] using
          krsticProj_1D_eq hge1 (lt_trans hxt_bnds.2 hsqrt2)
      · push Not at hge1
        have hspeed1 : krstic1DSpeed (x t) = 1 :=
          krstic1DSpeed_eq_one_of_le_one hge1.le (by linarith [hxt_bnds.1])
        have hnorm_le : ‖θhat t‖ ≤ 1 := by
          dsimp [θhat]
          rw [norm_krstic1DVec, abs_of_pos (by linarith [hxt_bnds.1])]
          exact hge1.le
        dsimp [θhat]
        rw [hspeed1, krsticProj_eq_self_of_norm_le _ zero_lt_one zero_lt_one _ _ hnorm_le]
        exact one_toEuclideanLin_krstic1DVec 1
    rw [hproj_eq]
    exact hderiv_vec
  · intro t ht
    have ht_Ioo : t ∈ Ioo (-η) η := ⟨by linarith [ht.1], ht.2⟩
    have hxt_tgt : t ∈ φ.target := ht_mem_tgt ht_Ioo
    have hxt_bnds : x t ∈ Ioo (3 / 4 : ℝ) (5 / 4) := ht_mem_bnds ht_Ioo
    have hT_xt : krstic1DTime (x t) = t := φ.right_inv hxt_tgt
    have hgt1 : 1 < x t := by
      by_contra! hle1
      have htle : krstic1DTime (x t) ≤ 0 := krstic1DTime_le_zero_of_le_one hxt_bnds.1.le hle1
      linarith [ht.1]
    dsimp [θhat]
    rw [norm_krstic1DVec, abs_of_pos (by linarith)]
    exact hgt1
  · intro t ht
    have ht_Ioo : t ∈ Ioo (-η) η := ⟨by linarith [ht.1], ht.2⟩
    have hxt_bnds : x t ∈ Ioo (3 / 4 : ℝ) (5 / 4) := ht_mem_bnds ht_Ioo
    dsimp [θhat]
    rw [norm_krstic1DVec, abs_of_pos (by linarith [hxt_bnds.1]), mul_one]
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2]
    exact le_of_lt (lt_trans hxt_bnds.2 hsqrt2)

end KrsticProjectionCounterexample

/-! ### 2. Lyapunov Cross-Term Specialization (`eq:Vdot` vs `eq:Vdot-1`) -/

section LyapunovCrossTermCounterexample

/-- In `eq:Vdot` (`main.tex` line 917), `\dot{V}` contains the cross term
`(1 - k_1^2) r^\top e`, which is omitted in `eq:Vdot-1` (line 939) along with setting `k_1 = 1`
in `-k_1 \Vert e \Vert^2 + k_1 \Vert r \Vert^2`. Whenever `k_1 \notin \{1, -1\}`, this cross term
is nonzero for `r = e = e_1` (for instance `-3` at `k_1 = 2`, and `+3/4 > 0` at `k_1 = 1/2`). -/
theorem lyapunov_cross_term_nonzero_of_k1_ne_one :
    let r : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    (∀ k1 : ℝ, k1 ≠ 1 → k1 ≠ -1 → (1 - k1 ^ 2) * ⟪r, e⟫_ℝ ≠ 0) ∧
      (1 - (2 : ℝ) ^ 2) * ⟪r, e⟫_ℝ = -3 ∧
      0 < (1 - (1 / 2 : ℝ) ^ 2) * ⟪r, e⟫_ℝ := by
  dsimp only
  have hinner : ⟪(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))⟫_ℝ = 1 := by
    simp
  refine ⟨fun k1 hk1 hk1_neg ↦ ?_, ?_, ?_⟩
  · rw [hinner, mul_one]
    intro hzero
    have hfac : (1 - k1) * (1 + k1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hk1 (by linarith)
    · exact hk1_neg (by linarith)
  · rw [hinner]
    norm_num
  · rw [hinner]
    norm_num

end LyapunovCrossTermCounterexample

/-! ### 3. Decay Rate (`α₁`–`α₅`), Disturbance Bound (`Δ̄`, `δ`), and Domain (`Υ`) Discrepancies -/

section AlphaAndDeltaDiscrepancies

/-- Explicit numeric witnesses separating the source paper's stated formulas for `\alpha_1`–
`\alpha_5`, `\overline{\Delta}`, `k_6 \overline{\theta}^2 \overline{\lambda}_{\mathcal{J}}`, and
`\Upsilon` (`main.tex` lines 838–866, 953, 963–980, 1022–1027) from the repaired expressions
`alpha1Rate`–`alpha5Rate` (evaluated at `k_1 = 1`), `deltaBar`, `uubDisturbanceBound`, and
`upsilonRadius`:
1. `\alpha_1`: line 861 omits `+ 1` inside `(2\overline{\lambda}_{\mathcal{H}} + 1)`.
2. `\alpha_2`: line 862 omits doubled `k_3` and constant `4` vs `2` (from the factor-`2`
   correction to `\tilde{f}` in `eq:fTilde`) and omits the `\tilde{r}^\top \mathcal{H}\tilde{f}`
   diagonal/cross contribution
   `2\overline{\lambda}_{\mathcal{H}}^2 + \overline{\lambda}_{\mathcal{H}}`.
3. `\alpha_3`: line 863 omits leading factor `k_3` and factor `2` in
   `2 L N (\overline{\lambda}_{\mathcal{H}} + 1)`.
4. `\alpha_4`: line 864 omits factor `2` on `k_3 + 2`, writes `+ 1` instead of `+ 2`, omits
   `L N (2\overline{\lambda}_{\mathcal{H}}^2 + \overline{\lambda}_{\mathcal{H}})`, and omits
   `2 L N`.
5. `\alpha_5`: line 865 omits factor `2` in `2 L N (\overline{\lambda}_{\mathcal{H}} + 1)`.
6. `\overline{\Delta}`: line 838 omits factor `N`, and line 839 uses unexpanded `\overline{\theta}`
   rather than `\sqrt{1 + \varepsilon}\,\overline{\theta}`.
7. `\Upsilon` and `\delta`: line 1022 writes `k_1 + 1` instead of `k_1 + 2`, and lines 857, 979
   omit factor `N` in `k_6 N \overline{\theta}^2 \overline{\lambda}_{\mathcal{J}}`. -/
theorem decayRate_and_domain_discrepancies :
    let alpha1Paper (L N lamH LPhi : ℝ) : ℝ :=
      2 - 2 * lamH * LPhi - 4 * L * N * lamH * (lamH + 1)
    let alpha2Paper (k1 k2 k3 L N lamHMin lamH LPhi : ℝ) : ℝ :=
      k2 * lamHMin - k2 -
        L * N * (k3 + 2 * (2 * lamH + 1) + (1 + k1) * (2 * lamH + 1) + 2) -
        LPhi * (1 + lamH) - 2
    let alpha3Paper (L N lamH LPhi : ℝ) : ℝ :=
      2 - LPhi - L * N * (lamH + 1)
    let alpha4Paper (k1 k2 k3 k4 L N lamH LPhi : ℝ) : ℝ :=
      k4 - k2 - L * N * ((k3 + 2 + (1 + k1) * (2 * lamH + 1)) + 1) * lamH - LPhi
    let alpha5Paper (k5 L N lamH LPhi : ℝ) : ℝ :=
      2 * k5 - L * N * (lamH + 1) - LPhi
    let deltaBarPaper (M θbar εbar : ℝ) : ℝ :=
      2 * M * θbar ^ 2 + εbar
    let deltaBarLine839 (N M θbar εbar : ℝ) : ℝ :=
      2 * N * M * θbar ^ 2 + εbar
    let deltaBarRepaired (N M eps θbar εbar : ℝ) : ℝ :=
      N * ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar)
    let upsilonPaper (lamH k1 k3 χ : ℝ) : ℝ :=
      (lamH * (k1 + 1) + k3 + 2) * χ
    alpha1Rate 1 1 1 1 0 < alpha1Paper 1 1 1 0 ∧
      alpha2Rate 1 12 1 1 1 2 1 0 < alpha2Paper 1 12 1 1 1 2 1 0 ∧
      alpha3Rate (1 / 2) (1 / 4) 1 1 (1 / 2) < alpha3Paper (1 / 4) 1 1 (1 / 2) ∧
      alpha4Rate 1 1 1 20 1 1 1 1 < alpha4Paper 1 1 1 20 1 1 1 1 ∧
      alpha5Rate 5 1 1 1 0 < alpha5Paper 5 1 1 1 0 ∧
      deltaBarPaper 1 1 1 < deltaBarLine839 2 1 1 1 ∧
      deltaBarLine839 2 1 1 1 < deltaBarRepaired 2 1 1 1 1 ∧
      upsilonPaper 1 1 1 1 < upsilonRadius 1 1 1 1 ∧
      (1 : ℝ) * 1 ^ 2 * 1 < uubDisturbanceBound 1 1 1 0 2 0 0 0 1 0 0 1 1 1 := by
  dsimp only
  rw [alpha1Rate_def, alpha2Rate_def, alpha3Rate_def, alpha4Rate_def, alpha5Rate_def,
    upsilonRadius_def, uubDisturbanceBound_def]
  have hsqrt : (1 : ℝ) < Real.sqrt (1 + 1) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hdelta_cmp : (2 : ℝ) * 2 * 1 * 1 ^ 2 + 1 <
      2 * ((1 / 2 : ℝ) * (1 + Real.sqrt (1 + 1)) ^ 2 * 1 ^ 2 + 1) := by
    have hsq_gt : (4 : ℝ) < (1 + Real.sqrt (1 + 1)) ^ 2 := by
      have hgt2 : (2 : ℝ) < 1 + Real.sqrt (1 + 1) := by linarith only [hsqrt]
      nlinarith
    calc (2 : ℝ) * 2 * 1 * 1 ^ 2 + 1 = 5 := by norm_num
      _ < 4 + 2 := by norm_num
      _ < (1 + Real.sqrt (1 + 1)) ^ 2 + 2 := by linarith only [hsq_gt]
      _ = 2 * ((1 / 2 : ℝ) * (1 + Real.sqrt (1 + 1)) ^ 2 * 1 ^ 2 + 1) := by ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hdelta_cmp, by norm_num, by norm_num⟩

end AlphaAndDeltaDiscrepancies

/-! ### 4. Radar Coordinate Labels, Coriolis Factor, and Hessian Codomain -/

section RadarAndHessianNotes

private lemma radarDrift_zero_PD_eval (q qdot : Fin 3 → ℝ) :
    radarDrift 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) q qdot =
      let denom := (1 ^ 2 + q 0 ^ 2 + 2 * 1 * q 0 * Real.cos (q 1) * Real.cos (q 2)) ^ (3 / 2 : ℝ)
      ![q 0 * qdot 2 ^ 2 - 1 * (1 * Real.cos (q 1) * Real.cos (q 2) + q 0) / denom +
          (1 / 1 ^ 2) * Real.cos (q 1) * Real.cos (q 2),
        (1 * (1 * Real.sin (q 1) * (Real.cos (q 2))⁻¹)) / (q 0 * denom) +
          (1 / (1 ^ 2 * q 0)) * Real.sin (q 1) * (Real.cos (q 2))⁻¹,
        -(2 * qdot 0 * qdot 2) / q 0 - (1 / (1 ^ 2 * q 0)) * Real.cos (q 1) * Real.sin (q 2) +
          (1 * 1 * Real.cos (q 1) * Real.sin (q 2)) / (q 0 * denom)] := by
  ext i
  rw [radarDrift_def]
  dsimp only
  fin_cases i <;> simp

private lemma radarDisturbance_eval (τ τdot : ℝ) (q qdot : Fin 3 → ℝ) :
    radarDisturbance τ τdot q qdot =
      ![(τ ^ 2 + 2 * τ * qdot 1 + qdot 1 ^ 2) * q 0 * Real.cos (q 2) ^ 2,
        2 * (τ + qdot 1) * qdot 2 * Real.tan (q 2) - τdot - 2 * (τ + qdot 1) * (qdot 0 / q 0),
        -(1 / 2 : ℝ) * (τ + qdot 1) ^ 2] := rfl

private abbrev zeroHiddenLinNet : LbDNN :=
  { numHidden := 0, inDim := 6, outDim := 3, hiddenDim := fun _ ↦ 0, act := id }

private lemma zeroHiddenLinNet_eval_apply (κ : EuclideanSpace ℝ (Fin 6))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx zeroHiddenLinNet)) (i : Fin 3) :
    zeroHiddenLinNet.eval κ θ i =
      ∑ a : Fin (zeroHiddenLinNet.layerDim (0 : Fin (zeroHiddenLinNet.numHidden + 1)).castSucc + 1),
        LbDNN.augmentLayer id false (fun j ↦ κ.ofLp (j.cast zeroHiddenLinNet.layerDim_zero)) a *
          θ ⟨(0 : Fin (zeroHiddenLinNet.numHidden + 1)), a,
            i.cast zeroHiddenLinNet.layerDim_last.symm⟩ :=
  LbDNN.eval_zero_hidden zeroHiddenLinNet rfl κ θ i

/-- Exact evaluation of `radarDrift` (`eq:drift`, lines 383–387) and `radarDisturbance`
(`eq:Disturbances`, lines 398–400) at unit range `q = [1, 0, 0]`, radial velocity
`\dot{q} = [1, 0, 0]`, and unit orbital rate `\tau = 1, \dot{\tau} = 0`, together with the exact
output dimension `outDim = 3` (`\ne 6`) of `iteratedFDeriv ℝ 2` for `singleHiddenNet 6 N 3`. -/
theorem radarDrift_coriolis_and_hessian_codomain_notes (N : ℕ)
    (κ : EuclideanSpace ℝ (Fin 6)) :
    let q : Fin 3 → ℝ := ![1, 0, 0]
    let qdot : Fin 3 → ℝ := ![1, 0, 0]
    let linNet : LbDNN :=
      { numHidden := 0, inDim := 6, outDim := 3, hiddenDim := fun _ ↦ 0, act := id }
    radarDrift 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) q qdot = ![3 / 4, 0, 0] ∧
      radarDisturbance 1 0 q qdot = ![1, -2, -(1 / 2 : ℝ)] ∧
      (LbDNN.singleHiddenNet 6 N 3 Real.sigmoid).outDim = 3 ∧
      Fintype.card (Fin (LbDNN.singleHiddenNet 6 N 3 Real.sigmoid).outDim) ≠ 6 ∧
      ∀ θ : EuclideanSpace ℝ (LbDNNParamIdx linNet),
        iteratedFDeriv ℝ 2 (fun θ' ↦ linNet.eval κ θ') θ =
          (0 : ContinuousMultilinearMap ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (LbDNNParamIdx linNet))
            (EuclideanSpace ℝ (Fin 3))) := by
  dsimp only
  refine ⟨?_, ?_, rfl, by rw [LbDNN.singleHiddenNet_outDim, Fintype.card_fin]; norm_num,
    fun θ ↦ ?_⟩
  · ext i
    rw [radarDrift_zero_PD_eval]
    dsimp only
    have h4 : ((4 : ℝ) ^ (3 / 2 : ℝ)) = 8 := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hv2 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := by norm_num
    have hv1 : (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 := by norm_num
    have hv0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := by norm_num
    fin_cases i
    · simp only [hv0, hv1, hv2, Real.cos_zero, mul_one, one_pow]
      have hden : ((1 : ℝ) + 1 + 2) ^ (3 / 2 : ℝ) = 8 := by norm_num
      rw [hden]
      norm_num
    · simp [hv0, hv1, hv2, Real.sin_zero, Real.cos_zero]
    · simp [hv0, hv1, hv2, Real.sin_zero, Real.cos_zero]
  · ext i
    rw [radarDisturbance_eval]
    fin_cases i <;>
      simp [Real.cos_zero, Real.tan_zero]
  · let L : EuclideanSpace ℝ (LbDNNParamIdx zeroHiddenLinNet) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          ∑ a : Fin (zeroHiddenLinNet.layerDim
              (0 : Fin (zeroHiddenLinNet.numHidden + 1)).castSucc + 1),
            LbDNN.augmentLayer id false (fun j ↦ κ.ofLp (j.cast zeroHiddenLinNet.layerDim_zero)) a •
              (EuclideanSpace.proj (𝕜 := ℝ)
                (⟨(0 : Fin (zeroHiddenLinNet.numHidden + 1)), a,
                  i.cast zeroHiddenLinNet.layerDim_last.symm⟩ :
                  LbDNNParamIdx zeroHiddenLinNet)))
    have heval_eq :
        (fun θ' : EuclideanSpace ℝ (LbDNNParamIdx zeroHiddenLinNet) ↦
          zeroHiddenLinNet.eval κ θ') = L := by
      ext θ' i
      rw [zeroHiddenLinNet_eval_apply]
      simp [L]
    rw [heval_eq]
    have hfderiv_const : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    ext v
    rw [iteratedFDeriv_two_apply]
    simp [hfderiv_const]

end RadarAndHessianNotes

/-! ### 5. Unscaled `LbDNN` Output-Bias Jacobian Bound vs `\alpha_1, \alpha_2 > 0` -/

section UnscaledLbDNNBiasAndDecay

private lemma fin_snoc_deriv_zero {n : ℕ} (p : Prop) [Decidable p] (f g : Fin n → ℝ)
    (hg : ∀ i, g i = 0) (a : Fin (n + 1)) :
    (Fin.snoc (α := fun _ ↦ ℝ) (if p then fun i ↦ f i * g i else g) 0) a = 0 := by
  cases a using Fin.lastCases with
  | last => simp
  | cast i =>
    simp only [Fin.snoc_castSucc]
    split_ifs <;> simp [hg i]

private lemma stageFDeriv_single_last_lt (net : LbDNN) (κ : Fin net.inDim → ℝ)
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net))
    (idx0 : LbDNNParamIdx net) (hlast : idx0.1 = Fin.last net.numHidden) :
    let δθ : EuclideanSpace ℝ (LbDNNParamIdx net) := EuclideanSpace.single idx0 (1 : ℝ)
    ∀ (m : ℕ) (hm : m ≤ net.numHidden)
      (b : Fin (net.layerDim ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.le_succ _))⟩)),
      net.stageFDeriv κ θ δθ m (hm.trans (Nat.le_succ _)) b = 0 := by
  intro δθ m
  induction m with
  | zero =>
    intro _ _
    rfl
  | succ j ih =>
    intro hm b
    have hj_lt : j < net.numHidden := hm
    have hj_le : j ≤ net.numHidden := Nat.le_of_lt hj_lt
    have hj_ne : (⟨j, hm.trans (Nat.le_succ _)⟩ : Fin (net.numHidden + 1)) ≠ idx0.1 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hlast, Fin.val_last] at hval
      exact Nat.ne_of_lt hj_lt hval
    have hδ_zero : ∀ a : Fin (net.layerDim
        (⟨j, hm.trans (Nat.le_succ _)⟩ : Fin (net.numHidden + 1)).castSucc + 1),
        δθ ⟨⟨j, hm.trans (Nat.le_succ _)⟩, a, b⟩ = 0 := fun a ↦ by
      have hne : (⟨⟨j, hm.trans (Nat.le_succ _)⟩, a, b⟩ : LbDNNParamIdx net) ≠ idx0 := by
        intro heq
        exact hj_ne (congrArg Sigma.fst heq)
      simp [δθ, hne]
    have hdprev : ∀ i,
        net.stageFDeriv κ θ δθ j (hj_le.trans (Nat.le_succ _)) i = 0 := fun i ↦ ih hj_le i
    rw [LbDNN.stageFDeriv_succ]
    simp only [Pi.add_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      LbDNN.weightMat_apply]
    refine (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ (hδ_zero a))
      (Finset.sum_eq_zero fun a _ ↦
        mul_eq_zero_of_left (fin_snoc_deriv_zero _ _ _ hdprev a) _)).trans (add_zero 0)

/-- For every unscaled `LbDNN` (`net.outDim > 0`, `Differentiable ℝ net.act`), the output-layer
bias enters additively with coefficient `1`, forcing `1 ≤ ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ‖`
at every `(κ, θ)`. -/
theorem unscaled_lbDNN_eval_jacobian_ge_one (net : LbDNN) [NeZero net.outDim]
    (hact : Differentiable ℝ net.act) (κ : EuclideanSpace ℝ (Fin net.inDim))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx net)) :
    1 ≤ ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ‖ := by
  let i0 : Fin net.outDim := ⟨0, NeZero.pos net.outDim⟩
  let jLast : Fin (net.numHidden + 1) := Fin.last net.numHidden
  let aBias : Fin (net.layerDim jLast.castSucc + 1) := Fin.last _
  let bOut : Fin (net.layerDim jLast.succ) := i0.cast net.layerDim_last.symm
  let idx0 : LbDNNParamIdx net := ⟨jLast, aBias, bOut⟩
  let δθ : EuclideanSpace ℝ (LbDNNParamIdx net) := EuclideanSpace.single idx0 (1 : ℝ)
  have hδ_norm : ‖δθ‖ = 1 := by simp [δθ]
  have hdprev : ∀ i, net.stageFDeriv κ.ofLp θ δθ net.numHidden (Nat.le_succ _) i = 0 :=
    stageFDeriv_single_last_lt net κ.ofLp θ idx0 rfl net.numHidden le_rfl
  have hstage1 : net.stageFDeriv κ.ofLp θ δθ (net.numHidden + 1) le_rfl bOut = 1 := by
    rw [LbDNN.stageFDeriv_succ]
    simp only [Pi.add_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      LbDNN.weightMat_apply]
    refine (congrArg₂ (· + ·) ?_
      (Finset.sum_eq_zero fun a _ ↦
        mul_eq_zero_of_left (fin_snoc_deriv_zero _ _ _ hdprev a) _)).trans (add_zero 1)
    refine (Finset.sum_eq_single aBias ?_ ?_).trans ?_
    · intro a _ ha
      have hne : (⟨jLast, a, bOut⟩ : LbDNNParamIdx net) ≠ idx0 := by
        intro heq
        have hpair := eq_of_heq (Sigma.ext_iff.mp heq).2
        exact ha (Prod.ext_iff.mp hpair).1
      have hδ0 : δθ ⟨jLast, a, bOut⟩ = 0 := by simp [δθ, hne]
      exact mul_eq_zero_of_right _ hδ0
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
    · have haug : LbDNN.augmentLayer net.act (decide (0 < net.numHidden))
          (net.stageEval κ.ofLp θ net.numHidden (Nat.le_succ _)) aBias = 1 :=
        LbDNN.augmentLayer_last _ _ _
      have hδ1 : δθ ⟨jLast, aBias, bOut⟩ = 1 := by simp [δθ, idx0]
      exact (congrArg₂ (· * ·) haug hδ1).trans (mul_one 1)
  have heval := (net.hasFDerivAt_eval_weight hact κ θ).2 δθ i0
  have hval : fderiv ℝ (fun θ' ↦ net.eval κ θ') θ δθ i0 = 1 := heval.trans hstage1
  have hcoord : (1 : ℝ) ≤ ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ δθ‖ := by
    have hle := PiLp.norm_apply_le (fderiv ℝ (fun θ' ↦ net.eval κ θ') θ δθ) i0
    rw [hval, Real.norm_eq_abs, abs_one] at hle
    exact hle
  calc (1 : ℝ) ≤ ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ δθ‖ := hcoord
    _ ≤ ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ‖ * ‖δθ‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fun θ' ↦ net.eval κ θ') θ‖ := by rw [hδ_norm, mul_one]

/-- Every unscaled `LbDNN` reparameterization `net.reparamEval hin hout` satisfies
`1 ≤ ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖` everywhere (`eq:DNN`). -/
theorem unscaled_lbDNN_jacobian_ge_one (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : Differentiable ℝ net.act) (κ : EuclideanSpace ℝ (Fin 6))
    (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    1 ≤ ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ := by
  have : NeZero net.outDim := ⟨by rw [hout]; norm_num⟩
  rw [LbDNN.norm_fderiv_reparamEval_eq]
  exact unscaled_lbDNN_eval_jacobian_ge_one net hact (net.inEquiv hin κ) (net.paramEquiv θ)

/-- **Incompatibility of unscaled `LbDNN` with `\alpha_1 > 0 \wedge \alpha_2 > 0` (`main.tex`
lines 861–862, 973–974)**:
Because every unscaled `LbDNN` satisfies `1 ≤ ‖∇_θ Φ(κ, θ)‖` (`unscaled_lbDNN_jacobian_ge_one`),
any Jacobian bound `L_Φ` satisfies `1 ≤ L_Φ`. For any `0 < k_1`, `0 < α_2` forces
`k_2 (λ_min(ℋ) - 1) > 2 k_1` (or `> 2` in the paper's line 862 formula), hence
`1 < λ_min(ℋ) ≤ λ_max(ℋ)`, which forces `α_1 < 0` under both the source paper's and repaired
decay formulas, making `α_1 > 0 ∧ α_2 > 0` impossible without output scaling (`outScale`). -/
theorem unscaled_lbDNN_alpha1_alpha2_incompatible {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : Differentiable ℝ net.act)
    (κ : EuclideanSpace ℝ (Fin 6)) (θ : EuclideanSpace ℝ (Fin net.paramCount))
    {L k1 k2 k3 LPhi : ℝ} (hL : 0 ≤ L) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 ≤ k3)
    (hLPhi : ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ ≤ LPhi) :
    let lamHMin := minEigInteraction G b C
    let lamHBar := maxEigInteraction G b C
    let alpha1Paper := 2 - 2 * lamHBar * LPhi - 4 * L * (N : ℝ) * lamHBar * (lamHBar + 1)
    let alpha2Paper :=
      k2 * lamHMin - k2 -
        L * (N : ℝ) * (k3 + 2 * (2 * lamHBar + 1) + (1 + k1) * (2 * lamHBar + 1) + 2) -
        LPhi * (1 + lamHBar) - 2
    1 ≤ LPhi ∧
      ¬ (0 < alpha1Rate k1 L N lamHBar LPhi ∧
         0 < alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi) ∧
      ¬ (0 < alpha1Paper ∧ 0 < alpha2Paper) := by
  dsimp only
  have hLPhi_ge : 1 ≤ LPhi := (unscaled_lbDNN_jacobian_ge_one net hin hout hact κ θ).trans hLPhi
  have hLPhi_nn : 0 ≤ LPhi := by linarith only [hLPhi_ge]
  have hlamHMin_nn : 0 ≤ minEigInteraction G b C :=
    (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg
      ⟨Fintype.card (Fin N × Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_le : minEigInteraction G b C ≤ maxEigInteraction G b C :=
    minEigInteraction_le_maxEigInteraction G b C
  have hlamHBar_nn : 0 ≤ maxEigInteraction G b C := hlamHMin_nn.trans hlam_le
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨hLPhi_ge, ?_, ?_⟩
  · rintro ⟨ha1, ha2⟩
    rw [alpha2Rate_def] at ha2
    have hsub1 :
        0 ≤ L * (N : ℝ) * (2 * k3 + 2 * (2 * maxEigInteraction G b C + 1) +
          (1 + k1) * (2 * maxEigInteraction G b C + 1) +
          (2 * maxEigInteraction G b C ^ 2 + maxEigInteraction G b C) + 4) := by
      positivity
    have hsub2 : 0 ≤ LPhi * (1 + maxEigInteraction G b C) := by positivity
    have hsub_k1 : 0 ≤ 2 * k1 := by positivity
    have hsub_cross : 0 ≤ |1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1 := by positivity
    have hk2_pos : 0 < k2 * (minEigInteraction G b C - 1) := by
      linarith only [ha2, hsub1, hsub2, hsub_k1, hsub_cross]
    have hmin_gt : 1 < minEigInteraction G b C := by
      have h1 : 0 < minEigInteraction G b C - 1 := pos_of_mul_pos_right hk2_pos hk2.le
      linarith only [h1]
    have hbar_gt : 1 < maxEigInteraction G b C := lt_of_lt_of_le hmin_gt hlam_le
    have hprod_1 : 1 < maxEigInteraction G b C * LPhi := by
      nlinarith only [hbar_gt, hLPhi_ge]
    have hprod : k1 < k1 * maxEigInteraction G b C * LPhi := by
      rw [mul_assoc]
      exact lt_mul_of_one_lt_right hk1 hprod_1
    rw [alpha1Rate_def] at ha1
    have hsub_cross1 : 0 ≤ k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|) := by positivity
    have hsub3 :
        0 ≤ L * (N : ℝ) * (1 + k1) * (maxEigInteraction G b C + 1) *
          (2 * maxEigInteraction G b C + 1) := by
      positivity
    linarith only [ha1, hprod, hsub_cross1, hsub3]
  · rintro ⟨ha1, ha2⟩
    have hsub1 :
        0 ≤ L * (N : ℝ) * (k3 + 2 * (2 * maxEigInteraction G b C + 1) +
          (1 + k1) * (2 * maxEigInteraction G b C + 1) + 2) := by
      positivity
    have hsub2 : 0 ≤ LPhi * (1 + maxEigInteraction G b C) := by positivity
    have hk2_pos : 0 < k2 * (minEigInteraction G b C - 1) := by linarith only [ha2, hsub1, hsub2]
    have hmin_gt : 1 < minEigInteraction G b C := by
      have h1 : 0 < minEigInteraction G b C - 1 := pos_of_mul_pos_right hk2_pos hk2.le
      linarith only [h1]
    have hbar_gt : 1 < maxEigInteraction G b C := lt_of_lt_of_le hmin_gt hlam_le
    have hprod : 1 < maxEigInteraction G b C * LPhi := by nlinarith only [hbar_gt, hLPhi_ge]
    have hsub3 :
        0 ≤ 4 * L * (N : ℝ) * maxEigInteraction G b C * (maxEigInteraction G b C + 1) := by
      positivity
    linarith only [ha1, hprod, hsub3]

end UnscaledLbDNNBiasAndDecay

end Papers.arxiv_2501_04160
