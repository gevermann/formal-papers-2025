module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.HorizontalAmplitude

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Counterexamples to `c_2 > 0` and Global `n ≥ 0` Monotonicity in Theorem `hor-ampl`

Explicit non-trivial horizontal unitrack counterexamples showing that two clauses in the literal
statement of Theorem `hor-ampl` (Theorem H, `arXiv:2510.10388`, Section 4, `\label{hor-ampl}`)
fail when `r_0 = max x_0 > 1`:

1. `largeRightUnitrack`: an explicit non-trivial `HorizontalUnitrack` with `r_0 > 4` refuting
   `c_2 > 0` in `H(γ_n) ≤ 2n - c_2` (`largeRightUnitrack_not_exists_pos_c2`,
   `largeRightUnitrack_not_exists_pos_c2_ge_one`, `not_theorem_hor_ampl_pos_c2`).
2. `nonMonotoneHorAmplUnitrack`: an explicit non-trivial `HorizontalUnitrack` satisfying
   `H(γ_1) < H(γ_0)`, refuting global `n ≥ 0` monotonicity of `n ↦ H(γ_n)`
   (`horizontalAmplitude_unitrackIter_one_lt_zero`, `not_theorem_hor_ampl_monotone`).

## Main declarations

* `bumpProfile`, `largeRightUnitrack`, `not_isTrivial_largeRightUnitrack`: smooth bump unitrack
  with large rightward excursion `r_0 > 4`.
* `largeRightUnitrack_not_exists_pos_c2`, `largeRightUnitrack_not_exists_pos_c2_ge_one`,
  `not_theorem_hor_ampl_pos_c2`: disproofs of `c_2 > 0` in Theorem `hor-ampl`.
* `asymBumpLeft`, `asymBumpRight`, `nonMonotoneHorAmplUnitrack`,
  `not_isTrivial_nonMonotoneHorAmplUnitrack`: asymmetric bumped unitrack with steep vertical slopes
  near `x_0`'s maximum and `l_1 ≥ -1/2`.
* `horizontalAmplitude_unitrackIter_one_lt_zero`, `not_theorem_hor_ampl_monotone`: proof that
  `H(γ_1) < H(γ_0)` and disproof of global `n ≥ 0` monotonicity in Theorem `hor-ampl`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

private theorem eqOn_deriv_zero_of_eqOn_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : Differentiable ℝ f) (hzero : EqOn f (fun _ ↦ (0 : ℝ)) s) :
    EqOn (deriv f) (fun _ ↦ (0 : ℝ)) s := fun t ht ↦ by
  have hd : HasDerivWithinAt f 0 s t :=
    (hasDerivWithinAt_const t s (0 : ℝ)).congr hzero (hzero ht)
  rw [← (hf t).hasDerivAt.hasDerivWithinAt.derivWithin (hs t ht), hd.derivWithin (hs t ht)]

private theorem bumpedCurve_hasDerivAt (f g : ℝ → ℝ)
    (hf_cd : ContDiff ℝ ∞ f) (hg_cd : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (fun u ↦ planePt (u + f u) (g u)) (planePt (1 + deriv f t) (deriv g t)) t := by
  have hcomb : (fun u : ℝ ↦ planePt (u + f u) (g u)) =
      fun u ↦ (u + f u) • planePt 1 0 + g u • planePt 0 1 := by
    funext u
    apply planePt_ext <;> simp
  have hf : HasDerivAt f (deriv f t) t := (hf_cd.differentiable (by simp) t).hasDerivAt
  have hg : HasDerivAt g (deriv g t) t := (hg_cd.differentiable (by simp) t).hasDerivAt
  have hx : HasDerivAt (fun u ↦ u + f u) (1 + deriv f t) t := (hasDerivAt_id t).add hf
  have hpt : planePt (1 + deriv f t) (deriv g t) =
      (1 + deriv f t) • planePt 1 0 + deriv g t • planePt 0 1 := by
    apply planePt_ext <;> simp
  rw [hcomb, hpt]
  exact (hx.smul_const (planePt 1 0)).add (hg.smul_const (planePt 0 1))

theorem bumpedCurve_isImmersed (f g : ℝ → ℝ)
    (hf_cd : ContDiff ℝ ∞ f) (hg_cd : ContDiff ℝ ∞ g)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, 1 + deriv f t ≠ 0 ∨ deriv g t ≠ 0) :
    (⟨0, 1, fun t ↦ planePt (t + f t) (g t)⟩ : PlanarCurve).IsImmersed := by
  have hcomb : (fun u : ℝ ↦ planePt (u + f u) (g u)) =
      fun u ↦ (u + f u) • planePt 1 0 + g u • planePt 0 1 := by
    funext u
    apply planePt_ext <;> simp
  have hc_cd : ContDiff ℝ ∞ (fun u : ℝ ↦ planePt (u + f u) (g u)) := by
    rw [hcomb]
    exact ((contDiff_id.add hf_cd).smul contDiff_const).add (hg_cd.smul contDiff_const)
  refine ⟨zero_lt_one, hc_cd.contDiffOn, fun t ht ↦ ?_⟩
  change derivWithin (fun u ↦ planePt (u + f u) (g u)) (Icc 0 1) t ≠ 0
  rw [(bumpedCurve_hasDerivAt f g hf_cd hg_cd t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)]
  intro h0
  have hx0 : planeX (planePt (1 + deriv f t) (deriv g t)) = 0 := by rw [h0, planeX_zero]
  have hy0 : planeY (planePt (1 + deriv f t) (deriv g t)) = 0 := by rw [h0, planeY_zero]
  simp only [planeX_planePt, planeY_planePt] at hx0 hy0
  rcases himm t ht with hx | hy
  · exact hx hx0
  · exact hy hy0

theorem bumpedCurve_isHorizontalUnitrack (f g : ℝ → ℝ)
    (hf_cd : ContDiff ℝ ∞ f) (hg_cd : ContDiff ℝ ∞ g)
    (hf_0 : EqOn f (fun _ ↦ (0 : ℝ)) (Iic 0)) (hf_1 : EqOn f (fun _ ↦ (0 : ℝ)) (Ici 1))
    (hg_0 : EqOn g (fun _ ↦ (0 : ℝ)) (Iic 0)) (hg_1 : EqOn g (fun _ ↦ (0 : ℝ)) (Ici 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, 1 + deriv f t ≠ 0 ∨ deriv g t ≠ 0) :
    ImmersedPlanarCurve.IsHorizontalUnitrack
      ⟨⟨0, 1, fun t ↦ planePt (t + f t) (g t)⟩,
        bumpedCurve_isImmersed f g hf_cd hg_cd himm⟩ := by
  let γ : ImmersedPlanarCurve :=
    ⟨⟨0, 1, fun t ↦ planePt (t + f t) (g t)⟩, bumpedCurve_isImmersed f g hf_cd hg_cd himm⟩
  change γ.IsHorizontalUnitrack
  rw [isHorizontalUnitrack_iff_unitTangent]
  let vFun : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ planePt (1 + deriv f u) (deriv g u)
  have hvel_eq : EqOn γ.vel vFun γ.domain := fun t ht ↦
    (bumpedCurve_hasDerivAt f g hf_cd hg_cd t).hasDerivWithinAt.derivWithin
      (γ.uniqueDiffOn_domain t ht)
  have hvcomb : vFun = fun u : ℝ ↦
      (1 + deriv f u) • planePt 1 0 + deriv g u • planePt 0 1 := by
    funext u
    apply planePt_ext <;> simp [vFun]
  have hvel_cd : ContDiff ℝ ∞ vFun := by
    rw [hvcomb]
    exact ((contDiff_const.add (contDiff_infty_iff_deriv.1 hf_cd).2).smul contDiff_const).add
      ((contDiff_infty_iff_deriv.1 hg_cd).2.smul contDiff_const)
  have hcvel_cd : ContDiff ℝ ∞ (fun _ : ℝ ↦ planePt 1 0) := contDiff_const
  have hf_d0 := eqOn_deriv_zero_of_eqOn_zero (uniqueDiffOn_Iic 0)
    (hf_cd.differentiable (by simp)) hf_0
  have hf_d1 := eqOn_deriv_zero_of_eqOn_zero (uniqueDiffOn_Ici 1)
    (hf_cd.differentiable (by simp)) hf_1
  have hg_d0 := eqOn_deriv_zero_of_eqOn_zero (uniqueDiffOn_Iic 0)
    (hg_cd.differentiable (by simp)) hg_0
  have hg_d1 := eqOn_deriv_zero_of_eqOn_zero (uniqueDiffOn_Ici 1)
    (hg_cd.differentiable (by simp)) hg_1
  have hv0_eq : EqOn vFun (fun _ : ℝ ↦ planePt 1 0) (Iic 0) := fun t ht ↦ by
    simp [vFun, hf_d0 ht, hg_d0 ht]
  have hv1_eq : EqOn vFun (fun _ : ℝ ↦ planePt 1 0) (Ici 1) := fun t ht ↦ by
    simp [vFun, hf_d1 ht, hg_d1 ht]
  have hvel_end : ∀ (t₀ : ℝ) (s : Set ℝ), UniqueDiffOn ℝ s → t₀ ∈ s → t₀ ∈ γ.domain →
      EqOn vFun (fun _ : ℝ ↦ planePt 1 0) s →
      ∀ k : ℕ, iteratedDerivWithin k γ.vel γ.domain t₀ =
        iteratedDerivWithin k (fun _ : ℝ ↦ planePt 1 0) γ.domain t₀ :=
    fun t₀ s hs hts htd hvs k ↦ by
      rw [iteratedDerivWithin_congr hvel_eq htd,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hvel_cd.contDiffAt.of_le (by simp)) htd,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hcvel_cd.contDiffAt.of_le (by simp)) htd,
        ← iteratedDerivWithin_eq_iteratedDeriv hs (hvel_cd.contDiffAt.of_le (by simp)) hts,
        ← iteratedDerivWithin_eq_iteratedDeriv hs (hcvel_cd.contDiffAt.of_le (by simp)) hts,
        iteratedDerivWithin_congr hvs hts]
  have hvel_0 := hvel_end γ.a (Iic 0) (uniqueDiffOn_Iic 0) self_mem_Iic γ.a_mem_domain hv0_eq
  have hvel_1 := hvel_end γ.b (Ici 1) (uniqueDiffOn_Ici 1) self_mem_Ici γ.b_mem_domain hv1_eq
  have hunit_0 := iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain
    γ.contDiffOn_vel hcvel_cd.contDiffOn γ.immersed
    (fun _ _ h ↦ by have h1 := congrArg planeX h; simp at h1) γ.a_mem_domain hvel_0
  have hunit_1 := iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain
    γ.contDiffOn_vel hcvel_cd.contDiffOn γ.immersed
    (fun _ _ h ↦ by have h1 := congrArg planeX h; simp at h1) γ.b_mem_domain hvel_1
  have hconst_unit : ∀ t ∈ γ.domain, ‖(planePt 1 0 : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
      planePt 1 0 = planePt 1 0 := fun _ _ ↦ by
    have hn : ‖planePt 1 0‖ = 1 := by
      have hsq : ‖planePt 1 0‖ ^ 2 = 1 := by
        rw [norm_sq_eq_planeX_sq_add_planeY_sq]
        simp
      nlinarith [norm_nonneg (planePt 1 0)]
    rw [hn, inv_one, one_smul]
  refine ⟨?_, ?_, ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
  · change planePt (0 + f 0) (g 0) = planePt 0 0
    rw [hf_0 self_mem_Iic, hg_0 self_mem_Iic, add_zero]
  · change planePt (1 + f 1) (g 1) = planePt 1 0
    rw [hf_1 self_mem_Ici, hg_1 self_mem_Ici, add_zero]
  · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 0 γ.a_mem_domain] using hunit_0 0
  · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 1 γ.b_mem_domain] using hunit_1 0
  · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.a = 0
    rw [hunit_0 k, iteratedDerivWithin_congr hconst_unit γ.a_mem_domain,
      iteratedDerivWithin_const]
    simp [Nat.ne_of_gt hk]
  · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.b = 0
    rw [hunit_1 k, iteratedDerivWithin_congr hconst_unit γ.b_mem_domain,
      iteratedDerivWithin_const]
    simp [Nat.ne_of_gt hk]

/-! ### Counterexample to `c_2 > 0` in Theorem `hor-ampl` -/

/-- Smooth compactly supported bump profile `expNegInvGlue (t * (1 - t))` supported on `(0, 1)`. -/
noncomputable def bumpProfile (t : ℝ) : ℝ :=
  expNegInvGlue (t * (1 - t))

theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

theorem bumpProfile_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpProfile t = 0 := by
  rw [bumpProfile, expNegInvGlue.zero_of_nonpos]
  nlinarith

theorem bumpProfile_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpProfile t = 0 := by
  rw [bumpProfile, expNegInvGlue.zero_of_nonpos]
  nlinarith

theorem iteratedDeriv_bumpProfile_zero (k : ℕ) : iteratedDeriv k bumpProfile 0 = 0 := by
  have hflat : EqOn bumpProfile (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) := fun t ht ↦
    bumpProfile_eq_zero_of_nonpos ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (0 : ℝ))
      (contDiff_bumpProfile.contDiffAt.of_le (by simp)) self_mem_Iic,
    iteratedDerivWithin_congr hflat self_mem_Iic,
    iteratedDerivWithin_const]
  simp

theorem iteratedDeriv_bumpProfile_one (k : ℕ) : iteratedDeriv k bumpProfile 1 = 0 := by
  have hflat : EqOn bumpProfile (fun _ : ℝ ↦ (0 : ℝ)) (Ici 1) := fun t ht ↦
    bumpProfile_eq_zero_of_one_le ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 : ℝ))
      (contDiff_bumpProfile.contDiffAt.of_le (by simp)) self_mem_Ici,
    iteratedDerivWithin_congr hflat self_mem_Ici,
    iteratedDerivWithin_const]
  simp

/-- Explicit smooth horizontal unitrack `t ↦ (t + 200 * β(t), β(t))` on `[0, 1]` with large
rightmost excursion `r_0 > 4`, witnessing that `c_2` in `H(γ_n) ≤ 2n - c_2` cannot always be
positive. -/
noncomputable def largeRightUnitrack : HorizontalUnitrack :=
  have himm : ∀ t ∈ Icc (0 : ℝ) 1,
      1 + deriv (fun u ↦ 200 * bumpProfile u) t ≠ 0 ∨ deriv bumpProfile t ≠ 0 := by
    intro t _
    by_cases h : deriv bumpProfile t = 0
    · left
      rw [deriv_const_mul _ ((contDiff_bumpProfile.differentiable (by simp)) t), h]
      norm_num
    · exact Or.inr h
  ⟨⟨⟨0, 1, fun t ↦ planePt (t + 200 * bumpProfile t) (bumpProfile t)⟩,
      bumpedCurve_isImmersed (fun u ↦ 200 * bumpProfile u) bumpProfile
        (contDiff_const.mul contDiff_bumpProfile) contDiff_bumpProfile himm⟩,
    bumpedCurve_isHorizontalUnitrack (fun u ↦ 200 * bumpProfile u) bumpProfile
      (contDiff_const.mul contDiff_bumpProfile) contDiff_bumpProfile
      (fun t ht ↦ by simp [bumpProfile_eq_zero_of_nonpos ht])
      (fun t ht ↦ by simp [bumpProfile_eq_zero_of_one_le ht])
      (fun t ht ↦ bumpProfile_eq_zero_of_nonpos ht)
      (fun t ht ↦ bumpProfile_eq_zero_of_one_le ht) himm⟩

theorem not_isTrivial_largeRightUnitrack : ¬ largeRightUnitrack.IsTrivial := by
  intro htriv
  have hmem : (1 / 2 : ℝ) ∈ largeRightUnitrack.domain := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  have h0 := htriv (1 / 2) hmem
  have hy_eq : largeRightUnitrack.y (1 / 2) = bumpProfile (1 / 2) :=
    planeY_planePt _ _
  rw [hy_eq] at h0
  have hpos : 0 < bumpProfile (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  linarith

/-- Witness showing that `c_2` in `H(γ_n) ≤ 2n - c_2` cannot always be positive (`c_2 < 0` is
necessary when `r_0` is large). -/
theorem largeRightUnitrack_not_exists_pos_c2 :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ,
      horizontalAmplitude (unitrackIter largeRightUnitrack n).toCurve.1 ≤ 2 * (n : ℝ) - c₂ := by
  rintro ⟨c₂, hc₂_pos, hbound⟩
  have h0 := hbound 0
  rw [unitrackIter_zero, Nat.cast_zero, mul_zero, zero_sub] at h0
  have hmem : (1 / 2 : ℝ) ∈ largeRightUnitrack.toCurve.domain := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  have hxhalf :
      (1 / 2 : ℝ) + 200 * bumpProfile (1 / 2) ≤ rightMostX largeRightUnitrack.toCurve.1 := by
    have h := x_le_rightMostX (γ := largeRightUnitrack.toCurve) hmem
    have hx_eq : largeRightUnitrack.toCurve.x (1 / 2) =
        (1 / 2 : ℝ) + 200 * bumpProfile (1 / 2) :=
      planeX_planePt _ _
    rwa [hx_eq] at h
  have hl0 : leftMostX largeRightUnitrack.toCurve.1 ≤ 0 := by
    have h := leftMostX_le_x (γ := largeRightUnitrack.toCurve)
      largeRightUnitrack.toCurve.a_mem_domain
    have hxa : largeRightUnitrack.toCurve.x largeRightUnitrack.toCurve.a = 0 :=
      largeRightUnitrack.x_a
    linarith
  have hexp_pos : 0 < bumpProfile (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [horizontalAmplitude_eq_rightMostX_sub_leftMostX] at h0
  linarith

/-- Full negated universal disproof showing that the literal `c_2 > 0` assertion in Theorem
`hor-ampl` fails on `HorizontalUnitrack`. -/
theorem not_theorem_hor_ampl_pos_c2 :
    ¬ ∀ γ₀ : HorizontalUnitrack, ¬ γ₀.IsTrivial →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ,
        (n : ℝ) - c₁ ≤ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 ∧
        horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 ≤ 2 * (n : ℝ) - c₂ := by
  intro h
  obtain ⟨_, c₂, _, hc₂_pos, hb⟩ := h largeRightUnitrack not_isTrivial_largeRightUnitrack
  exact largeRightUnitrack_not_exists_pos_c2 ⟨c₂, hc₂_pos, fun n ↦ (hb n).2⟩

/-- Even if the upper bound `H(γ_n) ≤ 2n - c_2` is only required for `n ≥ 1`, `c_2` still cannot
always be positive for `largeRightUnitrack`. -/
theorem largeRightUnitrack_not_exists_pos_c2_ge_one :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      horizontalAmplitude (unitrackIter largeRightUnitrack n).toCurve.1 ≤ 2 * (n : ℝ) - c₂ := by
  rintro ⟨c₂, hc₂_pos, hbound⟩
  have h1 := hbound 1 le_rfl
  rw [Nat.cast_one, mul_one] at h1
  have hmem : (1 / 2 : ℝ) ∈ largeRightUnitrack.toCurve.domain := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  have hxhalf :
      (1 / 2 : ℝ) + 200 * bumpProfile (1 / 2) ≤ rightMostX largeRightUnitrack.toCurve.1 := by
    have h := x_le_rightMostX (γ := largeRightUnitrack.toCurve) hmem
    have hx_eq : largeRightUnitrack.toCurve.x (1 / 2) =
        (1 / 2 : ℝ) + 200 * bumpProfile (1 / 2) :=
      planeX_planePt _ _
    rwa [hx_eq] at h
  have hexp4_lt : Real.exp 4 < 55 := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1_lt (Real.exp_pos 1).le (by norm_num)
    rw [h4]
    linarith [show (2.72 : ℝ) ^ 4 < 55 by norm_num]
  have hb_gt : (1 / 55 : ℝ) < bumpProfile (1 / 2) := by
    have hb_eq : bumpProfile (1 / 2) = Real.exp (-4) := by
      rw [bumpProfile, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num, expNegInvGlue]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
      congr 1
      norm_num
    rw [hb_eq, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 4)).mpr hexp4_lt
  have hr0_gt : (4 : ℝ) < rightMostX largeRightUnitrack.toCurve.1 := by
    linarith
  have hr_drop := rightMostX_sub_unitrackMap_le_one largeRightUnitrack
  have hr1_gt : (3 : ℝ) < rightMostX (unitrackIter largeRightUnitrack 1).toCurve.1 := by
    rw [unitrackIter_succ, unitrackIter_zero]
    linarith
  have hl1_le0 : leftMostX (unitrackIter largeRightUnitrack 1).toCurve.1 ≤ 0 := by
    have h := leftMostX_le_x (γ := (unitrackIter largeRightUnitrack 1).toCurve)
      (unitrackIter largeRightUnitrack 1).toCurve.a_mem_domain
    have hxa : (unitrackIter largeRightUnitrack 1).toCurve.x
        (unitrackIter largeRightUnitrack 1).toCurve.a = 0 :=
      (unitrackIter largeRightUnitrack 1).x_a
    linarith
  rw [horizontalAmplitude_eq_rightMostX_sub_leftMostX] at h1
  linarith

/-! ### Elementary `expNegInvGlue` derivative and exponential bounds -/

private theorem hasDerivAt_expNegInvGlue (u : ℝ) :
    HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

private theorem deriv_expNegInvGlue (u : ℝ) :
    deriv expNegInvGlue u = u⁻¹ ^ 2 * expNegInvGlue u :=
  (hasDerivAt_expNegInvGlue u).deriv

private theorem deriv_expNegInvGlue_nonneg (u : ℝ) : 0 ≤ deriv expNegInvGlue u := by
  rw [deriv_expNegInvGlue]
  exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg u)

private theorem deriv_expNegInvGlue_le_four (u : ℝ) : deriv expNegInvGlue u ≤ 4 := by
  rw [deriv_expNegInvGlue]
  rcases le_or_gt u 0 with hu | hu
  · rw [expNegInvGlue.zero_of_nonpos hu, mul_zero]
    norm_num
  · have hexp_eq : expNegInvGlue u = Real.exp (-u⁻¹) := by
      simp [expNegInvGlue, not_le.mpr hu]
    rw [hexp_eq, Real.exp_neg]
    have hlin : (2 * u)⁻¹ + 1 ≤ Real.exp ((2 * u)⁻¹) := by
      simpa [one_div] using Real.add_one_le_exp ((2 * u)⁻¹)
    have hle : (2 * u)⁻¹ ≤ Real.exp ((2 * u)⁻¹) := by linarith
    have hsq : ((2 * u)⁻¹) ^ 2 ≤ (Real.exp ((2 * u)⁻¹)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have hlhs : ((2 * u)⁻¹) ^ 2 = u⁻¹ ^ 2 / 4 := by ring
    have hrhs : (Real.exp ((2 * u)⁻¹)) ^ 2 = Real.exp (u⁻¹) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hlhs, hrhs] at hsq
    have hpos : 0 < Real.exp (u⁻¹) := Real.exp_pos _
    calc u⁻¹ ^ 2 * (Real.exp (u⁻¹))⁻¹
        ≤ (4 * Real.exp (u⁻¹)) * (Real.exp (u⁻¹))⁻¹ := by
          gcongr
          linarith
      _ = 4 := by field_simp [hpos.ne']

private theorem one_div_three_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three

private theorem one_div_nine_lt_exp_neg_two : (1 / 9 : ℝ) < Real.exp (-2) := by
  have h2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h1 : (1 / 3 : ℝ) < Real.exp (-1) := one_div_three_lt_exp_neg_one
  rw [h2]
  nlinarith

private theorem one_div_72_lt_exp_neg_five_eighths_sub :
    (1 / 72 : ℝ) < Real.exp (-5 / 8) - Real.exp (-2 / 3) := by
  have h1 : Real.exp (-5 / 8) = Real.exp (-2 / 3) * Real.exp (1 / 24) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have h2 : (1 / 24 : ℝ) < Real.exp (1 / 24) - 1 := by
    linarith [Real.add_one_lt_exp (show (1 / 24 : ℝ) ≠ 0 by norm_num)]
  have h3 : (1 / 3 : ℝ) < Real.exp (-2 / 3) :=
    one_div_three_lt_exp_neg_one.trans_le (Real.exp_le_exp.mpr (by norm_num))
  rw [h1]
  nlinarith

/-! ### Counterexample to global `n ≥ 0` monotonicity in Theorem `hor-ampl` -/

/-- Left-skewed smooth bump profile supported on `(0, 4 / 5)` with maximum at `t = 2 / 5`. -/
noncomputable def asymBumpLeft (t : ℝ) : ℝ :=
  expNegInvGlue (10 * t * (4 / 5 - t))

/-- Right-skewed smooth bump profile supported on `(3 / 20, 1)` with maximum at `t = 23 / 40`. -/
noncomputable def asymBumpRight (t : ℝ) : ℝ :=
  expNegInvGlue (10 * (t - 3 / 20) * (1 - t))

theorem asymBumpLeft_def (t : ℝ) :
    asymBumpLeft t = expNegInvGlue (10 * t * (4 / 5 - t)) :=
  rfl

theorem asymBumpRight_def (t : ℝ) :
    asymBumpRight t = expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) :=
  rfl

theorem contDiff_asymBumpLeft : ContDiff ℝ ∞ asymBumpLeft :=
  (expNegInvGlue.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))

theorem contDiff_asymBumpRight : ContDiff ℝ ∞ asymBumpRight :=
  (expNegInvGlue.contDiff (n := ⊤)).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

theorem asymBumpLeft_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : asymBumpLeft t = 0 := by
  rw [asymBumpLeft, expNegInvGlue.zero_of_nonpos]
  nlinarith

theorem asymBumpLeft_eq_zero_of_four_fifths_le {t : ℝ} (ht : 4 / 5 ≤ t) :
    asymBumpLeft t = 0 := by
  rw [asymBumpLeft, expNegInvGlue.zero_of_nonpos]
  nlinarith

theorem asymBumpRight_eq_zero_of_le {t : ℝ} (ht : t ≤ 3 / 20) :
    asymBumpRight t = 0 := by
  rw [asymBumpRight, expNegInvGlue.zero_of_nonpos]
  nlinarith

theorem asymBumpRight_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    asymBumpRight t = 0 := by
  rw [asymBumpRight, expNegInvGlue.zero_of_nonpos]
  nlinarith

private theorem hasDerivAt_asymBumpLeft (t : ℝ) :
    HasDerivAt asymBumpLeft
      (deriv expNegInvGlue (10 * t * (4 / 5 - t)) * (8 - 20 * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 10 * u) (10 * 1) t :=
    (hasDerivAt_id' t).const_mul 10
  have h2 : HasDerivAt (fun u : ℝ ↦ 4 / 5 - u) (0 - 1) t :=
    (hasDerivAt_const t (4 / 5 : ℝ)).sub (hasDerivAt_id' t)
  have hu : HasDerivAt (fun u : ℝ ↦ 10 * u * (4 / 5 - u)) (8 - 20 * t) t := by
    have hm := h1.mul h2
    change HasDerivAt (fun u : ℝ ↦ 10 * u * (4 / 5 - u))
      ((10 * 1) * (4 / 5 - t) + (10 * t) * (0 - 1)) t at hm
    exact hm.congr_deriv (by ring)
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (10 * t * (4 / 5 - t)))
      (10 * t * (4 / 5 - t)) := by
    rw [deriv_expNegInvGlue]
    exact hasDerivAt_expNegInvGlue _
  exact hg.comp t hu

private theorem hasDerivAt_asymBumpRight (t : ℝ) :
    HasDerivAt asymBumpRight
      (deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) * (23 / 2 - 20 * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 10 * (u - 3 / 20)) (10 * (1 - 0)) t :=
    ((hasDerivAt_id' t).sub (hasDerivAt_const t (3 / 20 : ℝ))).const_mul 10
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
  have hu : HasDerivAt (fun u : ℝ ↦ 10 * (u - 3 / 20) * (1 - u)) (23 / 2 - 20 * t) t := by
    have hm := h1.mul h2
    change HasDerivAt (fun u : ℝ ↦ 10 * (u - 3 / 20) * (1 - u))
      ((10 * (1 - 0)) * (1 - t) + (10 * (t - 3 / 20)) * (0 - 1)) t at hm
    exact hm.congr_deriv (by ring)
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)))
      (10 * (t - 3 / 20) * (1 - t)) := by
    rw [deriv_expNegInvGlue]
    exact hasDerivAt_expNegInvGlue _
  exact hg.comp t hu

private theorem deriv_asymBumpLeft (t : ℝ) :
    deriv asymBumpLeft t = deriv expNegInvGlue (10 * t * (4 / 5 - t)) * (8 - 20 * t) :=
  (hasDerivAt_asymBumpLeft t).deriv

private theorem deriv_asymBumpRight (t : ℝ) :
    deriv asymBumpRight t =
      deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) * (23 / 2 - 20 * t) :=
  (hasDerivAt_asymBumpRight t).deriv

private theorem deriv_asymBumpLeft_eq_zero_of_four_fifths_le {t : ℝ} (ht : 4 / 5 ≤ t) :
    deriv asymBumpLeft t = 0 := by
  rw [deriv_asymBumpLeft, deriv_expNegInvGlue, expNegInvGlue.zero_of_nonpos (by nlinarith)]
  simp

private theorem deriv_asymBumpRight_eq_zero_of_le {t : ℝ} (ht : t ≤ 3 / 20) :
    deriv asymBumpRight t = 0 := by
  rw [deriv_asymBumpRight, deriv_expNegInvGlue, expNegInvGlue.zero_of_nonpos (by nlinarith)]
  simp

private theorem abs_deriv_asymBumpLeft_le (t : ℝ) : |deriv asymBumpLeft t| ≤ 32 := by
  rw [deriv_asymBumpLeft]
  rcases le_or_gt (10 * t * (4 / 5 - t)) 0 with hu | hu
  · have h0 : deriv expNegInvGlue (10 * t * (4 / 5 - t)) = 0 := by
      rw [deriv_expNegInvGlue, expNegInvGlue.zero_of_nonpos hu, mul_zero]
    rw [h0, zero_mul, abs_zero]
    norm_num
  · have ht0 : 0 < t := by nlinarith
    have ht1 : t < 4 / 5 := by nlinarith
    have hd_nn : 0 ≤ deriv expNegInvGlue (10 * t * (4 / 5 - t)) :=
      deriv_expNegInvGlue_nonneg _
    have hd_le : deriv expNegInvGlue (10 * t * (4 / 5 - t)) ≤ 4 :=
      deriv_expNegInvGlue_le_four _
    have habs : |8 - 20 * t| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg hd_nn]
    calc deriv expNegInvGlue (10 * t * (4 / 5 - t)) * |8 - 20 * t|
        ≤ 4 * 8 := mul_le_mul hd_le habs (abs_nonneg _) (by norm_num)
      _ = 32 := by norm_num

theorem nonMonotone_immersed_aux {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 + 500 * deriv asymBumpLeft t ≠ 0 ∨ 2000000 * deriv asymBumpRight t ≠ 0 := by
  rcases le_or_gt t (3 / 20) with ht1 | ht1
  · left
    have h8 : 0 ≤ 8 - 20 * t := by linarith
    have hd_nn : 0 ≤ deriv asymBumpLeft t := by
      rw [deriv_asymBumpLeft]
      exact mul_nonneg (deriv_expNegInvGlue_nonneg _) h8
    linarith
  · rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · left
      rw [deriv_asymBumpLeft_eq_zero_of_four_fifths_le (by norm_num)]
      norm_num
    · by_cases hmid : t = 23 / 40
      · subst hmid
        left
        have hu_pos : (0 : ℝ) < 10 * (23 / 40) * (4 / 5 - 23 / 40) := by norm_num
        have hexp : expNegInvGlue (10 * (23 / 40 : ℝ) * (4 / 5 - 23 / 40)) =
            Real.exp (-(10 * (23 / 40 : ℝ) * (4 / 5 - 23 / 40))⁻¹) := by
          rw [expNegInvGlue, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu_pos))]
        have hexp_gt :
            (1 / 3 : ℝ) < Real.exp (-(10 * (23 / 40 : ℝ) * (4 / 5 - 23 / 40))⁻¹) := by
          refine one_div_three_lt_exp_neg_one.trans_le (Real.exp_le_exp.mpr ?_)
          norm_num
        have hd_gt :
            (1 / 12 : ℝ) < deriv expNegInvGlue (10 * (23 / 40 : ℝ) * (4 / 5 - 23 / 40)) := by
          rw [deriv_expNegInvGlue, hexp]
          have hsq : (1 / 4 : ℝ) < (10 * (23 / 40 : ℝ) * (4 / 5 - 23 / 40))⁻¹ ^ 2 := by
            norm_num
          nlinarith
        rw [deriv_asymBumpLeft]
        have hslope : (8 - 20 * (23 / 40 : ℝ)) = -7 / 2 := by norm_num
        rw [hslope]
        linarith
      · right
        have hu_pos : 0 < 10 * (t - 3 / 20) * (1 - t) :=
          mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht1)) (sub_pos.mpr ht2)
        have hd_pos : 0 < deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) := by
          rw [deriv_expNegInvGlue]
          exact mul_pos (sq_pos_of_pos (inv_pos.mpr hu_pos)) (expNegInvGlue.pos_of_pos hu_pos)
        have hne : 23 / 2 - 20 * t ≠ 0 := fun h ↦ hmid (by linarith)
        rw [deriv_asymBumpRight]
        exact mul_ne_zero (by norm_num) (mul_ne_zero hd_pos.ne' hne)

/-- Explicit smooth non-trivial horizontal unitrack `t ↦ (t + 500 * β_L(t), 2000000 * β_R(t))`
on `[0, 1]` satisfying `H(γ_1) < H(γ_0)`, refuting global `n ≥ 0` monotonicity in Theorem
`hor-ampl`. -/
noncomputable def nonMonotoneHorAmplUnitrack : HorizontalUnitrack :=
  have himm : ∀ t ∈ Icc (0 : ℝ) 1,
      1 + deriv (fun u ↦ 500 * asymBumpLeft u) t ≠ 0 ∨
        deriv (fun u ↦ 2000000 * asymBumpRight u) t ≠ 0 := fun t ht ↦ by
    rw [deriv_const_mul _ ((contDiff_asymBumpLeft.differentiable (by simp)) t),
      deriv_const_mul _ ((contDiff_asymBumpRight.differentiable (by simp)) t)]
    exact nonMonotone_immersed_aux ht
  ⟨⟨⟨0, 1, fun t ↦ planePt (t + 500 * asymBumpLeft t) (2000000 * asymBumpRight t)⟩,
      bumpedCurve_isImmersed (fun u ↦ 500 * asymBumpLeft u) (fun u ↦ 2000000 * asymBumpRight u)
        (contDiff_const.mul contDiff_asymBumpLeft) (contDiff_const.mul contDiff_asymBumpRight)
        himm⟩,
    bumpedCurve_isHorizontalUnitrack (fun u ↦ 500 * asymBumpLeft u)
      (fun u ↦ 2000000 * asymBumpRight u) (contDiff_const.mul contDiff_asymBumpLeft)
      (contDiff_const.mul contDiff_asymBumpRight)
      (fun t ht ↦ by simp [asymBumpLeft_eq_zero_of_nonpos ht])
      (fun t ht ↦ by
        have h45 : (4 / 5 : ℝ) ≤ t := le_trans (by norm_num) (show (1 : ℝ) ≤ t from ht)
        simp [asymBumpLeft_eq_zero_of_four_fifths_le h45])
      (fun t ht ↦ by
        have h320 : t ≤ 3 / 20 := le_trans (show t ≤ 0 from ht) (by norm_num)
        simp [asymBumpRight_eq_zero_of_le h320])
      (fun t ht ↦ by simp [asymBumpRight_eq_zero_of_one_le ht]) himm⟩

theorem not_isTrivial_nonMonotoneHorAmplUnitrack : ¬ nonMonotoneHorAmplUnitrack.IsTrivial := by
  intro htriv
  have hmem : (23 / 40 : ℝ) ∈ nonMonotoneHorAmplUnitrack.domain := by
    change (23 / 40 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  have h0 := htriv (23 / 40) hmem
  have hy_eq : nonMonotoneHorAmplUnitrack.y (23 / 40) = 2000000 * asymBumpRight (23 / 40) :=
    planeY_planePt _ _
  rw [hy_eq] at h0
  have hpos : 0 < asymBumpRight (23 / 40) := expNegInvGlue.pos_of_pos (by norm_num)
  linarith

private theorem nonMonotone_x_eq (t : ℝ) :
    nonMonotoneHorAmplUnitrack.x t = t + 500 * asymBumpLeft t :=
  planeX_planePt _ _

private theorem nonMonotone_vel_x {t : ℝ} (ht : t ∈ nonMonotoneHorAmplUnitrack.domain) :
    planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t) = 1 + 500 * deriv asymBumpLeft t := by
  have ht' : t ∈ nonMonotoneHorAmplUnitrack.toCurve.domain := ht
  rw [← nonMonotoneHorAmplUnitrack.toCurve.derivWithin_x ht']
  have hx : HasDerivAt nonMonotoneHorAmplUnitrack.toCurve.x
      (1 + 500 * deriv asymBumpLeft t) t := by
    have hfun : nonMonotoneHorAmplUnitrack.toCurve.x = fun u : ℝ ↦ u + 500 * asymBumpLeft u := by
      funext u
      exact planeX_planePt _ _
    rw [hfun]
    exact (hasDerivAt_id t).add ((hasDerivAt_asymBumpLeft t).const_mul 500 |>.congr_deriv (by
      rw [deriv_asymBumpLeft]))
  exact hx.hasDerivWithinAt.derivWithin
    (nonMonotoneHorAmplUnitrack.toCurve.uniqueDiffOn_domain t ht')

private theorem nonMonotone_vel_y {t : ℝ} (ht : t ∈ nonMonotoneHorAmplUnitrack.domain) :
    planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t) = 2000000 * deriv asymBumpRight t := by
  have ht' : t ∈ nonMonotoneHorAmplUnitrack.toCurve.domain := ht
  rw [← nonMonotoneHorAmplUnitrack.toCurve.derivWithin_y ht']
  have hy : HasDerivAt nonMonotoneHorAmplUnitrack.toCurve.y
      (2000000 * deriv asymBumpRight t) t := by
    have hfun : nonMonotoneHorAmplUnitrack.toCurve.y =
        fun u : ℝ ↦ 2000000 * asymBumpRight u := by
      funext u
      exact planeY_planePt _ _
    rw [hfun]
    exact (hasDerivAt_asymBumpRight t).const_mul 2000000 |>.congr_deriv (by
      rw [deriv_asymBumpRight])
  exact hy.hasDerivWithinAt.derivWithin
    (nonMonotoneHorAmplUnitrack.toCurve.uniqueDiffOn_domain t ht')

private theorem abs_vel_x_le {t : ℝ} (ht : t ∈ nonMonotoneHorAmplUnitrack.domain) :
    |planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)| ≤ 16001 := by
  rw [nonMonotone_vel_x ht]
  have h1 := abs_deriv_asymBumpLeft_le t
  calc |1 + 500 * deriv asymBumpLeft t|
      ≤ |1| + |500 * deriv asymBumpLeft t| := abs_add_le _ _
    _ = 1 + 500 * |deriv asymBumpLeft t| := by
      rw [abs_one, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 1 + 500 * 32 := by linarith
    _ = 16001 := by norm_num

private theorem abs_planeX_unitTangent_le_one_fifth {t : ℝ}
    (ht : t ∈ nonMonotoneHorAmplUnitrack.domain)
    (hsteep : 5 * |planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)| ≤
      |planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)|) :
    |planeX (nonMonotoneHorAmplUnitrack.unitTangent t)| ≤ 1 / 5 := by
  have ht' : t ∈ nonMonotoneHorAmplUnitrack.toCurve.domain := ht
  have h1 : ‖nonMonotoneHorAmplUnitrack.toCurve.unitTangent t‖ ^ 2 = 1 := by
    rw [nonMonotoneHorAmplUnitrack.toCurve.norm_unitTangent ht', one_pow]
  rw [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
  have hsq_rel :
      25 * (planeX (nonMonotoneHorAmplUnitrack.toCurve.unitTangent t)) ^ 2 ≤
        (planeY (nonMonotoneHorAmplUnitrack.toCurve.unitTangent t)) ^ 2 := by
    change 25 * (planeX (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ •
        nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2 ≤
      (planeY (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ •
        nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2
    rw [planeX_smul, planeY_smul]
    have hsq_xy : 25 * (planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2 ≤
        (planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2 := by
      have hsq : (5 * |planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)|) ^ 2 ≤
          (|planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsteep 2
      simpa [mul_pow, sq_abs, show (5 : ℝ) ^ 2 = 25 by norm_num] using hsq
    calc 25 * (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ *
          planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2
        = (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹) ^ 2 *
          (25 * (planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2) := by ring
      _ ≤ (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹) ^ 2 *
          (planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2 := by
        gcongr
      _ = (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ *
          planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)) ^ 2 := by ring
  have htx_sq : planeX (nonMonotoneHorAmplUnitrack.unitTangent t) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    change planeX (nonMonotoneHorAmplUnitrack.toCurve.unitTangent t) ^ 2 ≤ (1 / 5 : ℝ) ^ 2
    nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' htx_sq (by norm_num))

private theorem nonMonotone_steep_y {t : ℝ} (ht : t ∈ nonMonotoneHorAmplUnitrack.domain)
    (hu_low : 1 / 2 ≤ 10 * (t - 3 / 20) * (1 - t))
    (hslope : 3 / 2 ≤ |23 / 2 - 20 * t|) :
    5 * |planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t)| ≤
      |planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)| := by
  have hu_pos : 0 < 10 * (t - 3 / 20) * (1 - t) := by linarith
  have hu_le : 10 * (t - 3 / 20) * (1 - t) ≤ 2 := by
    have hsq : 0 ≤ (t - 23 / 40) ^ 2 := sq_nonneg _
    nlinarith
  have hinv_ge : (1 / 2 : ℝ) ≤ (10 * (t - 3 / 20) * (1 - t))⁻¹ := by
    have hinv := inv_anti₀ hu_pos hu_le
    linarith
  have hexp_eq : expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) =
      Real.exp (-(10 * (t - 3 / 20) * (1 - t))⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hu_pos]
  have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-(10 * (t - 3 / 20) * (1 - t))⁻¹) := by
    refine one_div_nine_lt_exp_neg_two.le.trans (Real.exp_le_exp.mpr ?_)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hu_low
    linarith
  have hd_ge : (1 / 36 : ℝ) ≤ deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) := by
    rw [deriv_expNegInvGlue, hexp_eq]
    have hsq : (1 / 4 : ℝ) ≤ (10 * (t - 3 / 20) * (1 - t))⁻¹ ^ 2 := by nlinarith
    nlinarith
  have hy_ge : 83000 ≤ |planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t)| := by
    rw [nonMonotone_vel_y ht, deriv_asymBumpRight, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num), abs_of_nonneg (deriv_expNegInvGlue_nonneg _)]
    calc (83000 : ℝ) ≤ 2000000 * ((1 / 36 : ℝ) * (3 / 2 : ℝ)) := by norm_num
      _ ≤ 2000000 * (deriv expNegInvGlue (10 * (t - 3 / 20) * (1 - t)) * |23 / 2 - 20 * t|) := by
        gcongr
  have hx_le := abs_vel_x_le ht
  linarith

private theorem nonMonotone_leftMost_zero :
    leftMostX nonMonotoneHorAmplUnitrack.toCurve.1 = 0 := by
  refine le_antisymm ?_ ?_
  · have h := leftMostX_le_x (γ := nonMonotoneHorAmplUnitrack.toCurve)
      nonMonotoneHorAmplUnitrack.toCurve.a_mem_domain
    have hxa : nonMonotoneHorAmplUnitrack.toCurve.x nonMonotoneHorAmplUnitrack.toCurve.a = 0 :=
      nonMonotoneHorAmplUnitrack.x_a
    linarith
  · refine le_csInf ((nonempty_Icc.mpr nonMonotoneHorAmplUnitrack.hab.le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    change 0 ≤ nonMonotoneHorAmplUnitrack.x t
    rw [nonMonotone_x_eq]
    have ht0 : 0 ≤ t := ht.1
    have hnn : 0 ≤ asymBumpLeft t := expNegInvGlue.nonneg _
    linarith

private theorem nonMonotone_one_rightMost_le :
    rightMostX (unitrackIter nonMonotoneHorAmplUnitrack 1).toCurve.1 ≤
      rightMostX nonMonotoneHorAmplUnitrack.toCurve.1 - 4 / 5 := by
  have hr0_ge : 2 / 5 + 500 * Real.exp (-5 / 8) ≤
      rightMostX nonMonotoneHorAmplUnitrack.toCurve.1 := by
    have hmem : (2 / 5 : ℝ) ∈ nonMonotoneHorAmplUnitrack.toCurve.domain := by
      change (2 / 5 : ℝ) ∈ Icc (0 : ℝ) 1
      norm_num
    have h := x_le_rightMostX (γ := nonMonotoneHorAmplUnitrack.toCurve) hmem
    have hx_eq : nonMonotoneHorAmplUnitrack.toCurve.x (2 / 5) =
        2 / 5 + 500 * Real.exp (-5 / 8) := by
      change nonMonotoneHorAmplUnitrack.x (2 / 5) = _
      rw [nonMonotone_x_eq, asymBumpLeft,
        show 10 * (2 / 5 : ℝ) * (4 / 5 - 2 / 5) = 8 / 5 by norm_num, expNegInvGlue,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
      congr 1
      norm_num
    linarith
  rw [unitrackIter_succ, unitrackIter_zero]
  refine csSup_le ((nonempty_Icc.mpr nonMonotoneHorAmplUnitrack.hab.le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  change (unitrackMap nonMonotoneHorAmplUnitrack).x t ≤
    rightMostX nonMonotoneHorAmplUnitrack.toCurve.1 - 4 / 5
  rw [unitrackMap_x]
  have ht_dom : t ∈ nonMonotoneHorAmplUnitrack.domain := ht
  by_cases ht_outer : t ≤ 1 / 4 ∨ 1 / 2 < t
  · have hu_le : 10 * t * (4 / 5 - t) ≤ 3 / 2 := by
      have hsq : 1 / 100 ≤ (t - 2 / 5) ^ 2 := by
        rcases ht_outer with ht_lo | ht_hi
        · have h : t - 2 / 5 ≤ -1 / 10 := by linarith
          nlinarith
        · have h : 1 / 10 ≤ t - 2 / 5 := by linarith
          nlinarith
      nlinarith
    have hb_le : asymBumpLeft t ≤ Real.exp (-2 / 3) := by
      rw [asymBumpLeft]
      refine (expNegInvGlue.monotone hu_le).trans_eq ?_
      rw [expNegInvGlue, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
      congr 1
      norm_num
    have hx_le : nonMonotoneHorAmplUnitrack.x t ≤ 1 + 500 * Real.exp (-2 / 3) := by
      rw [nonMonotone_x_eq]; linarith [show t ≤ 1 from ht.2]
    have hTx : planeX (nonMonotoneHorAmplUnitrack.unitTangent t) ≤ 1 :=
      planeX_unitTangent_le_one nonMonotoneHorAmplUnitrack.toCurve ht_dom
    linarith [one_div_72_lt_exp_neg_five_eighths_sub]
  · push Not at ht_outer
    have hu_low : 1 / 2 ≤ 10 * (t - 3 / 20) * (1 - t) := by
      have h1 : 1 / 10 ≤ t - 3 / 20 := by linarith [ht_outer.1]
      have h2 : 1 / 2 ≤ 1 - t := by linarith [ht_outer.2]
      nlinarith
    have hslope : 3 / 2 ≤ |23 / 2 - 20 * t| :=
      (show 3 / 2 ≤ 23 / 2 - 20 * t by linarith [ht_outer.2]).trans (le_abs_self _)
    have hTx := (abs_le.mp (abs_planeX_unitTangent_le_one_fifth ht_dom
      (nonMonotone_steep_y ht_dom hu_low hslope))).2
    have hx : nonMonotoneHorAmplUnitrack.x t ≤ rightMostX nonMonotoneHorAmplUnitrack.toCurve.1 :=
      x_le_rightMostX (γ := nonMonotoneHorAmplUnitrack.toCurve) ht_dom
    linarith

private theorem nonMonotone_one_leftMost_ge :
    -(1 / 2 : ℝ) ≤ leftMostX (unitrackIter nonMonotoneHorAmplUnitrack 1).toCurve.1 := by
  rw [unitrackIter_succ, unitrackIter_zero]
  refine le_csInf ((nonempty_Icc.mpr nonMonotoneHorAmplUnitrack.hab.le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  change -(1 / 2 : ℝ) ≤ (unitrackMap nonMonotoneHorAmplUnitrack).x t
  rw [unitrackMap_x]
  have ht_dom : t ∈ nonMonotoneHorAmplUnitrack.domain := ht
  have hb_nn : 0 ≤ asymBumpLeft t := expNegInvGlue.nonneg _
  rcases le_or_gt t (3 / 20) with ht1 | ht1
  · have hy0 : planeY (nonMonotoneHorAmplUnitrack.toCurve.vel t) = 0 := by
      rw [nonMonotone_vel_y ht_dom, deriv_asymBumpRight_eq_zero_of_le ht1, mul_zero]
    have hx_ge1 : 1 ≤ planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t) := by
      rw [nonMonotone_vel_x ht_dom, deriv_asymBumpLeft]
      have hd_nn := deriv_expNegInvGlue_nonneg (10 * t * (4 / 5 - t))
      have h8 : 0 ≤ 8 - 20 * t := by linarith
      nlinarith
    have hnorm : ‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖ =
        planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t) := by
      have hsq : ‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖ ^ 2 =
          planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t) ^ 2 := by
        rw [norm_sq_eq_planeX_sq_add_planeY_sq, hy0]; ring
      nlinarith [norm_nonneg (nonMonotoneHorAmplUnitrack.toCurve.vel t)]
    have hTx1 : planeX (nonMonotoneHorAmplUnitrack.unitTangent t) = 1 := by
      change planeX (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ •
        nonMonotoneHorAmplUnitrack.toCurve.vel t) = 1
      rw [planeX_smul, ← hnorm]
      exact inv_mul_cancel₀ (nonMonotoneHorAmplUnitrack.toCurve.norm_vel_pos ht_dom).ne'
    have hx_nn : 0 ≤ nonMonotoneHorAmplUnitrack.x t := by
      rw [nonMonotone_x_eq]; linarith [show 0 ≤ t from ht.1]
    linarith
  · rcases le_or_gt t (7 / 10) with ht2 | ht2
    · have hu_low : 1 / 2 ≤ 10 * t * (4 / 5 - t) := by
        have hsq : (t - 2 / 5) ^ 2 ≤ 9 / 100 := by
          have ha : -(3 / 10 : ℝ) ≤ t - 2 / 5 := by linarith
          have hb : t - 2 / 5 ≤ 3 / 10 := by linarith
          nlinarith
        nlinarith
      have hb_ge : 1 / 9 < asymBumpLeft t := by
        have heq : expNegInvGlue (1 / 2) = Real.exp (-2) := by
          rw [expNegInvGlue, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
          congr 1; norm_num
        rw [asymBumpLeft]
        exact (one_div_nine_lt_exp_neg_two.trans_eq heq.symm).trans_le
          (expNegInvGlue.monotone hu_low)
      have hx_ge : 55 < nonMonotoneHorAmplUnitrack.x t := by
        rw [nonMonotone_x_eq]; linarith [show 0 ≤ t from ht.1]
      have hTx : -1 ≤ planeX (nonMonotoneHorAmplUnitrack.unitTangent t) :=
        neg_one_le_planeX_unitTangent nonMonotoneHorAmplUnitrack.toCurve ht_dom
      linarith
    · rcases le_or_gt t (4 / 5) with ht3 | ht3
      · have hu_low : 1 / 2 ≤ 10 * (t - 3 / 20) * (1 - t) := by
          have h1 : 11 / 20 ≤ t - 3 / 20 := by linarith
          have h2 : 1 / 5 ≤ 1 - t := by linarith
          nlinarith
        have hslope : 3 / 2 ≤ |23 / 2 - 20 * t| :=
          (show 3 / 2 ≤ -(23 / 2 - 20 * t) by linarith).trans (neg_le_abs _)
        have hTx := (abs_le.mp (abs_planeX_unitTangent_le_one_fifth ht_dom
          (nonMonotone_steep_y ht_dom hu_low hslope))).1
        have hx_ge : 7 / 10 ≤ nonMonotoneHorAmplUnitrack.x t := by
          rw [nonMonotone_x_eq]; linarith
        linarith
      · have hx_vel1 : planeX (nonMonotoneHorAmplUnitrack.toCurve.vel t) = 1 := by
          rw [nonMonotone_vel_x ht_dom, deriv_asymBumpLeft_eq_zero_of_four_fifths_le ht3.le,
            mul_zero, add_zero]
        have hTx_pos : 0 ≤ planeX (nonMonotoneHorAmplUnitrack.unitTangent t) := by
          change 0 ≤ planeX (‖nonMonotoneHorAmplUnitrack.toCurve.vel t‖⁻¹ •
            nonMonotoneHorAmplUnitrack.toCurve.vel t)
          rw [planeX_smul, hx_vel1, mul_one]
          exact inv_nonneg.mpr (norm_nonneg _)
        have hx_ge : 4 / 5 ≤ nonMonotoneHorAmplUnitrack.x t := by
          rw [nonMonotone_x_eq]; linarith
        linarith

/-- Explicit strict decrease `H(γ_1) < H(γ_0)` for `nonMonotoneHorAmplUnitrack`. -/
theorem horizontalAmplitude_unitrackIter_one_lt_zero :
    horizontalAmplitude (unitrackIter nonMonotoneHorAmplUnitrack 1).toCurve.1 <
      horizontalAmplitude (unitrackIter nonMonotoneHorAmplUnitrack 0).toCurve.1 := by
  rw [unitrackIter_zero, horizontalAmplitude_eq_rightMostX_sub_leftMostX,
    horizontalAmplitude_eq_rightMostX_sub_leftMostX, nonMonotone_leftMost_zero, sub_zero]
  linarith [nonMonotone_one_rightMost_le, nonMonotone_one_leftMost_ge]

/-- Disproof of the literal global `n ≥ 0` monotonicity claim in Theorem `hor-ampl`
(`arXiv:2510.10388`, Section 4, `\label{hor-ampl}`). -/
theorem not_theorem_hor_ampl_monotone :
    ¬ ∀ γ₀ : HorizontalUnitrack, ¬ γ₀.IsTrivial →
      Monotone (fun n ↦ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1) := by
  intro h
  have hmono := h nonMonotoneHorAmplUnitrack not_isTrivial_nonMonotoneHorAmplUnitrack
  have hle := hmono (show (0 : ℕ) ≤ 1 by omega)
  linarith [horizontalAmplitude_unitrackIter_one_lt_zero]

end Papers.arxiv_2510_10388
