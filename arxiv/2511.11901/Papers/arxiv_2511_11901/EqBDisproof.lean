module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.InballSymmetry
public import Papers.arxiv_2511_11901.MixedAreaVoronoi
public import Papers.arxiv_2511_11901.MixedVolumeTelescoping

/-!
# Planar Disproof of Section 5.2 Invariance Equation (`\label{Eq:B}`)

Standing-assumption verification and $\mathbb{R}^2$ disproof of `\label{Eq:B}`
(`BezdekConjecture.tex` lines 636–642) on `equilateralCounterexamplePolytope` and
`equilateralCounterexampleLens` for K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`arXiv:2511.11901`, Section 5 lines 520–652) under standard Lean axioms.

## Main declarations

- `hasInballSymmetries_equilateralCounterexamplePolytope`
- `eq_B_counterexample_finTwo`

## Source correspondence

Source paper: `BezdekConjecture.tex`, Section 5.2
(`\label{Eq:B}`, lines 583–652).

-/
public section
noncomputable section

open ConvexBody (unitBall mixedVolume mixedAreaMeasure areaMeasure consBody consTail funMixedVolume
  homogC2Submodule tangentialHessian)
open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

/-! ### Section 1: Standing Assumptions & Symmetries of the Planar Counterexample -/

section PlanarEqBDisproof

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "toSph₂" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))

private lemma inballCenter_equilateralCounterexamplePolytope :
    inballCenter equilateralCounterexamplePolytope = 0 := by
  obtain ⟨hbody, _⟩ := isLambdaPolytope_equilateralCounterexamplePolytope
  exact (inballCenter_eq_iff (by decide : 2 ≤ 2) zero_lt_one hbody.1).mpr
    (inradius_equilateralCounterexamplePolytope.1.symm ▸
      inradius_equilateralCounterexamplePolytope.2)

private lemma inballTouchSet_equilateralCounterexamplePolytope :
    inballTouchSet equilateralCounterexamplePolytope =
      (fun q : S¹ ↦ (1 / 25 : ℝ) • q.1) '' (equilateralTouchSet : Set S¹) ∧
      (equilateralCounterexamplePolytope : Set E₂) =
        ⋂ u ∈ {u : S¹ | (1 / 25 : ℝ) • u.1 ∈ inballTouchSet equilateralCounterexamplePolytope},
          Metric.closedBall (-(1 - (1 / 25 : ℝ)) • u.1) 1 := by
  have h1 : (1 - (1 / 25 : ℝ)) = 24 / 25 := by norm_num
  have hK : (equilateralCounterexamplePolytope : Set E₂) =
      ⋂ q ∈ equilateralTouchSet, Metric.closedBall (-(1 - (1 / 25 : ℝ)) • q.1) 1 := by
    rw [coe_equilateralCounterexamplePolytope, h1]
  exact inballTouchSet_iInter_tangentBalls (by norm_num : (0 : ℝ) < 1 / 25)
    (by norm_num : (1 / 25 : ℝ) < 1) inballCenter_equilateralCounterexamplePolytope
    inradius_equilateralCounterexamplePolytope.1 hK

/-- `equilateralCounterexamplePolytope` satisfies `HasInballSymmetries` (`\label{Def:Sym}`),
rotational invariance `\label{Eq:Symmetry}`, and fails `IsInballTouchCentral`. -/
theorem hasInballSymmetries_equilateralCounterexamplePolytope :
    HasInballSymmetries equilateralCounterexamplePolytope ∧
      ¬ IsInballTouchCentral equilateralCounterexamplePolytope ∧
      equilateralThirdTurn ∈ inballRotationSubgroup equilateralCounterexamplePolytope ∧
      ∀ U ∈ inballRotationSubgroup equilateralCounterexamplePolytope,
        equilateralCounterexamplePolytope.map U.toLinearIsometry.toContinuousLinearMap =
            equilateralCounterexamplePolytope ∧
          U '' (equilateralCounterexamplePolytope : Set E₂) =
            (equilateralCounterexamplePolytope : Set E₂) := by
  let K₀ := equilateralCounterexamplePolytope
  have hcent : inballCenter K₀ = 0 := inballCenter_equilateralCounterexamplePolytope
  obtain ⟨htouch, hK_eq⟩ := inballTouchSet_equilateralCounterexamplePolytope
  obtain ⟨hdet, hperm, _, _⟩ := equilateralThirdTurn_symmetries
  let σ := equilateralThirdTurn
  have htouch_range : inballTouchSet K₀ = Set.range fun i : Fin 3 ↦ (1 / 25 : ℝ) •
      (equilateralDir i).1 := by
    rw [htouch]; ext x; simp [Set.mem_image, mem_equilateralTouchSet]
  have hpow_mem (k : ℕ) (i : Fin 3) :
      ((σ ^ k) ((1 / 25 : ℝ) • (equilateralDir i).1)) =
        (1 / 25 : ℝ) • (equilateralDir (i + Fin.ofNat 3 k)).1 := by
    induction k generalizing i with
    | zero => simp [Fin.ofNat_eq_cast]
    | succ k ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih i, map_smul, hperm]
      congr 2
      have hsucc : Fin.ofNat 3 (k + 1) = Fin.ofNat 3 k + 1 := by
        apply Fin.ext; change (k + 1) % 3 = ((k % 3) + 1) % 3; simp [Nat.add_mod]
      rw [hsucc, add_assoc]
  have hσ_mem : σ ∈ inballRotationSubgroup K₀ := by
    rw [mem_inballRotationSubgroup, hcent, htouch_range]; refine ⟨hdet, ?_⟩
    ext x; simp only [sub_zero, zero_add, Set.mem_image, Set.mem_range]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i + 1, by rw [← hy, map_smul, hperm]⟩,
      fun ⟨j, hj⟩ ↦ ⟨(1 / 25 : ℝ) • (equilateralDir (j - 1)).1, ⟨j - 1, rfl⟩, ?_⟩⟩
    rw [map_smul, hperm, sub_add_cancel]; exact hj
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have h01 : (equilateralDir 0).1 = (equilateralDir 1).1 := by
      have h := hperm 0
      change σ (equilateralDir 0).1 = (equilateralDir (0 + 1)).1 at h
      rwa [zero_add, h1, LinearIsometryEquiv.coe_one, id_eq] at h
    have hne : (0 : Fin 3) ≠ 1 := by decide
    exact hne (equilateralDir_injective (Subtype.ext h01))
  have hhas : HasInballSymmetries K₀ := by
    rw [hasInballSymmetries_iff, hcent, htouch_range]
    refine ⟨fun hbot ↦ hσ_ne (Subgroup.mem_bot.mp (hbot ▸ hσ_mem)), ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    let d : ℕ := (j - i).1
    refine ⟨σ ^ d, (inballRotationSubgroup K₀).pow_mem hσ_mem d, ?_⟩
    rw [sub_zero, zero_add, hpow_mem d i]
    have hd : Fin.ofNat 3 d = j - i := by
      apply Fin.ext; change (j - i).1 % 3 = (j - i).1; exact Nat.mod_eq_of_lt (j - i).2
    rw [hd, add_sub_cancel]
  have hnot_c : ¬ IsInballTouchCentral K₀ := fun hc ↦ by
    rw [isInballTouchCentral_iff, hcent, htouch_range] at hc
    obtain ⟨j, hj⟩ := hc ((1 / 25 : ℝ) • (equilateralDir 0).1) ⟨0, rfl⟩
    rw [two_smul, zero_add, zero_sub] at hj
    have h0 := congrArg (fun v : E₂ ↦ v 0) hj
    rw [PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      equilateralDir_apply_zero] at h0
    fin_cases j <;> simp at h0; norm_num at h0
  exact ⟨hhas, hnot_c, hσ_mem, fun U hU ↦
    polytope_invariant_of_mem_inballRotationSubgroup hcent hK_eq hU⟩

private lemma hasDerivAt_posPow_finTwo {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ k) ((k : ℝ) * max 0 t ^ (k - 1)) t := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, zero_pow hk1, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left (le_of_lt hs), zero_pow hk0]
  · have hle : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ k) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs ↦ by simp [max_eq_left hs, zero_pow hk0]) (by simp [zero_pow hk0])
    have hge : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ k) 0 (Ici 0) 0 := by
      have hp := hasDerivWithinAt_pow k (0 : ℝ) (s := Ici 0); rw [zero_pow hk1, mul_zero] at hp
      exact hp.congr (fun s hs ↦ by simp [max_eq_right hs]) (by simp [zero_pow hk0])
    simpa [zero_pow hk1] using (hle.union hge).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_right ht.le]; exact (hasDerivAt_pow k t).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right (le_of_lt hs)]

private lemma capBump_mem_homogC2_finTwo (u₀ : S¹) (η : ℝ) :
    capBump u₀ η ∈ homogC2Submodule 2 := by
  have hc2_cube : ContDiff ℝ 2 (fun t : ℝ ↦ max 0 t ^ 3) := by
    have hd2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2)
        ((3 : ℝ) * ((2 : ℝ) * max 0 t)) t := by
      simpa using (hasDerivAt_posPow_finTwo (by decide : 2 ≤ 2) t).const_mul (3 : ℝ)
    have hc1 : ContDiff ℝ 1 (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2) :=
      contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd2 t).differentiableAt,
        (show deriv (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2) = fun t ↦ (3 : ℝ) * ((2 : ℝ) * max 0 t)
          from funext fun t ↦ (hd2 t).deriv) ▸
          continuous_const.mul (continuous_const.mul (continuous_const.max continuous_id))⟩
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    have hd3 := hasDerivAt_posPow_finTwo (by decide : 2 ≤ 3)
    refine ⟨fun t ↦ (hd3 t).differentiableAt, by simp, ?_⟩
    rwa [show deriv (fun s : ℝ ↦ max 0 s ^ 3) = fun s ↦ (3 : ℝ) * max 0 s ^ 2 from
      funext fun t ↦ (hd3 t).deriv]
  rw [ConvexBody.mem_homogC2Submodule_iff]; refine ⟨?_, fun x c hc ↦ ?_⟩
  · let F : E₂ → ℝ := fun y ↦ (fun t : ℝ ↦ max 0 t ^ 3) (⟪y, u₀.1⟫ - (1 - η) * ‖y‖) / ‖y‖ ^ 2
    refine (show ContDiffOn ℝ 2 F ({0}ᶜ : Set E₂) from fun x hx ↦ ?_).congr fun y hy ↦ by
      simp [capBump_apply, mem_compl_singleton_iff.mp hy, F]
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    have hnorm : ContDiffAt ℝ 2 (fun y : E₂ ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    have hin : ContDiffAt ℝ 2 (fun y : E₂ ↦ ⟪y, u₀.1⟫) x :=
      (contDiff_id.inner ℝ contDiff_const).contDiffAt
    exact ((hc2_cube.contDiffAt.comp x (hin.sub (contDiffAt_const.mul hnorm))).div
      (hnorm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0))).contDiffWithinAt
  · rcases hc.eq_or_lt with rfl | hc_pos; · simp [capBump_apply]
    by_cases hx : x = 0; · simp [hx, capBump_apply]
    have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
    set a : ℝ := ⟪x, u₀.1⟫ - (1 - η) * ‖x‖
    have harg : ⟪c • x, u₀.1⟫ - (1 - η) * ‖c • x‖ = c * a := by
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp only [a]; ring
    have hmx : max 0 (c * a) = c * max 0 a := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right (mul_nonneg hc_pos.le ha), max_eq_right ha]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc_pos.le ha), max_eq_left ha, mul_zero]
    rw [capBump_apply, capBump_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, harg, hmx, mul_pow, norm_smul,
      Real.norm_of_nonneg hc_pos.le, mul_pow,
      show c ^ 3 * max 0 a ^ 3 = c ^ 2 * (c * max 0 a ^ 3) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc_pos.ne'), mul_div_assoc]

private lemma integral_capBump_areaMeasure_finTwo_eq_zero {L : ConvexBody E₂} (u₀ : S¹)
    {η : ℝ} (w₀ : E₂)
    (hsupp : ∀ u : S¹, 1 - η ≤ ⟪u.1, u₀.1⟫ → L.innerSupportFun u.1 = ⟪w₀, u.1⟫) :
    ∫ u : S¹, capBump u₀ η u.1 ∂mixedAreaMeasure (lensBallTuple L 2) = 0 := by
  let B₁ : ConvexBody E₂ := unitBall 2
  let Bp : ConvexBody E₂ := w₀ +ᵥ (0 : ConvexBody E₂)
  have hBp_supp (u : S¹) : Bp.innerSupportFun u.1 = ⟪w₀, u.1⟫ := by
    rw [ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.supportFun_zero, add_zero]
  have hB_c2 : B₁.IsC2Plus := by
    rw [show B₁ = ConvexBody.closedBall (0 : E₂) 1 zero_le_one from
      SetLike.coe_injective (by rw [ConvexBody.coe_unitBall, ConvexBody.coe_closedBall])]
    exact ConvexBody.IsC2Plus.closedBall 0 zero_lt_one
  obtain ⟨δ, hδ_pos, hMt_ex⟩ :=
    ConvexBody.exists_isC2Plus_innerSupportFun_eq_add_smul (capBump_mem_homogC2_finTwo u₀ η)
  let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
  obtain ⟨Mt, hMt_c2, hMt_supp⟩ := hMt_ex t (by rw [abs_of_pos ht_pos]; dsimp only [t]; linarith)
  let φ : S¹ → ℝ := fun u ↦ capBump u₀ η u.1
  have htφ : t • φ = (fun u : S¹ ↦ Mt.innerSupportFun u.1) -
      (fun u : S¹ ↦ B₁.innerSupportFun u.1) := funext fun u ↦ by
    have h := congrFun hMt_supp u.1
    change t * capBump u₀ η u.1 = Mt.innerSupportFun u.1 - B₁.innerSupportFun u.1
    change Mt.innerSupportFun u.1 = B₁.innerSupportFun u.1 + t * capBump u₀ η u.1 at h; linarith
  let C : Fin 1 → ConvexBody E₂ := lensBallTuple L 2
  have hC1 : C = fun _ : Fin 1 ↦ L := funext fun j ↦ by
    fin_cases j; simp [C, lensBallTuple_apply]
  have hswap (X Y : ConvexBody E₂) : mixedVolume (consBody X (fun _ : Fin 1 ↦ Y)) =
      mixedVolume (consBody Y (fun _ : Fin 1 ↦ X)) := by
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    rw [← ConvexBody.mixedVolume_comp_perm (consBody Y (fun _ : Fin 1 ↦ X)) τ]
    congr 1; funext r; fin_cases r
    · change consBody X (fun _ ↦ Y) ⟨0, by decide⟩ =
        consBody Y (fun _ ↦ X) (τ 0)
      rw [show τ 0 = ⟨(0 : Fin 1).1 + 1, by decide⟩ from rfl,
        ConvexBody.consBody_zero (by decide), ConvexBody.consBody_add_one]
    · change consBody X (fun _ ↦ Y) ⟨(0 : Fin 1).1 + 1, by decide⟩ =
        consBody Y (fun _ ↦ X) (τ 1)
      rw [show τ 1 = ⟨0, by decide⟩ from rfl,
        ConvexBody.consBody_zero (by decide), ConvexBody.consBody_add_one]
  let I (X Y : ConvexBody E₂) : ℝ :=
    ∫ u : S¹, X.innerSupportFun u.1 ∂mixedAreaMeasure (fun _ : Fin 1 ↦ Y)
  have int_supp (μ : Measure S¹) [IsFiniteMeasure μ] (M : ConvexBody E₂) :
      Integrable (fun u : S¹ ↦ M.innerSupportFun u.1) μ :=
    let _ : CompactSpace S¹ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    ((ConvexBody.innerSupportFunOnSphere M).continuous.congr fun u ↦
      ConvexBody.innerSupportFunOnSphere_apply M u).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_L : t * funMixedVolume φ C = (2 : ℝ)⁻¹ * (I L Mt - I L B₁) := by
    rw [← ConvexBody.funMixedVolume_smul, htφ,
      ConvexBody.funMixedVolume_sub (int_supp _ Mt) (int_supp _ B₁),
      ConvexBody.funMixedVolume_innerSupportFun (by decide : 1 ≤ 2),
      ConvexBody.funMixedVolume_innerSupportFun (by decide : 1 ≤ 2), hC1, hswap Mt L, hswap B₁ L,
      ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by decide : 1 ≤ 2),
      ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by decide : 1 ≤ 2), mul_sub]
    simp [I]
  have hI_Bp (Y : ConvexBody E₂) : I Bp Y = 0 := by
    dsimp only [I]; simp_rw [hBp_supp]
    exact ConvexBody.integral_inner_mixedAreaMeasure_eq_zero _ w₀
  have hdiff_int (Y : ConvexBody E₂) (hY : Y.IsC2Plus) : I L Y - I Bp Y =
      ∫ u : S¹, (L.innerSupportFun u.1 - Bp.innerSupportFun u.1) *
        LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
          ((fun _ : Fin 1 ↦ Y) (finCongr (ConvexBody.finrank_orth_span_sphere (by decide) u) j)
            ).innerSupportFun u.1) ∂toSph₂ := by
    dsimp only [I]; rw [← integral_sub (int_supp _ L) (int_supp _ Bp),
      ConvexBody.integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by decide : 1 ≤ 2)
        (fun _ ↦ hY)]
  have hint_eq : I L Mt - I Bp Mt = I L B₁ - I Bp B₁ := by
    rw [hdiff_int Mt hMt_c2, hdiff_int B₁ hB_c2]; congr 1; funext u
    by_cases hlt : ⟪u.1, u₀.1⟫ < 1 - η
    · have hV : IsOpen {x : E₂ | ⟪x, u₀.1⟫ < (1 - η) * ‖x‖} :=
        isOpen_lt (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)
      have hev : Mt.innerSupportFun =ᶠ[𝓝 u.1] B₁.innerSupportFun := by
        rw [hMt_supp]
        filter_upwards [hV.mem_nhds (by simp [norm_eq_of_mem_sphere u, hlt])] with x hx
        change B₁.innerSupportFun x + t * capBump u₀ η x = B₁.innerSupportFun x
        simp only [capBump_apply]; split_ifs
        · simp
        · rw [max_eq_left (le_of_lt (sub_neg.mpr hx)), zero_pow (by decide : 3 ≠ 0), zero_div,
            mul_zero, add_zero]
      obtain ⟨W, hW_sub, hW_open, huW⟩ := _root_.eventually_nhds_iff.mp hev
      have hgrad : gradient Mt.innerSupportFun =ᶠ[𝓝 u.1] gradient B₁.innerSupportFun := by
        filter_upwards [hW_open.mem_nhds huW] with y hyW
        have hy : Mt.innerSupportFun =ᶠ[𝓝 y] B₁.innerSupportFun :=
          _root_.eventually_nhds_iff.mpr ⟨W, hW_sub, hW_open, hyW⟩
        change (InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ Mt.innerSupportFun y) = _
        rw [hy.fderiv_eq]; rfl
      congr 2; funext j
      rw [ConvexBody.tangentialHessian_def, ConvexBody.tangentialHessian_def, hgrad.fderiv_eq]
    · rw [hsupp u (not_lt.mp hlt), hBp_supp u, sub_self, zero_mul, zero_mul]
  rw [hI_Bp Mt, hI_Bp B₁, sub_zero, sub_zero] at hint_eq
  rw [hint_eq, sub_self, mul_zero] at hI_L
  have hfmv0 : funMixedVolume φ C = 0 := mul_left_cancel₀ ht_pos.ne' (hI_L.trans (mul_zero t).symm)
  rw [ConvexBody.funMixedVolume_def] at hfmv0
  exact mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℝ)⁻¹ ≠ 0) (hfmv0.trans (mul_zero _).symm)

private def reflXFinTwo : E₂ ≃ₗᵢ[ℝ] E₂ :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![-(x 0), x 1]
     map_add' := fun x y ↦ by
       apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by
       apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
     invFun := fun y ↦ WithLp.toLp 2 ![-(y 0), y 1]
     left_inv := fun x ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
     right_inv := fun y ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp } :
     E₂ ≃ₗ[ℝ] E₂).isometryOfInner fun x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

private def reflYFinTwo : E₂ ≃ₗᵢ[ℝ] E₂ :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, -(x 1)]
     map_add' := fun x y ↦ by
       apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by
       apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
     invFun := fun y ↦ WithLp.toLp 2 ![y 0, -(y 1)]
     left_inv := fun x ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
     right_inv := fun y ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp } :
     E₂ ≃ₗ[ℝ] E₂).isometryOfInner fun x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

private lemma dist_sq_sphere_finTwo (u v : S¹) :
    dist u v ^ 2 = 2 * (1 - ⟪u.1, v.1⟫) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere u,
    norm_eq_of_mem_sphere v]; ring

private lemma sphere_finTwo_sq_sum (u : S¹) : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h : ‖u.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma norm_toLp_finTwo_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : E₂)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h

private lemma measure_flat_band_finTwo_eq_zero :
    let L₀ := equilateralCounterexampleLens
    let μ₀ := mixedAreaMeasure (lensBallTuple L₀ 2)
    μ₀ {u : S¹ | |u.1 0| < 24 / 25} = 0 := by
  intro L₀ μ₀
  let p₀ := equilateralDir 0
  have hsupp_band (u : S¹) (hu : |u.1 0| < 24 / 25) :
      L₀.innerSupportFun u.1 = (7 / 25 : ℝ) * |u.1 1| := by
    have hL₀ : L₀ = lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num) :=
      equilateralCounterexampleLens_def
    have hin : ⟪u.1, p₀.1⟫ = u.1 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀]
    have habs_le : |u.1 0| ≤ 1 := by
      have hsq := sphere_finTwo_sq_sum u
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        (by rw [sq_abs]; nlinarith [sq_nonneg (u.1 1)])
    rw [hL₀, innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) p₀ u,
      Metric.antipodalDist_eq_arccos_abs_inner, hin,
      lensSupportProfile_of_cos_lt
        (by rw [Real.cos_arccos (by linarith [abs_nonneg (u.1 0)]) habs_le]; linarith),
      Real.sin_arccos, show (2 * (1 / 25 : ℝ) - (1 / 25) ^ 2) = (7 / 25) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num),
      show (1 - |u.1 0| ^ 2) = (u.1 1) ^ 2 by rw [sq_abs]; linarith [sphere_finTwo_sq_sum u],
      Real.sqrt_sq_eq_abs]
  have hhalf_zero (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      μ₀ {u : S¹ | |u.1 0| < 24 / 25 ∧ 0 < sgn * u.1 1} = 0 := by
    let w₀ : E₂ := WithLp.toLp 2 ![0, sgn * (7 / 25)]
    let K_seq (m : ℕ) : Set S¹ :=
      {u : S¹ | |u.1 0| ≤ 24 / 25 - 1 / ((m : ℝ) + 30) ∧ 0 ≤ sgn * u.1 1}
    have hsub_union : {u : S¹ | |u.1 0| < 24 / 25 ∧ 0 < sgn * u.1 1} ⊆ ⋃ m : ℕ, K_seq m := by
      intro u ⟨hu0, hu1⟩; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hu0)
      refine Set.mem_iUnion.mpr ⟨m + 30, ?_, hu1.le⟩
      have hle : (1 : ℝ) / ((m + 30 : ℕ) + 30 : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      linarith
    have hKm_zero (m : ℕ) : μ₀ (K_seq m) = 0 := by
      have hc0 : Continuous fun u : S¹ ↦ |u.1 0| :=
        continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
      have hc1 : Continuous fun u : S¹ ↦ sgn * u.1 1 :=
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_subtype_val)
      have hKm_closed : IsClosed (K_seq m) :=
        (isClosed_le hc0 continuous_const).inter (isClosed_le continuous_const hc1)
      let _ : CompactSpace S¹ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      have hKm_cpt : IsCompact (K_seq m) := hKm_closed.isCompact
      have hopen : ∀ u₀ ∈ K_seq m, ∃ η : ℝ, 0 < η ∧
          μ₀ {u : S¹ | 1 - η / 2 < ⟪u.1, u₀.1⟫} = 0 := fun u₀ ⟨hu₀0, hu₀1⟩ ↦ by
        have hlt0 : |u₀.1 0| < 24 / 25 := by
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 30) by positivity]
        have hsq1 : (7 / 25 : ℝ) ^ 2 < u₀.1 1 ^ 2 := by
          have := sphere_finTwo_sq_sum u₀; rw [← sq_abs (u₀.1 0)] at this
          nlinarith [abs_nonneg (u₀.1 0)]
        have hu₀1_pos : 0 < sgn * u₀.1 1 := lt_of_le_of_ne hu₀1 fun heq ↦ by
          have h0 : (sgn * u₀.1 1) ^ 2 = 0 := by rw [← heq, zero_pow two_ne_zero]
          have hsgn_abs : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          nlinarith [mul_pow sgn (u₀.1 1) 2]
        let U : Set S¹ := {u : S¹ | |u.1 0| < 24 / 25} ∩ {u : S¹ | 0 < sgn * u.1 1}
        have hU_open : IsOpen U :=
          (isOpen_lt hc0 continuous_const).inter (isOpen_lt continuous_const hc1)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open u₀ ⟨hlt0, hu₀1_pos⟩
        let η : ℝ := ε ^ 2 / 4; have hη : 0 < η := by positivity
        have hsub_U (u : S¹) (hu : 1 - η ≤ ⟪u.1, u₀.1⟫) : u ∈ U :=
          hball (Metric.mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hε.le).mp
            (by rw [dist_sq_sphere_finTwo]; exact by linarith [show η = ε ^ 2 / 4 from rfl])))
        have hint0 : ∫ u : S¹, capBump u₀ η u.1 ∂μ₀ = 0 :=
          integral_capBump_areaMeasure_finTwo_eq_zero u₀ w₀ fun u hu ↦ by
            have huU := hsub_U u hu
            have hsgn1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            have hw_in : ⟪w₀, u.1⟫ = (7 / 25 : ℝ) * (sgn * u.1 1) := by
              rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w₀]; ring
            have hu_pos : 0 < sgn * u.1 1 := huU.2
            have habs_u1 : |u.1 1| = sgn * u.1 1 := by
              have h1 : |sgn * u.1 1| = sgn * u.1 1 := abs_of_pos hu_pos
              rwa [abs_mul, hsgn1, one_mul] at h1
            rw [hsupp_band u huU.1, hw_in, habs_u1]
        let V : Set S¹ := {u : S¹ | 1 - η / 2 < ⟪u.1, u₀.1⟫}
        have hV_m : MeasurableSet V :=
          (isOpen_lt continuous_const
            ((continuous_subtype_val (p := (· ∈ S¹))).inner continuous_const)).measurableSet
        have hlow : ∀ u : S¹, ((η / 2) ^ 3) * V.indicator (fun _ ↦ (1 : ℝ)) u ≤
            capBump u₀ η u.1 := fun u ↦ by
          have hnn : 0 ≤ capBump u₀ η u.1 := by
            rw [capBump_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
              (ne_zero_of_mem_sphere one_ne_zero u), norm_eq_of_mem_sphere u]
            positivity
          by_cases huV : u ∈ V
          · rw [indicator_of_mem huV, mul_one, capBump_apply, ite_eq_right_iff.mpr fun h ↦
              absurd h (ne_zero_of_mem_sphere one_ne_zero u), norm_eq_of_mem_sphere u, one_pow,
              div_one, mul_one]
            have hu_gt : η / 2 < ⟪u.1, u₀.1⟫ - (1 - η) := by
              change 1 - η / 2 < ⟪u.1, u₀.1⟫ at huV; linarith
            rw [max_eq_right (by linarith : 0 ≤ ⟪u.1, u₀.1⟫ - (1 - η))]
            exact pow_le_pow_left₀ (by positivity) hu_gt.le 3
          · rw [indicator_of_notMem huV, mul_zero]; exact hnn
        have hcap_cont : Continuous fun u : S¹ ↦ capBump u₀ η u.1 :=
          ((continuous_const.max
            ((continuous_subtype_val.inner continuous_const).sub continuous_const)).pow 3).congr
            fun u ↦ by
              change max 0 (⟪u.1, u₀.1⟫ - (1 - η)) ^ 3 = capBump u₀ η u.1
              rw [capBump_apply, ite_eq_right_iff.mpr fun h ↦
                absurd h (ne_zero_of_mem_sphere one_ne_zero u), norm_eq_of_mem_sphere u,
                one_pow, div_one, mul_one]
        have hint_cap : Integrable (fun u : S¹ ↦ capBump u₀ η u.1) μ₀ :=
          let _ : CompactSpace S¹ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
          hcap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hmono := integral_mono (((integrable_const (1 : ℝ)).indicator hV_m).const_mul
          ((η / 2) ^ 3)) hint_cap hlow
        rw [integral_const_mul, integral_indicator hV_m, setIntegral_const, smul_eq_mul, mul_one,
          hint0] at hmono
        have hV0 : μ₀.real V = 0 := le_antisymm (nonpos_of_mul_nonpos_right hmono (by positivity))
          measureReal_nonneg
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV0
        exact ⟨η, hη, hV0.resolve_right (measure_ne_top μ₀ V)⟩
      let ηOf : S¹ → ℝ := fun u₀ ↦ if h : u₀ ∈ K_seq m then (hopen u₀ h).choose else 1
      obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKm_cpt.elim_finite_subcover_image
        (b := K_seq m) (c := fun u₀ : S¹ ↦ {u : S¹ | 1 - ηOf u₀ / 2 < ⟪u.1, u₀.1⟫})
        (fun u₀ _ ↦ isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const))
        fun u₀ hu₀ ↦ Set.mem_iUnion₂.mpr ⟨u₀, hu₀, by
          change 1 - ηOf u₀ / 2 < ⟪u₀.1, u₀.1⟫
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow]
          have hη_pos : 0 < ηOf u₀ := by
            dsimp only [ηOf]; split_ifs; exact (hopen u₀ hu₀).choose_spec.1
          linarith⟩
      refine measure_mono_null hs_cov ((measure_biUnion_null_iff hs_fin.countable).mpr
        fun u₀ hu₀ ↦ ?_)
      have huK := hs_sub hu₀
      dsimp only [ηOf]; split_ifs; exact (hopen u₀ huK).choose_spec.2
    exact measure_mono_null hsub_union (measure_iUnion_null hKm_zero)
  have hU_sub : {u : S¹ | |u.1 0| < 24 / 25} ⊆
      {u : S¹ | |u.1 0| < 24 / 25 ∧ 0 < (1 : ℝ) * u.1 1} ∪
      {u : S¹ | |u.1 0| < 24 / 25 ∧ 0 < (-1 : ℝ) * u.1 1} := by
    intro u hu
    have hsq : (7 / 25 : ℝ) ^ 2 < u.1 1 ^ 2 := by
      have := sphere_finTwo_sq_sum u; rw [← sq_abs (u.1 0)] at this
      nlinarith [abs_nonneg (u.1 0), show |u.1 0| < 24 / 25 from hu]
    have hne0 : u.1 1 ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact Or.inr ⟨hu, by linarith⟩
    · exact Or.inl ⟨hu, by linarith⟩
  exact measure_mono_null hU_sub (measure_union_null (hhalf_zero 1 (Or.inl rfl))
    (hhalf_zero (-1) (Or.inr rfl)))

private lemma measure_singleton_finTwo_eq_zero (v₀ : S¹) :
    let L₀ := equilateralCounterexampleLens
    let μ₀ := mixedAreaMeasure (lensBallTuple L₀ 2)
    μ₀ {v₀} = 0 := by
  intro L₀ μ₀
  let w : E₂ := WithLp.toLp 2 ![-(v₀.1 1), v₀.1 0]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hsq := sphere_finTwo_sq_sum v₀
    have h00 : w 0 = 0 := congrArg (fun z : E₂ ↦ z 0) h0
    have h01 : w 1 = 0 := congrArg (fun z : E₂ ↦ z 1) h0
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    rw [show v₀.1 1 = 0 by linarith, h01] at hsq; norm_num at hsq
  have hmem_hyp : v₀ ∈ {u : S¹ | ⟪u.1, w⟫ = 0} := by
    change ⟪v₀.1, w⟫ = 0; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w]; ring
  have hhyp0 : μ₀ {u : S¹ | ⟪u.1, w⟫ = 0} = 0 := by
    dsimp only [μ₀, L₀]; rw [equilateralCounterexampleLens_def]
    exact mixedAreaMeasure_lensBallTuple_hyperplane_eq_zero (by decide : 2 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (1 / 25 : ℝ) ≤ 1) (equilateralDir 0) 2
      hw_ne
  exact measure_mono_null (Set.singleton_subset_iff.mpr hmem_hyp) hhyp0

private lemma measure_abs_coord_eq_finTwo_eq_zero :
    let L₀ := equilateralCounterexampleLens
    let μ₀ := mixedAreaMeasure (lensBallTuple L₀ 2)
    μ₀ {u : S¹ | |u.1 0| = 24 / 25} = 0 := by
  intro L₀ μ₀
  let s1 : S¹ := ⟨WithLp.toLp 2 ![24 / 25, 7 / 25],
    mem_sphere_zero_iff_norm.mpr (norm_toLp_finTwo_eq_one (by norm_num))⟩
  let s2 : S¹ := ⟨WithLp.toLp 2 ![24 / 25, -(7 / 25)],
    mem_sphere_zero_iff_norm.mpr (norm_toLp_finTwo_eq_one (by norm_num))⟩
  let s3 : S¹ := ⟨WithLp.toLp 2 ![-(24 / 25), 7 / 25],
    mem_sphere_zero_iff_norm.mpr (norm_toLp_finTwo_eq_one (by norm_num))⟩
  let s4 : S¹ := ⟨WithLp.toLp 2 ![-(24 / 25), -(7 / 25)],
    mem_sphere_zero_iff_norm.mpr (norm_toLp_finTwo_eq_one (by norm_num))⟩
  let pts : Set S¹ := {s1, s2, s3, s4}
  have hsub : {u : S¹ | |u.1 0| = 24 / 25} ⊆ ⋃ v ∈ pts, ({v} : Set S¹) := by
    intro u hu; change |u.1 0| = 24 / 25 at hu
    have hsq1 : u.1 1 ^ 2 = (7 / 25 : ℝ) ^ 2 := by
      have := sphere_finTwo_sq_sum u; rw [← sq_abs (u.1 0), hu] at this; linarith
    have hu0 : u.1 0 = 24 / 25 ∨ u.1 0 = -(24 / 25) := eq_or_eq_neg_of_abs_eq hu
    have hu1 : u.1 1 = 7 / 25 ∨ u.1 1 = -(7 / 25) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq1
    rw [Set.mem_iUnion₂]; rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1
    · refine ⟨s1, by simp [pts], Set.mem_singleton_iff.mpr ?_⟩
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [s1, h0, h1]
    · refine ⟨s2, by simp [pts], Set.mem_singleton_iff.mpr ?_⟩
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [s2, h0, h1]
    · refine ⟨s3, by simp [pts], Set.mem_singleton_iff.mpr ?_⟩
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [s3, h0, h1]
    · refine ⟨s4, by simp [pts], Set.mem_singleton_iff.mpr ?_⟩
      apply Subtype.ext; apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [s4, h0, h1]
  have hcnt : pts.Countable := Set.Finite.countable (by simp [pts])
  exact measure_mono_null hsub ((measure_biUnion_null_iff hcnt).mpr fun v _ ↦
    measure_singleton_finTwo_eq_zero v)

/-- **Disproof of `\label{Eq:B}` (`BezdekConjecture.tex`, lines 636–642)** at `s = 2, n = 2` on
`(equilateralCounterexamplePolytope, equilateralCounterexampleLens)`: for
`σ₁ = equilateralThirdTurn` (`σ₁ ∈ inballRotationSubgroup K₀`, `σ₁ p₀ = p₁`) and
`N_{F_1} = sphericalVoronoiCell T p₁`, the mixed-area mass of `N_{F_1}` satisfies
`μ₁.real N_{F_1} = 2 * μ₀.real N_{F_1} > 0`, refuting `(S(C₀)).real N_{F_1} = (S(σ₁ C₀)).real
N_{F_1}` and hence `\label{Eq:B}`. -/
theorem eq_B_counterexample_finTwo :
    let K₀ := equilateralCounterexamplePolytope
    let L₀ := equilateralCounterexampleLens
    let C₀ := lensBallTuple L₀ 2
    let σ₁ := equilateralThirdTurn
    let σ₁C : Fin 1 → ConvexBody E₂ := fun j ↦ (C₀ j).map σ₁.toLinearIsometry.toContinuousLinearMap
    let NFi := Metric.sphericalVoronoiCell equilateralTouchSet (equilateralDir 1)
    σ₁ ∈ inballRotationSubgroup K₀ ∧
      σ₁ (equilateralDir 0).1 = (equilateralDir 1).1 ∧
      0 < (mixedAreaMeasure C₀).real NFi ∧
      (mixedAreaMeasure σ₁C).real NFi = 2 * (mixedAreaMeasure C₀).real NFi ∧
      ¬ (∫ u in NFi, K₀.innerSupportFun u.1 ∂mixedAreaMeasure C₀ =
           ∫ u in NFi, K₀.innerSupportFun u.1 ∂mixedAreaMeasure σ₁C ∧
         (mixedAreaMeasure C₀).real NFi = (mixedAreaMeasure σ₁C).real NFi) := by
  intro K₀ L₀ C₀ σ₁ σ₁C NFi
  let p₀ := equilateralDir 0; let p₁ := equilateralDir 1; let p₂ := equilateralDir 2
  let μ₀ := mixedAreaMeasure C₀; let μ₁ := mixedAreaMeasure (n := 2) σ₁C
  let NF₀ := Metric.sphericalVoronoiCell equilateralTouchSet p₀
  have hp₀_mem : p₀ ∈ equilateralTouchSet := mem_equilateralTouchSet.mpr ⟨0, rfl⟩
  have hp₁_mem : p₁ ∈ equilateralTouchSet := mem_equilateralTouchSet.mpr ⟨1, rfl⟩
  have hp₂_mem : p₂ ∈ equilateralTouchSet := mem_equilateralTouchSet.mpr ⟨2, rfl⟩
  have hσ₁_mem : σ₁ ∈ inballRotationSubgroup K₀ :=
    hasInballSymmetries_equilateralCounterexamplePolytope.2.2.1
  have hσ₁_rot : σ₁ p₀.1 = p₁.1 := equilateralThirdTurn_symmetries.2.1 0
  have hL₀_eq : L₀ = lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num) :=
    equilateralCounterexampleLens_def
  have hmap_rot : Measure.map (fun u : S¹ ↦ (⟨σ₁ u.1, by simp⟩ : S¹)) μ₀ = μ₁ :=
    ConvexBody.mixedAreaMeasure_map_linearIsometryEquiv σ₁ C₀
  have hpre_rot : (fun u : S¹ ↦ (⟨σ₁ u.1, by simp⟩ : S¹)) ⁻¹' NFi = NF₀ := by
    ext u; simp only [Set.mem_preimage, NFi, NF₀]
    rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₁_mem,
      Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₀_mem]
    refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_equilateralTouchSet.mp hq
      have h' := h (equilateralDir (i + 1)) (mem_equilateralTouchSet.mpr ⟨i + 1, rfl⟩)
      change ⟪σ₁ u.1, (equilateralDir (i + 1)).1⟫ ≤ ⟪σ₁ u.1, p₁.1⟫ at h'
      rwa [← equilateralThirdTurn_symmetries.2.1 i, ← hσ₁_rot, σ₁.inner_map_map,
        σ₁.inner_map_map] at h'
    · obtain ⟨j, rfl⟩ := mem_equilateralTouchSet.mp hq
      have h' := h (equilateralDir (j - 1)) (mem_equilateralTouchSet.mpr ⟨j - 1, rfl⟩)
      have hstep := equilateralThirdTurn_symmetries.2.1 (j - 1)
      rw [sub_add_cancel] at hstep
      change ⟪σ₁ u.1, (equilateralDir j).1⟫ ≤ ⟪σ₁ u.1, p₁.1⟫
      rwa [← hstep, ← hσ₁_rot, σ₁.inner_map_map, σ₁.inner_map_map]
  have hμ₁_eq_nf₀ : μ₁.real NFi = μ₀.real NF₀ := by
    have hf : Continuous fun u : S¹ ↦ (⟨σ₁ u.1, by simp⟩ : S¹) :=
      Continuous.subtype_mk (σ₁.continuous.comp continuous_subtype_val) _
    rw [← hmap_rot, Measure.real, Measure.map_apply hf.measurable
      (Metric.isClosed_sphericalVoronoiCell _ _).measurableSet, hpre_rot]; rfl
  have hmap_refl (U : E₂ ≃ₗᵢ[ℝ] E₂) (hUL : L₀.map U.toLinearIsometry.toContinuousLinearMap = L₀) :
      Measure.map (fun u : S¹ ↦ (⟨U u.1, by simp⟩ : S¹)) μ₀ = μ₀ := by
    have h := ConvexBody.mixedAreaMeasure_map_linearIsometryEquiv U C₀
    have hC : (fun j ↦ (C₀ j).map U.toLinearIsometry.toContinuousLinearMap) = C₀ :=
      funext fun j ↦ by fin_cases j; simp [C₀, lensBallTuple_apply, hUL]
    rwa [hC] at h
  have hRx_L : L₀.map reflXFinTwo.toLinearIsometry.toContinuousLinearMap = L₀ := by
    refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ ?_
    let u' : S¹ := ⟨reflXFinTwo.symm u.1, by simp [norm_eq_of_mem_sphere u]⟩
    have hp₀_rx : reflXFinTwo p₀.1 = -p₀.1 := by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [reflXFinTwo, p₀]
    have hin : |⟪u'.1, p₀.1⟫| = |⟪u.1, p₀.1⟫| := by
      rw [← reflXFinTwo.inner_map_map u'.1 p₀.1]
      change |⟪reflXFinTwo (reflXFinTwo.symm u.1), reflXFinTwo p₀.1⟫| = |⟪u.1, p₀.1⟫|
      rw [reflXFinTwo.apply_symm_apply, hp₀_rx, inner_neg_right, abs_neg]
    rw [innerSupportFun_map_linearIsometryEquiv, hL₀_eq]
    change (lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num)).innerSupportFun u'.1 =
      (lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num)).innerSupportFun u.1
    rw [innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) p₀ u',
      innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) p₀ u,
      Metric.antipodalDist_eq_arccos_abs_inner, Metric.antipodalDist_eq_arccos_abs_inner, hin]
  have hRy_L : L₀.map reflYFinTwo.toLinearIsometry.toContinuousLinearMap = L₀ := by
    refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ ?_
    let u' : S¹ := ⟨reflYFinTwo.symm u.1, by simp [norm_eq_of_mem_sphere u]⟩
    have hp₀_ry : reflYFinTwo p₀.1 = p₀.1 := by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [reflYFinTwo, p₀]
    have hin : ⟪u'.1, p₀.1⟫ = ⟪u.1, p₀.1⟫ := by
      rw [← reflYFinTwo.inner_map_map u'.1 p₀.1]
      change ⟪reflYFinTwo (reflYFinTwo.symm u.1), reflYFinTwo p₀.1⟫ = ⟪u.1, p₀.1⟫
      rw [reflYFinTwo.apply_symm_apply, hp₀_ry]
    rw [innerSupportFun_map_linearIsometryEquiv, hL₀_eq]
    change (lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num)).innerSupportFun u'.1 =
      (lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num)).innerSupportFun u.1
    rw [innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) p₀ u',
      innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) p₀ u,
      Metric.antipodalDist_eq_arccos_abs_inner, Metric.antipodalDist_eq_arccos_abs_inner, hin]
  let Ap : Set S¹ := {u : S¹ | (24 / 25 : ℝ) < u.1 0}
  let Am_pos : Set S¹ := {u : S¹ | u.1 0 < -(24 / 25 : ℝ) ∧ 0 < u.1 1}
  let Am_neg : Set S¹ := {u : S¹ | u.1 0 < -(24 / 25 : ℝ) ∧ u.1 1 < 0}
  have h_in (u : S¹) (i : Fin 3) : ⟪u.1, (equilateralDir i).1⟫ =
      match i with
      | ⟨0, _⟩ => u.1 0
      | ⟨1, _⟩ => -(1 / 2 : ℝ) * u.1 0 + (Real.sqrt 3 / 2) * u.1 1
      | ⟨2, _⟩ => -(1 / 2 : ℝ) * u.1 0 - (Real.sqrt 3 / 2) * u.1 1 := by
    fin_cases i
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ub : Real.sqrt 3 * (7 / 25 : ℝ) < 1 := by nlinarith
  have hAp_sub : Ap ⊆ NF₀ := fun u hu ↦ by
    have hsq := sphere_finTwo_sq_sum u
    have hy_abs : |u.1 1| < 7 / 25 := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
      (by rw [sq_abs]; change (24 / 25 : ℝ) < u.1 0 at hu; nlinarith)
    have h1y := abs_lt.mp hy_abs
    rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₀_mem]
    intro q hq; obtain ⟨i, rfl⟩ := mem_equilateralTouchSet.mp hq
    rw [h_in u i, h_in u 0]; fin_cases i <;> change _ ≤ u.1 0
    · exact le_rfl
    · nlinarith [show (24 / 25 : ℝ) < u.1 0 from hu]
    · nlinarith [show (24 / 25 : ℝ) < u.1 0 from hu]
  have hNF₀_sub : NF₀ ⊆ Ap ∪ {u : S¹ | |u.1 0| < 24 / 25} ∪ {u : S¹ | |u.1 0| = 24 / 25} := by
    intro u hu
    rcases lt_trichotomy (u.1 0) (24 / 25) with hlt | heq | hgt
    · rcases le_or_gt (-(24 / 25)) (u.1 0) with hge | hltm
      · rcases hge.eq_or_lt with hm | hm
        · exact Or.inr (show |u.1 0| = 24 / 25 by
            rw [← hm, abs_neg, abs_of_nonneg (by norm_num)])
        · exact Or.inl (Or.inr (abs_lt.mpr ⟨hm, hlt⟩))
      · have hle1 := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₀_mem).mp hu p₁ hp₁_mem
        have hle2 := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₀_mem).mp hu p₂ hp₂_mem
        change ⟪u.1, p₁.1⟫ ≤ ⟪u.1, p₀.1⟫ at hle1; change ⟪u.1, p₂.1⟫ ≤ ⟪u.1, p₀.1⟫ at hle2
        rw [h_in u 0, h_in u 1] at hle1; rw [h_in u 0, h_in u 2] at hle2
        linarith
    · exact Or.inr (show |u.1 0| = 24 / 25 by rw [heq, abs_of_nonneg (by norm_num)])
    · exact Or.inl (Or.inl hgt)
  have hAm_sub : Am_pos ⊆ NFi := fun u ⟨hu0, hu1⟩ ↦ by
    have hsq := sphere_finTwo_sq_sum u
    have hy_ub : u.1 1 < 7 / 25 := by nlinarith [show u.1 0 < -(24 / 25 : ℝ) from hu0]
    rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₁_mem]
    intro q hq; obtain ⟨i, rfl⟩ := mem_equilateralTouchSet.mp hq
    rw [h_in u i, h_in u 1]; fin_cases i
    · nlinarith [show u.1 0 < -(24 / 25 : ℝ) from hu0, show (0 : ℝ) < u.1 1 from hu1]
    · exact le_rfl
    · nlinarith [show (0 : ℝ) < u.1 1 from hu1]
  let s0 : S¹ := ⟨WithLp.toLp 2 ![-1, 0],
    mem_sphere_zero_iff_norm.mpr (norm_toLp_finTwo_eq_one (by norm_num))⟩
  have hNFi_sub :
      NFi ⊆ Am_pos ∪ {u : S¹ | |u.1 0| < 24 / 25} ∪ {u : S¹ | |u.1 0| = 24 / 25} ∪ {s0} := by
    intro u hu
    rcases lt_trichotomy (u.1 0) (-(24 / 25)) with hlt | heq | hgt
    · rcases lt_trichotomy (u.1 1) 0 with hy0 | hy0 | hy0
      · have hle2 := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₁_mem).mp hu p₂ hp₂_mem
        change ⟪u.1, p₂.1⟫ ≤ ⟪u.1, p₁.1⟫ at hle2; rw [h_in u 1, h_in u 2] at hle2
        linarith [mul_neg_of_pos_of_neg hs3_pos hy0]
      · refine Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (WithLp.ofLp_injective 2 ?_)))
        have hsq := sphere_finTwo_sq_sum u; rw [hy0] at hsq
        have h0 : u.1 0 = -1 := by nlinarith
        ext j; fin_cases j <;> simp [s0, h0, hy0]
      · exact Or.inl (Or.inl (Or.inl ⟨hlt, hy0⟩))
    · exact Or.inl (Or.inr (show |u.1 0| = 24 / 25 by
        rw [heq, abs_neg, abs_of_nonneg (by norm_num)]))
    · rcases le_or_gt (u.1 0) (24 / 25) with hle | hgt2
      · rcases hle.eq_or_lt with hm | hm
        · exact Or.inl (Or.inr (show |u.1 0| = 24 / 25 by rw [hm, abs_of_nonneg (by norm_num)]))
        · exact Or.inl (Or.inl (Or.inr (abs_lt.mpr ⟨hgt, hm⟩)))
      · have hle0 := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp₁_mem).mp hu p₀ hp₀_mem
        change ⟪u.1, p₀.1⟫ ≤ ⟪u.1, p₁.1⟫ at hle0; rw [h_in u 0, h_in u 1] at hle0
        have hsq := sphere_finTwo_sq_sum u
        have hy_abs : |u.1 1| < 7 / 25 := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
          (by rw [sq_abs]; nlinarith)
        have h1y := abs_lt.mp hy_abs
        exfalso; nlinarith
  have hNF₀_eq_Ap : μ₀.real NF₀ = μ₀.real Ap := by
    have h1 := measureReal_mono hAp_sub (measure_ne_top μ₀ _)
    have h2 : μ₀ NF₀ ≤ μ₀ Ap + μ₀ {u : S¹ | |u.1 0| < 24 / 25} +
        μ₀ {u : S¹ | |u.1 0| = 24 / 25} := by
      refine (measure_mono hNF₀_sub).trans ?_
      exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    rw [measure_flat_band_finTwo_eq_zero, measure_abs_coord_eq_finTwo_eq_zero, add_zero, add_zero]
      at h2
    exact le_antisymm (ENNReal.toReal_mono (measure_ne_top μ₀ Ap) h2) h1
  have hNFi_eq_Am : μ₀.real NFi = μ₀.real Am_pos := by
    have h1 := measureReal_mono hAm_sub (measure_ne_top μ₀ _)
    have h2 : μ₀ NFi ≤ μ₀ Am_pos + μ₀ {u : S¹ | |u.1 0| < 24 / 25} +
        μ₀ {u : S¹ | |u.1 0| = 24 / 25} + μ₀ {s0} := by
      refine (measure_mono hNFi_sub).trans ?_
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    rw [measure_flat_band_finTwo_eq_zero, measure_abs_coord_eq_finTwo_eq_zero,
      measure_singleton_finTwo_eq_zero s0, add_zero, add_zero, add_zero] at h2
    exact le_antisymm (ENNReal.toReal_mono (measure_ne_top μ₀ Am_pos) h2) h1
  have hAm_pos_eq_neg : μ₀.real Am_pos = μ₀.real Am_neg := by
    let fY : S¹ → S¹ := fun u ↦ ⟨reflYFinTwo u.1, by simp⟩
    have hfY_m : Measurable fY :=
      (Continuous.subtype_mk (reflYFinTwo.continuous.comp continuous_subtype_val) _).measurable
    have hm_neg : MeasurableSet Am_neg :=
      ((isOpen_lt ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
          continuous_const).inter
        (isOpen_lt ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_subtype_val)
          continuous_const)).measurableSet
    have hpreY : fY ⁻¹' Am_neg = Am_pos := by
      ext u
      have hf0 : (fY u).1 0 = u.1 0 := by simp [fY, reflYFinTwo]
      have hf1 : (fY u).1 1 = -(u.1 1) := by simp [fY, reflYFinTwo]
      change (fY u).1 0 < -(24 / 25 : ℝ) ∧ (fY u).1 1 < 0 ↔
        u.1 0 < -(24 / 25 : ℝ) ∧ 0 < u.1 1
      rw [hf0, hf1]; exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩
    have hmapY : Measure.map fY μ₀ = μ₀ := hmap_refl reflYFinTwo hRy_L
    have hres := congrArg (fun m : Measure S¹ ↦ m.real Am_neg) hmapY
    rw [Measure.real, Measure.map_apply hfY_m hm_neg, hpreY] at hres
    rw [← hres, Measure.real_def]
  have hAp_eq_Am : μ₀.real Ap = μ₀.real Am_pos + μ₀.real Am_neg := by
    let Am : Set S¹ := {u : S¹ | u.1 0 < -(24 / 25 : ℝ)}
    have hm_Am : MeasurableSet Am :=
      (isOpen_lt ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
        continuous_const).measurableSet
    let fX : S¹ → S¹ := fun u ↦ ⟨reflXFinTwo u.1, by simp⟩
    have hfX_m : Measurable fX :=
      (Continuous.subtype_mk (reflXFinTwo.continuous.comp continuous_subtype_val) _).measurable
    have hpreX : fX ⁻¹' Am = Ap := by
      ext u
      have hf0 : (fX u).1 0 = -(u.1 0) := by simp [fX, reflXFinTwo]
      change (fX u).1 0 < -(24 / 25 : ℝ) ↔ (24 / 25 : ℝ) < u.1 0
      rw [hf0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hAp_Am : μ₀.real Ap = μ₀.real Am := by
      have hmapX : Measure.map fX μ₀ = μ₀ := hmap_refl reflXFinTwo hRx_L
      have hres := congrArg (fun m : Measure S¹ ↦ m.real Am) hmapX
      rw [Measure.real, Measure.map_apply hfX_m hm_Am, hpreX] at hres
      exact hres
    have hAm_cov : Am ⊆ Am_pos ∪ Am_neg ∪ {s0} := by
      intro u hu; rcases lt_trichotomy (u.1 1) 0 with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨hu, h1⟩)
      · refine Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (WithLp.ofLp_injective 2 ?_)))
        have hsq := sphere_finTwo_sq_sum u; rw [h1] at hsq
        have h0 : u.1 0 = -1 := by nlinarith [show u.1 0 < -(24 / 25 : ℝ) from hu]
        ext j; fin_cases j <;> simp [h0, h1, s0]
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
    have hAm_le : μ₀ Am ≤ μ₀ Am_pos + μ₀ Am_neg + μ₀ {s0} :=
      (measure_mono hAm_cov).trans ((measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _))
    rw [measure_singleton_finTwo_eq_zero s0, add_zero] at hAm_le
    have hle_real : μ₀.real Am ≤ μ₀.real Am_pos + μ₀.real Am_neg := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ₀ Am_pos, measure_ne_top μ₀ Am_neg⟩) hAm_le
      rwa [ENNReal.toReal_add (measure_ne_top μ₀ Am_pos) (measure_ne_top μ₀ Am_neg)] at h
    have hdisj : Disjoint Am_pos Am_neg :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.2, h2.2]
    have hm_neg : MeasurableSet Am_neg :=
      ((isOpen_lt ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val)
          continuous_const).inter
        (isOpen_lt ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_subtype_val)
          continuous_const)).measurableSet
    have hunion : Am_pos ∪ Am_neg ⊆ Am := fun u h ↦ h.elim (fun a ↦ a.1) (fun b ↦ b.1)
    have hge_real : μ₀.real Am_pos + μ₀.real Am_neg ≤ μ₀.real Am := by
      rw [← measureReal_union hdisj hm_neg (measure_ne_top μ₀ Am_pos) (measure_ne_top μ₀ Am_neg)]
      exact measureReal_mono hunion (measure_ne_top μ₀ Am)
    rw [hAp_Am]; exact le_antisymm hle_real hge_real
  have hdouble : μ₁.real NFi = 2 * μ₀.real NFi := by linarith
  have hNF₀_pos : 0 < μ₀.real NF₀ := by
    have hpos := measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos (by decide : 2 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (1 / 25 : ℝ) ≤ 1) hp₀_mem 2
    change 0 < (mixedAreaMeasure (lensBallTuple
      (lensBody 1 0 p₀ (1 / 25) zero_lt_one (by norm_num) (by norm_num)) 2)).real NF₀ at hpos
    rwa [← hL₀_eq] at hpos
  have hNFi_pos : 0 < μ₀.real NFi := by linarith
  refine ⟨hσ₁_mem, hσ₁_rot, hNFi_pos, hdouble, fun ⟨_, heq⟩ ↦ by linarith⟩

end PlanarEqBDisproof
end Papers.arxiv_2511_11901
end
