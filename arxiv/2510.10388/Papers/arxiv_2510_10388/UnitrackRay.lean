module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.HorizontalUnitrack

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finn/Wagon Witness, Smoothly Glued Unitrack Ray, and Open Conjectures

Formalization of the Finn/Wagon explicit non-trivial horizontal unitrack seed (Figure 1), the
`C^∞` glued unitrack ray on `[0, ∞)` (Section 1 & Section 3), and the open conjectures (Conjectures
E, E', and G in Section 4) of Ivan Molodyk, *On the Complexity of Bicycle Unitracks*
(`arXiv:2510.10388`).

## Main declarations

* `finnFun`, `finnFun_eq_of_mem_Ioo`, `finnExample`, `not_isTrivial_finnExample`: explicit
  non-trivial `HorizontalUnitrack` witness `t ↦ (t, 4 * exp(-1 / (t(1 - t))))`.
* `unitrackCumLength`, `unitrackRay`, `contDiffOn_unitrackRay`: `C^∞` glued horizontal unitrack
  ray `Γ : [0, ∞) → ℝ²`.
* `hasDerivWithinAt_unitrackRay`, `norm_derivWithin_unitrackRay_eq_one`,
  `derivWithin_unitrackRay_ne_zero`: unit-speed immersion of `unitrackRay` on `[0, ∞)`.
* `unitrackRay_front_eq`, `unitrackRay_front_mem_range`, `unitrackRay_front_image_eq`:
  front-wheel track containment (`Γ(s) + Γ'(s)` traces `Γ` starting at the beginning of `γ_1`).
* `ConjectureVertAmplUnbounded`, `ConjectureIterateSelfIntersects`,
  `ConjectureUnitrackSelfIntersects`, `conjectureUnitrackSelfIntersects_of_iterate`:
  canonical `Prop` formulations of Conjecture G and Conjectures E / E'.

## Source correspondence

* Section 1, Figure 1 (Finn/Wagon example): `finnFun`, `finnFun_eq_of_mem_Ioo`, `finnExample`,
  `not_isTrivial_finnExample`
* Section 1 / 3, smooth union of `γ_n`: `unitrackCumLength`, `unitrackRay`,
  `contDiffOn_unitrackRay`, `hasDerivWithinAt_unitrackRay`, `norm_derivWithin_unitrackRay_eq_one`,
  `derivWithin_unitrackRay_ne_zero`
* Section 1 / 3, front-wheel track containment from `γ_1`: `unitrackRay_front_eq`,
  `unitrackRay_front_mem_range`, `unitrackRay_front_image_eq`
* Section 4, Conjecture 4.4 (Conjecture G): `ConjectureVertAmplUnbounded`
* Section 4, Conjectures 4.5 (E) and 4.6 (E'): `ConjectureIterateSelfIntersects`,
  `ConjectureUnitrackSelfIntersects`, `conjectureUnitrackSelfIntersects_of_iterate`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Finn/Wagon concrete witness -/

/-- The Finn/Wagon seed profile `f(t) = 4 * exp(-1 / (t * (1 - t)))` (zero outside `(0, 1)`). -/
noncomputable def finnFun (t : ℝ) : ℝ :=
  4 * expNegInvGlue (t * (1 - t))

theorem finnFun_def (t : ℝ) : finnFun t = 4 * expNegInvGlue (t * (1 - t)) := rfl

/-- Explicit formula `f(t) = 4 * exp(-1 / (t * (1 - t)))` for `finnFun` on `(0, 1)`. -/
theorem finnFun_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    finnFun t = 4 * Real.exp (-1 / (t * (1 - t))) := by
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  rw [finnFun_def, expNegInvGlue, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpos)),
    ← one_div, ← neg_div]

private theorem contDiff_finnFun : ContDiff ℝ ∞ finnFun :=
  contDiff_const.mul ((expNegInvGlue.contDiff (n := ⊤)).comp
    (contDiff_id.mul (contDiff_const.sub contDiff_id)))

private theorem finnFun_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : finnFun t = 0 := by
  rw [finnFun_def, expNegInvGlue.zero_of_nonpos, mul_zero]
  nlinarith

private theorem finnFun_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : finnFun t = 0 := by
  rw [finnFun_def, expNegInvGlue.zero_of_nonpos, mul_zero]
  nlinarith

private theorem iteratedDeriv_finnFun_zero (k : ℕ) : iteratedDeriv k finnFun 0 = 0 := by
  have hflat : EqOn finnFun (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) := fun t ht ↦
    finnFun_eq_zero_of_nonpos ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (0 : ℝ))
      (contDiff_finnFun.contDiffAt.of_le (by simp)) self_mem_Iic,
    iteratedDerivWithin_congr hflat self_mem_Iic,
    iteratedDerivWithin_const]
  simp

private theorem iteratedDeriv_finnFun_one (k : ℕ) : iteratedDeriv k finnFun 1 = 0 := by
  have hflat : EqOn finnFun (fun _ : ℝ ↦ (0 : ℝ)) (Ici 1) := fun t ht ↦
    finnFun_eq_zero_of_one_le ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 : ℝ))
      (contDiff_finnFun.contDiffAt.of_le (by simp)) self_mem_Ici,
    iteratedDerivWithin_congr hflat self_mem_Ici,
    iteratedDerivWithin_const]
  simp

/-- Explicit non-trivial horizontal unitrack witness `t ↦ (t, 4 * exp(-1 / (t(1 - t))))` on
`[0, 1]` due to Finn / Wagon. -/
noncomputable def finnExample : HorizontalUnitrack :=
  let c : PlanarCurve := ⟨0, 1, fun t ↦ planePt t (finnFun t)⟩
  have hcomb : c.toFun = fun u : ℝ ↦ u • planePt 1 0 + finnFun u • planePt 0 1 := by
    funext u
    apply planePt_ext <;> simp [c]
  have hc_cd : ContDiff ℝ ∞ c.toFun := by
    rw [hcomb]
    exact (contDiff_id.smul contDiff_const).add (contDiff_finnFun.smul contDiff_const)
  have hc_hd : ∀ t : ℝ, HasDerivAt c.toFun (planePt 1 (deriv finnFun t)) t := fun t ↦ by
    have hy : HasDerivAt finnFun (deriv finnFun t) t :=
      (contDiff_finnFun.differentiable (by simp) t).hasDerivAt
    have hpt : planePt 1 (deriv finnFun t) =
        (1 : ℝ) • planePt 1 0 + deriv finnFun t • planePt 0 1 := by
      apply planePt_ext <;> simp
    rw [hcomb, hpt]
    exact ((hasDerivAt_id t).smul_const (planePt 1 0)).add (hy.smul_const (planePt 0 1))
  let γ : ImmersedPlanarCurve :=
    ⟨c, ⟨zero_lt_one, hc_cd.contDiffOn, fun t ht ↦ by
      change derivWithin c.toFun (Icc 0 1) t ≠ 0
      rw [(hc_hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      intro h0
      have : planeX (planePt 1 (deriv finnFun t)) = 0 := by rw [h0, planeX_zero]
      simp at this⟩⟩
  ⟨γ, (isHorizontalUnitrack_iff_unitTangent γ).2 <| by
    have hvel_eq : EqOn γ.vel (fun u ↦ planePt 1 (deriv finnFun u)) γ.domain := fun t ht ↦
      (hc_hd t).hasDerivWithinAt.derivWithin (γ.uniqueDiffOn_domain t ht)
    have hvcomb : (fun u ↦ planePt 1 (deriv finnFun u)) =
        fun u : ℝ ↦ (1 : ℝ) • planePt 1 0 + deriv finnFun u • planePt 0 1 := by
      funext u
      apply planePt_ext <;> simp
    have hvel_cd : ContDiff ℝ ∞ (fun u ↦ planePt 1 (deriv finnFun u)) := by
      rw [hvcomb]
      exact contDiff_const.add
        ((contDiff_infty_iff_deriv.1 contDiff_finnFun).2.smul contDiff_const)
    have hcvel_cd : ContDiff ℝ ∞ (fun _ : ℝ ↦ planePt 1 0) := contDiff_const
    have hvel_0 : ∀ k : ℕ, iteratedDerivWithin k γ.vel γ.domain γ.a =
        iteratedDerivWithin k (fun _ : ℝ ↦ planePt 1 0) γ.domain γ.a := fun k ↦ by
      rw [iteratedDerivWithin_congr hvel_eq γ.a_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hvel_cd.contDiffAt.of_le (by simp)) γ.a_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hcvel_cd.contDiffAt.of_le (by simp)) γ.a_mem_domain]
      change iteratedDeriv k (fun u ↦ planePt 1 (deriv finnFun u)) 0 =
        iteratedDeriv k (fun _ : ℝ ↦ planePt 1 0) 0
      cases k with
      | zero =>
        have hd0 : deriv finnFun 0 = 0 := by simpa using iteratedDeriv_finnFun_zero 1
        simp [hd0]
      | succ k =>
        apply planePt_ext
        · change planeX (iteratedDeriv (k + 1) (fun u ↦ planePt 1 (deriv finnFun u)) 0) =
            planeX (iteratedDeriv (k + 1) (fun _ : ℝ ↦ planePt 1 0) 0)
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ,
            ← iteratedDerivWithin_planeX uniqueDiffOn_univ hvel_cd.contDiffOn (k + 1) (mem_univ _),
            ← iteratedDerivWithin_planeX uniqueDiffOn_univ hcvel_cd.contDiffOn (k + 1)
              (mem_univ _)]
          simp [iteratedDerivWithin_const]
        · change planeY (iteratedDeriv (k + 1) (fun u ↦ planePt 1 (deriv finnFun u)) 0) =
            planeY (iteratedDeriv (k + 1) (fun _ : ℝ ↦ planePt 1 0) 0)
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ,
            ← iteratedDerivWithin_planeY uniqueDiffOn_univ hvel_cd.contDiffOn (k + 1) (mem_univ _),
            ← iteratedDerivWithin_planeY uniqueDiffOn_univ hcvel_cd.contDiffOn (k + 1)
              (mem_univ _)]
          have hk0 : iteratedDeriv (k + 1) (deriv finnFun) 0 = 0 := by
            rw [← iteratedDeriv_succ']
            exact iteratedDeriv_finnFun_zero (k + 2)
          simpa using hk0
    have hvel_1 : ∀ k : ℕ, iteratedDerivWithin k γ.vel γ.domain γ.b =
        iteratedDerivWithin k (fun _ : ℝ ↦ planePt 1 0) γ.domain γ.b := fun k ↦ by
      rw [iteratedDerivWithin_congr hvel_eq γ.b_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hvel_cd.contDiffAt.of_le (by simp)) γ.b_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hcvel_cd.contDiffAt.of_le (by simp)) γ.b_mem_domain]
      change iteratedDeriv k (fun u ↦ planePt 1 (deriv finnFun u)) 1 =
        iteratedDeriv k (fun _ : ℝ ↦ planePt 1 0) 1
      cases k with
      | zero =>
        have hd1 : deriv finnFun 1 = 0 := by simpa using iteratedDeriv_finnFun_one 1
        simp [hd1]
      | succ k =>
        apply planePt_ext
        · change planeX (iteratedDeriv (k + 1) (fun u ↦ planePt 1 (deriv finnFun u)) 1) =
            planeX (iteratedDeriv (k + 1) (fun _ : ℝ ↦ planePt 1 0) 1)
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ,
            ← iteratedDerivWithin_planeX uniqueDiffOn_univ hvel_cd.contDiffOn (k + 1) (mem_univ _),
            ← iteratedDerivWithin_planeX uniqueDiffOn_univ hcvel_cd.contDiffOn (k + 1)
              (mem_univ _)]
          simp [iteratedDerivWithin_const]
        · change planeY (iteratedDeriv (k + 1) (fun u ↦ planePt 1 (deriv finnFun u)) 1) =
            planeY (iteratedDeriv (k + 1) (fun _ : ℝ ↦ planePt 1 0) 1)
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ,
            ← iteratedDerivWithin_planeY uniqueDiffOn_univ hvel_cd.contDiffOn (k + 1) (mem_univ _),
            ← iteratedDerivWithin_planeY uniqueDiffOn_univ hcvel_cd.contDiffOn (k + 1)
              (mem_univ _)]
          have hk1 : iteratedDeriv (k + 1) (deriv finnFun) 1 = 0 := by
            rw [← iteratedDeriv_succ']
            exact iteratedDeriv_finnFun_one (k + 2)
          simpa using hk1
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
    · change planePt 0 (finnFun 0) = planePt 0 0
      rw [finnFun_eq_zero_of_nonpos le_rfl]
    · change planePt 1 (finnFun 1) = planePt 1 0
      rw [finnFun_eq_zero_of_one_le le_rfl]
    · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 0 γ.a_mem_domain] using hunit_0 0
    · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 1 γ.b_mem_domain] using hunit_1 0
    · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.a = 0
      rw [hunit_0 k, iteratedDerivWithin_congr hconst_unit γ.a_mem_domain,
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]
    · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.b = 0
      rw [hunit_1 k, iteratedDerivWithin_congr hconst_unit γ.b_mem_domain,
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]⟩

/-- The Finn/Wagon curve `finnExample` is non-trivial, so `HorizontalUnitrack` is genuinely
inhabited by a non-trivial unitrack seed. -/
theorem not_isTrivial_finnExample : ¬ finnExample.IsTrivial := by
  intro htriv
  have hmem : (1 / 2 : ℝ) ∈ finnExample.domain := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  have h0 := htriv (1 / 2) hmem
  change finnFun (1 / 2) = 0 at h0
  have hpos : 0 < finnFun (1 / 2) := by
    rw [finnFun_def]
    exact mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num))
  linarith

/-! ### Glued unitrack ray on `[0, ∞)` and Section 4 conjectures -/

/-- Cumulative arc length `S_n = ∑_{k < n} L(γ_k)` of the first `n` segments of the glued
unitrack ray. -/
noncomputable def unitrackCumLength (γ₀ : HorizontalUnitrack) : ℕ → ℝ
  | 0 => 0
  | n + 1 => unitrackCumLength γ₀ n + (unitrackIter γ₀ n).curveLength

@[simp]
theorem unitrackCumLength_zero (γ₀ : HorizontalUnitrack) : unitrackCumLength γ₀ 0 = 0 := rfl

@[simp]
theorem unitrackCumLength_succ (γ₀ : HorizontalUnitrack) (n : ℕ) :
    unitrackCumLength γ₀ (n + 1) = unitrackCumLength γ₀ n + (unitrackIter γ₀ n).curveLength := rfl

theorem le_unitrackCumLength (γ₀ : HorizontalUnitrack) (n : ℕ) :
    (n : ℝ) ≤ unitrackCumLength γ₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, unitrackCumLength_succ]
    linarith [one_le_curveLength (unitrackIter γ₀ n)]

theorem unitrackCumLength_strictMono (γ₀ : HorizontalUnitrack) :
    StrictMono (unitrackCumLength γ₀) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [unitrackCumLength_succ]
  exact lt_add_of_pos_right _ (unitrackIter γ₀ n).toCurve.curveLength_pos

/-- Smoothly glued unitrack ray `Γ : [0, ∞) → ℝ²` formed by translating each natural-parametrized
segment `γ_n = φ^n(γ_0)` horizontally by `(n, 0)` on `[S_n, S_{n+1})`. -/
noncomputable def unitrackRay (γ₀ : HorizontalUnitrack) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let h : ∃ n : ℕ, s < unitrackCumLength γ₀ (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact ⟨n, hn.trans_le (by
      have := le_unitrackCumLength γ₀ (n + 1)
      push_cast at this ⊢
      linarith)⟩
  let n := Nat.find h
  (unitrackIter γ₀ n).toCurve.naturalParam (s - unitrackCumLength γ₀ n) + planePt n 0

theorem unitrackRay_eq_on_Ico (γ₀ : HorizontalUnitrack) (n : ℕ) {s : ℝ}
    (hs1 : unitrackCumLength γ₀ n ≤ s) (hs2 : s < unitrackCumLength γ₀ (n + 1)) :
    unitrackRay γ₀ s =
      (unitrackIter γ₀ n).toCurve.naturalParam (s - unitrackCumLength γ₀ n) + planePt n 0 := by
  let h : ∃ m : ℕ, s < unitrackCumLength γ₀ (m + 1) := ⟨n, hs2⟩
  have hfind : Nat.find h = n := by
    apply (Nat.find_eq_iff h).mpr
    refine ⟨hs2, fun m hm hnot ↦ ?_⟩
    have hm1 : m + 1 ≤ n := hm
    have hle : unitrackCumLength γ₀ (m + 1) ≤ unitrackCumLength γ₀ n :=
      (unitrackCumLength_strictMono γ₀).monotone hm1
    linarith
  change (unitrackIter γ₀ (Nat.find _)).toCurve.naturalParam
      (s - unitrackCumLength γ₀ (Nat.find _)) + planePt (Nat.find _) 0 = _
  rw [hfind]

theorem unitrackRay_eq_on_Icc (γ₀ : HorizontalUnitrack) (n : ℕ) {s : ℝ}
    (hs1 : unitrackCumLength γ₀ n ≤ s) (hs2 : s ≤ unitrackCumLength γ₀ (n + 1)) :
    unitrackRay γ₀ s =
      (unitrackIter γ₀ n).toCurve.naturalParam (s - unitrackCumLength γ₀ n) + planePt n 0 := by
  rcases eq_or_lt_of_le hs2 with rfl | hlt
  · have hs_left : unitrackCumLength γ₀ (n + 1) ≤ unitrackCumLength γ₀ (n + 1) := le_rfl
    have hs_right : unitrackCumLength γ₀ (n + 1) < unitrackCumLength γ₀ (n + 1 + 1) :=
      unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self _)
    rw [unitrackRay_eq_on_Ico γ₀ (n + 1) hs_left hs_right]
    rw [sub_self, ImmersedPlanarCurve.naturalParam_zero, unitrackCumLength_succ,
      add_sub_cancel_left]
    have hL : (unitrackIter γ₀ n).toCurve.naturalParam (unitrackIter γ₀ n).curveLength =
        (unitrackIter γ₀ n).toFun (unitrackIter γ₀ n).b :=
      (unitrackIter γ₀ n).toCurve.naturalParam_curveLength
    rw [hL]
    change (unitrackIter γ₀ (n + 1)).toFun (unitrackIter γ₀ (n + 1)).a + planePt (n + 1 : ℕ) 0 =
      (unitrackIter γ₀ n).toFun (unitrackIter γ₀ n).b + planePt (n : ℕ) 0
    rw [(unitrackIter γ₀ (n + 1)).toFun_a, (unitrackIter γ₀ n).toFun_b]
    apply planePt_ext <;> simp
    ring
  · exact unitrackRay_eq_on_Ico γ₀ n hs1 hlt

private theorem contDiffOn_glue_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) :
    ∀ {a c b : ℝ}, a < c → c < b → ∀ {h f g : ℝ → E},
      ContDiffOn ℝ ∞ f (Icc a c) → ContDiffOn ℝ ∞ g (Icc c b) →
      (∀ u ∈ Icc a c, h u = f u) → (∀ u ∈ Icc c b, h u = g u) →
      (∀ k : ℕ, iteratedDerivWithin k f (Icc a c) c = iteratedDerivWithin k g (Icc c b) c) →
      ContDiffOn ℝ m h (Ioo a b) := by
  induction m with
  | zero =>
    intro a c b hac hcb h f g hf hg hfl hgr _
    rw [Nat.cast_zero, contDiffOn_zero]
    have h1 : ContinuousOn h (Icc a c) := hf.continuousOn.congr fun u hu ↦ hfl u hu
    have h2 : ContinuousOn h (Icc c b) := hg.continuousOn.congr fun u hu ↦ hgr u hu
    have h12 : ContinuousOn h (Icc a c ∪ Icc c b) :=
      (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨h1, h2⟩
    refine h12.mono fun u hu ↦ ?_
    rcases le_or_gt u c with huc | hcu
    · exact Or.inl ⟨hu.1.le, huc⟩
    · exact Or.inr ⟨hcu.le, hu.2.le⟩
  | succ m ih =>
    intro a c b hac hcb h f g hf hg hfl hgr hmatch
    have hs1 : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
    have hs2 : UniqueDiffOn ℝ (Icc c b) := uniqueDiffOn_Icc hcb
    have hf1 : DifferentiableOn ℝ f (Icc a c) := hf.differentiableOn (by simp)
    have hg1 : DifferentiableOn ℝ g (Icc c b) := hg.differentiableOn (by simp)
    let f' : ℝ → E := derivWithin f (Icc a c)
    let g' : ℝ → E := derivWithin g (Icc c b)
    let D : ℝ → E := fun u ↦ if u ≤ c then f' u else g' u
    have hD_l : ∀ u ∈ Icc a c, D u = f' u := fun u hu ↦ by
      dsimp [D]
      split_ifs <;> first | rfl | linarith [hu.2]
    have hD_r : ∀ u ∈ Icc c b, D u = g' u := fun u hu ↦ by
      dsimp [D]
      split_ifs with hle
      · obtain rfl := le_antisymm hu.1 hle
        simpa [f', g', ← iteratedDerivWithin_one] using hmatch 1
      · rfl
    have hD_cd : ContDiffOn ℝ m D (Ioo a b) := by
      refine ih hac hcb (hf.derivWithin hs1 (by simp)) (hg.derivWithin hs2 (by simp))
        hD_l hD_r fun k ↦ ?_
      rw [← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
      exact hmatch (k + 1)
    have h_hd : ∀ u ∈ Ioo a b, HasDerivWithinAt h (D u) (Ioo a b) u := by
      intro u hu
      rcases lt_trichotomy u c with huc | rfl | hcu
      · have hf_hd : HasDerivWithinAt f (f' u) (Icc a c) u :=
          (hf1 u ⟨hu.1.le, huc.le⟩).hasDerivWithinAt
        have hmem : Ioo a c ∈ 𝓝 u := isOpen_Ioo.mem_nhds ⟨hu.1, huc⟩
        have hf_at : HasDerivAt f (f' u) u := (hf_hd.mono Ioo_subset_Icc_self).hasDerivAt hmem
        have heq : h =ᶠ[𝓝 u] f := by
          filter_upwards [hmem] with v hv
          exact hfl v (Ioo_subset_Icc_self hv)
        rw [hD_l u ⟨hu.1.le, huc.le⟩]
        exact (hf_at.congr_of_eventuallyEq heq).hasDerivWithinAt
      · have hmem_l : Icc a u ∈ 𝓝[≤] u :=
          mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hac, fun v hv ↦ ⟨hv.1.le, hv.2⟩⟩
        have hmem_r : Icc u b ∈ 𝓝[≥] u :=
          mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hcb, fun v hv ↦ ⟨hv.2, hv.1.le⟩⟩
        have hf_hd : HasDerivWithinAt f (f' u) (Iic u) u :=
          ((hf1 u ⟨hac.le, le_rfl⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin hmem_l
        have hg_hd : HasDerivWithinAt g (g' u) (Ici u) u :=
          ((hg1 u ⟨le_rfl, hcb.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin hmem_r
        have heq_f : h =ᶠ[𝓝[≤] u] f := by
          filter_upwards [hmem_l] with v hv
          exact hfl v hv
        have heq_g : h =ᶠ[𝓝[≥] u] g := by
          filter_upwards [hmem_r] with v hv
          exact hgr v hv
        have hm1 : f' u = g' u := by
          simpa [f', g', ← iteratedDerivWithin_one] using hmatch 1
        have hh_l : HasDerivWithinAt h (f' u) (Iic u) u :=
          hf_hd.congr_of_eventuallyEq heq_f (hfl u ⟨hac.le, le_rfl⟩)
        have hh_r : HasDerivWithinAt h (f' u) (Ici u) u :=
          (hm1 ▸ hg_hd).congr_of_eventuallyEq heq_g (hgr u ⟨le_rfl, hcb.le⟩)
        have hh_at : HasDerivAt h (f' u) u := by
          rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := u)]
          exact hh_l.union hh_r
        rw [hD_l u ⟨hac.le, le_rfl⟩]
        exact hh_at.hasDerivWithinAt
      · have hg_hd : HasDerivWithinAt g (g' u) (Icc c b) u :=
          (hg1 u ⟨hcu.le, hu.2.le⟩).hasDerivWithinAt
        have hmem : Ioo c b ∈ 𝓝 u := isOpen_Ioo.mem_nhds ⟨hcu, hu.2⟩
        have hg_at : HasDerivAt g (g' u) u := (hg_hd.mono Ioo_subset_Icc_self).hasDerivAt hmem
        have heq : h =ᶠ[𝓝 u] g := by
          filter_upwards [hmem] with v hv
          exact hgr v (Ioo_subset_Icc_self hv)
        rw [hD_r u ⟨hcu.le, hu.2.le⟩]
        exact (hg_at.congr_of_eventuallyEq heq).hasDerivWithinAt
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun u hu ↦ (h_hd u hu).differentiableWithinAt, fun hbad ↦ absurd hbad (by simp), ?_⟩
    exact hD_cd.congr fun u hu ↦ (h_hd u hu).derivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)

private theorem iteratedDerivWithin_comp_sub_const_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ}
    (f_cd : ContDiffOn ℝ ∞ f (Icc 0 (b - a))) (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    (hab : a < b) (hc : c = a) :
    iteratedDerivWithin k (fun u ↦ f (u - c)) (Icc a b) t =
      iteratedDerivWithin k f (Icc 0 (b - a)) (t - c) := by
  rw [hc]
  clear hc c
  induction k generalizing f t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    have hf_diff : DifferentiableOn ℝ f (Icc 0 (b - a)) := f_cd.differentiableOn (by simp)
    have hsub_maps : MapsTo (fun u : ℝ ↦ u - a) (Icc a b) (Icc 0 (b - a)) := fun u hu ↦
      ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 a⟩
    have hderiv_eq : EqOn (derivWithin (fun u ↦ f (u - a)) (Icc a b))
        (fun u ↦ derivWithin f (Icc 0 (b - a)) (u - a)) (Icc a b) := by
      intro u hu
      have hd_sub : HasDerivWithinAt (fun v : ℝ ↦ v - a) 1 (Icc a b) u := by
        simpa using ((hasDerivAt_id u).sub_const a).hasDerivWithinAt
      have hd_f : HasDerivWithinAt f (derivWithin f (Icc 0 (b - a)) (u - a))
          (Icc 0 (b - a)) (u - a) :=
        (hf_diff (u - a) (hsub_maps hu)).hasDerivWithinAt
      have hcomp := hd_f.scomp u hd_sub hsub_maps
      rw [one_smul] at hcomp
      exact hcomp.derivWithin (uniqueDiffOn_Icc hab u hu)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ',
      iteratedDerivWithin_congr hderiv_eq ht]
    exact ih (f_cd.derivWithin (uniqueDiffOn_Icc (sub_pos.mpr hab)) (by simp)) ht

/-- The glued horizontal unitrack ray `unitrackRay γ₀` is `C^∞` on `[0, ∞)`. -/
theorem contDiffOn_unitrackRay (γ₀ : HorizontalUnitrack) :
    ContDiffOn ℝ ∞ (unitrackRay γ₀) (Ici 0) := by
  rw [contDiffOn_infty]
  intro m s hs
  by_cases hs0 : s = 0
  · subst hs0
    have hmem : Icc 0 (unitrackCumLength γ₀ 1) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (unitrackCumLength γ₀ 1), isOpen_Iio, ?_, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
      exact unitrackCumLength_strictMono γ₀ zero_lt_one
    have hcd : ContDiffOn ℝ ∞ (unitrackRay γ₀) (Icc 0 (unitrackCumLength γ₀ 1)) := by
      have hseg : ContDiffOn ℝ ∞ (fun u ↦ (unitrackIter γ₀ 0).toCurve.naturalParam
          (u - unitrackCumLength γ₀ 0) + planePt (0 : ℕ) 0)
          (Icc 0 (unitrackCumLength γ₀ 1)) := by
        have hnp := (unitrackIter γ₀ 0).toCurve.contDiffOn_naturalParam
        have hmaps : MapsTo (fun u ↦ u - unitrackCumLength γ₀ 0)
            (Icc 0 (unitrackCumLength γ₀ 1))
            (unitrackIter γ₀ 0).toCurve.naturalParamDomain := fun u hu ↦ by
          change u - 0 ∈ Icc 0 (unitrackIter γ₀ 0).curveLength
          simpa using hu
        exact (hnp.comp (contDiffOn_id.sub contDiffOn_const) hmaps).add contDiffOn_const
      refine hseg.congr fun u hu ↦ ?_
      exact unitrackRay_eq_on_Icc γ₀ 0 (by simpa using hu.1) hu.2
    exact ((hcd.contDiffWithinAt
      ⟨le_rfl, (unitrackCumLength_strictMono γ₀ zero_lt_one).le⟩).mono_of_mem_nhdsWithin
      hmem).of_le (by simp)
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let h_ex : ∃ n : ℕ, s < unitrackCumLength γ₀ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt s
      exact ⟨n, hn.trans_le (by
        have := le_unitrackCumLength γ₀ (n + 1)
        push_cast at this ⊢
        linarith)⟩
    let n := Nat.find h_ex
    have hsn1 : s < unitrackCumLength γ₀ (n + 1) := Nat.find_spec h_ex
    have hns : unitrackCumLength γ₀ n ≤ s := by
      cases hn_eq : n with
      | zero => exact hs
      | succ k =>
        by_contra hlt
        push Not at hlt
        have hklt : k < n := by omega
        exact Nat.find_min h_ex hklt hlt
    rcases eq_or_lt_of_le hns with h_eq | hlt_left
    · cases hn_eq : n with
      | zero =>
        rw [hn_eq, unitrackCumLength_zero] at h_eq
        exact False.elim (hs_pos.ne h_eq)
      | succ k =>
        rw [hn_eq] at h_eq hsn1
        let a := unitrackCumLength γ₀ k
        let c := unitrackCumLength γ₀ (k + 1)
        let b := unitrackCumLength γ₀ (k + 2)
        have hac : a < c := unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self k)
        have hcb : c < b := unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self (k + 1))
        let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
          (unitrackIter γ₀ k).toCurve.naturalParam (u - a) + planePt k 0
        let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
          (unitrackIter γ₀ (k + 1)).toCurve.naturalParam (u - c) + planePt (k + 1 : ℕ) 0
        have hf_cd : ContDiffOn ℝ ∞ f (Icc a c) := by
          have hnp := (unitrackIter γ₀ k).toCurve.contDiffOn_naturalParam
          have hmaps : MapsTo (fun u ↦ u - a) (Icc a c)
              (unitrackIter γ₀ k).toCurve.naturalParamDomain := fun u hu ↦ by
            change u - unitrackCumLength γ₀ k ∈ Icc 0 (unitrackIter γ₀ k).curveLength
            exact ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
          exact (hnp.comp (contDiffOn_id.sub contDiffOn_const) hmaps).add contDiffOn_const
        have hg_cd : ContDiffOn ℝ ∞ g (Icc c b) := by
          have hnp := (unitrackIter γ₀ (k + 1)).toCurve.contDiffOn_naturalParam
          have hmaps : MapsTo (fun u ↦ u - c) (Icc c b)
              (unitrackIter γ₀ (k + 1)).toCurve.naturalParamDomain := fun u hu ↦ by
            change u - unitrackCumLength γ₀ (k + 1) ∈ Icc 0 (unitrackIter γ₀ (k + 1)).curveLength
            exact ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
          exact (hnp.comp (contDiffOn_id.sub contDiffOn_const) hmaps).add contDiffOn_const
        have hmatch : ∀ j : ℕ,
            iteratedDerivWithin j f (Icc a c) c = iteratedDerivWithin j g (Icc c b) c := by
          intro j
          cases j with
          | zero =>
            simp only [iteratedDerivWithin_zero, f, g, sub_self,
              ImmersedPlanarCurve.naturalParam_zero]
            have hc_sub : c - a = (unitrackIter γ₀ k).toCurve.curveLength := by
              change unitrackCumLength γ₀ (k + 1) - unitrackCumLength γ₀ k = _
              rw [unitrackCumLength_succ, add_sub_cancel_left]
              rfl
            change (unitrackIter γ₀ k).toCurve.naturalParam (c - a) + planePt (k : ℕ) 0 =
              (unitrackIter γ₀ (k + 1)).toCurve.toFun
                (unitrackIter γ₀ (k + 1)).toCurve.a + planePt (k + 1 : ℕ) 0
            rw [hc_sub, ImmersedPlanarCurve.naturalParam_curveLength]
            change (unitrackIter γ₀ k).toFun (unitrackIter γ₀ k).b + planePt (k : ℕ) 0 =
              (unitrackIter γ₀ (k + 1)).toFun (unitrackIter γ₀ (k + 1)).a + planePt (k + 1 : ℕ) 0
            rw [(unitrackIter γ₀ k).toFun_b, (unitrackIter γ₀ (k + 1)).toFun_a]
            apply planePt_ext <;> simp
            ring
          | succ j =>
            have hf_shift : f = (fun u ↦ (unitrackIter γ₀ k).toCurve.naturalParam (u - a)) +
                (fun _ ↦ planePt (k : ℕ) 0) := rfl
            have hg_shift : g = (fun u ↦ (unitrackIter γ₀ (k + 1)).toCurve.naturalParam (u - c)) +
                (fun _ ↦ planePt (k + 1 : ℕ) 0) := rfl
            have hnp_k := (unitrackIter γ₀ k).toCurve.contDiffOn_naturalParam
            have hnp_k1 := (unitrackIter γ₀ (k + 1)).toCurve.contDiffOn_naturalParam
            have hcd_fk : ContDiffOn ℝ ∞ (fun u ↦ (unitrackIter γ₀ k).toCurve.naturalParam (u - a))
                (Icc a c) := by
              refine hnp_k.comp (contDiffOn_id.sub contDiffOn_const) fun u hu ↦ ?_
              change u - a ∈ Icc 0 (unitrackIter γ₀ k).curveLength
              exact ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
            have hcd_gk : ContDiffOn ℝ ∞
                (fun u ↦ (unitrackIter γ₀ (k + 1)).toCurve.naturalParam (u - c)) (Icc c b) := by
              refine hnp_k1.comp (contDiffOn_id.sub contDiffOn_const) fun u hu ↦ ?_
              change u - c ∈ Icc 0 (unitrackIter γ₀ (k + 1)).curveLength
              exact ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
            rw [hf_shift, hg_shift,
              iteratedDerivWithin_add (right_mem_Icc.mpr hac.le) (uniqueDiffOn_Icc hac)
                ((hcd_fk.contDiffWithinAt (right_mem_Icc.mpr hac.le)).of_le (by simp))
                contDiffWithinAt_const,
              iteratedDerivWithin_add (left_mem_Icc.mpr hcb.le) (uniqueDiffOn_Icc hcb)
                ((hcd_gk.contDiffWithinAt (left_mem_Icc.mpr hcb.le)).of_le (by simp))
                contDiffWithinAt_const,
              iteratedDerivWithin_const, iteratedDerivWithin_const]
            simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
            have hca : c - a = (unitrackIter γ₀ k).curveLength := by
              change unitrackCumLength γ₀ (k + 1) - unitrackCumLength γ₀ k = _
              rw [unitrackCumLength_succ, add_sub_cancel_left]
            have hbc : b - c = (unitrackIter γ₀ (k + 1)).curveLength := by
              change unitrackCumLength γ₀ (k + 2) - unitrackCumLength γ₀ (k + 1) = _
              rw [unitrackCumLength_succ, add_sub_cancel_left]
            have hnp_k_ca : ContDiffOn ℝ ∞ (unitrackIter γ₀ k).toCurve.naturalParam
                (Icc 0 (c - a)) := by
              rw [hca]
              exact hnp_k
            have hnp_k1_bc : ContDiffOn ℝ ∞ (unitrackIter γ₀ (k + 1)).toCurve.naturalParam
                (Icc 0 (b - c)) := by
              rw [hbc]
              exact hnp_k1
            have hf_trans := iteratedDerivWithin_comp_sub_const_Icc
              hnp_k_ca (j + 1) (right_mem_Icc.mpr hac.le) hac rfl
            have hg_trans := iteratedDerivWithin_comp_sub_const_Icc
              hnp_k1_bc (j + 1) (left_mem_Icc.mpr hcb.le) hcb rfl
            rw [hf_trans, hg_trans, hca, hbc, sub_self]
            change iteratedDerivWithin (j + 1) (unitrackIter γ₀ k).toCurve.naturalParam
                (unitrackIter γ₀ k).toCurve.naturalParamDomain
                (unitrackIter γ₀ k).toCurve.curveLength =
              iteratedDerivWithin (j + 1) (unitrackIter γ₀ (k + 1)).toCurve.naturalParam
                (unitrackIter γ₀ (k + 1)).toCurve.naturalParamDomain 0
            cases j with
            | zero =>
              simp only [Nat.zero_add, iteratedDerivWithin_one]
              have h1 := (unitrackIter γ₀ k).2.2.2.2.1
              have h2 := (unitrackIter γ₀ (k + 1)).2.2.2.1
              exact h1.trans h2.symm
            | succ j =>
              have hfk := ((unitrackIter γ₀ k).2.2.2.2.2 (j + 2) (by omega)).2
              have hgk := ((unitrackIter γ₀ (k + 1)).2.2.2.2.2 (j + 2) (by omega)).1
              exact hfk.trans hgk.symm
        have hIoo : ContDiffOn ℝ m (unitrackRay γ₀) (Ioo a b) :=
          contDiffOn_glue_Ioo m hac hcb hf_cd hg_cd
            (fun u hu ↦ unitrackRay_eq_on_Icc γ₀ k hu.1 hu.2)
            (fun u hu ↦ unitrackRay_eq_on_Icc γ₀ (k + 1) hu.1 hu.2)
            hmatch
        have hsc : s = c := h_eq.symm
        rw [hsc]
        exact ((hIoo.contDiffAt (isOpen_Ioo.mem_nhds ⟨hac, hcb⟩)).contDiffWithinAt)
    · have hIoo : ContDiffOn ℝ ∞ (unitrackRay γ₀)
          (Ioo (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) := by
        have hnp := (unitrackIter γ₀ n).toCurve.contDiffOn_naturalParam
        have hmaps : MapsTo (fun u ↦ u - unitrackCumLength γ₀ n)
            (Ioo (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1)))
            (unitrackIter γ₀ n).toCurve.naturalParamDomain := fun u hu ↦ by
          change u - unitrackCumLength γ₀ n ∈ Icc 0 (unitrackIter γ₀ n).curveLength
          exact ⟨sub_nonneg.mpr hu.1.le, by rw [unitrackCumLength_succ] at hu; linarith [hu.2]⟩
        have hseg : ContDiffOn ℝ ∞ (fun u ↦
            (unitrackIter γ₀ n).toCurve.naturalParam (u - unitrackCumLength γ₀ n) +
              planePt (n : ℕ) 0)
            (Ioo (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) :=
          (hnp.comp (contDiffOn_id.sub contDiffOn_const) hmaps).add contDiffOn_const
        exact hseg.congr fun u hu ↦ unitrackRay_eq_on_Ico γ₀ n hu.1.le hu.2
      exact ((hIoo.contDiffAt (isOpen_Ioo.mem_nhds ⟨hlt_left, hsn1⟩)).contDiffWithinAt).of_le
        (by simp)

private theorem exists_mem_Icc_unitrackCumLength (γ₀ : HorizontalUnitrack) {s : ℝ}
    (hs : s ∈ Set.Ici (0 : ℝ)) :
    ∃ n : ℕ, s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1)) := by
  have h_ex : ∃ m : ℕ, s < unitrackCumLength γ₀ (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt s
    exact ⟨m, hm.trans_le (by
      have := le_unitrackCumLength γ₀ (m + 1)
      push_cast at this ⊢
      linarith)⟩
  let n := Nat.find h_ex
  have hsn1 : s < unitrackCumLength γ₀ (n + 1) := Nat.find_spec h_ex
  have hns : unitrackCumLength γ₀ n ≤ s := by
    cases hn_eq : n with
    | zero => exact hs
    | succ k =>
      by_contra hlt
      push Not at hlt
      exact Nat.find_min h_ex (by omega) hlt
  exact ⟨n, hns, hsn1.le⟩

private theorem sub_mem_naturalParamDomain {γ₀ : HorizontalUnitrack} {n : ℕ} {s : ℝ}
    (hs : s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) :
    s - unitrackCumLength γ₀ n ∈ (unitrackIter γ₀ n).toCurve.naturalParamDomain := by
  refine ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr ?_⟩
  have h2 := hs.2
  rw [unitrackCumLength_succ] at h2
  exact h2

private theorem hasDerivWithinAt_unitrackRay_Icc (γ₀ : HorizontalUnitrack) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) :
    HasDerivWithinAt (unitrackRay γ₀)
      ((unitrackIter γ₀ n).unitTangent
        ((unitrackIter γ₀ n).toCurve.arcLengthInv (s - unitrackCumLength γ₀ n)))
      (Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) s := by
  let S := unitrackCumLength γ₀ n
  let S1 := unitrackCumLength γ₀ (n + 1)
  let γn := (unitrackIter γ₀ n).toCurve
  have hu : s - S ∈ γn.naturalParamDomain := sub_mem_naturalParamDomain hs
  have hd_nat : HasDerivWithinAt γn.naturalParam
      (γn.unitTangent (γn.arcLengthInv (s - S))) γn.naturalParamDomain (s - S) := by
    have hdiff :=
      (γn.contDiffOn_naturalParam.differentiableOn (by simp) (s - S) hu).hasDerivWithinAt
    rwa [γn.derivWithin_naturalParam_eq_unitTangent hu] at hdiff
  have hd_sub : HasDerivWithinAt (fun x : ℝ ↦ x - S) 1 (Icc S S1) s := by
    simpa using ((hasDerivAt_id s).sub_const S).hasDerivWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ x - S) (Icc S S1) γn.naturalParamDomain := fun _ hx ↦
    sub_mem_naturalParamDomain hx
  have hcomp : HasDerivWithinAt (fun x : ℝ ↦ γn.naturalParam (x - S))
      (γn.unitTangent (γn.arcLengthInv (s - S))) (Icc S S1) s := by
    simpa only [Function.comp_def, one_smul] using hd_nat.scomp s hd_sub hmaps
  have hadd := hcomp.add (hasDerivWithinAt_const s (Icc S S1) (planePt (n : ℕ) 0))
  rw [add_zero] at hadd
  exact hadd.congr (fun x hx ↦ unitrackRay_eq_on_Icc γ₀ n hx.1 hx.2)
    (unitrackRay_eq_on_Icc γ₀ n hs.1 hs.2)

private theorem hasDerivAt_unitrackRay_cumLength_succ (γ₀ : HorizontalUnitrack) (k : ℕ) :
    HasDerivAt (unitrackRay γ₀) (planePt 1 0) (unitrackCumLength γ₀ (k + 1)) := by
  let a := unitrackCumLength γ₀ k
  let c := unitrackCumLength γ₀ (k + 1)
  let b := unitrackCumLength γ₀ (k + 2)
  have hac : a < c := unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self k)
  have hcb : c < b := unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self (k + 1))
  have hl_Icc : HasDerivWithinAt (unitrackRay γ₀) (planePt 1 0) (Icc a c) c := by
    have h := hasDerivWithinAt_unitrackRay_Icc γ₀ k (right_mem_Icc.mpr hac.le)
    have hca : c - a = (unitrackIter γ₀ k).toCurve.curveLength := by
      change unitrackCumLength γ₀ (k + 1) - unitrackCumLength γ₀ k = _
      rw [unitrackCumLength_succ, add_sub_cancel_left]
      rfl
    have htan : (unitrackIter γ₀ k).unitTangent
        ((unitrackIter γ₀ k).toCurve.arcLengthInv (c - a)) = planePt 1 0 := by
      rw [hca, ImmersedPlanarCurve.arcLengthInv_curveLength]
      exact (unitrackIter γ₀ k).unitTangent_b
    rwa [htan] at h
  have hr_Icc : HasDerivWithinAt (unitrackRay γ₀) (planePt 1 0) (Icc c b) c := by
    have h := hasDerivWithinAt_unitrackRay_Icc γ₀ (k + 1) (left_mem_Icc.mpr hcb.le)
    have htan : (unitrackIter γ₀ (k + 1)).unitTangent
        ((unitrackIter γ₀ (k + 1)).toCurve.arcLengthInv (c - c)) = planePt 1 0 := by
      rw [sub_self, ImmersedPlanarCurve.arcLengthInv_zero]
      exact (unitrackIter γ₀ (k + 1)).unitTangent_a
    rwa [htan] at h
  have hmem_l : Icc a c ∈ 𝓝[≤] c :=
    mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hac, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩
  have hmem_r : Icc c b ∈ 𝓝[≥] c :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hcb, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  have hl : HasDerivWithinAt (unitrackRay γ₀) (planePt 1 0) (Iic c) c :=
    hl_Icc.mono_of_mem_nhdsWithin hmem_l
  have hr : HasDerivWithinAt (unitrackRay γ₀) (planePt 1 0) (Ici c) c :=
    hr_Icc.mono_of_mem_nhdsWithin hmem_r
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  exact hl.union hr

/-- On each segment `[S_n, S_{n+1}]`, `unitrackRay γ₀` has derivative within `[0, ∞)` equal to the
unit tangent vector of `γ_n` at the corresponding arc-length parameter. -/
theorem hasDerivWithinAt_unitrackRay_of_mem_Icc (γ₀ : HorizontalUnitrack) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) :
    HasDerivWithinAt (unitrackRay γ₀)
      ((unitrackIter γ₀ n).unitTangent
        ((unitrackIter γ₀ n).toCurve.arcLengthInv (s - unitrackCumLength γ₀ n)))
      (Set.Ici 0) s := by
  let S := unitrackCumLength γ₀ n
  let S1 := unitrackCumLength γ₀ (n + 1)
  rcases eq_or_lt_of_le hs.1 with h_left | h_gt_left
  · rw [← h_left]
    have htan : (unitrackIter γ₀ n).unitTangent
        ((unitrackIter γ₀ n).toCurve.arcLengthInv (S - S)) = planePt 1 0 := by
      rw [sub_self, ImmersedPlanarCurve.arcLengthInv_zero]
      exact (unitrackIter γ₀ n).unitTangent_a
    rw [htan]
    cases n with
    | zero =>
      rw [unitrackCumLength_zero]
      have hmem : Icc 0 (unitrackCumLength γ₀ 1) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (unitrackCumLength γ₀ 1), isOpen_Iio,
          unitrackCumLength_strictMono γ₀ zero_lt_one, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
      have hd0 := hasDerivWithinAt_unitrackRay_Icc γ₀ 0
        (left_mem_Icc.mpr (unitrackCumLength_strictMono γ₀ zero_lt_one).le)
      have htan0 : (unitrackIter γ₀ 0).unitTangent
          ((unitrackIter γ₀ 0).toCurve.arcLengthInv (0 - unitrackCumLength γ₀ 0)) =
          planePt 1 0 := by
        rw [unitrackCumLength_zero, sub_self, ImmersedPlanarCurve.arcLengthInv_zero]
        exact (unitrackIter γ₀ 0).unitTangent_a
      rw [unitrackCumLength_zero] at hd0 htan0
      rw [htan0] at hd0
      exact hd0.mono_of_mem_nhdsWithin hmem
    | succ k =>
      exact (hasDerivAt_unitrackRay_cumLength_succ γ₀ k).hasDerivWithinAt
  · rcases eq_or_lt_of_le hs.2 with h_right | h_lt_right
    · rw [h_right]
      have hca : S1 - S = (unitrackIter γ₀ n).toCurve.curveLength := by
        change unitrackCumLength γ₀ (n + 1) - unitrackCumLength γ₀ n = _
        rw [unitrackCumLength_succ, add_sub_cancel_left]
        rfl
      have htan : (unitrackIter γ₀ n).unitTangent
          ((unitrackIter γ₀ n).toCurve.arcLengthInv (S1 - S)) = planePt 1 0 := by
        rw [hca, ImmersedPlanarCurve.arcLengthInv_curveLength]
        exact (unitrackIter γ₀ n).unitTangent_b
      rw [htan]
      exact (hasDerivAt_unitrackRay_cumLength_succ γ₀ n).hasDerivWithinAt
    · have hd_Icc := hasDerivWithinAt_unitrackRay_Icc γ₀ n hs
      have hnhds : Icc S S1 ∈ 𝓝 s :=
        mem_of_superset (isOpen_Ioo.mem_nhds ⟨h_gt_left, h_lt_right⟩) Ioo_subset_Icc_self
      exact (hd_Icc.hasDerivAt hnhds).hasDerivWithinAt

/-- Formula for `derivWithin (unitrackRay γ₀) (Set.Ici 0) s` on the segment `[S_n, S_{n+1}]`. -/
theorem derivWithin_unitrackRay_of_mem_Icc (γ₀ : HorizontalUnitrack) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1))) :
    derivWithin (unitrackRay γ₀) (Set.Ici 0) s =
      (unitrackIter γ₀ n).unitTangent
        ((unitrackIter γ₀ n).toCurve.arcLengthInv (s - unitrackCumLength γ₀ n)) := by
  have hS0 : 0 ≤ unitrackCumLength γ₀ n := by
    have h1 := le_unitrackCumLength γ₀ n
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs0 : s ∈ Set.Ici (0 : ℝ) := hS0.trans hs.1
  exact (hasDerivWithinAt_unitrackRay_of_mem_Icc γ₀ n hs).derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) s hs0)

/-- `unitrackRay γ₀` is differentiable within `[0, ∞)` at every `s ≥ 0` with unit-norm
tangent vector. -/
theorem hasDerivWithinAt_unitrackRay (γ₀ : HorizontalUnitrack) {s : ℝ}
    (hs : s ∈ Set.Ici (0 : ℝ)) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ = 1 ∧ HasDerivWithinAt (unitrackRay γ₀) v (Set.Ici 0) s := by
  obtain ⟨n, hsn⟩ := exists_mem_Icc_unitrackCumLength γ₀ hs
  let γn := (unitrackIter γ₀ n).toCurve
  let u := s - unitrackCumLength γ₀ n
  refine ⟨(unitrackIter γ₀ n).unitTangent (γn.arcLengthInv u), ?_,
    hasDerivWithinAt_unitrackRay_of_mem_Icc γ₀ n hsn⟩
  exact γn.norm_unitTangent (γn.mapsTo_arcLengthInv (sub_mem_naturalParamDomain hsn))

/-- `unitrackRay γ₀` has unit speed (`‖Γ'(s)‖ = 1`) at every `s ∈ [0, ∞)`. -/
theorem norm_derivWithin_unitrackRay_eq_one (γ₀ : HorizontalUnitrack) {s : ℝ}
    (hs : s ∈ Set.Ici (0 : ℝ)) :
    ‖derivWithin (unitrackRay γ₀) (Set.Ici 0) s‖ = 1 := by
  obtain ⟨v, hv_norm, hv_deriv⟩ := hasDerivWithinAt_unitrackRay γ₀ hs
  rw [hv_deriv.derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)]
  exact hv_norm

/-- `unitrackRay γ₀` is immersed (`Γ'(s) ≠ 0`) at every `s ∈ [0, ∞)`. -/
theorem derivWithin_unitrackRay_ne_zero (γ₀ : HorizontalUnitrack) {s : ℝ}
    (hs : s ∈ Set.Ici (0 : ℝ)) :
    derivWithin (unitrackRay γ₀) (Set.Ici 0) s ≠ 0 := by
  intro h0
  have h1 := norm_derivWithin_unitrackRay_eq_one γ₀ hs
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Front-wheel correspondence on `unitrackRay γ₀`: the point `Γ(s) + Γ'(s)` at arc-length
parameter `s = S_n + s_n(t)` equals `Γ(S_{n+1} + s_{n+1}(t))` on the next segment `γ_{n+1}`. -/
theorem unitrackRay_front_eq (γ₀ : HorizontalUnitrack) {n : ℕ} {t : ℝ} (ht : t ∈ γ₀.domain) :
    let s := unitrackCumLength γ₀ n + (unitrackIter γ₀ n).toCurve.arcLength t;
    unitrackRay γ₀ s + derivWithin (unitrackRay γ₀) (Set.Ici 0) s =
      unitrackRay γ₀
        (unitrackCumLength γ₀ (n + 1) + (unitrackIter γ₀ (n + 1)).toCurve.arcLength t) := by
  intro s
  have htn : t ∈ (unitrackIter γ₀ n).domain := by simpa using ht
  have htn1 : t ∈ (unitrackIter γ₀ (n + 1)).domain := by simpa using ht
  have hu : (unitrackIter γ₀ n).toCurve.arcLength t ∈ Icc 0 (unitrackIter γ₀ n).curveLength := by
    change (unitrackIter γ₀ n).toCurve.arcLength t ∈ Icc 0 (unitrackIter γ₀ n).toCurve.curveLength
    rw [← (unitrackIter γ₀ n).toCurve.image_arcLength]
    exact mem_image_of_mem _ htn
  have hsn : s ∈ Icc (unitrackCumLength γ₀ n) (unitrackCumLength γ₀ (n + 1)) := by
    rw [unitrackCumLength_succ]
    exact ⟨by dsimp [s]; linarith [hu.1], by dsimp [s]; linarith [hu.2]⟩
  have hray_lhs : unitrackRay γ₀ s = (unitrackIter γ₀ n).toFun t + planePt n 0 := by
    rw [unitrackRay_eq_on_Icc γ₀ n hsn.1 hsn.2]
    dsimp [s]
    rw [add_sub_cancel_left, ImmersedPlanarCurve.naturalParam_def,
      (unitrackIter γ₀ n).toCurve.arcLengthInv_arcLength htn]
    rfl
  have hderiv_lhs : derivWithin (unitrackRay γ₀) (Set.Ici 0) s =
      (unitrackIter γ₀ n).unitTangent t := by
    rw [derivWithin_unitrackRay_of_mem_Icc γ₀ n hsn]
    dsimp [s]
    rw [add_sub_cancel_left, (unitrackIter γ₀ n).toCurve.arcLengthInv_arcLength htn]
  have hu1 : (unitrackIter γ₀ (n + 1)).toCurve.arcLength t ∈
      Icc 0 (unitrackIter γ₀ (n + 1)).curveLength := by
    change (unitrackIter γ₀ (n + 1)).toCurve.arcLength t ∈
      Icc 0 (unitrackIter γ₀ (n + 1)).toCurve.curveLength
    rw [← (unitrackIter γ₀ (n + 1)).toCurve.image_arcLength]
    exact mem_image_of_mem _ htn1
  have hsn1 : unitrackCumLength γ₀ (n + 1) + (unitrackIter γ₀ (n + 1)).toCurve.arcLength t ∈
      Icc (unitrackCumLength γ₀ (n + 1)) (unitrackCumLength γ₀ (n + 2)) := by
    rw [unitrackCumLength_succ γ₀ (n + 1)]
    exact ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
  have hray_rhs :
      unitrackRay γ₀
          (unitrackCumLength γ₀ (n + 1) + (unitrackIter γ₀ (n + 1)).toCurve.arcLength t) =
        (unitrackIter γ₀ (n + 1)).toFun t + planePt (n + 1 : ℕ) 0 := by
    rw [unitrackRay_eq_on_Icc γ₀ (n + 1) hsn1.1 hsn1.2, add_sub_cancel_left,
      ImmersedPlanarCurve.naturalParam_def,
      (unitrackIter γ₀ (n + 1)).toCurve.arcLengthInv_arcLength htn1]
    rfl
  rw [hray_lhs, hderiv_lhs, hray_rhs, unitrackIter_succ, unitrackMap_toFun]
  apply planePt_ext <;> simp
  ring

/-- Every point `Γ(s) + Γ'(s)` on the front-wheel track of `unitrackRay γ₀` lies on `unitrackRay γ₀`
starting from arc-length parameter `γ₀.curveLength` (the beginning of `γ_1`). -/
theorem unitrackRay_front_mem_range (γ₀ : HorizontalUnitrack) {s : ℝ}
    (hs : s ∈ Set.Ici (0 : ℝ)) :
    unitrackRay γ₀ s + derivWithin (unitrackRay γ₀) (Set.Ici 0) s ∈
      unitrackRay γ₀ '' Set.Ici γ₀.curveLength := by
  obtain ⟨n, hsn⟩ := exists_mem_Icc_unitrackCumLength γ₀ hs
  let γn := (unitrackIter γ₀ n).toCurve
  have hu : s - unitrackCumLength γ₀ n ∈ γn.naturalParamDomain :=
    sub_mem_naturalParamDomain hsn
  let t := γn.arcLengthInv (s - unitrackCumLength γ₀ n)
  have htn : t ∈ (unitrackIter γ₀ n).domain := γn.mapsTo_arcLengthInv hu
  have ht0 : t ∈ γ₀.domain := by simpa using htn
  have hs_eq : s = unitrackCumLength γ₀ n + γn.arcLength t := by
    have hinv : γn.arcLength t = s - unitrackCumLength γ₀ n := γn.arcLength_arcLengthInv hu
    linarith
  have hfront := unitrackRay_front_eq γ₀ ht0 (n := n)
  dsimp only at hfront
  rw [← hs_eq] at hfront
  refine ⟨unitrackCumLength γ₀ (n + 1) + (unitrackIter γ₀ (n + 1)).toCurve.arcLength t, ?_,
    hfront.symm⟩
  have htn1 : t ∈ (unitrackIter γ₀ (n + 1)).domain := by simpa using ht0
  have hu1_nonneg : 0 ≤ (unitrackIter γ₀ (n + 1)).toCurve.arcLength t := by
    have hu1 : (unitrackIter γ₀ (n + 1)).toCurve.arcLength t ∈
        Icc 0 (unitrackIter γ₀ (n + 1)).toCurve.curveLength := by
      rw [← (unitrackIter γ₀ (n + 1)).toCurve.image_arcLength]
      exact mem_image_of_mem _ htn1
    exact hu1.1
  have hL1 : γ₀.curveLength ≤ unitrackCumLength γ₀ (n + 1) := by
    have h1 : γ₀.curveLength = unitrackCumLength γ₀ 1 := by
      simp [unitrackCumLength_succ]
    rw [h1]
    exact (unitrackCumLength_strictMono γ₀).monotone (Nat.succ_pos n)
  change γ₀.curveLength ≤
    unitrackCumLength γ₀ (n + 1) + (unitrackIter γ₀ (n + 1)).toCurve.arcLength t
  linarith

/-- The front-wheel track of `unitrackRay γ₀` on `[0, ∞)` equals the image of `unitrackRay γ₀`
on `[γ₀.curveLength, ∞)` (starting at the beginning of `γ_1`). -/
theorem unitrackRay_front_image_eq (γ₀ : HorizontalUnitrack) :
    (fun s ↦ unitrackRay γ₀ s + derivWithin (unitrackRay γ₀) (Set.Ici 0) s) '' Set.Ici 0 =
      unitrackRay γ₀ '' Set.Ici γ₀.curveLength := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact unitrackRay_front_mem_range γ₀ hs
  · rintro _ ⟨s', hs', rfl⟩
    have hs'_nonneg : s' ∈ Set.Ici (0 : ℝ) :=
      (unitrackIter γ₀ 0).toCurve.curveLength_pos.le.trans hs'
    obtain ⟨m, hsm⟩ := exists_mem_Icc_unitrackCumLength γ₀ hs'_nonneg
    have hk :
        ∃ k : ℕ, s' ∈ Icc (unitrackCumLength γ₀ (k + 1)) (unitrackCumLength γ₀ (k + 2)) := by
      cases m with
      | zero =>
        have h1 : unitrackCumLength γ₀ 1 = γ₀.curveLength := by
          simp [unitrackCumLength_succ]
        have hs1 : s' = unitrackCumLength γ₀ 1 := by
          change γ₀.curveLength ≤ s' at hs'
          linarith [hsm.2, h1]
        rw [hs1]
        exact ⟨0, left_mem_Icc.mpr (unitrackCumLength_strictMono γ₀ (Nat.lt_succ_self 1)).le⟩
      | succ k =>
        exact ⟨k, hsm⟩
    obtain ⟨k, hsk⟩ := hk
    let γk1 := (unitrackIter γ₀ (k + 1)).toCurve
    have hu' : s' - unitrackCumLength γ₀ (k + 1) ∈ γk1.naturalParamDomain :=
      sub_mem_naturalParamDomain hsk
    let t := γk1.arcLengthInv (s' - unitrackCumLength γ₀ (k + 1))
    have htk1 : t ∈ (unitrackIter γ₀ (k + 1)).domain := γk1.mapsTo_arcLengthInv hu'
    have ht0 : t ∈ γ₀.domain := by simpa using htk1
    have hs'_eq : s' = unitrackCumLength γ₀ (k + 1) + γk1.arcLength t := by
      have hinv : γk1.arcLength t = s' - unitrackCumLength γ₀ (k + 1) :=
        γk1.arcLength_arcLengthInv hu'
      linarith
    have hfront := unitrackRay_front_eq γ₀ ht0 (n := k)
    dsimp only at hfront
    rw [← hs'_eq] at hfront
    let s := unitrackCumLength γ₀ k + (unitrackIter γ₀ k).toCurve.arcLength t
    have hS0 : 0 ≤ unitrackCumLength γ₀ k := by
      have h1 := le_unitrackCumLength γ₀ k
      have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hu0 : 0 ≤ (unitrackIter γ₀ k).toCurve.arcLength t := by
      have htk : t ∈ (unitrackIter γ₀ k).domain := by simpa using ht0
      have hu : (unitrackIter γ₀ k).toCurve.arcLength t ∈
          Icc 0 (unitrackIter γ₀ k).toCurve.curveLength := by
        rw [← (unitrackIter γ₀ k).toCurve.image_arcLength]
        exact mem_image_of_mem _ htk
      exact hu.1
    exact ⟨s, add_nonneg hS0 hu0, hfront⟩

/-- **Conjecture 4.4 (Conjecture G)**: For every non-trivial horizontal unitrack `γ₀`,
the vertical amplitudes `V(φ^n(γ₀))` are unbounded. -/
def ConjectureVertAmplUnbounded : Prop :=
  ∀ γ₀ : HorizontalUnitrack, ¬ γ₀.IsTrivial →
    ¬ BddAbove (Set.range fun n ↦ verticalAmplitude (unitrackIter γ₀ n).toCurve.1)

/-- **Conjecture 4.5 (Conjecture E)**: For every non-trivial horizontal unitrack `γ₀`, some
iterate `φ^n(γ₀)`
has self-intersections. -/
def ConjectureIterateSelfIntersects : Prop :=
  ∀ γ₀ : HorizontalUnitrack, ¬ γ₀.IsTrivial →
    ∃ n : ℕ, ¬ Set.InjOn (unitrackIter γ₀ n).toFun γ₀.domain

/-- **Conjecture 4.6 (Conjecture E')**: For every non-trivial horizontal unitrack `γ₀`, the
glued unitrack ray on
`[0, ∞)` has self-intersections. -/
def ConjectureUnitrackSelfIntersects : Prop :=
  ∀ γ₀ : HorizontalUnitrack, ¬ γ₀.IsTrivial →
    ¬ Set.InjOn (unitrackRay γ₀) (Ici 0)

/-- Self-intersection of an individual segment `γ_n` implies self-intersection of the glued
unitrack ray. -/
theorem conjectureUnitrackSelfIntersects_of_iterate :
    ConjectureIterateSelfIntersects → ConjectureUnitrackSelfIntersects := by
  intro hE γ₀ hnt hinj
  obtain ⟨n, hn⟩ := hE γ₀ hnt
  apply hn
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' : t₁ ∈ (unitrackIter γ₀ n).domain := by simpa using ht₁
  have ht₂' : t₂ ∈ (unitrackIter γ₀ n).domain := by simpa using ht₂
  let u₁ := (unitrackIter γ₀ n).toCurve.arcLength t₁
  let u₂ := (unitrackIter γ₀ n).toCurve.arcLength t₂
  let L := (unitrackIter γ₀ n).curveLength
  have hu₁ : u₁ ∈ Icc 0 L := by
    change (unitrackIter γ₀ n).toCurve.arcLength t₁ ∈ Icc 0 (unitrackIter γ₀ n).toCurve.curveLength
    rw [← (unitrackIter γ₀ n).toCurve.image_arcLength]
    exact mem_image_of_mem _ ht₁'
  have hu₂ : u₂ ∈ Icc 0 L := by
    change (unitrackIter γ₀ n).toCurve.arcLength t₂ ∈ Icc 0 (unitrackIter γ₀ n).toCurve.curveLength
    rw [← (unitrackIter γ₀ n).toCurve.image_arcLength]
    exact mem_image_of_mem _ ht₂'
  let s₁ := unitrackCumLength γ₀ n + u₁
  let s₂ := unitrackCumLength γ₀ n + u₂
  have hS_nonneg : 0 ≤ unitrackCumLength γ₀ n := by
    have := le_unitrackCumLength γ₀ n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs₁_mem : s₁ ∈ Ici (0 : ℝ) := add_nonneg hS_nonneg hu₁.1
  have hs₂_mem : s₂ ∈ Ici (0 : ℝ) := add_nonneg hS_nonneg hu₂.1
  have hr₁ : unitrackRay γ₀ s₁ = (unitrackIter γ₀ n).toFun t₁ + planePt n 0 := by
    rw [unitrackRay_eq_on_Icc γ₀ n (by linarith [hu₁.1])
      (by rw [unitrackCumLength_succ]; linarith [hu₁.2])]
    rw [add_sub_cancel_left, ImmersedPlanarCurve.naturalParam_def,
      (unitrackIter γ₀ n).toCurve.arcLengthInv_arcLength ht₁']
    rfl
  have hr₂ : unitrackRay γ₀ s₂ = (unitrackIter γ₀ n).toFun t₂ + planePt n 0 := by
    rw [unitrackRay_eq_on_Icc γ₀ n (by linarith [hu₂.1])
      (by rw [unitrackCumLength_succ]; linarith [hu₂.2])]
    rw [add_sub_cancel_left, ImmersedPlanarCurve.naturalParam_def,
      (unitrackIter γ₀ n).toCurve.arcLengthInv_arcLength ht₂']
    rfl
  have hseq : unitrackRay γ₀ s₁ = unitrackRay γ₀ s₂ := by
    rw [hr₁, hr₂, heq]
  have hs_eq : s₁ = s₂ := hinj hs₁_mem hs₂_mem hseq
  have hu_eq : u₁ = u₂ := by linarith
  exact (unitrackIter γ₀ n).toCurve.strictMonoOn_arcLength.injOn ht₁' ht₂' hu_eq

end Papers.arxiv_2510_10388
