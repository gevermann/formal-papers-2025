module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.BifurcationOperator

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Operator-Norm Continuity and Perturbative Invertibility of Bordered Operators

This module establishes operator-norm continuity of the multiplication, linearized Babenko, and
bordered Lyapunov--Schmidt operators, and applies Neumann perturbation stability (`Units.isOpen` /
`ContinuousLinearMap.isOpen_setOfPred_isInvertible` and `NormedRing.inverse_continuousAt`) to
obtain local invertibility and continuous inverses of `bifurcationOp0 c (η c)` and
`bifurcationOp c (η c) σ` near `(c₀, 0)` for Section 4 of `arXiv:2503.15713v1`.

## Main declarations

* `Papers.arxiv_2503_15713.continuous_mulOp0`, `Papers.arxiv_2503_15713.continuous_mulOp1`,
  `Papers.arxiv_2503_15713.continuous_mOp`, `Papers.arxiv_2503_15713.continuous_mAdjOp`,
  `Papers.arxiv_2503_15713.continuous_lOp`: operator-norm continuity of the linearized
  Sobolev operators.
* `Papers.arxiv_2503_15713.continuous_bifurcationOp0`,
  `Papers.arxiv_2503_15713.continuous_bifurcationPerturb`,
  `Papers.arxiv_2503_15713.continuous_bifurcationOp`,
  `Papers.arxiv_2503_15713.continuous_bifurcationRhs`: joint continuity of the bordered
  Lyapunov--Schmidt system.
* `Papers.arxiv_2503_15713.isOpen_isInvertible_clm`,
  `Papers.arxiv_2503_15713.continuousAt_inverse_of_isInvertible`,
  `Papers.arxiv_2503_15713.eventually_isInvertible_bifurcationOp0`,
  `Papers.arxiv_2503_15713.eventually_isInvertible_bifurcationOp`,
  `Papers.arxiv_2503_15713.eventually_isInvertible_bifurcationOp_at`: openness of invertible
  maps, continuity of `ContinuousLinearMap.inverse`, and local invertibility near `(c₀, 0)`.

## Source correspondence

* `main.tex` (`\label{sec-4}`, lines 625–713):
  * Theorem 2: perturbative invertibility of the Lyapunov--Schmidt
    operator along the Stokes wave branch $c \mapsto \eta(c)$ near $(c_0, 0)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

private lemma opNorm_mulOp0_le (f : Hper 2) : ‖mulOp0 f‖ ≤ agmonConstTwoPi * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)) _

/-- `mulOp0` is continuous as a map `Hper 2 → Hper 0 →L[ℝ] Hper 0`. -/
theorem continuous_mulOp0 : Continuous (mulOp0 : Hper 2 → Hper 0 →L[ℝ] Hper 0) := by
  let L : Hper 2 →L[ℝ] Hper 0 →L[ℝ] Hper 0 :=
    LinearMap.mkContinuous
      { toFun := mulOp0
        map_add' := fun f₁ f₂ ↦ ContinuousLinearMap.ext fun u ↦ mulOp0_add_left f₁ f₂ u
        map_smul' := fun r f ↦ ContinuousLinearMap.ext fun u ↦ mulOp0_smul_left r f u }
      agmonConstTwoPi opNorm_mulOp0_le
  exact L.continuous

private lemma mulOp1_add_left (f₁ f₂ : Hper 3) (u : Hper 1) :
    mulOp1 (f₁ + f₂) u = mulOp1 f₁ u + mulOp1 f₂ u := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  simp only [toLower_mulOp1, map_add, mulOp0_add_left]

private lemma mulOp1_smul_left (r : ℝ) (f : Hper 3) (u : Hper 1) :
    mulOp1 (r • f) u = r • mulOp1 f u := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  simp only [toLower_mulOp1, map_smul, mulOp0_smul_left]

private lemma norm_hper1_sq_split (u : Hper 1) :
    ‖u‖ ^ 2 = ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ ^ 2 + ‖derivOp 0 u‖ ^ 2 := by
  rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
    PeriodicSobolev.norm_sq_eq_tsum, ← mul_add, ← Summable.tsum_add]
  · congr 1
    refine tsum_congr fun k ↦ ?_
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp, torusSinCoeff_derivOp,
      periodicFreqSq_two_pi, pow_one, pow_zero, one_mul]
    ring
  · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1
      (PeriodicSobolev.toLower (Nat.zero_le 1) u).mem).congr fun k ↦ by simp [pow_zero]
  · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1 (derivOp 0 u).mem).congr fun k ↦ by
      simp [pow_zero]

private lemma norm_derivOp0_le (u : Hper 1) : ‖derivOp 0 u‖ ≤ ‖u‖ := by
  have hsq : ‖derivOp 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_hper1_sq_split u]
    linarith [sq_nonneg ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖]
  nlinarith [norm_nonneg (derivOp 0 u), norm_nonneg u]

/-- `mulOp1` is continuous as a map `Hper 3 → Hper 1 →L[ℝ] Hper 1` via direct `H¹` norm bounds.
-/
theorem continuous_mulOp1 : Continuous (mulOp1 : Hper 3 → Hper 1 →L[ℝ] Hper 1) := by
  let C : ℝ := agmonConstTwoPi * (‖derivOp 2‖ + 2)
  have hC0 : 0 ≤ C :=
    mul_nonneg agmonConstTwoPi_pos.le (add_nonneg (norm_nonneg _) zero_le_two)
  let L : Hper 3 →L[ℝ] Hper 1 →L[ℝ] Hper 1 :=
    LinearMap.mkContinuous
      { toFun := mulOp1
        map_add' := fun f₁ f₂ ↦ ContinuousLinearMap.ext fun u ↦ mulOp1_add_left f₁ f₂ u
        map_smul' := fun r f ↦ ContinuousLinearMap.ext fun u ↦ mulOp1_smul_left r f u }
      C fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg f)) fun u ↦ by
        have hlow_f : ‖PeriodicSobolev.toLower (Nat.le_succ 2) f‖ ≤ ‖f‖ :=
          PeriodicSobolev.norm_toLower_le _ f
        have hlow_u : ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ ≤ ‖u‖ :=
          PeriodicSobolev.norm_toLower_le _ u
        have hA : ‖PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 f u)‖ ≤
            agmonConstTwoPi * ‖f‖ * ‖u‖ := by
          rw [toLower_mulOp1]
          calc
            ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)
                (PeriodicSobolev.toLower (Nat.zero_le 1) u)‖
                ≤ ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ *
                    ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ (agmonConstTwoPi * ‖f‖) * ‖u‖ :=
                  mul_le_mul ((opNorm_mulOp0_le _).trans (mul_le_mul_of_nonneg_left hlow_f
                    agmonConstTwoPi_pos.le)) hlow_u (norm_nonneg _)
                    (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _))
            _ = agmonConstTwoPi * ‖f‖ * ‖u‖ := by ring
        have hB : ‖derivOp 0 (mulOp1 f u)‖ ≤
            agmonConstTwoPi * (‖derivOp 2‖ + 1) * ‖f‖ * ‖u‖ := by
          rw [derivOp_mulOp1]
          have h1 : ‖mulOp0 (derivOp 2 f) (PeriodicSobolev.toLower (Nat.zero_le 1) u)‖ ≤
              agmonConstTwoPi * ‖derivOp 2‖ * ‖f‖ * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (by
              have hnn : 0 ≤ agmonConstTwoPi * (‖derivOp 2‖ * ‖f‖) :=
                mul_nonneg agmonConstTwoPi_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              calc
                ‖mulOp0 (derivOp 2 f)‖ * ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖
                    ≤ (agmonConstTwoPi * (‖derivOp 2‖ * ‖f‖)) * ‖u‖ :=
                      mul_le_mul ((opNorm_mulOp0_le _).trans (mul_le_mul_of_nonneg_left
                        ((derivOp 2).le_opNorm f) agmonConstTwoPi_pos.le)) hlow_u (norm_nonneg _)
                        hnn
                _ = agmonConstTwoPi * ‖derivOp 2‖ * ‖f‖ * ‖u‖ := by ring)
          have h2 : ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f) (derivOp 0 u)‖ ≤
              agmonConstTwoPi * ‖f‖ * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (by
              have hnn : 0 ≤ agmonConstTwoPi * ‖f‖ :=
                mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)
              calc
                ‖mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) f)‖ * ‖derivOp 0 u‖
                    ≤ (agmonConstTwoPi * ‖f‖) * ‖u‖ :=
                      mul_le_mul ((opNorm_mulOp0_le _).trans (mul_le_mul_of_nonneg_left hlow_f
                        agmonConstTwoPi_pos.le)) (norm_derivOp0_le u) (norm_nonneg _) hnn
                _ = agmonConstTwoPi * ‖f‖ * ‖u‖ := by ring)
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        have hsq : ‖mulOp1 f u‖ ^ 2 ≤ (C * ‖f‖ * ‖u‖) ^ 2 := by
          rw [norm_hper1_sq_split (mulOp1 f u)]
          have hA2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
          have hB2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
          have hAB : agmonConstTwoPi * ‖f‖ * ‖u‖ +
              agmonConstTwoPi * (‖derivOp 2‖ + 1) * ‖f‖ * ‖u‖ = C * ‖f‖ * ‖u‖ := by
            dsimp only [C]; ring
          have h0a : 0 ≤ agmonConstTwoPi * ‖f‖ * ‖u‖ :=
            mul_nonneg (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) (norm_nonneg _)
          have h0b : 0 ≤ agmonConstTwoPi * (‖derivOp 2‖ + 1) * ‖f‖ * ‖u‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg agmonConstTwoPi_pos.le
              (add_nonneg (norm_nonneg _) zero_le_one)) (norm_nonneg _)) (norm_nonneg _)
          calc
            ‖PeriodicSobolev.toLower (Nat.zero_le 1) (mulOp1 f u)‖ ^ 2 +
                ‖derivOp 0 (mulOp1 f u)‖ ^ 2
                ≤ (agmonConstTwoPi * ‖f‖ * ‖u‖) ^ 2 +
                    (agmonConstTwoPi * (‖derivOp 2‖ + 1) * ‖f‖ * ‖u‖) ^ 2 :=
                  add_le_add hA2 hB2
            _ ≤ (agmonConstTwoPi * ‖f‖ * ‖u‖ +
                    agmonConstTwoPi * (‖derivOp 2‖ + 1) * ‖f‖ * ‖u‖) ^ 2 := by nlinarith
            _ = (C * ‖f‖ * ‖u‖) ^ 2 := by rw [hAB]
        change ‖mulOp1 f u‖ ≤ C * ‖f‖ * ‖u‖
        nlinarith [norm_nonneg (mulOp1 f u), mul_nonneg (mul_nonneg hC0 (norm_nonneg f))
          (norm_nonneg u)]
  exact L.continuous

/-- Operator-norm continuity of `mOp : Hper 3 → Hper 0 →L[ℝ] Hper 0`. -/
theorem continuous_mOp : Continuous (mOp : Hper 3 → Hper 0 →L[ℝ] Hper 0) := by
  have heq : (mOp : Hper 3 → Hper 0 →L[ℝ] Hper 0) =
      fun η ↦ mulOp0 (constOne 2 + kOp 2 η) + (mulOp0 (derivOp 2 η)).comp (hilbertOp 0) :=
    funext fun η ↦ ContinuousLinearMap.ext fun v ↦ mOp_apply η v
  rw [heq]
  exact (continuous_mulOp0.comp (continuous_const.add (kOp 2).continuous)).add
    ((continuous_mulOp0.comp (derivOp 2).continuous).clm_comp continuous_const)

/-- Operator-norm continuity of `mAdjOp : Hper 3 → Hper 0 →L[ℝ] Hper 0`. -/
theorem continuous_mAdjOp : Continuous (mAdjOp : Hper 3 → Hper 0 →L[ℝ] Hper 0) := by
  have heq : (mAdjOp : Hper 3 → Hper 0 →L[ℝ] Hper 0) =
      fun η ↦ mulOp0 (constOne 2 + kOp 2 η) - (hilbertOp 0).comp (mulOp0 (derivOp 2 η)) :=
    funext fun η ↦ ContinuousLinearMap.ext fun v ↦ mAdjOp_apply η v
  rw [heq]
  exact (continuous_mulOp0.comp (continuous_const.add (kOp 2).continuous)).sub
    (continuous_const.clm_comp (continuous_mulOp0.comp (derivOp 2).continuous))

/-- Joint operator-norm continuity of `lOp : ℝ × Hper 3 → Hper 1 →L[ℝ] Hper 0`. -/
theorem continuous_lOp : Continuous (fun p : ℝ × Hper 3 ↦ lOp p.1 p.2) := by
  have heq : (fun p : ℝ × Hper 3 ↦ lOp p.1 p.2) = fun p ↦
      (p.1 ^ 2) • kOp 0 -
        (mulOp0 (constOne 2 + kOp 2 p.2)).comp (PeriodicSobolev.toLower (Nat.zero_le 1)) -
        (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) p.2)).comp (kOp 0) -
        (kOp 0).comp (mulOp1 p.2) :=
    funext fun p ↦ ContinuousLinearMap.ext fun v ↦ lOp_apply p.1 p.2 v
  rw [heq]
  have h1 : Continuous fun p : ℝ × Hper 3 ↦ (p.1 ^ 2) • kOp 0 :=
    (continuous_fst.pow 2).smul continuous_const
  have h2 : Continuous fun p : ℝ × Hper 3 ↦
      (mulOp0 (constOne 2 + kOp 2 p.2)).comp (PeriodicSobolev.toLower (Nat.zero_le 1)) :=
    (continuous_mulOp0.comp (continuous_const.add ((kOp 2).continuous.comp continuous_snd)))
      |>.clm_comp continuous_const
  have h3 : Continuous fun p : ℝ × Hper 3 ↦
      (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) p.2)).comp (kOp 0) :=
    (continuous_mulOp0.comp
      ((PeriodicSobolev.toLower (Nat.le_succ 2)).continuous.comp continuous_snd)).clm_comp
      continuous_const
  have h4 : Continuous fun p : ℝ × Hper 3 ↦ (kOp 0).comp (mulOp1 p.2) :=
    continuous_const.clm_comp (continuous_mulOp1.comp continuous_snd)
  exact ((h1.sub h2).sub h3).sub h4

private lemma continuous_inner0CLM : Continuous inner0CLM := by
  let L : Hper 0 →L[ℝ] Hper 0 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := inner0CLM
        map_add' := fun f₁ f₂ ↦ ContinuousLinearMap.ext fun g ↦ by
          simp only [inner0CLM_apply, add_apply, inner0_add_left]
        map_smul' := fun r f ↦ ContinuousLinearMap.ext fun g ↦ by
          simp only [inner0CLM_apply, smul_apply, RingHom.id_apply, smul_eq_mul,
            inner0_smul_left] }
      (2 * Real.pi)⁻¹ fun f ↦
        ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (inv_pos.2 Real.two_pi_pos).le (norm_nonneg f)) fun g ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, inner0CLM_apply, Real.norm_eq_abs]
          rw [inner0_def, abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos), mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm f g)
            (inv_pos.2 Real.two_pi_pos).le
  exact L.continuous

private lemma continuous_clm_prod {X D E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → D →L[ℝ] E} {g : X → D →L[ℝ] F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).prod (g x)) := by
  let P : ((D →L[ℝ] E) × (D →L[ℝ] F)) →L[ℝ] (D →L[ℝ] E × F) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ p.1.prod p.2
        map_add' := fun p q ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun r p ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      1 fun p ↦ ContinuousLinearMap.opNorm_le_bound _ (by simpa only [one_mul] using norm_nonneg p)
        fun x ↦ by
          change ‖(p.1 x, p.2 x)‖ ≤ 1 * ‖p‖ * ‖x‖
          rw [one_mul, Prod.norm_def]
          exact max_le ((p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right
            (le_max_left ‖p.1‖ ‖p.2‖) (norm_nonneg x)))
            ((p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right
              (le_max_right ‖p.1‖ ‖p.2‖) (norm_nonneg x)))
  exact P.continuous.comp (hf.prodMk hg)

private lemma continuous_clm_sub {X D E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → D →L[ℝ] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x - g x) :=
  hf.sub hg

private lemma continuous_clm_smulRight {X D E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → D →L[ℝ] ℝ} {v : X → E}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous (fun x ↦ (f x).smulRight (v x)) :=
  (ContinuousLinearMap.smulRightL ℝ D E).continuous₂.comp (hf.prodMk hv)

/-- Joint operator-norm continuity of `bifurcationOp0 : ℝ × Hper 3 → BifurcationDom →L[ℝ]
BifurcationCod`. -/
theorem continuous_bifurcationOp0 :
    Continuous (fun p : ℝ × Hper 3 ↦ bifurcationOp0 p.1 p.2) := by
  have heq : (fun p : ℝ × Hper 3 ↦ bifurcationOp0 p.1 p.2) = fun p ↦
      ((oddProj 0).comp ((lOp p.1 p.2).comp domVOdd + domBeta.smulRight
          (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 p.2)))
        |>.prod ((inner0CLM (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 p.2))).comp
          ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd))).prod
      (((evenProj 0).comp ((lOp p.1 p.2).comp domVEven -
          (mAdjOp p.2).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domWEven) +
          (2 * p.1) • ((hilbertOp 0).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd))))
        |>.prod ((evenProj 0).comp ((kOp 0).comp domWEven +
          ((inner0CLM (constOne 0 + (2 : ℝ) •
            PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 p.2))).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)).smulRight
            (constOne 0)))) :=
    funext fun p ↦ bifurcationOp0_def p.1 p.2
  rw [heq]
  have hdη : Continuous fun p : ℝ × Hper 3 ↦
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 p.2) :=
    ((PeriodicSobolev.toLower (Nat.zero_le 2)).comp (derivOp 2)).continuous.comp continuous_snd
  have hkη : Continuous fun p : ℝ × Hper 3 ↦
      constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 p.2) :=
    continuous_const.add
      ((((PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)).continuous.comp
        continuous_snd).const_smul (2 : ℝ))
  have hc11 : Continuous fun p : ℝ × Hper 3 ↦
      (oddProj 0).comp ((lOp p.1 p.2).comp domVOdd + domBeta.smulRight
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 p.2))) :=
    continuous_const.clm_comp
      ((continuous_lOp.clm_comp continuous_const).add
        (continuous_clm_smulRight continuous_const hdη))
  have hc12 : Continuous fun p : ℝ × Hper 3 ↦
      (inner0CLM (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 p.2))).comp
        ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd) :=
    (continuous_inner0CLM.comp hdη).clm_comp continuous_const
  have hc21 : Continuous fun p : ℝ × Hper 3 ↦
      (evenProj 0).comp
        ((lOp p.1 p.2).comp domVEven -
          (mAdjOp p.2).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domWEven) +
          (2 * p.1) • ((hilbertOp 0).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd))) :=
    continuous_const.clm_comp
      ((continuous_clm_sub (continuous_lOp.clm_comp continuous_const)
        ((continuous_mAdjOp.comp continuous_snd).clm_comp continuous_const)).add
        ((continuous_const.mul continuous_fst).smul continuous_const))
  have hc22 : Continuous fun p : ℝ × Hper 3 ↦
      (evenProj 0).comp
        ((kOp 0).comp domWEven +
          ((inner0CLM (constOne 0 + (2 : ℝ) •
            PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 p.2))).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)).smulRight (constOne 0)) :=
    continuous_const.clm_comp
      (continuous_const.add
        (continuous_clm_smulRight ((continuous_inner0CLM.comp hkη).clm_comp continuous_const)
          continuous_const))
  exact continuous_clm_prod (continuous_clm_prod hc11 hc12) (continuous_clm_prod hc21 hc22)

/-- Joint operator-norm continuity of `bifurcationPerturb : ℝ × Hper 3 → BifurcationDom →L[ℝ]
BifurcationCod`. -/
theorem continuous_bifurcationPerturb :
    Continuous (fun p : ℝ × Hper 3 ↦ bifurcationPerturb p.1 p.2) := by
  have heq : (fun p : ℝ × Hper 3 ↦ bifurcationPerturb p.1 p.2) = fun p ↦
      (((oddProj 0).comp ((mAdjOp p.2).comp
          ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp ((kInv0 0).comp
            ((mOp p.2).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))) -
          (2 * p.1) • ((hilbertOp 0).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven))))
        |>.prod (0 : BifurcationDom →L[ℝ] ℝ)).prod
      ((0 : BifurcationDom →L[ℝ] evenSubmodule 0).prod
        ((evenProj 0).comp ((mOp p.2).comp
          ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)))) :=
    funext fun p ↦ bifurcationPerturb_def p.1 p.2
  rw [heq]
  have hp11 : Continuous fun p : ℝ × Hper 3 ↦
      (oddProj 0).comp
        ((mAdjOp p.2).comp
          ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp
            ((kInv0 0).comp
              ((mOp p.2).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))) -
          (2 * p.1) • ((hilbertOp 0).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven))) :=
    continuous_const.clm_comp
      (continuous_clm_sub
        ((continuous_mAdjOp.comp continuous_snd).clm_comp
          (continuous_const.clm_comp (continuous_const.clm_comp
            ((continuous_mOp.comp continuous_snd).clm_comp continuous_const))))
        ((continuous_const.mul continuous_fst).smul continuous_const))
  have hp22 : Continuous fun p : ℝ × Hper 3 ↦
      (evenProj 0).comp
        ((mOp p.2).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)) :=
    continuous_const.clm_comp ((continuous_mOp.comp continuous_snd).clm_comp continuous_const)
  exact continuous_clm_prod (continuous_clm_prod hp11 continuous_const)
    (continuous_clm_prod continuous_const hp22)

/-- Joint operator-norm continuity of `bifurcationOp` in `((c, η), σ)`. -/
theorem continuous_bifurcationOp :
    Continuous (fun p : (ℝ × Hper 3) × ℝ ↦ bifurcationOp p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × Hper 3) × ℝ ↦ bifurcationOp p.1.1 p.1.2 p.2) =
      fun p ↦ bifurcationOp0 p.1.1 p.1.2 - p.2 • bifurcationPerturb p.1.1 p.1.2 :=
    funext fun p ↦ bifurcationOp_def p.1.1 p.1.2 p.2
  rw [heq]
  exact (continuous_bifurcationOp0.comp continuous_fst).sub
    (continuous_snd.smul (continuous_bifurcationPerturb.comp continuous_fst))

/-- Continuity of `bifurcationRhs : Hper 3 → BifurcationCod`. -/
theorem continuous_bifurcationRhs : Continuous bifurcationRhs := by
  have heq : bifurcationRhs = fun η : Hper 3 ↦
      ((0, inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))), (0, 0)) :=
    funext bifurcationRhs_def
  rw [heq]
  have hd : Continuous fun η : Hper 3 ↦
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) :=
    ((PeriodicSobolev.toLower (Nat.zero_le 2)).comp (derivOp 2)).continuous
  have hi : Continuous fun η : Hper 3 ↦
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) :=
    continuous_const.mul (hd.inner hd)
  exact (continuous_const.prodMk hi).prodMk continuous_const

/-- The set of invertible continuous linear maps between Banach spaces is open in operator norm.
-/
theorem isOpen_isInvertible_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsOpen {f : E →L[ℝ] F | f.IsInvertible} :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible

/-- `ContinuousLinearMap.inverse` is continuous at every invertible continuous linear map between
Banach spaces. -/
theorem continuousAt_inverse_of_isInvertible {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E →L[ℝ] F} (hf : f.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse f := by
  rcases hf with ⟨e, rfl⟩
  have heq : (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) =
      fun g ↦ Ring.inverse ((e.symm : F →L[ℝ] E).comp g) ∘L (e.symm : F →L[ℝ] E) := by
    funext g
    exact ContinuousLinearMap.inverse_eq_ringInverse e g
  rw [heq]
  have hcomp : Continuous (fun g : E →L[ℝ] F ↦ (e.symm : F →L[ℝ] E).comp g) :=
    continuous_const.clm_comp continuous_id
  have hval : (e.symm : F →L[ℝ] E).comp (e : E →L[ℝ] F) = ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by
    ext x; simp
  have hring : ContinuousAt (fun g : E →L[ℝ] F ↦ Ring.inverse ((e.symm : F →L[ℝ] E).comp g))
      (e : E →L[ℝ] F) :=
    (NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)).comp_of_eq hcomp.continuousAt hval
  exact hring.clm_comp continuousAt_const

/-- Local invertibility and inverse continuity of `c ↦ bifurcationOp0 c (η c)` at `c₀`. -/
theorem eventually_isInvertible_bifurcationOp0 {η : ℝ → Hper 3} {c₀ : ℝ}
    (hη : ContinuousAt η c₀) (hinv : (bifurcationOp0 c₀ (η c₀)).IsInvertible) :
    (∀ᶠ c in 𝓝 c₀, (bifurcationOp0 c (η c)).IsInvertible) ∧
      ContinuousAt (fun c ↦ (bifurcationOp0 c (η c)).inverse) c₀ := by
  have h0 : ContinuousAt (fun p : ℝ × Hper 3 ↦ bifurcationOp0 p.1 p.2) (c₀, η c₀) :=
    continuous_bifurcationOp0.continuousAt
  have hF : ContinuousAt (fun c ↦ bifurcationOp0 c (η c)) c₀ :=
    h0.comp (f := fun c ↦ (c, η c)) (continuousAt_id.prodMk hη)
  exact ⟨hF.eventually (isOpen_isInvertible_clm.mem_nhds hinv),
    (continuousAt_inverse_of_isInvertible hinv).comp (f := fun c ↦ bifurcationOp0 c (η c)) hF⟩

private lemma continuousAt_bifOp_eval {η : ℝ → Hper 3} {p : ℝ × ℝ} (hηp : ContinuousAt η p.1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ bifurcationOp q.1 (η q.1) q.2) p := by
  have h0 : ContinuousAt (fun q : (ℝ × Hper 3) × ℝ ↦ bifurcationOp q.1.1 q.1.2 q.2)
      ((p.1, η p.1), p.2) :=
    continuous_bifurcationOp.continuousAt
  exact h0.comp (f := fun q : ℝ × ℝ ↦ ((q.1, η q.1), q.2))
    ((continuousAt_fst.prodMk (hηp.comp continuousAt_fst)).prodMk continuousAt_snd)

private lemma continuousAt_inv_of_bifOp {η : ℝ → Hper 3} {p : ℝ × ℝ}
    (hηp : ContinuousAt η p.1) (hinv : (bifurcationOp p.1 (η p.1) p.2).IsInvertible) :
    ContinuousAt (fun q : ℝ × ℝ ↦ (bifurcationOp q.1 (η q.1) q.2).inverse) p :=
  (continuousAt_inverse_of_isInvertible hinv).comp
    (f := fun q : ℝ × ℝ ↦ bifurcationOp q.1 (η q.1) q.2) (continuousAt_bifOp_eval hηp)

/-- Local invertibility and inverse continuity of `(c, σ) ↦ bifurcationOp c (η c) σ` on a
neighborhood of `(c₀, 0)` when `η` is locally continuous around `c₀`. -/
theorem eventually_isInvertible_bifurcationOp {η : ℝ → Hper 3} {c₀ : ℝ}
    (hη : ∀ᶠ c in 𝓝 c₀, ContinuousAt η c)
    (hinv : (bifurcationOp c₀ (η c₀) 0).IsInvertible) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, 0),
      (bifurcationOp p.1 (η p.1) p.2).IsInvertible ∧
        ContinuousAt (fun q : ℝ × ℝ ↦ (bifurcationOp q.1 (η q.1) q.2).inverse) p := by
  have hF0 : ContinuousAt (fun q : ℝ × ℝ ↦ bifurcationOp q.1 (η q.1) q.2) (c₀, 0) :=
    continuousAt_bifOp_eval hη.self_of_nhds
  have hev_inv : ∀ᶠ p in 𝓝 (c₀, 0),
      (bifurcationOp p.1 (η p.1) p.2).IsInvertible :=
    hF0.eventually (isOpen_isInvertible_clm.mem_nhds hinv)
  have hev_η : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, 0), ContinuousAt η p.1 :=
    continuous_fst.continuousAt.eventually hη
  filter_upwards [hev_inv, hev_η] with p hp_inv hp_η
  exact ⟨hp_inv, continuousAt_inv_of_bifOp hp_η hp_inv⟩

/-- Local invertibility and inverse continuity of `(c, σ) ↦ bifurcationOp c (η c) σ` at `(c₀, 0)`
assuming continuity of `η` at `c₀`. -/
theorem eventually_isInvertible_bifurcationOp_at {η : ℝ → Hper 3} {c₀ : ℝ}
    (hη : ContinuousAt η c₀) (hinv : (bifurcationOp c₀ (η c₀) 0).IsInvertible) :
    (∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, 0), (bifurcationOp p.1 (η p.1) p.2).IsInvertible) ∧
      ContinuousAt (fun q : ℝ × ℝ ↦ (bifurcationOp q.1 (η q.1) q.2).inverse) (c₀, 0) := by
  have hF : ContinuousAt (fun q : ℝ × ℝ ↦ bifurcationOp q.1 (η q.1) q.2) (c₀, 0) :=
    continuousAt_bifOp_eval hη
  exact ⟨hF.eventually (isOpen_isInvertible_clm.mem_nhds hinv),
    continuousAt_inv_of_bifOp (p := (c₀, 0)) hη hinv⟩

end Papers.arxiv_2503_15713
