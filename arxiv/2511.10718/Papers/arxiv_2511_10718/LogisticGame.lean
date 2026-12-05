module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10718.Defs
public import Papers.arxiv_2511_10718.GameAndNoise

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logistic Duopoly Problem-Space and Strong-Concave Contraction Witness

This module constructs an explicit two-seller ($N = 2$) logistic-demand duopoly on
$\mathcal{P} = [1/2, 1]^2$ with true parameters $\boldsymbol{\theta}_{1,0} = (-2, 1/32)$ and
$\boldsymbol{\theta}_{2,0} = (1/32, -2)$ satisfying:
- `BoundedParamSpace 2` (`logisticParamSpace`),
- `SmoothLink 2` on $[-5, 5] \supseteq [-B_{\theta_i} B_p, B_{\theta_i} B_p]$
  (`logisticBoxSmoothLink`, `logistic_ball_subset`), and
- `StrongConcaveContractionGame 2` with uniform strong concavity $\xi_i = 1 / 50$, interior best
  responses (`logisticGame_interior`), and best-response contraction factor $L_{\boldsymbol{\Gamma}}
  = 1 / 64$ (`logisticGame`).

## Main declarations

- `Papers.arxiv_2511_10718.logisticPMin`, `Papers.arxiv_2511_10718.logisticPMax`,
  `Papers.arxiv_2511_10718.logisticThetaTrue`.
- `Papers.arxiv_2511_10718.logisticParamSpace`,
  `Papers.arxiv_2511_10718.logisticBoxSmoothLink`,
  `Papers.arxiv_2511_10718.logistic_ball_subset`.
- `Papers.arxiv_2511_10718.logisticLink_strictMono`,
  `Papers.arxiv_2511_10718.logisticGamma`,
  `Papers.arxiv_2511_10718.logisticGame`,
  `Papers.arxiv_2511_10718.logisticGame_interior`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_10718

section LogisticGameConstruction

/-- Lower price limits $\underline{\mathbf{p}} = (1/2, 1/2)$ for the logistic duopoly witness. -/
noncomputable def logisticPMin : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Upper price limits $\bar{\mathbf{p}} = (1, 1)$ for the logistic duopoly witness. -/
noncomputable def logisticPMax : Fin 2 → ℝ := ![1, 1]

@[simp] lemma logisticPMin_eq : logisticPMin = ![1 / 2, 1 / 2] := by rfl
@[simp] lemma logisticPMax_eq : logisticPMax = ![1, 1] := by rfl

/-- True parameter vectors $\boldsymbol{\theta}_{1,0} = (-2, 1/32)$ and
$\boldsymbol{\theta}_{2,0} = (1/32, -2)$ for the logistic duopoly witness. -/
noncomputable def logisticThetaTrue : Fin 2 → (Fin 2 → ℝ) :=
  fun i j ↦ if j = i then (-2 : ℝ) else (1 / 32 : ℝ)

@[simp] lemma logisticThetaTrue_apply (i j : Fin 2) :
    logisticThetaTrue i j = if j = i then (-2 : ℝ) else (1 / 32 : ℝ) := by rfl

/-- Concrete `BoundedParamSpace 2` witness with $\underline{\beta}_i = \bar{\beta}_i = 2$,
$\Theta_i = \{\boldsymbol{\theta}_{i,0}\}$, and $B_{\theta_i} = 3$. -/
noncomputable def logisticParamSpace : BoundedParamSpace 2 where
  betaMin := ![2, 2]
  betaMax := ![2, 2]
  thetaSet := fun i ↦ {logisticThetaTrue i}
  thetaTrue := logisticThetaTrue
  thetaBound := ![3, 3]
  betaMin_pos := fun i ↦ by fin_cases i <;> simp
  betaMin_le_betaMax := fun i ↦ by fin_cases i <;> simp
  thetaSet_compact := fun _ ↦ isCompact_singleton
  thetaSet_convex := fun i ↦ convex_singleton (logisticThetaTrue i)
  thetaTrue_mem := fun i ↦ Set.mem_singleton (logisticThetaTrue i)
  own_sensitivity_mem := fun i θ hθ ↦ by
    rw [Set.mem_singleton_iff.mp hθ]; fin_cases i <;> simp [logisticThetaTrue]
  thetaBound_pos := fun i ↦ by fin_cases i <;> simp
  thetaBound_spec := fun i θ hθ ↦ by
    rw [Set.mem_singleton_iff.mp hθ, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logisticThetaTrue, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.succ_ne_self]
      exact (Real.sqrt_le_sqrt (by norm_num : _ ≤ (3 : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        logisticThetaTrue, ↓reduceIte]
      exact (Real.sqrt_le_sqrt (by norm_num : _ ≤ (3 : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))

@[simp] lemma logisticParamSpace_thetaTrue :
    logisticParamSpace.thetaTrue = logisticThetaTrue := by rfl
@[simp] lemma logisticParamSpace_thetaBound :
    logisticParamSpace.thetaBound = ![3, 3] := by rfl

/-- Concrete `SmoothLink 2` witness using the standard logistic link on $[-5, 5]$. -/
noncomputable def logisticBoxSmoothLink :
    SmoothLink 2 (fun _ ↦ Set.Icc (-5 : ℝ) 5) :=
  logisticSmoothLink ![(-5 : ℝ), -5] ![5, 5] fun i u hu ↦ by
    fin_cases i <;> exact ⟨by simpa using hu.1, by simpa using hu.2⟩

@[simp] lemma logisticBoxSmoothLink_cumulant :
    logisticBoxSmoothLink.cumulant = fun _ ↦ logisticCumulant := by
  rw [logisticBoxSmoothLink]; simp
@[simp] lemma logisticBoxSmoothLink_mu :
    logisticBoxSmoothLink.mu = fun _ ↦ logisticLink := by
  rw [logisticBoxSmoothLink]; simp
@[simp] lemma logisticBoxSmoothLink_cMu :
    logisticBoxSmoothLink.cMu = fun _ ↦ logisticLink (-5) * (1 - logisticLink 5) := by
  ext i; fin_cases i <;> simp [logisticBoxSmoothLink]
@[simp] lemma logisticBoxSmoothLink_lMu :
    logisticBoxSmoothLink.lMu = fun _ ↦ 1 / 4 := by
  rw [logisticBoxSmoothLink]; simp

/-- Inclusion of $[-B_{\theta_i} B_p, B_{\theta_i} B_p] \subseteq [-5, 5]$ for the logistic
duopoly witness. -/
lemma logistic_ball_subset (i : Fin 2) :
    Set.Icc (-logisticParamSpace.thetaBound i * priceNormBound logisticPMax)
      (logisticParamSpace.thetaBound i * priceNormBound logisticPMax) ⊆ Set.Icc (-5 : ℝ) 5 := by
  have hbP : priceNormBound logisticPMax = Real.sqrt 2 := by
    rw [priceNormBound_def, Fin.sum_univ_two]; norm_num
  have hsq : logisticParamSpace.thetaBound i * priceNormBound logisticPMax ≤ 5 := by
    have htb : logisticParamSpace.thetaBound i = 3 := by
      fin_cases i <;> simp
    rw [htb, hbP, show (5 : ℝ) = Real.sqrt 25 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show 3 * Real.sqrt 2 = Real.sqrt 18 by
        rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

private lemma logisticLink_deriv_formula (y x : ℝ) :
    HasDerivAt (fun z ↦ z * logisticLink (-2 * z + (1 / 32 : ℝ) * y))
      (logisticLink (-2 * x + (1 / 32 : ℝ) * y) *
        (1 - 2 * x * (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)))) x := by
  have hu : HasDerivAt (fun z ↦ -2 * z + (1 / 32 : ℝ) * y) (-2) x :=
    (((hasDerivAt_id x).const_mul (-2 : ℝ)).add_const ((1 / 32 : ℝ) * y)).congr_deriv (by ring)
  have hmu := (hasDerivAt_logisticLink (-2 * x + (1 / 32 : ℝ) * y)).comp x hu
  exact ((hasDerivAt_id x).mul hmu).congr_deriv (by
    simp only [Function.comp_apply, id_eq]; ring)

private lemma logisticLink_deriv2_formula (y x : ℝ) :
    HasDerivAt
      (fun z ↦ logisticLink (-2 * z + (1 / 32 : ℝ) * y) *
        (1 - 2 * z * (1 - logisticLink (-2 * z + (1 / 32 : ℝ) * y))))
      (-2 * logisticLink (-2 * x + (1 / 32 : ℝ) * y) *
        (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)) *
        (2 * (1 - x) + 4 * x * logisticLink (-2 * x + (1 / 32 : ℝ) * y))) x := by
  have hu : HasDerivAt (fun z ↦ -2 * z + (1 / 32 : ℝ) * y) (-2) x :=
    (((hasDerivAt_id x).const_mul (-2 : ℝ)).add_const ((1 / 32 : ℝ) * y)).congr_deriv (by ring)
  have hmu := (hasDerivAt_logisticLink (-2 * x + (1 / 32 : ℝ) * y)).comp x hu
  have h1m : HasDerivAt (fun z ↦ 1 - logisticLink (-2 * z + (1 / 32 : ℝ) * y))
      (-(logisticLink (-2 * x + (1 / 32 : ℝ) * y) *
        (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)) * (-2))) x :=
    hmu.const_sub 1
  have hx1m : HasDerivAt (fun z ↦ 2 * z * (1 - logisticLink (-2 * z + (1 / 32 : ℝ) * y)))
      ((2 : ℝ) * (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)) +
        (2 * x) * (-(logisticLink (-2 * x + (1 / 32 : ℝ) * y) *
          (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)) * (-2)))) x :=
    (((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring)).mul h1m
  exact (hmu.mul (hx1m.const_sub 1)).congr_deriv (by
    simp only [Function.comp_apply]; ring)

private lemma logistic_neg_exp_two_ge : (1 / 10 : ℝ) ≤ logisticLink (-2) := by
  rw [logisticLink_def, neg_neg]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he2 : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Strict monotonicity of the standard logistic link function on $\mathbb{R}$. -/
lemma logisticLink_strictMono : StrictMono logisticLink :=
  strictMono_of_deriv_pos deriv_logisticLink_pos

private lemma logistic_strongConcave (y : ℝ) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) :
    StrongConcaveOn (Set.Icc (1 / 2 : ℝ) 1) (1 / 50 : ℝ)
      (fun z ↦ z * logisticLink (-2 * z + (1 / 32 : ℝ) * y)) := by
  set f : ℝ → ℝ := fun z ↦ -(z * logisticLink (-2 * z + (1 / 32 : ℝ) * y))
  set g' : ℝ → ℝ := fun z ↦ -(-2 * logisticLink (-2 * z + (1 / 32 : ℝ) * y) *
    (1 - logisticLink (-2 * z + (1 / 32 : ℝ) * y)) *
    (2 * (1 - z) + 4 * z * logisticLink (-2 * z + (1 / 32 : ℝ) * y)))
  have hsc : StrongConvexOn (Set.Icc (1 / 2 : ℝ) 1) (1 / 50 : ℝ) f :=
    PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge (convex_Icc _ _)
      (fun x _ ↦ (logisticLink_deriv_formula y x).neg)
      (fun x _ ↦ (logisticLink_deriv2_formula y x).neg) fun x hx ↦ by
      set u := -2 * x + (1 / 32 : ℝ) * y
      have hu_lo : -2 ≤ u := by dsimp only [u]; linarith [hx.1, hx.2, hy.1, hy.2]
      have hu_hi : u ≤ 0 := by dsimp only [u]; linarith [hx.1, hx.2, hy.1, hy.2]
      have hmu_lo : (1 / 10 : ℝ) ≤ logisticLink u :=
        logistic_neg_exp_two_ge.trans (logisticLink_strictMono.monotone hu_lo)
      have hmu_hi : logisticLink u ≤ 1 / 2 :=
        (logisticLink_strictMono.monotone hu_hi).trans_eq (by norm_num [logisticLink_def])
      have h1m : (1 / 2 : ℝ) ≤ 1 - logisticLink u := by linarith
      have hfac : (1 / 5 : ℝ) ≤ 2 * (1 - x) + 4 * x * logisticLink u := by
        have h2 : (1 / 5 : ℝ) ≤ 4 * x * logisticLink u := by
          have : (1 / 20 : ℝ) ≤ x * logisticLink u := by nlinarith [hx.1, hmu_lo]
          linarith
        linarith [hx.2]
      have hprod : (1 / 50 : ℝ) ≤
          2 * logisticLink u * (1 - logisticLink u) * (2 * (1 - x) + 4 * x * logisticLink u) := by
        have h12 : (1 / 20 : ℝ) ≤ logisticLink u * (1 - logisticLink u) := by nlinarith
        nlinarith
      simpa only [g', neg_neg, neg_mul] using hprod
  refine ⟨hsc.1, fun x hx y' hy' a b ha hb hab ↦ ?_⟩
  have h := hsc.2 hx hy' ha hb hab
  simp only [f, smul_eq_mul] at h ⊢; linarith

private lemma exists_logistic_bestResp (y : ℝ) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
      1 - 2 * x * (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y)) = 0 := by
  let ψ : ℝ → ℝ := fun x ↦ 1 - 2 * x * (1 - logisticLink (-2 * x + (1 / 32 : ℝ) * y))
  have hcont : Continuous ψ := by
    have hdiff : Differentiable ℝ logisticLink :=
      fun z ↦ (hasDerivAt_logisticLink z).differentiableAt
    exact continuous_const.sub ((continuous_const.mul continuous_id).mul
      (continuous_const.sub (hdiff.continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))))
  have hlo : 0 < ψ (1 / 2) := by
    dsimp only [ψ]
    have hpos := logisticLink_pos (-2 * (1 / 2 : ℝ) + (1 / 32 : ℝ) * y)
    linarith
  have hhi : ψ 1 < 0 := by
    have hu : -2 * (1 : ℝ) + (1 / 32 : ℝ) * y < 0 := by linarith [hy.2]
    have hlt : logisticLink (-2 * (1 : ℝ) + (1 / 32 : ℝ) * y) < 1 / 2 :=
      (logisticLink_strictMono hu).trans_eq (by norm_num [logisticLink_def])
    dsimp only [ψ]; linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (ψ 1) (ψ (1 / 2)) := ⟨hhi, hlo⟩
  exact intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont.continuousOn hmem

private noncomputable def logisticBestResp1D (y : ℝ) : ℝ :=
  if hy : y ∈ Set.Icc (1 / 2 : ℝ) 1 then
    Classical.choose (exists_logistic_bestResp y hy)
  else 3 / 4

private lemma logisticBestResp1D_spec {y : ℝ} (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) :
    logisticBestResp1D y ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      1 - 2 * logisticBestResp1D y *
        (1 - logisticLink (-2 * logisticBestResp1D y + (1 / 32 : ℝ) * y)) = 0 := by
  rw [logisticBestResp1D, dite_eq_left hy]
  exact Classical.choose_spec (exists_logistic_bestResp y hy)

/-- Interior best-response map $\Gamma_i(\mathbf{p}_{-i})$ for the logistic duopoly witness. -/
noncomputable def logisticGamma (i : Fin 2) (p : Fin 2 → ℝ) : ℝ :=
  logisticBestResp1D (if i = 0 then p 1 else p 0)

/-- Concrete `StrongConcaveContractionGame 2` witness for the logistic duopoly with
$\xi_i = 1 / 50$ and contraction constant $L_{\boldsymbol{\Gamma}} = 1 / 64$. -/
noncomputable def logisticGame :
    StrongConcaveContractionGame 2 logisticPMin logisticPMax
      logisticBoxSmoothLink.mu logisticThetaTrue where
  xi := ![1 / 50, 1 / 50]
  gamma := logisticGamma
  contractionConst := 1 / 64
  xi_pos := fun i ↦ by fin_cases i <;> norm_num
  rev_strongConcave := fun i p hp ↦ by
    have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
    have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
    have hother_mem : (if i = 0 then p 1 else p 0) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      fin_cases i
      · simpa using hp1
      · simpa using hp0
    have hsc := logistic_strongConcave (if i = 0 then p 1 else p 0) hother_mem
    have hfn : unilateralRevenue logisticBoxSmoothLink.mu logisticThetaTrue i p =
        fun z ↦ z * logisticLink (-2 * z + (1 / 32 : ℝ) * (if i = 0 then p 1 else p 0)) := by
      ext z
      rw [unilateralRevenue_def, expectedRevenue_def, innerVec_def, Fin.sum_univ_two]
      have harg :
          logisticThetaTrue i 0 * Function.update p i z 0 +
            logisticThetaTrue i 1 * Function.update p i z 1 =
            -2 * z + (1 / 32 : ℝ) * (if i = 0 then p 1 else p 0) := by
        fin_cases i
        · simp
        · simp; ring
      simp only [Function.update_self, logisticBoxSmoothLink_mu, harg]
    have hp_set : priceSet logisticPMin logisticPMax i = Set.Icc (1 / 2 : ℝ) 1 := by
      rw [priceSet_def]; fin_cases i <;> simp
    have hxi : (![1 / 50, 1 / 50] : Fin 2 → ℝ) i = 1 / 50 := by fin_cases i <;> rfl
    rwa [hfn, hp_set, hxi]
  gamma_isBestResponse := isBestResponseMap_iff.mpr fun i p hp ↦ by
    rw [GameTheory.isBestResponseOn_iff]
    set y := if i = 0 then p 1 else p 0
    have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
    have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
    have hy : y ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      fin_cases i
      · simpa [y] using hp1
      · simpa [y] using hp0
    obtain ⟨hx_oo, hroot⟩ := logisticBestResp1D_spec hy
    have hfn : ∀ z : ℝ, expectedRevenue logisticBoxSmoothLink.mu logisticThetaTrue i
        (Function.update p i z) = z * logisticLink (-2 * z + (1 / 32 : ℝ) * y) := fun z ↦ by
      rw [expectedRevenue_def, innerVec_def, Fin.sum_univ_two]
      have harg :
          logisticThetaTrue i 0 * Function.update p i z 0 +
            logisticThetaTrue i 1 * Function.update p i z 1 =
            -2 * z + (1 / 32 : ℝ) * y := by
        fin_cases i
        · simp [y]
        · simp [y]; ring
      simp only [Function.update_self, logisticBoxSmoothLink_mu, harg]
    have hp_set : priceSet logisticPMin logisticPMax i = Set.Icc (1 / 2 : ℝ) 1 := by
      rw [priceSet_def]; fin_cases i <;> simp
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [hp_set]; exact Ioo_subset_Icc_self hx_oo
    · rw [hfn, hfn]; rw [hp_set] at hz
      set f := fun w ↦ -(w * logisticLink (-2 * w + (1 / 32 : ℝ) * y))
      set g := fun w ↦ -(logisticLink (-2 * w + (1 / 32 : ℝ) * y) *
        (1 - 2 * w * (1 - logisticLink (-2 * w + (1 / 32 : ℝ) * y))))
      have hsc_neg : StrongConvexOn (Set.Icc (1 / 2 : ℝ) 1) (1 / 50 : ℝ) f := by
        have hs := logistic_strongConcave y hy
        refine ⟨hs.1, fun a ha b hb u v hu hv huv ↦ ?_⟩
        have h2 := hs.2 ha hb hu hv huv
        simp only [f, smul_eq_mul] at h2 ⊢; linarith
      have hg : ∀ w ∈ Set.Icc (1 / 2 : ℝ) 1, HasDerivAt f (g w) w :=
        fun w _ ↦ (logisticLink_deriv_formula y w).neg
      have hmono_sub : MonotoneOn (fun w ↦ g w - (1 / 50 : ℝ) * w) (Set.Icc (1 / 2 : ℝ) 1) :=
        (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub
          (convex_Icc _ _) hg).mp hsc_neg
      have hmono : MonotoneOn g (Set.Icc (1 / 2 : ℝ) 1) := by
        intro a ha b hb hab
        have h1 := hmono_sub ha hb hab
        linarith
      have hzero : g (logisticBestResp1D y) = 0 := by
        dsimp only [g]; rw [hroot, mul_zero, neg_zero]
      have hle : f (logisticBestResp1D y) ≤ f z := by
        rcases le_total z (logisticBestResp1D y) with hzx | hxz
        · have hanti : AntitoneOn f (Set.Icc z (logisticBestResp1D y)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc z _)
              (fun w _ ↦ (logisticLink_deriv_formula y w).neg.differentiableAt
                |>.continuousAt.continuousWithinAt)
              (fun w _ ↦ (logisticLink_deriv_formula y w).neg.differentiableAt
                |>.differentiableWithinAt)
              fun w hw ↦ ?_
            have hw' := interior_subset hw
            have hw_mem : w ∈ Set.Icc (1 / 2 : ℝ) 1 :=
              ⟨hz.1.trans hw'.1, hw'.2.trans hx_oo.2.le⟩
            rw [(hg w hw_mem).deriv, ← hzero]
            exact hmono hw_mem (Ioo_subset_Icc_self hx_oo) hw'.2
          exact hanti ⟨le_rfl, hzx⟩ ⟨hzx, le_rfl⟩ hzx
        · have hmono_f : MonotoneOn f (Set.Icc (logisticBestResp1D y) z) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc _ z)
              (fun w _ ↦ (logisticLink_deriv_formula y w).neg.differentiableAt
                |>.continuousAt.continuousWithinAt)
              (fun w _ ↦ (logisticLink_deriv_formula y w).neg.differentiableAt
                |>.differentiableWithinAt)
              fun w hw ↦ ?_
            have hw' := interior_subset hw
            have hw_mem : w ∈ Set.Icc (1 / 2 : ℝ) 1 :=
              ⟨hx_oo.1.le.trans hw'.1, hw'.2.trans hz.2⟩
            rw [(hg w hw_mem).deriv, ← hzero]
            exact hmono (Ioo_subset_Icc_self hx_oo) hw_mem hw'.1
          exact hmono_f ⟨le_rfl, hxz⟩ ⟨hxz, le_rfl⟩ hxz
      simp only [f, logisticGamma, y] at hle ⊢
      linarith
  contractionConst_nonneg := by norm_num
  contractionConst_lt_one := by norm_num
  gamma_contraction := fun p hp p' hp' ↦ by
    have hstep1D : ∀ {y₁ y₂ : ℝ}, y₁ ∈ Set.Icc (1 / 2 : ℝ) 1 → y₂ ∈ Set.Icc (1 / 2 : ℝ) 1 →
        |logisticBestResp1D y₁ - logisticBestResp1D y₂| ≤ (1 / 64 : ℝ) * |y₁ - y₂| := by
      intro y₁ y₂ hy₁ hy₂
      set x₁ := logisticBestResp1D y₁; set x₂ := logisticBestResp1D y₂
      have hmono : ∀ {a b : ℝ}, a ∈ Set.Icc (1 / 2 : ℝ) 1 → b ∈ Set.Icc (1 / 2 : ℝ) 1 →
          logisticBestResp1D a ≤ logisticBestResp1D b →
          logisticBestResp1D b - logisticBestResp1D a ≤ (1 / 64 : ℝ) * (b - a) := by
        intro a b ha hb hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self]
          by_contra hneg; push Not at hneg
          have hba : b < a := by linarith
          obtain ⟨ha_oo, hra⟩ := logisticBestResp1D_spec ha
          obtain ⟨hb_oo, hrb⟩ := logisticBestResp1D_spec hb
          have hmu_lt : logisticLink (-2 * logisticBestResp1D b + (1 / 32 : ℝ) * b) <
              logisticLink (-2 * logisticBestResp1D b + (1 / 32 : ℝ) * a) :=
            logisticLink_strictMono (by linarith)
          rw [← heq] at hmu_lt hrb
          have hmul_pos : 0 < 2 * logisticBestResp1D a *
              (logisticLink (-2 * logisticBestResp1D a + (1 / 32 : ℝ) * a) -
                logisticLink (-2 * logisticBestResp1D a + (1 / 32 : ℝ) * b)) :=
            mul_pos (by linarith [ha_oo.1]) (sub_pos.mpr hmu_lt)
          rw [mul_sub] at hmul_pos
          linarith
        · obtain ⟨ha_oo, hra⟩ := logisticBestResp1D_spec ha
          obtain ⟨hb_oo, hrb⟩ := logisticBestResp1D_spec hb
          set xa := logisticBestResp1D a; set xb := logisticBestResp1D b
          have hxa_pos : (0 : ℝ) < xa := by dsimp only [xa]; linarith [ha_oo.1]
          have h1ma_pos : 0 < 1 - logisticLink (-2 * xa + (1 / 32 : ℝ) * a) :=
            sub_pos.mpr (logisticLink_lt_one _)
          have heq1 : 2 * xa * (1 - logisticLink (-2 * xa + (1 / 32 : ℝ) * a)) =
              2 * xb * (1 - logisticLink (-2 * xb + (1 / 32 : ℝ) * b)) := by
            dsimp only [xa, xb]; linarith
          have h1m_lt : 1 - logisticLink (-2 * xb + (1 / 32 : ℝ) * b) <
              1 - logisticLink (-2 * xa + (1 / 32 : ℝ) * a) := by
            by_contra hge; push Not at hge
            have hx_lt : 2 * xa < 2 * xb := by dsimp only [xa, xb]; linarith
            nlinarith
          have hu_lt : -2 * xa + (1 / 32 : ℝ) * a < -2 * xb + (1 / 32 : ℝ) * b :=
            logisticLink_strictMono.lt_iff_lt.mp (by linarith)
          dsimp only [xa, xb] at hu_lt; linarith
      rcases le_total x₁ x₂ with h12 | h21
      · have hd := hmono hy₁ hy₂ h12
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12), abs_sub_comm]
        exact hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      · have hd := hmono hy₂ hy₁ h21
        rw [abs_of_nonneg (sub_nonneg.mpr h21)]
        exact hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    have hp0 : p 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa using mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
    have hp1 : p 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa using mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
    have hq0 : p' 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa using mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp' 0)
    have hq1 : p' 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      simpa using mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp' 1)
    have h0 := hstep1D hp1 hq1
    have h1 := hstep1D hp0 hq0
    rw [euclNorm_eq_sqrt_sum_sq, euclNorm_eq_sqrt_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      show Real.sqrt ((p 0 - p' 0) ^ 2 + (p 1 - p' 1) ^ 2) =
        Real.sqrt ((p 1 - p' 1) ^ 2 + (p 0 - p' 0) ^ 2) by congr 1; ring,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    simp only [jointBestResponse_apply, logisticGamma, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    have hs0 : (logisticBestResp1D (p 1) - logisticBestResp1D (p' 1)) ^ 2 ≤
        ((1 / 64 : ℝ) * (p 1 - p' 1)) ^ 2 := by
      rw [← sq_abs (logisticBestResp1D (p 1) - _), ← sq_abs ((1 / 64 : ℝ) * _), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : (logisticBestResp1D (p 0) - logisticBestResp1D (p' 0)) ^ 2 ≤
        ((1 / 64 : ℝ) * (p 0 - p' 0)) ^ 2 := by
      rw [← sq_abs (logisticBestResp1D (p 0) - _), ← sq_abs ((1 / 64 : ℝ) * _), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith [show ((1 / 64 : ℝ) * (p 1 - p' 1)) ^ 2 + ((1 / 64 : ℝ) * (p 0 - p' 0)) ^ 2 =
      (1 / 64 : ℝ) ^ 2 * ((p 1 - p' 1) ^ 2 + (p 0 - p' 0) ^ 2) by ring]

@[simp] lemma logisticGame_gamma : logisticGame.gamma = logisticGamma := by rfl
@[simp] lemma logisticGame_contractionConst : logisticGame.contractionConst = 1 / 64 := by rfl

/-- Interiority of every best response in `logisticGame` across the joint price box. -/
lemma logisticGame_interior :
    ∀ p ∈ jointPriceSet logisticPMin logisticPMax, ∀ i : Fin 2,
      logisticGame.gamma i p ∈ Set.Ioo (logisticPMin i) (logisticPMax i) := by
  intro p hp i
  have hp0 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 0)
  have hp1 := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp 1)
  have hy : (if i = 0 then p 1 else p 0) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    fin_cases i
    · simpa using hp1
    · simpa using hp0
  have hspec := (logisticBestResp1D_spec hy).1
  fin_cases i <;> simpa [logisticGamma] using hspec

end LogisticGameConstruction

end Papers.arxiv_2511_10718
