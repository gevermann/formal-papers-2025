module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearYoung

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-!
# Claim 2 Hermite Projection Integral Bound (`arXiv:2510.07250`)

Proves Claim 2 (`hermite_proj_abs_integral_le`, `\label{claim2-pf-nonlinear-part1}` with the
Young–Hölder split) for Section 2.3 of Lou, Bresler,
and Pananjady (`arXiv:2510.07250`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma pHermite_eq (n : ℕ) (x : ℝ) :
    physHermite n x =
      (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := rfl

private lemma normHermite_eq (n : ℕ) (x : ℝ) :
    normHermite n x =
      physHermite n x / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)) := rfl

private lemma hermite_proj_term_bound {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ θ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink)
    (hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ)
    (hθ : 2 * Real.sqrt 2 * max 1 |θ| ≤ τ)
    {r nr k : ℕ} (hr16 : 16 * (cLink + 2) ≤ r) (hr32 : 32 ≤ r) (hr2c : 2 * cLink ≤ r)
    (hkr : k ≤ r) :
    let v : ℝ → ℝ → ℝ := nonlinearTargetDensity f τ
    let G : ℝ × ℝ → ℝ := fun p ↦
      |iteratedDeriv (r - k) (fun t ↦ v p.1 (θ + Real.sqrt 2 * t)) p.2 *
        physHermite k p.2 * Real.exp (-p.2 ^ 2) * normHermite nr p.2|
    Measurable G →
      (∀ y : ℝ, Integrable (fun x : ℝ ↦ G (y, x)) volume) ∧
        Integrable G (volume.prod volume) ∧
        (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G p) ≤
          (Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) *
            (if k = r then 2 else
              19 * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r + 8 * (1 / 5 : ℝ) ^ r) := by
  intro v G hG_meas
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_cT
  have hcr1 : (1 : ℝ) ≤ ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by
    rcases Nat.eq_zero_or_pos (cLink * r) with h0 | h1
    · simp [h0]
    · exact one_le_pow₀ (by exact_mod_cast h1)
  have hsq2_pow : ∀ j : ℕ, Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := fun j ↦ by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) j), ← pow_mul, mul_comm j 2, pow_mul,
      Real.sq_sqrt zero_le_two]
  have hsqrt_pi_le : Real.sqrt (Real.sqrt Real.pi) ≤ 2 := by
    have h1 : Real.sqrt Real.pi ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩
  have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := fun _ ↦ abs_nonneg _
  rcases Nat.eq_or_lt_of_le hkr with rfl | hk_lt
  · rw [ite_eq_left rfl, Nat.choose_self, Nat.cast_one, one_mul]
    let gk : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ))
    have hgk_pos : 0 < gk := by dsimp [gk]; positivity
    have hG_eq : ∀ y x : ℝ, G (y, x) = v y (θ + Real.sqrt 2 * x) *
        (gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x|) := fun y x ↦ by
      have hp : physHermite k x = gk * normHermite k x := by
        rw [normHermite_eq]; dsimp [gk]; field_simp [hgk_pos.ne']
      have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hv_nn : 0 ≤ v y (θ + Real.sqrt 2 * x) := gaussianPDFReal_nonneg _ 1 y
      dsimp only [G]
      rw [Nat.sub_self, iteratedDeriv_zero,
        show v y (θ + Real.sqrt 2 * x) * physHermite k x * Real.exp (-x ^ 2) * normHermite nr x =
          v y (θ + Real.sqrt 2 * x) * gk * ((normHermite k x * Real.exp (-(x ^ 2 / 2))) *
            (normHermite nr x * Real.exp (-(x ^ 2 / 2)))) by rw [hp, hexp]; ring,
        normHermite_mul_exp_eq_hermiteFunction, normHermite_mul_exp_eq_hermiteFunction,
        abs_mul, abs_mul, abs_of_nonneg hv_nn, abs_of_pos hgk_pos]
      ring
    have hH_int : Integrable (fun x : ℝ ↦
        gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x|) volume :=
      (integrable_abs_hermiteFunc_mul k nr).const_mul gk
    have hy_int : ∀ y : ℝ, Integrable (fun x : ℝ ↦ G (y, x)) volume := fun y ↦ by
      refine hH_int.mono'
        (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hG_nn _), hG_eq]
      have hv1 : v y (θ + Real.sqrt 2 * x) ≤ 1 := by
        rw [show v y (θ + Real.sqrt 2 * x) = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 2)) from ntd_eq ..]
        exact (mul_le_mul
          (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      exact mul_le_of_le_one_left (by positivity) hv1
    have hx_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ G (y, x)) volume ∧
        (∫ y : ℝ, ‖G (y, x)‖) =
          gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x| := fun x ↦ by
      have hv : Integrable (fun y : ℝ ↦ v y (θ + Real.sqrt 2 * x)) volume :=
        integrable_gaussianPDFReal (f ((θ + Real.sqrt 2 * x) / τ)) 1
      have hv1 : (∫ y : ℝ, v y (θ + Real.sqrt 2 * x)) = 1 :=
        integral_gaussianPDFReal_eq_one (f ((θ + Real.sqrt 2 * x) / τ)) one_ne_zero
      refine ⟨by simp_rw [hG_eq]; exact hv.mul_const _, ?_⟩
      simp_rw [Real.norm_of_nonneg (hG_nn _), hG_eq]
      rw [integral_mul_const, hv1, one_mul]
    have hG_prod : Integrable G (volume.prod volume) :=
      (integrable_prod_iff' hG_meas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun x ↦ (hx_int x).1, hH_int.congr (ae_of_all _ fun x ↦ (hx_int x).2.symm)⟩
    refine ⟨hy_int, hG_prod, ?_⟩
    have hInt_le : (∫ p : ℝ × ℝ, G p) ≤ gk := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        integral_prod_symm G hG_prod]
      have heq : (fun x : ℝ ↦ ∫ y : ℝ, G (y, x)) = fun x ↦
          gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x| := funext fun x ↦ by
        have := (hx_int x).2
        simpa only [Real.norm_of_nonneg (hG_nn _)] using this
      rw [heq, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (abs_hermiteFunc_mul_integral_le_one k nr)
        hgk_pos.le).trans_eq (mul_one gk)
    have hgk_eq :
        gk = (Real.sqrt 2) ^ k * Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (k ! : ℝ) := by
      dsimp only [gk]
      rw [show Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ) =
          (2 : ℝ) ^ k * (Real.sqrt Real.pi * (k ! : ℝ)) by ring,
        Real.sqrt_mul (by positivity), hsq2_pow,
        Real.sqrt_mul (Real.sqrt_pos.mpr Real.pi_pos).le]
      ring
    have hfac_k : Real.sqrt (k ! : ℝ) ≤ (k : ℝ) ^ k := by
      have h1 : Real.sqrt (k ! : ℝ) ≤ (k ! : ℝ) := by
        have hpos : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg k !), Real.sqrt_nonneg (k ! : ℝ)]
      exact h1.trans (by exact_mod_cast Nat.factorial_le_pow k)
    refine hInt_le.trans (by
      rw [hgk_eq]
      calc (Real.sqrt 2) ^ k * Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (k ! : ℝ)
          ≤ (Real.sqrt 2) ^ k * 2 * (k : ℝ) ^ k := by gcongr
        _ = (Real.sqrt 2) ^ k * (k : ℝ) ^ k * 1 * 2 := by ring
        _ ≤ (Real.sqrt 2) ^ k * (k : ℝ) ^ k * ((cLink * k : ℕ) : ℝ) ^ (cLink * k) * 2 := by
            gcongr)
  · rw [ite_eq_right hk_lt.ne]
    set m := r - k
    have hm1 : 1 ≤ m := by omega
    have hmr : m ≤ r := Nat.sub_le r k
    let S : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 m,
      |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))
    let d : ℕ := (m + cLink) / (cLink + 1)
    let m' : ℕ := m + d
    let p : ℝ := (m' : ℝ) / (m : ℝ)
    let q : ℝ := (m' : ℝ) / (d : ℝ)
    obtain ⟨hq1, hq_ub, hp0, h1pq, hYH_int, hYH_bd⟩ :=
      young_holder_link_integral hLink hθ hm1 hmr hr2c (nr := nr)
    have hq0 : 0 < q := by linarith
    let A1 : ℝ := 2 * ((k ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (2 * Real.sqrt (3 * q)) ^ k
    let gk : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ))
    let Cm : ℝ := (Real.sqrt 2) ^ m * ((2 * cTildeLink) ^ m / τ ^ m) * (m ! : ℝ) * Real.exp m
    let W : ℝ → ℝ := fun x ↦
      A1 * (S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x|) +
        gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x|
    have hW_int : Integrable W volume :=
      (hYH_int.const_mul A1).add ((integrable_abs_hermiteFunc_mul k nr).const_mul gk)
    have hW_le : (∫ x : ℝ, W x) ≤
        A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) +
          gk := by
      rw [integral_add (hYH_int.const_mul A1) ((integrable_abs_hermiteFunc_mul k nr).const_mul gk),
        integral_const_mul, integral_const_mul]
      gcongr
      exact (mul_le_mul_of_nonneg_left (abs_hermiteFunc_mul_integral_le_one k nr)
        (by positivity)).trans_eq (mul_one gk)
    have hG_pt : ∀ y x : ℝ, G (y, x) ≤
        Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) * W x := fun y x ↦ by
      let T : ℝ := |physHermite k x * Real.exp (-x ^ 2) * normHermite nr x|
      have hT1 : T ≤ A1 * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x| := by
        have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / (2 * q))) *
            Real.exp (-(x ^ 2 / (2 * p))) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1
          have hadd : (1 / p + 1 / q) * (x ^ 2 / 2) = x ^ 2 / 2 := by rw [h1pq, one_mul]
          linarith [show x ^ 2 / (2 * p) + x ^ 2 / (2 * q) = (1 / p + 1 / q) * (x ^ 2 / 2) by ring]
        have hTeq : T = (|physHermite k x| * Real.exp (-(x ^ 2 / (2 * q)))) *
            Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x| := by
          dsimp only [T]
          rw [show physHermite k x * Real.exp (-x ^ 2) * normHermite nr x =
              (physHermite k x * Real.exp (-(x ^ 2 / (2 * q)))) * Real.exp (-(x ^ 2 / (2 * p))) *
                (normHermite nr x * Real.exp (-(x ^ 2 / 2))) by rw [hexp]; ring,
            normHermite_mul_exp_eq_hermiteFunction, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        rw [hTeq]
        gcongr
        exact abs_physHermite_mul_exp_div_le k hq1 x
      have hT2 : T = gk * |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction nr x| := by
        have hgk_pos : 0 < gk := by dsimp [gk]; positivity
        have hp : physHermite k x = gk * normHermite k x := by
          rw [normHermite_eq]; dsimp [gk]; field_simp [hgk_pos.ne']
        have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only [T]
        rw [show physHermite k x * Real.exp (-x ^ 2) * normHermite nr x =
            gk * ((normHermite k x * Real.exp (-(x ^ 2 / 2))) *
              (normHermite nr x * Real.exp (-(x ^ 2 / 2)))) by rw [hp, hexp]; ring,
          normHermite_mul_exp_eq_hermiteFunction, normHermite_mul_exp_eq_hermiteFunction,
          abs_mul, abs_of_pos hgk_pos]
      have hv_cd : ContDiff ℝ ⊤ (fun t ↦ v y t) := by
        rw [show (fun t ↦ v y t) = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((y - f (t / τ)) ^ 2 / 2)) from funext fun t ↦ ntd_eq ..]
        exact contDiff_const.mul (Real.contDiff_exp.comp
          (((contDiff_const.sub (hLink.smooth.comp (contDiff_id.div_const τ))).pow 2).div_const
            2).neg)
      have haff := iteratedDeriv_comp_affine hv_cd m (Real.sqrt 2) θ x
      simp only [add_comm _ θ] at haff
      have hbd := aux_derivative_bound_nonlinear hLink.smooth hcT hτ_pos hm1 y (θ + Real.sqrt 2 * x)
      have hexp_eq : -(((f ((θ + Real.sqrt 2 * x) / τ) - y) / Real.sqrt 2) ^ 2 / 2) =
          -((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4) := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; ring
      rw [hexp_eq] at hbd
      have hmax : max (S x ^ m) 1 ≤ S x ^ m + 1 := max_le (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_left (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
      have hd_bd : |iteratedDeriv m (fun t ↦ v y (θ + Real.sqrt 2 * t)) x| ≤
          Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) * (S x ^ m + 1) := by
        rw [haff, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg 2) m)]
        calc (Real.sqrt 2) ^ m * |iteratedDeriv m (fun t ↦ v y t) (θ + Real.sqrt 2 * x)|
            ≤ (Real.sqrt 2) ^ m * (Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) *
                ((2 * cTildeLink) ^ m / τ ^ m) * (m ! : ℝ) * Real.exp m * max (S x ^ m) 1) := by
              gcongr
          _ ≤ (Real.sqrt 2) ^ m * (Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) *
                ((2 * cTildeLink) ^ m / τ ^ m) * (m ! : ℝ) * Real.exp m * (S x ^ m + 1)) := by
              gcongr
          _ = _ := by dsimp [Cm]; ring
      have hGT : G (y, x) = |iteratedDeriv m (fun t ↦ v y (θ + Real.sqrt 2 * t)) x| * T := by
        dsimp only [G, T, m]; rw [← abs_mul]; congr 1; ring
      have hWT : (S x ^ m + 1) * T ≤ W x := by
        have hS_T : S x ^ m * T ≤
            A1 * (S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x|) := by
          have hS0 : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ by positivity
          have h1 := mul_le_mul_of_nonneg_left hT1 (pow_nonneg hS0 m)
          exact h1.trans_eq (by ring)
        rw [add_mul, one_mul]; exact add_le_add hS_T hT2.le
      calc G (y, x)
          ≤ (Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) * (S x ^ m + 1)) *
              T := by rw [hGT]; gcongr
        _ = Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) *
              ((S x ^ m + 1) * T) := by ring
        _ ≤ Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) * W x := by gcongr
    have hy_int : ∀ y : ℝ, Integrable (fun x : ℝ ↦ G (y, x)) volume := fun y ↦ by
      refine (hW_int.const_mul Cm).mono'
        (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hG_nn _)]
      have he1 : Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h1 : Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) ≤ Cm :=
        mul_le_of_le_one_right (by positivity) he1
      have hW0 : 0 ≤ W x := by
        dsimp only [W]
        exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) (Real.exp_pos _).le)
          (abs_nonneg _))) (by positivity)
      exact (hG_pt y x).trans (mul_le_mul_of_nonneg_right h1 hW0)
    have hx_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ G (y, x)) volume ∧
        (∫ y : ℝ, ‖G (y, x)‖) ≤ 2 * Real.sqrt Real.pi * Cm * W x := fun x ↦ by
      obtain ⟨he_int, he_eq⟩ := exp_sub_div_four_integral (f ((θ + Real.sqrt 2 * x) / τ))
      have hG_x : Integrable (fun y : ℝ ↦ G (y, x)) volume := by
        refine (he_int.const_mul (Cm * W x)).mono'
          (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (hG_nn _)]
        exact (hG_pt y x).trans_eq (by ring)
      refine ⟨hG_x, ?_⟩
      simp_rw [Real.norm_of_nonneg (hG_nn _)]
      refine (integral_mono hG_x ((he_int.const_mul (Cm * W x)).congr
        (ae_of_all _ fun y ↦ by dsimp only; ring)) (fun y ↦ hG_pt y x)).trans_eq ?_
      rw [show (fun y : ℝ ↦ Cm * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) * W x) =
          fun y ↦ (Cm * W x) * Real.exp (-((y - f ((θ + Real.sqrt 2 * x) / τ)) ^ 2 / 4)) from
          funext fun y ↦ by ring,
        integral_const_mul, he_eq]
      ring
    have hG_prod : Integrable G (volume.prod volume) := by
      refine (integrable_prod_iff' hG_meas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun x ↦ (hx_int x).1, ?_⟩
      refine (hW_int.const_mul (2 * Real.sqrt Real.pi * Cm)).mono'
        hG_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact ((hx_int x).2).trans_eq (by ring)
    refine ⟨hy_int, hG_prod, ?_⟩
    have hInt_le : (∫ p : ℝ × ℝ, G p) ≤ 2 * Real.sqrt Real.pi * Cm *
        (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
          ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) + gk) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        integral_prod_symm G hG_prod]
      have h1 : (∫ x : ℝ, ∫ y : ℝ, G (y, x)) ≤ ∫ x : ℝ, (2 * Real.sqrt Real.pi * Cm) * W x := by
        refine integral_mono hG_prod.integral_prod_right
          (hW_int.const_mul (2 * Real.sqrt Real.pi * Cm)) fun x ↦ ?_
        have := (hx_int x).2
        simp_rw [Real.norm_of_nonneg (hG_nn _)] at this
        exact this.trans_eq (by ring)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hW_le (by positivity))
    have hch_fac : (r.choose k : ℝ) * (m ! : ℝ) = (r ! : ℝ) / (k ! : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial hkr
      rw [show r - k = m from rfl] at hc
      rw [eq_div_iff (by positivity : (k ! : ℝ) ≠ 0)]
      exact_mod_cast (by linarith [hc] : r.choose k * m ! * k ! = r !)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have htau_bd : 2 * Real.exp 3 * cTildeLink / τ ≤ 1 / (4 * Real.sqrt 2) := by
      rw [div_le_div_iff₀ hτ_pos (by positivity)]
      linarith
    have htau_58 : 2 * Real.exp 3 * cTildeLink / τ ≤ 5 / 8 :=
      htau_bd.trans (by
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have htau_15 : 2 * Real.exp 3 * cTildeLink / τ ≤ 1 / 5 :=
      htau_bd.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2)]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
        linarith)
    have hsq2_km : (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ m = (Real.sqrt 2) ^ r := by
      rw [← pow_add, show k + m = r by omega]
    have hp1 : (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
        (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
          ((cLink * r : ℕ) : ℝ) ^ (cLink * r)))) ≤
        (Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) *
          (19 * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r) := by
      have h19 : 4 * Real.sqrt 2 * Real.pi ≤ 19 := by
        have hsq : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith only [hsq, hpi, Real.pi_pos, Real.sqrt_nonneg 2]
      have hfac_div : (r ! : ℝ) / (((k / 2)! : ℕ) : ℝ) ≤ (r : ℝ) ^ (r - k / 2) := by
        have h1 := factorial_div_factorial_le_pow (k / 2) (r - k / 2)
        rw [show k / 2 + (r - k / 2) = r by omega] at h1
        exact h1
      have hsqr_pow : (Real.sqrt (r : ℝ)) ^ k ≤ (r : ℝ) ^ (k / 2) * Real.sqrt (r : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ r))
        calc (Real.sqrt (r : ℝ)) ^ k ≤ (Real.sqrt (r : ℝ)) ^ (2 * (k / 2) + 1) :=
              pow_le_pow_right₀ h1 (by omega)
          _ = (r : ℝ) ^ (k / 2) * Real.sqrt (r : ℝ) := by
              rw [pow_succ, pow_mul, Real.sq_sqrt hr_pos.le]
      have h6q : Real.sqrt (6 * q / (r : ℝ)) ≤ 5 / 8 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ hr_pos]
        have hr_q : 16 * q ≤ (r : ℝ) := by
          have : 16 * ((cLink : ℝ) + 2) ≤ (r : ℝ) := by exact_mod_cast hr16
          linarith only [this, hq_ub]
        linarith only [hr_q, hq0]
      have hbase_k :
          2 * Real.sqrt (3 * q) = Real.sqrt 2 * Real.sqrt (r : ℝ) * Real.sqrt (6 * q / r) := by
        have h1 : Real.sqrt (r : ℝ) * Real.sqrt (6 * q / (r : ℝ)) = Real.sqrt (6 * q) := by
          rw [← Real.sqrt_mul hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
        rw [mul_assoc, h1, ← Real.sqrt_mul zero_le_two,
          show 2 * (6 * q) = 2 ^ 2 * (3 * q) by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]
      have hCm_A1 : (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
            (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m))) =
          (4 * Real.sqrt 2 * Real.pi) *
            (((r ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (Real.sqrt (r : ℝ)) ^ k) *
            (Real.sqrt 2) ^ r *
            ((Real.sqrt (6 * q / (r : ℝ))) ^ k * (2 * Real.exp 3 * cTildeLink / τ) ^ m) := by
        have hpi_sq : Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.pi := by
          rw [Real.sqrt_mul zero_le_two, mul_left_comm, Real.mul_self_sqrt Real.pi_pos.le]
        have he3 : Real.exp m * (Real.exp 2) ^ m = (Real.exp 3) ^ m := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        calc (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
              (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m)))
            = (4 * (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi))) *
                (((r.choose k : ℝ) * (m ! : ℝ) * (k ! : ℝ)) / (((k / 2)! : ℕ) : ℝ)) *
                (Real.sqrt (r : ℝ)) ^ k * ((Real.sqrt 2) ^ k * (Real.sqrt 2) ^ m) *
                ((Real.sqrt (6 * q / (r : ℝ))) ^ k *
                  ((2 * cTildeLink / τ) ^ m * (Real.exp m * (Real.exp 2) ^ m))) := by
                dsimp only [Cm, A1]; rw [hbase_k, mul_pow, mul_pow, div_pow]; ring
          _ = (4 * Real.sqrt 2 * Real.pi) *
                (((r ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (Real.sqrt (r : ℝ)) ^ k) *
                (Real.sqrt 2) ^ r *
                ((Real.sqrt (6 * q / (r : ℝ))) ^ k * (2 * Real.exp 3 * cTildeLink / τ) ^ m) := by
                rw [hpi_sq, he3, hch_fac, div_mul_cancel₀ _ (by positivity : (k ! : ℝ) ≠ 0),
                  hsq2_km, ← mul_pow, show 2 * cTildeLink / τ * Real.exp 3 =
                    2 * Real.exp 3 * cTildeLink / τ by ring]; ring
      have hr_pow : ((r ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (Real.sqrt (r : ℝ)) ^ k ≤
          (r : ℝ) ^ r * Real.sqrt (r : ℝ) := by
        calc ((r ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (Real.sqrt (r : ℝ)) ^ k
            ≤ (r : ℝ) ^ (r - k / 2) * ((r : ℝ) ^ (k / 2) * Real.sqrt (r : ℝ)) := by gcongr
          _ = ((r : ℝ) ^ (r - k / 2) * (r : ℝ) ^ (k / 2)) * Real.sqrt (r : ℝ) := by ring
          _ = (r : ℝ) ^ (r - k / 2 + k / 2) * Real.sqrt (r : ℝ) := by rw [← pow_add]
          _ = (r : ℝ) ^ r * Real.sqrt (r : ℝ) := by rw [show r - k / 2 + k / 2 = r by omega]
      have h58_pow : (Real.sqrt (6 * q / (r : ℝ))) ^ k * (2 * Real.exp 3 * cTildeLink / τ) ^ m ≤
          (5 / 8 : ℝ) ^ r := by
        calc (Real.sqrt (6 * q / (r : ℝ))) ^ k * (2 * Real.exp 3 * cTildeLink / τ) ^ m
            ≤ (5 / 8 : ℝ) ^ k * (5 / 8 : ℝ) ^ m := by gcongr
          _ = (5 / 8 : ℝ) ^ r := by rw [← pow_add, show k + m = r by omega]
      calc (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
            (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r))))
          = ((r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
              (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m)))) *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by ring
        _ = (4 * Real.sqrt 2 * Real.pi) *
              (((r ! : ℝ) / (((k / 2)! : ℕ) : ℝ)) * (Real.sqrt (r : ℝ)) ^ k) *
              (Real.sqrt 2) ^ r *
              ((Real.sqrt (6 * q / (r : ℝ))) ^ k * (2 * Real.exp 3 * cTildeLink / τ) ^ m) *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by rw [hCm_A1]
        _ ≤ 19 * ((r : ℝ) ^ r * Real.sqrt (r : ℝ)) * (Real.sqrt 2) ^ r * (5 / 8 : ℝ) ^ r *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by gcongr
        _ = _ := by ring
    have hp2 : (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm * gk) ≤
        (Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) *
          (8 * (1 / 5 : ℝ) ^ r) := by
      have h8 : 2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt Real.pi) ≤ 8 := by
        have h1 : Real.sqrt Real.pi ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
        calc 2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt Real.pi) ≤ 2 * 2 * 2 := by gcongr
          _ = 8 := by norm_num
      have hgk_eq :
          gk = (Real.sqrt 2) ^ k * Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (k ! : ℝ) := by
        dsimp only [gk]
        rw [show Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ) =
            (2 : ℝ) ^ k * (Real.sqrt Real.pi * (k ! : ℝ)) by ring,
          Real.sqrt_mul (by positivity), hsq2_pow,
          Real.sqrt_mul (Real.sqrt_pos.mpr Real.pi_pos).le]
        ring
      have hfac_m : (r ! : ℝ) / (k ! : ℝ) ≤ (r : ℝ) ^ m := by
        have h1 := factorial_div_factorial_le_pow k m
        rw [show k + m = r by omega] at h1
        exact h1
      have hk_sq : Real.sqrt (k ! : ℝ) ≤ (Real.sqrt (r : ℝ)) ^ k := by
        have h1 : ((k ! : ℕ) : ℝ) ≤ (r : ℝ) ^ k :=
          calc ((k ! : ℕ) : ℝ) ≤ ((k ^ k : ℕ) : ℝ) := by
                exact_mod_cast Nat.factorial_le_pow k
            _ = (k : ℝ) ^ k := by push_cast; rfl
            _ ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkr) k
        calc Real.sqrt (k ! : ℝ) ≤ Real.sqrt ((r : ℝ) ^ k) := Real.sqrt_le_sqrt h1
          _ = (Real.sqrt (r : ℝ)) ^ k := by
              rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg r) k), ← pow_mul, mul_comm k 2,
                pow_mul, Real.sq_sqrt hr_pos.le]
      have hr_split :
          (r : ℝ) ^ m * (Real.sqrt (r : ℝ)) ^ k = (r : ℝ) ^ r * (1 / Real.sqrt (r : ℝ)) ^ k := by
        have hrr : (r : ℝ) ^ m * (r : ℝ) ^ k = (r : ℝ) ^ r := by
          rw [← pow_add, show m + k = r by omega]
        have hsq : (Real.sqrt (r : ℝ)) ^ k * (1 / Real.sqrt (r : ℝ)) ^ k = 1 := by
          rw [← mul_pow, mul_one_div, div_self (Real.sqrt_pos.mpr hr_pos).ne', one_pow]
        calc (r : ℝ) ^ m * (Real.sqrt (r : ℝ)) ^ k
            = (r : ℝ) ^ m * ((Real.sqrt (r : ℝ)) ^ k * (Real.sqrt (r : ℝ)) ^ k *
                (1 / Real.sqrt (r : ℝ)) ^ k) := by rw [mul_assoc _ _ ((1 / _) ^ k), hsq, mul_one]
          _ = ((r : ℝ) ^ m * (r : ℝ) ^ k) * (1 / Real.sqrt (r : ℝ)) ^ k := by
                rw [← mul_pow, Real.mul_self_sqrt hr_pos.le]; ring
          _ = (r : ℝ) ^ r * (1 / Real.sqrt (r : ℝ)) ^ k := by rw [hrr]
      have h15_r : 1 / Real.sqrt (r : ℝ) ≤ 1 / 5 := by
        have h5 : (5 : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 25 ≤ r))
        exact one_div_le_one_div_of_le (by norm_num) h5
      have hem_e3 : Real.exp m ≤ (Real.exp 3) ^ m := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])
      calc (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm * gk)
          = (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt Real.pi)) *
              ((Real.sqrt 2) ^ k * (Real.sqrt 2) ^ m) *
              (((r.choose k : ℝ) * (m ! : ℝ)) * Real.sqrt (k ! : ℝ)) *
              ((2 * cTildeLink / τ) ^ m * Real.exp m) := by
            dsimp only [Cm]; rw [hgk_eq, div_pow]; ring
        _ ≤ 8 * (Real.sqrt 2) ^ r * ((r : ℝ) ^ m * (Real.sqrt (r : ℝ)) ^ k) *
              ((2 * cTildeLink / τ) ^ m * (Real.exp 3) ^ m) := by
            rw [hsq2_km, hch_fac]
            gcongr
        _ = 8 * (Real.sqrt 2) ^ r * ((r : ℝ) ^ r * (1 / Real.sqrt (r : ℝ)) ^ k) *
              (2 * Real.exp 3 * cTildeLink / τ) ^ m := by
            rw [hr_split, ← mul_pow, show 2 * cTildeLink / τ * Real.exp 3 =
              2 * Real.exp 3 * cTildeLink / τ by ring]
        _ ≤ 8 * (Real.sqrt 2) ^ r * ((r : ℝ) ^ r * (1 / 5 : ℝ) ^ k) * (1 / 5 : ℝ) ^ m := by gcongr
        _ = (Real.sqrt 2) ^ r * (r : ℝ) ^ r * 1 * (8 * (1 / 5 : ℝ) ^ r) := by
            rw [show (8 : ℝ) * (Real.sqrt 2) ^ r * ((r : ℝ) ^ r * (1 / 5 : ℝ) ^ k) *
                  (1 / 5 : ℝ) ^ m =
                (Real.sqrt 2) ^ r * (r : ℝ) ^ r * 1 * (8 * ((1 / 5 : ℝ) ^ k * (1 / 5 : ℝ) ^ m)) by
                ring,
              ← pow_add, show k + m = r by omega]
        _ ≤ (Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) *
              (8 * (1 / 5 : ℝ) ^ r) := by gcongr
    calc (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G p)
        ≤ (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
            (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) + gk)) := by gcongr
      _ = (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm *
            (A1 * (Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
              ((cLink * r : ℕ) : ℝ) ^ (cLink * r)))) +
            (r.choose k : ℝ) * (2 * Real.sqrt Real.pi * Cm * gk) := by ring
      _ ≤ _ := by linarith

/-- Claim 2 (`\label{claim2-pf-nonlinear-part1}` with Hölder split) and resulting Hermite
projection bound over $y$ for $n \ge 2N + 2$. -/
theorem hermite_proj_abs_integral_le {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink)
    (hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {θ : ℝ} (hθ : 2 * Real.sqrt 2 * max 1 |θ| ≤ τ)
    {n : ℕ} (hn : 2 * N + 2 ≤ n) :
    let a : ℝ → ℝ := fun y ↦ |∫ x : ℝ, nonlinearTargetDensity f τ y (θ + Real.sqrt 2 * x) *
      normHermite n x * Real.exp (-x ^ 2)|
    Integrable a volume ∧
      (∫ y : ℝ, a y) ≤ 42 * Real.exp (1 + (cLink : ℝ)) *
        Real.exp (-((Real.exp 1)⁻¹ * (n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  intro a
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_cT
  have hn_pos : 1 ≤ n := by have := constCLinkB_ge_thousand cLink; omega
  let r : ℕ := Nat.floor ((n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹) /
    (Real.exp 1 * max (cLink : ℝ) 1))
  obtain ⟨hr16, hr32, hr2c, hr1, hr_pow_bd⟩ := r_le_pow_div_lemma cLink N n hN hn
  let v : ℝ → ℝ → ℝ := nonlinearTargetDensity f τ
  have hv_cd : ∀ y : ℝ, ContDiff ℝ ⊤ (fun t ↦ v y t) := fun y ↦ by
    rw [show (fun t ↦ v y t) = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((y - f (t / τ)) ^ 2 / 2)) from funext fun t ↦ ntd_eq ..]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub (hLink.smooth.comp (contDiff_id.div_const τ))).pow 2).div_const 2).neg)
  have hv_meas : Measurable (Function.uncurry v) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) := by
      simp_rw [v, ntd_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_fst.sub
        (hLink.smooth.continuous.comp (continuous_snd.div_const τ))).pow 2).div_const 2).neg)
    exact hcont.measurable
  let G : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    |iteratedDeriv (r - k) (fun t ↦ v p.1 (θ + Real.sqrt 2 * t)) p.2 *
      physHermite k p.2 * Real.exp (-p.2 ^ 2) * normHermite (n + r) p.2|
  have hG_meas : ∀ k : ℕ, Measurable (G k) := fun k ↦ by
    have hm1 := measurable_iteratedDeriv_of_uncurry hv_meas hv_cd (r - k)
    have hm_aff : Measurable (fun p : ℝ × ℝ ↦ iteratedDeriv (r - k)
        (fun t ↦ v p.1 (θ + Real.sqrt 2 * t)) p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (r - k)
          (fun t ↦ v p.1 (θ + Real.sqrt 2 * t)) p.2) =
          fun p ↦ (Real.sqrt 2) ^ (r - k) * iteratedDeriv (r - k) (fun t ↦ v p.1 t)
            (θ + Real.sqrt 2 * p.2) := by
        ext p; simpa [add_comm θ] using iteratedDeriv_comp_affine (hv_cd p.1) (r - k)
          (Real.sqrt 2) θ p.2
      rw [heq]
      exact measurable_const.mul (hm1.comp (measurable_fst.prodMk
        (measurable_const.add (measurable_const.mul measurable_snd))))
    have hnh : Measurable (normHermite (n + r)) := by
      rw [show normHermite (n + r) = fun t ↦ TauCeti.hermiteFunction (n + r) t *
        Real.exp (t ^ 2 / 2) from funext fun t ↦ by
        rw [← normHermite_mul_exp_eq_hermiteFunction (n + r) t, mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]]
      exact ((TauCeti.continuous_hermiteFunction (n + r)).mul (by fun_prop)).measurable
    have hph : Measurable (physHermite k) := by
      rw [show physHermite k = fun x ↦ (Real.sqrt 2) ^ k *
        Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite k) from funext (pHermite_eq k)]
      exact (by fun_prop : Continuous _).measurable
    exact continuous_abs.measurable.comp (((hm_aff.mul (hph.comp measurable_snd)).mul
      (Real.continuous_exp.comp (continuous_snd.pow 2).neg).measurable).mul
      (hnh.comp measurable_snd))
  have ha_meas : Measurable a := by
    let F : ℝ → ℝ → ℝ := fun y x ↦ v y (θ + Real.sqrt 2 * x) * normHermite n x * Real.exp (-x ^ 2)
    have hint_m : Measurable (Function.uncurry F) := by
      have hcont_v : Continuous (fun p : ℝ × ℝ ↦ v p.1 (θ + Real.sqrt 2 * p.2)) := by
        simp_rw [v, ntd_eq]; refine continuous_const.mul (Real.continuous_exp.comp ?_)
        exact (((continuous_fst.sub (hLink.smooth.continuous.comp
          ((continuous_const.add (continuous_const.mul continuous_snd)).div_const τ))).pow
            2).div_const 2).neg
      have hnh : Continuous (normHermite n) := by
        rw [show normHermite n = fun t ↦ TauCeti.hermiteFunction n t * Real.exp (t ^ 2 / 2) from
          funext fun t ↦ by rw [← normHermite_mul_exp_eq_hermiteFunction n t, mul_assoc,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
        exact (TauCeti.continuous_hermiteFunction n).mul (by fun_prop)
      exact (hcont_v.mul (hnh.comp continuous_snd) |>.mul (by fun_prop)).measurable
    exact continuous_abs.measurable.comp hint_m.stronglyMeasurable.integral_prod_right.measurable
  have hterm_all : ∀ k ∈ Finset.range (r + 1),
      (∀ y : ℝ, Integrable (fun x : ℝ ↦ G k (y, x)) volume) ∧
        Integrable (G k) (volume.prod volume) ∧
        (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G k p) ≤
          (Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) *
            (if k = r then 2 else 19 * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r +
              8 * (1 / 5 : ℝ) ^ r) := fun k hk ↦
    hermite_proj_term_bound hLink hτ_cT hθ hr16 hr32 hr2c
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (hG_meas k)
  let cR : ℝ := ((Real.sqrt 2) ^ r * (Real.sqrt (n : ℝ)) ^ r)⁻¹
  have ha_pt : ∀ y : ℝ, a y ≤ cR *
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * ∫ x : ℝ, G k (y, x) := fun y ↦ by
    obtain ⟨hF_cd, hF_int⟩ := claim1_integrable hLink hτ_pos hθ y
    have hibp := ibp_normHermite_rec hF_cd hF_int r 0 n
    simp only [zero_add] at hibp
    have hprod_le : (∏ j ∈ Finset.range r, (Real.sqrt (2 * ((n + j + 1 : ℕ) : ℝ)))⁻¹) ≤ cR := by
      calc (∏ j ∈ Finset.range r, (Real.sqrt (2 * ((n + j + 1 : ℕ) : ℝ)))⁻¹)
          ≤ ∏ _ ∈ Finset.range r, (Real.sqrt (2 * (n : ℝ)))⁻¹ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
            exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n ≤ n + j + 1))
                zero_le_two))
        _ = cR := by
            dsimp only [cR]
            rw [Finset.prod_const, Finset.card_range, Real.sqrt_mul zero_le_two, mul_inv, mul_pow,
              inv_pow, inv_pow, ← mul_inv]
    have hsmooth_v : ContDiff ℝ ⊤ (fun t ↦ v y (θ + Real.sqrt 2 * t)) :=
      (hv_cd y).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hleib : (fun x : ℝ ↦ iteratedDeriv r (fun t ↦ v y (θ + Real.sqrt 2 * t) *
        Real.exp (-t ^ 2)) x * normHermite (n + r) x) = fun x ↦ ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x *
          (-1 : ℝ) ^ k * physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x) := by
      ext x
      rw [leibniz_ntd_mul_exp _ hsmooth_v r x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_int : ∀ k ∈ Finset.range (r + 1), Integrable (fun x : ℝ ↦
        (r.choose k : ℝ) * (iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x *
          (-1 : ℝ) ^ k * physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x)) volume := by
      intro k hk
      have hmeas_t : AEStronglyMeasurable (fun x : ℝ ↦ (r.choose k : ℝ) *
          (iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x * (-1 : ℝ) ^ k *
            physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x)) volume := by
        have hcd_k := (hsmooth_v.continuous_iteratedDeriv (r - k) (by simp))
        have hph_k : Continuous (physHermite k) := by
          rw [show physHermite k = fun x ↦ (Real.sqrt 2) ^ k *
            Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite k) from funext (pHermite_eq k)]
          fun_prop
        have hnh_c : Continuous (normHermite (n + r)) := by
          rw [show normHermite (n + r) = fun t ↦ TauCeti.hermiteFunction (n + r) t *
            Real.exp (t ^ 2 / 2) from funext fun t ↦ by
            rw [← normHermite_mul_exp_eq_hermiteFunction (n + r) t, mul_assoc, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, mul_one]]
          exact (TauCeti.continuous_hermiteFunction (n + r)).mul (by fun_prop)
        exact ((continuous_const.mul (hcd_k.mul continuous_const |>.mul hph_k |>.mul
          (by fun_prop) |>.mul hnh_c))).aestronglyMeasurable
      refine (((hterm_all k hk).1 y).const_mul (r.choose k : ℝ)).mono' hmeas_t
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), show
        |iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x * (-1 : ℝ) ^ k *
          physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x| = G k (y, x) from by
        dsimp only [G]
        rw [show iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x * (-1 : ℝ) ^ k *
            physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x =
            (-1 : ℝ) ^ k * (iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x *
              physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x) by ring,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
    have ha_eq : a y = (∏ j ∈ Finset.range r, (Real.sqrt (2 * ((n + j + 1 : ℕ) : ℝ)))⁻¹) *
        |∫ x : ℝ, iteratedDeriv r (fun t ↦ v y (θ + Real.sqrt 2 * t) * Real.exp (-t ^ 2)) x *
          normHermite (n + r) x| := by
      have h0 : (fun x : ℝ ↦ v y (θ + Real.sqrt 2 * x) * normHermite n x * Real.exp (-x ^ 2)) =
          fun x ↦ iteratedDeriv 0 (fun t ↦ v y (θ + Real.sqrt 2 * t) * Real.exp (-t ^ 2)) x *
            normHermite n x := funext fun x ↦ by rw [iteratedDeriv_zero]; ring
      dsimp only [a]; rw [h0, hibp, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    have hib_le : |∫ x : ℝ, iteratedDeriv r (fun t ↦ v y (θ + Real.sqrt 2 * t) *
          Real.exp (-t ^ 2)) x * normHermite (n + r) x| ≤
        ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * ∫ x : ℝ, G k (y, x) := by
      rw [hleib, integral_finsetSum _ hsum_int]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [integral_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only [G]
      rw [Real.norm_eq_abs, show iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x *
          (-1 : ℝ) ^ k * physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x =
          (-1 : ℝ) ^ k * (iteratedDeriv (r - k) (fun t ↦ v y (θ + Real.sqrt 2 * t)) x *
            physHermite k x * Real.exp (-x ^ 2) * normHermite (n + r) x) by ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [ha_eq]
    exact mul_le_mul hprod_le hib_le (abs_nonneg _) (by positivity)
  have hsum_int : Integrable (fun y : ℝ ↦
      cR * ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * ∫ x : ℝ, G k (y, x)) volume :=
    (integrable_finsetSum _ fun k hk ↦
      ((hterm_all k hk).2.1.integral_prod_left).const_mul (r.choose k : ℝ)).const_mul cR
  have ha_int : Integrable a volume :=
    hsum_int.mono' ha_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact ha_pt y)
  refine ⟨ha_int, ?_⟩
  have hInt_bd : (∫ y : ℝ, a y) ≤ cR *
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G k p) := by
    refine (integral_mono ha_int hsum_int ha_pt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
      ((hterm_all k hk).2.1.integral_prod_left).const_mul (r.choose k : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← integral_prod (G k) (hterm_all k hk).2.1]
  let P_r : ℝ := (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) / (Real.sqrt (n : ℝ)) ^ r
  have hsum_r : cR * ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G k p) ≤
      42 * P_r := by
    have hcR_eq : cR * ((Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) =
        P_r := by
      dsimp only [cR, P_r]
      field_simp [show (Real.sqrt 2) ^ r ≠ 0 by positivity,
        show (Real.sqrt (n : ℝ)) ^ r ≠ 0 by positivity]
    have hterm_r : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G k p) ≤
        ((Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) * 42 := by
      have h1 := Finset.sum_le_sum fun k hk ↦ (hterm_all k hk).2.2
      rw [← Finset.mul_sum] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Finset.sum_range_succ, ite_eq_left rfl]
      have hsub : ∑ k ∈ Finset.range r, (if k = r then (2 : ℝ) else
          19 * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r + 8 * (1 / 5 : ℝ) ^ r) =
          (r : ℝ) * (19 * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r + 8 * (1 / 5 : ℝ) ^ r) := by
        rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_range.mp hk).ne,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hr_one : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hsq_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hr_one]⟩
      have h58 : 19 * (r : ℝ) * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r ≤ 1 := by
        calc 19 * (r : ℝ) * Real.sqrt (r : ℝ) * (5 / 8 : ℝ) ^ r
            ≤ 1000 * (r : ℝ) ^ 2 * (5 / 8 : ℝ) ^ r := by
              have : 19 * (r : ℝ) * Real.sqrt (r : ℝ) ≤ 1000 * (r : ℝ) ^ 2 := by
                nlinarith only [hr_one, hsq_le, Real.sqrt_nonneg (r : ℝ)]
              gcongr
          _ ≤ (8 / 5 : ℝ) ^ r * (5 / 8 : ℝ) ^ r := by gcongr; exact thousand_mul_sq_le_pow r hr32
          _ = 1 := by rw [← mul_pow]; norm_num
      have h15 : 8 * (r : ℝ) * (1 / 5 : ℝ) ^ r ≤ 1 := by
        calc 8 * (r : ℝ) * (1 / 5 : ℝ) ^ r
            ≤ (5 : ℝ) ^ r * (1 / 5 : ℝ) ^ r := by gcongr; exact eight_mul_le_five_pow r (by omega)
          _ = 1 := by rw [← mul_pow]; norm_num
      rw [hsub]; linarith only [h58, h15]
    calc cR * ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (∫ p : ℝ × ℝ, G k p)
        ≤ cR * (((Real.sqrt 2) ^ r * (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) * 42) := by
          gcongr
      _ = 42 * P_r := by rw [← mul_assoc, hcR_eq]; ring
  calc (∫ y : ℝ, a y) ≤ 42 * P_r := hInt_bd.trans hsum_r
    _ ≤ 42 * (Real.exp (1 + (cLink : ℝ)) *
          Real.exp (-((Real.exp 1)⁻¹ * (n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹)))) := by gcongr
    _ = _ := by ring

end Papers.arxiv_2510_07250
