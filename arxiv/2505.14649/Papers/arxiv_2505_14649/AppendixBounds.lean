module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14649.BesselClosedForms

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Appendix Bounds for the Multilayer Bessel Interaction Functions

Sharp uniform bounds and unique maximization properties for the stray-field Bessel interaction
functions `Fvv`, `Fss`, and `Fvs` from N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, and
C. B. Muratov, *Skyrmion stacking in stray field-coupled ultrathin ferromagnetic multilayers*
(`arXiv:2505.14649`).

For `Fss` and `Fvv`, the proof follows the derivative-cascade method on the elliptic-integral
closed forms in the parameter `t = 1 - α^4 ∈ (0, 1)`. For `Fvs`, the symmetrized sum
`Fvs α 0 + Fvs α⁻¹ 0` is expressed in terms of `cosh (log α)` and `sinh (log α)`, yielding the
sharp bound `|Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2` with equality uniquely at `(1, 0)`. All results
are proved under standard Lean axioms.

## Main declarations

* `Fss_zero_lt_one`, `Fvv_zero_lt_one`, `Fss_zero_le_one`, `Fvv_zero_le_one`: sharp upper bounds
  at zero shift `lam = 0`.
* `abs_Fss_le_one`, `abs_Fvv_le_one`, `Fss_le_one_and_eq_iff`, `Fvv_le_one_and_eq_iff`,
  `lemma_Fvv_Fss`: global bounds and unique maximization of `Fvv` and `Fss` at `(1, 0)`.
* `Fvs_zero_add_inv_eq`, `Fvs_zero_add_inv_eq_hyperbolic`: rational-logarithmic and hyperbolic
  identities for `Fvs α 0 + Fvs α⁻¹ 0`.
* `Fvs_zero_add_inv_le_two`, `Fvs_zero_add_inv_lt_two`, `Fvs_zero_lt_two`, `abs_Fvs_le_two`,
  `abs_Fvs_add_inv_le_two_and_eq_iff`, `lemma_Fvs`: sharp bounds and unique maximization
  for `Fvs`.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{l:Fvvss}`: `Fss_zero_lt_one`, `Fvv_zero_lt_one`, `abs_Fss_le_one`, `abs_Fvv_le_one`,
    `Fss_le_one_and_eq_iff`, `Fvv_le_one_and_eq_iff`, `lemma_Fvv_Fss`.
  - `\label{l:Fvs}`, `\label{eq:Fvs2}`: `Fvs_zero_add_inv_eq`, `Fvs_zero_add_inv_eq_hyperbolic`,
    `Fvs_zero_lt_two`, `abs_Fvs_add_inv_le_two_and_eq_iff`, `lemma_Fvs`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2505_14649

/-! ### Complete elliptic integrals in the parameter `m = k^2` and monotonicity helpers -/

private def K_m (t : ℝ) : ℝ := TauCeti.Real.legendreK (Real.sqrt t)

private def E_m (t : ℝ) : ℝ := TauCeti.Real.legendreEc (Real.sqrt t)

private lemma K_m_zero : K_m 0 = Real.pi / 2 := by
  simp [K_m, TauCeti.Real.legendreK_zero]

private lemma E_m_zero : E_m 0 = Real.pi / 2 := by
  simp [E_m, TauCeti.Real.legendreEc_zero]

private lemma continuousOn_K_m : ContinuousOn K_m (Ico 0 1) := by
  refine TauCeti.Real.continuousOn_legendreK.comp Real.continuous_sqrt.continuousOn ?_
  intro t ht
  simp only [mem_ofPred_eq, Real.sq_sqrt ht.1]
  exact ht.2

private lemma continuousOn_E_m : ContinuousOn E_m (Ico 0 1) :=
  (TauCeti.Real.continuous_legendreEc.comp Real.continuous_sqrt).continuousOn

private lemma K_m_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < K_m t := by
  refine TauCeti.Real.legendreK_pos ?_
  rw [Real.sq_sqrt ht.1.le]
  exact ht.2

private lemma K_m_sub_E_m_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < K_m t - E_m t := by
  have hsq : (0 : ℝ) ^ 2 < (Real.sqrt t) ^ 2 := by
    rw [Real.sq_sqrt ht.1.le]; simpa using ht.1
  have hlt1 : (Real.sqrt t) ^ 2 < 1 := by
    rw [Real.sq_sqrt ht.1.le]; exact ht.2
  have hK : Real.pi / 2 < K_m t := by
    simpa [K_m, TauCeti.Real.legendreK_zero] using TauCeti.Real.legendreK_lt_of_sq_lt hsq hlt1
  have hE : E_m t < Real.pi / 2 := by
    simpa [E_m, TauCeti.Real.legendreEc_zero] using TauCeti.Real.legendreEc_lt_of_sq_lt hsq
  linarith

private lemma hasDerivAt_K_m {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt K_m ((E_m t - (1 - t) * K_m t) / (2 * t * (1 - t))) t := by
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.1.le
  have hk_lt : (Real.sqrt t) ^ 2 < 1 := hsq.symm ▸ ht.2
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hcomp := (TauCeti.Real.hasDerivAt_legendreK hk_lt).comp t (Real.hasDerivAt_sqrt ht.1.ne')
  refine hcomp.congr_deriv ?_
  dsimp only [K_m, E_m]
  rw [hsq]
  field_simp [hsqrt_pos.ne', ht.1.ne', h1t]
  rw [hsq]
  ring

private lemma hasDerivAt_E_m {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt E_m ((E_m t - K_m t) / (2 * t)) t := by
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.1.le
  have hk_lt : (Real.sqrt t) ^ 2 < 1 := hsq.symm ▸ ht.2
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hcomp := (TauCeti.Real.hasDerivAt_legendreEc hk_lt).comp t (Real.hasDerivAt_sqrt ht.1.ne')
  refine hcomp.congr_deriv ?_
  dsimp only [K_m, E_m]
  field_simp [hsqrt_pos.ne', ht.1.ne']
  rw [hsq]

private lemma pos_on_Ioo_of_hasDerivAt_pos {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Ico 0 1)) (h0 : h 0 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h' t) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h t := by
  have hmono : StrictMonoOn h (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  intro t ht
  rw [← h0]
  exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

private lemma neg_on_Ioo_of_hasDerivAt_neg {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Ico 0 1)) (h0 : h 0 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hneg : ∀ t ∈ Ioo (0 : ℝ) 1, h' t < 0) :
    ∀ t ∈ Ioo (0 : ℝ) 1, h t < 0 := by
  have hanti : StrictAntiOn h (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hcont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hd t ht).deriv]
    exact hneg t ht
  intro t ht
  rw [← h0]
  exact hanti ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

private lemma hasDerivAt_one_sub_rpow {t p : ℝ} (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p) (-p * (1 - t) ^ (p - 1)) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  refine (hsub.rpow_const (Or.inl h1t)).congr_deriv ?_
  ring

/-! ### Derivative cascade for `Fss` on `(0, 1)` -/

private def f4 (t : ℝ) : ℝ := (t - 1) * K_m t + E_m t

private def f3 (t : ℝ) : ℝ := (9 / 2) * (t - 2) * K_m t + 9 * E_m t

private def f2 (t : ℝ) : ℝ := (3 * t ^ 2 - 11 * t + 8) * K_m t + (7 * t - 8) * E_m t

private def f1 (t : ℝ) : ℝ := (3 * t ^ 2 - 16 * t + 16) * K_m t + 8 * (t - 2) * E_m t

private lemma f4_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < f4 t := by
  refine pos_on_Ioo_of_hasDerivAt_pos (h' := fun s ↦ (1 / 2) * K_m s) ?_ ?_ ?_ ?_ t ht
  · exact ((continuousOn_id.sub continuousOn_const).mul continuousOn_K_m).add continuousOn_E_m
  · simp [f4, K_m_zero, E_m_zero]
  · intro s hs
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
    refine ((h1.fun_mul (hasDerivAt_K_m hs)).fun_add (hasDerivAt_E_m hs)).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    field_simp [hs.1.ne', h1s]
    ring
  · intro s hs
    exact mul_pos (by norm_num) (K_m_pos hs)

private lemma f3_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : f3 t < 0 := by
  refine neg_on_Ioo_of_hasDerivAt_neg
    (h' := fun s ↦ -(9 / (4 * (1 - s))) * f4 s) ?_ ?_ ?_ ?_ t ht
  · exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
      continuousOn_K_m).add (continuousOn_const.mul continuousOn_E_m)
  · simp [f3, K_m_zero, E_m_zero]
  · intro s hs
    have h1 : HasDerivAt (fun x : ℝ ↦ (9 / 2 : ℝ) * (x - 2)) (9 / 2) s := by
      simpa using ((hasDerivAt_id s).sub_const (2 : ℝ)).const_mul (9 / 2 : ℝ)
    refine ((h1.fun_mul (hasDerivAt_K_m hs)).fun_add
      ((hasDerivAt_E_m hs).const_mul (9 : ℝ))).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    dsimp only [f4]
    field_simp [hs.1.ne', h1s]
    ring
  · intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hpos : 0 < 9 / (4 * (1 - s)) * f4 s := mul_pos (by positivity) (f4_pos hs)
    linarith

private lemma f2_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : f2 t < 0 := by
  refine neg_on_Ioo_of_hasDerivAt_neg (h' := f3) ?_ ?_ ?_ (fun s hs ↦ f3_neg hs) t ht
  · exact ((((continuousOn_const.mul (continuousOn_pow 2)).sub
      (continuousOn_const.mul continuousOn_id)).add continuousOn_const).mul continuousOn_K_m).add
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_E_m)
  · simp [f2, K_m_zero, E_m_zero]
  · intro s hs
    have hp1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 11 * x + 8) (6 * s - 11) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun x : ℝ ↦ (11 : ℝ) * x) 11 s := by
        simpa using (hasDerivAt_id s).const_mul (11 : ℝ)
      exact (((hsq.const_mul 3).fun_sub hlin).add_const 8).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ 7 * x - 8) 7 s := by
      simpa using ((hasDerivAt_id s).const_mul (7 : ℝ)).sub_const (8 : ℝ)
    refine ((hp1.fun_mul (hasDerivAt_K_m hs)).fun_add
      (hp2.fun_mul (hasDerivAt_E_m hs))).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    dsimp only [f3]
    field_simp [hs.1.ne', h1s]
    ring

private lemma f1_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < f1 t := by
  refine pos_on_Ioo_of_hasDerivAt_pos (h' := fun s ↦ -(3 / (2 * (1 - s))) * f2 s) ?_ ?_ ?_ ?_ t ht
  · exact ((((continuousOn_const.mul (continuousOn_pow 2)).sub
      (continuousOn_const.mul continuousOn_id)).add continuousOn_const).mul continuousOn_K_m).add
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul continuousOn_E_m)
  · simp [f1, K_m_zero, E_m_zero]; ring
  · intro s hs
    have hp1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 16 * x + 16) (6 * s - 16) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun x : ℝ ↦ (16 : ℝ) * x) 16 s := by
        simpa using (hasDerivAt_id s).const_mul (16 : ℝ)
      exact (((hsq.const_mul 3).fun_sub hlin).add_const 16).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ (8 : ℝ) * (x - 2)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const (2 : ℝ)).const_mul (8 : ℝ)
    refine ((hp1.fun_mul (hasDerivAt_K_m hs)).fun_add
      (hp2.fun_mul (hasDerivAt_E_m hs))).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    dsimp only [f2]
    field_simp [hs.1.ne', h1s]
    ring
  · intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hneg : f2 s < 0 := f2_neg hs
    have hcoeff : 0 < 3 / (2 * (1 - s)) := by positivity
    nlinarith

private lemma Fss_zero_lt_one_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : Fss α 0 < 1 := by
  let f : ℝ → ℝ := fun t ↦ Fss ((1 - t) ^ (1 / 4 : ℝ)) 0
  let h : ℝ → ℝ := fun t ↦
    16 * (1 - t) ^ (3 / 4 : ℝ) * ((2 - t) * K_m t - 2 * E_m t) / (Real.pi * t ^ 2)
  have hf_eq : ∀ t ∈ Ioo (0 : ℝ) 1, f t = h t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    set a : ℝ := (1 - t) ^ (1 / 4 : ℝ)
    have ha0 : 0 < a := Real.rpow_pos_of_pos h1t _
    have ha1 : a < 1 := Real.rpow_lt_one h1t.le (by linarith [ht.1]) (by norm_num)
    have ha4 : a ^ 4 = 1 - t := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
      norm_num
    have ha3 : a ^ 3 = (1 - t) ^ (3 / 4 : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
      norm_num
    have h1ma4 : 1 - a ^ 4 = t := by linarith
    have ha4p1 : a ^ 4 + 1 = 2 - t := by linarith
    have ha4m1_sq : (a ^ 4 - 1) ^ 2 = t ^ 2 := by
      rw [show a ^ 4 - 1 = -t by linarith]; ring
    dsimp only [f, h, K_m, E_m]
    rw [Fss_zero_eq_elliptic ha0 ha1, ha3, h1ma4, ha4p1, ha4m1_sq]
  have hf_cont : ContinuousOn f (Ico 0 1) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ ((1 - t) ^ (1 / 4 : ℝ), (0 : ℝ))) (Ico 0 1) := by
      refine ContinuousOn.prodMk ?_ continuousOn_const
      exact (continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne'
    refine continuousOn_Fss.comp hmap ?_
    intro t ht
    exact ⟨Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _, trivial⟩
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (-(4 / (Real.pi * t ^ 3 * (1 - t) ^ (1 / 4 : ℝ))) * f1 t) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ha_pos : 0 < (1 - t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1t _
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (3 / 4 : ℝ))
        (-(3 / 4) * (1 - t) ^ ((3 / 4 : ℝ) - 1)) t := hasDerivAt_one_sub_rpow ht.2
    have h2mt : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    have hbra := (h2mt.fun_mul (hasDerivAt_K_m ht)).fun_sub
      ((hasDerivAt_E_m ht).const_mul (2 : ℝ))
    have hnum := (hpow.const_mul (16 : ℝ)).fun_mul hbra
    have hden : HasDerivAt (fun x : ℝ ↦ Real.pi * x ^ 2) (Real.pi * (2 * t)) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hsq.const_mul Real.pi
    have hdiv := hnum.fun_div hden (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 ht.1.ne'))
    have hhd : HasDerivAt h (-(4 / (Real.pi * t ^ 3 * (1 - t) ^ (1 / 4 : ℝ))) * f1 t) t := by
      refine hdiv.congr_deriv ?_
      have hr34 : (1 - t) ^ (3 / 4 : ℝ) = (1 - t) / (1 - t) ^ (1 / 4 : ℝ) := by
        rw [eq_div_iff ha_pos.ne', ← Real.rpow_add h1t]; norm_num
      have hrm14 : (1 - t) ^ ((3 / 4 : ℝ) - 1) = ((1 - t) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num, Real.rpow_neg h1t.le]
      rw [hr34, hrm14]
      dsimp only [f1]
      field_simp [Real.pi_pos.ne', ht.1.ne', h1t.ne', ha_pos.ne']
      ring
    exact hhd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hf_eq)
  have hf_anti : StrictAntiOn f (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hf_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hf_deriv t ht).deriv]
    have hpos : 0 < 4 / (Real.pi * t ^ 3 * (1 - t) ^ (1 / 4 : ℝ)) * f1 t :=
      mul_pos (div_pos (by norm_num) (mul_pos (mul_pos Real.pi_pos (pow_pos ht.1 3))
        (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))) (f1_pos ht)
    linarith
  set t₀ : ℝ := 1 - α ^ 4
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by norm_num)), ?_⟩
    dsimp only [t₀]; linarith [pow_pos hα0 4]
  have hft₀ : f t₀ = Fss α 0 := by
    dsimp only [f, t₀]
    rw [show 1 - (1 - α ^ 4) = α ^ 4 by ring, ← Real.rpow_natCast α 4,
      ← Real.rpow_mul hα0.le]
    norm_num
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    simp [Fss_one_zero]
  rw [← hft₀, ← hf0]
  exact hf_anti ⟨le_rfl, zero_lt_one⟩ ⟨ht₀_mem.1.le, ht₀_mem.2⟩ ht₀_mem.1

/-! ### Derivative cascade for `Fvv` on `(0, 1)` -/

private def g3 (t : ℝ) : ℝ := -(2 * (1 - t) * K_m t + (t - 2) * E_m t)

private def g2 (t : ℝ) : ℝ := -((8 - 5 * t) * K_m t + (t - 8) * E_m t)

private def g1 (t : ℝ) : ℝ := 8 * (t ^ 2 - 3 * t + 2) * K_m t - (t ^ 2 - 16 * t + 16) * E_m t

private lemma g3_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < g3 t := by
  refine pos_on_Ioo_of_hasDerivAt_pos (h' := fun s ↦ (3 / 2) * (K_m s - E_m s)) ?_ ?_ ?_ ?_ t ht
  · exact (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      continuousOn_K_m).add ((continuousOn_id.sub continuousOn_const).mul continuousOn_E_m)).neg
  · simp [g3, K_m_zero, E_m_zero]
  · intro s hs
    have hp1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * (1 - x)) (-2) s := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      simpa using hsub.const_mul (2 : ℝ)
    have hp2 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (2 : ℝ)
    refine (((hp1.fun_mul (hasDerivAt_K_m hs)).fun_add
      (hp2.fun_mul (hasDerivAt_E_m hs))).neg).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    field_simp [hs.1.ne', h1s]
    ring
  · intro s hs
    exact mul_pos (by norm_num) (K_m_sub_E_m_pos hs)

private lemma g2_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : g2 t < 0 := by
  refine neg_on_Ioo_of_hasDerivAt_neg (h' := fun s ↦ 3 / (2 * (s - 1)) * g3 s) ?_ ?_ ?_ ?_ t ht
  · exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      continuousOn_K_m).add ((continuousOn_id.sub continuousOn_const).mul continuousOn_E_m)).neg
  · simp [g2, K_m_zero, E_m_zero]
  · intro s hs
    have hp1 : HasDerivAt (fun x : ℝ ↦ 8 - 5 * x) (-5) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (5 : ℝ) * x) 5 s := by
        simpa using (hasDerivAt_id s).const_mul (5 : ℝ)
      simpa using (hasDerivAt_const s (8 : ℝ)).fun_sub hlin
    have hp2 : HasDerivAt (fun x : ℝ ↦ x - 8) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (8 : ℝ)
    refine (((hp1.fun_mul (hasDerivAt_K_m hs)).fun_add
      (hp2.fun_mul (hasDerivAt_E_m hs))).neg).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hs1 : s - 1 ≠ 0 := by linarith [hs.2]
    dsimp only [g3]
    field_simp [hs.1.ne', h1s, hs1]
    ring
  · intro s hs
    have hcoeff : 3 / (2 * (s - 1)) < 0 :=
      div_neg_of_pos_of_neg (by norm_num) (by linarith [hs.2])
    exact mul_neg_of_neg_of_pos hcoeff (g3_pos hs)

private lemma g1_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : g1 t < 0 := by
  refine neg_on_Ioo_of_hasDerivAt_neg (h' := fun s ↦ (5 / 2) * g2 s) ?_ ?_ ?_ ?_ t ht
  · exact ((continuousOn_const.mul (((continuousOn_pow 2).sub
      (continuousOn_const.mul continuousOn_id)).add continuousOn_const)).mul continuousOn_K_m).sub
      ((((continuousOn_pow 2).sub (continuousOn_const.mul continuousOn_id)).add
      continuousOn_const).mul continuousOn_E_m)
  · simp [g1, K_m_zero, E_m_zero]; ring
  · intro s hs
    have hp1 : HasDerivAt (fun x : ℝ ↦ 8 * (x ^ 2 - 3 * x + 2)) (8 * (2 * s - 3)) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun x : ℝ ↦ (3 : ℝ) * x) 3 s := by
        simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
      exact (((hsq.fun_sub hlin).add_const 2).const_mul 8).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 16 * x + 16) (2 * s - 16) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun x : ℝ ↦ (16 : ℝ) * x) 16 s := by
        simpa using (hasDerivAt_id s).const_mul (16 : ℝ)
      exact ((hsq.fun_sub hlin).add_const 16).congr_deriv (by ring)
    refine ((hp1.fun_mul (hasDerivAt_K_m hs)).fun_sub
      (hp2.fun_mul (hasDerivAt_E_m hs))).congr_deriv ?_
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    dsimp only [g2]
    field_simp [hs.1.ne', h1s]
    ring
  · intro s hs
    exact mul_neg_of_pos_of_neg (by norm_num) (g2_neg hs)

private lemma Fvv_zero_lt_one_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : Fvv α 0 < 1 := by
  let g : ℝ → ℝ := fun t ↦ Fvv ((1 - t) ^ (1 / 4 : ℝ)) 0
  let h : ℝ → ℝ := fun t ↦
    16 * (1 - t) ^ (1 / 4 : ℝ) * ((2 - t) * E_m t - 2 * (1 - t) * K_m t) / (3 * Real.pi * t ^ 2)
  have hg_eq : ∀ t ∈ Ioo (0 : ℝ) 1, g t = h t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    set a : ℝ := (1 - t) ^ (1 / 4 : ℝ)
    have ha0 : 0 < a := Real.rpow_pos_of_pos h1t _
    have ha1 : a < 1 := Real.rpow_lt_one h1t.le (by linarith [ht.1]) (by norm_num)
    have ha4 : a ^ 4 = 1 - t := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
      norm_num
    have h1ma4 : 1 - a ^ 4 = t := by linarith
    have ha4p1 : a ^ 4 + 1 = 2 - t := by linarith
    have ha4m1_sq : (a ^ 4 - 1) ^ 2 = t ^ 2 := by
      rw [show a ^ 4 - 1 = -t by linarith]; ring
    dsimp only [g, h, K_m, E_m]
    rw [Fvv_zero_eq_elliptic ha0 ha1, h1ma4, ha4p1, ha4m1_sq, ha4]
  have hg_cont : ContinuousOn g (Ico 0 1) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ ((1 - t) ^ (1 / 4 : ℝ), (0 : ℝ))) (Ico 0 1) := by
      refine ContinuousOn.prodMk ?_ continuousOn_const
      exact (continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne'
    refine continuousOn_Fvv.comp hmap ?_
    intro t ht
    exact ⟨Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _, trivial⟩
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (4 / (3 * Real.pi * t ^ 3 * (1 - t) ^ (3 / 4 : ℝ)) * g1 t) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hb_pos : 0 < (1 - t) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h1t _
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 / 4 : ℝ))
        (-(1 / 4) * (1 - t) ^ ((1 / 4 : ℝ) - 1)) t := hasDerivAt_one_sub_rpow ht.2
    have h2mt : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    have h21mt : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * (1 - x)) (-2) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      simpa using hsub.const_mul (2 : ℝ)
    have hbra := (h2mt.fun_mul (hasDerivAt_E_m ht)).fun_sub (h21mt.fun_mul (hasDerivAt_K_m ht))
    have hnum := (hpow.const_mul (16 : ℝ)).fun_mul hbra
    have hden : HasDerivAt (fun x : ℝ ↦ 3 * Real.pi * x ^ 2) (3 * Real.pi * (2 * t)) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hsq.const_mul (3 * Real.pi)
    have hdiv := hnum.fun_div hden
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (pow_ne_zero 2 ht.1.ne'))
    have hhd : HasDerivAt h (4 / (3 * Real.pi * t ^ 3 * (1 - t) ^ (3 / 4 : ℝ)) * g1 t) t := by
      refine hdiv.congr_deriv ?_
      have hr14 : (1 - t) ^ (1 / 4 : ℝ) = (1 - t) / (1 - t) ^ (3 / 4 : ℝ) := by
        rw [eq_div_iff hb_pos.ne', ← Real.rpow_add h1t]; norm_num
      have hrm34 : (1 - t) ^ ((1 / 4 : ℝ) - 1) = ((1 - t) ^ (3 / 4 : ℝ))⁻¹ := by
        rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num, Real.rpow_neg h1t.le]
      rw [hr14, hrm34]
      dsimp only [g1]
      field_simp [Real.pi_pos.ne', ht.1.ne', h1t.ne', hb_pos.ne']
      ring
    exact hhd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hg_eq)
  have hg_anti : StrictAntiOn g (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hg_deriv t ht).deriv]
    have hcoeff : 0 < 4 / (3 * Real.pi * t ^ 3 * (1 - t) ^ (3 / 4 : ℝ)) := by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hpow : 0 < (1 - t) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h1t _
      have ht3 : 0 < t ^ 3 := pow_pos ht.1 3
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    exact mul_neg_of_pos_of_neg hcoeff (g1_neg ht)
  set t₀ : ℝ := 1 - α ^ 4
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by norm_num)), ?_⟩
    dsimp only [t₀]; linarith [pow_pos hα0 4]
  have hgt₀ : g t₀ = Fvv α 0 := by
    dsimp only [g, t₀]
    rw [show 1 - (1 - α ^ 4) = α ^ 4 by ring, ← Real.rpow_natCast α 4,
      ← Real.rpow_mul hα0.le]
    norm_num
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    simp [Fvv_one_zero]
  rw [← hgt₀, ← hg0]
  exact hg_anti ⟨le_rfl, zero_lt_one⟩ ⟨ht₀_mem.1.le, ht₀_mem.2⟩ ht₀_mem.1

/-! ### Exported bounds for `Fss` and `Fvv` -/

/-- Strict upper bound `Fss α 0 < 1` for all `α > 0` with `α ≠ 1`. -/
theorem Fss_zero_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : Fss α 0 < 1 := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact Fss_zero_lt_one_of_Ioo hα0 hlt
  · rw [← Fss_inv]
    exact Fss_zero_lt_one_of_Ioo (inv_pos.mpr hα0) (inv_lt_one_of_one_lt₀ hgt)

/-- Strict upper bound `Fvv α 0 < 1` for all `α > 0` with `α ≠ 1`. -/
theorem Fvv_zero_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : Fvv α 0 < 1 := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact Fvv_zero_lt_one_of_Ioo hα0 hlt
  · rw [← Fvv_inv]
    exact Fvv_zero_lt_one_of_Ioo (inv_pos.mpr hα0) (inv_lt_one_of_one_lt₀ hgt)

/-- Non-strict upper bound `Fss α 0 ≤ 1` for all `α > 0`. -/
theorem Fss_zero_le_one {α : ℝ} (hα : 0 < α) : Fss α 0 ≤ 1 := by
  rcases eq_or_ne α 1 with rfl | hne
  · exact Fss_one_zero.le
  · exact (Fss_zero_lt_one hα hne).le

/-- Non-strict upper bound `Fvv α 0 ≤ 1` for all `α > 0`. -/
theorem Fvv_zero_le_one {α : ℝ} (hα : 0 < α) : Fvv α 0 ≤ 1 := by
  rcases eq_or_ne α 1 with rfl | hne
  · exact Fvv_one_zero.le
  · exact (Fvv_zero_lt_one hα hne).le

/-- Global uniform bound `|Fss α lam| ≤ 1` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fss_le_one {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fss α lam| ≤ 1 :=
  (abs_Fss_le_zero hα lam).trans (Fss_zero_le_one hα)

/-- Global uniform bound `|Fvv α lam| ≤ 1` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fvv_le_one {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fvv α lam| ≤ 1 :=
  (abs_Fvv_le_zero hα lam).trans (Fvv_zero_le_one hα)

/-- Global upper bound and unique maximization at `(1, 0)` for `Fss` on `(0, ∞) × [0, ∞)`. -/
theorem Fss_le_one_and_eq_iff {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Fss α lam ≤ 1 ∧ (Fss α lam = 1 ↔ α = 1 ∧ lam = 0) := by
  refine ⟨(le_abs_self _).trans (abs_Fss_le_one hα lam), ?_⟩
  constructor
  · intro heq
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · refine ⟨?_, rfl⟩
      by_contra hα1
      linarith [Fss_zero_lt_one hα hα1]
    · exfalso
      have hlt : Fss α lam < 1 :=
        ((le_abs_self _).trans_lt (abs_Fss_lt_zero hα hlam_pos.ne')).trans_le (Fss_zero_le_one hα)
      linarith
  · rintro ⟨rfl, rfl⟩
    exact Fss_one_zero

/-- Global upper bound and unique maximization at `(1, 0)` for `Fvv` on `(0, ∞) × [0, ∞)`. -/
theorem Fvv_le_one_and_eq_iff {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Fvv α lam ≤ 1 ∧ (Fvv α lam = 1 ↔ α = 1 ∧ lam = 0) := by
  refine ⟨(le_abs_self _).trans (abs_Fvv_le_one hα lam), ?_⟩
  constructor
  · intro heq
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · refine ⟨?_, rfl⟩
      by_contra hα1
      linarith [Fvv_zero_lt_one hα hα1]
    · exfalso
      have hlt : Fvv α lam < 1 :=
        ((le_abs_self _).trans_lt (abs_Fvv_lt_zero hα hlam_pos.ne')).trans_le (Fvv_zero_le_one hα)
      linarith
  · rintro ⟨rfl, rfl⟩
    exact Fvv_one_zero

/-- Positivity on `(0, 1)`, shift dominance, and unique maximization at `(1, 0)` with maximum
value `1` for `Fvv` and `Fss`. -/
theorem lemma_Fvv_Fss :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 < Fvv α 0 ∧ Fvv α 0 < 1 ∧ 0 < Fss α 0 ∧ Fss α 0 < 1) ∧
    (∀ α > 0, ∀ lam ≥ 0,
      |Fvv α lam| ≤ Fvv α 0 ∧ |Fss α lam| ≤ Fss α 0 ∧
      Fvv α lam ≤ 1 ∧ (Fvv α lam = 1 ↔ α = 1 ∧ lam = 0) ∧
      Fss α lam ≤ 1 ∧ (Fss α lam = 1 ↔ α = 1 ∧ lam = 0)) := by
  refine ⟨fun α hα ↦ ⟨Fvv_zero_pos hα.1, Fvv_zero_lt_one hα.1 hα.2.ne,
    Fss_zero_pos hα.1, Fss_zero_lt_one hα.1 hα.2.ne⟩, fun α hα lam hlam ↦ ?_⟩
  have hvv := Fvv_le_one_and_eq_iff hα hlam
  have hss := Fss_le_one_and_eq_iff hα hlam
  exact ⟨abs_Fvv_le_zero hα lam, abs_Fss_le_zero hα lam, hvv.1, hvv.2, hss.1, hss.2⟩

/-! ### Exact hyperbolic identity and sharp bounds for `Fvs` -/

private lemma pow_four_sub_one_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : α ^ 4 - 1 ≠ 0 := by
  intro h
  have hsq : α ^ 2 = 1 := by nlinarith [sq_nonneg (α ^ 2 - 1), sq_nonneg α]
  have hfac : (α - 1) * (α + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact hα1 (by linarith)
  · linarith

/-- Rational-logarithmic closed form for the symmetrized sum `Fvs α 0 + Fvs α⁻¹ 0` when
`α > 0` and `α ≠ 1`. -/
theorem Fvs_zero_add_inv_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Fvs α 0 + Fvs α⁻¹ 0 =
      2 * α * (α ^ 2 - 1) * (α ^ 4 + 4 * α ^ 2 * Real.log α - 1) / (α ^ 4 - 1) ^ 2 := by
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
  have hinv_ne : α⁻¹ ≠ 1 := fun h ↦ hα1 (by simpa using congrArg Inv.inv h)
  have hα4_ne : α ^ 4 - 1 ≠ 0 := pow_four_sub_one_ne_zero hα0 hα1
  have hinv4 : α⁻¹ ^ 4 - 1 = -(α ^ 4 - 1) / α ^ 4 := by
    field_simp [hα0.ne']
    ring
  rw [Fvs_zero_eq_closed hα0 hα1, Fvs_zero_eq_closed hinv_pos hinv_ne, Real.log_inv, hinv4]
  field_simp [hα0.ne', hα4_ne]
  ring

/-- Hyperbolic closed form for `Fvs α 0 + Fvs α⁻¹ 0` in terms of `ω = log α` for `α > 0`,
`α ≠ 1`. -/
theorem Fvs_zero_add_inv_eq_hyperbolic {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Fvs α 0 + Fvs α⁻¹ 0 =
      (Real.cosh (Real.log α))⁻¹ *
        (1 + Real.log α * (Real.cosh (Real.log α))⁻¹ * (Real.sinh (Real.log α))⁻¹) := by
  rw [Fvs_zero_add_inv_eq hα0 hα1]
  have hcosh : Real.cosh (Real.log α) = (α ^ 2 + 1) / (2 * α) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hα0]
    field_simp [hα0.ne']
  have hsinh : Real.sinh (Real.log α) = (α ^ 2 - 1) / (2 * α) := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hα0]
    field_simp [hα0.ne']
  have hα4_ne : α ^ 4 - 1 ≠ 0 := pow_four_sub_one_ne_zero hα0 hα1
  have hα2_sub : α ^ 2 - 1 ≠ 0 := fun h ↦ hα4_ne (by linear_combination (α ^ 2 + 1) * h)
  have hα2_add : α ^ 2 + 1 ≠ 0 := by positivity
  rw [hcosh, hsinh]
  field_simp [hα0.ne', hα4_ne, hα2_sub, hα2_add]
  ring

private lemma one_lt_cosh_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) : 1 < Real.cosh ω := by
  rw [Real.cosh_eq]
  have h1 : 1 + ω < Real.exp ω := by linarith [Real.add_one_lt_exp hω]
  have h2 : 1 - ω < Real.exp (-ω) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hω)]
  linarith

private lemma self_lt_sinh_of_pos {ω : ℝ} (hω : 0 < ω) : ω < Real.sinh ω := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ Real.sinh x - x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id x)
    rw [hd.deriv]
    linarith [one_lt_cosh_of_ne_zero (ne_of_gt hx)]
  have hlt := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hω.le hω
  simp only [Real.sinh_zero, sub_self] at hlt
  linarith

private lemma hyperbolic_bound_of_pos {ω : ℝ} (hω : 0 < ω) :
    (Real.cosh ω)⁻¹ * (1 + ω * (Real.cosh ω)⁻¹ * (Real.sinh ω)⁻¹) < 2 := by
  have hcosh : 1 < Real.cosh ω := one_lt_cosh_of_ne_zero hω.ne'
  have hsinh : ω < Real.sinh ω := self_lt_sinh_of_pos hω
  have hcosh_pos : 0 < Real.cosh ω := zero_lt_one.trans hcosh
  have hsinh_pos : 0 < Real.sinh ω := hω.trans hsinh
  have hden_pos : 0 < Real.sinh ω * Real.cosh ω ^ 2 := by positivity
  have hrewrite :
      (Real.cosh ω)⁻¹ * (1 + ω * (Real.cosh ω)⁻¹ * (Real.sinh ω)⁻¹) =
        (Real.sinh ω * Real.cosh ω + ω) / (Real.sinh ω * Real.cosh ω ^ 2) := by
    field_simp [hcosh_pos.ne', hsinh_pos.ne']
  rw [hrewrite, div_lt_iff₀ hden_pos]
  have hfac : 1 < Real.cosh ω * (2 * Real.cosh ω - 1) := by nlinarith
  nlinarith

private lemma hyperbolic_bound_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    (Real.cosh ω)⁻¹ * (1 + ω * (Real.cosh ω)⁻¹ * (Real.sinh ω)⁻¹) < 2 := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have h := hyperbolic_bound_of_pos (neg_pos.mpr hneg)
    simpa [Real.cosh_neg, Real.sinh_neg, inv_neg, mul_neg, neg_mul] using h
  · exact hyperbolic_bound_of_pos hpos

/-- Strict upper bound `Fvs α 0 + Fvs α⁻¹ 0 < 2` for all `α > 0` with `α ≠ 1`. -/
theorem Fvs_zero_add_inv_lt_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Fvs α 0 + Fvs α⁻¹ 0 < 2 := by
  rw [Fvs_zero_add_inv_eq_hyperbolic hα0 hα1]
  have hlog_ne : Real.log α ≠ 0 := by
    intro h
    exact hα1 (by rw [← Real.exp_log hα0, h, Real.exp_zero])
  exact hyperbolic_bound_of_ne_zero hlog_ne

/-- Non-strict upper bound `Fvs α 0 + Fvs α⁻¹ 0 ≤ 2` for all `α > 0`. -/
theorem Fvs_zero_add_inv_le_two {α : ℝ} (hα : 0 < α) : Fvs α 0 + Fvs α⁻¹ 0 ≤ 2 := by
  rcases eq_or_ne α 1 with rfl | hne
  · norm_num [Fvs_one_zero]
  · exact (Fvs_zero_add_inv_lt_two hα hne).le

/-- Strict upper bound `Fvs α 0 < 2` for all `α > 0`. -/
theorem Fvs_zero_lt_two {α : ℝ} (hα : 0 < α) : Fvs α 0 < 2 := by
  linarith [Fvs_zero_add_inv_le_two hα, Fvs_zero_pos (inv_pos.mpr hα)]

/-- Global uniform bound `|Fvs α lam| ≤ 2` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fvs_le_two {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fvs α lam| ≤ 2 :=
  (abs_Fvs_le_zero hα lam).trans (Fvs_zero_lt_two hα).le

/-- Sharp symmetrized bound `|Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2` with equality uniquely at `(1, 0)`
for `α > 0` and `lam ≥ 0`. -/
theorem abs_Fvs_add_inv_le_two_and_eq_iff {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    |Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2 ∧ (|Fvs α lam| + |Fvs α⁻¹ lam| = 2 ↔ α = 1 ∧ lam = 0) := by
  have hle : |Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2 :=
    (add_le_add (abs_Fvs_le_zero hα lam) (abs_Fvs_le_zero (inv_pos.mpr hα) lam)).trans
      (Fvs_zero_add_inv_le_two hα)
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · refine ⟨?_, rfl⟩
      rw [abs_of_pos (Fvs_zero_pos hα), abs_of_pos (Fvs_zero_pos (inv_pos.mpr hα))] at heq
      by_contra hα1
      linarith [Fvs_zero_add_inv_lt_two hα hα1]
    · exfalso
      have hlt : |Fvs α lam| + |Fvs α⁻¹ lam| < 2 :=
        (add_lt_add_of_lt_of_le (abs_Fvs_lt_zero hα hlam_pos.ne')
          (abs_Fvs_le_zero (inv_pos.mpr hα) lam)).trans_le (Fvs_zero_add_inv_le_two hα)
      linarith
  · rintro ⟨rfl, rfl⟩
    norm_num [Fvs_one_zero]

/-- Positivity, uniform upper bound, shift dominance, and sharp symmetrized bound with unique
equality at `(1, 0)` for `Fvs`. -/
theorem lemma_Fvs :
    (∀ α > 0, 0 < Fvs α 0 ∧ Fvs α 0 ≤ 2) ∧
    (∀ α > 0, ∀ lam ≥ 0,
      |Fvs α lam| ≤ Fvs α 0 ∧
      |Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2 ∧
      (|Fvs α lam| + |Fvs α⁻¹ lam| = 2 ↔ α = 1 ∧ lam = 0)) := by
  refine ⟨fun α hα ↦ ⟨Fvs_zero_pos hα, (Fvs_zero_lt_two hα).le⟩, fun α hα lam hlam ↦ ?_⟩
  have hsum := abs_Fvs_add_inv_le_two_and_eq_iff hα hlam
  exact ⟨abs_Fvs_le_zero hα lam, hsum.1, hsum.2⟩

end Papers.arxiv_2505_14649
