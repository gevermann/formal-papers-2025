module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Leppälä, "On raw moments of the
   binomial distribution", arXiv:2504.05766, https://arxiv.org/abs/2504.05766. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05766.SaddleChi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Optimization of the Log-Asymptote Profile `ψ(τ)`

This module establishes the calculus and optimization properties of the log-asymptote profile
`psiLog β p τ` and its exponential `psiExp β p τ` on `(0, min 1 β)` (`moments.tex:93-99`,
`207-226`, `243-254`), using standard Lean axioms:
- Exact derivative `hasDerivAt_psiLog` and `hasDerivAt_psiExp`, plus continuity on `(0, min 1 β)`.
- Strict antitonicity of the derivative `psiLogDeriv_strictAntiOn`.
- Domain and Lambert-W identities for `optChi β p` and `optTau β p`, showing
  `optTau β p ∈ (0, min 1 β)`, `saddleChi (optTau β p) = optChi β p`, and vanishing of the
  derivative at `optTau β p`.
- Strict global maximality of `psiLog` and `psiExp` at `optTau β p`.
- Exact evaluation `Real.exp (psiLog β p (optTau β p)) = optPsi β p`, together with the ratio
  `literalPsi β p = (Real.exp 1 / p ^ optTau β p) * optPsi β p` and strict inequality
  `optPsi β p < literalPsi β p`.
- Uniform derivative bound `exists_deriv_psiExp_bound` on compact subintervals
  `[δ, (1 - δ) * min 1 β]` for the ziggurat lower bound.
-/

namespace Papers.arxiv_2504_05766

public section

/-! ## Derivatives and continuity of `psiLog` and `psiExp` -/

/-- Exact derivative of the log-asymptote profile `psiLog β p` on `(0, min 1 β)`. -/
lemma hasDerivAt_psiLog {β p τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < min 1 β) :
    HasDerivAt (psiLog β p)
      (saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p) τ := by
  have hτ1 : τ < 1 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτβ : τ < β := lt_of_lt_of_le hτ (min_le_right _ _)
  have hβ0 : 0 < β := lt_trans hτ0 hτβ
  have hβτ : 0 < β - τ := sub_pos.mpr hτβ
  have hχpos : 0 < saddleChi τ := saddleChi_pos hτ0 hτ1
  have hEpos : 0 < Real.exp (saddleChi τ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hχpos)
  have hId : Real.exp (saddleChi τ) - 1 = τ * saddleChi τ * Real.exp (saddleChi τ) :=
    saddleChi_exp_sub_one_eq hτ0 hτ1
  set d : ℝ := deriv saddleChi τ
  have hdχ : HasDerivAt saddleChi d τ := (differentiableAt_saddleChi hτ0 hτ1).hasDerivAt
  -- Term 1: `t ↦ t * log (exp (saddleChi t) - 1)`
  have hd_exp_sub :
      HasDerivAt (fun t ↦ Real.exp (saddleChi t) - 1) (Real.exp (saddleChi τ) * d) τ := by
    simpa using ((Real.hasDerivAt_exp (saddleChi τ)).comp τ hdχ).sub_const 1
  have hd_log_exp :
      HasDerivAt (fun t ↦ Real.log (Real.exp (saddleChi t) - 1))
        (Real.exp (saddleChi τ) * d / (Real.exp (saddleChi τ) - 1)) τ :=
    hd_exp_sub.log hEpos.ne'
  have hd1 :
      HasDerivAt (fun t ↦ t * Real.log (Real.exp (saddleChi t) - 1))
        (1 * Real.log (Real.exp (saddleChi τ) - 1) +
          τ * (Real.exp (saddleChi τ) * d / (Real.exp (saddleChi τ) - 1))) τ :=
    (hasDerivAt_id' τ).mul hd_log_exp
  -- Term 2: `t ↦ log (saddleChi t)`
  have hd2 : HasDerivAt (fun t ↦ Real.log (saddleChi t)) (d / saddleChi τ) τ :=
    hdχ.log hχpos.ne'
  -- Term 3: `t ↦ t * log (β / t - 1)`
  have hdiv_pos : 0 < β / τ - 1 := by
    rw [sub_pos, one_lt_div hτ0]
    exact hτβ
  have hd_div_sub : HasDerivAt (fun t ↦ β / t - 1) (-β / τ ^ 2) τ := by
    have hq := (hasDerivAt_const τ β).div (hasDerivAt_id' τ) hτ0.ne'
    convert hq.sub_const 1 using 1
    ring
  have hd_log_div :
      HasDerivAt (fun t ↦ Real.log (β / t - 1)) ((-β / τ ^ 2) / (β / τ - 1)) τ :=
    hd_div_sub.log hdiv_pos.ne'
  have hd3 :
      HasDerivAt (fun t ↦ t * Real.log (β / t - 1))
        (1 * Real.log (β / τ - 1) + τ * ((-β / τ ^ 2) / (β / τ - 1))) τ :=
    (hasDerivAt_id' τ).mul hd_log_div
  -- Term 4: `t ↦ β * log (1 - t / β)`
  have hone_sub_pos : 0 < 1 - τ / β := by
    rw [sub_pos, div_lt_one hβ0]
    exact hτβ
  have hd_one_sub : HasDerivAt (fun t ↦ 1 - t / β) (-1 / β) τ := by
    have hq := (hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id' τ).div_const β)
    convert hq using 1
    ring
  have hd_log_one_sub :
      HasDerivAt (fun t ↦ Real.log (1 - t / β)) ((-1 / β) / (1 - τ / β)) τ :=
    hd_one_sub.log hone_sub_pos.ne'
  have hd4 :
      HasDerivAt (fun t ↦ β * Real.log (1 - t / β)) (β * ((-1 / β) / (1 - τ / β))) τ :=
    hd_log_one_sub.const_mul β
  -- Term 5: `t ↦ t * log p`
  have hd5 : HasDerivAt (fun t ↦ t * Real.log p) (Real.log p) τ := by
    simpa using (hasDerivAt_id' τ).mul_const (Real.log p)
  -- Combine all terms
  have hfun :
      psiLog β p = fun t ↦
        t * Real.log (Real.exp (saddleChi t) - 1) - Real.log (saddleChi t) +
          t * Real.log (β / t - 1) - β * Real.log (1 - t / β) + t * Real.log p - 1 := by
    ext t
    exact psiLog_def β p t
  rw [hfun]
  have hcomb := ((((hd1.sub hd2).add hd3).sub hd4).add hd5).sub_const 1
  refine hcomb.congr_deriv ?_
  -- Cancellation 1: `τ * (exp χ * d / (exp χ - 1)) - d / χ = 0`
  have hcancel1 :
      τ * (Real.exp (saddleChi τ) * d / (Real.exp (saddleChi τ) - 1)) - d / saddleChi τ = 0 := by
    rw [hId]
    have hτne : τ ≠ 0 := hτ0.ne'
    have hχne : saddleChi τ ≠ 0 := hχpos.ne'
    have hExpne : Real.exp (saddleChi τ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  -- Cancellation 2: `τ * ((-β / τ^2) / (β / τ - 1)) - β * ((-1 / β) / (1 - τ / β)) = 0`
  have hcancel2 :
      τ * ((-β / τ ^ 2) / (β / τ - 1)) - β * ((-1 / β) / (1 - τ / β)) = 0 := by
    have hτne : τ ≠ 0 := hτ0.ne'
    have hβne : β ≠ 0 := hβ0.ne'
    have hβτne : β - τ ≠ 0 := hβτ.ne'
    have h1 : β / τ - 1 = (β - τ) / τ := by field_simp
    have h2 : 1 - τ / β = (β - τ) / β := by field_simp
    rw [h1, h2]
    field_simp
    ring
  -- Logarithmic simplification: `log (exp χ - 1) + log (β / τ - 1) = χ + log χ + log (β - τ)`
  have hlog1 :
      Real.log (Real.exp (saddleChi τ) - 1) =
        Real.log τ + Real.log (saddleChi τ) + saddleChi τ := by
    rw [hId, Real.log_mul (mul_pos hτ0 hχpos).ne' (Real.exp_pos _).ne',
      Real.log_mul hτ0.ne' hχpos.ne', Real.log_exp]
  have hlog2 : Real.log (β / τ - 1) = Real.log (β - τ) - Real.log τ := by
    have h1 : β / τ - 1 = (β - τ) / τ := by field_simp [hτ0.ne']
    rw [h1, Real.log_div hβτ.ne' hτ0.ne']
  linarith

/-- Continuity of `psiLog β p` on `(0, min 1 β)`. -/
lemma continuousOn_psiLog (β p : ℝ) : ContinuousOn (psiLog β p) (Set.Ioo 0 (min 1 β)) :=
  fun _ h ↦ (hasDerivAt_psiLog h.1 h.2).continuousAt.continuousWithinAt

/-- Exact derivative of the exponentiated profile `psiExp β p` on `(0, min 1 β)`. -/
lemma hasDerivAt_psiExp {β p τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < min 1 β) :
    HasDerivAt (psiExp β p)
      (psiExp β p τ *
        (saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p)) τ := by
  have hfun : psiExp β p = fun t ↦ Real.exp (psiLog β p t) := by
    ext t
    exact psiExp_def β p t
  rw [hfun]
  exact (hasDerivAt_psiLog hτ0 hτ).exp

/-- Continuity of `psiExp β p` on `(0, min 1 β)`. -/
lemma continuousOn_psiExp (β p : ℝ) : ContinuousOn (psiExp β p) (Set.Ioo 0 (min 1 β)) :=
  fun _ h ↦ (hasDerivAt_psiExp h.1 h.2).continuousAt.continuousWithinAt

/-! ## Strict antitonicity of the derivative of `psiLog` -/

/-- The derivative `τ ↦ saddleChi τ + log (saddleChi τ) + log (β - τ) + log p` is strictly
decreasing on `(0, min 1 β)`. -/
lemma psiLogDeriv_strictAntiOn (β p : ℝ) :
    StrictAntiOn
      (fun τ ↦ saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p)
      (Set.Ioo 0 (min 1 β)) := by
  intro a ha b hb hab
  have ha1 : a < 1 := lt_of_lt_of_le ha.2 (min_le_left _ _)
  have hb1 : b < 1 := lt_of_lt_of_le hb.2 (min_le_left _ _)
  have hbβ : b < β := lt_of_lt_of_le hb.2 (min_le_right _ _)
  have hχlt : saddleChi b < saddleChi a :=
    saddleChi_strictAntiOn ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab
  have hlogχ : Real.log (saddleChi b) < Real.log (saddleChi a) :=
    Real.log_lt_log (saddleChi_pos hb.1 hb1) hχlt
  have hlogβ : Real.log (β - b) < Real.log (β - a) :=
    Real.log_lt_log (sub_pos.mpr hbβ) (by linarith)
  linarith

/-! ## Properties of the optimal saddle parameters `optChi` and `optTau` -/

private lemma optArg_pos {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.exp (-1 / β) * (1 - p) / (β * p) :=
  div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hp1)) (mul_pos hβ hp0)

/-- The optimal saddle parameter satisfies `1 / β < optChi β p`. -/
lemma one_div_lt_optChi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    1 / β < optChi β p := by
  rw [optChi_def]
  have hW : 0 < Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) :=
    Real.lambertW_pos (optArg_pos hβ hp0 hp1)
  linarith

/-- Positivity of the optimal saddle parameter `optChi β p`. -/
lemma optChi_pos {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) : 0 < optChi β p :=
  lt_trans (one_div_pos.mpr hβ) (one_div_lt_optChi hβ hp0 hp1)

/-- Defining Lambert-W equation for `optChi β p`. -/
lemma optChi_eq {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    (optChi β p - 1 / β) * Real.exp (optChi β p - 1 / β) =
      Real.exp (-1 / β) * (1 - p) / (β * p) := by
  rw [optChi_def]
  have hsub :
      1 / β + Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) - 1 / β =
        Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) := by ring
  rw [hsub]
  have hge : -Real.exp (-1) ≤ Real.exp (-1 / β) * (1 - p) / (β * p) := by
    have h1 : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    linarith [optArg_pos hβ hp0 hp1]
  exact Real.lambertW_mul_exp hge

private lemma exp_neg_optChi_eq {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.exp (-optChi β p) =
      β * p * Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) / (1 - p) := by
  set w : ℝ := Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p))
  have hWeq : w * Real.exp w = Real.exp (-1 / β) * (1 - p) / (β * p) := by
    have h := optChi_eq hβ hp0 hp1
    rw [optChi_def] at h
    simpa [w] using h
  have hexp : Real.exp (-optChi β p) = Real.exp (-1 / β) * Real.exp (-w) := by
    rw [optChi_def, ← Real.exp_add]
    congr 1
    ring
  have hmul : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hβp : β * p ≠ 0 := (mul_pos hβ hp0).ne'
  have hw : w = Real.exp (-1 / β) * Real.exp (-w) * (1 - p) / (β * p) := by
    calc w = (w * Real.exp w) * Real.exp (-w) := by
          rw [mul_assoc, hmul, mul_one]
      _ = (Real.exp (-1 / β) * (1 - p) / (β * p)) * Real.exp (-w) := by rw [hWeq]
      _ = Real.exp (-1 / β) * Real.exp (-w) * (1 - p) / (β * p) := by ring
  rw [hexp, eq_div_iff h1mp]
  calc Real.exp (-1 / β) * Real.exp (-w) * (1 - p)
      = (β * p) * (Real.exp (-1 / β) * Real.exp (-w) * (1 - p) / (β * p)) := by
          field_simp
    _ = β * p * w := by rw [← hw]

/-- Relation `optTau β p = (1 - exp (-optChi β p)) / optChi β p`. -/
lemma optTau_eq_one_sub_exp_neg_div_optChi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    optTau β p = (1 - Real.exp (-optChi β p)) / optChi β p := by
  set w : ℝ := Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) with hw_def
  have hwpos : 0 < w := Real.lambertW_pos (optArg_pos hβ hp0 hp1)
  have hβw1 : 0 < β * w + 1 := by positivity
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hχ : optChi β p = (β * w + 1) / β := by
    rw [optChi_def, ← hw_def]
    field_simp [hβ.ne']
    ring
  rw [optTau_def, exp_neg_optChi_eq hβ hp0 hp1, ← hw_def, hχ]
  have hβne : β ≠ 0 := hβ.ne'
  have h1mpne : 1 - p ≠ 0 := h1mp.ne'
  have hβw1ne : β * w + 1 ≠ 0 := hβw1.ne'
  field_simp
  ring

private lemma exp_mul_optChi_mul_sub_optTau_mul_p {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p)
    (hp1 : p < 1) :
    Real.exp (optChi β p) * optChi β p * (β - optTau β p) * p = 1 := by
  set w : ℝ := Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) with hw_def
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hβχ : β * optChi β p - 1 = β * w := by
    rw [optChi_def, ← hw_def]
    field_simp [hβ.ne']
    ring
  have hexp_neg : Real.exp (-optChi β p) = β * p * w / (1 - p) := by
    simpa [← hw_def] using exp_neg_optChi_eq hβ hp0 hp1
  have hinner : optChi β p * (β - optTau β p) = β * w + Real.exp (-optChi β p) := by
    rw [optTau_eq_one_sub_exp_neg_div_optChi hβ hp0 hp1]
    have hχne : optChi β p ≠ 0 := hχpos.ne'
    calc optChi β p * (β - (1 - Real.exp (-optChi β p)) / optChi β p)
        = β * optChi β p - 1 + Real.exp (-optChi β p) := by field_simp; ring
      _ = β * w + Real.exp (-optChi β p) := by rw [hβχ]
  have hpinner : optChi β p * (β - optTau β p) * p = Real.exp (-optChi β p) := by
    rw [hinner, hexp_neg]
    field_simp
    ring
  have hmul : Real.exp (optChi β p) * Real.exp (-optChi β p) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (optChi β p) * optChi β p * (β - optTau β p) * p
      = Real.exp (optChi β p) * (optChi β p * (β - optTau β p) * p) := by ring
    _ = Real.exp (optChi β p) * Real.exp (-optChi β p) := by rw [hpinner]
    _ = 1 := hmul

/-- The optimal ratio `optTau β p` lies strictly in `(0, min 1 β)`. -/
lemma optTau_mem_Ioo {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < optTau β p ∧ optTau β p < min 1 β := by
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have hτeq := optTau_eq_one_sub_exp_neg_div_optChi hβ hp0 hp1
  have hτ0 : 0 < optTau β p := by
    rw [hτeq]
    refine div_pos (sub_pos.mpr ?_) hχpos
    rw [Real.exp_lt_one_iff]
    linarith
  have hτ1 : optTau β p < 1 := by
    rw [hτeq, div_lt_one hχpos]
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hχpos.ne')
    linarith
  have hτβ : optTau β p < β := by
    have hprod := exp_mul_optChi_mul_sub_optTau_mul_p hβ hp0 hp1
    have hsub_pos : 0 < β - optTau β p := by
      have hpos : 0 < Real.exp (optChi β p) * optChi β p * p := by positivity
      by_contra hle
      push Not at hle
      have : Real.exp (optChi β p) * optChi β p * (β - optTau β p) * p ≤ 0 := by
        have hrew : Real.exp (optChi β p) * optChi β p * (β - optTau β p) * p =
            (Real.exp (optChi β p) * optChi β p * p) * (β - optTau β p) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le hle
      linarith
    linarith
  exact ⟨hτ0, lt_min hτ1 hτβ⟩

/-- At `optTau β p`, the saddle point `saddleChi` evaluates to `optChi β p`. -/
lemma saddleChi_optTau {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    saddleChi (optTau β p) = optChi β p := by
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hτ0 : 0 < optTau β p := hmem.1
  have hτ1 : optTau β p < 1 := lt_of_lt_of_le hmem.2 (min_le_left _ _)
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have hτeq := optTau_eq_one_sub_exp_neg_div_optChi hβ hp0 hp1
  have hmul : Real.exp (-optChi β p) * Real.exp (optChi β p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq : Real.exp (optChi β p) - 1 = optTau β p * optChi β p * Real.exp (optChi β p) := by
    rw [hτeq]
    have hχne : optChi β p ≠ 0 := hχpos.ne'
    calc Real.exp (optChi β p) - 1
        = Real.exp (optChi β p) - Real.exp (-optChi β p) * Real.exp (optChi β p) := by rw [hmul]
      _ = (1 - Real.exp (-optChi β p)) * Real.exp (optChi β p) := by ring
      _ = (1 - Real.exp (-optChi β p)) / optChi β p * optChi β p * Real.exp (optChi β p) := by
          field_simp
  exact (eq_saddleChi_of_pos_eq hτ0 hτ1 hχpos heq).symm

/-- The derivative of `psiLog β p` vanishes at `optTau β p`. -/
lemma psiLogDeriv_optTau {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    saddleChi (optTau β p) + Real.log (saddleChi (optTau β p)) +
      Real.log (β - optTau β p) + Real.log p = 0 := by
  rw [saddleChi_optTau hβ hp0 hp1]
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hβτ : 0 < β - optTau β p := sub_pos.mpr (lt_of_lt_of_le hmem.2 (min_le_right _ _))
  have hprod := exp_mul_optChi_mul_sub_optTau_mul_p hβ hp0 hp1
  have hlog := congr_arg Real.log hprod
  rw [Real.log_one] at hlog
  have h1 : Real.exp (optChi β p) * optChi β p * (β - optTau β p) ≠ 0 := by positivity
  have h2 : Real.exp (optChi β p) * optChi β p ≠ 0 := by positivity
  rw [Real.log_mul h1 hp0.ne', Real.log_mul h2 hβτ.ne',
    Real.log_mul (Real.exp_pos _).ne' hχpos.ne', Real.log_exp] at hlog
  exact hlog

/-! ## Global maximizer and strict uniqueness -/

/-- Strict global maximality of `psiLog β p` at `optTau β p` on `(0, min 1 β)`. -/
lemma psiLog_lt_optTau {β p τ : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ : τ < min 1 β) (hne : τ ≠ optTau β p) :
    psiLog β p τ < psiLog β p (optTau β p) := by
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hanti := psiLogDeriv_strictAntiOn β p
  have hzero := psiLogDeriv_optTau hβ hp0 hp1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc τ (optTau β p) ⊆ Set.Ioo 0 (min 1 β) :=
      fun x hx ↦ ⟨lt_of_lt_of_le hτ0 hx.1, lt_of_le_of_lt hx.2 hmem.2⟩
    have hcont : ContinuousOn (psiLog β p) (Set.Icc τ (optTau β p)) :=
      (continuousOn_psiLog β p).mono hsub
    have hdiff : DifferentiableOn ℝ (psiLog β p) (Set.Ioo τ (optTau β p)) :=
      fun x hx ↦
        (hasDerivAt_psiLog (lt_trans hτ0 hx.1) (lt_trans hx.2 hmem.2)).differentiableAt
          |>.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (psiLog β p) hlt hcont hdiff
    have hc_mem : c ∈ Set.Ioo 0 (min 1 β) := ⟨lt_trans hτ0 hc.1, lt_trans hc.2 hmem.2⟩
    have hdc : deriv (psiLog β p) c =
        saddleChi c + Real.log (saddleChi c) + Real.log (β - c) + Real.log p :=
      (hasDerivAt_psiLog hc_mem.1 hc_mem.2).deriv
    have hpos : 0 < deriv (psiLog β p) c := by
      rw [hdc, ← hzero]
      exact hanti hc_mem hmem hc.2
    rw [hslope] at hpos
    have hnum : 0 < psiLog β p (optTau β p) - psiLog β p τ :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos
    linarith
  · have hsub : Set.Icc (optTau β p) τ ⊆ Set.Ioo 0 (min 1 β) :=
      fun x hx ↦ ⟨lt_of_lt_of_le hmem.1 hx.1, lt_of_le_of_lt hx.2 hτ⟩
    have hcont : ContinuousOn (psiLog β p) (Set.Icc (optTau β p) τ) :=
      (continuousOn_psiLog β p).mono hsub
    have hdiff : DifferentiableOn ℝ (psiLog β p) (Set.Ioo (optTau β p) τ) :=
      fun x hx ↦
        (hasDerivAt_psiLog (lt_trans hmem.1 hx.1) (lt_trans hx.2 hτ)).differentiableAt
          |>.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (psiLog β p) hgt hcont hdiff
    have hc_mem : c ∈ Set.Ioo 0 (min 1 β) := ⟨lt_trans hmem.1 hc.1, lt_trans hc.2 hτ⟩
    have hdc : deriv (psiLog β p) c =
        saddleChi c + Real.log (saddleChi c) + Real.log (β - c) + Real.log p :=
      (hasDerivAt_psiLog hc_mem.1 hc_mem.2).deriv
    have hneg : deriv (psiLog β p) c < 0 := by
      rw [hdc, ← hzero]
      exact hanti hmem hc_mem hc.1
    rw [hslope] at hneg
    have hnum : psiLog β p τ - psiLog β p (optTau β p) < 0 := by
      have h := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hneg
      linarith
    linarith

/-- Non-strict global maximality of `psiLog β p` at `optTau β p` on `(0, min 1 β)`. -/
lemma psiLog_le_optTau {β p τ : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ : τ < min 1 β) :
    psiLog β p τ ≤ psiLog β p (optTau β p) := by
  rcases eq_or_ne τ (optTau β p) with rfl | hne
  · exact le_rfl
  · exact (psiLog_lt_optTau hβ hp0 hp1 hτ0 hτ hne).le

/-- Strict global maximality of `psiExp β p` at `optTau β p` on `(0, min 1 β)`. -/
lemma psiExp_lt_optTau {β p τ : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ : τ < min 1 β) (hne : τ ≠ optTau β p) :
    psiExp β p τ < psiExp β p (optTau β p) := by
  rw [psiExp_def, psiExp_def]
  exact Real.exp_lt_exp.mpr (psiLog_lt_optTau hβ hp0 hp1 hτ0 hτ hne)

/-- Non-strict global maximality of `psiExp β p` at `optTau β p` on `(0, min 1 β)`. -/
lemma psiExp_le_optTau {β p τ : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ : τ < min 1 β) :
    psiExp β p τ ≤ psiExp β p (optTau β p) := by
  rw [psiExp_def, psiExp_def]
  exact Real.exp_le_exp.mpr (psiLog_le_optTau hβ hp0 hp1 hτ0 hτ)

/-! ## Exact evaluation `optPsi` and comparison with `literalPsi` -/

/-- Positivity of the repaired asymptotic base `optPsi β p`. -/
lemma optPsi_pos {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) : 0 < optPsi β p := by
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have hEpos : 0 < Real.exp (optChi β p) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hχpos)
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hτ0 : 0 < optTau β p := hmem.1
  have hβτ : 0 < β - optTau β p := sub_pos.mpr (lt_of_lt_of_le hmem.2 (min_le_right _ _))
  rw [optPsi_def]
  have hnum : 0 < β ^ β * (Real.exp (optChi β p) - 1) ^ optTau β p * p ^ optTau β p :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hEpos _))
      (Real.rpow_pos_of_pos hp0 _)
  have hden :
      0 < Real.exp 1 * optTau β p ^ optTau β p * (β - optTau β p) ^ (β - optTau β p) *
        optChi β p :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hτ0 _))
      (Real.rpow_pos_of_pos hβτ _)) hχpos
  exact div_pos hnum hden

/-- Exact evaluation `exp (psiLog β p (optTau β p)) = optPsi β p`. -/
lemma exp_psiLog_optTau_eq_optPsi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.exp (psiLog β p (optTau β p)) = optPsi β p := by
  set τ₀ : ℝ := optTau β p
  set χ₀ : ℝ := optChi β p
  have hχpos : 0 < χ₀ := optChi_pos hβ hp0 hp1
  have hEpos : 0 < Real.exp χ₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hχpos)
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hτ0 : 0 < τ₀ := hmem.1
  have hβτ : 0 < β - τ₀ := sub_pos.mpr (lt_of_lt_of_le hmem.2 (min_le_right _ _))
  have hlog1 : Real.log (β / τ₀ - 1) = Real.log (β - τ₀) - Real.log τ₀ := by
    have h : β / τ₀ - 1 = (β - τ₀) / τ₀ := by field_simp [hτ0.ne']
    rw [h, Real.log_div hβτ.ne' hτ0.ne']
  have hlog2 : Real.log (1 - τ₀ / β) = Real.log (β - τ₀) - Real.log β := by
    have h : 1 - τ₀ / β = (β - τ₀) / β := by field_simp [hβ.ne']
    rw [h, Real.log_div hβτ.ne' hβ.ne']
  have hpsi :
      psiLog β p τ₀ =
        (β * Real.log β + τ₀ * Real.log (Real.exp χ₀ - 1) + τ₀ * Real.log p) -
          (1 + τ₀ * Real.log τ₀ + (β - τ₀) * Real.log (β - τ₀) + Real.log χ₀) := by
    rw [psiLog_def, saddleChi_optTau hβ hp0 hp1, hlog1, hlog2]
    ring
  rw [hpsi, optPsi_def, Real.exp_sub]
  simp only [Real.exp_add]
  have hrpow : ∀ {a b : ℝ}, 0 < a → Real.exp (b * Real.log a) = a ^ b := by
    intro a b ha
    rw [Real.rpow_def_of_pos ha, mul_comm]
  rw [hrpow hβ, hrpow hEpos, hrpow hp0, hrpow hτ0, hrpow hβτ, Real.exp_log hχpos]

/-- Exact evaluation `psiExp β p (optTau β p) = optPsi β p`. -/
lemma psiExp_optTau_eq_optPsi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    psiExp β p (optTau β p) = optPsi β p := by
  rw [psiExp_def]
  exact exp_psiLog_optTau_eq_optPsi hβ hp0 hp1

/-- Ratio relating the literal formula `literalPsi` to the true asymptotic base `optPsi`. -/
lemma literalPsi_eq_mul_optPsi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    literalPsi β p = (Real.exp 1 / p ^ optTau β p) * optPsi β p := by
  have hp_rpow : p ^ optTau β p ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hχpos : 0 < optChi β p := optChi_pos hβ hp0 hp1
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hτ0 : 0 < optTau β p := hmem.1
  have hβτ : 0 < β - optTau β p := sub_pos.mpr (lt_of_lt_of_le hmem.2 (min_le_right _ _))
  have hτ_rpow : optTau β p ^ optTau β p ≠ 0 := (Real.rpow_pos_of_pos hτ0 _).ne'
  have hβτ_rpow : (β - optTau β p) ^ (β - optTau β p) ≠ 0 := (Real.rpow_pos_of_pos hβτ _).ne'
  have hχne : optChi β p ≠ 0 := hχpos.ne'
  rw [literalPsi_def, optPsi_def]
  field_simp

/-- The repaired asymptotic base `optPsi β p` is strictly smaller than `literalPsi β p`. -/
lemma optPsi_lt_literalPsi {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    optPsi β p < literalPsi β p := by
  rw [literalPsi_eq_mul_optPsi hβ hp0 hp1]
  have hτ0 : 0 < optTau β p := (optTau_mem_Ioo hβ hp0 hp1).1
  have hprpow_pos : 0 < p ^ optTau β p := Real.rpow_pos_of_pos hp0 _
  have hprpow_lt : p ^ optTau β p < 1 := Real.rpow_lt_one hp0.le hp1 hτ0
  have h1_lt_e : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hratio : 1 < Real.exp 1 / p ^ optTau β p :=
    (one_lt_div hprpow_pos).mpr (lt_trans hprpow_lt h1_lt_e)
  have hpsi := optPsi_pos hβ hp0 hp1
  nlinarith

/-! ## Compact derivative bound for the ziggurat lower bound -/

/-- On any compact interior subinterval `[δ, (1 - δ) * min 1 β]`, the derivative of `psiExp β p`
is uniformly bounded in absolute value. -/
lemma exists_deriv_psiExp_bound {β p δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ)
    (hδ : δ < (1 - δ) * min 1 β) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ τ ∈ Set.Icc δ ((1 - δ) * min 1 β), |deriv (psiExp β p) τ| ≤ Δ := by
  set b : ℝ := (1 - δ) * min 1 β
  have hm0 : 0 < min 1 β := lt_min zero_lt_one hβ
  have hb_lt : b < min 1 β := by
    have : 0 < δ * min 1 β := mul_pos hδ0 hm0
    linarith [show b = min 1 β - δ * min 1 β by ring]
  have hsub : Set.Icc δ b ⊆ Set.Ioo 0 (min 1 β) :=
    fun τ hτ ↦ ⟨lt_of_lt_of_le hδ0 hτ.1, lt_of_le_of_lt hτ.2 hb_lt⟩
  let g : ℝ → ℝ := fun τ ↦
    |psiExp β p τ * (saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p)|
  have hg_cont : ContinuousOn g (Set.Icc δ b) := by
    intro τ hτ
    have hmem : τ ∈ Set.Ioo 0 (min 1 β) := hsub hτ
    have hτ1 : τ < 1 := lt_of_lt_of_le hmem.2 (min_le_left _ _)
    have hτβ : τ < β := lt_of_lt_of_le hmem.2 (min_le_right _ _)
    have hc_psi : ContinuousAt (psiExp β p) τ := (hasDerivAt_psiExp hmem.1 hmem.2).continuousAt
    have hc_χ : ContinuousAt saddleChi τ := (differentiableAt_saddleChi hmem.1 hτ1).continuousAt
    have hc_logχ : ContinuousAt (fun t ↦ Real.log (saddleChi t)) τ :=
      (Real.continuousAt_log (saddleChi_pos hmem.1 hτ1).ne').comp hc_χ
    have hc_logβ : ContinuousAt (fun t ↦ Real.log (β - t)) τ :=
      (Real.continuousAt_log (sub_pos.mpr hτβ).ne').comp (continuousAt_const.sub continuousAt_id)
    have hc_inner :
        ContinuousAt
          (fun t ↦ psiExp β p t *
            (saddleChi t + Real.log (saddleChi t) + Real.log (β - t) + Real.log p)) τ :=
      hc_psi.mul (((hc_χ.add hc_logχ).add hc_logβ).add continuousAt_const)
    exact (continuous_abs.continuousAt.comp hc_inner).continuousWithinAt
  obtain ⟨τmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hδ.le) hg_cont
  refine ⟨max (g τmax) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro τ hτ
  have hmem := hsub hτ
  have hd : deriv (psiExp β p) τ =
      psiExp β p τ *
        (saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p) :=
    (hasDerivAt_psiExp hmem.1 hmem.2).deriv
  rw [hd]
  exact le_trans (hmax hτ) (le_max_left _ _)

end

end Papers.arxiv_2504_05766
