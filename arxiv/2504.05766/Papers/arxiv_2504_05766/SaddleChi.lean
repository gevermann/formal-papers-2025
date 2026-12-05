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

public import Papers.arxiv_2504_05766.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Saddle Point Properties for Stirling Numbers of the Second Kind

This module develops the analytic properties of the saddle point
`saddleChi τ = W₀(-e^(-1/τ)/τ) + 1/τ` (`moments.tex:162-184`, `207`) shared between
`StirlingAsymptotics.lean` and `PsiOptimization.lean`:
- Domain bounds `-e^(-1) < -e^(-1/τ)/τ < 0` and positivity `0 < saddleChi τ` on `(0, 1)`.
- Saddle-point identities `e^χ - 1 = τ χ e^χ`, `χ e^χ / (e^χ - 1) = 1/τ`,
  `τ = (1 - e^(-χ))/χ`, and uniqueness on `(0, ∞)`.
- Strict antitonicity, differentiability, and continuity of `saddleChi` on `(0, 1)`.
- Temme's square-root factor bound `0 < √((k - j) / (k (χ - k/j + 1))) ≤ 1`
  (`moments.tex:181-184`).
-/

namespace Papers.arxiv_2504_05766

public section

/-- For `τ ∈ (0, 1)`, the Lambert-W argument `-e^(-1/τ)/τ` lies strictly in `(-e^(-1), 0)`
(`moments.tex:175`). -/
lemma neg_exp_neg_one_lt_saddleArg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    -Real.exp (-1) < -Real.exp (-1 / τ) / τ ∧ -Real.exp (-1 / τ) / τ < 0 := by
  have hu : 1 < 1 / τ := (one_lt_div hτ0).mpr hτ1
  have hlt : 1 / τ < Real.exp (1 / τ - 1) := by
    have h := Real.add_one_lt_exp (sub_ne_zero.mpr (ne_of_gt hu))
    linarith
  have hmul : (1 / τ) * Real.exp (-1 / τ) < Real.exp (-1) := by
    have h1 : Real.exp (-1 / τ) > 0 := Real.exp_pos _
    have h2 : (1 / τ) * Real.exp (-1 / τ) < Real.exp (1 / τ - 1) * Real.exp (-1 / τ) :=
      mul_lt_mul_of_pos_right hlt h1
    rw [← Real.exp_add] at h2
    convert h2 using 2
    ring
  constructor
  · have : -Real.exp (-1 / τ) / τ = -((1 / τ) * Real.exp (-1 / τ)) := by ring
    linarith
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hτ0

/-- The saddle point `saddleChi τ` is strictly positive for `τ ∈ (0, 1)` (`moments.tex:175-177`). -/
lemma saddleChi_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < saddleChi τ := by
  rw [saddleChi_def]
  have harg := (neg_exp_neg_one_lt_saddleArg hτ0 hτ1).1
  have hW : -1 < Real.lambertW (-Real.exp (-1 / τ) / τ) := Real.lambertW_neg_one_lt harg
  have hu : 1 < 1 / τ := (one_lt_div hτ0).mpr hτ1
  linarith

/-- The defining Lambert-W identity `(χ - 1/τ) e^(χ - 1/τ) = -e^(-1/τ)/τ` (`moments.tex:173`). -/
lemma saddleChi_lambert_eq {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (saddleChi τ - 1 / τ) * Real.exp (saddleChi τ - 1 / τ) = -Real.exp (-1 / τ) / τ := by
  rw [saddleChi_def]
  have hsub : Real.lambertW (-Real.exp (-1 / τ) / τ) + 1 / τ - 1 / τ =
      Real.lambertW (-Real.exp (-1 / τ) / τ) := by ring
  rw [hsub]
  exact Real.lambertW_mul_exp (neg_exp_neg_one_lt_saddleArg hτ0 hτ1).1.le

/-- Saddle-point exponential identity `e^χ - 1 = τ χ e^χ` (`moments.tex:172`). -/
lemma saddleChi_exp_sub_one_eq {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Real.exp (saddleChi τ) - 1 = τ * saddleChi τ * Real.exp (saddleChi τ) := by
  have hL := saddleChi_lambert_eq hτ0 hτ1
  have hexp : Real.exp (saddleChi τ - 1 / τ) = Real.exp (saddleChi τ) * Real.exp (-1 / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hL
  have hpos : Real.exp (-1 / τ) ≠ 0 := (Real.exp_pos _).ne'
  have hτne : τ ≠ 0 := hτ0.ne'
  have h1 : (saddleChi τ - 1 / τ) * Real.exp (saddleChi τ) = -1 / τ := by
    have hmul : (saddleChi τ - 1 / τ) * Real.exp (saddleChi τ) * Real.exp (-1 / τ) =
        (-1 / τ) * Real.exp (-1 / τ) := by
      linarith [show -Real.exp (-1 / τ) / τ = (-1 / τ) * Real.exp (-1 / τ) by ring]
    exact mul_right_cancel₀ hpos hmul
  have h2 : (τ * saddleChi τ - 1) * Real.exp (saddleChi τ) = -1 := by
    have := congr_arg (τ * ·) h1
    field_simp at this ⊢
    linarith
  linarith

/-- Saddle-point equation `χ e^χ / (e^χ - 1) = 1 / τ` (`moments.tex:172`). -/
lemma saddleChi_eq {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    saddleChi τ * Real.exp (saddleChi τ) / (Real.exp (saddleChi τ) - 1) = 1 / τ := by
  have hχ : 0 < saddleChi τ := saddleChi_pos hτ0 hτ1
  have hE : 0 < Real.exp (saddleChi τ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hχ)
  have hId := saddleChi_exp_sub_one_eq hτ0 hτ1
  rw [div_eq_div_iff hE.ne' hτ0.ne']
  linarith

/-- Inverse relation `τ = (1 - e^(-χ)) / χ` (`moments.tex:207`). -/
lemma tau_eq_one_sub_exp_neg_div_saddleChi {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    τ = (1 - Real.exp (-saddleChi τ)) / saddleChi τ := by
  have hχ : 0 < saddleChi τ := saddleChi_pos hτ0 hτ1
  have hId := saddleChi_exp_sub_one_eq hτ0 hτ1
  have hmul : Real.exp (saddleChi τ) * Real.exp (-saddleChi τ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [eq_div_iff hχ.ne']
  calc τ * saddleChi τ
      = (τ * saddleChi τ) * (Real.exp (saddleChi τ) * Real.exp (-saddleChi τ)) := by
          rw [hmul, mul_one]
    _ = (τ * saddleChi τ * Real.exp (saddleChi τ)) * Real.exp (-saddleChi τ) := by ring
    _ = (Real.exp (saddleChi τ) - 1) * Real.exp (-saddleChi τ) := by rw [← hId]
    _ = Real.exp (saddleChi τ) * Real.exp (-saddleChi τ) - Real.exp (-saddleChi τ) := by ring
    _ = 1 - Real.exp (-saddleChi τ) := by rw [hmul]

/-- Uniqueness of the positive real saddle point solving `e^x - 1 = τ x e^x`
(`moments.tex:172-177`). -/
lemma eq_saddleChi_of_pos_eq {τ x : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hx : 0 < x)
    (heq : Real.exp x - 1 = τ * x * Real.exp x) : x = saddleChi τ := by
  have hE : x < Real.exp x - 1 := by
    have := Real.add_one_lt_exp hx.ne'
    linarith
  have hτne : τ ≠ 0 := hτ0.ne'
  have hEpos : 0 < Real.exp x - 1 := by linarith
  have h1 : 1 / τ - x = x / (Real.exp x - 1) := by
    rw [eq_div_iff hEpos.ne']
    have hmul : (1 / τ) * (Real.exp x - 1) = x * Real.exp x := by
      rw [heq]
      field_simp
    calc (1 / τ - x) * (Real.exp x - 1)
        = (1 / τ) * (Real.exp x - 1) - x * Real.exp x + x := by ring
      _ = x := by rw [hmul]; ring
  have hlt1 : 1 / τ - x < 1 := by
    rw [h1, div_lt_one hEpos]
    exact hE
  have hge : -1 ≤ x - 1 / τ := by linarith
  have hWarg := (neg_exp_neg_one_lt_saddleArg hτ0 hτ1).1.le
  have hWeq : (x - 1 / τ) * Real.exp (x - 1 / τ) = -Real.exp (-1 / τ) / τ := by
    have hexp : Real.exp (x - 1 / τ) = Real.exp x * Real.exp (-1 / τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    have h2 : (x - 1 / τ) * Real.exp x = -1 / τ := by
      have : τ * ((x - 1 / τ) * Real.exp x) = -1 := by
        calc τ * ((x - 1 / τ) * Real.exp x)
            = τ * x * Real.exp x - Real.exp x := by field_simp
          _ = (Real.exp x - 1) - Real.exp x := by rw [← heq]
          _ = -1 := by ring
      field_simp at this ⊢
      linarith
    calc (x - 1 / τ) * (Real.exp x * Real.exp (-1 / τ))
        = ((x - 1 / τ) * Real.exp x) * Real.exp (-1 / τ) := by ring
      _ = (-1 / τ) * Real.exp (-1 / τ) := by rw [h2]
      _ = -Real.exp (-1 / τ) / τ := by ring
  have hW : Real.lambertW (-Real.exp (-1 / τ) / τ) = x - 1 / τ :=
    (Real.lambertW_eq_iff hWarg hge).mpr hWeq
  rw [saddleChi_def, hW]
  ring

private lemma strictAntiOn_one_sub_exp_neg_div :
    StrictAntiOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
      continuousAt_neg)).div continuousAt_id (ne_of_gt hx))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hxpos : 0 < x := hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x hneg
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub hexp
      convert hsub using 1
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
        ((Real.exp (-x) * (x + 1) - 1) / x ^ 2) x := by
      have hq := h1.div (hasDerivAt_id' x) hxpos.ne'
      convert hq using 1
      ring
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hxpos)
    have hlt : x + 1 < Real.exp x := Real.add_one_lt_exp hxpos.ne'
    have hmul : Real.exp (-x) * (x + 1) < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

/-- `saddleChi` is strictly decreasing on `(0, 1)`. -/
lemma saddleChi_strictAntiOn : StrictAntiOn saddleChi (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have ha0 := ha.1; have ha1 := ha.2
  have hb0 := hb.1; have hb1 := hb.2
  have hfa : (1 - Real.exp (-saddleChi a)) / saddleChi a = a :=
    (tau_eq_one_sub_exp_neg_div_saddleChi ha0 ha1).symm
  have hfb : (1 - Real.exp (-saddleChi b)) / saddleChi b = b :=
    (tau_eq_one_sub_exp_neg_div_saddleChi hb0 hb1).symm
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hfa
    linarith
  · have hanti := strictAntiOn_one_sub_exp_neg_div (saddleChi_pos ha0 ha1)
      (saddleChi_pos hb0 hb1) hlt
    linarith

/-- Differentiability of `saddleChi` at every `τ ∈ (0, 1)`. -/
lemma differentiableAt_saddleChi {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    DifferentiableAt ℝ saddleChi τ := by
  have harg := (neg_exp_neg_one_lt_saddleArg hτ0 hτ1).1
  have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / t) τ :=
    (differentiableAt_const (1 : ℝ)).div differentiableAt_id hτ0.ne'
  have hinner : DifferentiableAt ℝ (fun t : ℝ ↦ -Real.exp (-1 / t) / t) τ := by
    have hneg : DifferentiableAt ℝ (fun t : ℝ ↦ -1 / t) τ :=
      (differentiableAt_const (-1 : ℝ)).div differentiableAt_id hτ0.ne'
    exact ((Real.differentiableAt_exp.comp τ hneg).neg).div differentiableAt_id hτ0.ne'
  have hW : DifferentiableAt ℝ Real.lambertW (-Real.exp (-1 / τ) / τ) :=
    (Real.hasDerivAt_lambertW harg).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ Real.lambertW (-Real.exp (-1 / t) / t)) τ :=
    DifferentiableAt.comp (f := fun t : ℝ ↦ -Real.exp (-1 / t) / t) (g := Real.lambertW) τ hW hinner
  have heq : saddleChi = fun t : ℝ ↦ Real.lambertW (-Real.exp (-1 / t) / t) + 1 / t := by
    ext t
    exact saddleChi_def t
  rw [heq]
  exact hcomp.add hinv

/-- Continuity of `saddleChi` on `(0, 1)`. -/
lemma continuousOn_saddleChi : ContinuousOn saddleChi (Set.Ioo 0 1) :=
  fun _ h ↦ (differentiableAt_saddleChi h.1 h.2).continuousAt.continuousWithinAt

private lemma two_mul_log_le_sub_inv {u : ℝ} (hu : 1 ≤ u) :
    2 * Real.log u ≤ u - 1 / u := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - 1 / t - 2 * Real.log t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      exact (((continuousAt_id.sub (continuousAt_const.div continuousAt_id ht0)).sub
        (continuousAt_const.mul (Real.continuousAt_log ht0)))).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
      exact (((differentiableAt_id.sub ((differentiableAt_const 1).div differentiableAt_id ht0)).sub
        ((differentiableAt_const 2).mul (Real.differentiableAt_log ht0)))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
        have hq := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) htpos.ne'
        convert hq using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log s) (2 / t) t := by
        have hm := (Real.hasDerivAt_log htpos.ne').const_mul 2
        convert hm using 1
        ring
      have hd : HasDerivAt (fun s : ℝ ↦ s - 1 / s - 2 * Real.log s)
          (1 + 1 / t ^ 2 - 2 / t) t := by
        have h3 := ((hasDerivAt_id' t).sub h1).sub h2
        convert h3 using 1
        ring
      rw [hd.deriv]
      have hsq : 1 + 1 / t ^ 2 - 2 / t = (1 - 1 / t) ^ 2 := by field_simp; ring
      rw [hsq]
      exact sq_nonneg _
  have h1 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := by simp
  have hle := hmono h1 hu hu
  simp only [div_one, sub_self, Real.log_one, mul_zero] at hle
  linarith

/-- Temme's square-root factor lies in `(0, 1]` for `1 ≤ j < k` (`moments.tex:181-184`). -/
lemma saddleChi_sqrt_factor_bounds {k j : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    0 < Real.sqrt (((k : ℝ) - j) / ((k : ℝ) * (saddleChi ((j : ℝ) / k) - (k : ℝ) / j + 1))) ∧
    Real.sqrt (((k : ℝ) - j) / ((k : ℝ) * (saddleChi ((j : ℝ) / k) - (k : ℝ) / j + 1))) ≤ 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set τ : ℝ := (j : ℝ) / k
  have hτ0 : 0 < τ := div_pos hjpos hkpos
  have hτ1 : τ < 1 := (div_lt_one hkpos).mpr (by exact_mod_cast hjk)
  have harg := (neg_exp_neg_one_lt_saddleArg hτ0 hτ1).1
  have hWgt : -1 < Real.lambertW (-Real.exp (-1 / τ) / τ) := Real.lambertW_neg_one_lt harg
  have hsub : saddleChi τ - (k : ℝ) / j = Real.lambertW (-Real.exp (-1 / τ) / τ) := by
    rw [saddleChi_def]
    have : 1 / τ = (k : ℝ) / j := by simp [τ]
    linarith
  have hdenom_pos : 0 < (k : ℝ) * (saddleChi τ - (k : ℝ) / j + 1) := by
    rw [hsub]
    exact mul_pos hkpos (by linarith)
  have hnum_pos : 0 < (k : ℝ) - j := by
    have : (j : ℝ) < k := by exact_mod_cast hjk
    linarith
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum_pos hdenom_pos), ?_⟩
  rw [Real.sqrt_le_one, div_le_one hdenom_pos, hsub]
  have hle_W : -τ ≤ Real.lambertW (-Real.exp (-1 / τ) / τ) := by
    rw [Real.le_lambertW_iff harg.le (by linarith)]
    set u : ℝ := 1 / τ
    have hu : 1 ≤ u := by
      have := (one_lt_div hτ0).mpr hτ1
      linarith
    have hlog := two_mul_log_le_sub_inv hu
    have hexp_le : u ^ 2 ≤ Real.exp (u - 1 / u) := by
      have hupos : 0 < u := by linarith
      calc u ^ 2 = Real.exp (Real.log (u ^ 2)) := (Real.exp_log (pow_pos hupos 2)).symm
        _ = Real.exp (2 * Real.log u) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.exp (u - 1 / u) := Real.exp_le_exp.mpr hlog
    have h1u : 1 / u = τ := by simp [u]
    rw [h1u] at hexp_le
    have hprod : u * Real.exp (-u) ≤ τ * Real.exp (-τ) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (Real.exp_pos (-u)).le hτ0.le)
      have hlhs : u ^ 2 * (Real.exp (-u) * τ) = u * Real.exp (-u) := by
        have : u * τ = 1 := by simp [u, hτ0.ne']
        calc u ^ 2 * (Real.exp (-u) * τ) = u * (u * τ) * Real.exp (-u) := by ring
          _ = u * Real.exp (-u) := by rw [this, mul_one]
      have hrhs : Real.exp (u - τ) * (Real.exp (-u) * τ) = τ * Real.exp (-τ) := by
        calc Real.exp (u - τ) * (Real.exp (-u) * τ)
            = τ * (Real.exp (u - τ) * Real.exp (-u)) := by ring
          _ = τ * Real.exp (-τ) := by rw [← Real.exp_add]; congr 2; ring
      linarith
    have hrew : -Real.exp (-1 / τ) / τ = -(u * Real.exp (-u)) := by
      have : -1 / τ = -u := by simp [u]; ring
      rw [this]
      simp [u]
      ring
    rw [hrew]
    linarith
  have h1 : (k : ℝ) - j = (k : ℝ) * (1 - τ) := by
    simp only [τ]
    field_simp
  rw [h1]
  nlinarith

end

end Papers.arxiv_2504_05766
