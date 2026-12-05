module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Power, Exponential, and Large-$t$ Estimates for `cfilHtilde` ($p \ge 2$)

This module proves the foundational power, exponential, and binary-exponent estimates together
with the cutoff threshold `tCut` and the large-$t$ positivity `cfilHtilde_pos_at_T` for
`cfilHtilde r t` when $r \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2510_11443.rpow_one_add_le`, `one_sub_mul_le_rpow_neg`,
  `one_add_mul_sub_sq_le_rpow`: binomial `rpow` inequalities.
* `Papers.arxiv_2510_11443.two_sub_r_sub_two_rpow_ge`, `two_sub_r_sub_two_rpow_bounds`:
  sharp lower and polynomial bounds for $2 - r - 2^{1-r}$ on $[0, 1]$.
* `Papers.arxiv_2510_11443.tCut`: cutoff threshold $t_{\mathrm{cut}}(r)$.
* `Papers.arxiv_2510_11443.cfilHtilde_pos_at_T`: strict positivity of `cfilHtilde r` at
  $T = 8 / (r(1-r))$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private lemma nonneg_of_hasDerivAt_Ici_on (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hd s hs.le).deriv]
        exact hpos s hs
  exact hf0.trans (hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)

lemma rpow_one_add_le {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + x) ^ r ≤ 1 + r * x := by
  have h := nonneg_of_hasDerivAt_Ici_on (fun s ↦ 1 + r * s - (1 + s) ^ r)
    (fun s ↦ r * (1 - (1 + s) ^ (r - 1))) (by simp)
    (fun s hs ↦ by
      have hs1 : 0 < 1 + s := by linarith only [hs.out]
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r)
          (r * (1 + s) ^ (r - 1) * 1) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (p := r) (Or.inl hs1.ne')
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + r * t) r s := by
        simpa using ((hasDerivAt_id s).const_mul r).const_add (1 : ℝ)
      convert hlin.sub hpow using 1; ring)
    (fun s hs ↦ by
      have hs1 : 1 ≤ 1 + s := by linarith only [hs.out]
      have hle : (1 + s) ^ (r - 1) ≤ 1 := by
        have hpos : 1 ≤ (1 + s) ^ (1 - r) := Real.one_le_rpow hs1 (sub_nonneg.mpr hr1)
        rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg (by linarith only [hs1])]
        exact inv_le_one_of_one_le₀ hpos
      exact mul_nonneg hr0 (sub_nonneg.mpr hle)) hx
  linarith only [h]

lemma one_sub_mul_le_rpow_neg {x u : ℝ} (hx : 0 ≤ x) (hu0 : 0 ≤ u) :
    1 - u * x ≤ (1 + x) ^ (-u) := by
  have h := nonneg_of_hasDerivAt_Ici_on (fun s ↦ (1 + s) ^ (-u) - (1 - u * s))
    (fun s ↦ u * (1 - (1 + s) ^ (-u - 1))) (by simp)
    (fun s hs ↦ by
      have hs1 : 0 < 1 + s := by linarith only [hs.out]
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-u))
          ((-u) * (1 + s) ^ (-u - 1) * 1) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (p := -u) (Or.inl hs1.ne')
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - u * t) (-u) s := by
        simpa using ((hasDerivAt_id s).const_mul u).const_sub (1 : ℝ)
      convert hpow.sub hlin using 1; ring)
    (fun s hs ↦ by
      have hs1 : 1 ≤ 1 + s := by linarith only [hs.out]
      have hle : (1 + s) ^ (-u - 1) ≤ 1 := by
        have hpos : 1 ≤ (1 + s) ^ (u + 1) := Real.one_le_rpow hs1 (by linarith only [hu0])
        rw [show -u - 1 = -(u + 1) by ring, Real.rpow_neg (by linarith only [hs1])]
        exact inv_le_one_of_one_le₀ hpos
      exact mul_nonneg hu0 (sub_nonneg.mpr hle)) hx
  linarith only [h]

lemma one_add_mul_sub_sq_le_rpow {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 + r * x - r * (1 - r) / 2 * x ^ 2 ≤ (1 + x) ^ r := by
  have h := nonneg_of_hasDerivAt_Ici_on
    (fun s ↦ (1 + s) ^ r - (1 + r * s - r * (1 - r) / 2 * s ^ 2))
    (fun s ↦ r * ((1 + s) ^ (r - 1) - (1 - (1 - r) * s))) (by simp)
    (fun s hs ↦ by
      have hs1 : 0 < 1 + s := by linarith only [hs.out]
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r)
          (r * (1 + s) ^ (r - 1) * 1) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (p := r) (Or.inl hs1.ne')
      have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + r * t) r s := by
        simpa using ((hasDerivAt_id s).const_mul r).const_add (1 : ℝ)
      convert hpow.sub (hlin.sub (hp1.const_mul (r * (1 - r) / 2))) using 1; ring)
    (fun s hs ↦ by
      have h1 := one_sub_mul_le_rpow_neg hs.out.le (sub_nonneg.mpr hr1)
      rw [show -(1 - r) = r - 1 by ring] at h1
      exact mul_nonneg hr0 (sub_nonneg.mpr h1)) hx
  linarith only [h]

lemma cosh_rpow_le_half_exp {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (Real.cosh t) ^ r ≤ 2 ^ (-r) * Real.exp (r * t) * (1 + r * Real.exp (-2 * t)) := by
  have heq : Real.cosh t = (2 : ℝ)⁻¹ * Real.exp t * (1 + Real.exp (-2 * t)) := by
    rw [cosh_eq_half_exp]; ring
  rw [heq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (Real.exp_pos t).le, ← Real.exp_mul, mul_comm t r,
    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  gcongr
  exact rpow_one_add_le (Real.exp_pos (-2 * t)).le hr0 hr1

lemma cosh_rpow_ge_small {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 + r * (Real.cosh t - 1) - r * (1 - r) / 2 * (Real.cosh t - 1) ^ 2 ≤ (Real.cosh t) ^ r := by
  have hy : 0 ≤ Real.cosh t - 1 := sub_nonneg.mpr (Real.one_le_cosh t)
  have h := one_add_mul_sub_sq_le_rpow hy hr0 hr1
  rwa [add_sub_cancel] at h

lemma cosh_rpow_ge_half_exp {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 ^ (-r) * Real.exp (r * t) *
      (1 + r * Real.exp (-2 * t) - r * (1 - r) / 2 * (Real.exp (-2 * t)) ^ 2) ≤
      (Real.cosh t) ^ r := by
  have heq : Real.cosh t = (2 : ℝ)⁻¹ * Real.exp t * (1 + Real.exp (-2 * t)) := by
    rw [cosh_eq_half_exp]; ring
  rw [heq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (Real.exp_pos t).le, ← Real.exp_mul, mul_comm t r,
    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  gcongr
  exact one_add_mul_sub_sq_le_rpow (Real.exp_pos (-2 * t)).le hr0 hr1

private lemma hasDerivAt_two_rpow_one_sub (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (1 - x)) (-Real.log 2 * (2 : ℝ) ^ (1 - r)) r := by
  have heq : (fun x : ℝ ↦ (2 : ℝ) ^ (1 - x)) = fun x ↦ Real.exp (Real.log 2 * (1 - x)) := by
    ext x; rw [Real.rpow_def_of_pos zero_lt_two]
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (1 - x)) (-Real.log 2) r := by
    convert ((hasDerivAt_id r).const_sub (1 : ℝ)).const_mul (Real.log 2) using 1
    · simp
    · ring
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log 2 * (1 - x)))
      (Real.exp (Real.log 2 * (1 - r)) * (-Real.log 2)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (Real.log 2 * (1 - r))).comp r hlin
  convert hcomp using 1
  rw [Real.rpow_def_of_pos zero_lt_two]; ring

lemma two_sub_r_sub_two_rpow_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * (1 - r) / 4 ≤ 2 - r - (2 : ℝ) ^ (1 - r) := by
  let f : ℝ → ℝ := fun x ↦ 2 - x - (2 : ℝ) ^ (1 - x) - x * (1 - x) / 4
  let f' : ℝ → ℝ := fun x ↦ Real.log 2 * (2 : ℝ) ^ (1 - x) + x / 2 - 5 / 4
  let f'' : ℝ → ℝ := fun x ↦ -(Real.log 2) ^ 2 * (2 : ℝ) ^ (1 - x) + 1 / 2
  have hdf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ y * (1 - y) / 4) ((1 - 2 * x) / 4) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x := by
        convert (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (1 : ℝ)) using 1
        · ext y; simp
        · simp; ring
      exact h1.div_const 4
    have hl : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) x := (hasDerivAt_id x).const_sub 2
    convert (hl.sub (hasDerivAt_two_rpow_one_sub x)).sub hq using 1; dsimp [f']; ring
  have hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x ↦ by
    have hl : HasDerivAt (fun y : ℝ ↦ y / 2 - 5 / 4) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const 2).sub_const (5 / 4 : ℝ)
    convert ((hasDerivAt_two_rpow_one_sub x).const_mul (Real.log 2)).add hl using 1
    · ext y; dsimp [f']; ring
    · dsimp [f'']; ring
  have hf''_mono : StrictMono f'' := fun a b hab ↦ by
    dsimp [f'']
    have hlog2 : 0 < Real.log 2 := by linarith only [log_two_bounds.1]
    have hexp : (2 : ℝ) ^ (1 - b) < (2 : ℝ) ^ (1 - a) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [hab])
    nlinarith only [sq_pos_of_pos hlog2, hexp]
  have hf''_cont : Continuous f'' := continuous_iff_continuousAt.mpr fun x ↦
    ((hasDerivAt_two_rpow_one_sub x).continuousAt.const_mul (-(Real.log 2) ^ 2)).add
      continuousAt_const
  have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr fun x ↦ (hdf' x).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hdf x).continuousAt
  have hf''0 : f'' 0 < 0 := by
    change -(Real.log 2) ^ 2 * (2 : ℝ) ^ (1 - 0 : ℝ) + 1 / 2 < 0
    rw [sub_zero, Real.rpow_one]; nlinarith only [log_two_bounds.1]
  have hf''1 : 0 < f'' 1 := by
    change 0 < -(Real.log 2) ^ 2 * (2 : ℝ) ^ (1 - 1 : ℝ) + 1 / 2
    rw [sub_self, Real.rpow_zero]; nlinarith only [log_two_bounds.2, log_two_bounds.1]
  obtain ⟨rm, hrm_icc, hrm⟩ := intermediate_value_Icc zero_le_one hf''_cont.continuousOn
    ⟨hf''0.le, hf''1.le⟩
  have hf'_anti : AntitoneOn f' (Set.Icc 0 rm) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 rm) hf'_cont.continuousOn
      (fun x _ ↦ (hdf' x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hdf' x).deriv, ← hrm]; exact hf''_mono.monotone (interior_subset hx).2
  have hf'_mono : MonotoneOn f' (Set.Icc rm 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc rm 1) hf'_cont.continuousOn
      (fun x _ ↦ (hdf' x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hdf' x).deriv, ← hrm]; exact hf''_mono.monotone (interior_subset hx).1
  have hf'0 : 0 < f' 0 := by
    change 0 < Real.log 2 * (2 : ℝ) ^ (1 - 0 : ℝ) + 0 / 2 - 5 / 4
    rw [sub_zero, Real.rpow_one]; linarith only [log_two_bounds.1]
  have hf'1 : f' 1 < 0 := by
    change Real.log 2 * (2 : ℝ) ^ (1 - 1 : ℝ) + 1 / 2 - 5 / 4 < 0
    rw [sub_self, Real.rpow_zero]; linarith only [log_two_bounds.2]
  have hf'rm : f' rm ≤ 0 :=
    (hf'_mono (left_mem_Icc.mpr hrm_icc.2) (right_mem_Icc.mpr hrm_icc.2) hrm_icc.2).trans hf'1.le
  obtain ⟨rs, hrs_icc, hrs⟩ := intermediate_value_Icc' hrm_icc.1 hf'_cont.continuousOn
    ⟨hf'rm, hf'0.le⟩
  have hf_mono : MonotoneOn f (Set.Icc 0 rs) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 rs) hf_cont.continuousOn
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hdf x).deriv, ← hrs]
        exact hf'_anti ⟨(interior_subset hx).1, (interior_subset hx).2.trans hrs_icc.2⟩
          ⟨hrs_icc.1, hrs_icc.2⟩ (interior_subset hx).2
  have hf_anti : AntitoneOn f (Set.Icc rs 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc rs 1) hf_cont.continuousOn
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hdf x).deriv]
        have hx' := interior_subset hx
        rcases le_or_gt x rm with hxm | hmx
        · rw [← hrs]
          exact hf'_anti ⟨hrs_icc.1, hrs_icc.2⟩ ⟨hrs_icc.1.trans hx'.1, hxm⟩ hx'.1
        · exact (hf'_mono ⟨hmx.le, hx'.2⟩ (right_mem_Icc.mpr hrm_icc.2) hx'.2).trans hf'1.le
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hf1 : f 1 = 0 := by dsimp [f]; norm_num
  have hnonneg : 0 ≤ f r := by
    rcases le_or_gt r rs with hrrs | hrsr
    · rw [← hf0]; exact hf_mono (left_mem_Icc.mpr hrs_icc.1) ⟨hr0, hrrs⟩ hr0
    · rw [← hf1]
      exact hf_anti ⟨hrsr.le, hr1⟩ (right_mem_Icc.mpr (hrs_icc.2.trans hrm_icc.2)) hr1
  dsimp [f] at hnonneg; linarith only [hnonneg]

lemma two_sub_r_sub_two_rpow_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    3862 / 10000 * r - 49 / 100 * r ^ 2 ≤ 2 - r - (2 : ℝ) ^ (1 - r) ∧
      2 - r - (2 : ℝ) ^ (1 - r) ≤ 3863 / 10000 * r - 40 / 100 * r ^ 2 := by
  have heq : (2 : ℝ) ^ (1 - r) = 2 * Real.exp (-(r * Real.log 2)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * (1 - r) =
      Real.log 2 + -(r * Real.log 2) by ring, Real.exp_add, Real.exp_log zero_lt_two]
  have hlog_lo := log_two_bounds.1
  have hlog_hi := log_two_le_tight
  have hz : 0 ≤ r * Real.log 2 := mul_nonneg hr0 (by linarith only [hlog_lo])
  have hub := exp_neg_le_poly2 hz
  have hlb := exp_neg_ge_poly3 hz
  have hlog2_sq_ub : (Real.log 2) ^ 2 ≤ (69315 / 100000 : ℝ) ^ 2 := by gcongr
  have hlog2_sq_lb : (69314 / 100000 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by gcongr
  have hlog2_cu_ub : (Real.log 2) ^ 3 ≤ (69315 / 100000 : ℝ) ^ 3 := by gcongr
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr3 : r ^ 3 ≤ (1 / 2) * r ^ 2 := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ (1 / 2) * r ^ 2 := by gcongr
  have h2r_ub : (2 : ℝ) ^ (1 - r) ≤
      2 - 2 * (69314 / 100000) * r + (69315 / 100000) ^ 2 * r ^ 2 := by
    rw [heq]
    have h1 : (69314 / 100000 : ℝ) * r ≤ r * Real.log 2 := mul_le_mul_of_nonneg_left hlog_lo hr0
      |> fun h ↦ by linarith only [h]
    have h2 : (r * Real.log 2) ^ 2 = r ^ 2 * (Real.log 2) ^ 2 := by ring
    nlinarith only [hub, h1, h2, hlog2_sq_ub, hr2]
  have h2r_lb : 2 - 2 * (69315 / 100000) * r + 40 / 100 * r ^ 2 ≤ (2 : ℝ) ^ (1 - r) := by
    rw [heq]
    have h1 : r * Real.log 2 ≤ (69315 / 100000 : ℝ) * r := mul_le_mul_of_nonneg_left hlog_hi hr0
      |> fun h ↦ by linarith only [h]
    have h2 : (r * Real.log 2) ^ 2 = r ^ 2 * (Real.log 2) ^ 2 := by ring
    have h3 : (r * Real.log 2) ^ 3 = r ^ 3 * (Real.log 2) ^ 3 := by ring
    have hcu : r ^ 3 * (Real.log 2) ^ 3 ≤ (1 / 2) * r ^ 2 * (69315 / 100000) ^ 3 := by gcongr
    nlinarith only [hlb, h1, h2, h3, hlog2_sq_lb, hcu, hr2]
  exact ⟨by linarith only [h2r_ub, hr0, hr2], by linarith only [h2r_lb, hr0, hr2]⟩

lemma two_rpow_sub_one_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    69314 / 100000 * u + 2402 / 10000 * u ^ 2 + 555 / 10000 * u ^ 3 ≤ (2 : ℝ) ^ u - 1 ∧
      (2 : ℝ) ^ u - 1 ≤ 69315 / 100000 * u + 2403 / 10000 * u ^ 2 + 62 / 1000 * u ^ 3 := by
  have heq : (2 : ℝ) ^ u = Real.exp (u * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hlog_lo := log_two_bounds.1
  have hlog_hi := log_two_le_tight
  have hz : 0 ≤ u * Real.log 2 := mul_nonneg hu0 (by linarith only [hlog_lo])
  have hz1 : u * Real.log 2 ≤ 1 := by nlinarith only [hu0, hu1, hlog_hi]
  have hlb := Real.sum_le_exp_of_nonneg hz 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hlb; norm_num at hlb
  have hub := Real.exp_bound' hz hz1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hub; norm_num at hub
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  have hu4 : u ^ 4 ≤ (1 / 2) * u ^ 3 := by
    calc u ^ 4 = u * u ^ 3 := by ring
      _ ≤ (1 / 2) * u ^ 3 := by gcongr
  have h1 : (69314 / 100000 : ℝ) * u ≤ u * Real.log 2 := by nlinarith only [hu0, hlog_lo]
  have h2 : (69314 / 100000 : ℝ) ^ 2 * u ^ 2 ≤ (u * Real.log 2) ^ 2 := by
    rw [mul_pow, mul_comm (u ^ 2)]; gcongr
  have h3 : (69314 / 100000 : ℝ) ^ 3 * u ^ 3 ≤ (u * Real.log 2) ^ 3 := by
    rw [mul_pow, mul_comm (u ^ 3)]; gcongr
  have k1 : u * Real.log 2 ≤ (69315 / 100000 : ℝ) * u := by nlinarith only [hu0, hlog_hi]
  have k2 : (u * Real.log 2) ^ 2 ≤ (69315 / 100000 : ℝ) ^ 2 * u ^ 2 := by
    rw [mul_pow, mul_comm (u ^ 2)]; gcongr
  have k3 : (u * Real.log 2) ^ 3 ≤ (69315 / 100000 : ℝ) ^ 3 * u ^ 3 := by
    rw [mul_pow, mul_comm (u ^ 3)]; gcongr
  have k4 : (u * Real.log 2) ^ 4 ≤ (69315 / 100000 : ℝ) ^ 4 * ((1 / 2) * u ^ 3) := by
    rw [mul_pow, mul_comm (u ^ 4)]; gcongr
  rw [heq]
  exact ⟨by linarith only [hlb, h1, h2, h3, hu2, hu3],
    by linarith only [hub, k1, k2, k3, k4, hu2, hu3]⟩

lemma two_rpow_half_add_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 6) :
    141421 / 100000 * (1 + 69314 / 100000 * s + 2402 / 10000 * s ^ 2) ≤
      (2 : ℝ) ^ (1 / 2 + s) ∧
      (2 : ℝ) ^ (1 / 2 + s) ≤ 141422 / 100000 *
        (1 + 69315 / 100000 * s + 2403 / 10000 * s ^ 2 + 58 / 1000 * s ^ 3) := by
  have heq : (2 : ℝ) ^ (1 / 2 + s) = Real.sqrt 2 * Real.exp (s * Real.log 2) := by
    rw [Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two,
      mul_comm (Real.log 2) s]
  have hsq_lo : 141421 / 100000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsq_hi : Real.sqrt 2 ≤ 141422 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog_lo := log_two_bounds.1
  have hlog_hi := log_two_le_tight
  have hz : 0 ≤ s * Real.log 2 := mul_nonneg hs0 (by linarith only [hlog_lo])
  have hz1 : s * Real.log 2 ≤ 1 := by nlinarith only [hs0, hs1, hlog_hi]
  have hlb := Real.sum_le_exp_of_nonneg hz 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hlb; norm_num at hlb
  have hub := Real.exp_bound' hz hz1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hub; norm_num at hub
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hs4 : s ^ 4 ≤ (1 / 6) * s ^ 3 := by
    calc s ^ 4 = s * s ^ 3 := by ring
      _ ≤ (1 / 6) * s ^ 3 := by gcongr
  have h1 : (69314 / 100000 : ℝ) * s ≤ s * Real.log 2 := by nlinarith only [hs0, hlog_lo]
  have h2 : (69314 / 100000 : ℝ) ^ 2 * s ^ 2 ≤ (s * Real.log 2) ^ 2 := by
    rw [mul_pow, mul_comm (s ^ 2)]; gcongr
  have k1 : s * Real.log 2 ≤ (69315 / 100000 : ℝ) * s := by nlinarith only [hs0, hlog_hi]
  have k2 : (s * Real.log 2) ^ 2 ≤ (69315 / 100000 : ℝ) ^ 2 * s ^ 2 := by
    rw [mul_pow, mul_comm (s ^ 2)]; gcongr
  have k3 : (s * log 2) ^ 3 ≤ (69315 / 100000) ^ 3 * s ^ 3 := by
    rw [mul_pow, mul_comm (s ^ 3)]; gcongr
  have k4 : (s * Real.log 2) ^ 4 ≤ (69315 / 100000 : ℝ) ^ 4 * ((1 / 6) * s ^ 3) := by
    rw [mul_pow, mul_comm (s ^ 4)]; gcongr
  have hexp_lo : 1 + 69314 / 100000 * s + 2402 / 10000 * s ^ 2 ≤ Real.exp (s * Real.log 2) := by
    linarith only [hlb, h1, h2, hs2]
  have hexp_hi : Real.exp (s * Real.log 2) ≤
      1 + 69315 / 100000 * s + 2403 / 10000 * s ^ 2 + 58 / 1000 * s ^ 3 := by
    linarith only [hub, k1, k2, k3, k4, hs2, hs3]
  rw [heq]
  exact ⟨mul_le_mul hsq_lo hexp_lo (by positivity) (by positivity),
    mul_le_mul hsq_hi hexp_hi (Real.exp_pos _).le (by positivity)⟩

lemma exp_neg_le_inv_sum4 {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)⁻¹ := by
  have h := Real.sum_le_exp_of_nonneg hz 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith only [h])

lemma exp_neg_le_inv_sum6 {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (exp_ge_sum7 hz)

lemma one_sub_exp_neg_ge_pade5 {x : ℝ} (hx : 0 ≤ x) :
    (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) /
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) ≤ 1 - Real.exp (-x) := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  have hd : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
  have he : Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hd (by linarith only [h])
  have heq : (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) /
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) =
      1 - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)⁻¹ := by
    field_simp [hd.ne']; ring
  linarith only [he, heq]

lemma exp_neg_sub_linear_bounds {w k τ : ℝ} (hk : 0 ≤ k) (hkw : k * w ≤ 3 / 4)
    (hτ1 : -w ≤ τ) (hτ2 : τ ≤ w) :
    0 ≤ Real.exp (-k * τ) - (1 - k * τ) ∧
      Real.exp (-k * τ) - (1 - k * τ) ≤ 7 / 10 * (k * w) ^ 2 := by
  have hlb := Real.add_one_le_exp (-k * τ)
  refine ⟨by linarith only [hlb], ?_⟩
  rcases le_or_gt τ 0 with hτ | hτ
  · set y := -k * τ
    have hy0 : 0 ≤ y := by nlinarith only [hk, hτ]
    have hy1 : y ≤ 3 / 4 := by nlinarith only [hk, hτ1, hkw]
    have hy_le : y ≤ k * w := by nlinarith only [hk, hτ1]
    have hub := Real.exp_bound' hy0 (by linarith only [hy1]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hub; norm_num at hub
    have hy3 : y ^ 3 ≤ (3 / 4) * y ^ 2 := by
      calc y ^ 3 = y * y ^ 2 := by ring
        _ ≤ (3 / 4) * y ^ 2 := by gcongr
    have hy4 : y ^ 4 ≤ (9 / 16) * y ^ 2 := by
      calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
        _ ≤ (3 / 4) ^ 2 * y ^ 2 := by gcongr
        _ = (9 / 16) * y ^ 2 := by norm_num
    have hysq : y ^ 2 ≤ (k * w) ^ 2 := by gcongr
    nlinarith only [hub, hy3, hy4, hysq, sq_nonneg y]
  · set y := k * τ
    have hy0 : 0 ≤ y := mul_nonneg hk hτ.le
    have hy_le : y ≤ k * w := mul_le_mul_of_nonneg_left hτ2 hk
    have hub := exp_neg_le_poly2 hy0
    have hysq : y ^ 2 ≤ (k * w) ^ 2 := by gcongr
    rw [show -k * τ = -y by ring]
    linarith only [hub, hysq, sq_nonneg y]

lemma exp_neg_div_four_bounds {t a b : ℝ} (ht : 0 ≤ t)
    (ha : a ≤ 1 - (t / 4) + (t / 4) ^ 2 / 2 - (t / 4) ^ 3 / 6 + (t / 4) ^ 4 / 24 -
      (t / 4) ^ 5 / 120 + (t / 4) ^ 6 / 720 - (t / 4) ^ 7 / 5040)
    (hb : 1 - (t / 4) + (t / 4) ^ 2 / 2 - (t / 4) ^ 3 / 6 + (t / 4) ^ 4 / 24 -
      (t / 4) ^ 5 / 120 + (t / 4) ^ 6 / 720 ≤ b) (ha0 : 0 ≤ a) :
    a ^ 4 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ b ^ 4 := by
  have heq : Real.exp (-t) = (Real.exp (-(t / 4))) ^ 4 := by
    rw [show -t = -(t / 4) + -(t / 4) + -(t / 4) + -(t / 4) by ring, Real.exp_add,
      Real.exp_add, Real.exp_add]; ring
  have h1 := exp_neg_ge_poly7 (by linarith only [ht] : 0 ≤ t / 4)
  have h2 := exp_neg_le_poly6 (by linarith only [ht] : 0 ≤ t / 4)
  rw [heq]
  exact ⟨pow_le_pow_left₀ ha0 (by linarith only [ha, h1]) 4,
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hb, h2]) 4⟩

lemma quad_inc_nonpos {x X c0 c1 c2 : ℝ} (hxX : x ≤ X) (hc2 : c2 ≤ 0)
    (hinc : 0 ≤ c1 + 2 * c2 * X) (hend : c0 + c1 * X + c2 * X ^ 2 ≤ 0) :
    c0 + c1 * x + c2 * x ^ 2 ≤ 0 := by
  have hfac : c0 + c1 * x + c2 * x ^ 2 =
      (c0 + c1 * X + c2 * X ^ 2) - (X - x) * (c1 + c2 * (X + x)) := by ring
  have hpos : 0 ≤ (X - x) * (c1 + c2 * (X + x)) :=
    mul_nonneg (sub_nonneg.mpr hxX) (by nlinarith only [hc2, hinc, hxX])
  linarith only [hfac, hpos, hend]

/-- Split point $t_{\mathrm{cut}}(r)$ separating the small-$t$ and asymptotic regimes. -/
@[expose] def tCut (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then max (27 / 10) (9 / (10 * r)) else 22 / 10

lemma tCut_def (r : ℝ) :
    tCut r = if r ≤ 1 / 2 then max (27 / 10) (9 / (10 * r)) else 22 / 10 := rfl

lemma tCut_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    tCut r = max (27 / 10) (9 / (10 * r)) := ite_eq_left_iff.mpr fun h ↦ absurd hr h

lemma tCut_of_gt_half {r : ℝ} (hr : 1 / 2 < r) :
    tCut r = 22 / 10 := ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)

lemma cfilHtilde_pos_at_T {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < cfilHtilde r (8 / (r * (1 - r))) := by
  set T := 8 / (r * (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hT_pos : 0 < T := div_pos (by norm_num) (mul_pos hr0 h1r)
  have hcoshr := cosh_rpow_le_half_exp (t := T) hr0.le hr1.le
  have hexp_2T : Real.exp (-2 * T) ≤ r * (1 - r) / 16 := by
    have h1 := Real.add_one_le_exp (2 * T)
    have h2 : 16 / (r * (1 - r)) ≤ Real.exp (2 * T) := by
      have : 2 * T = 16 / (r * (1 - r)) := by dsimp only [T]; ring
      linarith only [h1, this]
    rw [show -2 * T = -(2 * T) by ring, Real.exp_neg]
    have h3 : (Real.exp (2 * T))⁻¹ ≤ (16 / (r * (1 - r)))⁻¹ :=
      inv_anti₀ (div_pos (by norm_num) (mul_pos hr0 h1r)) h2
    rwa [inv_div] at h3
  have hD := two_sub_r_sub_two_rpow_ge hr0.le hr1.le
  have h2r_le : (2 : ℝ) ^ (1 - r) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hr0])
      _ = 2 := Real.rpow_one 2
  have h2r_nn : 0 ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_nonneg zero_le_two _
  have hgap : r * (1 - r) / 8 ≤ 2 - r - (2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T)) := by
    have hprod : (2 : ℝ) ^ (1 - r) * (r * Real.exp (-2 * T)) ≤ 2 * (1 * (r * (1 - r) / 16)) := by
      gcongr
    linarith only [hD, hprod]
  have he_rT : 32 / (1 - r) ^ 2 ≤ Real.exp (r * T) := by
    have hrT : r * T = 8 / (1 - r) := by dsimp only [T]; field_simp [hr0.ne', h1r.ne']
    have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ r * T by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1; norm_num at h1
    have hsq : (r * T) ^ 2 / 2 = 32 / (1 - r) ^ 2 := by rw [hrT]; field_simp [h1r.ne']; ring
    linarith only [h1, hsq, show 0 ≤ r * T by positivity]
  have hlead : 4 * r < Real.exp (r * T) *
      (2 - r - (2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T))) := by
    have hmul := mul_le_mul he_rT hgap (by positivity) (by positivity)
    have h4 : 4 * r < 32 / (1 - r) ^ 2 * (r * (1 - r) / 8) := by
      have : 32 / (1 - r) ^ 2 * (r * (1 - r) / 8) = 4 * r / (1 - r) := by
        field_simp [h1r.ne']; ring
      rw [this, lt_div_iff₀ h1r]; nlinarith only [hr0, show 1 - r < 1 by linarith only [hr0]]
    exact lt_of_lt_of_le h4 hmul
  have h1m : 1 - Real.exp (-(2 - r) * T) ≤ 1 := by linarith only [Real.exp_pos (-(2 - r) * T)]
  have h1m_nn : 0 ≤ 1 - Real.exp (-(2 - r) * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, hT_pos]))
  have h2m2T : (2 - r) * Real.exp (-2 * T) ≤ r / 8 := by
    have h1 : (2 - r) * Real.exp (-2 * T) ≤ 2 * (r * (1 - r) / 16) := by
      gcongr; linarith only [hr0]
    have h2 : r * (1 - r) ≤ r := by nlinarith only [hr0]
    linarith only [h1, h2]
  have h2r_eq : 2 * ((2 : ℝ) ^ (-r) * Real.exp (r * T) * (1 + r * Real.exp (-2 * T))) =
      Real.exp (r * T) * ((2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T))) := by
    have : 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 - r) := by
      rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    linear_combination Real.exp (r * T) * (1 + r * Real.exp (-2 * T)) * this
  have hcoshr_nn : 0 ≤ (Real.cosh T) ^ r := Real.rpow_nonneg (Real.cosh_pos T).le r
  have hr_bnd : r * (1 - Real.exp (-(2 - r) * T)) ≤ r := by
    calc r * (1 - Real.exp (-(2 - r) * T)) ≤ r * 1 := by gcongr
      _ = r := mul_one r
  have hc_bnd : 2 * (Real.cosh T) ^ r * (1 - Real.exp (-(2 - r) * T)) ≤ 2 * (Real.cosh T) ^ r := by
    calc 2 * (Real.cosh T) ^ r * (1 - Real.exp (-(2 - r) * T)) ≤ 2 * (Real.cosh T) ^ r * 1 := by
          gcongr
      _ = 2 * (Real.cosh T) ^ r := mul_one _
  have hc_le : 2 * (Real.cosh T) ^ r ≤
      Real.exp (r * T) * ((2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T))) := by
    linarith only [hcoshr, h2r_eq]
  have hring : Real.exp (r * T) * (2 - r - (2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T))) =
      (2 - r) * Real.exp (r * T) -
        Real.exp (r * T) * ((2 : ℝ) ^ (1 - r) * (1 + r * Real.exp (-2 * T))) := by ring
  have hdef_eq :
      (2 - r) * (Real.exp (r * T) - Real.exp (-2 * T)) -
        (r + 2 * (Real.cosh T) ^ r) * (1 - Real.exp (-(2 - r) * T)) =
      (2 - r) * Real.exp (r * T) - (2 - r) * Real.exp (-2 * T) -
        r * (1 - Real.exp (-(2 - r) * T)) -
        2 * (Real.cosh T) ^ r * (1 - Real.exp (-(2 - r) * T)) := by ring
  rw [cfilHtilde_def]
  linarith only [hdef_eq, hlead, hring, h2m2T, hr_bnd, hc_bnd, hc_le, hr0]

end Papers.arxiv_2510_11443
