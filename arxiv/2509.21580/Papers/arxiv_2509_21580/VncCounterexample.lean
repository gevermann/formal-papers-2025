/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Hadjisavvas, Felipe Lara,
   "Characterizations of Strongly Quasiconvex Functions", arXiv:2509.21580,
   https://arxiv.org/abs/2509.21580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21580/README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vladimirov–Nesterov–Chekanov Counterexamples

Formalization (under standard Lean axioms) of the counterexamples in Section 1 of Nicolas
Hadjisavvas and Felipe Lara, *Characterizations of Strongly Quasiconvex Functions*
(`arXiv:2509.21580v1`, `Had-Lara-2025.tex`, lines 149–190).

Section 1 examines the classical one-dimensional differential inequality lemma of Vladimirov,
Nesterov, and Chekanov (`[VNC-2, p. 22]`) used to deduce strong quasiconvexity from a first-order
gradient condition. Hadjisavvas and Lara observe that when the differential inequality
$$g'(u)(u - v) \ge \kappa(|u - v|)\,|u - v|$$
is assumed only at points $u \in [0, a]$ satisfying $g(u) \ge g(a)$, the function $g$ need not be
quasiconvex (`vnc_example_2`). In fact, the integral conclusion
$$g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$$
itself fails under those printed hypotheses (`vnc_lemma_1_counterexample`,
`not_vladimirov_nesterov_chekanov_lemma_printed`,
`not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt`). The repaired lemma under
the pairwise sublevel comparison $g(u) \ge g(v)$ is formalized in
`Papers.arxiv_2509_21580.VncRepaired`.

## Main declarations

* `vncExampleKappa`, `vncExampleG`: the concrete functions $\kappa$ and $g$ on $[0, 4]$ showing
  that the endpoint-restricted Vladimirov–Nesterov–Chekanov differential inequality does not imply
  quasiconvexity.
* `vnc_example_2`: combined verification of all properties of `vncExampleKappa` and `vncExampleG`,
  including `¬ QuasiconvexOn ℝ (Set.Icc 0 4) vncExampleG`.
* `vncDisproofKappa`, `vncDisproofG`: smooth polynomial witness on $[0, 1]$ refuting the integral
  conclusion when the differential inequality is assumed only for $g(u) \ge g(a)$.
* `vnc_lemma_1_counterexample`, `not_vladimirov_nesterov_chekanov_lemma_printed`,
  `not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt`: formal disproof of the
  unamended statement (both as literally printed and after restricting to differentiability points
  with $\lambda \in (0, 1)$).

## Source correspondence

* `Had-Lara-2025.tex`, Section 1, Example 2 (lines 173–185, `\eqref{r:gk}`): `vncExampleKappa`,
  `vncExampleG`, `integrableOn_vncExampleKappa`, `absolutelyContinuousOnInterval_vncExampleG`,
  `setOf_vncExampleG_four_le`, `vncExampleG_deriv_ineq`, `not_quasiconvexOn_vncExampleG`,
  `vnc_example_2`.
* `Had-Lara-2025.tex`, Section 1, Lemma 1 (lines 154–168, quoted from `[VNC-2, p. 22]`):
  disproved as printed by `vncDisproofKappa`, `vncDisproofG`, `vnc_lemma_1_counterexample`,
  `not_vladimirov_nesterov_chekanov_lemma_printed`, and
  `not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt`.

## Formalization Notes

As discussed by Hadjisavvas and Lara in Section 1 (lines 170–190), the quoted Lemma 1 from
`[VNC-2, p. 22]` states the differential inequality only for $u, v \in [0, a]$ with
$g(u) \ge g(a)$ (and prints $\lambda \in \,]0, a[$ for the convex-combination parameter
$\lambda \in \,]0, 1[$). Both the intermediate quasiconvexity claim and the final integral estimate
fail under $g(u) \ge g(a)$ alone (`vnc_example_2`, `vnc_lemma_1_counterexample`).
-/

public section

namespace Papers.arxiv_2509_21580

open Filter MeasureTheory Set

/-! ### 1. Non-quasiconvexity example on `[0, 4]` -/

/-- Step-at-the-endpoint modulus function $\kappa(t) = \mathbf{1}_{\{4\}}(t)$ on $\mathbb{R}$,
vanishing on $[0, 4)$ and taking the value $1$ at $t = 4$. -/
noncomputable def vncExampleKappa (t : ℝ) : ℝ :=
  if t = 4 then 1 else 0

lemma vncExampleKappa_def (t : ℝ) : vncExampleKappa t = if t = 4 then 1 else 0 := by
  rfl

@[simp, grind =]
lemma vncExampleKappa_four : vncExampleKappa 4 = 1 := by
  simp [vncExampleKappa]

/-- `vncExampleKappa` vanishes away from $4$. -/
lemma vncExampleKappa_of_ne_four {t : ℝ} (ht : t ≠ 4) : vncExampleKappa t = 0 := by
  simp [vncExampleKappa, ht]

/-- `vncExampleKappa` vanishes on the half-open interval $[0, 4)$. -/
lemma vncExampleKappa_of_mem_Ico {t : ℝ} (ht : t ∈ Ico 0 4) : vncExampleKappa t = 0 :=
  vncExampleKappa_of_ne_four ht.2.ne

@[simp, grind =]
lemma vncExampleKappa_zero : vncExampleKappa 0 = 0 := by
  simp [vncExampleKappa]

/-- Nonnegativity of `vncExampleKappa` on all of $\mathbb{R}$. -/
lemma vncExampleKappa_nonneg (t : ℝ) : 0 ≤ vncExampleKappa t := by
  rw [vncExampleKappa_def]
  split_ifs <;> norm_num

/-- Lebesgue integrability of `vncExampleKappa` on $[0, 4]$. -/
theorem integrableOn_vncExampleKappa : IntegrableOn vncExampleKappa (Icc 0 4) := by
  refine (integrableOn_zero (s := Icc (0 : ℝ) 4) (μ := volume)).congr_fun_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [volume.ae_ne (4 : ℝ)] with t ht
  exact (vncExampleKappa_of_ne_four ht).symm

/-- Existence of a point in $[0, 4]$ at which `vncExampleKappa` is nonzero. -/
theorem exists_vncExampleKappa_ne_zero : ∃ t ∈ Icc (0 : ℝ) 4, vncExampleKappa t ≠ 0 :=
  ⟨4, ⟨by norm_num, le_rfl⟩, by simp⟩

/-- Quartic polynomial $g(t) = -9 + (t - 1)^2 (t - 3)^2$ on $\mathbb{R}$, satisfying endpoint
boundary conditions $g(0) = g(4) = 0$ with an interior local maximum $g(2) = -8 > -9 = g(1) = g(3)$.
-/
def vncExampleG (t : ℝ) : ℝ :=
  -9 + (t - 1) ^ 2 * (t - 3) ^ 2

lemma vncExampleG_def (t : ℝ) : vncExampleG t = -9 + (t - 1) ^ 2 * (t - 3) ^ 2 := by
  rfl

@[simp, grind =]
lemma vncExampleG_zero : vncExampleG 0 = 0 := by
  norm_num [vncExampleG]

@[simp, grind =]
lemma vncExampleG_one : vncExampleG 1 = -9 := by
  norm_num [vncExampleG]

@[simp, grind =]
lemma vncExampleG_two : vncExampleG 2 = -8 := by
  norm_num [vncExampleG]

@[simp, grind =]
lemma vncExampleG_three : vncExampleG 3 = -9 := by
  norm_num [vncExampleG]

@[simp, grind =]
lemma vncExampleG_four : vncExampleG 4 = 0 := by
  norm_num [vncExampleG]

/-- Factored form $g(t) = -t(4 - t)((t - 2)^2 + 2)$ exhibiting strict negativity on $(0, 4)$. -/
lemma vncExampleG_eq_factored (t : ℝ) :
    vncExampleG t = -t * (4 - t) * ((t - 2) ^ 2 + 2) := by
  rw [vncExampleG_def]
  ring

/-- Absolute continuity of the polynomial `vncExampleG` on $[0, 4]$. -/
theorem absolutelyContinuousOnInterval_vncExampleG :
    AbsolutelyContinuousOnInterval vncExampleG 0 4 := by
  have hcd : ContDiffOn ℝ 1 vncExampleG (uIcc 0 4) := by
    rw [show vncExampleG = fun t : ℝ ↦ -9 + (t - 1) ^ 2 * (t - 3) ^ 2 from rfl]
    fun_prop
  exact hcd.absolutelyContinuousOnInterval

/-- On $[0, 4]$, the superlevel set $\{u \in [0, 4] \mid g(4) \le g(u)\}$ of `vncExampleG`
consists solely of the endpoints $0$ and $4$. -/
theorem setOf_vncExampleG_four_le :
    {u ∈ Icc (0 : ℝ) 4 | vncExampleG 4 ≤ vncExampleG u} = {0, 4} := by
  ext u
  simp only [mem_ofPred_eq, mem_Icc, vncExampleG_four, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hu0, hu4⟩, hgu⟩
    rw [vncExampleG_eq_factored] at hgu
    by_contra! hne
    have hu0' : 0 < u := lt_of_le_of_ne hu0 hne.1.symm
    have hu4' : u < 4 := lt_of_le_of_ne hu4 hne.2
    have hpos : 0 < u * (4 - u) * ((u - 2) ^ 2 + 2) := by positivity
    linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Pointwise derivative formula $g'(t) = 4(t - 1)(t - 2)(t - 3)$ for `vncExampleG`. -/
lemma hasDerivAt_vncExampleG (t : ℝ) :
    HasDerivAt vncExampleG (4 * (t - 1) * (t - 2) * (t - 3)) t := by
  have h1 := ((hasDerivAt_id' t).sub_const 1).pow 2
  have h3 := ((hasDerivAt_id' t).sub_const 3).pow 2
  exact ((h1.mul h3).const_add (-9)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

/-- Explicit `deriv` formula $g'(t) = 4(t - 1)(t - 2)(t - 3)$ for `vncExampleG`. -/
lemma deriv_vncExampleG (t : ℝ) :
    deriv vncExampleG t = 4 * (t - 1) * (t - 2) * (t - 3) :=
  (hasDerivAt_vncExampleG t).deriv

lemma deriv_vncExampleG_zero : deriv vncExampleG 0 = -24 := by
  rw [deriv_vncExampleG]
  norm_num

lemma deriv_vncExampleG_four : deriv vncExampleG 4 = 24 := by
  rw [deriv_vncExampleG]
  norm_num

/-- `vncExampleKappa` and `vncExampleG` satisfy the differential inequality
$\kappa(|u - v|)\,|u - v| \le g'(u)(u - v)$ for every $u, v \in [0, 4]$ with $g(4) \le g(u)$. -/
theorem vncExampleG_deriv_ineq :
    ∀ u ∈ Icc (0 : ℝ) 4, vncExampleG 4 ≤ vncExampleG u →
      ∀ v ∈ Icc (0 : ℝ) 4, vncExampleKappa |u - v| * |u - v| ≤ deriv vncExampleG u * (u - v) := by
  intro u hu hgu v hv
  have hu_pair : u = 0 ∨ u = 4 := by
    have hmem : u ∈ {w ∈ Icc (0 : ℝ) 4 | vncExampleG 4 ≤ vncExampleG w} := ⟨hu, hgu⟩
    rwa [setOf_vncExampleG_four_le, mem_insert_iff, mem_singleton_iff] at hmem
  rcases hu_pair with rfl | rfl
  · rw [deriv_vncExampleG_zero, zero_sub, abs_neg, abs_of_nonneg hv.1]
    rcases eq_or_lt_of_le hv.2 with rfl | hv4
    · norm_num
    · rw [vncExampleKappa_of_ne_four hv4.ne]
      linarith [hv.1]
  · have h4v : 0 ≤ 4 - v := sub_nonneg.mpr hv.2
    rw [deriv_vncExampleG_four, abs_of_nonneg h4v]
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · norm_num
    · rw [vncExampleKappa_of_ne_four (by linarith)]
      linarith

/-- `vncExampleG` is not quasiconvex on $[0, 4]$ because $g(1) = g(3) = -9 < -8 = g(2)$. -/
theorem not_quasiconvexOn_vncExampleG : ¬ QuasiconvexOn ℝ (Icc 0 4) vncExampleG := by
  intro hqc
  have hmid := (quasiconvexOn_iff_le_max.mp hqc).2
    (show (1 : ℝ) ∈ Icc 0 4 by norm_num)
    (show (3 : ℝ) ∈ Icc 0 4 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have harg : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rw [harg, vncExampleG_two, vncExampleG_one, vncExampleG_three] at hmid
  norm_num at hmid

/-- Complete verification that `vncExampleKappa` and `vncExampleG` satisfy all hypotheses of the
endpoint-restricted differential inequality on $[0, 4]$ while `vncExampleG` fails to be
quasiconvex on $[0, 4]$. -/
theorem vnc_example_2 :
    (∀ t ∈ Icc (0 : ℝ) 4, 0 ≤ vncExampleKappa t) ∧
      IntegrableOn vncExampleKappa (Icc 0 4) ∧
      (∃ t ∈ Icc (0 : ℝ) 4, vncExampleKappa t ≠ 0) ∧
      vncExampleKappa 0 = 0 ∧
      AbsolutelyContinuousOnInterval vncExampleG 0 4 ∧
      vncExampleG 0 = 0 ∧
      vncExampleG 4 = 0 ∧
      {u ∈ Icc (0 : ℝ) 4 | vncExampleG 4 ≤ vncExampleG u} = {0, 4} ∧
      deriv vncExampleG 0 = -24 ∧
      deriv vncExampleG 4 = 24 ∧
      (∀ u ∈ Icc (0 : ℝ) 4, vncExampleG 4 ≤ vncExampleG u →
        ∀ v ∈ Icc (0 : ℝ) 4,
          vncExampleKappa |u - v| * |u - v| ≤ deriv vncExampleG u * (u - v)) ∧
      ¬ QuasiconvexOn ℝ (Icc 0 4) vncExampleG :=
  ⟨fun t _ ↦ vncExampleKappa_nonneg t,
    integrableOn_vncExampleKappa,
    exists_vncExampleKappa_ne_zero,
    vncExampleKappa_zero,
    absolutelyContinuousOnInterval_vncExampleG,
    vncExampleG_zero,
    vncExampleG_four,
    setOf_vncExampleG_four_le,
    deriv_vncExampleG_zero,
    deriv_vncExampleG_four,
    vncExampleG_deriv_ineq,
    not_quasiconvexOn_vncExampleG⟩

/-! ### 2. Disproof of the unamended integral bound on `[0, 1]` -/

/-- Linear modulus function $\kappa(t) = t$ used to refute the integral bound on $[0, 1]$ when the
differential inequality is imposed only for $g(u) \ge g(a)$. -/
def vncDisproofKappa (t : ℝ) : ℝ :=
  t

lemma vncDisproofKappa_def (t : ℝ) : vncDisproofKappa t = t := by
  rfl

@[simp, grind =]
lemma vncDisproofKappa_apply (t : ℝ) : vncDisproofKappa t = t := by
  rfl

/-- Quartic polynomial $g(t) = -t(1 - t)\bigl(\tfrac{1}{10} + 2(2t - 1)^2\bigr)$ on $\mathbb{R}$,
negative on $(0, 1)$ with steep endpoint slopes $g'(0) = -\tfrac{21}{10}$ and
$g'(1) = \tfrac{21}{10}$ yet shallow midpoint value $g(\tfrac{1}{2}) = -\tfrac{1}{40}$. -/
noncomputable def vncDisproofG (t : ℝ) : ℝ :=
  -t * (1 - t) * (1 / 10 + 2 * (2 * t - 1) ^ 2)

lemma vncDisproofG_def (t : ℝ) :
    vncDisproofG t = -t * (1 - t) * (1 / 10 + 2 * (2 * t - 1) ^ 2) := by
  rfl

@[simp, grind =]
lemma vncDisproofG_zero : vncDisproofG 0 = 0 := by
  norm_num [vncDisproofG]

@[simp, grind =]
lemma vncDisproofG_one : vncDisproofG 1 = 0 := by
  norm_num [vncDisproofG]

@[simp, grind =]
lemma vncDisproofG_half : vncDisproofG 2⁻¹ = -1 / 40 := by
  norm_num [vncDisproofG]

private lemma hasDerivAt_vncDisproofG (t : ℝ) :
    HasDerivAt vncDisproofG (32 * t ^ 3 - 48 * t ^ 2 + 101 / 5 * t - 21 / 10) t := by
  have hpoly : vncDisproofG =
      fun x : ℝ ↦ 8 * x ^ 4 - 16 * x ^ 3 + 101 / 10 * x ^ 2 - 21 / 10 * x := by
    ext x
    rw [vncDisproofG_def]
    ring
  rw [hpoly]
  have h4 : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 4) (8 * (4 * t ^ 3 * 1)) t :=
    ((hasDerivAt_id t).pow 4).const_mul 8
  have h3 : HasDerivAt (fun x : ℝ ↦ 16 * x ^ 3) (16 * (3 * t ^ 2 * 1)) t :=
    ((hasDerivAt_id t).pow 3).const_mul 16
  have h2 : HasDerivAt (fun x : ℝ ↦ 101 / 10 * x ^ 2) (101 / 10 * (2 * t ^ 1 * 1)) t :=
    ((hasDerivAt_id t).pow 2).const_mul (101 / 10)
  have h1 : HasDerivAt (fun x : ℝ ↦ 21 / 10 * x) (21 / 10 * 1) t :=
    (hasDerivAt_id t).const_mul (21 / 10)
  convert ((h4.sub h3).add h2).sub h1 using 1
  ring

lemma deriv_vncDisproofG_zero : deriv vncDisproofG 0 = -21 / 10 := by
  rw [(hasDerivAt_vncDisproofG 0).deriv]
  norm_num

lemma deriv_vncDisproofG_one : deriv vncDisproofG 1 = 21 / 10 := by
  rw [(hasDerivAt_vncDisproofG 1).deriv]
  norm_num

private lemma integral_vncDisproofKappa : ∫ t in (0 : ℝ)..1, vncDisproofKappa t = 1 / 2 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (vncDisproofKappa t) t := by
    intro t _
    exact (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      (by simp [vncDisproofKappa_apply])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- Concrete counterexample on $[0, 1]$ (`a = 1`, where $(0, a) = (0, 1)$) satisfying every
standing and endpoint-restricted assumption of the unamended Vladimirov–Nesterov–Chekanov lemma,
yet violating $g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$ at $\lambda = 1/2$. -/
theorem vnc_lemma_1_counterexample :
    (0 : ℝ) < 1 ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vncDisproofKappa t) ∧
        IntegrableOn vncDisproofKappa (Icc 0 1) ∧
        (∃ t ∈ Icc (0 : ℝ) 1, vncDisproofKappa t ≠ 0) ∧
        vncDisproofKappa 0 = 0) ∧
      (AbsolutelyContinuousOnInterval vncDisproofG 0 1 ∧
        vncDisproofG 0 = 0 ∧
        vncDisproofG 1 ≤ 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        vncDisproofG 1 ≤ vncDisproofG u →
          vncDisproofKappa |u - v| * |u - v| ≤ deriv vncDisproofG u * (u - v)) ∧
      (∃ l ∈ Ioo (0 : ℝ) 1,
        -l * (1 - l) * (∫ t in (0 : ℝ)..1, vncDisproofKappa t) < vncDisproofG (l * 1)) := by
  refine ⟨by norm_num, ⟨?_, ?_, ?_, by simp⟩, ⟨?_, vncDisproofG_zero, by simp⟩, ?_, ?_⟩
  · exact fun t ht ↦ ht.1
  · exact continuous_id.continuousOn.integrableOn_Icc
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  · have hcd : ContDiffOn ℝ 1 vncDisproofG (uIcc 0 1) := by
      rw [show vncDisproofG = fun t : ℝ ↦ -t * (1 - t) * (1 / 10 + 2 * (2 * t - 1) ^ 2) from rfl]
      fun_prop
    exact hcd.absolutelyContinuousOnInterval
  · intro u hu v hv hgu
    rw [vncDisproofG_one] at hgu
    have hu_end : u = 0 ∨ u = 1 := by
      by_contra! hne
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 hne.1.symm
      have hu1 : u < 1 := lt_of_le_of_ne hu.2 hne.2
      rw [vncDisproofG_def] at hgu
      have hpos : 0 < u * (1 - u) * (1 / 10 + 2 * (2 * u - 1) ^ 2) := by positivity
      linarith
    rcases hu_end with rfl | rfl
    · rw [deriv_vncDisproofG_zero, zero_sub, abs_neg, abs_of_nonneg hv.1, vncDisproofKappa_apply]
      nlinarith [hv.1, hv.2]
    · have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
      rw [deriv_vncDisproofG_one, abs_of_nonneg h1v, vncDisproofKappa_apply]
      nlinarith [hv.1, hv.2]
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rw [integral_vncDisproofKappa, mul_one, one_div, vncDisproofG_half]
    norm_num

/-- Negation of the universal statement of the unamended Vladimirov–Nesterov–Chekanov lemma
(even when the differential inequality is required at every point $u \in [0, a]$ with
$g(a) \le g(u)$). -/
theorem not_vladimirov_nesterov_chekanov_lemma_printed :
    ¬ (∀ a > (0 : ℝ), ∀ κ g : ℝ → ℝ,
      (∀ t ∈ Icc 0 a, 0 ≤ κ t) →
      IntegrableOn κ (Icc 0 a) →
      (∃ t ∈ Icc 0 a, κ t ≠ 0) →
      κ 0 = 0 →
      AbsolutelyContinuousOnInterval g 0 a →
      g 0 = 0 →
      g a ≤ 0 →
      (∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, g a ≤ g u →
        κ |u - v| * |u - v| ≤ deriv g u * (u - v)) →
      ∀ l ∈ Ioo 0 a, g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t) := by
  intro hall
  obtain ⟨ha, ⟨hκ_nn, hκ_int, hκ_ne, hκ0⟩, ⟨hg_ac, hg0, hga⟩, hderiv, ⟨l, hl, hlt⟩⟩ :=
    vnc_lemma_1_counterexample
  have hle := hall 1 ha vncDisproofKappa vncDisproofG hκ_nn hκ_int hκ_ne hκ0
    hg_ac hg0 hga hderiv l hl
  linarith

/-- Even after restricting the differential inequality to differentiability points of $g$ and
restricting $\lambda$ to $(0, 1)$, imposing the inequality only when $g(a) \le g(u)$ still fails
to imply $g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$. -/
theorem not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt :
    ¬ (∀ a > (0 : ℝ), ∀ κ g : ℝ → ℝ,
      (∀ t ∈ Icc 0 a, 0 ≤ κ t) →
      IntegrableOn κ (Icc 0 a) →
      (∃ t ∈ Icc 0 a, κ t ≠ 0) →
      κ 0 = 0 →
      AbsolutelyContinuousOnInterval g 0 a →
      g 0 = 0 →
      g a ≤ 0 →
      (∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u → ∀ v ∈ Icc 0 a, g a ≤ g u →
        κ |u - v| * |u - v| ≤ deriv g u * (u - v)) →
      ∀ l ∈ Ioo 0 1, g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t) := by
  intro hall
  obtain ⟨ha, ⟨hκ_nn, hκ_int, hκ_ne, hκ0⟩, ⟨hg_ac, hg0, hga⟩, hderiv, ⟨l, hl, hlt⟩⟩ :=
    vnc_lemma_1_counterexample
  have hle := hall 1 ha vncDisproofKappa vncDisproofG hκ_nn hκ_int hκ_ne hκ0
    hg_ac hg0 hga (fun u hu _ v hv hgu ↦ hderiv u hu v hv hgu) l hl
  linarith

end Papers.arxiv_2509_21580
