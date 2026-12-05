module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14236.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Threshold Curve $s_2''(s_1) = h^{-1}(1/s_1^q)$, Regime Equivalence, and $s_2^*(s_1)$

This module introduces the threshold functions $B(s_2)$, $C(s_2)$, and
$h(s_2) = B(s_2)^p / C(s_2)^{p-q}$, proves strict anti-monotonicity and bijectivity of $h$ from
$(0, 1)$ onto $(1, \infty)$, defines the inverse threshold curve $s_2''(s_1) = h^{-1}(1/s_1^q)$,
establishes the exact equivalence between the sign of `bellmanBoundaryDiff` and comparison with
$s_2''(s_1)$ on $D$, characterizes $s_2^*(s_1) = \max(s_1^{(q-1)/(p-1)}, s_2''(s_1)) < s'_2(s_1)$,
and proves nonemptiness of both the Case b) regime and the empty-Case-b regime for all $1 < q < p$.

## Main declarations

- `Papers.arxiv_2501_14236.bellmanThresholdB`, `Papers.arxiv_2501_14236.bellmanThresholdC`,
  `Papers.arxiv_2501_14236.bellmanThresholdH`: auxiliary functions $B$, $C$, and $h$ on $(0, 1)$.
- `Papers.arxiv_2501_14236.hasDerivAt_bellmanThresholdH`,
  `Papers.arxiv_2501_14236.strictAntiOn_bellmanThresholdH`,
  `Papers.arxiv_2501_14236.bijOn_bellmanThresholdH`: derivative, strict decrease, and
  bijectivity $h : (0, 1) \to (1, \infty)$.
- `Papers.arxiv_2501_14236.bellmanS2DoublePrime`: $s_2''(s_1) = h^{-1}(1/s_1^q)$ on $(0, 1)$.
- `Papers.arxiv_2501_14236.bellmanBoundaryDiff_pos_iff_s2DoublePrime_lt`,
  `Papers.arxiv_2501_14236.bellmanBoundaryDiff_nonneg_iff_s2DoublePrime_le`,
  `Papers.arxiv_2501_14236.bellmanBoundaryDiff_neg_iff_lt_s2DoublePrime`: exact regime equivalence
  on $D$.
- `Papers.arxiv_2501_14236.bellmanS2Star`,
  `Papers.arxiv_2501_14236.bellmanS2Star_mem_Ico`,
  `Papers.arxiv_2501_14236.bellmanS2Star_eq_sInf`: characterization of $s_2^*(s_1)$.
- `Papers.arxiv_2501_14236.exists_s1_bellmanS2DoublePrime_gt`,
  `Papers.arxiv_2501_14236.exists_s1_bellmanS2DoublePrime_lt`: nonemptiness of both regimes for
  every $1 < q < p$.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 2 (`\label{sec:2}`,
  lines 160–178, 204, 421) and the threshold description from `[13]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-! ### Threshold Functions `B`, `C`, and `h` -/

/-- The first threshold factor `B(s₂) = 1 / s₂ + ((p - q) / q) * α_q(s₂)`. -/
noncomputable def bellmanThresholdB (p q s₂ : ℝ) : ℝ :=
  1 / s₂ + ((p - q) / q) * Real.melasAlpha q s₂

/-- Definitional expansion of `bellmanThresholdB`. -/
theorem bellmanThresholdB_def (p q s₂ : ℝ) :
    bellmanThresholdB p q s₂ = 1 / s₂ + ((p - q) / q) * Real.melasAlpha q s₂ := by rfl

/-- The second threshold factor `C(s₂) = 1 + (p / q) * α_q(s₂)`. -/
noncomputable def bellmanThresholdC (p q s₂ : ℝ) : ℝ :=
  1 + (p / q) * Real.melasAlpha q s₂

/-- Definitional expansion of `bellmanThresholdC`. -/
theorem bellmanThresholdC_def (p q s₂ : ℝ) :
    bellmanThresholdC p q s₂ = 1 + (p / q) * Real.melasAlpha q s₂ := by rfl

/-- The threshold ratio function `h(s₂) = B(s₂) ^ p / C(s₂) ^ (p - q)`. -/
noncomputable def bellmanThresholdH (p q s₂ : ℝ) : ℝ :=
  bellmanThresholdB p q s₂ ^ p / bellmanThresholdC p q s₂ ^ (p - q)

/-- Definitional expansion of `bellmanThresholdH`. -/
theorem bellmanThresholdH_def (p q s₂ : ℝ) :
    bellmanThresholdH p q s₂ =
      bellmanThresholdB p q s₂ ^ p / bellmanThresholdC p q s₂ ^ (p - q) := by rfl

private lemma inv_lt_bellmanThresholdB {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    1 / s₂ < bellmanThresholdB p q s₂ := by
  rw [bellmanThresholdB_def]
  linarith [mul_pos (div_pos (sub_pos.mpr hqp) (zero_lt_one.trans hq)) (Real.melasAlpha_pos hq hs₂)]

/-- Lower bound `1 < bellmanThresholdB p q s₂` for `1 < q < p` and `s₂ ∈ (0, 1)`. -/
theorem one_lt_bellmanThresholdB {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    1 < bellmanThresholdB p q s₂ :=
  (one_lt_one_div hs₂.1 hs₂.2).trans (inv_lt_bellmanThresholdB hq hqp hs₂)

/-- Lower bound `1 < bellmanThresholdC p q s₂` for `1 < q < p` and `s₂ ∈ (0, 1)`. -/
theorem one_lt_bellmanThresholdC {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    1 < bellmanThresholdC p q s₂ := by
  rw [bellmanThresholdC_def]
  linarith [mul_pos (div_pos (zero_lt_one.trans (hq.trans hqp)) (zero_lt_one.trans hq))
    (Real.melasAlpha_pos hq hs₂)]

private lemma bellmanThresholdC_sub_bellmanThresholdB {p q s₂ : ℝ} (hq : 1 < q)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    bellmanThresholdC p q s₂ - bellmanThresholdB p q s₂ =
      (Real.melasOmega q s₂ ^ q - 1) / s₂ := by
  rw [bellmanThresholdC_def, bellmanThresholdB_def, Real.melasAlpha_def]
  field_simp [(zero_lt_one.trans hq).ne', hs₂.1.ne']
  ring

/-- Ordering `bellmanThresholdB p q s₂ < bellmanThresholdC p q s₂` on `(0, 1)`. -/
theorem bellmanThresholdB_lt_bellmanThresholdC {p q s₂ : ℝ} (hq : 1 < q)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    bellmanThresholdB p q s₂ < bellmanThresholdC p q s₂ := by
  have hw := Real.melasOmega_mem_Ioo hq hs₂
  rw [← sub_pos, bellmanThresholdC_sub_bellmanThresholdB hq hs₂]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow hw.1 (zero_lt_one.trans hq))) hs₂.1

private lemma mul_bellmanThresholdC_lt_bellmanThresholdB {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    ((p - q) / p) * bellmanThresholdC p q s₂ < bellmanThresholdB p q s₂ := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hdiff : bellmanThresholdB p q s₂ - ((p - q) / p) * bellmanThresholdC p q s₂ =
      1 / s₂ - (p - q) / p := by
    rw [bellmanThresholdB_def, bellmanThresholdC_def]
    field_simp [hp0.ne', (zero_lt_one.trans hq).ne', hs₂.1.ne']
    ring
  have hlt : (p - q) / p < 1 / s₂ :=
    ((div_lt_one hp0).mpr (by linarith)).trans (one_lt_one_div hs₂.1 hs₂.2)
  linarith [sub_pos.mpr hlt]

private lemma hasDerivAt_melasAlpha_simp {q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Ioo 0 1) :
    HasDerivAt (Real.melasAlpha q)
      (-(Real.melasOmega q s₂ ^ q / (s₂ ^ 2 * (q - 1) * (Real.melasOmega q s₂ - 1)))) s₂ := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set w := Real.melasOmega q s₂
  have hw := Real.melasOmega_mem_Ioo hq hs₂
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have hw_sub : w - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
  have hs₂_eq : s₂ = q * w ^ (q - 1) - (q - 1) * w ^ q := by
    have h := Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hs₂)
    rwa [Real.melasFunc_def, eq_comm] at h
  have hwq : w ^ q = w ^ (q - 1) * w := by
    simpa [sub_add_cancel] using Real.rpow_add hw0 (q - 1) 1
  refine (hasDerivAt_melasAlpha hq hs₂).congr_deriv ?_
  have hpow_sum : w * (q * w ^ (q - 1) - (q - 1) * (w ^ (q - 1) * w)) +
      (q - 1) * (w - 1) * (w ^ (q - 1) * w) = w ^ (q - 1) * w := by ring
  calc
    (1 / s₂) * (-(w / ((q - 1) * (w - 1))) - w ^ q / s₂)
      = -(w * s₂ + (q - 1) * (w - 1) * w ^ q) / (s₂ ^ 2 * (q - 1) * (w - 1)) := by
        field_simp [hs₂.1.ne', hq1.ne', hw_sub]
        ring
    _ = -(w ^ q / (s₂ ^ 2 * (q - 1) * (w - 1))) := by
        rw [hs₂_eq, hwq, hpow_sum]
        ring

/-- Derivative formula for `bellmanThresholdH p q` on `(0, 1)`. -/
theorem hasDerivAt_bellmanThresholdH {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    HasDerivAt (bellmanThresholdH p q)
      ((bellmanThresholdB p q s₂ ^ (p - 1) / bellmanThresholdC p q s₂ ^ (p - q + 1)) *
        ((p / s₂ ^ 2) * (-bellmanThresholdC p q s₂ -
          ((p - q) / q) * ((Real.melasOmega q s₂ ^ q * (Real.melasOmega q s₂ ^ q - 1)) /
            (s₂ * (q - 1) * (Real.melasOmega q s₂ - 1)))))) s₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set w := Real.melasOmega q s₂
  have hw := Real.melasOmega_mem_Ioo hq hs₂
  have hw_sub : w - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
  set B := bellmanThresholdB p q s₂
  set C := bellmanThresholdC p q s₂
  have hB0 : 0 < B := zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  have hC0 : 0 < C := zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
  set Dα := -(w ^ q / (s₂ ^ 2 * (q - 1) * (w - 1)))
  have hdα := hasDerivAt_melasAlpha_simp hq hs₂
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / s₂ ^ 2)) s₂ :=
    ((hasDerivAt_inv hs₂.1.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ one_div x)).congr_deriv (by rw [one_div])
  have hdB : HasDerivAt (bellmanThresholdB p q) (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα) s₂ := by
    have hfun : ((fun x : ℝ ↦ 1 / x) + fun x : ℝ ↦ ((p - q) / q) * Real.melasAlpha q x) =
        bellmanThresholdB p q := by ext x; exact (bellmanThresholdB_def p q x).symm
    have h1 := hd_inv.add (hdα.const_mul ((p - q) / q))
    rwa [hfun] at h1
  have hdC : HasDerivAt (bellmanThresholdC p q) ((p / q) * Dα) s₂ := by
    have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) + fun x : ℝ ↦ (p / q) * Real.melasAlpha q x) =
        bellmanThresholdC p q := by ext x; exact (bellmanThresholdC_def p q x).symm
    have h1 := (hasDerivAt_const s₂ 1).add (hdα.const_mul (p / q))
    rwa [hfun, zero_add] at h1
  have hdBp : HasDerivAt (fun x ↦ bellmanThresholdB p q x ^ p)
      (p * B ^ (p - 1) * (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα)) s₂ := by
    convert hdB.rpow_const (p := p) (Or.inl hB0.ne') using 1
    ring
  have hdCq : HasDerivAt (fun x ↦ bellmanThresholdC p q x ^ (p - q))
      ((p - q) * C ^ (p - q - 1) * ((p / q) * Dα)) s₂ := by
    convert hdC.rpow_const (p := p - q) (Or.inl hC0.ne') using 1
    ring
  have hdH := hdBp.div hdCq (Real.rpow_pos_of_pos hC0 _).ne'
  have hfunH : ((fun x ↦ bellmanThresholdB p q x ^ p) /
      fun x ↦ bellmanThresholdC p q x ^ (p - q)) = bellmanThresholdH p q := by
    ext x; exact (bellmanThresholdH_def p q x).symm
  rw [hfunH] at hdH
  refine hdH.congr_deriv ?_
  have hBp : B ^ p = B ^ (p - 1) * B := by
    simpa [sub_add_cancel] using Real.rpow_add hB0 (p - 1) 1
  have hCpq : C ^ (p - q) = C ^ (p - q - 1) * C := by
    simpa [sub_add_cancel] using Real.rpow_add hC0 (p - q - 1) 1
  have hCpq1 : C ^ (p - q + 1) = C ^ (p - q - 1) * C ^ 2 := by
    have h := Real.rpow_add hC0 (p - q - 1) 2
    rw [show (p - q - 1) + 2 = p - q + 1 by ring] at h
    simpa [Real.rpow_two] using h
  have hC1_ne : C ^ (p - q - 1) ≠ 0 := (Real.rpow_pos_of_pos hC0 _).ne'
  have hCB : C - B = (w ^ q - 1) / s₂ := bellmanThresholdC_sub_bellmanThresholdB hq hs₂
  have halg : p * (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα) * C -
      (p - q) * ((p / q) * Dα) * B =
      (p / s₂ ^ 2) * (-C - ((p - q) / q) *
        ((w ^ q * (w ^ q - 1)) / (s₂ * (q - 1) * (w - 1)))) := by
    calc
      p * (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα) * C - (p - q) * ((p / q) * Dα) * B
        = -(p / s₂ ^ 2) * C + (p * (p - q) / q) * Dα * (C - B) := by ring
      _ = -(p / s₂ ^ 2) * C + (p * (p - q) / q) *
            (-(w ^ q / (s₂ ^ 2 * (q - 1) * (w - 1)))) * ((w ^ q - 1) / s₂) := by rw [hCB]
      _ = (p / s₂ ^ 2) * (-C - ((p - q) / q) *
            ((w ^ q * (w ^ q - 1)) / (s₂ * (q - 1) * (w - 1)))) := by
          field_simp [hs₂.1.ne', hq0.ne', hq1.ne', hw_sub]; ring
  rw [hBp, hCpq, hCpq1, show p * B ^ (p - 1) * (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα) *
      (C ^ (p - q - 1) * C) - B ^ (p - 1) * B * ((p - q) * C ^ (p - q - 1) * ((p / q) * Dα)) =
      B ^ (p - 1) * C ^ (p - q - 1) *
        (p * (-(1 / s₂ ^ 2) + ((p - q) / q) * Dα) * C -
          (p - q) * ((p / q) * Dα) * B) by ring, halg]
  field_simp [hC0.ne', hC1_ne]

/-- Continuity of `bellmanThresholdH p q` on `(0, 1)`. -/
theorem continuousOn_bellmanThresholdH {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ContinuousOn (bellmanThresholdH p q) (Ioo 0 1) := fun _ hs₂ ↦
  (hasDerivAt_bellmanThresholdH hq hqp hs₂).continuousAt.continuousWithinAt

/-- Strict anti-monotonicity of `bellmanThresholdH p q` on `(0, 1)` for `1 < q < p`. -/
theorem strictAntiOn_bellmanThresholdH {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictAntiOn (bellmanThresholdH p q) (Ioo 0 1) := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (continuousOn_bellmanThresholdH hq hqp) ?_
  intro s₂ hs₂
  rw [interior_Ioo] at hs₂
  rw [(hasDerivAt_bellmanThresholdH hq hqp hs₂).deriv]
  have hB0 : 0 < bellmanThresholdB p q s₂ := zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  have hC0 : 0 < bellmanThresholdC p q s₂ := zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
  have hw := Real.melasOmega_mem_Ioo hq hs₂
  have hwq : 0 < Real.melasOmega q s₂ ^ q := Real.rpow_pos_of_pos (zero_lt_one.trans hw.1) _
  have hwq_sub : 0 < Real.melasOmega q s₂ ^ q - 1 := sub_pos.mpr (Real.one_lt_rpow hw.1 hq0)
  have hterm_pos : 0 < ((p - q) / q) * ((Real.melasOmega q s₂ ^ q *
      (Real.melasOmega q s₂ ^ q - 1)) / (s₂ * (q - 1) * (Real.melasOmega q s₂ - 1))) :=
    mul_pos (div_pos hpq hq0)
      (div_pos (mul_pos hwq hwq_sub) (mul_pos (mul_pos hs₂.1 hq1) (sub_pos.mpr hw.1)))
  have hpre : 0 < bellmanThresholdB p q s₂ ^ (p - 1) / bellmanThresholdC p q s₂ ^ (p - q + 1) :=
    div_pos (Real.rpow_pos_of_pos hB0 _) (Real.rpow_pos_of_pos hC0 _)
  have hneg : -bellmanThresholdC p q s₂ - ((p - q) / q) * ((Real.melasOmega q s₂ ^ q *
      (Real.melasOmega q s₂ ^ q - 1)) / (s₂ * (q - 1) * (Real.melasOmega q s₂ - 1))) < 0 := by
    linarith
  exact mul_neg_of_pos_of_neg hpre (mul_neg_of_pos_of_neg (div_pos hp0 (sq_pos_of_pos hs₂.1)) hneg)

private lemma tendsto_melasOmega_nhdsLT_one {q : ℝ} (hq : 1 < q) :
    Tendsto (Real.melasOmega q) (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousWithinAt (Real.melasOmega q) (Icc 0 1) 1 :=
    Real.continuousOn_melasOmega hq 1 ⟨zero_le_one, le_rfl⟩
  rw [ContinuousWithinAt, Real.melasOmega_one hq] at hcont
  exact hcont.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      Ioo_subset_Icc_self)))

private lemma tendsto_melasAlpha_nhdsLT_one {q : ℝ} (hq : 1 < q) :
    Tendsto (Real.melasAlpha q) (𝓝[<] 1) (𝓝 0) := by
  have hwq : Tendsto (fun s₂ ↦ Real.melasOmega q s₂ ^ q) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ q)) :=
    ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto).comp
      (tendsto_melasOmega_nhdsLT_one hq)
  rw [Real.one_rpow] at hwq
  have hsub := ((hwq.div nhdsWithin_le_nhds one_ne_zero).sub
    (tendsto_const_nhds (x := (1 : ℝ))))
  rw [div_one, sub_self] at hsub
  exact hsub.congr (fun s₂ ↦ (Real.melasAlpha_def q s₂).symm)

private lemma tendsto_bellmanThresholdB_nhdsLT_one {p q : ℝ} (hq : 1 < q) :
    Tendsto (bellmanThresholdB p q) (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (fun s₂ : ℝ ↦ 1 / s₂) (𝓝[<] 1) (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds one_ne_zero
  have h2 : Tendsto (fun s₂ ↦ ((p - q) / q) * Real.melasAlpha q s₂) (𝓝[<] 1)
      (𝓝 (((p - q) / q) * 0)) :=
    tendsto_const_nhds.mul (tendsto_melasAlpha_nhdsLT_one hq)
  have hsum := h1.add h2
  rw [div_one, mul_zero, add_zero] at hsum
  exact hsum.congr (fun s₂ ↦ (bellmanThresholdB_def p q s₂).symm)

private lemma tendsto_bellmanThresholdC_nhdsLT_one {p q : ℝ} (hq : 1 < q) :
    Tendsto (bellmanThresholdC p q) (𝓝[<] 1) (𝓝 1) := by
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.mul (tendsto_melasAlpha_nhdsLT_one hq) :
      Tendsto (fun s₂ ↦ (p / q) * Real.melasAlpha q s₂) (𝓝[<] 1) (𝓝 ((p / q) * 0)))
  rw [mul_zero, add_zero] at hsum
  exact hsum.congr (fun s₂ ↦ (bellmanThresholdC_def p q s₂).symm)

/-- Left limit `bellmanThresholdH p q s₂ → 1` as `s₂ → 1⁻`. -/
theorem tendsto_bellmanThresholdH_nhdsLT_one {p q : ℝ} (hq : 1 < q) :
    Tendsto (bellmanThresholdH p q) (𝓝[<] 1) (𝓝 1) := by
  have hB : Tendsto (fun s₂ ↦ bellmanThresholdB p q s₂ ^ p) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ p)) :=
    ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto).comp
      (tendsto_bellmanThresholdB_nhdsLT_one hq)
  have hC : Tendsto (fun s₂ ↦ bellmanThresholdC p q s₂ ^ (p - q)) (𝓝[<] 1)
      (𝓝 ((1 : ℝ) ^ (p - q))) :=
    ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto).comp
      (tendsto_bellmanThresholdC_nhdsLT_one hq)
  rw [Real.one_rpow] at hB hC
  have hdiv := hB.div hC one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr (fun s₂ ↦ (bellmanThresholdH_def p q s₂).symm)

/-- Positivity bound `1 < bellmanThresholdH p q s₂` on `(0, 1)` for `1 < q < p`. -/
theorem one_lt_bellmanThresholdH {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₂ : s₂ ∈ Ioo 0 1) :
    1 < bellmanThresholdH p q s₂ := by
  set u := (s₂ + 1) / 2 with hu_eq
  have hu : u ∈ Ioo 0 1 := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have hev : ∀ᶠ v in 𝓝[<] 1, bellmanThresholdH p q v ≤ bellmanThresholdH p q u := by
    filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
    exact (strictAntiOn_bellmanThresholdH hq hqp hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1).le
  exact (le_of_tendsto (tendsto_bellmanThresholdH_nhdsLT_one hq) hev).trans_lt
    (strictAntiOn_bellmanThresholdH hq hqp hs₂ hu (by linarith [hs₂.2]))

/-- Explicit lower bound `((p - q) / p) ^ (p - q) * s₂ ^ (-q) < bellmanThresholdH p q s₂` on
`(0, 1)` for `1 < q < p`. -/
theorem mul_rpow_lt_bellmanThresholdH {p q s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : s₂ ∈ Ioo 0 1) :
    ((p - q) / p) ^ (p - q) * s₂ ^ (-q) < bellmanThresholdH p q s₂ := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hB0 : 0 < bellmanThresholdB p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  have hC0 : 0 < bellmanThresholdC p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
  have hCB : bellmanThresholdC p q s₂ < (p / (p - q)) * bellmanThresholdB p q s₂ := by
    have h1 := mul_lt_mul_of_pos_left (mul_bellmanThresholdC_lt_bellmanThresholdB hq hqp hs₂)
      (div_pos hp0 hpq)
    have hid : (p / (p - q)) * (((p - q) / p) * bellmanThresholdC p q s₂) =
        bellmanThresholdC p q s₂ := by field_simp [hp0.ne', hpq.ne']
    rwa [hid] at h1
  have hCpq : bellmanThresholdC p q s₂ ^ (p - q) <
      (p / (p - q)) ^ (p - q) * bellmanThresholdB p q s₂ ^ (p - q) := by
    have hpow := Real.rpow_lt_rpow hC0.le hCB hpq
    rwa [Real.mul_rpow (div_pos hp0 hpq).le hB0.le] at hpow
  have hdiv_lt : bellmanThresholdB p q s₂ ^ p /
      ((p / (p - q)) ^ (p - q) * bellmanThresholdB p q s₂ ^ (p - q)) <
      bellmanThresholdH p q s₂ := by
    rw [bellmanThresholdH_def]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hB0 _) (Real.rpow_pos_of_pos hC0 _) hCpq
  have hBp : bellmanThresholdB p q s₂ ^ p =
      bellmanThresholdB p q s₂ ^ q * bellmanThresholdB p q s₂ ^ (p - q) := by
    rw [← Real.rpow_add hB0]
    congr 1
    ring
  have hpow_simp : bellmanThresholdB p q s₂ ^ p /
      ((p / (p - q)) ^ (p - q) * bellmanThresholdB p q s₂ ^ (p - q)) =
      ((p - q) / p) ^ (p - q) * bellmanThresholdB p q s₂ ^ q := by
    rw [hBp, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hB0 _).ne', div_eq_mul_inv, mul_comm,
      ← Real.inv_rpow (div_pos hp0 hpq).le, inv_div]
  have hinv_lt : s₂ ^ (-q) < bellmanThresholdB p q s₂ ^ q := by
    have h2 : (1 / s₂) ^ q < bellmanThresholdB p q s₂ ^ q := Real.rpow_lt_rpow
      (div_pos one_pos hs₂.1).le (inv_lt_bellmanThresholdB hq hqp hs₂) (zero_lt_one.trans hq)
    rwa [one_div, Real.inv_rpow hs₂.1.le, ← Real.rpow_neg hs₂.1.le] at h2
  have hmul_lt := mul_lt_mul_of_pos_left hinv_lt (Real.rpow_pos_of_pos (div_pos hpq hp0) (p - q))
  rw [← hpow_simp] at hmul_lt
  exact hmul_lt.trans hdiv_lt

/-- Bijectivity of `bellmanThresholdH p q` from `(0, 1)` onto `(1, +∞)`. -/
theorem bijOn_bellmanThresholdH {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    BijOn (bellmanThresholdH p q) (Ioo 0 1) (Ioi 1) := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  refine ⟨fun _ hs₂ ↦ one_lt_bellmanThresholdH hq hqp hs₂,
    (strictAntiOn_bellmanThresholdH hq hqp).injOn, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hev : ∀ᶠ b in 𝓝[<] 1, b ∈ Ioo 0 1 ∧ bellmanThresholdH p q b < y :=
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((tendsto_bellmanThresholdH_nhdsLT_one hq).eventually (Iio_mem_nhds hy))
  obtain ⟨b, hb_mem, hb_lt⟩ := hev.exists
  set c := ((p - q) / p) ^ (p - q)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hpq hp0) _
  set a := min (1 / 2) ((c / y) ^ (1 / q))
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hc0 hy0) _)
  have ha_mem : a ∈ Ioo 0 1 := ⟨ha_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have haq : a ^ q ≤ c / y := by
    have hpow := Real.rpow_le_rpow ha_pos.le (min_le_right (1 / 2) _) hq0.le
    rwa [← Real.rpow_mul (div_pos hc0 hy0).le, one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hy_le_low : y ≤ c * a ^ (-q) := by
    rwa [Real.rpow_neg ha_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos ha_pos _),
      ← le_div_iff₀' hy0]
  have ha_gt : y < bellmanThresholdH p q a :=
    hy_le_low.trans_lt (mul_rpow_lt_bellmanThresholdH hq hqp ha_mem)
  have hab : a < b := by
    by_contra! hle
    have hanti := (strictAntiOn_bellmanThresholdH hq hqp).antitoneOn hb_mem ha_mem hle
    linarith
  have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx ↦ ⟨ha_pos.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_bellmanThresholdH hq hqp).mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨s₂, hsub hs₂_Icc, hs₂_eq⟩

/-! ### Inverse Threshold Curve `bellmanS2DoublePrime` -/

/-- The inverse threshold curve `s''₂(s₁) = h⁻¹(1 / s₁^q)`. -/
noncomputable def bellmanS2DoublePrime (p q s₁ : ℝ) : ℝ :=
  Function.invFunOn (bellmanThresholdH p q) (Ioo 0 1) (1 / s₁ ^ q)

/-- Definitional expansion of `bellmanS2DoublePrime`. -/
theorem bellmanS2DoublePrime_def (p q s₁ : ℝ) :
    bellmanS2DoublePrime p q s₁ =
      Function.invFunOn (bellmanThresholdH p q) (Ioo 0 1) (1 / s₁ ^ q) := by rfl

private lemma exists_bellmanS2DoublePrime {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    ∃ s₂ ∈ Ioo (0 : ℝ) 1, bellmanThresholdH p q s₂ = 1 / s₁ ^ q :=
  (bijOn_bellmanThresholdH hq hqp).surjOn
    (one_lt_one_div (Real.rpow_pos_of_pos hs₁.1 _)
      (Real.rpow_lt_one hs₁.1.le hs₁.2 (zero_lt_one.trans hq)))

/-- Membership `bellmanS2DoublePrime p q s₁ ∈ (0, 1)` for `s₁ ∈ (0, 1)`. -/
theorem bellmanS2DoublePrime_mem_Ioo {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanS2DoublePrime p q s₁ ∈ Ioo 0 1 := by
  rw [bellmanS2DoublePrime_def]
  exact Function.invFunOn_mem (exists_bellmanS2DoublePrime hq hqp hs₁)

/-- Defining inverse identity `bellmanThresholdH p q (bellmanS2DoublePrime p q s₁) = 1 / s₁ ^ q`.
-/
theorem bellmanThresholdH_bellmanS2DoublePrime {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanThresholdH p q (bellmanS2DoublePrime p q s₁) = 1 / s₁ ^ q := by
  rw [bellmanS2DoublePrime_def]
  exact Function.invFunOn_eq (exists_bellmanS2DoublePrime hq hqp hs₁)

/-- Equivalence characterization `s₂ = bellmanS2DoublePrime p q s₁` on `(0, 1)`. -/
theorem eq_bellmanS2DoublePrime_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    s₂ = bellmanS2DoublePrime p q s₁ ↔ bellmanThresholdH p q s₂ = 1 / s₁ ^ q := by
  constructor
  · rintro rfl
    exact bellmanThresholdH_bellmanS2DoublePrime hq hqp hs₁
  · intro heq
    exact (strictAntiOn_bellmanThresholdH hq hqp).injOn hs₂
      (bellmanS2DoublePrime_mem_Ioo hq hqp hs₁)
      (heq.trans (bellmanThresholdH_bellmanS2DoublePrime hq hqp hs₁).symm)

private lemma bellmanS2DoublePrime_lt_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    bellmanS2DoublePrime p q s₁ < s₂ ↔ bellmanThresholdH p q s₂ < 1 / s₁ ^ q := by
  rw [← bellmanThresholdH_bellmanS2DoublePrime hq hqp hs₁]
  exact ((strictAntiOn_bellmanThresholdH hq hqp).lt_iff_gt
    hs₂ (bellmanS2DoublePrime_mem_Ioo hq hqp hs₁)).symm

private lemma lt_bellmanS2DoublePrime_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    s₂ < bellmanS2DoublePrime p q s₁ ↔ 1 / s₁ ^ q < bellmanThresholdH p q s₂ := by
  rw [← bellmanThresholdH_bellmanS2DoublePrime hq hqp hs₁]
  exact ((strictAntiOn_bellmanThresholdH hq hqp).lt_iff_gt
    (bellmanS2DoublePrime_mem_Ioo hq hqp hs₁) hs₂).symm

/-- Strict monotonicity of `bellmanS2DoublePrime p q` on `(0, 1)` for `1 < q < p`. -/
theorem strictMonoOn_bellmanS2DoublePrime {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (bellmanS2DoublePrime p q) (Ioo 0 1) := by
  intro a ha b hb hlt
  have hdiv_lt : 1 / b ^ q < 1 / a ^ q :=
    div_lt_div_of_pos_left one_pos (Real.rpow_pos_of_pos ha.1 _)
      (Real.rpow_lt_rpow ha.1.le hlt (zero_lt_one.trans hq))
  rw [← bellmanThresholdH_bellmanS2DoublePrime hq hqp ha,
    ← bellmanThresholdH_bellmanS2DoublePrime hq hqp hb] at hdiv_lt
  exact ((strictAntiOn_bellmanThresholdH hq hqp).lt_iff_gt
    (bellmanS2DoublePrime_mem_Ioo hq hqp hb)
    (bellmanS2DoublePrime_mem_Ioo hq hqp ha)).mp hdiv_lt

/-! ### Exact Regime Equivalence on `bellmanDomain` -/

private lemma bellmanBoundaryDiff_eq_mul_sub {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanBoundaryDiff p q s₁ s₂ =
      q * (bellmanT0 p q s₁ s₂ ^ (p - q) - s₁ * bellmanThresholdB p q s₂) := by
  rw [bellmanBoundaryDiff_eq hq hqp hs, bellmanThresholdB_def, Real.melasAlpha_def]
  field_simp [(zero_lt_one.trans hq).ne']
  ring

private lemma strictMonoOn_thresholdTheta {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (fun v : ℝ ↦ v ^ (p / (p - q)) - (p / (p - q)) * v) (Ici 1) := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro v hv
    exact ((Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hv).ne')).sub
      ((hasDerivAt_id v).const_mul (p / (p - q)))).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ici] at hv
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (p / (p - q)) - (p / (p - q)) * x)
        ((p / (p - q)) * v ^ (p / (p - q) - 1) - (p / (p - q)) * 1) v :=
      (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hv).ne')).sub
        ((hasDerivAt_id v).const_mul (p / (p - q)))
    rw [hd.deriv]
    have hexp : p / (p - q) - 1 = q / (p - q) := by field_simp [hpq.ne']; ring
    rw [hexp, show (p / (p - q)) * v ^ (q / (p - q)) - (p / (p - q)) * 1 =
      (p / (p - q)) * (v ^ (q / (p - q)) - 1) by ring]
    exact mul_pos (div_pos hp0 hpq) (sub_pos.mpr (Real.one_lt_rpow hv (div_pos hq0 hpq)))

private lemma rpow_mul_B_pow_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    ((s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q))) ^ (p - q) =
      s₁ ^ (p - q) * (s₁ ^ q * bellmanThresholdB p q s₂ ^ p) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hB0 : 0 < bellmanThresholdB p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  rw [← Real.rpow_mul (mul_pos hs₁.1 hB0).le, div_mul_cancel₀ _ hpq.ne',
    Real.mul_rpow hs₁.1.le hB0.le, show s₁ ^ p = s₁ ^ (p - q) * s₁ ^ q by
      rw [← Real.rpow_add hs₁.1]; congr 1; ring, mul_assoc]

private lemma rpow_lt_mul_bellmanThresholdC_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    (s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q)) < s₁ * bellmanThresholdC p q s₂ ↔
      bellmanThresholdH p q s₂ < 1 / s₁ ^ q := by
  have hB0 : 0 < bellmanThresholdB p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  have hC0 : 0 < bellmanThresholdC p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (mul_pos hs₁.1 hB0).le _)
      (mul_pos hs₁.1 hC0).le (sub_pos.mpr hqp),
    rpow_mul_B_pow_eq hq hqp hs₁ hs₂, Real.mul_rpow hs₁.1.le hC0.le,
    mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hs₁.1 _), bellmanThresholdH_def,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hC0 _) (Real.rpow_pos_of_pos hs₁.1 _),
    one_mul, mul_comm (bellmanThresholdB p q s₂ ^ p) (s₁ ^ q)]

private lemma mul_bellmanThresholdC_lt_rpow_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo 0 1) :
    s₁ * bellmanThresholdC p q s₂ < (s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q)) ↔
      1 / s₁ ^ q < bellmanThresholdH p q s₂ := by
  have hB0 : 0 < bellmanThresholdB p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
  have hC0 : 0 < bellmanThresholdC p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
  rw [← Real.rpow_lt_rpow_iff (mul_pos hs₁.1 hC0).le
      (Real.rpow_nonneg (mul_pos hs₁.1 hB0).le _) (sub_pos.mpr hqp),
    rpow_mul_B_pow_eq hq hqp hs₁ hs₂, Real.mul_rpow hs₁.1.le hC0.le,
    mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hs₁.1 _), bellmanThresholdH_def,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hs₁.1 _) (Real.rpow_pos_of_pos hC0 _),
    one_mul, mul_comm (bellmanThresholdB p q s₂ ^ p) (s₁ ^ q)]

private lemma thresholdTheta_bellmanT0_sub {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    let θ := fun v : ℝ ↦ v ^ (p / (p - q)) - (p / (p - q)) * v
    θ (s₁ * bellmanThresholdB p q s₂) - θ (bellmanT0 p q s₁ s₂ ^ (p - q)) =
      (s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q)) - s₁ * bellmanThresholdC p q s₂ := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  intro θ
  have ht₀0 : 0 < bellmanT0 p q s₁ s₂ := zero_lt_one.trans (bellmanT0_gt_one hq hqp hs)
  have hθv : θ (bellmanT0 p q s₁ s₂ ^ (p - q)) = s₁ - (p / (p - q)) * (s₁ / s₂) := by
    dsimp only [θ]
    rw [← Real.rpow_mul ht₀0.le, mul_div_cancel₀ _ hpq.ne']
    exact bellmanT0_spec hq hqp hs
  rw [hθv]
  dsimp only [θ]
  rw [bellmanThresholdB_def, bellmanThresholdC_def]
  field_simp [(zero_lt_one.trans hq).ne', hpq.ne']
  ring

private lemma bellmanBoundaryDiff_sign_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    (0 < bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanThresholdH p q s₂ < 1 / s₁ ^ q) ∧
      (bellmanBoundaryDiff p q s₁ s₂ < 0 ↔ 1 / s₁ ^ q < bellmanThresholdH p q s₂) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have hv₀1 : 1 < bellmanT0 p q s₁ s₂ ^ (p - q) :=
    Real.one_lt_rpow (bellmanT0_gt_one hq hqp hs) hpq
  have hmul_neg : ∀ x : ℝ, q * x < 0 ↔ x < 0 := fun x ↦
    ⟨fun h ↦ neg_of_mul_neg_right h hq0.le, fun h ↦ mul_neg_of_pos_of_neg hq0 h⟩
  rw [bellmanBoundaryDiff_eq_mul_sub hq hqp hs, mul_pos_iff_of_pos_left hq0, hmul_neg,
    sub_pos, sub_neg]
  by_cases hsB_le : s₁ * bellmanThresholdB p q s₂ ≤ 1
  · have hp_ge : 1 ≤ p / (p - q) := (one_le_div hpq).mpr (by linarith)
    have hpow_lt : (s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q)) <
        s₁ * bellmanThresholdC p q s₂ := by
      have hle : (s₁ * bellmanThresholdB p q s₂) ^ (p / (p - q)) ≤
          s₁ * bellmanThresholdB p q s₂ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (mul_pos hs₁.1 (zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂))) hsB_le hp_ge
      exact hle.trans_lt
        (mul_lt_mul_of_pos_left (bellmanThresholdB_lt_bellmanThresholdC hq hs₂) hs₁.1)
    have hlt_H : bellmanThresholdH p q s₂ < 1 / s₁ ^ q :=
      (rpow_lt_mul_bellmanThresholdC_iff hq hqp hs₁ hs₂).mp hpow_lt
    exact ⟨iff_of_true (hsB_le.trans_lt hv₀1) hlt_H,
      iff_of_false (hsB_le.trans_lt hv₀1).not_gt hlt_H.not_gt⟩
  · push Not at hsB_le
    have hmono := strictMonoOn_thresholdTheta hq hqp
    have hsub := thresholdTheta_bellmanT0_sub hq hqp hs
    dsimp only at hsub
    refine ⟨?_, ?_⟩
    · rw [← hmono.lt_iff_lt hsB_le.le hv₀1.le, ← sub_neg, hsub, sub_neg,
        rpow_lt_mul_bellmanThresholdC_iff hq hqp hs₁ hs₂]
    · rw [← hmono.lt_iff_lt hv₀1.le hsB_le.le, ← sub_pos, hsub, sub_pos,
        mul_bellmanThresholdC_lt_rpow_iff hq hqp hs₁ hs₂]

/-- Equivalence `0 < bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanThresholdH p q s₂ < 1 / s₁ ^ q` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_pos_iff_lt_bellmanThresholdH {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    0 < bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanThresholdH p q s₂ < 1 / s₁ ^ q :=
  (bellmanBoundaryDiff_sign_iff hq hqp hs).1

/-- Equivalence `bellmanBoundaryDiff p q s₁ s₂ < 0 ↔ 1 / s₁ ^ q < bellmanThresholdH p q s₂` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_neg_iff_bellmanThresholdH_lt {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanBoundaryDiff p q s₁ s₂ < 0 ↔ 1 / s₁ ^ q < bellmanThresholdH p q s₂ :=
  (bellmanBoundaryDiff_sign_iff hq hqp hs).2

/-- Equivalence `bellmanBoundaryDiff p q s₁ s₂ = 0 ↔ bellmanThresholdH p q s₂ = 1 / s₁ ^ q` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_eq_zero_iff_eq_bellmanThresholdH {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanBoundaryDiff p q s₁ s₂ = 0 ↔ bellmanThresholdH p q s₂ = 1 / s₁ ^ q := by
  have hpos := bellmanBoundaryDiff_pos_iff_lt_bellmanThresholdH hq hqp hs
  have hneg := bellmanBoundaryDiff_neg_iff_bellmanThresholdH_lt hq hqp hs
  constructor <;> intro h
  · rcases lt_trichotomy (bellmanThresholdH p q s₂) (1 / s₁ ^ q) with hlt | heq | hgt
    · exact False.elim ((hpos.mpr hlt).ne' h)
    · exact heq
    · exact False.elim ((hneg.mpr hgt).ne h)
  · rcases lt_trichotomy (bellmanBoundaryDiff p q s₁ s₂) 0 with hlt | heq | hgt
    · exact False.elim ((hneg.mp hlt).ne' h)
    · exact heq
    · exact False.elim ((hpos.mp hgt).ne h)

/-- Equivalence `0 < bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanS2DoublePrime p q s₁ < s₂` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_pos_iff_s2DoublePrime_lt {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    0 < bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanS2DoublePrime p q s₁ < s₂ :=
  (bellmanBoundaryDiff_pos_iff_lt_bellmanThresholdH hq hqp hs).trans
    (bellmanS2DoublePrime_lt_iff hq hqp (bellmanDomain_s₁_mem_Ioo hq hqp hs)
      (bellmanDomain_s₂_mem_Ioo hq hqp hs)).symm

/-- Equivalence `bellmanBoundaryDiff p q s₁ s₂ < 0 ↔ s₂ < bellmanS2DoublePrime p q s₁` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_neg_iff_lt_s2DoublePrime {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanBoundaryDiff p q s₁ s₂ < 0 ↔ s₂ < bellmanS2DoublePrime p q s₁ :=
  (bellmanBoundaryDiff_neg_iff_bellmanThresholdH_lt hq hqp hs).trans
    (lt_bellmanS2DoublePrime_iff hq hqp (bellmanDomain_s₁_mem_Ioo hq hqp hs)
      (bellmanDomain_s₂_mem_Ioo hq hqp hs)).symm

/-- Equivalence `0 ≤ bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanS2DoublePrime p q s₁ ≤ s₂` on
`bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_nonneg_iff_s2DoublePrime_le {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    0 ≤ bellmanBoundaryDiff p q s₁ s₂ ↔ bellmanS2DoublePrime p q s₁ ≤ s₂ := by
  rw [← not_lt, ← not_lt]
  exact not_congr (bellmanBoundaryDiff_neg_iff_lt_s2DoublePrime hq hqp hs)

/-! ### Regime Threshold `bellmanS2Star` -/

/-- The regime threshold `s₂^*(s₁) = max (s₁ ^ ((q - 1) / (p - 1))) (s''₂(s₁))`. -/
noncomputable def bellmanS2Star (p q s₁ : ℝ) : ℝ :=
  max (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2DoublePrime p q s₁)

/-- Definitional expansion of `bellmanS2Star`. -/
theorem bellmanS2Star_def (p q s₁ : ℝ) :
    bellmanS2Star p q s₁ = max (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2DoublePrime p q s₁) := by rfl

/-- Strict separation `bellmanS2DoublePrime p q s₁ < bellmanS2Prime p q s₁` on `(0, 1)`. -/
theorem bellmanS2DoublePrime_lt_bellmanS2Prime {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanS2DoublePrime p q s₁ < bellmanS2Prime p q s₁ := by
  obtain ⟨_, _, _, hreg_pos, _, _⟩ := lemma_2_1 hq hqp hs₁
  exact (bellmanBoundaryDiff_pos_iff_s2DoublePrime_lt hq hqp
    (bellmanS2Prime_mem_bellmanDomain hq hqp hs₁)).mp hreg_pos

/-- Membership `bellmanS2Star p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Prime p q s₁)`. -/
theorem bellmanS2Star_mem_Ico {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanS2Star p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) (bellmanS2Prime p q s₁) := by
  rw [bellmanS2Star_def]
  exact ⟨le_max_left _ _,
    max_lt (rpow_lt_bellmanS2Prime hq hqp hs₁)
      (bellmanS2DoublePrime_lt_bellmanS2Prime hq hqp hs₁)⟩

/-- Domain membership `(s₁, bellmanS2Star p q s₁) ∈ bellmanDomain p q`. -/
theorem bellmanS2Star_mem_bellmanDomain {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    (s₁, bellmanS2Star p q s₁) ∈ bellmanDomain p q := by
  have hmem := bellmanS2Star_mem_Ico hq hqp hs₁
  exact (mem_bellmanDomain_iff hq hqp).mpr
    ⟨hs₁.1, hs₁.2, hmem.1, hmem.2.trans (bellmanS2Prime_mem_Ioo hq hqp hs₁).2⟩

/-- Characterization of `[bellmanS2Star p q s₁, 1)` inside `[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem mem_Ico_bellmanS2Star_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1) :
    bellmanS2Star p q s₁ ≤ s₂ ↔ 0 ≤ bellmanBoundaryDiff p q s₁ s₂ := by
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  rw [bellmanS2Star_def, max_le_iff, and_iff_right hs₂.1]
  exact (bellmanBoundaryDiff_nonneg_iff_s2DoublePrime_le hq hqp hsD).symm

/-- Characterization of `(bellmanS2Star p q s₁, 1)` inside `(s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem mem_Ioo_bellmanS2Star_iff {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1) :
    bellmanS2Star p q s₁ < s₂ ↔ 0 < bellmanBoundaryDiff p q s₁ s₂ := by
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1.le, hs₂.2⟩
  rw [bellmanS2Star_def, max_lt_iff, and_iff_right hs₂.1]
  exact (bellmanBoundaryDiff_pos_iff_s2DoublePrime_lt hq hqp hsD).symm

/-- Infimum characterization of `bellmanS2Star p q s₁` as the minimum of the interior regime on
`[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem bellmanS2Star_eq_sInf {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanS2Star p q s₁ =
      sInf {s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 | 0 ≤ bellmanBoundaryDiff p q s₁ s₂} := by
  have hmem := bellmanS2Star_mem_Ico hq hqp hs₁
  have hs_Ico : bellmanS2Star p q s₁ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
    ⟨hmem.1, hmem.2.trans (bellmanS2Prime_mem_Ioo hq hqp hs₁).2⟩
  set S := {s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 | 0 ≤ bellmanBoundaryDiff p q s₁ s₂}
  have hleast : IsLeast S (bellmanS2Star p q s₁) :=
    ⟨⟨hs_Ico, (mem_Ico_bellmanS2Star_iff hq hqp hs₁ hs_Ico).mp le_rfl⟩,
      fun _ hs₂ ↦ (mem_Ico_bellmanS2Star_iff hq hqp hs₁ hs₂.1).mpr hs₂.2⟩
  exact hleast.csInf_eq.symm

/-! ### Nonemptiness of Both Regimes for All `1 < q < p` -/

private lemma tendsto_slope_rpow_nhdsLT_one {q : ℝ} (hq : 1 < q) :
    Tendsto (fun s₂ ↦ (Real.melasOmega q s₂ ^ q - 1) / (Real.melasOmega q s₂ - 1))
      (𝓝[<] 1) (𝓝 q) := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * (1 : ℝ) ^ (q - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd
  have hne : ∀ᶠ s₂ in 𝓝[<] 1, Real.melasOmega q s₂ ≠ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s₂ hs₂
    exact (Real.melasOmega_mem_Ioo hq hs₂).1.ne'
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_melasOmega_nhdsLT_one hq) hne)).congr' ?_
  filter_upwards [hne] with s₂ _
  simp [slope_def_field, Real.one_rpow]

/-- For every `1 < q < p`, there exists `s₁ ∈ (0, 1)` where the Case b) boundary regime is
nonempty (`s₁ ^ ((q - 1) / (p - 1)) < bellmanS2DoublePrime p q s₁`). -/
theorem exists_s1_bellmanS2DoublePrime_gt {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ s₁ ∈ Ioo 0 1, s₁ ^ ((q - 1) / (p - 1)) < bellmanS2DoublePrime p q s₁ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set c : ℝ := q * ((p - 1) / (q - 1))
  let Φ : ℝ → ℝ := fun s₂ ↦ Real.log (bellmanThresholdH p q s₂) + c * Real.log s₂
  let Φ' : ℝ → ℝ := fun s₂ ↦
    -(p / (s₂ ^ 2 * bellmanThresholdB p q s₂)) -
      (p * (p - q) / (q * (q - 1) * s₂ ^ 3 * bellmanThresholdB p q s₂ *
        bellmanThresholdC p q s₂)) * Real.melasOmega q s₂ ^ q *
        ((Real.melasOmega q s₂ ^ q - 1) / (Real.melasOmega q s₂ - 1)) +
      c / s₂
  have hΦ_tend : Tendsto Φ (𝓝[<] 1) (𝓝 0) := by
    have hlogH : Tendsto (fun s₂ ↦ Real.log (bellmanThresholdH p q s₂)) (𝓝[<] 1)
        (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_bellmanThresholdH_nhdsLT_one hq)
    have hlogS : Tendsto (fun s₂ : ℝ ↦ c * Real.log s₂) (𝓝[<] 1) (𝓝 (c * Real.log 1)) :=
      tendsto_const_nhds.mul
        ((Real.continuousAt_log one_ne_zero).tendsto.comp nhdsWithin_le_nhds)
    simpa [Φ] using hlogH.add hlogS
  have hd_Φ : ∀ s₂ ∈ Ioo 0 1, HasDerivAt Φ (Φ' s₂) s₂ := by
    intro s₂ hs₂
    have hB0 : 0 < bellmanThresholdB p q s₂ :=
      zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂)
    have hC0 : 0 < bellmanThresholdC p q s₂ :=
      zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂)
    have hd1 := (hasDerivAt_bellmanThresholdH hq hqp hs₂).log
      (zero_lt_one.trans (one_lt_bellmanThresholdH hq hqp hs₂)).ne'
    refine (hd1.add ((Real.hasDerivAt_log hs₂.1.ne').const_mul c)).congr_deriv ?_
    dsimp only [Φ']
    have hBp : bellmanThresholdB p q s₂ ^ p =
        bellmanThresholdB p q s₂ ^ (p - 1) * bellmanThresholdB p q s₂ := by
      simpa [sub_add_cancel] using Real.rpow_add hB0 (p - 1) 1
    have hCpq : bellmanThresholdC p q s₂ ^ (p - q + 1) =
        bellmanThresholdC p q s₂ ^ (p - q) * bellmanThresholdC p q s₂ := by
      simpa using Real.rpow_add hC0 (p - q) 1
    rw [bellmanThresholdH_def, hBp, hCpq]
    field_simp [hs₂.1.ne', hB0.ne', hC0.ne', (Real.rpow_pos_of_pos hB0 _).ne',
      (Real.rpow_pos_of_pos hC0 _).ne', hq0.ne', hq1.ne',
      (sub_pos.mpr (Real.melasOmega_mem_Ioo hq hs₂).1).ne']
  have hΦ'_tend : Tendsto Φ' (𝓝[<] 1) (𝓝 (-((p - q) * (p - 1) / (q - 1)))) := by
    have hB := tendsto_bellmanThresholdB_nhdsLT_one (p := p) hq
    have hC := tendsto_bellmanThresholdC_nhdsLT_one (p := p) hq
    have hwq : Tendsto (fun s₂ ↦ Real.melasOmega q s₂ ^ q) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ q)) :=
      ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto).comp
        (tendsto_melasOmega_nhdsLT_one hq)
    rw [Real.one_rpow] at hwq
    have hs2_tend : Tendsto (fun s₂ : ℝ ↦ s₂) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht1 : Tendsto (fun s₂ ↦ -(p / (s₂ ^ 2 * bellmanThresholdB p q s₂))) (𝓝[<] 1)
        (𝓝 (-(p / (1 ^ 2 * 1)))) :=
      (tendsto_const_nhds.div ((hs2_tend.pow 2).mul hB) (by norm_num)).neg
    have hden2 : Tendsto (fun s₂ ↦ q * (q - 1) * s₂ ^ 3 * bellmanThresholdB p q s₂ *
        bellmanThresholdC p q s₂) (𝓝[<] 1) (𝓝 (q * (q - 1) * 1 ^ 3 * 1 * 1)) :=
      (((tendsto_const_nhds.mul (hs2_tend.pow 3)).mul hB).mul hC)
    have ht2 : Tendsto (fun s₂ ↦ (p * (p - q) / (q * (q - 1) * s₂ ^ 3 *
        bellmanThresholdB p q s₂ * bellmanThresholdC p q s₂)) * Real.melasOmega q s₂ ^ q *
        ((Real.melasOmega q s₂ ^ q - 1) / (Real.melasOmega q s₂ - 1))) (𝓝[<] 1)
        (𝓝 ((p * (p - q) / (q * (q - 1) * 1 ^ 3 * 1 * 1)) * 1 * q)) :=
      ((tendsto_const_nhds.div hden2 (by positivity)).mul hwq).mul
        (tendsto_slope_rpow_nhdsLT_one hq)
    have ht3 : Tendsto (fun s₂ : ℝ ↦ c / s₂) (𝓝[<] 1) (𝓝 (c / 1)) :=
      tendsto_const_nhds.div hs2_tend one_ne_zero
    have hlim_eq : -(p / (1 ^ 2 * 1)) -
        (p * (p - q) / (q * (q - 1) * 1 ^ 3 * 1 * 1)) * 1 * q + c / 1 =
        -((p - q) * (p - 1) / (q - 1)) := by
      dsimp only [c]; field_simp [hq0.ne', hq1.ne']; ring
    rw [← hlim_eq]
    exact (ht1.sub ht2).add ht3
  obtain ⟨a, ha_lt, ha_neg⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp
    (hΦ'_tend.eventually (Iio_mem_nhds (neg_neg_of_pos (div_pos (mul_pos hpq hp1) hq1))))
  set a₀ := max a (1 / 2)
  have ha₀_lt : a₀ < 1 := max_lt ha_lt (by norm_num)
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsub : Ioo a₀ 1 ⊆ Ioo 0 1 := fun x hx ↦ ⟨ha₀_pos.trans hx.1, hx.2⟩
  have hΦ_anti : StrictAntiOn Φ (Ioo a₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo a₀ 1)
      (fun x hx ↦ (hd_Φ x (hsub hx)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hd_Φ x (hsub hx)).deriv]
    exact ha_neg ⟨(le_max_left a (1 / 2)).trans_lt hx.1, hx.2⟩
  set s₂ := (a₀ + 1) / 2 with hs₂_eq
  have hs₂_a : s₂ ∈ Ioo a₀ 1 := ⟨by linarith, by linarith⟩
  have hs₂_Ioo : s₂ ∈ Ioo 0 1 := hsub hs₂_a
  have hΦ_pos : 0 < Φ s₂ := by
    set u := (s₂ + 1) / 2 with hu_eq
    have hu_a : u ∈ Ioo a₀ 1 := ⟨by linarith [hs₂_a.1], by linarith [hs₂_a.2]⟩
    have hev_le : ∀ᶠ v in 𝓝[<] 1, Φ v ≤ Φ u := by
      filter_upwards [Ioo_mem_nhdsLT hu_a.2] with v hv
      exact (hΦ_anti hu_a ⟨hu_a.1.trans hv.1, hv.2⟩ hv.1).le
    exact (le_of_tendsto hΦ_tend hev_le).trans_lt (hΦ_anti hs₂_a hu_a (by linarith [hs₂_a.2]))
  set s₁ := s₂ ^ ((p - 1) / (q - 1))
  have hs₁_Ioo : s₁ ∈ Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hs₂_Ioo.1 _,
      Real.rpow_lt_one hs₂_Ioo.1.le hs₂_Ioo.2 (div_pos hp1 hq1)⟩
  have hs₁_rpow : s₁ ^ ((q - 1) / (p - 1)) = s₂ := by
    dsimp only [s₁]
    rw [← Real.rpow_mul hs₂_Ioo.1.le, div_mul_div_cancel₀ hq1.ne', div_self hp1.ne', Real.rpow_one]
  have hH_pos : 0 < bellmanThresholdH p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdH hq hqp hs₂_Ioo)
  have hs₁q_pos : 0 < s₁ ^ q := Real.rpow_pos_of_pos hs₁_Ioo.1 _
  have hlog_eq : c * Real.log s₂ = Real.log (s₁ ^ q) := by
    dsimp only [c, s₁]; rw [Real.log_rpow hs₁_Ioo.1, Real.log_rpow hs₂_Ioo.1]; ring
  have hlog_pos : 0 < Real.log (bellmanThresholdH p q s₂ * s₁ ^ q) := by
    rw [Real.log_mul hH_pos.ne' hs₁q_pos.ne', ← hlog_eq]; exact hΦ_pos
  refine ⟨s₁, hs₁_Ioo, ?_⟩
  rw [hs₁_rpow]
  exact (lt_bellmanS2DoublePrime_iff hq hqp hs₁_Ioo hs₂_Ioo).mpr
    ((div_lt_iff₀ hs₁q_pos).mpr ((Real.log_pos_iff (mul_pos hH_pos hs₁q_pos).le).mp hlog_pos))

/-- For every `1 < q < p`, there exists `s₁ ∈ (0, 1)` where the Case b) boundary regime is
empty (`bellmanS2DoublePrime p q s₁ < s₁ ^ ((q - 1) / (p - 1))`). -/
theorem exists_s1_bellmanS2DoublePrime_lt {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ s₁ ∈ Ioo 0 1, bellmanS2DoublePrime p q s₁ < s₁ ^ ((q - 1) / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans (hq.trans hqp)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  set M : ℝ := 1 + ((p - q) / q) * (q / (q - 1)) ^ q
  have hM1 : 1 < M := by
    linarith [mul_pos (div_pos hpq hq0) (Real.rpow_pos_of_pos (div_pos hq0 hq1) q)]
  have hM0 : 0 < M := zero_lt_one.trans hM1
  set e : ℝ := q * (p - q) / (q - 1)
  have he0 : 0 < e := div_pos (mul_pos hq0 hpq) hq1
  set s₂ : ℝ := (1 / 2) * M ^ (-(p / e))
  have hMr_lt : M ^ (-(p / e)) < 1 := by
    rw [Real.rpow_neg hM0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hM1 (div_pos hp0 he0))
  have hMr0 : 0 < M ^ (-(p / e)) := Real.rpow_pos_of_pos hM0 _
  have hs₂_pos : 0 < s₂ := mul_pos (by norm_num) hMr0
  have hs₂_lt : s₂ < 1 := by dsimp only [s₂]; linarith
  have hs₂_Ioo : s₂ ∈ Ioo 0 1 := ⟨hs₂_pos, hs₂_lt⟩
  have hB_ub : bellmanThresholdB p q s₂ < M / s₂ := by
    have hw := Real.melasOmega_mem_Ioo hq hs₂_Ioo
    have hwq_lt := Real.rpow_lt_rpow (zero_lt_one.trans hw.1).le hw.2 hq0
    have hα_lt : Real.melasAlpha q s₂ < (q / (q - 1)) ^ q / s₂ := by
      rw [Real.melasAlpha_def]; linarith [div_lt_div_of_pos_right hwq_lt hs₂_pos]
    rw [bellmanThresholdB_def]
    have hmul_lt := mul_lt_mul_of_pos_left hα_lt (div_pos hpq hq0)
    have hadd_eq : 1 / s₂ + ((p - q) / q) * ((q / (q - 1)) ^ q / s₂) = M / s₂ := by
      dsimp only [M]; ring
    linarith
  have hB0 : 0 < bellmanThresholdB p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdB hq hqp hs₂_Ioo)
  have hC0 : 0 < bellmanThresholdC p q s₂ :=
    zero_lt_one.trans (one_lt_bellmanThresholdC hq hqp hs₂_Ioo)
  have hC_lb : 1 / s₂ < bellmanThresholdC p q s₂ :=
    (inv_lt_bellmanThresholdB hq hqp hs₂_Ioo).trans
      (bellmanThresholdB_lt_bellmanThresholdC hq hs₂_Ioo)
  have hH_ub : bellmanThresholdH p q s₂ < M ^ p * s₂ ^ (-q) := by
    have h1a := div_lt_div_of_pos_right (Real.rpow_lt_rpow hB0.le hB_ub hp0)
      (Real.rpow_pos_of_pos hC0 (p - q))
    have h1b := div_lt_div_of_pos_left (Real.rpow_pos_of_pos (div_pos hM0 hs₂_pos) p)
      (Real.rpow_pos_of_pos (div_pos one_pos hs₂_pos) (p - q))
      (Real.rpow_lt_rpow (div_pos one_pos hs₂_pos).le hC_lb hpq)
    have h2 : (M / s₂) ^ p / (1 / s₂) ^ (p - q) = M ^ p * s₂ ^ (-q) := by
      rw [Real.div_rpow hM0.le hs₂_pos.le, one_div, Real.inv_rpow hs₂_pos.le, div_inv_eq_mul,
        div_eq_mul_inv, ← Real.rpow_neg hs₂_pos.le, mul_assoc, ← Real.rpow_add hs₂_pos]
      congr 2; ring
    rw [bellmanThresholdH_def]
    exact (h1a.trans h1b).trans_eq h2
  have hs₂e : s₂ ^ e < (M ^ p)⁻¹ := by
    have hpow := Real.rpow_lt_rpow hs₂_pos.le (by dsimp only [s₂]; linarith [hMr0] :
      s₂ < M ^ (-(p / e))) he0
    rwa [← Real.rpow_mul hM0.le, neg_mul, div_mul_cancel₀ _ he0.ne',
      Real.rpow_neg hM0.le] at hpow
  have hMp_lt : M ^ p < s₂ ^ (-e) := by
    rw [Real.rpow_neg hs₂_pos.le, ← inv_inv (M ^ p)]
    exact (inv_lt_inv₀ (inv_pos.mpr (Real.rpow_pos_of_pos hM0 _))
      (Real.rpow_pos_of_pos hs₂_pos _)).mpr hs₂e
  set s₁ := s₂ ^ ((p - 1) / (q - 1))
  have hs₁_Ioo : s₁ ∈ Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hs₂_pos _, Real.rpow_lt_one hs₂_pos.le hs₂_lt (div_pos hp1 hq1)⟩
  have hs₁_rpow : s₁ ^ ((q - 1) / (p - 1)) = s₂ := by
    dsimp only [s₁]
    rw [← Real.rpow_mul hs₂_pos.le, div_mul_div_cancel₀ hq1.ne', div_self hp1.ne', Real.rpow_one]
  have hs₁_invq : 1 / s₁ ^ q = s₂ ^ (-e) * s₂ ^ (-q) := by
    dsimp only [s₁]
    rw [← Real.rpow_mul hs₂_pos.le, one_div, ← Real.rpow_neg hs₂_pos.le,
      ← Real.rpow_add hs₂_pos]
    congr 1; dsimp only [e]; field_simp [hq1.ne']; ring
  refine ⟨s₁, hs₁_Ioo, ?_⟩
  rw [hs₁_rpow]
  exact (bellmanS2DoublePrime_lt_iff hq hqp hs₁_Ioo hs₂_Ioo).mpr
    (by rw [hs₁_invq]; exact hH_ub.trans (mul_lt_mul_of_pos_right hMp_lt
      (Real.rpow_pos_of_pos hs₂_pos _)))

end Papers.arxiv_2501_14236
