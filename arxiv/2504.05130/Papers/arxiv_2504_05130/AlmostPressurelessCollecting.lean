module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessThermal

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lagrangian Almost-Pressureless Navier–Stokes–Fourier System: Collecting A Priori Estimates

Formalization of Section 3.3 (`\label{subsec:collecting-nsf}`,
`\label{nsf:020}`–`\label{nsf:032}`) of Xin Liu, *Viscous pressureless
flows with free boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

Combining the velocity, acceleration, and thermal Grönwall estimates from
`AlmostPressurelessEstimates`, `AlmostPressurelessAccel`, and `AlmostPressurelessThermal` with
uniform decay rate $\mathfrak{c}_1 = \min(c_4, c_7)$ and source constant
$\mathfrak{c}_2 = \max(c_5, c_6, c_8, c_9)$, we establish:
1. The nonlinear self-consistent master energy inequality `\eqref{nsf:029}`:
   $$\mathcal{E}(t) \le C_{\mathrm{base}}(\mathcal{E}_0 + \mathcal{E}_0^3) +
     \frac{1}{M^4}\mathcal{E}(t)\,Q(\mathcal{E}(t)).$$
2. Closure of the uniform energy bound $\mathcal{E}(t) \le 2 C_{\mathrm{base}}(\mathcal{E}_0 +
   \mathcal{E}_0^3)$ and the higher-order gradient decay bound `\eqref{nsf:031}`
   on $[0, T]$ for sufficiently large $M$.
3. Global closure of the *a priori* temperature integral hypothesis `\eqref{asmp:aprior}` on
   $[0, \infty)$ via the continuity bootstrap principle.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccCol {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceCol {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_col_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceCol hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma contOn_space_integral_col {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, f (x, s)) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous (hf.mono hsub)) (ε / 4) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hslice : ∀ r ∈ Set.Ici (0 : ℝ), ContinuousOn (fun x ↦ f (x, r)) (Set.Icc (-1) 1) :=
    fun r hr ↦ hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hr⟩
  rw [← intervalIntegral.integral_sub (intIccCol (by norm_num) (hslice s hs))
    (intIccCol (by norm_num) (hslice t₀ ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (f (x, s) - f (x, t₀))|
        ≤ ∫ x in (-1 : ℝ)..1, |f (x, s) - f (x, t₀)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccCol (by norm_num) ((hslice s hs).sub (hslice t₀ ht₀)).abs)
            intervalIntegrable_const
          intro x hx
          have hd : dist (x, s) (x, t₀) < δ₀ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact lt_of_lt_of_le hdist (min_le_left _ _)
          have habs := abs_le.mp (hdist.le.trans (min_le_right _ _))
          exact (hmod (x, s) ⟨hx, hs, by linarith⟩
            (x, t₀) ⟨hx, ht₀, by linarith⟩ hd).le
    _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := by linarith

private lemma hasDerivWithinAt_integral_right_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, f τ) (f s) (Set.Ici 0) s := by
  have hint0 : IntervalIntegrable f volume 0 s :=
    intIccCol hs (hf.mono fun _ h ↦ h.1)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hmeas : StronglyMeasurableAtFilter f (𝓝[>] 0) volume :=
      ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
        (hf.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
          measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
      ((hf 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume :=
      (hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
    exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
      (hf.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt

private lemma antitone_gronwall_col {E E' r W D F : ℝ → ℝ} {T : ℝ}
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (r s * W s) (Set.Ici 0) s)
    (hW_nonneg : ∀ s ≥ 0, 0 ≤ W s)
    (hD_cont : ContinuousOn D (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E' s + r s * E s + D s ≤ F s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    W t * E t + ∫ s in (0 : ℝ)..t, W s * D s ≤ W 0 * E 0 + ∫ s in (0 : ℝ)..t, W s * F s := by
  let G : ℝ → ℝ := fun s ↦ W s * E s + ∫ τ in (0 : ℝ)..s, W τ * (D τ - F τ)
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  have hDF_cont : ContinuousOn (fun τ ↦ W τ * (D τ - F τ)) (Set.Ici 0) :=
    hW_cont.mul (hD_cont.sub hF_cont)
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt G (W s * (E' s + r s * E s + D s - F s)) (Set.Icc 0 T) s := by
    intro s hs
    have hint_d := (hasDerivWithinAt_integral_right_Ici hDF_cont hs.1).mono
      (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
    convert (((hW_deriv s hs.1).mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1).mul
      ((hE_deriv s hs.1).mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1) |>.add hint_d) using 1
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hW_nonneg s (interior_subset hs).1)
        (by linarith [hineq s (interior_subset hs)]))
  have hle : G t ≤ G 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hWD_int : IntervalIntegrable (fun τ ↦ W τ * D τ) volume 0 t :=
    intIccCol ht.1 ((hW_cont.mul hD_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have hWF_int : IntervalIntegrable (fun τ ↦ W τ * F τ) volume 0 t :=
    intIccCol ht.1 ((hW_cont.mul hF_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have heq_sub : (fun τ ↦ W τ * (D τ - F τ)) = fun τ ↦ W τ * D τ - W τ * F τ := by ext τ; ring
  dsimp only [G] at hle
  rw [intervalIntegral.integral_same, add_zero, heq_sub,
    intervalIntegral.integral_sub hWD_int hWF_int] at hle
  linarith

private lemma integral_Iic_le_of_nonneg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nn : ∀ s ≥ 0, 0 ≤ f s) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ τ in (0 : ℝ)..s, f τ ≤ ∫ τ in (0 : ℝ)..t, f τ := by
  have ht : 0 ≤ t := hs.trans hst
  have h1 : IntervalIntegrable f volume 0 s := intIccCol hs (hf_cont.mono fun _ h ↦ h.1)
  have h2 : IntervalIntegrable f volume s t := intIccCol hst (hf_cont.mono fun _ h ↦ hs.trans h.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hrem : 0 ≤ ∫ τ in s..t, f τ :=
    intervalIntegral.integral_nonneg hst fun τ hτ ↦ hf_nn τ (hs.trans hτ.1)
  linarith

private lemma exp_sub_one_le_mul_exp {b : ℝ} (_hb : 0 ≤ b) :
    Real.exp b - 1 ≤ b * Real.exp b := by
  have h1 : 1 - b ≤ Real.exp (-b) := by
    have := Real.add_one_le_exp (-b)
    linarith
  have h2 : Real.exp b * (1 - b) ≤ Real.exp b * Real.exp (-b) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

private lemma inv_M_pow_four_le_one {M : ℝ} (hM : 1 ≤ M) :
    0 < 1 / M ^ 4 ∧ 1 / M ^ 4 ≤ 1 := by
  have hM_pos : 0 < M := by linarith
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact hM4

private lemma dirichlet_two_ends_poincare_col {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1))
    (hf_left : f (-1) = 0) (hf_right : f 1 = 0) :
    ∫ x in (-1 : ℝ)..1, f x ^ 2 ≤ 2 * ∫ x in (-1 : ℝ)..1, f' x ^ 2 := by
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
  have hL_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 0,
      f x ^ 2 ≤ ∫ y in (-1 : ℝ)..0, f' y ^ 2 := by
    intro x hx
    have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [Set.uIcc_of_le hx.1] at hy
        exact hf_deriv y ⟨hy.1, hy.2.trans hx1.2⟩)
      (intIccCol hx.1 (hf'_cont.mono fun _ (hy : _ ∈ Set.Icc (-1 : ℝ) x) ↦
        ⟨hy.1, hy.2.trans hx1.2⟩))
    rw [hf_left, sub_zero] at hftc
    have hcs := sq_integral_mul_le_integral_sq_mul hx.1
      (continuousOn_const (c := (1 : ℝ)) (s := Set.Icc (-1 : ℝ) x))
      (hf'_cont.mono fun _ (hy : _ ∈ Set.Icc (-1 : ℝ) x) ↦ ⟨hy.1, hy.2.trans hx1.2⟩)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [hftc] at hcs
    have hsub : ∫ y in (-1 : ℝ)..x, f' y ^ 2 ≤ ∫ y in (-1 : ℝ)..0, f' y ^ 2 := by
      have h1 := intIccCol hx.1
        ((hf'_cont.mono fun _ (hy : _ ∈ Set.Icc (-1 : ℝ) x) ↦ ⟨hy.1, hy.2.trans hx1.2⟩).pow 2)
      have h2 := intIccCol hx.2
        ((hf'_cont.mono fun _ (hy : _ ∈ Set.Icc x 0) ↦
          ⟨hx.1.trans hy.1, hy.2.trans (by norm_num)⟩).pow 2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      simp only [Pi.pow_apply] at hadd
      rw [← hadd]
      have hr : 0 ≤ ∫ y in x..0, f' y ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
      linarith
    have hint_nn : 0 ≤ ∫ y in (-1 : ℝ)..x, f' y ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
    nlinarith [hx.1, hx.2]
  have hL : ∫ x in (-1 : ℝ)..0, f x ^ 2 ≤ 2 * ∫ y in (-1 : ℝ)..0, f' y ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
      (intIccCol (by norm_num)
        ((hf_cont.mono fun _ (h : _ ∈ Set.Icc (-1 : ℝ) 0) ↦ ⟨h.1, h.2.trans (by norm_num)⟩).pow 2))
      intervalIntegrable_const hL_pt
    simp only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] at hm
    have hint_nn : 0 ≤ ∫ y in (-1 : ℝ)..0, f' y ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    linarith
  have hR_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      f x ^ 2 ≤ ∫ y in (0 : ℝ)..1, f' y ^ 2 := by
    intro x hx
    have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [Set.uIcc_of_le hx.2] at hy
        exact hf_deriv y ⟨hx1.1.trans hy.1, hy.2⟩)
      (intIccCol hx.2 (hf'_cont.mono fun _ (hy : _ ∈ Set.Icc x 1) ↦ ⟨hx1.1.trans hy.1, hy.2⟩))
    rw [hf_right, zero_sub] at hftc
    have hcs := sq_integral_mul_le_integral_sq_mul hx.2
      (continuousOn_const (c := (1 : ℝ)) (s := Set.Icc x 1))
      (hf'_cont.mono fun _ (hy : _ ∈ Set.Icc x 1) ↦ ⟨hx1.1.trans hy.1, hy.2⟩)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [hftc, neg_sq] at hcs
    have hsub : ∫ y in x..1, f' y ^ 2 ≤ ∫ y in (0 : ℝ)..1, f' y ^ 2 := by
      have h1 := intIccCol hx.1
        ((hf'_cont.mono fun _ (hy : _ ∈ Set.Icc (0 : ℝ) x) ↦
          ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hy.1, hy.2.trans hx.2⟩).pow 2)
      have h2 := intIccCol hx.2
        ((hf'_cont.mono fun _ (hy : _ ∈ Set.Icc x 1) ↦ ⟨hx1.1.trans hy.1, hy.2⟩).pow 2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      simp only [Pi.pow_apply] at hadd
      rw [← hadd]
      have hl : 0 ≤ ∫ y in (0 : ℝ)..x, f' y ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
      linarith
    have hint_nn : 0 ≤ ∫ y in x..1, f' y ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
    nlinarith [hx.1, hx.2]
  have hR : ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ 2 * ∫ y in (0 : ℝ)..1, f' y ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intIccCol (by norm_num)
        ((hf_cont.mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) 1) ↦
          ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩).pow 2))
      intervalIntegrable_const hR_pt
    simp only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] at hm
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..1, f' y ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    linarith
  have hsplit_f : ∫ x in (-1 : ℝ)..1, f x ^ 2 =
      (∫ x in (-1 : ℝ)..0, f x ^ 2) + ∫ x in (0 : ℝ)..1, f x ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intIccCol (by norm_num)
        ((hf_cont.mono fun _ (h : _ ∈ Set.Icc (-1 : ℝ) 0) ↦ ⟨h.1, h.2.trans (by norm_num)⟩).pow 2))
      (intIccCol (by norm_num)
        ((hf_cont.mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) 1) ↦
          ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩).pow 2))).symm
  have hsplit_f' : ∫ x in (-1 : ℝ)..1, f' x ^ 2 =
      (∫ x in (-1 : ℝ)..0, f' x ^ 2) + ∫ x in (0 : ℝ)..1, f' x ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intIccCol (by norm_num)
        ((hf'_cont.mono fun _ (h : _ ∈ Set.Icc (-1 : ℝ) 0) ↦ ⟨h.1, h.2.trans (by norm_num)⟩).pow 2))
      (intIccCol (by norm_num)
        ((hf'_cont.mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) 1) ↦
          ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩).pow 2))).symm
  linarith

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-! ### 1. Unified Constants and Total Energy -/

/-- Unified exponential decay rate $\mathfrak{c}_1 = \min(c_4, c_7) > 0$,
independent of $M$. -/
@[expose] def nsfDecayRate (μ κ : ℝ) : ℝ :=
  min (sol.velDecayRate μ) (sol.tempDecayRate μ κ)

theorem nsfDecayRate_pos (hμ : 0 < μ) (hκ : 0 < κ) : 0 < sol.nsfDecayRate μ κ :=
  lt_min (sol.velDecayRate_pos hμ) (sol.tempDecayRate_pos hμ hκ)

theorem nsfDecayRate_le_velDecayRate (μ κ : ℝ) :
    sol.nsfDecayRate μ κ ≤ sol.velDecayRate μ :=
  min_le_left _ _

theorem nsfDecayRate_le_tempDecayRate (μ κ : ℝ) :
    sol.nsfDecayRate μ κ ≤ sol.tempDecayRate μ κ :=
  min_le_right _ _

/-- Unified source constant $\mathfrak{c}_2 = \max(c_5, c_6, c_8, c_9) > 0$,
independent of $M$. -/
@[expose] def nsfSourceConst (μ κ : ℝ) : ℝ :=
  max (max (sol.velSourceConst μ) (sol.vtSourceConst μ))
    (max (sol.tempSourceConst μ κ) (sol.thetatSourceConst μ κ))

theorem nsfSourceConst_pos (hμ : 0 < μ) (_hκ : 0 < κ) : 0 < sol.nsfSourceConst μ κ :=
  lt_of_lt_of_le (sol.velSourceConst_pos hμ)
    ((le_max_left _ _).trans (le_max_left _ _))

theorem velSourceConst_le_nsfSourceConst (μ κ : ℝ) :
    sol.velSourceConst μ ≤ sol.nsfSourceConst μ κ :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem vtSourceConst_le_nsfSourceConst (μ κ : ℝ) :
    sol.vtSourceConst μ ≤ sol.nsfSourceConst μ κ :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem tempSourceConst_le_nsfSourceConst (μ κ : ℝ) :
    sol.tempSourceConst μ κ ≤ sol.nsfSourceConst μ κ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem thetatSourceConst_le_nsfSourceConst (μ κ : ℝ) :
    sol.thetatSourceConst μ κ ≤ sol.nsfSourceConst μ κ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Initial higher-order energy functional:
$$\mathcal{E}_0 := \int_{-1}^1 \rho_0 v_0^2\,dx + \int_{-1}^1 \rho_0 v_t(0)^2\,dx +
\int_{-1}^1 \rho_0 \Theta_0^2\,dx + \int_{-1}^1 \rho_0 \Theta_t(0)^2\,dx.$$ -/
@[expose] def nsfInitialEnergy : ℝ :=
  sol.initialKineticEnergy + sol.initialAccelEnergy +
    sol.initialThermalSqEnergy + sol.initialTempDerivEnergy

theorem nsfInitialEnergy_def :
    sol.nsfInitialEnergy = sol.initialKineticEnergy + sol.initialAccelEnergy +
      sol.initialThermalSqEnergy + sol.initialTempDerivEnergy :=
  rfl

theorem nsfInitialEnergy_nonneg : 0 ≤ sol.nsfInitialEnergy := by
  dsimp only [nsfInitialEnergy]
  have := sol.initialKineticEnergy_nonneg
  have := sol.initialAccelEnergy_nonneg
  have := sol.initialThermalSqEnergy_nonneg
  have := sol.initialTempDerivEnergy_nonneg
  linarith

/-- Time-weighted total energy and dissipation functional:
$$\mathcal{E}(t) := e^{\mathfrak{c}_1 t}
\int_{-1}^1 \rho_0 (v^2 + v_t^2 + \Theta^2 + \Theta_t^2)\,dx$$
$$+ \int_0^t e^{\mathfrak{c}_1 s}
\int_{-1}^1 (v_x^2 + v_{xt}^2 + \Theta_x^2 + \Theta_{xt}^2)\,dx\,ds.$$ -/
@[expose] def nsfTotalEnergy (μ κ t : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
  Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
  Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
  Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
  (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
    ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))) +
  (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
    ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)))

theorem nsfTotalEnergy_def (μ κ t : ℝ) :
    sol.nsfTotalEnergy μ κ t =
      let c₁ := sol.nsfDecayRate μ κ
      Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
      Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
      Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
      Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))) +
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) :=
  rfl

theorem nsfTotalEnergy_zero (μ κ : ℝ) :
    sol.nsfTotalEnergy μ κ 0 = sol.nsfInitialEnergy := by
  rw [nsfTotalEnergy_def, nsfInitialEnergy_def, initialKineticEnergy_def, initialAccelEnergy_def,
    initialThermalSqEnergy_def, initialTempDerivEnergy_def]
  simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
  have hv0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0 ^ 2) = ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x ^ 2 := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [sol.v_init hx]
  have hΘ0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x 0 ^ 2) = ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x ^ 2 := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [sol.Θ_init hx]
  rw [hv0, hΘ0]

theorem nsfTotalEnergy_nonneg (μ κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sol.nsfTotalEnergy μ κ t := by
  dsimp only [nsfTotalEnergy]
  have h1 : 0 ≤ Real.exp (sol.nsfDecayRate μ κ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h2 : 0 ≤ Real.exp (sol.nsfDecayRate μ κ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h3 : 0 ≤ Real.exp (sol.nsfDecayRate μ κ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h4 : 0 ≤ Real.exp (sol.nsfDecayRate μ κ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have h6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  linarith

theorem nsfTotalEnergy_continuousOn (μ κ : ℝ) :
    ContinuousOn (fun t ↦ sol.nsfTotalEnergy μ κ t) (Set.Ici 0) := by
  let c₁ := sol.nsfDecayRate μ κ
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (c₁ * t)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hv_c := hexp.mul (contOn_space_integral_col (hρ_prod.mul (sol.v_cont.pow 2)))
  have hvt_c := hexp.mul (contOn_space_integral_col (hρ_prod.mul (sol.vt_cont.pow 2)))
  have hΘ_c := hexp.mul (contOn_space_integral_col (hρ_prod.mul (sol.Θ_cont.pow 2)))
  have hΘt_c := hexp.mul (contOn_space_integral_col (hρ_prod.mul (sol.Θt_cont.pow 2)))
  have hd_v : ContinuousOn (fun s ↦ Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)))
      (Set.Ici 0) :=
    hexp.mul ((contOn_space_integral_col (sol.vx_cont.pow 2)).add
      (contOn_space_integral_col (sol.vxt_cont.pow 2)))
  have hd_Θ : ContinuousOn (fun s ↦ Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)))
      (Set.Ici 0) :=
    hexp.mul ((contOn_space_integral_col (sol.Θx_cont.pow 2)).add
      (contOn_space_integral_col (sol.Θxt_cont.pow 2)))
  have hint_v : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)))
      (Set.Ici 0) :=
    fun t ht ↦ (hasDerivWithinAt_integral_right_Ici hd_v ht).continuousWithinAt
  have hint_Θ : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)))
      (Set.Ici 0) :=
    fun t ht ↦ (hasDerivWithinAt_integral_right_Ici hd_Θ ht).continuousWithinAt
  exact ((((hv_c.add hvt_c).add hΘ_c).add hΘt_c).add hint_v).add hint_Θ

/-! ### 2. Energy Domination Bounds -/

/-- Initial thermal gradient $L^2$ energy $\int_{-1}^1 \Theta_x(x, 0)^2\,dx \ge 0$. -/
@[expose] def initialTempGradEnergy : ℝ :=
  ∫ x in (-1 : ℝ)..1, sol.Θx x 0 ^ 2

theorem initialTempGradEnergy_nonneg : 0 ≤ sol.initialTempGradEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

/-- Ratio bounding `initialTempGradEnergy` by a constant multiple of `nsfInitialEnergy`. -/
@[expose] def initialTempGradRatio : ℝ :=
  if sol.nsfInitialEnergy = 0 then 1 else max 1 (sol.initialTempGradEnergy / sol.nsfInitialEnergy)

theorem initialTempGradRatio_pos : 0 < sol.initialTempGradRatio := by
  dsimp only [initialTempGradRatio]
  split_ifs
  · exact zero_lt_one
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem initialTempGradEnergy_le_ratio :
    sol.initialTempGradEnergy ≤ sol.initialTempGradRatio * sol.nsfInitialEnergy := by
  dsimp only [initialTempGradRatio]
  split_ifs with h0
  · rw [h0, mul_zero]
    have hΘ₀_sq : ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x ^ 2 = 0 := by
      have hge0 := sol.initialThermalSqEnergy_nonneg
      have hk0 := sol.initialKineticEnergy_nonneg
      have ha0 := sol.initialAccelEnergy_nonneg
      have ht0 := sol.initialTempDerivEnergy_nonneg
      dsimp only [nsfInitialEnergy] at h0 hge0
      rw [initialThermalSqEnergy_def] at h0 hge0
      linarith
    have hΘ₀_zero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Θ₀ x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < ρ₀ x * Θ₀ x ^ 2 := mul_pos (sol.ρ₀_pos hx) (sq_pos_of_ne_zero hne)
      have hint_pos : 0 < ∫ y in (-1 : ℝ)..1, ρ₀ y * Θ₀ y ^ 2 :=
        intervalIntegral.integral_pos (by norm_num) (sol.ρ₀_cont.mul (sol.Θ₀_cont.pow 2))
          (fun _ hy ↦ mul_nonneg (sol.ρ₀_pos ⟨hy.1.le, hy.2⟩).le (sq_nonneg _))
          ⟨x, hx, hpos⟩
      linarith
    have hΘ_zero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.Θ x 0 = 0 := by
      intro x hx
      rw [sol.Θ_init hx, hΘ₀_zero x hx]
    have hΘx_zero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.Θx x 0 = 0 := by
      intro x hx
      have hd1 := sol.hasDerivAt_Θ_x le_rfl hx
      have hd2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
      rcases lt_or_eq_of_le hx.1 with hx_lo | rfl
      · rcases lt_or_eq_of_le hx.2 with hx_hi | rfl
        · have hev : (fun ξ ↦ sol.Θ ξ 0) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [Ioo_mem_nhds hx_lo hx_hi] with ξ hξ
            exact hΘ_zero ξ ⟨hξ.1.le, hξ.2.le⟩
          exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
        · have hev : (fun ξ ↦ sol.Θ ξ 0) =ᶠ[𝓝[<] 1] fun _ ↦ 0 := by
            filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with ξ hξ
            exact hΘ_zero ξ ⟨hξ.1.le, hξ.2.le⟩
          have hd1' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (sol.Θx 1 0) (Set.Iio 1) 1 :=
            hd1.hasDerivWithinAt.congr_of_eventuallyEq hev.symm (hΘ_zero 1 hx).symm
          exact (hd1'.derivWithin (uniqueDiffWithinAt_Iio 1)).symm.trans
            (hd2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1))
      · have hev : (fun ξ ↦ sol.Θ ξ 0) =ᶠ[𝓝[>] (-1)] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with ξ hξ
          exact hΘ_zero ξ ⟨hξ.1.le, hξ.2.le⟩
        have hd1' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (sol.Θx (-1) 0) (Set.Ioi (-1)) (-1) :=
          hd1.hasDerivWithinAt.congr_of_eventuallyEq hev.symm (hΘ_zero (-1) hx).symm
        exact (hd1'.derivWithin (uniqueDiffWithinAt_Ioi (-1))).symm.trans
          (hd2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (-1)))
    have heq0 : sol.initialTempGradEnergy = 0 := by
      dsimp only [initialTempGradEnergy]
      have hcongr : ∫ x in (-1 : ℝ)..1, sol.Θx x 0 ^ 2 = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        dsimp only
        rw [hΘx_zero x hx]; ring
      rw [hcongr, intervalIntegral.integral_zero]
    linarith
  · have hpos : 0 < sol.nsfInitialEnergy :=
      lt_of_le_of_ne sol.nsfInitialEnergy_nonneg (Ne.symm h0)
    have hle : sol.initialTempGradEnergy / sol.nsfInitialEnergy ≤
        max 1 (sol.initialTempGradEnergy / sol.nsfInitialEnergy) := le_max_right _ _
    calc
      sol.initialTempGradEnergy
          = (sol.initialTempGradEnergy / sol.nsfInitialEnergy) * sol.nsfInitialEnergy := by
            field_simp
      _ ≤ max 1 (sol.initialTempGradEnergy / sol.nsfInitialEnergy) * sol.nsfInitialEnergy :=
            mul_le_mul_of_nonneg_right hle hpos.le

/-- **Uniform-in-$s \in [0, t]$ weighted gradient bound for $\Theta_x$**:
for all $0 \le s \le t$,
$$e^{\mathfrak{c}_1 s}\int_{-1}^1 \Theta_x(x, s)^2\,dx \le
\int_{-1}^1 \Theta_x(x, 0)^2\,dx + (\mathfrak{c}_1 + 1)\,\mathcal{E}(t).$$ -/
theorem exp_thetax_l2_le_nsfTotalEnergy_of_le (hμ : 0 < μ) (hκ : 0 < κ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (sol.nsfDecayRate μ κ * s) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
      sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * sol.nsfTotalEnergy μ κ t := by
  let c₁ := sol.nsfDecayRate μ κ
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have ht : 0 ≤ t := hs.trans hst
  let g : ℝ → ℝ := fun r ↦ Real.exp (c₁ * r) * ∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2
  let g' : ℝ → ℝ := fun r ↦ c₁ * (Real.exp (c₁ * r) * ∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) +
    Real.exp (c₁ * r) * (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x r * sol.Θxt x r)
  have hg_deriv : ∀ r ≥ 0, HasDerivWithinAt g (g' r) (Set.Ici 0) r := by
    intro r hr
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (c₁ * u))
        (c₁ * Real.exp (c₁ * r)) (Set.Ici 0) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul c₁).exp).hasDerivWithinAt
    have hint : HasDerivWithinAt (fun u ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x u ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, sol.Θx x r * sol.Θxt x r) (Set.Ici 0) r := by
      convert hasDerivWithinAt_col_Icc
        (G := fun x u ↦ sol.Θx x u ^ 2)
        (Gt := fun x u ↦ 2 * (sol.Θx x u * sol.Θxt x u))
        (sol.Θx_cont.pow 2)
        (continuousOn_const.mul (sol.Θx_cont.mul sol.Θxt_cont))
        (fun x hx u hu ↦ by
          convert (sol.hasDerivWithinAt_Θx_t hx hu).pow 2 using 1
          ring) hr using 1
      rw [intervalIntegral.integral_const_mul]
    convert hexp.mul hint using 1
    dsimp only [g']
    ring
  let D_Θ : ℝ → ℝ := fun r ↦ Real.exp (c₁ * r) *
    ((∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2))
  have hD_cont : ContinuousOn D_Θ (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      ((contOn_space_integral_col (sol.Θx_cont.pow 2)).add
        (contOn_space_integral_col (sol.Θxt_cont.pow 2)))
  have hD_nn : ∀ r ≥ 0, 0 ≤ D_Θ r := fun r _ ↦ mul_nonneg (Real.exp_pos _).le
    (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have hg'_le : ∀ r ≥ 0, g' r ≤ (c₁ + 1) * D_Θ r := by
    intro r hr
    have hpt : 2 * ∫ x in (-1 : ℝ)..1, sol.Θx x r * sol.Θxt x r ≤
        (∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2 := by
      have hsum : (∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2 =
          ∫ x in (-1 : ℝ)..1, (sol.Θx x r ^ 2 + sol.Θxt x r ^ 2) :=
        (intervalIntegral.integral_add
          (intIccCol (by norm_num) ((sliceCol sol.Θx_cont hr).pow 2))
          (intIccCol (by norm_num) ((sliceCol sol.Θxt_cont hr).pow 2))).symm
      rw [← intervalIntegral.integral_const_mul, hsum]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccCol (by norm_num) (continuousOn_const.mul
          ((sliceCol sol.Θx_cont hr).mul (sliceCol sol.Θxt_cont hr))))
        (intIccCol (by norm_num) (((sliceCol sol.Θx_cont hr).pow 2).add
          ((sliceCol sol.Θxt_cont hr).pow 2)))
      intro x _
      dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
      nlinarith [sq_nonneg (sol.Θx x r - sol.Θxt x r)]
    have h1 := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (c₁ * r)).le
    have hΘxt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ c₁ * (Real.exp (c₁ * r) * ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2) := by
      have := hc₁; positivity
    have heq : (c₁ + 1) * (Real.exp (c₁ * r) *
        ((∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2)) =
        c₁ * (Real.exp (c₁ * r) * ∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) +
        c₁ * (Real.exp (c₁ * r) * ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2) +
        Real.exp (c₁ * r) * ((∫ x in (-1 : ℝ)..1, sol.Θx x r ^ 2) +
          ∫ x in (-1 : ℝ)..1, sol.Θxt x r ^ 2) := by ring
    dsimp only [g', D_Θ]
    linarith
  have hG_deriv : ∀ r ≥ 0,
      HasDerivWithinAt (fun u ↦ g u - (c₁ + 1) * ∫ τ in (0 : ℝ)..u, D_Θ τ)
        (g' r - (c₁ + 1) * D_Θ r) (Set.Ici 0) r :=
    fun r hr ↦ (hg_deriv r hr).sub
      ((hasDerivWithinAt_integral_right_Ici hD_cont hr).const_mul (c₁ + 1))
  have hG_anti : AntitoneOn (fun u ↦ g u - (c₁ + 1) * ∫ τ in (0 : ℝ)..u, D_Θ τ) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun r hr ↦ (hG_deriv r hr).continuousWithinAt)
      (fun r hr ↦ (hG_deriv r (interior_subset hr)).mono interior_subset)
      (fun r hr ↦ sub_nonpos.mpr (hg'_le r (interior_subset hr)))
  have hle0 := hG_anti Set.self_mem_Ici hs hs
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero, g, Real.exp_zero, one_mul] at hle0
  have hint_s_t : ∫ τ in (0 : ℝ)..s, D_Θ τ ≤ ∫ τ in (0 : ℝ)..t, D_Θ τ :=
    integral_Iic_le_of_nonneg hD_cont hD_nn hs hst
  have hint_t_E : ∫ τ in (0 : ℝ)..t, D_Θ τ ≤ sol.nsfTotalEnergy μ κ t := by
    dsimp only [nsfTotalEnergy, D_Θ]
    have h1 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have h2 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have h3 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have h4 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have h5 : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (c₁ * τ) *
        ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hmul : (c₁ + 1) * ∫ τ in (0 : ℝ)..s, D_Θ τ ≤ (c₁ + 1) * sol.nsfTotalEnergy μ κ t :=
    mul_le_mul_of_nonneg_left (hint_s_t.trans hint_t_E) (by positivity)
  dsimp only [initialTempGradEnergy]
  linarith

/-- Dissipation domination bounds. -/
theorem dissipation_le_nsfTotalEnergy {t : ℝ} (ht : 0 ≤ t) :
    let c₁ := sol.nsfDecayRate μ κ
    (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
      sol.nsfTotalEnergy μ κ t ∧
    (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
      sol.nsfTotalEnergy μ κ t ∧
    (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) ≤
      2 * sol.maxDensity * sol.nsfTotalEnergy μ κ t := by
  intro c₁
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hexp : ContinuousOn (fun s : ℝ ↦ Real.exp (c₁ * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hvx_int_le :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) := by
    apply intervalIntegral.integral_mono_on ht
      (intIccCol ht ((hexp.mul (contOn_space_integral_col (sol.vx_cont.pow 2))).mono
        fun _ h ↦ h.1))
      (intIccCol ht ((hexp.mul ((contOn_space_integral_col (sol.vx_cont.pow 2)).add
        (contOn_space_integral_col (sol.vxt_cont.pow 2)))).mono fun _ h ↦ h.1))
    intro s _
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      (Real.exp_pos _).le
  have hΘx_int_le :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) := by
    apply intervalIntegral.integral_mono_on ht
      (intIccCol ht ((hexp.mul (contOn_space_integral_col (sol.Θx_cont.pow 2))).mono
        fun _ h ↦ h.1))
      (intIccCol ht ((hexp.mul ((contOn_space_integral_col (sol.Θx_cont.pow 2)).add
        (contOn_space_integral_col (sol.Θxt_cont.pow 2)))).mono fun _ h ↦ h.1))
    intro s _
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      (Real.exp_pos _).le
  have h1 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h2 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h3 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h4 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
      mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have h5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have h6 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have hvx_tot : (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
      sol.nsfTotalEnergy μ κ t := by
    dsimp only [nsfTotalEnergy]; linarith
  have hΘx_tot : (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
      sol.nsfTotalEnergy μ κ t := by
    dsimp only [nsfTotalEnergy]; linarith
  have hΘt_tot :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) ≤
      2 * sol.maxDensity * sol.nsfTotalEnergy μ κ t := by
    have hpoinc :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) ≤
        ∫ s in (0 : ℝ)..t, (2 * sol.maxDensity) * (Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) := by
      apply intervalIntegral.integral_mono_on ht
        (intIccCol ht ((hexp.mul (contOn_space_integral_col (hρ_prod.mul (sol.Θt_cont.pow 2)))).mono
          fun _ h ↦ h.1))
        (intIccCol ht ((continuousOn_const.mul (hexp.mul
          ((contOn_space_integral_col (sol.Θx_cont.pow 2)).add
            (contOn_space_integral_col (sol.Θxt_cont.pow 2))))).mono fun _ h ↦ h.1))
      intro s hs
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
      have hp := dirichlet_two_ends_poincare_col
        (fun x hx ↦ sol.hasDerivAt_Θt_x hs.1 hx)
        (sliceCol sol.Θxt_cont hs.1)
        (sol.Θt_bc_left hs.1) (sol.Θt_bc_right hs.1)
      have hρΘt : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2 ≤
          sol.maxDensity * ∫ x in (-1 : ℝ)..1, sol.Θt x s ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (by norm_num)
          (intIccCol (by norm_num) (sol.ρ₀_cont.mul ((sliceCol sol.Θt_cont hs.1).pow 2)))
          (intIccCol (by norm_num) (continuousOn_const.mul ((sliceCol sol.Θt_cont hs.1).pow 2)))
        intro x hx
        exact mul_le_mul_of_nonneg_right (sol.le_maxDensity hx) (sq_nonneg _)
      have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_left (hρΘt.trans
        (mul_le_mul_of_nonneg_left hp sol.maxDensity_pos.le)) (Real.exp_pos (c₁ * s)).le
      have heq1 : Real.exp (c₁ * s) * (sol.maxDensity * (2 * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) =
          2 * sol.maxDensity * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) := by
        ring
      have heq2 : 2 * sol.maxDensity * (Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) =
          2 * sol.maxDensity * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
          2 * sol.maxDensity * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2) := by
        ring
      have hA_nn : 0 ≤ 2 * sol.maxDensity *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) := by
        have := sol.maxDensity_pos; positivity
      linarith
    rw [intervalIntegral.integral_const_mul] at hpoinc
    have hΘx_sum_tot :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) ≤
        sol.nsfTotalEnergy μ κ t := by
      dsimp only [nsfTotalEnergy]; linarith
    have hρ := sol.maxDensity_pos
    exact hpoinc.trans (mul_le_mul_of_nonneg_left hΘx_sum_tot (by positivity))
  exact ⟨hvx_tot, hΘx_tot, hΘt_tot⟩

/-! ### 3. Weighted Grönwall Bounds in Terms of $\mathcal{E}_0$ and $\mathcal{E}(t)$
(`\label{nsf:023}`–`\label{nsf:028}`) -/

/-- **Weighted velocity energy bound**: under `AprioriTempBound T` and zero
initial momentum, for all $0 \le s \le t \le T$,
$$e^{\mathfrak{c}_1 s}\int_{-1}^1 \rho_0 v(s)^2\,dx +
\mathfrak{c}_1 \int_0^s e^{\mathfrak{c}_1 \tau}\int_{-1}^1 v_x(\tau)^2\,d\tau \le
\mathcal{E}_0 + \frac{4\,\mathfrak{c}_2\,\rho_{\max}}{M^4}\,\mathcal{E}(t).$$ -/
theorem nsf_velocity_energy_bound (hμ : 0 < μ) (hκ : 0 < κ)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    let c₁ := sol.nsfDecayRate μ κ
    let c₂ := sol.nsfSourceConst μ κ
    Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2) +
      c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 ≤
    sol.nsfInitialEnergy + (4 * c₂ * sol.maxDensity / M ^ 4) * sol.nsfTotalEnergy μ κ t := by
  intro c₁ c₂
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have ht : 0 ≤ t := hs.trans hst
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  let W : ℝ → ℝ := fun τ ↦ Real.exp (c₁ * τ)
  have hW_deriv : ∀ τ ≥ 0, HasDerivWithinAt W (c₁ * W τ) (Set.Ici 0) τ := by
    intro τ _; simpa [W, mul_comm] using (((hasDerivAt_id τ).const_mul c₁).exp).hasDerivWithinAt
  have hE_deriv : ∀ τ ≥ 0,
      HasDerivWithinAt (fun r ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x r ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x τ * sol.vt x τ)) (Set.Ici 0) τ := by
    intro τ hτ
    convert hasDerivWithinAt_col_Icc
      (G := fun x r ↦ ρ₀ x * sol.v x r ^ 2)
      (Gt := fun x r ↦ 2 * (ρ₀ x * (sol.v x r * sol.vt x r)))
      (hρ_prod.mul (sol.v_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.v_cont.mul sol.vt_cont)))
      (fun x hx r hr ↦ by
        convert ((sol.hasDerivWithinAt_v_t hx hr).pow 2).const_mul (ρ₀ x) using 1
        ring) hτ using 1
    rw [intervalIntegral.integral_const_mul]
  let D : ℝ → ℝ := fun τ ↦ c₁ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2
  let F : ℝ → ℝ := fun τ ↦ (c₂ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul (contOn_space_integral_col (sol.vx_cont.pow 2))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    continuousOn_const.mul (contOn_space_integral_col (hρ_prod.mul (sol.Θ_cont.pow 2)))
  have hgron := antitone_gronwall_col
    (E := fun τ ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x τ ^ 2)
    (E' := fun τ ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x τ * sol.vt x τ))
    (r := fun _ ↦ c₁) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ⟨hs, hst.trans htT⟩
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0 ^ 2) = sol.initialKineticEnergy := by
      apply intervalIntegral.integral_congr; intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [sol.v_init hx]
    rw [hW0, one_mul, hE0] at hgron
    have hD_int : ∫ τ in (0 : ℝ)..s, W τ * D τ =
        c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro τ _; dsimp only [W, D]; ring
    have hF_int : ∫ τ in (0 : ℝ)..s, W τ * F τ =
        (c₂ / M ^ 4) * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
          ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro τ _; dsimp only [W, F]; ring
    rw [hD_int, hF_int] at hgron
    have hΘ_poinc :
        (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2) ≤
        4 * sol.maxDensity *
          ∫ τ in (0 : ℝ)..t, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2 := by
      have h1 :
          (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2) ≤
          ∫ τ in (0 : ℝ)..s, (4 * sol.maxDensity) *
            (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) := by
        apply intervalIntegral.integral_mono_on hs
          (intIccCol hs (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul
            (contOn_space_integral_col (hρ_prod.mul (sol.Θ_cont.pow 2)))).mono fun _ h ↦ h.1))
          (intIccCol hs ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul
            (contOn_space_integral_col (sol.Θx_cont.pow 2)))).mono fun _ h ↦ h.1))
        intro τ hτ
        simp only [Pi.mul_apply, Pi.pow_apply, Function.uncurry_apply_pair,
          Function.comp_apply, id_eq]
        have hp := dirichlet_poincare_Icc
          (fun x hx ↦ sol.hasDerivAt_Θ_x hτ.1 hx)
          (sliceCol sol.Θx_cont hτ.1)
          (sol.Θ_bc_left hτ.1)
        have hρΘ : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2 ≤
            sol.maxDensity * ∫ x in (-1 : ℝ)..1, sol.Θ x τ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccCol (by norm_num) (sol.ρ₀_cont.mul ((sliceCol sol.Θ_cont hτ.1).pow 2)))
            (intIccCol (by norm_num) (continuousOn_const.mul ((sliceCol sol.Θ_cont hτ.1).pow 2)))
          intro x hx
          exact mul_le_mul_of_nonneg_right (sol.le_maxDensity hx) (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left (hρΘ.trans
          (mul_le_mul_of_nonneg_left hp sol.maxDensity_pos.le)) (Real.exp_pos (c₁ * τ)).le
        nlinarith [Real.exp_pos (c₁ * τ), sol.maxDensity_pos]
      rw [intervalIntegral.integral_const_mul] at h1
      have hexp_c1_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (c₁ * τ)) (Set.Ici 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
      have h2 := integral_Iic_le_of_nonneg
        (hexp_c1_cont.mul (contOn_space_integral_col (sol.Θx_cont.pow 2)))
        (fun τ _ ↦ mul_nonneg (Real.exp_pos _).le
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
        hs hst
      have hρ := sol.maxDensity_pos
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hΘ_E := (sol.dissipation_le_nsfTotalEnergy ht).2.1
    have hE0_le : sol.initialKineticEnergy ≤ sol.nsfInitialEnergy := by
      dsimp only [nsfInitialEnergy]
      have := sol.initialAccelEnergy_nonneg
      have := sol.initialThermalSqEnergy_nonneg
      have := sol.initialTempDerivEnergy_nonneg
      linarith
    have hρ := sol.maxDensity_pos
    have hmul : (c₂ / M ^ 4) *
        (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2) ≤
        (4 * c₂ * sol.maxDensity / M ^ 4) * sol.nsfTotalEnergy μ κ t := by
      have h1 := mul_le_mul_of_nonneg_left (hΘ_poinc.trans
        (mul_le_mul_of_nonneg_left hΘ_E (by have := sol.maxDensity_pos; positivity)))
        (by positivity : 0 ≤ c₂ / M ^ 4)
      have heq : (c₂ / M ^ 4) * (4 * sol.maxDensity * sol.nsfTotalEnergy μ κ t) =
          (4 * c₂ * sol.maxDensity / M ^ 4) * sol.nsfTotalEnergy μ κ t := by ring
      linarith
    dsimp only [W] at hgron
    linarith
  · intro τ hτ
    have hdiff := (sol.velocity_l2_diff_ineq hμ hκ hmom hap hτ).2
    have hE_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hD_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘ_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have h1 : c₁ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x τ ^ 2) ≤
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x τ ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_velDecayRate μ κ) hE_nn
    have h2 : c₁ * (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) ≤
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_velDecayRate μ κ) hD_nn
    have h3 : (sol.velSourceConst μ / M ^ 4) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2) ≤
        (c₂ / M ^ 4) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sol.velSourceConst_le_nsfSourceConst μ κ) (by positivity))
        hΘ_nn
    dsimp only [D, F]
    linarith

/-- Coefficient $A_0 = \exp\bigl(\frac{\mathfrak{c}_2}{\mathfrak{c}_1}\mathcal{E}_0\bigr) > 0$
in the acceleration energy estimate, independent of $M$. -/
@[expose] def accelExpBase (μ κ : ℝ) : ℝ :=
  Real.exp ((sol.nsfSourceConst μ κ / sol.nsfDecayRate μ κ) * sol.nsfInitialEnergy)

theorem accelExpBase_pos (μ κ : ℝ) : 0 < sol.accelExpBase μ κ :=
  Real.exp_pos _

/-- Exponential coupling rate $\beta = \frac{4\,\mathfrak{c}_2^2\,\rho_{\max}}{\mathfrak{c}_1} > 0$
in the acceleration energy estimate, independent of $M$. -/
@[expose] def accelCouplingRate (μ κ : ℝ) : ℝ :=
  4 * sol.nsfSourceConst μ κ ^ 2 * sol.maxDensity / sol.nsfDecayRate μ κ

theorem accelCouplingRate_pos (hμ : 0 < μ) (hκ : 0 < κ) :
    0 < sol.accelCouplingRate μ κ := by
  dsimp only [accelCouplingRate]
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.maxDensity_pos
  positivity

/-- Remainder multiplier $Q_{24}(\mu, \kappa, E) \ge 0$ in `\eqref{nsf:024}`, independent of
$M, T, t$. -/
@[expose] def accelRemainderFactor (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let E₀ := sol.nsfInitialEnergy
  let G₀ := sol.initialTempGradEnergy
  let β := sol.accelCouplingRate μ κ
  sol.accelExpBase μ κ * Real.exp (β * E) *
    (β * E₀ + 2 * c₂ * ((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity))

theorem accelRemainderFactor_def (μ κ E : ℝ) :
    sol.accelRemainderFactor μ κ E =
      let c₁ := sol.nsfDecayRate μ κ
      let c₂ := sol.nsfSourceConst μ κ
      let E₀ := sol.nsfInitialEnergy
      let G₀ := sol.initialTempGradEnergy
      let β := sol.accelCouplingRate μ κ
      sol.accelExpBase μ κ * Real.exp (β * E) *
        (β * E₀ + 2 * c₂ * ((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity)) :=
  rfl

theorem accelRemainderFactor_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.accelRemainderFactor μ κ E := by
  dsimp only [accelRemainderFactor]
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hβ := sol.accelCouplingRate_pos hμ hκ
  have hA := sol.accelExpBase_pos μ κ
  have hρ := sol.maxDensity_pos
  positivity

/-- **Weighted acceleration energy bound**: under `AprioriTempBound T`, zero
initial momentum, and $M \ge 1$, for all $0 \le s \le t \le T$,
$$e^{\mathfrak{c}_1 s}\int_{-1}^1 \rho_0 v_t(s)^2\,dx +
\mathfrak{c}_1 \int_0^s e^{\mathfrak{c}_1 \tau}\int_{-1}^1 v_{xt}(\tau)^2\,d\tau \le
A_0\,\mathcal{E}_0 + \frac{1}{M^4}\,\mathcal{E}(t)\,Q_{24}(\mu, \kappa, \mathcal{E}(t)).$$ -/
theorem nsf_accel_energy_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    let c₁ := sol.nsfDecayRate μ κ
    Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
      c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2 ≤
    sol.accelExpBase μ κ * sol.nsfInitialEnergy +
      (1 / M ^ 4) * (sol.nsfTotalEnergy μ κ t *
        sol.accelRemainderFactor μ κ (sol.nsfTotalEnergy μ κ t)) := by
  intro c₁
  let c₂ := sol.nsfSourceConst μ κ
  let E₀ := sol.nsfInitialEnergy
  let G₀ := sol.initialTempGradEnergy
  let E := sol.nsfTotalEnergy μ κ t
  let β := sol.accelCouplingRate μ κ
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hβ := sol.accelCouplingRate_pos hμ hκ
  have ht : 0 ≤ t := hs.trans hst
  have hE_nn : 0 ≤ E := sol.nsfTotalEnergy_nonneg μ κ ht
  obtain ⟨hM4_pos, hM4_le⟩ := inv_M_pow_four_le_one hM
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun τ ↦ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) (Set.Ici 0) :=
    contOn_space_integral_col (sol.vx_cont.pow 2)
  let r : ℝ → ℝ := fun τ ↦ c₁ - c₂ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2
  let W : ℝ → ℝ := fun τ ↦
    Real.exp (c₁ * τ - c₂ * ∫ u in (0 : ℝ)..τ, ∫ x in (-1 : ℝ)..1, sol.vx x u ^ 2)
  have hW_deriv : ∀ τ ≥ 0, HasDerivWithinAt W (r τ * W τ) (Set.Ici 0) τ := by
    intro τ hτ
    have hint_d : HasDerivWithinAt (fun u ↦ ∫ a in (0 : ℝ)..u, ∫ x in (-1 : ℝ)..1, sol.vx x a ^ 2)
        (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) (Set.Ici 0) τ :=
      hasDerivWithinAt_integral_right_Ici hvx2_cont hτ
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ c₁ * u) c₁ (Set.Ici 0) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul c₁).hasDerivWithinAt
    convert ((hlin.sub (hint_d.const_mul c₂)).exp) using 1
    dsimp only [W, r, Pi.sub_apply]; ring
  have hE_deriv : ∀ τ ≥ 0,
      HasDerivWithinAt (fun u ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x u ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x τ * sol.vtt x τ)) (Set.Ici 0) τ := by
    intro τ hτ
    convert hasDerivWithinAt_col_Icc
      (G := fun x u ↦ ρ₀ x * sol.vt x u ^ 2)
      (Gt := fun x u ↦ 2 * (ρ₀ x * (sol.vt x u * sol.vtt x u)))
      (hρ_prod.mul (sol.vt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.vt_cont.mul sol.vtt_cont)))
      (fun x hx u hu ↦ by
        convert ((sol.hasDerivWithinAt_vt_t hx hu).pow 2).const_mul (ρ₀ x) using 1
        ring) hτ using 1
    rw [intervalIntegral.integral_const_mul]
  let D : ℝ → ℝ := fun τ ↦ c₁ * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2
  let F : ℝ → ℝ := fun τ ↦ (2 * c₂ / M ^ 4) *
    ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
      ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul (contOn_space_integral_col (sol.vxt_cont.pow 2))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    continuousOn_const.mul ((hvx2_cont.mul (contOn_space_integral_col (sol.Θx_cont.pow 2))).add
      (contOn_space_integral_col (hρ_prod.mul (sol.Θt_cont.pow 2))))
  have hgron := antitone_gronwall_col
    (E := fun τ ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2)
    (E' := fun τ ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x τ * sol.vtt x τ))
    (r := r) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ⟨hs, hst.trans htT⟩
  · let Ix := ∫ u in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, sol.vx x u ^ 2
    have hIx_nonneg : 0 ≤ Ix :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hW_bounds : ∀ τ ∈ Set.Icc (0 : ℝ) s,
        Real.exp (c₁ * τ - c₂ * Ix) ≤ W τ ∧ W τ ≤ Real.exp (c₁ * τ) := by
      intro τ hτ
      have hsub := integral_Iic_le_of_nonneg hvx2_cont
        (fun u _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        hτ.1 (hτ.2.trans hst)
      have hsub_nn : 0 ≤ ∫ u in (0 : ℝ)..τ, ∫ x in (-1 : ℝ)..1, sol.vx x u ^ 2 :=
        intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      refine ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩
    have hWt_lo : Real.exp (c₁ * s - c₂ * Ix) ≤ W s :=
      (hW_bounds s ⟨hs, le_rfl⟩).1
    have hD_lo : c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
        (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) ≤ ∫ τ in (0 : ℝ)..s, W τ * D τ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hs
        (intIccCol hs ((continuousOn_const.mul
          ((Real.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)).mul
            (contOn_space_integral_col (sol.vxt_cont.pow 2)))).mono fun _ h ↦ h.1))
        (intIccCol hs (((Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).sub
            (continuousOn_const.mul (fun τ hτ ↦
              (hasDerivWithinAt_integral_right_Ici hvx2_cont hτ).continuousWithinAt)))).mul
          hD_cont).mono fun _ h ↦ h.1))
      intro τ hτ
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.uncurry_apply_pair,
        Function.comp_apply, id_eq]
      have hvxt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right (hW_bounds τ hτ).1 hvxt_nn
      have h2 := mul_le_mul_of_nonneg_left h1 hc₁.le
      dsimp only [D]; linarith
    have hF_hi : ∫ τ in (0 : ℝ)..s, W τ * F τ ≤
        (2 * c₂ / M ^ 4) * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hs
        (intIccCol hs (((Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).sub
            (continuousOn_const.mul (fun τ hτ ↦
              (hasDerivWithinAt_integral_right_Ici hvx2_cont hτ).continuousWithinAt)))).mul
          hF_cont).mono fun _ h ↦ h.1))
        (intIccCol hs ((continuousOn_const.mul
          ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
            ((hvx2_cont.mul (contOn_space_integral_col (sol.Θx_cont.pow 2))).add
              (contOn_space_integral_col (hρ_prod.mul (sol.Θt_cont.pow 2)))))).mono
          fun _ h ↦ h.1))
      intro τ hτ
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
        Function.uncurry_apply_pair, Function.comp_apply, id_eq]
      have hF_nn : 0 ≤ (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
          ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 :=
        add_nonneg
          (mul_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
          (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
            mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
      have h1 := mul_le_mul_of_nonneg_right (hW_bounds τ hτ).2 hF_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * c₂ / M ^ 4)
      dsimp only [F]; linarith
    have hW0 : W 0 = 1 := by simp [W]
    have hE0_vt : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x 0 ^ 2) = sol.initialAccelEnergy := rfl
    have hvt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hcomb1 : Real.exp (c₁ * s - c₂ * Ix) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
        c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
          (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) ≤
        sol.initialAccelEnergy +
          (2 * c₂ / M ^ 4) * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
              ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hWt_lo hvt_nn
      rw [hW0, one_mul, hE0_vt] at hgron
      linarith
    have hmul_exp := mul_le_mul_of_nonneg_left hcomb1 (Real.exp_pos (c₂ * Ix)).le
    have hcancel_lhs : Real.exp (c₂ * Ix) *
        (Real.exp (c₁ * s - c₂ * Ix) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
          c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
            (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2)) =
        Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
          c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2 := by
      rw [mul_add, ← mul_assoc, ← Real.exp_add]
      have h1 : c₂ * Ix + (c₁ * s - c₂ * Ix) = c₁ * s := by ring
      rw [h1]
      congr 1
      have h2 : Real.exp (c₂ * Ix) * (c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
          ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) =
          c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₂ * Ix) *
            (Real.exp (c₁ * τ - c₂ * Ix) * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) := by
        calc
          Real.exp (c₂ * Ix) * (c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
              ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2)
            = c₁ * (Real.exp (c₂ * Ix) * ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ - c₂ * Ix) *
                ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) := by ring
          _ = c₁ * ∫ τ in (0 : ℝ)..s, Real.exp (c₂ * Ix) *
                (Real.exp (c₁ * τ - c₂ * Ix) * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) := by
                rw [← intervalIntegral.integral_const_mul]
      rw [h2]
      congr 1
      apply intervalIntegral.integral_congr; intro τ _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      have h3 : c₂ * Ix + (c₁ * τ - c₂ * Ix) = c₁ * τ := by ring
      rw [h3]
    rw [hcancel_lhs] at hmul_exp
    have hIx_bound : c₂ * Ix ≤ (c₂ / c₁) * E₀ + (β / M ^ 4) * E := by
      have hv_bd := sol.nsf_velocity_energy_bound hμ hκ hmom hap ht le_rfl htT
      have h1 : Ix ≤ ∫ τ in (0 : ℝ)..t, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 := by
        apply intervalIntegral.integral_mono_on ht
          (intIccCol ht (hvx2_cont.mono fun _ h ↦ h.1))
          (intIccCol ht (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul hvx2_cont).mono fun _ h ↦ h.1))
        intro τ hτ
        simp only [Pi.mul_apply, Function.comp_apply, id_eq]
        have hexp1 : 1 ≤ Real.exp (c₁ * τ) := Real.one_le_exp (mul_nonneg hc₁.le hτ.1)
        have hv_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        nlinarith
      have hv0_nn : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
      have h2 : c₁ * Ix ≤ E₀ + (4 * c₂ * sol.maxDensity / M ^ 4) * E := by
        have hm := mul_le_mul_of_nonneg_left h1 hc₁.le
        dsimp only [E₀, E]; linarith
      have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
      have hmul_c := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c₂ / c₁)
      have heq1 : (c₂ / c₁) * (c₁ * Ix) = c₂ * Ix := by field_simp
      have hβ_eq : β = 4 * c₂ ^ 2 * sol.maxDensity / c₁ := rfl
      have heq2 : (c₂ / c₁) * (E₀ + (4 * c₂ * sol.maxDensity / M ^ 4) * E) =
          (c₂ / c₁) * E₀ + (β / M ^ 4) * E := by
        rw [hβ_eq]; field_simp
      linarith
    have hexp_Ix_le : Real.exp (c₂ * Ix) ≤ sol.accelExpBase μ κ * Real.exp (β * E) := by
      have h1 : (c₂ / c₁) * E₀ + (β / M ^ 4) * E ≤ (c₂ / c₁) * E₀ + β * E := by
        have hm : (β / M ^ 4) * E ≤ β * E := by
          calc
            (β / M ^ 4) * E = (1 / M ^ 4) * (β * E) := by ring
            _ ≤ 1 * (β * E) := mul_le_mul_of_nonneg_right hM4_le (mul_nonneg hβ.le hE_nn)
            _ = β * E := one_mul _
        linarith only [hm]
      dsimp only [accelExpBase]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (hIx_bound.trans h1)
    have hexp_E0_le : Real.exp (c₂ * Ix) * sol.initialAccelEnergy ≤
        sol.accelExpBase μ κ * E₀ +
          (1 / M ^ 4) * (E * (sol.accelExpBase μ κ * Real.exp (β * E) * (β * E₀))) := by
      have hE0_vt_le : sol.initialAccelEnergy ≤ E₀ := by
        dsimp only [E₀, nsfInitialEnergy]
        have := sol.initialKineticEnergy_nonneg
        have := sol.initialThermalSqEnergy_nonneg
        have := sol.initialTempDerivEnergy_nonneg
        linarith
      have h1 : Real.exp (c₂ * Ix) * sol.initialAccelEnergy ≤
          Real.exp ((c₂ / c₁) * E₀ + (β / M ^ 4) * E) * E₀ :=
        mul_le_mul (Real.exp_le_exp.mpr hIx_bound) hE0_vt_le
          sol.initialAccelEnergy_nonneg (Real.exp_pos _).le
      rw [Real.exp_add] at h1
      have hsub := exp_sub_one_le_mul_exp (by positivity : 0 ≤ (β / M ^ 4) * E)
      have hexp_b : Real.exp ((β / M ^ 4) * E) ≤ Real.exp (β * E) := by
        apply Real.exp_le_exp.mpr
        calc
          (β / M ^ 4) * E = (1 / M ^ 4) * (β * E) := by ring
          _ ≤ 1 * (β * E) := mul_le_mul_of_nonneg_right hM4_le (mul_nonneg hβ.le hE_nn)
          _ = β * E := one_mul _
      have hdecomp : sol.accelExpBase μ κ * Real.exp ((β / M ^ 4) * E) * E₀ =
          sol.accelExpBase μ κ * E₀ +
            sol.accelExpBase μ κ * E₀ * (Real.exp ((β / M ^ 4) * E) - 1) := by
        dsimp only [accelExpBase]; ring
      have hrem : sol.accelExpBase μ κ * E₀ * (Real.exp ((β / M ^ 4) * E) - 1) ≤
          (1 / M ^ 4) * (E * (sol.accelExpBase μ κ * Real.exp (β * E) * (β * E₀))) := by
        have h2 := mul_le_mul_of_nonneg_left hsub
          (mul_nonneg (sol.accelExpBase_pos μ κ).le hE₀)
        have h3 : sol.accelExpBase μ κ * E₀ * ((β / M ^ 4) * E * Real.exp ((β / M ^ 4) * E)) ≤
            sol.accelExpBase μ κ * E₀ * ((β / M ^ 4) * E * Real.exp (β * E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_b (by positivity))
            (mul_nonneg (sol.accelExpBase_pos μ κ).le hE₀)
        have heq : sol.accelExpBase μ κ * E₀ * ((β / M ^ 4) * E * Real.exp (β * E)) =
            (1 / M ^ 4) * (E * (sol.accelExpBase μ κ * Real.exp (β * E) * (β * E₀))) := by ring
        linarith only [h2, h3, heq]
      dsimp only [accelExpBase] at h1 hdecomp hrem ⊢
      linarith only [h1, hdecomp, hrem]
    have hint_src :
        (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)) ≤
        ((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity) * E := by
      have hΘt_int_cont : ContinuousOn (fun τ ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)
          (Set.Ici 0) :=
        contOn_space_integral_col (hρ_prod.mul (sol.Θt_cont.pow 2))
      have h1 :
          (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
              ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)) ≤
          ∫ τ in (0 : ℝ)..s,
            ((G₀ + (c₁ + 1) * E) * (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
              Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) := by
        apply intervalIntegral.integral_mono_on hs
          (intIccCol hs (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul
            ((hvx2_cont.mul (contOn_space_integral_col (sol.Θx_cont.pow 2))).add
              hΘt_int_cont)).mono fun _ h ↦ h.1))
          (intIccCol hs (((continuousOn_const.mul
            ((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul continuousOn_id)).mul hvx2_cont)).add
            ((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul continuousOn_id)).mul
              hΘt_int_cont)).mono fun _ h ↦ h.1))
        intro τ hτ
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.uncurry_apply_pair,
          Function.comp_apply, id_eq]
        have hΘx_bd : ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2 ≤ G₀ + (c₁ + 1) * E := by
          have h1 := sol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hτ.1 (hτ.2.trans hst)
          have hexp1 : 1 ≤ Real.exp (c₁ * τ) := Real.one_le_exp (mul_nonneg hc₁.le hτ.1)
          have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2 :=
            intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
          have hm := mul_le_mul_of_nonneg_right hexp1 hΘx_nn
          dsimp only [G₀, E, c₁] at h1 ⊢
          linarith only [h1, hm]
        have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΘx_bd hvx_nn) (Real.exp_pos (c₁ * τ)).le
        linarith only [hm,
          show Real.exp (c₁ * τ) *
              ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (G₀ + (c₁ + 1) * E)) +
            Real.exp (c₁ * τ) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) =
            (G₀ + (c₁ + 1) * E) * (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
              Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 by ring]
      have hsplit :
          (∫ τ in (0 : ℝ)..s,
            ((G₀ + (c₁ + 1) * E) * (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
              Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)) =
          (G₀ + (c₁ + 1) * E) *
            (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
          (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) := by
        calc
          (∫ τ in (0 : ℝ)..s,
              ((G₀ + (c₁ + 1) * E) * (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
                Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2))
            = (∫ τ in (0 : ℝ)..s,
                (G₀ + (c₁ + 1) * E) * (Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2)) +
              (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) :=
              intervalIntegral.integral_add
                (intIccCol hs ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
                  (continuousOn_const.mul continuousOn_id)).mul hvx2_cont)).mono fun _ h ↦ h.1))
                (intIccCol hs (((Real.continuous_exp.comp_continuousOn
                  (continuousOn_const.mul continuousOn_id)).mul
                  hΘt_int_cont).mono fun _ h ↦ h.1))
          _ = (G₀ + (c₁ + 1) * E) *
                (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) +
              (∫ τ in (0 : ℝ)..s,
                Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) := by
              rw [intervalIntegral.integral_const_mul]
      have hexp_c1_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (c₁ * τ)) (Set.Ici 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
      have hvx_s_t :
          (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) ≤
          ∫ τ in (0 : ℝ)..t, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 :=
        integral_Iic_le_of_nonneg (hexp_c1_cont.mul hvx2_cont)
          (fun τ _ ↦ mul_nonneg (Real.exp_pos _).le
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)) hs hst
      have hΘt_s_t :
          (∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) ≤
          ∫ τ in (0 : ℝ)..t, Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 :=
        integral_Iic_le_of_nonneg (hexp_c1_cont.mul hΘt_int_cont)
          (fun τ _ ↦ mul_nonneg (Real.exp_pos _).le
            (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
              mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))) hs hst
      obtain ⟨hvx_E, _, hΘt_E⟩ := sol.dissipation_le_nsfTotalEnergy ht
      have hG_nn : 0 ≤ G₀ + (c₁ + 1) * E := by positivity
      have hm1 := mul_le_mul_of_nonneg_left (hvx_s_t.trans hvx_E) hG_nn
      dsimp only [E, c₁] at hm1 hΘt_E ⊢
      linarith
    have hsecond : Real.exp (c₂ * Ix) * ((2 * c₂ / M ^ 4) *
        ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2)) ≤
        (1 / M ^ 4) * (E * (sol.accelExpBase μ κ * Real.exp (β * E) *
          (2 * c₂ * ((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity)))) := by
      have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, Real.exp (c₁ * τ) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) :=
        intervalIntegral.integral_nonneg hs fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (add_nonneg
            (mul_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
              (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
            (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
              mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)))
      have h1 := mul_le_mul hexp_Ix_le
        (mul_le_mul_of_nonneg_left hint_src (by positivity : 0 ≤ 2 * c₂ / M ^ 4))
        (mul_nonneg (by positivity) hint_nn)
        (mul_nonneg (sol.accelExpBase_pos μ κ).le (Real.exp_pos _).le)
      have heq : sol.accelExpBase μ κ * Real.exp (β * E) *
          ((2 * c₂ / M ^ 4) * (((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity) * E)) =
          (1 / M ^ 4) * (E * (sol.accelExpBase μ κ * Real.exp (β * E) *
            (2 * c₂ * ((G₀ + (c₁ + 1) * E) + 2 * sol.maxDensity)))) := by ring
      linarith only [h1, heq]
    rw [mul_add] at hmul_exp
    dsimp only [accelRemainderFactor, E₀, G₀, E, β, c₁, c₂] at hexp_E0_le hsecond ⊢
    linarith only [hmul_exp, hexp_E0_le, hsecond]
  · intro τ hτ
    have hdiff := (sol.vt_l2_diff_ineq hμ hκ hmom hap hτ).2
    have hE_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hD_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have h1 : c₁ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) ≤
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_velDecayRate μ κ) hE_nn
    have h2 : c₁ * (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) ≤
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_velDecayRate μ κ) hD_nn
    have h3 : sol.vtSourceConst μ * (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) +
            (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) ≤
        c₂ * (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) +
            (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sol.vtSourceConst_le_nsfSourceConst μ κ) hvx_nn)
        (by positivity)
    have h4 : (sol.vtSourceConst μ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2)) ≤
        (c₂ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sol.vtSourceConst_le_nsfSourceConst μ κ) (by positivity))
        (by positivity)
    have hΘt_extra : 0 ≤ (c₂ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 := by
      positivity
    dsimp only [r, D, F]
    linarith only [hdiff, h1, h2, h3, h4, hΘt_extra,
      show (c₂ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) +
            (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
        (c₂ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2)) +
        (c₂ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2 =
        (c₂ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) +
        (2 * c₂ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x τ ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x τ ^ 2) by ring,
      show (c₁ - c₂ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) *
          (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) =
        c₁ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) -
        (c₂ * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) *
          (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x τ ^ 2) by ring]

/-- Uniform-in-$s \in [0, t]$ bound on $e^{\mathfrak{c}_1 s}\,\text{vxSupBound}(\mu, M, s)$. -/
theorem exp_vxSupBound_le (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    let c₁ := sol.nsfDecayRate μ κ
    let E := sol.nsfTotalEnergy μ κ t
    Real.exp (c₁ * s) * sol.vxSupBound μ M s ≤
      sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy +
        (1 / M ^ 4) * (sol.vxSupCoeff μ * (E * sol.accelRemainderFactor μ κ E) +
          sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (c₁ + 1) * E)) := by
  intro c₁ E
  have hCvx := sol.vxSupCoeff_pos hμ
  have hacc := sol.nsf_accel_energy_bound hμ hκ hM hmom hap hs hst htT
  have hdiss_nn : 0 ≤ c₁ * ∫ τ in (0 : ℝ)..s,
      Real.exp (c₁ * τ) * ∫ x in (-1 : ℝ)..1, sol.vxt x τ ^ 2 :=
    mul_nonneg (sol.nsfDecayRate_pos hμ hκ).le (intervalIntegral.integral_nonneg hs fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have hvt_bd : Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) ≤
      sol.accelExpBase μ κ * sol.nsfInitialEnergy +
        (1 / M ^ 4) * (E * sol.accelRemainderFactor μ κ E) := by
    dsimp only [c₁, E] at hacc hdiss_nn ⊢; linarith
  have hΘx_bd := sol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hs hst
  have heq : Real.exp (c₁ * s) * sol.vxSupBound μ M s =
      sol.vxSupCoeff μ * (Real.exp (c₁ * s) * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y s ^ 2) +
      (1 / M ^ 4) *
        (sol.vxSupCoeff μ * (Real.exp (c₁ * s) * ∫ y in (-1 : ℝ)..1, sol.Θx y s ^ 2)) := by
    rw [vxSupBound_def]; ring
  rw [heq]
  have hm1 := mul_le_mul_of_nonneg_left hvt_bd hCvx.le
  have hm2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hΘx_bd hCvx.le) (by positivity : 0 ≤ 1 / M ^ 4)
  dsimp only [c₁, E] at hm1 hm2 ⊢
  linarith

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130

