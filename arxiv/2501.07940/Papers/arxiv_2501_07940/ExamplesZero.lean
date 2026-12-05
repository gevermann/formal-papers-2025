module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07940.LFunction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root-Finding Criteria and Zero-Wave Multiplicity Example (`c = 0.99`, `p = 0.4`)

This module formalizes general intermediate-value root criteria for the counting function $L$,
sufficient trough-negativity criteria for the inner solution $z_2$, and the concrete non-existence
example at $(c, p) = (99 / 100, 4 / 10)$ from Section 5 of `arXiv:2501.07940v1`.

## Main declarations

* `exists_Lfun_root_in_Icc`, `z2Profile_lt_neg_one_of_bounds`: intermediate-value root finder for
  `Lfun` and second-derivative / cosine criterion for `z2Profile c ξ γ δ t < -1`.
* `thetaMin_gt_neg_thirteen_at_099`, `Lfun_at_099_04_neg_thirteen_lt_two`,
  `L2Term_at_099_04_theta1_lt_one`, `no_wave_at_099_04`, `ncard_waves_at_099_04`,
  `no_pde_wave_at_099_04`: non-existence of even one-troughed travelling waves and PDE solutions
  at $c = 99 / 100$, $p = 4 / 10$.

## Source correspondence

* Section 5 of `arXiv:2501.07940v1`: non-existence example at $(c, p) = (0.99, 0.4)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2501_07940

/-! ### 1. Elementary Polynomial, Exponential, and `thetaMin` Bounds -/

private lemma rat_lt_sqrt {a x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 < a) : x < Real.sqrt a :=
  (Real.lt_sqrt hx).mpr h

private lemma sqrt_lt_rat {a x : ℝ} (hx : 0 < x) (h : a < x ^ 2) : Real.sqrt a < x :=
  (Real.sqrt_lt' hx).mpr h

private lemma sqrt_disc_eq_p_local (c p : ℝ) :
    Real.sqrt (c ^ 4 - 4 * (p * c ^ 4 / 4)) = c ^ 2 * Real.sqrt (1 - p) := by
  rw [show c ^ 4 - 4 * (p * c ^ 4 / 4) = (c ^ 2) ^ 2 * (1 - p) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]

private noncomputable def arctanPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)

private noncomputable def arctanDerivPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * x ^ (2 * i)

private lemma arctanPoly_zero (n : ℕ) : arctanPoly n 0 = 0 := by simp [arctanPoly]

private lemma arctanPoly4_eq (x : ℝ) :
    arctanPoly 4 x = x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 := by
  simp only [arctanPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma arctanPoly4_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ arctanPoly 4 x := by
  rw [arctanPoly4_eq]
  have h1 : 0 ≤ x * (1 - x ^ 2 / 3) := mul_nonneg hx0 (by nlinarith)
  have h2 : 0 ≤ x ^ 5 * (1 / 5 - x ^ 2 / 7) := mul_nonneg (pow_nonneg hx0 5) (by nlinarith)
  linarith [show x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 =
      x * (1 - x ^ 2 / 3) + x ^ 5 * (1 / 5 - x ^ 2 / 7) by ring]

private lemma hasDerivAt_arctanPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPoly n) (arctanDerivPoly n x) x := by
  have hterm : ∀ i ∈ Finset.range n,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1))
        ((-1 : ℝ) ^ i * x ^ (2 * i)) x := fun i _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * i + 1))
        (((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i)) x := by simpa using hasDerivAt_pow (2 * i + 1) x
    refine ((hp.const_mul ((-1 : ℝ) ^ i)).div_const ((2 * i + 1 : ℝ))).congr_deriv ?_
    have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma arctanDerivPoly_mul_one_add_sq (n : ℕ) (t : ℝ) :
    (1 + t ^ 2) * arctanDerivPoly n t = 1 - (-t ^ 2) ^ n := by
  induction n with
  | zero => simp [arctanDerivPoly]
  | succ n ih =>
    rw [arctanDerivPoly, Finset.sum_range_succ, ← arctanDerivPoly, mul_add, ih, pow_succ]; ring

private lemma arctanPoly_even_le_arctan {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * k) x ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - arctanPoly (2 * k) t
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t _ ↦
    ((Real.hasDerivAt_arctan t).sub
      (hasDerivAt_arctanPoly (2 * k) t)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t)
        (interior (Set.Ici (0 : ℝ))) t := fun t _ ↦
    ((Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly (2 * k) t)).hasDerivWithinAt
  have hf_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ 1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hid : 1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t = (t ^ 2) ^ (2 * k) / (1 + t ^ 2) := by
      have hmul := arctanDerivPoly_mul_one_add_sq (2 * k) t
      rw [neg_pow, Even.neg_one_pow (even_two_mul k), one_mul] at hmul
      field_simp [hpos.ne']; linarith
    rw [hid]; positivity
  have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv hf_nonneg)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle; rw [Real.arctan_zero, arctanPoly_zero] at hle; linarith

private noncomputable def expPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, y ^ m / m.factorial

private lemma expPoly6_eq (y : ℝ) :
    expPoly 6 y = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private lemma exp_le_pow8_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 8 * y) (hy1 : y ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ (expPoly n y + y ^ n * (n + 1) / (n.factorial * n)) ^ 8 := by
  have hy0 : 0 ≤ y := by linarith
  have h8 := pow_le_pow_left₀ (Real.exp_pos y).le (Real.exp_bound' hy0 hy1 hn) 8
  rw [← Real.exp_nat_mul] at h8; push_cast at h8; exact (Real.exp_le_exp.mpr hxy).trans h8

private noncomputable def thetaDiff (c θ : ℝ) : ℝ :=
  Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c θ) - (θ ^ 2 + Real.sqrt (2 - c ^ 2) * θ + 1)

private lemma thetaDiff_thetaMin {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    thetaDiff c (thetaMin c) = 0 := by
  have hspec := thetaMin_spec hc0 hc2
  rw [tStar_def, show 2 * (Real.sqrt (2 - c ^ 2) / 2) = Real.sqrt (2 - c ^ 2) by ring] at hspec
  exact sub_eq_zero.mpr hspec

private lemma thetaDiff_strictMonoOn {c : ℝ} (hc2 : c ^ 2 < 2) :
    StrictMonoOn (thetaDiff c) (Set.Iic (-Real.sqrt (2 - c ^ 2) / 2)) := by
  intro x _ y hy hxy
  have hs_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hom_pos : 0 < Real.sqrt (2 + c ^ 2) / 2 :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  have hy_neg : y < 0 := lt_of_le_of_lt hy (by linarith)
  have hx_neg : x < 0 := lt_trans hxy hy_neg
  have harg : (Real.sqrt (2 - c ^ 2) / 2 * y + 1) / (Real.sqrt (2 + c ^ 2) / 2 * y) <
      (Real.sqrt (2 - c ^ 2) / 2 * x + 1) / (Real.sqrt (2 + c ^ 2) / 2 * x) := by
    rw [← sub_pos]
    have hprod := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hom_pos hx_neg) hy_neg
    have hdiff : (Real.sqrt (2 - c ^ 2) / 2 * x + 1) / (Real.sqrt (2 + c ^ 2) / 2 * x) -
        (Real.sqrt (2 - c ^ 2) / 2 * y + 1) / (Real.sqrt (2 + c ^ 2) / 2 * y) =
        (y - x) / (Real.sqrt (2 + c ^ 2) / 2 * x * y) := by
      field_simp [hom_pos.ne', hx_neg.ne, hy_neg.ne]; ring
    rw [hdiff]; exact div_pos (sub_pos.mpr hxy) hprod
  have hexp_lt : Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c x) <
      Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c y) := by
    rw [Real.exp_lt_exp]; refine mul_lt_mul_of_pos_left ?_ hs_pos
    rw [tStarExpr_def, tStarExpr_def]
    exact div_lt_div_of_pos_right (by linarith [Real.arctan_lt_arctan_iff.mpr harg]) hom_pos
  have hquad_lt : y ^ 2 + Real.sqrt (2 - c ^ 2) * y + 1 <
      x ^ 2 + Real.sqrt (2 - c ^ 2) * x + 1 := by
    have hfac : (x ^ 2 + Real.sqrt (2 - c ^ 2) * x + 1) -
        (y ^ 2 + Real.sqrt (2 - c ^ 2) * y + 1) = (x - y) * (x + y + Real.sqrt (2 - c ^ 2)) := by
      ring
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hxy)
      (by linarith [Set.mem_Iic.mp hy, hxy] : x + y + Real.sqrt (2 - c ^ 2) < 0)]
  dsimp only [thetaDiff]; linarith

private lemma lt_thetaMin_of_thetaDiff_neg {c a : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (ha : a ≤ -Real.sqrt (2 - c ^ 2) / 2) (hneg : thetaDiff c a < 0) : a < thetaMin c := by
  by_contra hge; push Not at hge
  have hs : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hmin : thetaMin c ≤ -Real.sqrt (2 - c ^ 2) / 2 := by
    linarith [thetaMin_lt_neg_sqrt hc0 hc2]
  have hmono := (thetaDiff_strictMonoOn hc2).monotoneOn hmin ha hge
  rw [thetaDiff_thetaMin hc0 hc2] at hmono; linarith

/-! ### 2. General Root Existence and Inner Trough Bounds -/

/-- Intermediate-value existence of a root `θ ∈ Set.Icc a b` of `Lfun c p θ = k` on any
closed interval `[a, b]` strictly below `theta1 c p` when `p0 c < p`. -/
theorem exists_Lfun_root_in_Icc {c p a b : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) (hab : a ≤ b) (hb : b < theta1 c p)
    {k : ℕ} (ha_gt : (k : ℝ) ≤ Lfun c p a) (hb_lt : Lfun c p b ≤ (k : ℝ)) :
    ∃ θ ∈ Set.Icc a b, Lfun c p θ = k := by
  have h12 := theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp
  have hcont : ContinuousOn (Lfun c p) (Set.Icc a b) := fun θ hθ ↦ by
    have hθ1 : θ ≠ theta1 c p := (lt_of_le_of_lt hθ.2 hb).ne
    have hθ2 : θ ≠ theta2 c p := (lt_trans (lt_of_le_of_lt hθ.2 hb) h12).ne
    exact (hasDerivAt_Lfun hc0 hc2 hp0 hp1 hθ1 hθ2).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' hab hcont ⟨hb_lt, ha_gt⟩

/-- Sufficient analytic conditions ensuring that the inner even profile `z2Profile c ξ γ δ`
stays strictly below `-1` on `(t₁, 0]`, using a monotone-decreasing step `[t₁, t₁ + Δ]` and a
cosine-dominated tail `[t₁ + Δ, 0]`. -/
theorem z2Profile_lt_neg_one_of_bounds {c ξ a b t₁ θ γ δ Δ : ℝ}
    (hk1 : 0 < kappa1 c ξ) (hγ_nonpos : γ ≤ 0)
    (hθ : θ ∈ Set.Icc a b) (ht₁ : z2Profile c ξ γ δ t₁ = -1)
    (hderiv : deriv (z2Profile c ξ γ δ) t₁ = θ) (hΔ : 0 < Δ)
    (h1b : -Real.pi / 2 < kappa1 c ξ * (t₁ + Δ))
    (h2 : b + (|γ| * kappa1 c ξ ^ 2 + |δ| * kappa2 c ξ ^ 2) * Δ < 0)
    (h3 : -|γ| * Real.cos (kappa1 c ξ * (t₁ + Δ)) + |δ| + (1 - ξ) / ξ < -1) :
    ∀ t ∈ Set.Icc t₁ 0, t ≠ t₁ → z2Profile c ξ γ δ t < -1 := by
  let z2 := z2Profile c ξ γ δ
  let M : ℝ := |γ| * kappa1 c ξ ^ 2 + |δ| * kappa2 c ξ ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hz2_cd : ContDiff ℝ 4 z2 := contDiff_z2Profile c ξ γ δ
  have hderiv_bound : ∀ s : ℝ, iteratedDeriv 2 z2 s ≤ M := fun s ↦ by
    rw [iteratedDeriv_two_z2Profile]
    have hc1 : -γ * kappa1 c ξ ^ 2 * Real.cos (kappa1 c ξ * s) ≤ |γ| * kappa1 c ξ ^ 2 := by
      have h := le_abs_self (-γ * kappa1 c ξ ^ 2 * Real.cos (kappa1 c ξ * s))
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (kappa1 c ξ))] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    have hc2 : -(δ * kappa2 c ξ ^ 2 * Real.cos (kappa2 c ξ * s)) ≤ |δ| * kappa2 c ξ ^ 2 := by
      have h := le_abs_self (-(δ * kappa2 c ξ ^ 2 * Real.cos (kappa2 c ξ * s)))
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (kappa2 c ξ))] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    linarith
  have hderiv_neg : ∀ s ∈ Set.Icc t₁ (t₁ + Δ), deriv z2 s < 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · have : 0 ≤ M * Δ := mul_nonneg hM_nonneg hΔ.le; linarith [hθ.2]
    · have hcont : ContinuousOn (deriv z2) (Set.Icc t₁ s) := by
        have hd : Continuous (deriv z2) := by
          simpa [iteratedDeriv_one] using hz2_cd.continuous_iteratedDeriv 1 (by norm_num)
        exact hd.continuousOn
      have hdiff : ∀ x ∈ Set.Ioo t₁ s, HasDerivAt (deriv z2) (iteratedDeriv 2 z2 x) x :=
        fun x _ ↦ by
          have hx := (hz2_cd.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
          simpa [iteratedDeriv_succ, iteratedDeriv_one] using hx
      obtain ⟨ξ₀, _, hξ₀⟩ := exists_hasDerivAt_eq_slope (deriv z2) (iteratedDeriv 2 z2)
        hts hcont hdiff
      have hslope : deriv z2 s - deriv z2 t₁ ≤ M * (s - t₁) := by
        linarith [(div_le_iff₀ (sub_pos.mpr hts)).mp (hξ₀.symm ▸ hderiv_bound ξ₀)]
      have hM_le := mul_le_mul_of_nonneg_left (by linarith [hs.2] : s - t₁ ≤ Δ) hM_nonneg
      linarith [hθ.2]
  have hz2_anti : StrictAntiOn z2 (Set.Icc t₁ (t₁ + Δ)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ (t₁ + Δ))
      (hz2_cd.continuous_iteratedDeriv 0 (by norm_num)).continuousOn
      (fun x _ ↦ (hz2_cd.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ hderiv_neg x (interior_subset hx))
  intro t ht ht_ne
  have ht_gt : t₁ < t := lt_of_le_of_ne ht.1 ht_ne.symm
  rcases le_or_gt t (t₁ + Δ) with hle | hgt
  · linarith [hz2_anti ⟨le_rfl, by linarith⟩ ⟨ht.1, hle⟩ ht_gt, ht₁]
  · have hk1t_le : -(kappa1 c ξ * t) ≤ -(kappa1 c ξ * (t₁ + Δ)) := by
      linarith [mul_le_mul_of_nonneg_left hgt.le hk1.le]
    have hk1t_nonneg : 0 ≤ -(kappa1 c ξ * t) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hk1.le ht.2]
    have hcos_ge : Real.cos (kappa1 c ξ * (t₁ + Δ)) ≤ Real.cos (kappa1 c ξ * t) := by
      rw [← Real.cos_neg (kappa1 c ξ * (t₁ + Δ)), ← Real.cos_neg (kappa1 c ξ * t)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hk1t_nonneg (by linarith [Real.pi_pos]) hk1t_le
    have hγ_eq : γ = -|γ| := by linarith [abs_of_nonpos hγ_nonpos]
    have hγ_term : γ * Real.cos (kappa1 c ξ * t) ≤ -(|γ| * Real.cos (kappa1 c ξ * (t₁ + Δ))) := by
      calc γ * Real.cos (kappa1 c ξ * t)
          = (-|γ|) * Real.cos (kappa1 c ξ * t) := by conv_lhs => rw [hγ_eq]
        _ = -(|γ| * Real.cos (kappa1 c ξ * t)) := by ring
        _ ≤ -(|γ| * Real.cos (kappa1 c ξ * (t₁ + Δ))) := by gcongr
    have hδ_term : δ * Real.cos (kappa2 c ξ * t) ≤ |δ| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_cos_le_one _)
    linarith [z2Profile_apply c ξ γ δ t]

/-! ### 3. Section 5 Non-Existence Example (`c = 99 / 100`, `p = 4 / 10`) -/

private lemma c099_pos : (0 : ℝ) < 99 / 100 := by norm_num
private lemma c099_sq_lt_two : ((99 / 100 : ℝ) ^ 2) < 2 := by norm_num
private lemma p04_pos : (0 : ℝ) < 4 / 10 := by norm_num
private lemma p04_lt_one : (4 / 10 : ℝ) < 1 := by norm_num
private lemma p0_at_099_lt_04 : p0 (99 / 100) < 4 / 10 := by rw [p0_def]; norm_num

private lemma s099_bounds :
    (10099 / 10000 : ℝ) < Real.sqrt (2 - (99 / 100) ^ 2) ∧
      Real.sqrt (2 - (99 / 100) ^ 2) < 10100 / 10000 :=
  ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma om2_099_bounds :
    (17262 / 10000 : ℝ) < Real.sqrt (2 + (99 / 100) ^ 2) ∧
      Real.sqrt (2 + (99 / 100) ^ 2) < 17263 / 10000 :=
  ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma sq1mp_04_bounds :
    (77459 / 10 ^ 5 : ℝ) < Real.sqrt (1 - 4 / 10) ∧ Real.sqrt (1 - 4 / 10) < 77460 / 10 ^ 5 :=
  ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma kappa1_099_04_bounds :
    (3323 / 10000 : ℝ) < kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) ∧
      kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) < 3324 / 10000 := by
  have hd := sqrt_disc_eq_p_local (99 / 100) (4 / 10)
  obtain ⟨hlo, hhi⟩ := sq1mp_04_bounds; rw [kappa1_def, hd]
  exact ⟨rat_lt_sqrt (by norm_num) (by nlinarith), sqrt_lt_rat (by norm_num) (by nlinarith)⟩

private lemma kappa2_099_04_bounds :
    (9325 / 10000 : ℝ) < kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) ∧
      kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) < 9326 / 10000 := by
  have hd := sqrt_disc_eq_p_local (99 / 100) (4 / 10)
  obtain ⟨hlo, hhi⟩ := sq1mp_04_bounds; rw [kappa2_def, hd]
  exact ⟨rat_lt_sqrt (by norm_num) (by nlinarith), sqrt_lt_rat (by norm_num) (by nlinarith)⟩

/-- Lower bound `-13 < thetaMin (99 / 100)` at the non-existence parameter `c = 99 / 100`. -/
theorem thetaMin_gt_neg_thirteen_at_099 : -13 < thetaMin (99 / 100) := by
  obtain ⟨hs_lo, hs_hi⟩ := s099_bounds; obtain ⟨hom_lo, _⟩ := om2_099_bounds
  refine lt_thetaMin_of_thetaDiff_neg c099_pos c099_sq_lt_two (by linarith) ?_
  have harg_lo : (495 / 1000 : ℝ) ≤ (Real.sqrt (2 - (99 / 100) ^ 2) / 2 * (-13) + 1) /
      (Real.sqrt (2 + (99 / 100) ^ 2) / 2 * (-13)) := by
    have hden_pos : 0 < 13 * Real.sqrt (2 + (99 / 100) ^ 2) := by positivity
    rw [show (Real.sqrt (2 - (99 / 100) ^ 2) / 2 * (-13) + 1) /
        (Real.sqrt (2 + (99 / 100) ^ 2) / 2 * (-13)) =
        (13 * Real.sqrt (2 - (99 / 100) ^ 2) - 2) / (13 * Real.sqrt (2 + (99 / 100) ^ 2)) by
      field_simp; ring, le_div_iff₀ hden_pos]
    nlinarith
  have harc_lo : arctanPoly 4 (495 / 1000) ≤ Real.arctan _ :=
    (arctanPoly_even_le_arctan (k := 2) (by norm_num)).trans (Real.arctan_mono harg_lo)
  have harc_val : (459 / 1000 : ℝ) < arctanPoly 4 (495 / 1000) := by rw [arctanPoly4_eq]; norm_num
  have hpi : Real.pi < 31416 / 10000 := by norm_num; linarith [Real.pi_lt_d4]
  have htstar_hi : tStarExpr (99 / 100) (-13) ≤ (3 * (31416 / 10000) / 2 - 459 / 1000) /
      (17262 / 20000) := by
    rw [tStarExpr_def]; exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  have htstar_nonneg : 0 ≤ tStarExpr (99 / 100) (-13) := by
    rw [tStarExpr_def]
    have harc_lt := Real.arctan_lt_pi_div_two
      ((Real.sqrt (2 - (99 / 100) ^ 2) / 2 * (-13) + 1) /
        (Real.sqrt (2 + (99 / 100) ^ 2) / 2 * (-13)))
    exact div_nonneg (by linarith [Real.pi_pos]) (by positivity)
  have hprod_le : Real.sqrt (2 - (99 / 100) ^ 2) * tStarExpr (99 / 100) (-13) ≤
      8 * (623 / 1000) := by
    have h1 := mul_le_mul hs_hi.le htstar_hi htstar_nonneg (by positivity)
    linarith [show (10100 / 10000 : ℝ) * ((3 * (31416 / 10000) / 2 - 459 / 1000) /
        (17262 / 20000)) ≤ 8 * (623 / 1000) by norm_num]
  have hexp_hi := exp_le_pow8_of_le (mul_nonneg (by positivity) htstar_nonneg) hprod_le
    (by norm_num) (by norm_num : (0 : ℕ) < 6)
  have hexp_num : (expPoly 6 (623 / 1000) +
      (623 / 1000) ^ 6 * (6 + 1) / ((6 : ℕ).factorial * 6)) ^ 8 < 147 := by
    rw [expPoly6_eq]; norm_num [Nat.factorial]
  have hquad_lo : (156 : ℝ) < (-13 : ℝ) ^ 2 + Real.sqrt (2 - (99 / 100) ^ 2) * (-13) + 1 := by
    nlinarith
  dsimp only [thetaDiff]; linarith

private lemma L2Term_099_04_lt_one_of_bounds {θ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hk1_lo : (3323 / 10000 : ℝ) < kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4))
    (hk2_hi : kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) < 9326 / 10000)
    (hr_le : r ≤ (kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) *
        (-(kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
          (4 / 10) * (99 / 100) ^ 4 / 4 +
          ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * Real.sqrt (2 - (99 / 100) ^ 2))) /
      (((4 / 10) * (99 / 100) ^ 4 / 4) *
        (θ * (kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
          Real.sqrt (2 - (99 / 100) ^ 2) + θ * (1 - (99 / 100) ^ 2))))
    (hcheck : (9326 / 3323 : ℝ) * (1 / 2 - arctanPoly 4 r / (31416 / 10000)) < 1) :
    L2Term (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) θ < 1 := by
  rw [L2Term_def]
  set arg := (kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) *
      (-(kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
        (4 / 10) * (99 / 100) ^ 4 / 4 +
        ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * Real.sqrt (2 - (99 / 100) ^ 2))) /
    (((4 / 10) * (99 / 100) ^ 4 / 4) *
      (θ * (kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
        Real.sqrt (2 - (99 / 100) ^ 2) + θ * (1 - (99 / 100) ^ 2)))
  have harc_ge : arctanPoly 4 r ≤ Real.arctan arg :=
    (arctanPoly_even_le_arctan (k := 2) hr0).trans (Real.arctan_mono hr_le)
  have hpi : Real.pi < 31416 / 10000 := by norm_num; linarith [Real.pi_lt_d4]
  have hdiv_ge :=
    div_le_div₀ ((arctanPoly4_nonneg hr0 hr1).trans harc_ge) harc_ge Real.pi_pos hpi.le
  have hk1_pos : 0 < kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) := by linarith
  have hratio : kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) /
      kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) < 9326 / 3323 := by
    rw [div_lt_div_iff₀ hk1_pos (by norm_num)]; nlinarith
  have hfactor : 1 / 2 - Real.arctan arg / Real.pi ≤ 1 / 2 - arctanPoly 4 r / (31416 / 10000) := by
    linarith
  rcases le_or_gt 0 (1 / 2 - Real.arctan arg / Real.pi) with hnn | hneg
  · linarith [mul_le_mul hratio.le hfactor hnn (by norm_num)]
  · have hk2_pos : 0 < kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) :=
      kappa2_pos (by norm_num : (99 / 100 : ℝ) ≠ 0)
    linarith [mul_neg_of_pos_of_neg (div_pos hk2_pos hk1_pos) hneg]

private lemma r2_099_04_le (θ r : ℝ) (hθ_le : θ ≤ -78 / 10) (hr0 : 0 ≤ r)
    (hs_lo : (10099 / 10000 : ℝ) < Real.sqrt (2 - (99 / 100) ^ 2))
    (hs_hi : Real.sqrt (2 - (99 / 100) ^ 2) < 10100 / 10000)
    (hk1_lo : (3323 / 10000 : ℝ) < kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4))
    (hk2_lo : (9325 / 10000 : ℝ) < kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4))
    (hk2_hi : kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) < 9326 / 10000)
    (hcheck : (3323 / 10000 : ℝ) * (-(9325 / 10000) ^ 2 + (4 / 10) * (99 / 100) ^ 4 / 4 +
        ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * (10099 / 10000)) ≤
      r * (((4 / 10) * (99 / 100) ^ 4 / 4) * (θ * (9326 / 10000) ^ 2 + (10099 / 10000) +
        θ * (1 - (99 / 100) ^ 2)))) :
    r ≤ (kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) *
        (-(kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
          (4 / 10) * (99 / 100) ^ 4 / 4 +
          ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * Real.sqrt (2 - (99 / 100) ^ 2))) /
      (((4 / 10) * (99 / 100) ^ 4 / 4) *
        (θ * (kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
          Real.sqrt (2 - (99 / 100) ^ 2) + θ * (1 - (99 / 100) ^ 2))) := by
  have hk2_sq_lo : (9325 / 10000 : ℝ) ^ 2 <
      kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) ^ 2 := by nlinarith
  have hk2_sq_hi : kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) ^ 2 <
      (9326 / 10000 : ℝ) ^ 2 := by nlinarith
  have hden_neg : ((4 / 10) * (99 / 100) ^ 4 / 4) *
      (θ * (kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
        Real.sqrt (2 - (99 / 100) ^ 2) + θ * (1 - (99 / 100) ^ 2)) < 0 := by nlinarith
  rw [le_div_iff_of_neg hden_neg]
  have hbr_lt : -(kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4)) ^ 2 +
      (4 / 10) * (99 / 100) ^ 4 / 4 +
      ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * Real.sqrt (2 - (99 / 100) ^ 2) <
      -(9325 / 10000) ^ 2 + (4 / 10) * (99 / 100) ^ 4 / 4 +
        ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * (10099 / 10000) := by nlinarith
  have hbr_neg : -(9325 / 10000 : ℝ) ^ 2 + (4 / 10) * (99 / 100) ^ 4 / 4 +
      ((4 / 10) * (99 / 100) ^ 4 / 4) * θ * (10099 / 10000) < 0 := by nlinarith
  have hnum_le := (mul_lt_mul_of_pos_left hbr_lt (by linarith :
    0 < kappa1 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4))).trans
    (mul_lt_mul_of_neg_right hk1_lo hbr_neg)
  have hden_ineq : θ * (9326 / 10000 : ℝ) ^ 2 + (10099 / 10000) + θ * (1 - (99 / 100) ^ 2) ≤
      θ * kappa2 (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) ^ 2 + Real.sqrt (2 - (99 / 100) ^ 2) +
        θ * (1 - (99 / 100) ^ 2) := by nlinarith
  have hden_ge := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ineq
    (by norm_num : 0 ≤ (4 / 10 : ℝ) * (99 / 100) ^ 4 / 4)) hr0
  linarith

/-- Upper bound `Lfun (99 / 100) (4 / 10) (-13) < 2` at the non-existence threshold `-13`. -/
theorem Lfun_at_099_04_neg_thirteen_lt_two : Lfun (99 / 100) (4 / 10) (-13) < 2 := by
  obtain ⟨hs_lo, hs_hi⟩ := s099_bounds; obtain ⟨hk1_lo, _⟩ := kappa1_099_04_bounds
  obtain ⟨hk2_lo, hk2_hi⟩ := kappa2_099_04_bounds; rw [Lfun_def, Lxi_def]
  have hL1 : L1Term (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) (-13) < 1 := by
    rw [L1Term_def]
    set x := (kappa2 (99 / 100) (4 / 10 * (99 / 100) ^ 4 / 4) *
      (-kappa1 (99 / 100) (4 / 10 * (99 / 100) ^ 4 / 4) ^ 2 +
        4 / 10 * (99 / 100) ^ 4 / 4 + 4 / 10 * (99 / 100) ^ 4 / 4 * -13 *
        Real.sqrt (2 - (99 / 100) ^ 2))) /
      (4 / 10 * (99 / 100) ^ 4 / 4 * (-13 * kappa1 (99 / 100)
        (4 / 10 * (99 / 100) ^ 4 / 4) ^ 2 + Real.sqrt (2 - (99 / 100) ^ 2) +
        -13 * (1 - (99 / 100) ^ 2)))
    have hdiv : Real.arctan x / Real.pi < 1 / 2 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two x])
    linarith
  have hL2 := L2Term_099_04_lt_one_of_bounds (r := 333 / 500) (by norm_num) (by norm_num)
    hk1_lo hk2_hi (r2_099_04_le (-13) (333 / 500) (by norm_num) (by norm_num) hs_lo hs_hi hk1_lo
      hk2_lo hk2_hi (by norm_num)) (by rw [arctanPoly4_eq]; norm_num)
  linarith

/-- Upper bound `L2Term (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) (theta1 (99 / 100) (4 / 10)) < 1`
ensuring no root exists at or above `theta1`. -/
theorem L2Term_at_099_04_theta1_lt_one :
    L2Term (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) (theta1 (99 / 100) (4 / 10)) < 1 := by
  obtain ⟨hs_lo, hs_hi⟩ := s099_bounds; obtain ⟨_, hsq_hi⟩ := sq1mp_04_bounds
  obtain ⟨hk1_lo, _⟩ := kappa1_099_04_bounds; obtain ⟨hk2_lo, hk2_hi⟩ := kappa2_099_04_bounds
  have hth1_gt : (-78 / 10 : ℝ) < theta1 (99 / 100) (4 / 10) := by
    rw [theta1_def]
    have hden_pos : 0 < 2 - (99 / 100 : ℝ) ^ 2 - (99 / 100) ^ 2 * Real.sqrt (1 - 4 / 10) := by
      nlinarith
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have h12 := theta1_lt_theta2_of_p_gt_p0 c099_pos c099_sq_lt_two p04_lt_one p0_at_099_lt_04
  have hL2_mono := L2Term_strictAntiOn_Iio_theta2 c099_pos c099_sq_lt_two p04_pos p04_lt_one
    (lt_trans hth1_gt h12) h12 hth1_gt
  have hL2_78 := L2Term_099_04_lt_one_of_bounds (r := 223 / 250) (by norm_num) (by norm_num)
    hk1_lo hk2_hi (r2_099_04_le (-78 / 10) (223 / 250) le_rfl (by norm_num) hs_lo hs_hi hk1_lo
      hk2_lo hk2_hi (by norm_num)) (by rw [arctanPoly4_eq]; norm_num)
  linarith

/-- Non-existence of any even one-troughed travelling wave at `c = 99 / 100` and
`ξ = (4 / 10) * (99 / 100) ^ 4 / 4` (i.e. `p = 4 / 10`). -/
theorem no_wave_at_099_04 :
    ∀ z : ℝ → ℝ, ¬ IsEvenOneTroughedWave (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) z := by
  intro z hz
  obtain ⟨t₁, ⟨ht₁_neg, ht₁_set, _⟩, _⟩ := evenOneTroughed_crossing_structure hz c099_sq_lt_two
  have ht₁ : z t₁ = -1 := by
    have : t₁ ∈ ({t₁, -t₁} : Set ℝ) := by simp
    rwa [← ht₁_set, Set.mem_ofPred_eq] at this
  obtain ⟨hθ_mem, _, hmatch⟩ :=
    matching_system_of_wave c099_pos c099_sq_lt_two p04_pos p04_lt_one hz ht₁_neg ht₁
  set θ := deriv z t₁
  have hθ_gt : -13 < θ := lt_trans thetaMin_gt_neg_thirteen_at_099 hθ_mem.1
  rcases hmatch with ⟨hθ_ne, k, _, hLk⟩ | ⟨_, k, _, _, hL2k⟩
  · rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · have h1 := (Lfun_mem_Ioo_of_lt_theta1 c099_pos c099_sq_lt_two p04_pos p04_lt_one
        p0_at_099_lt_04 hlt).1
      have h2 := Lfun_strictAntiOn_Iio_theta1 c099_pos c099_sq_lt_two p04_pos p04_lt_one
        p0_at_099_lt_04 (lt_trans hθ_gt hlt) hlt hθ_gt
      have h1' : 1 < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
      have h3' : k < 2 := by
        exact_mod_cast (by linarith [Lfun_at_099_04_neg_thirteen_lt_two] : (k : ℝ) < 2)
      lia
    · have h0 := (Lfun_mem_Ioo_of_mem_Ioo_theta1_theta2 c099_pos c099_sq_lt_two p04_pos p04_lt_one
        p0_at_099_lt_04 ⟨hgt, hθ_mem.2⟩).1
      have h1 := Lfun_gt_at_theta1 c099_pos c099_sq_lt_two p04_pos p04_lt_one
        p0_at_099_lt_04 hgt hθ_mem.2
      have h0' : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
      have hlt1' : k < 1 := by
        exact_mod_cast (by linarith [L2Term_at_099_04_theta1_lt_one] : (k : ℝ) < 1)
      lia
  · have h0 := (L2Term_at_theta1_mem_Ioo c099_pos c099_sq_lt_two p04_pos p04_lt_one
      p0_at_099_lt_04).1
    have h0' : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have hlt1' : k < 1 := by
      exact_mod_cast (by linarith [L2Term_at_099_04_theta1_lt_one] : (k : ℝ) < 1)
    lia

/-- Exact wave cardinality `0` at `c = 99 / 100` and `p = 4 / 10`. -/
theorem ncard_waves_at_099_04 :
    ({z : ℝ → ℝ | IsEvenOneTroughedWave (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) z}).ncard =
      0 := by
  have hempty : {z : ℝ → ℝ |
      IsEvenOneTroughedWave (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) z} = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz ↦ no_wave_at_099_04 z hz
  rw [hempty, Set.ncard_empty]

/-- Non-existence of any even one-troughed travelling-wave PDE solution at `c = 99 / 100` and
`b = ((4 / 10) * (99 / 100) ^ 4 / 4) * a` for every `a > 0`. -/
theorem no_pde_wave_at_099_04 :
    ∀ a > 0, ∀ z, ¬ (IsBeamPDESolution a (((4 / 10) * (99 / 100) ^ 4 / 4) * a)
        (travellingWaveProfileToPDE a (99 / 100) z) ∧
      IsEvenOneTroughedWave (99 / 100) ((4 / 10) * (99 / 100) ^ 4 / 4) z) :=
  fun _ _ z h ↦ no_wave_at_099_04 z h.2

end Papers.arxiv_2501_07940
