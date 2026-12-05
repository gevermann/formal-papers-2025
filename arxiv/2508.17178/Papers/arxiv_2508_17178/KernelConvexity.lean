module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.GradientIdentity
public import Papers.arxiv_2508_17178.CaputoIdentities
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotonicity, Column Dominance, and Discrete Convexity of L2 Caputo Auxiliary Kernels

This module proves the full row monotonicity, column dominance, and discrete convexity properties
of the modified L2 Caputo auxiliary convolution kernels $J_{n-k}^{(n)}$ (`arXiv:2508.17178v1`,
Section 2) under $\alpha \in (0, 1)$ and $\rho_k \ge 1$, combining an interior Peano-kernel pivot
at $t_{k-1}$ with rescaled boundary estimates near the diagonal, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.auxKernelJ_mono`,
  `Papers.arxiv_2508_17178.auxKernelJ_dominance`,
  `Papers.arxiv_2508_17178.auxKernelJ_convex`: row monotonicity, column dominance, and discrete
  convexity of $J_{n-k}^{(n)}$ for $\alpha \in (0, 1)$ and $\rho_j \ge 1$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Th.2.5}` (L533--549): monotonicity, convexity, and dominance of $J_{n-k}^{(n)}$ under
    $\rho_n \ge 1$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_17178

open MeasureTheory Set

/-! ### 1. Calculus Helpers and Interior Peano-Kernel Pivot -/

section InteriorPeano

variable {N : ℕ} {T : ℝ}

private lemma integral_eq_sub_of_hasDerivAt_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) = F b - F a := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [hu])
    (hf.intervalIntegrable_of_Icc hab)

private lemma gamma_two_sub_eq {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
  have h1 : 0 < 1 - α := by linarith
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1.ne']

private lemma gamma_three_sub_eq {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (3 - α) = (2 - α) * (1 - α) * Real.Gamma (1 - α) := by
  have h2 : 0 < 2 - α := by linarith
  rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2.ne',
    gamma_two_sub_eq hα1, mul_assoc]

private lemma hasDerivAt_sub_rpow {T_val p s : ℝ} (hs : s < T_val) :
    HasDerivAt (fun x ↦ (T_val - x) ^ p) (-p * (T_val - s) ^ (p - 1)) s := by
  have hpos : 0 < T_val - s := sub_pos.mpr hs
  have hsub : HasDerivAt (fun x ↦ T_val - x) (-1) s :=
    ((hasDerivAt_const s T_val).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
  exact (hsub.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)

private lemma continuousOn_sub_rpow_Icc {T_val a b : ℝ} (p : ℝ) (hb : b < T_val) :
    ContinuousOn (fun x ↦ (T_val - x) ^ p) (Icc a b) :=
  fun _ hx ↦ (hasDerivAt_sub_rpow (hx.2.trans_lt hb)).continuousAt.continuousWithinAt

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hnonneg t ht

private lemma nonneg_of_hasDerivAt_two_nonneg {g g' g'' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hd1 : ∀ t ∈ Icc 0 x, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc 0 x, HasDerivAt g' (g'' t) t)
    (hnn : ∀ t ∈ Ioo 0 x, 0 ≤ g'' t) :
    0 ≤ g x := by
  have hm1 : MonotoneOn g' (Icc 0 x) := monotoneOn_Icc_of_hasDerivAt_nonneg hd2 hnn
  have hg'_nn : ∀ t ∈ Ioo 0 x, 0 ≤ g' t := fun t ht ↦ by
    have hle := hm1 ⟨le_rfl, hx⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    rwa [hg'0] at hle
  have hm0 : MonotoneOn g (Icc 0 x) := monotoneOn_Icc_of_hasDerivAt_nonneg hd1 hg'_nn
  have hle := hm0 ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rwa [hg0] at hle

private lemma peano_interval_ibp {ψ φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt ψ (φ s) s) (hφ : ContinuousOn φ (Icc a b)) :
    (1 / (b - a)) * (∫ s in a..b, ψ s) =
      ψ a + (1 / (b - a)) * ∫ s in a..b, (b - s) * φ s := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hψ : ContinuousOn ψ (Icc a b) :=
    fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  let G : ℝ → ℝ := fun s ↦ -(b - s) * ψ s
  have hdG : ∀ s ∈ Icc a b, HasDerivAt G (ψ s - (b - s) * φ s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun x ↦ -(b - x)) 1 s :=
      (((hasDerivAt_const s b).fun_sub (hasDerivAt_id' s)).fun_neg).congr_deriv (by ring)
    exact (hlin.fun_mul (hd s hs)).congr_deriv (by ring)
  have hc1 : ContinuousOn ψ (Icc a b) := hψ
  have hc2 : ContinuousOn (fun s ↦ (b - s) * φ s) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).mul hφ
  have hint := integral_eq_sub_of_hasDerivAt_Icc hab.le hdG (hc1.sub hc2)
  have hGb : G b - G a = (b - a) * ψ a := by simp [G]; ring
  rw [hGb, intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hab.le)
    (hc2.intervalIntegrable_of_Icc hab.le)] at hint
  have h_int_eq : (∫ s in a..b, ψ s) = (b - a) * ψ a + ∫ s in a..b, (b - s) * φ s := by
    linarith
  rw [h_int_eq]
  field_simp [hne]

private lemma integral_linear_left_eq {a b : ℝ} (hab : a < b) :
    (∫ s in a..b, (s - a) / (b - a)) = (b - a) / 2 := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let F : ℝ → ℝ := fun s ↦ (s - a) ^ 2 / (2 * (b - a))
  have hd : ∀ s ∈ Icc a b, HasDerivAt F ((s - a) / (b - a)) s := fun s _ ↦ by
    have hs : HasDerivAt (fun x ↦ x - a) 1 s :=
      ((hasDerivAt_id' s).fun_sub (hasDerivAt_const s a)).congr_deriv (by ring)
    exact ((hs.pow 2).div_const (2 * (b - a))).congr_deriv (by norm_num; field_simp [hne])
  have hc : ContinuousOn (fun s ↦ (s - a) / (b - a)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).div_const _
  rw [integral_eq_sub_of_hasDerivAt_Icc hab.le hd hc]
  simp only [F]
  field_simp [hne]; ring

private lemma integral_bubble_eq_cube_div_six {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, (s - a) * (b - s)) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun s ↦ -(s - a) ^ 3 / 3 + (b - a) * (s - a) ^ 2 / 2
  have hd : ∀ s ∈ Icc a b, HasDerivAt F ((s - a) * (b - s)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun x ↦ x - a) 1 s :=
      ((hasDerivAt_id' s).fun_sub (hasDerivAt_const s a)).congr_deriv (by ring)
    exact (((hsub.pow 3).fun_neg.div_const 3).fun_add
      (((hsub.pow 2).const_mul (b - a)).div_const 2)).congr_deriv (by ring)
  have hc : ContinuousOn (fun s ↦ (s - a) * (b - s)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
  rw [integral_eq_sub_of_hasDerivAt_Icc hab hd hc]
  simp only [F]; ring

private lemma ratio_nonneg_all (M : TemporalMesh N T) (k : ℕ) : 0 ≤ M.ratio k := by
  by_cases hk : k ≤ 1
  · rw [M.ratio_def]; simp [hk]
  · exact (M.ratio_pos (by omega)).le

private lemma peano_functional_diff_nonneg (M : TemporalMesh N T) {k : ℕ} (hk1 : 1 ≤ k)
    (hrat_k : 2 ≤ k → 1 ≤ M.ratio k) (hrat_k1 : 1 ≤ M.ratio (k + 1))
    {ψ φ : ℝ → ℝ} (hd : ∀ s ∈ Icc (M.t 0) (M.t (k + 1)), HasDerivAt ψ (φ s) s)
    (hφ_cont : ContinuousOn φ (Icc (M.t 0) (M.t (k + 1))))
    (hφ_nn : ∀ s ∈ Icc (M.t 0) (M.t (k + 1)), 0 ≤ φ s)
    (hφ_mono : MonotoneOn φ (Icc (M.t 0) (M.t (k + 1)))) :
    let L_val : ℕ → ℝ := fun m ↦
      if m = 1 then
        (1 / M.step 1) * (∫ s in (M.t 0)..(M.t 1), ψ s) -
          (1 / (M.step 1 ^ 2 * (1 + M.ratio 2))) *
            ∫ s in (M.t 0)..(M.t 1), (s - M.t 0) * (M.t 1 - s) * φ s
      else
        (1 / M.step m) * (∫ s in (M.t (m - 1))..(M.t m), ψ s) +
          (1 / (M.step (m - 1) ^ 2 * M.ratio m * (1 + M.ratio m))) *
            (∫ s in (M.t (m - 2))..(M.t (m - 1)), (s - M.t (m - 2)) * (M.t (m - 1) - s) * φ s) -
          (1 / (M.step m ^ 2 * (1 + M.ratio (m + 1)))) *
            ∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ s
    0 ≤ L_val (k + 1) - L_val k := by
  intro L_val
  set a := M.t (k - 1)
  set b := M.t k
  set c := M.t (k + 1)
  have ha0 : M.t 0 ≤ a := M.strictMono_t.monotone (Nat.zero_le _)
  have hab : a < b := M.strictMono_t (by omega)
  have hbc : b < c := M.strictMono_t (by omega)
  have hstep_k : b - a = M.step k := (M.step_of_one_le hk1).symm
  have hstep_k1 : c - b = M.step (k + 1) := (M.step_of_one_le (by omega)).symm
  have hibp_k := peano_interval_ibp hab (fun s hs ↦ hd s ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩)
    (hφ_cont.mono (fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩))
  have hibp_k1 := peano_interval_ibp hbc (fun s hs ↦ hd s ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩)
    (hφ_cont.mono (fun s hs ↦ ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩))
  have hψ_diff : ψ b - ψ a = ∫ s in a..b, φ s :=
    (integral_eq_sub_of_hasDerivAt_Icc hab.le
      (fun s hs ↦ hd s ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩)
      (hφ_cont.mono (fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩))).symm
  have havg_diff : (1 / M.step (k + 1)) * (∫ s in b..c, ψ s) -
      (1 / M.step k) * (∫ s in a..b, ψ s) =
      (∫ s in a..b, ((s - a) / (b - a)) * φ s) +
        ∫ s in b..c, ((c - s) / (c - b)) * φ s := by
    rw [← hstep_k, ← hstep_k1, hibp_k, hibp_k1]
    have hsub1 : ψ b + (1 / (c - b)) * (∫ s in b..c, (c - s) * φ s) -
        (ψ a + (1 / (b - a)) * ∫ s in a..b, (b - s) * φ s) =
        (ψ b - ψ a) - (1 / (b - a)) * (∫ s in a..b, (b - s) * φ s) +
          (1 / (c - b)) * ∫ s in b..c, (c - s) * φ s := by ring
    rw [hsub1, hψ_diff]
    have hc_φ_ab : ContinuousOn φ (Icc a b) :=
      hφ_cont.mono (fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩)
    have hc_lin_b : ContinuousOn (fun s ↦ ((b - s) / (b - a)) * φ s) (Icc a b) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).mul hc_φ_ab
    have hm1 : (1 / (b - a)) * (∫ s in a..b, (b - s) * φ s) =
        ∫ s in a..b, ((b - s) / (b - a)) * φ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hm2 : (1 / (c - b)) * (∫ s in b..c, (c - s) * φ s) =
        ∫ s in b..c, ((c - s) / (c - b)) * φ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hdiff_ab : (∫ s in a..b, φ s) - (∫ s in a..b, ((b - s) / (b - a)) * φ s) =
        ∫ s in a..b, ((s - a) / (b - a)) * φ s := by
      rw [← intervalIntegral.integral_sub (hc_φ_ab.intervalIntegrable_of_Icc hab.le)
        (hc_lin_b.intervalIntegrable_of_Icc hab.le)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hne]; ring
    rw [hm1, hm2, hdiff_ab]
  set K1 : ℝ → ℝ := fun s ↦ (s - a) / (b - a) +
    ((1 / (M.step k ^ 2 * M.ratio (k + 1) * (1 + M.ratio (k + 1)))) +
      (1 / (M.step k ^ 2 * (1 + M.ratio (k + 1))))) * ((s - a) * (b - s))
  set K2 : ℝ → ℝ := fun s ↦ (c - s) / (c - b) -
    (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) * ((s - b) * (c - s))
  have hK1_nn : ∀ s ∈ Icc a b, 0 ≤ K1 s := fun s hs ↦ by
    dsimp only [K1]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hsk : 0 < M.step k := M.step_pos hk1
    have hr1 : 0 < M.ratio (k + 1) := M.ratio_pos (by omega)
    have h1r1 : 0 < 1 + M.ratio (k + 1) := M.one_add_ratio_pos (k + 1)
    have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
    positivity
  have hK2_nn : ∀ s ∈ Icc b c, 0 ≤ K2 s := fun s hs ↦ by
    have hcb : 0 < c - b := sub_pos.mpr hbc
    have h1r2 : 1 ≤ 1 + M.ratio (k + 2) := by
      have := ratio_nonneg_all M (k + 2); linarith
    have hcs : 0 ≤ c - s := sub_nonneg.mpr hs.2
    have hsb_le : s - b ≤ c - b := by linarith [hs.2]
    have hfac : K2 s = ((c - s) / (c - b)) *
        (1 - (s - b) / ((c - b) * (1 + M.ratio (k + 2)))) := by
      dsimp only [K2]; rw [← hstep_k1]
      field_simp [hcb.ne', (M.one_add_ratio_pos (k + 2)).ne']
    rw [hfac]
    refine mul_nonneg (div_nonneg hcs hcb.le) (sub_nonneg.mpr ?_)
    rw [div_le_one (mul_pos hcb (M.one_add_ratio_pos (k + 2)))]
    nlinarith [hs.1]
  have hK1_int : (b - a) / 2 ≤ ∫ s in a..b, K1 s := by
    have hc_lin : ContinuousOn (fun s ↦ (s - a) / (b - a)) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).div_const _
    have hc_K1 : ContinuousOn K1 (Icc a b) :=
      hc_lin.add (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)))
    rw [← integral_linear_left_eq hab]
    refine intervalIntegral.integral_mono_on hab.le (hc_lin.intervalIntegrable_of_Icc hab.le)
      (hc_K1.intervalIntegrable_of_Icc hab.le) fun s hs ↦ ?_
    dsimp only [K1]
    have hsk : 0 < M.step k := M.step_pos hk1
    have hr1 : 0 < M.ratio (k + 1) := M.ratio_pos (by omega)
    have h1r1 : 0 < 1 + M.ratio (k + 1) := M.one_add_ratio_pos (k + 1)
    have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
    have hadd : 0 ≤ ((1 / (M.step k ^ 2 * M.ratio (k + 1) * (1 + M.ratio (k + 1)))) +
        (1 / (M.step k ^ 2 * (1 + M.ratio (k + 1))))) * ((s - a) * (b - s)) := by positivity
    linarith
  have hK2_int : (c - b) / 3 ≤ ∫ s in b..c, K2 s := by
    have hc1 : ContinuousOn (fun s ↦ (c - s) / (c - b)) (Icc b c) :=
      (continuousOn_const.sub continuousOn_id).div_const _
    have hc2 : ContinuousOn
        (fun s ↦ (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) * ((s - b) * (c - s)))
        (Icc b c) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id))
    have hint_sub : (∫ s in b..c, K2 s) =
        (∫ s in b..c, (c - s) / (c - b)) -
          (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) *
            ∫ s in b..c, (s - b) * (c - s) := by
      dsimp only [K2]
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hbc.le)
        (hc2.intervalIntegrable_of_Icc hbc.le), intervalIntegral.integral_const_mul]
    have hlin_c : (∫ s in b..c, (c - s) / (c - b)) = (c - b) / 2 := by
      have hne : c - b ≠ 0 := (sub_pos.mpr hbc).ne'
      let F : ℝ → ℝ := fun s ↦ -(c - s) ^ 2 / (2 * (c - b))
      have hdF : ∀ s ∈ Icc b c, HasDerivAt F ((c - s) / (c - b)) s := fun s _ ↦ by
        have hs : HasDerivAt (fun x ↦ c - x) (-1) s :=
          ((hasDerivAt_const s c).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
        exact ((hs.pow 2).fun_neg.div_const (2 * (c - b))).congr_deriv
          (by norm_num; field_simp [hne])
      rw [integral_eq_sub_of_hasDerivAt_Icc hbc.le hdF hc1]
      simp only [F]; field_simp [hne]; ring
    rw [hint_sub, hlin_c, integral_bubble_eq_cube_div_six hbc.le, hstep_k1]
    have hsk1 : 0 < M.step (k + 1) := M.step_pos (by omega)
    have h1r2 : 1 ≤ 1 + M.ratio (k + 2) := by
      have := ratio_nonneg_all M (k + 2); linarith
    have hbub_le : (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) * (M.step (k + 1) ^ 3 / 6) ≤
        M.step (k + 1) / 6 := by
      have heq : (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) * (M.step (k + 1) ^ 3 / 6) =
          (M.step (k + 1) / 6) / (1 + M.ratio (k + 2)) := by
        field_simp [hsk1.ne', (M.one_add_ratio_pos (k + 2)).ne']
      rw [heq]
      exact div_le_self (by positivity) h1r2
    linarith
  have hright_bound : φ a * ((b - a) / 2 + (c - b) / 3) ≤
      (∫ s in a..b, K1 s * φ s) + ∫ s in b..c, K2 s * φ s := by
    have hc_K1 : ContinuousOn K1 (Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).div_const _).add (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)))
    have hc_K2 : ContinuousOn K2 (Icc b c) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).sub (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)))
    have hc_φ_ab : ContinuousOn φ (Icc a b) :=
      hφ_cont.mono (fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩)
    have hc_φ_bc : ContinuousOn φ (Icc b c) :=
      hφ_cont.mono (fun s hs ↦ ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩)
    have h1 : φ a * (∫ s in a..b, K1 s) ≤ ∫ s in a..b, K1 s * φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        ((hc_K1.const_mul _).intervalIntegrable_of_Icc hab.le)
        ((hc_K1.mul hc_φ_ab).intervalIntegrable_of_Icc hab.le) fun s hs ↦ ?_
      rw [mul_comm (φ a)]
      exact mul_le_mul_of_nonneg_left
        (hφ_mono ⟨ha0, hab.le.trans hbc.le⟩ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩ hs.1)
        (hK1_nn s hs)
    have h2 : φ a * (∫ s in b..c, K2 s) ≤ ∫ s in b..c, K2 s * φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hbc.le
        ((hc_K2.const_mul _).intervalIntegrable_of_Icc hbc.le)
        ((hc_K2.mul hc_φ_bc).intervalIntegrable_of_Icc hbc.le) fun s hs ↦ ?_
      rw [mul_comm (φ a)]
      exact mul_le_mul_of_nonneg_left
        (hφ_mono ⟨ha0, hab.le.trans hbc.le⟩ ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩
          (hab.le.trans hs.1))
        (hK2_nn s hs)
    have hφa_nn : 0 ≤ φ a := hφ_nn a ⟨ha0, hab.le.trans hbc.le⟩
    nlinarith [mul_le_mul_of_nonneg_left hK1_int hφa_nn,
      mul_le_mul_of_nonneg_left hK2_int hφa_nn]
  have hcomb_right : (∫ s in a..b, K1 s * φ s) + (∫ s in b..c, K2 s * φ s) =
      (1 / M.step (k + 1)) * (∫ s in b..c, ψ s) - (1 / M.step k) * (∫ s in a..b, ψ s) +
        (1 / (M.step k ^ 2 * M.ratio (k + 1) * (1 + M.ratio (k + 1)))) *
          (∫ s in a..b, (s - a) * (b - s) * φ s) +
        (1 / (M.step k ^ 2 * (1 + M.ratio (k + 1)))) *
          (∫ s in a..b, (s - a) * (b - s) * φ s) -
        (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) *
          ∫ s in b..c, (s - b) * (c - s) * φ s := by
    have hc_φ_ab : ContinuousOn φ (Icc a b) :=
      hφ_cont.mono (fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbc.le⟩)
    have hc_φ_bc : ContinuousOn φ (Icc b c) :=
      hφ_cont.mono (fun s hs ↦ ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩)
    have hc_lin_ab : ContinuousOn (fun s ↦ ((s - a) / (b - a)) * φ s) (Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).div_const _).mul hc_φ_ab
    have hc_bub_ab : ContinuousOn (fun s ↦ (s - a) * (b - s) * φ s) (Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
        hc_φ_ab
    have hc_lin_bc : ContinuousOn (fun s ↦ ((c - s) / (c - b)) * φ s) (Icc b c) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).mul hc_φ_bc
    have hc_bub_bc : ContinuousOn (fun s ↦ (s - b) * (c - s) * φ s) (Icc b c) :=
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
        hc_φ_bc
    set α_ab := (1 / (M.step k ^ 2 * M.ratio (k + 1) * (1 + M.ratio (k + 1)))) +
      (1 / (M.step k ^ 2 * (1 + M.ratio (k + 1))))
    set α_bc := 1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))
    have hi_ab : (∫ s in a..b, K1 s * φ s) =
        (∫ s in a..b, ((s - a) / (b - a)) * φ s) +
          α_ab * ∫ s in a..b, (s - a) * (b - s) * φ s := by
      trans ∫ s in a..b, (((s - a) / (b - a)) * φ s + α_ab * ((s - a) * (b - s) * φ s))
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [K1, α_ab]; ring
      · rw [intervalIntegral.integral_add (hc_lin_ab.intervalIntegrable_of_Icc hab.le)
          ((hc_bub_ab.const_mul _).intervalIntegrable_of_Icc hab.le),
          intervalIntegral.integral_const_mul]
    have hi_bc : (∫ s in b..c, K2 s * φ s) =
        (∫ s in b..c, ((c - s) / (c - b)) * φ s) -
          α_bc * ∫ s in b..c, (s - b) * (c - s) * φ s := by
      trans ∫ s in b..c, (((c - s) / (c - b)) * φ s - α_bc * ((s - b) * (c - s) * φ s))
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [K2, α_bc]; ring
      · rw [intervalIntegral.integral_sub (hc_lin_bc.intervalIntegrable_of_Icc hbc.le)
          ((hc_bub_bc.const_mul _).intervalIntegrable_of_Icc hbc.le),
          intervalIntegral.integral_const_mul]
    rw [hi_ab, hi_bc]
    dsimp only [α_ab, α_bc]
    linarith [havg_diff]
  rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
  · subst hk_eq1
    dsimp only [L_val, a, b, c] at hcomb_right hright_bound ⊢
    simp only [Nat.reduceAdd, ↓reduceIte, show ¬(2 : ℕ) = 1 by decide]
      at hcomb_right hright_bound ⊢
    have hφ0_nn : 0 ≤ φ (M.t 0) := hφ_nn (M.t 0) ⟨le_rfl, (hab.trans hbc).le⟩
    have hpos_len : 0 ≤ (M.t 1 - M.t 0) / 2 + (M.t 2 - M.t 1) / 3 := by
      linarith [hab, hbc]
    have h0 : 0 ≤ φ (M.t 0) * ((M.t 1 - M.t 0) / 2 + (M.t 2 - M.t 1) / 3) :=
      mul_nonneg hφ0_nn hpos_len
    linarith [h0, hright_bound, hcomb_right]
  · have hk2 : 2 ≤ k := by omega
    have hk_ne1 : k ≠ 1 := by omega
    have hk1_ne1 : k + 1 ≠ 1 := by omega
    set d := M.t (k - 2)
    have hda : d < a := M.strictMono_t (by omega)
    have hd0 : M.t 0 ≤ d := M.strictMono_t.monotone (Nat.zero_le _)
    have hstep_km1 : a - d = M.step (k - 1) := (M.step_of_one_le (by omega)).symm
    have hleft_upper : (1 / (M.step (k - 1) ^ 2 * M.ratio k * (1 + M.ratio k))) *
        (∫ s in d..a, (s - d) * (a - s) * φ s) ≤ φ a * (M.step k / 12) := by
      have hc_φ_da : ContinuousOn φ (Icc d a) :=
        hφ_cont.mono (fun s hs ↦ ⟨hd0.trans hs.1, hs.2.trans (hab.trans hbc).le⟩)
      have hc_bub_da : ContinuousOn (fun s ↦ (s - d) * (a - s)) (Icc d a) :=
        (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
      have hint_le : (∫ s in d..a, (s - d) * (a - s) * φ s) ≤
          φ a * ∫ s in d..a, (s - d) * (a - s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hda.le
          ((hc_bub_da.mul hc_φ_da).intervalIntegrable_of_Icc hda.le)
          ((hc_bub_da.const_mul _).intervalIntegrable_of_Icc hda.le) fun s hs ↦ ?_
        rw [mul_comm (φ a)]
        exact mul_le_mul_of_nonneg_left
          (hφ_mono ⟨hd0.trans hs.1, hs.2.trans (hab.trans hbc).le⟩ ⟨ha0, (hab.trans hbc).le⟩ hs.2)
          (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
      rw [integral_bubble_eq_cube_div_six hda.le, hstep_km1] at hint_le
      have hskm1 : 0 < M.step (k - 1) := M.step_pos (by omega)
      have hrk1 : 1 ≤ M.ratio k := hrat_k hk2
      have h1rk : 2 ≤ 1 + M.ratio k := by linarith
      have hcoef_nn : 0 ≤ 1 / (M.step (k - 1) ^ 2 * M.ratio k * (1 + M.ratio k)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hint_le hcoef_nn
      have hstep_rel : M.step (k - 1) / M.ratio k = M.step k / M.ratio k ^ 2 := by
        rw [M.ratio_of_two_le hk2]
        field_simp [hskm1.ne', (M.step_pos hk1).ne']
      have heq : (1 / (M.step (k - 1) ^ 2 * M.ratio k * (1 + M.ratio k))) *
          (φ a * (M.step (k - 1) ^ 3 / 6)) =
          φ a * ((M.step (k - 1) / M.ratio k) / (6 * (1 + M.ratio k))) := by
        field_simp [hskm1.ne', (M.ratio_pos hk2).ne', (M.one_add_ratio_pos k).ne']
      rw [heq, hstep_rel] at hm
      refine hm.trans ?_
      have hφa_nn : 0 ≤ φ a := hφ_nn a ⟨ha0, (hab.trans hbc).le⟩
      refine mul_le_mul_of_nonneg_left ?_ hφa_nn
      have hr2_ge1 : 1 ≤ M.ratio k ^ 2 := by nlinarith
      have hsk_pos : 0 < M.step k := M.step_pos hk1
      have h1 : M.step k / M.ratio k ^ 2 ≤ M.step k := div_le_self hsk_pos.le hr2_ge1
      calc
        (M.step k / M.ratio k ^ 2) / (6 * (1 + M.ratio k))
            ≤ M.step k / (6 * (1 + M.ratio k)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ M.step k / 12 :=
            div_le_div_of_nonneg_left hsk_pos.le (by positivity) (by linarith)
    dsimp only [L_val]
    simp only [hk1_ne1, hk_ne1, ↓reduceIte, Nat.add_sub_cancel]
    have hidx1 : k + 1 - 2 = k - 1 := by omega
    rw [hidx1]
    change (1 / M.step (k + 1)) * (∫ s in b..c, ψ s) +
        (1 / (M.step k ^ 2 * M.ratio (k + 1) * (1 + M.ratio (k + 1)))) *
          (∫ s in a..b, (s - a) * (b - s) * φ s) -
        (1 / (M.step (k + 1) ^ 2 * (1 + M.ratio (k + 2)))) *
          (∫ s in b..c, (s - b) * (c - s) * φ s) -
        ((1 / M.step k) * (∫ s in a..b, ψ s) +
          (1 / (M.step (k - 1) ^ 2 * M.ratio k * (1 + M.ratio k))) *
            (∫ s in d..a, (s - d) * (a - s) * φ s) -
          (1 / (M.step k ^ 2 * (1 + M.ratio (k + 1)))) *
            (∫ s in a..b, (s - a) * (b - s) * φ s)) ≥ 0
    have hφa_nn : 0 ≤ φ a := hφ_nn a ⟨ha0, (hab.trans hbc).le⟩
    have hgap : φ a * (M.step k / 12) ≤ φ a * ((b - a) / 2 + (c - b) / 3) := by
      rw [hstep_k, hstep_k1]
      refine mul_le_mul_of_nonneg_left ?_ hφa_nn
      have hsk : 0 < M.step k := M.step_pos hk1
      have hsk1 : 0 < M.step (k + 1) := M.step_pos (by omega)
      linarith
    linarith [hleft_upper, hgap, hright_bound, hcomb_right]

private lemma kernelCTilde_eq_peano_eval (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hn2 : 2 ≤ n) :
    let ψ : ℝ → ℝ := fun s ↦ (M.t n - s) ^ (-α)
    let φ : ℝ → ℝ := fun s ↦ α * (M.t n - s) ^ (-α - 1)
    Real.Gamma (1 - α) * kernelCTilde M α n (n - j) =
      if j = 1 then
        (1 / M.step 1) * (∫ s in (M.t 0)..(M.t 1), ψ s) -
          (1 / (M.step 1 ^ 2 * (1 + M.ratio 2))) *
            ∫ s in (M.t 0)..(M.t 1), (s - M.t 0) * (M.t 1 - s) * φ s
      else
        (1 / M.step j) * (∫ s in (M.t (j - 1))..(M.t j), ψ s) +
          (1 / (M.step (j - 1) ^ 2 * M.ratio j * (1 + M.ratio j))) *
            (∫ s in (M.t (j - 2))..(M.t (j - 1)), (s - M.t (j - 2)) * (M.t (j - 1) - s) * φ s) -
          (1 / (M.step j ^ 2 * (1 + M.ratio (j + 1)))) *
            ∫ s in (M.t (j - 1))..(M.t j), (s - M.t (j - 1)) * (M.t j - s) * φ s := by
  intro ψ φ
  have hgam : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlt_n : n - j < n := by omega
  have hsub : n - (n - j) = j := by omega
  have hn1_ne : n ≠ 1 := by omega
  have hjn_ne : j ≠ n := by omega
  have hc_j : Real.Gamma (1 - α) * kernelC M α n (n - j) =
      (1 / M.step j) * ∫ s in (M.t (j - 1))..(M.t j), ψ s := by
    rw [kernelC_eq_integral M hα1 hj1 hjn]
    dsimp only [ψ]
    set I := ∫ s in (M.t (j - 1))..(M.t j), (M.t n - s) ^ (-α)
    field_simp [hgam, (M.step_ne_zero hj1)]
  have hd_any : ∀ m, 1 ≤ m → m ≤ n - 1 →
      Real.Gamma (1 - α) * kernelD M α n (n - m) =
        (1 / M.step m ^ 2) * ∫ s in (M.t (m - 1))..(M.t m),
          (s - M.t (m - 1)) * (M.t m - s) * φ s := fun m hm1 hmn ↦ by
    rw [kernelD_eq_bubble_integral M hα1 hm1 hmn]
    have hmul : α * (∫ s in (M.t (m - 1))..(M.t m),
          (s - M.t (m - 1)) * (M.t m - s) * (M.t n - s) ^ (-α - 1)) =
        ∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [φ]; ring
    set J := ∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ s
    have hJ : (∫ s in (M.t (m - 1))..(M.t m),
        (s - M.t (m - 1)) * (M.t m - s) * (M.t n - s) ^ (-α - 1)) * α = J := by
      rw [mul_comm, hmul]
    calc
      Real.Gamma (1 - α) * ((α / (M.step m ^ 2 * Real.Gamma (1 - α))) *
          ∫ s in (M.t (m - 1))..(M.t m),
            (s - M.t (m - 1)) * (M.t m - s) * (M.t n - s) ^ (-α - 1))
          = (Real.Gamma (1 - α) / (M.step m ^ 2 * Real.Gamma (1 - α))) *
              ((∫ s in (M.t (m - 1))..(M.t m),
                (s - M.t (m - 1)) * (M.t m - s) * (M.t n - s) ^ (-α - 1)) * α) := by ring
      _ = (1 / M.step m ^ 2) * J := by
          rw [hJ]; field_simp [hgam, (M.step_ne_zero hm1)]
  rw [kernelCTilde_def]
  simp only [hlt_n, ↓reduceIte, hsub, hn1_ne, hjn_ne]
  split_ifs with hj_eq1
  · subst hj_eq1
    have hd1 := hd_any 1 le_rfl hjn
    set I1 := ∫ s in (M.t 0)..(M.t 1), ψ s
    set J1 := ∫ s in (M.t 0)..(M.t 1), (s - M.t 0) * (M.t 1 - s) * φ s
    calc
      Real.Gamma (1 - α) * (kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2))
          = Real.Gamma (1 - α) * kernelC M α n (n - 1) -
              (Real.Gamma (1 - α) * kernelD M α n (n - 1)) / (1 + M.ratio 2) := by ring
      _ = (1 / M.step 1) * I1 - ((1 / M.step 1 ^ 2) * J1) / (1 + M.ratio 2) := by rw [hc_j, hd1]
      _ = (1 / M.step 1) * I1 - (1 / (M.step 1 ^ 2 * (1 + M.ratio 2))) * J1 := by
          field_simp [(M.step_ne_zero le_rfl), (M.one_add_ratio_pos 2).ne']
  · have hj2 : 2 ≤ j := by omega
    have hidx : n - j + 1 = n - (j - 1) := by omega
    have hidx2 : j - 1 - 1 = j - 2 := by omega
    rw [hidx]
    have hdj := hd_any j hj1 hjn
    have hdjm1 := hd_any (j - 1) (by omega) (by omega)
    rw [hidx2] at hdjm1
    set Ij := ∫ s in (M.t (j - 1))..(M.t j), ψ s
    set Jj := ∫ s in (M.t (j - 1))..(M.t j), (s - M.t (j - 1)) * (M.t j - s) * φ s
    set Jjm1 := ∫ s in (M.t (j - 2))..(M.t (j - 1)), (s - M.t (j - 2)) * (M.t (j - 1) - s) * φ s
    calc
      Real.Gamma (1 - α) * (kernelC M α n (n - j) +
          kernelD M α n (n - (j - 1)) / (M.ratio j * (1 + M.ratio j)) -
          kernelD M α n (n - j) / (1 + M.ratio (j + 1)))
          = Real.Gamma (1 - α) * kernelC M α n (n - j) +
              (Real.Gamma (1 - α) * kernelD M α n (n - (j - 1))) /
                (M.ratio j * (1 + M.ratio j)) -
              (Real.Gamma (1 - α) * kernelD M α n (n - j)) / (1 + M.ratio (j + 1)) := by ring
      _ = (1 / M.step j) * Ij +
            ((1 / M.step (j - 1) ^ 2) * Jjm1) / (M.ratio j * (1 + M.ratio j)) -
            ((1 / M.step j ^ 2) * Jj) / (1 + M.ratio (j + 1)) := by rw [hc_j, hdjm1, hdj]
      _ = (1 / M.step j) * Ij +
            (1 / (M.step (j - 1) ^ 2 * M.ratio j * (1 + M.ratio j))) * Jjm1 -
            (1 / (M.step j ^ 2 * (1 + M.ratio (j + 1)))) * Jj := by
          field_simp [(M.step_ne_zero hj1), (M.step_ne_zero (show 1 ≤ j - 1 by omega)),
            (M.ratio_pos hj2).ne', (M.one_add_ratio_pos j).ne', (M.one_add_ratio_pos (j + 1)).ne']

private lemma auxKernelJ_mono_interior (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n (n - k) ≤ auxKernelJ M α n (n - k - 1) := by
  have hm1 : 0 < n - k := by omega
  have hm2 : 0 < n - k - 1 := by omega
  have hsub1 : n - k - 1 = n - (k + 1) := by omega
  rw [auxKernelJ_of_pos M α n hm1, auxKernelJ_of_pos M α n hm2, hsub1]
  have hgam_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  suffices h : 0 ≤ Real.Gamma (1 - α) * kernelCTilde M α n (n - (k + 1)) -
      Real.Gamma (1 - α) * kernelCTilde M α n (n - k) by
    have hmul : 0 ≤ Real.Gamma (1 - α) *
        (kernelCTilde M α n (n - (k + 1)) - kernelCTilde M α n (n - k)) := by linarith
    have hnn := nonneg_of_mul_nonneg_right hmul hgam_pos
    linarith
  rw [kernelCTilde_eq_peano_eval M hα1 (j := k + 1) (by omega) (by omega) (by omega),
    kernelCTilde_eq_peano_eval M hα1 (j := k) hk1 (by omega) (by omega)]
  have hb_lt : M.t (k + 1) < M.t n := M.strictMono_t (by omega)
  refine peano_functional_diff_nonneg M hk1 (fun h2 ↦ hrat k h2 (by omega))
    (hrat (k + 1) (by omega) (by omega))
    (ψ := fun s ↦ (M.t n - s) ^ (-α)) (φ := fun s ↦ α * (M.t n - s) ^ (-α - 1))
    (fun s hs ↦ ?_) ?_ (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_)
  · exact (hasDerivAt_sub_rpow (p := -α) (hs.2.trans_lt hb_lt)).congr_deriv (by ring)
  · exact continuousOn_const.mul (continuousOn_sub_rpow_Icc (-α - 1) hb_lt)
  · have hpos : 0 < M.t n - s := sub_pos.mpr (hs.2.trans_lt hb_lt)
    positivity
  · refine mul_le_mul_of_nonneg_left ?_ hα0.le
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs₂.2.trans_lt hb_lt)) (by linarith)
      (by linarith)

private lemma auxKernelJ_convex_interior (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3)
    (hrat : ∀ j, 2 ≤ j → j ≤ n - 1 → 1 ≤ M.ratio j) :
    auxKernelJ M α n (n - k - 1) - auxKernelJ M α n (n - k) ≤
      auxKernelJ M α (n - 1) (n - k - 2) - auxKernelJ M α (n - 1) (n - k - 1) := by
  have hm1 : 0 < n - k - 1 := by omega
  have hm2 : 0 < n - k := by omega
  have hm3 : 0 < n - k - 2 := by omega
  rw [auxKernelJ_of_pos M α n hm1, auxKernelJ_of_pos M α n hm2,
    auxKernelJ_of_pos M α (n - 1) hm3, auxKernelJ_of_pos M α (n - 1) hm1]
  have hs1 : n - k - 1 = n - (k + 1) := by omega
  have hs2 : n - k - 2 = (n - 1) - (k + 1) := by omega
  have hs3 : n - (k + 1) = (n - 1) - k := by omega
  rw [hs1, hs2]
  conv_rhs => arg 2; rw [hs3]
  have hgam_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  suffices h : 0 ≤ (Real.Gamma (1 - α) * kernelCTilde M α (n - 1) ((n - 1) - (k + 1)) -
        Real.Gamma (1 - α) * kernelCTilde M α (n - 1) ((n - 1) - k)) -
      (Real.Gamma (1 - α) * kernelCTilde M α n (n - (k + 1)) -
        Real.Gamma (1 - α) * kernelCTilde M α n (n - k)) by
    have hmul : 0 ≤ Real.Gamma (1 - α) *
        ((kernelCTilde M α (n - 1) ((n - 1) - (k + 1)) - kernelCTilde M α (n - 1) ((n - 1) - k)) -
          (kernelCTilde M α n (n - (k + 1)) - kernelCTilde M α n (n - k))) := by linarith
    have hnn := nonneg_of_mul_nonneg_right hmul hgam_pos
    linarith
  set ψ₁ : ℝ → ℝ := fun s ↦ (M.t (n - 1) - s) ^ (-α)
  set ψ₂ : ℝ → ℝ := fun s ↦ (M.t n - s) ^ (-α)
  set φ₁ : ℝ → ℝ := fun s ↦ α * (M.t (n - 1) - s) ^ (-α - 1)
  set φ₂ : ℝ → ℝ := fun s ↦ α * (M.t n - s) ^ (-α - 1)
  set ψ : ℝ → ℝ := fun s ↦ ψ₁ s - ψ₂ s
  set φ : ℝ → ℝ := fun s ↦ φ₁ s - φ₂ s
  have hb1 : M.t (k + 1) < M.t (n - 1) := M.strictMono_t (by omega)
  have hb2 : M.t (k + 1) < M.t n := M.strictMono_t (by omega)
  have htn_lt : M.t (n - 1) < M.t n := M.strictMono_t (by omega)
  have hd_ψ : ∀ s ∈ Icc (M.t 0) (M.t (k + 1)), HasDerivAt ψ (φ s) s := fun s hs ↦ by
    have d1 := (hasDerivAt_sub_rpow (p := -α) (hs.2.trans_lt hb1)).congr_deriv
      (show -(-α) * (M.t (n - 1) - s) ^ (-α - 1) = φ₁ s by dsimp [φ₁]; ring)
    have d2 := (hasDerivAt_sub_rpow (p := -α) (hs.2.trans_lt hb2)).congr_deriv
      (show -(-α) * (M.t n - s) ^ (-α - 1) = φ₂ s by dsimp [φ₂]; ring)
    exact d1.fun_sub d2
  have hc_φ : ContinuousOn φ (Icc (M.t 0) (M.t (k + 1))) :=
    (continuousOn_const.mul (continuousOn_sub_rpow_Icc (-α - 1) hb1)).sub
      (continuousOn_const.mul (continuousOn_sub_rpow_Icc (-α - 1) hb2))
  have hnn_φ : ∀ s ∈ Icc (M.t 0) (M.t (k + 1)), 0 ≤ φ s := fun s hs ↦ by
    dsimp only [φ, φ₁, φ₂]
    have hle : (M.t n - s) ^ (-α - 1) ≤ (M.t (n - 1) - s) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans_lt hb1)) (by linarith) (by linarith)
    nlinarith
  have hmono_φ : MonotoneOn φ (Icc (M.t 0) (M.t (k + 1))) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun s ↦ α * (α + 1) *
        ((M.t (n - 1) - s) ^ (-α - 2) - (M.t n - s) ^ (-α - 2)))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have d1 := (hasDerivAt_sub_rpow (p := -α - 1) (hs.2.trans_lt hb1)).const_mul α
      have d2 := (hasDerivAt_sub_rpow (p := -α - 1) (hs.2.trans_lt hb2)).const_mul α
      refine (d1.fun_sub d2).congr_deriv ?_
      rw [show -α - 1 - 1 = -α - 2 by ring]; ring
    · refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans hb1)) (by linarith)
        (by linarith)
  have hpeano := peano_functional_diff_nonneg M hk1 (fun h2 ↦ hrat k h2 (by omega))
    (hrat (k + 1) (by omega) (by omega)) hd_ψ hc_φ hnn_φ hmono_φ
  have hlin_eval : ∀ j, 1 ≤ j → j ≤ k + 1 →
      (Real.Gamma (1 - α) * kernelCTilde M α (n - 1) ((n - 1) - j)) -
        (Real.Gamma (1 - α) * kernelCTilde M α n (n - j)) =
      if j = 1 then
        (1 / M.step 1) * (∫ s in (M.t 0)..(M.t 1), ψ s) -
          (1 / (M.step 1 ^ 2 * (1 + M.ratio 2))) *
            ∫ s in (M.t 0)..(M.t 1), (s - M.t 0) * (M.t 1 - s) * φ s
      else
        (1 / M.step j) * (∫ s in (M.t (j - 1))..(M.t j), ψ s) +
          (1 / (M.step (j - 1) ^ 2 * M.ratio j * (1 + M.ratio j))) *
            (∫ s in (M.t (j - 2))..(M.t (j - 1)), (s - M.t (j - 2)) * (M.t (j - 1) - s) * φ s) -
          (1 / (M.step j ^ 2 * (1 + M.ratio (j + 1)))) *
            ∫ s in (M.t (j - 1))..(M.t j), (s - M.t (j - 1)) * (M.t j - s) * φ s := by
    intro j hj1 hjk
    rw [kernelCTilde_eq_peano_eval M hα1 (n := n - 1) hj1 (by omega) (by omega),
      kernelCTilde_eq_peano_eval M hα1 (n := n) hj1 (by omega) (by omega)]
    have sub_int_ψ : ∀ m, 1 ≤ m → m ≤ k + 1 →
        (∫ s in (M.t (m - 1))..(M.t m), ψ₁ s) - (∫ s in (M.t (m - 1))..(M.t m), ψ₂ s) =
          ∫ s in (M.t (m - 1))..(M.t m), ψ s := fun m hm1 hmk ↦ by
      have hab_m : M.t (m - 1) ≤ M.t m := M.strictMono_t.monotone (by omega)
      have hbm1 : M.t m < M.t (n - 1) := M.strictMono_t (by omega)
      have hbm2 : M.t m < M.t n := M.strictMono_t (by omega)
      exact (intervalIntegral.integral_sub
        ((continuousOn_sub_rpow_Icc (-α) hbm1).intervalIntegrable_of_Icc hab_m)
        ((continuousOn_sub_rpow_Icc (-α) hbm2).intervalIntegrable_of_Icc hab_m)).symm
    have sub_int_φ : ∀ m, 1 ≤ m → m ≤ k + 1 →
        (∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ₁ s) -
          (∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ₂ s) =
          ∫ s in (M.t (m - 1))..(M.t m), (s - M.t (m - 1)) * (M.t m - s) * φ s :=
      fun m hm1 hmk ↦ by
        have hab_m : M.t (m - 1) ≤ M.t m := M.strictMono_t.monotone (by omega)
        have hbm1 : M.t m < M.t (n - 1) := M.strictMono_t (by omega)
        have hbm2 : M.t m < M.t n := M.strictMono_t (by omega)
        have hc_b : ContinuousOn (fun s ↦ (s - M.t (m - 1)) * (M.t m - s))
            (Icc (M.t (m - 1)) (M.t m)) :=
          (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
        have h1 : ContinuousOn (fun s ↦ (s - M.t (m - 1)) * (M.t m - s) * φ₁ s)
            (Icc (M.t (m - 1)) (M.t m)) :=
          hc_b.mul (continuousOn_const.mul (continuousOn_sub_rpow_Icc (-α - 1) hbm1))
        have h2 : ContinuousOn (fun s ↦ (s - M.t (m - 1)) * (M.t m - s) * φ₂ s)
            (Icc (M.t (m - 1)) (M.t m)) :=
          hc_b.mul (continuousOn_const.mul (continuousOn_sub_rpow_Icc (-α - 1) hbm2))
        rw [← intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc hab_m)
          (h2.intervalIntegrable_of_Icc hab_m)]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [φ]; ring
    split_ifs with hj_eq1
    · subst hj_eq1
      have hp := sub_int_ψ 1 le_rfl hjk
      have hq := sub_int_φ 1 le_rfl hjk
      simp only [Nat.sub_self] at hp hq ⊢
      dsimp only [ψ₁, ψ₂, φ₁, φ₂] at hp hq ⊢
      rw [← hp, ← hq]; ring
    · have hj2 : 2 ≤ j := by omega
      have hp := sub_int_ψ j hj1 hjk
      have hq := sub_int_φ j hj1 hjk
      have hq_prev := sub_int_φ (j - 1) (by omega) (by omega)
      have hidx : j - 1 - 1 = j - 2 := by omega
      rw [hidx] at hq_prev
      dsimp only [ψ₁, ψ₂, φ₁, φ₂] at hp hq hq_prev ⊢
      rw [← hp, ← hq, ← hq_prev]; ring
  have hev_k1 := hlin_eval (k + 1) (by omega) le_rfl
  have hev_k := hlin_eval k hk1 (by omega)
  linarith [hpeano, hev_k1, hev_k]

end InteriorPeano

/-! ### 2. Boundary Analysis and Full Monotonicity, Dominance, and Convexity of $J_{n-k}^{(n)}$ -/

section BoundaryAndMain

variable {N : ℕ} {T : ℝ}

private lemma hasDerivAt_add_rpow {c p t : ℝ} (ht : 0 < c + t) :
    HasDerivAt (fun s ↦ (c + s) ^ p) (p * (c + t) ^ (p - 1)) t :=
  (((hasDerivAt_const t c).fun_add (hasDerivAt_id' t)).rpow_const (Or.inl ht.ne')).congr_deriv
    (by ring)

private lemma one_add_rpow_one_sub_upper {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx0 : 0 < x) :
    ((1 + x) ^ (1 - α) - 1) / x ≤
      (1 - α) - (α * (1 - α) / 2) * x * (1 + x) ^ (-1 - α) := by
  let c := (1 + x) ^ (-1 - α)
  let g : ℝ → ℝ := fun t ↦ 1 + (1 - α) * t - (α * (1 - α) / 2) * c * t ^ 2 - (1 + t) ^ (1 - α)
  let g' : ℝ → ℝ := fun t ↦ (1 - α) - α * (1 - α) * c * t - (1 - α) * (1 + t) ^ (-α)
  let g'' : ℝ → ℝ := fun t ↦ α * (1 - α) * ((1 + t) ^ (-1 - α) - c)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hd1 : ∀ t ∈ Icc 0 x, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hp := hasDerivAt_add_rpow (c := 1) (p := 1 - α) h1t
    rw [show 1 - α - 1 = -α by ring] at hp
    have hlin : HasDerivAt (fun s ↦ 1 + (1 - α) * s - (α * (1 - α) / 2) * c * s ^ 2)
        ((1 - α) - α * (1 - α) * c * t) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (1 - α))).fun_sub
        ((hasDerivAt_pow 2 t).const_mul ((α * (1 - α) / 2) * c))).congr_deriv (by ring)
    exact (hlin.fun_sub hp).congr_deriv (by dsimp only [g'])
  have hd2 : ∀ t ∈ Icc 0 x, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hp := (hasDerivAt_add_rpow (c := 1) (p := -α) h1t).const_mul (1 - α)
    rw [show -α - 1 = -1 - α by ring] at hp
    have hlin : HasDerivAt (fun s ↦ (1 - α) - α * (1 - α) * c * s) (-(α * (1 - α) * c)) t :=
      ((hasDerivAt_const t (1 - α)).fun_sub
        ((hasDerivAt_id' t).const_mul (α * (1 - α) * c))).congr_deriv (by ring)
    exact (hlin.fun_sub hp).congr_deriv (by dsimp only [g'']; ring)
  have hnn : ∀ t ∈ Ioo 0 x, 0 ≤ g'' t := fun t ht ↦ by
    dsimp only [g'', c]
    refine mul_nonneg (mul_nonneg hα0.le (by linarith)) (sub_nonneg.mpr ?_)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
  have hgx : 0 ≤ g x := nonneg_of_hasDerivAt_two_nonneg hx0.le hg0 hg'0 hd1 hd2 hnn
  rw [div_le_iff₀ hx0]
  dsimp only [g, c] at hgx
  linarith

private lemma continuousOn_add_rpow_Icc {c a b : ℝ} (p : ℝ) (ha : 0 < c + a) :
    ContinuousOn (fun x ↦ (c + x) ^ p) (Icc a b) :=
  fun _ hx ↦ (hasDerivAt_add_rpow (by linarith [hx.1])).continuousAt.continuousWithinAt

private lemma rescaled_kernelD_two_upper (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm3 : 3 ≤ m) (hρ : 1 ≤ M.ratio (m - 1)) :
    (M.step m ^ α * Real.Gamma (3 - α)) *
        (kernelD M α m 2 / (M.ratio (m - 1) * (1 + M.ratio (m - 1)))) ≤
      (α * (1 - α) * (2 - α) / 12) * (M.step (m - 1) / M.step m) *
        (1 + M.step (m - 1) / M.step m) ^ (-1 - α) := by
  have hd_hi : kernelD M α m 2 ≤
      (α * M.step (m - 2) / (6 * Real.Gamma (1 - α))) * (M.t m - M.t (m - 2)) ^ (-α - 1) := by
    have h := (kernelD_interior_bounds M hα0 hα1 (n := m) (k := m - 2) (by omega) (by omega)).2
    rwa [show m - (m - 2) = 2 by omega] at h
  set τm := M.step m; set τm1 := M.step (m - 1); set x := τm1 / τm
  have hτm : 0 < τm := M.step_pos (by omega)
  have hτm1 : 0 < τm1 := M.step_pos (by omega)
  have hτm2 : 0 < M.step (m - 2) := M.step_pos (by omega)
  have hgam1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hgam3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hspan : M.t m - M.t (m - 2) = (1 + x) * τm := by
    have hs1 : M.t m - M.t (m - 1) = τm := (M.step_of_one_le (by omega)).symm
    have hs2 : M.t (m - 1) - M.t (m - 2) = τm1 := by
      have := (M.step_of_one_le (k := m - 1) (by omega)).symm
      rwa [show m - 1 - 1 = m - 2 by omega] at this
    have hsum : M.t m - M.t (m - 2) = τm + τm1 := by linarith
    rw [hsum]; dsimp only [x]; field_simp [hτm.ne']
  have hrpow_span : (M.t m - M.t (m - 2)) ^ (-α - 1) =
      (1 + x) ^ (-1 - α) / (τm * τm ^ α) := by
    rw [hspan, show -α - 1 = -1 - α by ring,
      Real.mul_rpow (by positivity) hτm.le, show (-1 - α : ℝ) = -(1 + α) by ring]
    conv_lhs => arg 2; rw [Real.rpow_neg hτm.le, Real.rpow_add hτm, Real.rpow_one]
    rw [← show -1 - α = -(1 + α) by ring, div_eq_mul_inv]
  have hstep_div : M.step (m - 2) / (M.ratio (m - 1) * (1 + M.ratio (m - 1))) ≤ τm1 / 2 := by
    have hrat_eq : M.ratio (m - 1) = τm1 / M.step (m - 2) := by
      rw [M.ratio_of_two_le (by omega), show m - 1 - 1 = m - 2 by omega]
    have hstep_rel : M.step (m - 2) = τm1 / M.ratio (m - 1) := by
      rw [hrat_eq]; field_simp [hτm1.ne', hτm2.ne']
    rw [hstep_rel, div_div]
    have hden_ge : 2 ≤ M.ratio (m - 1) * (M.ratio (m - 1) * (1 + M.ratio (m - 1))) := by
      have hr_sq : 1 ≤ M.ratio (m - 1) * M.ratio (m - 1) := by nlinarith
      nlinarith
    exact div_le_div_of_nonneg_left hτm1.le (by positivity) hden_ge
  have hdiv_hi : kernelD M α m 2 / (M.ratio (m - 1) * (1 + M.ratio (m - 1))) ≤
      (α * (τm1 / 2) / (6 * Real.Gamma (1 - α))) * ((1 + x) ^ (-1 - α) / (τm * τm ^ α)) := by
    calc
      kernelD M α m 2 / (M.ratio (m - 1) * (1 + M.ratio (m - 1)))
          ≤ ((α * M.step (m - 2) / (6 * Real.Gamma (1 - α))) *
              (M.t m - M.t (m - 2)) ^ (-α - 1)) /
              (M.ratio (m - 1) * (1 + M.ratio (m - 1))) :=
            div_le_div_of_nonneg_right hd_hi (by positivity)
      _ = (α / (6 * Real.Gamma (1 - α))) *
            (M.step (m - 2) / (M.ratio (m - 1) * (1 + M.ratio (m - 1)))) *
            ((1 + x) ^ (-1 - α) / (τm * τm ^ α)) := by rw [hrpow_span]; ring
      _ ≤ (α / (6 * Real.Gamma (1 - α))) * (τm1 / 2) *
            ((1 + x) ^ (-1 - α) / (τm * τm ^ α)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstep_div (by positivity)) (by positivity)
      _ = (α * (τm1 / 2) / (6 * Real.Gamma (1 - α))) *
            ((1 + x) ^ (-1 - α) / (τm * τm ^ α)) := by ring
  have hm := mul_le_mul_of_nonneg_left hdiv_hi
    (show 0 ≤ τm ^ α * Real.Gamma (3 - α) by positivity)
  refine hm.trans_eq ?_
  rw [gamma_three_sub_eq hα1]; dsimp only [x]
  field_simp [hτm.ne', (Real.rpow_pos_of_pos hτm α).ne', hgam1.ne']; ring

private lemma auxKernelJ_one_le_two_one_sub_theta_kernelC_zero (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n 1 ≤ 2 * (1 - splittingTheta α) * kernelC M α n 0 := by
  set τn := M.step n; set τn1 := M.step (n - 1); set x := τn1 / τn
  set S := τn ^ α * Real.Gamma (3 - α)
  have hτn : 0 < τn := M.step_pos (by omega)
  have hτn1 : 0 < τn1 := M.step_pos (by omega)
  have hx_pos : 0 < x := div_pos hτn1 hτn
  have hgam2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hgam3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hτn α) hgam3
  suffices hS : S * auxKernelJ M α n 1 ≤ S * (2 * (1 - splittingTheta α) * kernelC M α n 0) by
    exact le_of_mul_le_mul_left hS hS_pos
  have hgam3_2 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    have h2 : 0 < 2 - α := by linarith
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2.ne']
  have hRHS : S * (2 * (1 - splittingTheta α) * kernelC M α n 0) =
      2 * (2 - α) * (1 - splittingTheta α) := by
    rw [kernelC_zero_apply M (by omega) hα1]
    have hτn_ne : M.step n ^ α ≠ 0 := (Real.rpow_pos_of_pos hτn α).ne'
    dsimp only [S, τn]; rw [hgam3_2]; field_simp [hτn_ne, hgam2.ne']
  have hc1_eq : S * kernelC M α n 1 = (2 - α) * (((1 + x) ^ (1 - α) - 1) / x) := by
    have h1 : 1 = n - (n - 1) := by omega
    conv_lhs => arg 2; rw [h1, kernelC_sub_apply M α (by omega) (by omega)]
    have ht1 : M.t n - M.t (n - 1) = τn := (M.step_of_one_le (by omega)).symm
    have ht2 : M.t n - M.t (n - 1 - 1) = (1 + x) * τn := by
      have hs2 : M.t (n - 1) - M.t (n - 1 - 1) = τn1 := (M.step_of_one_le (by omega)).symm
      have hsum : M.t n - M.t (n - 1 - 1) = τn + τn1 := by linarith
      rw [hsum]; dsimp only [x]; field_simp [hτn.ne']
    rw [ht1, ht2, Real.mul_rpow (by positivity) hτn.le]
    have hτ_pow : τn ^ α * τn ^ (1 - α) = τn := by
      rw [← Real.rpow_add hτn, show α + (1 - α) = 1 by ring, Real.rpow_one]
    dsimp only [S, x]; rw [hgam3_2]
    set p1 := (1 + τn1 / τn) ^ (1 - α)
    rw [show p1 * τn ^ (1 - α) - τn ^ (1 - α) = (p1 - 1) * τn ^ (1 - α) by ring]
    calc
      τn ^ α * ((2 - α) * Real.Gamma (2 - α)) * (((p1 - 1) * τn ^ (1 - α)) /
          (τn1 * Real.Gamma (2 - α)))
          = ((τn ^ α * τn ^ (1 - α)) * (2 - α) * (p1 - 1) * Real.Gamma (2 - α)) /
              (τn1 * Real.Gamma (2 - α)) := by ring
      _ = (2 - α) * ((p1 - 1) / (τn1 / τn)) := by
          rw [hτ_pow]; field_simp [hτn.ne', hτn1.ne', hgam2.ne']
  have hd1_pos : 0 < kernelD M α n 1 / (1 + M.ratio n) := by
    have hd1 : 0 < kernelD M α n 1 := by
      have hp := kernelD_pos M hα0 hα1 (n := n) (k := n - 1) (by omega) (by omega) (by omega)
      rwa [show n - (n - 1) = 1 by omega] at hp
    exact div_pos hd1 (M.one_add_ratio_pos n)
  have hJ1_upper : S * auxKernelJ M α n 1 ≤
      (2 - α) * (((1 + x) ^ (1 - α) - 1) / x) +
        (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) := by
    rw [auxKernelJ_of_pos M α n Nat.zero_lt_one, kernelCTilde_def]
    have hlt : 1 < n := by omega
    have hsub : n - 1 ≠ n := by omega
    have hn_ne1 : n ≠ 1 := by omega
    simp only [hlt, ↓reduceIte, hn_ne1, hsub]
    split_ifs with hk_eq1
    · have hn2_eq : n = 2 := by omega
      subst hn2_eq
      have hle : S * (kernelC M α 2 1 - kernelD M α 2 1 / (1 + M.ratio 2)) ≤
          S * kernelC M α 2 1 := by nlinarith [hd1_pos, hS_pos]
      have hnn : 0 ≤ (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) := by
        have : 0 < 1 - α := by linarith
        have : 0 < 2 - α := by linarith
        positivity
      linarith [hle, hc1_eq]
    · have hn3 : 3 ≤ n := by omega
      rw [show n - (n - 1) + 1 = 2 by omega, show n - (n - 1) = 1 by omega,
        show n - 1 + 1 = n by omega]
      have hd2 := rescaled_kernelD_two_upper M hα0 hα1 hn3 (hrat (n - 1) (by omega) (by omega))
      have hexp : S * (kernelC M α n 1 +
            kernelD M α n 2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) -
            kernelD M α n 1 / (1 + M.ratio n)) =
          S * kernelC M α n 1 +
            S * (kernelD M α n 2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1)))) -
            S * (kernelD M α n 1 / (1 + M.ratio n)) := by ring
      rw [hexp, hc1_eq]; nlinarith [hd2, mul_pos hS_pos hd1_pos]
  have h1x_up := mul_le_mul_of_nonneg_left (one_add_rpow_one_sub_upper hα0 hα1 hx_pos)
    (by linarith : (0 : ℝ) ≤ 2 - α)
  have h1θ := one_sub_splittingTheta_lower hα0 hα1
  have hrem_pos : 0 < α * (1 - α) * (2 - α) * x * (1 + x) ^ (-1 - α) := by
    have : 0 < 1 - α := by linarith
    have : 0 < 2 - α := by linarith
    positivity
  rw [hRHS]; linarith

/-- Row monotonicity $J_{n-k}^{(n)} \le J_{n-k-1}^{(n)}$ of the auxiliary convolution kernels for
$2 \le n$, $1 \le k \le n - 1$, $\alpha \in (0, 1)$, and $\rho_j \ge 1$. -/
theorem auxKernelJ_mono (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n (n - k) ≤ auxKernelJ M α n (n - k - 1) := by
  rcases eq_or_lt_of_le hkn with hkn_eq | hlt
  · rw [show n - k - 1 = 0 by omega, show n - k = 1 by omega]
    refine (auxKernelJ_one_le_two_one_sub_theta_kernelC_zero M hα0 hα1 hn hrat).trans ?_
    rw [auxKernelJ_zero, kernelCTilde_def]
    simp only [show 0 < n by omega, ↓reduceIte, Nat.sub_zero, show n ≠ 1 by omega]
    have hd1 : 0 < kernelD M α n 1 / (M.ratio n * (1 + M.ratio n)) := by
      have hd : 0 < kernelD M α n 1 := by
        have hp := kernelD_pos M hα0 hα1 (n := n) (k := n - 1) (by omega) (by omega) (by omega)
        rwa [show n - (n - 1) = 1 by omega] at hp
      have hr : 0 < M.ratio n := M.ratio_pos hn
      have h1r : 0 < 1 + M.ratio n := M.one_add_ratio_pos n
      positivity
    linarith
  · exact auxKernelJ_mono_interior M hα0 hα1 (by omega) hk1 (by omega) hrat

/-- Column dominance $J_{n-k}^{(n)} \le J_{n-k-1}^{(n-1)}$ of the auxiliary convolution kernels
for $2 \le n$, $1 \le k \le n - 1$, $\alpha \in (0, 1)$, and $\rho_j \ge 1$. -/
theorem auxKernelJ_dominance (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n (n - k) ≤ auxKernelJ M α (n - 1) (n - k - 1) := by
  rcases eq_or_lt_of_le hkn with hkn_eq | hlt
  · rw [show n - k - 1 = 0 by omega, show n - k = 1 by omega]
    have hbase := auxKernelJ_one_le_two_one_sub_theta_kernelC_zero M hα0 hα1 hn hrat
    have hc0_le : kernelC M α n 0 ≤ kernelC M α (n - 1) 0 := by
      rw [kernelC_zero_apply M (by omega) hα1, kernelC_zero_apply M (by omega) hα1]
      have hstep_le : M.step (n - 1) ≤ M.step n := by
        have hr := hrat n hn le_rfl
        rwa [M.ratio_of_two_le hn, one_le_div (M.step_pos (by omega))] at hr
      have hrpow_le : M.step (n - 1) ^ α ≤ M.step n ^ α :=
        Real.rpow_le_rpow (M.step_pos (by omega)).le hstep_le hα0.le
      have hgam : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hpos : 0 < M.step (n - 1) ^ α * Real.Gamma (2 - α) :=
        mul_pos (Real.rpow_pos_of_pos (M.step_pos (by omega)) α) hgam
      exact div_le_div_of_nonneg_left zero_le_one hpos
        (mul_le_mul_of_nonneg_right hrpow_le hgam.le)
    have h1θ : 0 ≤ 2 * (1 - splittingTheta α) :=
      mul_nonneg zero_le_two (one_sub_splittingTheta_pos hα0 hα1).le
    have hmid : 2 * (1 - splittingTheta α) * kernelC M α n 0 ≤
        2 * (1 - splittingTheta α) * kernelC M α (n - 1) 0 :=
      mul_le_mul_of_nonneg_left hc0_le h1θ
    have htop : 2 * (1 - splittingTheta α) * kernelC M α (n - 1) 0 ≤
        auxKernelJ M α (n - 1) 0 := by
      rw [auxKernelJ_zero, kernelCTilde_def]
      simp only [show 0 < n - 1 by omega, ↓reduceIte, Nat.sub_zero]
      split_ifs with hnm1_eq1
      · rw [hnm1_eq1]; linarith
      · have hn3 : 2 ≤ n - 1 := by omega
        have hd : 0 < kernelD M α (n - 1) 1 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) := by
          have hd1 : 0 < kernelD M α (n - 1) 1 := by
            have hp := kernelD_pos M hα0 hα1 (n := n - 1) (k := n - 2)
              (by omega) (by omega) (by omega)
            rwa [show (n - 1) - (n - 2) = 1 by omega] at hp
          have hr : 0 < M.ratio (n - 1) := M.ratio_pos hn3
          have h1r : 0 < 1 + M.ratio (n - 1) := M.one_add_ratio_pos (n - 1)
          positivity
        linarith
    exact (hbase.trans hmid).trans htop
  · exact auxKernelJ_dominance_interior M hα0 hα1 (by omega) hk1 (by omega)

private lemma penultimate_scalar_bound {α r x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 1 ≤ r) (hx0 : 0 < x) :
    (2 - α) * ((r + 1) ^ (1 - α) - r ^ (1 - α)) -
        (2 * ((r + 1) ^ (2 - α) - r ^ (2 - α)) -
          (2 - α) * ((r + 1) ^ (1 - α) + r ^ (1 - α))) / (1 + r) -
        (2 - α) * (((r + 1 + x) ^ (1 - α) - (r + 1) ^ (1 - α)) / x) ≤
      (1 - 3 * α / 2) * 2 ^ (1 - α) + α / 2 -
        (2 - α) * (((2 + x) ^ (1 - α) - 2 ^ (1 - α)) / x) := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 2 - α := by linarith
  have hu_id : ∀ z : ℝ, 0 < z →
      (2 - α) * ((z + 1) ^ (1 - α) - z ^ (1 - α)) -
          (2 * ((z + 1) ^ (2 - α) - z ^ (2 - α)) -
            (2 - α) * ((z + 1) ^ (1 - α) + z ^ (1 - α))) / (1 + z) =
        (2 - α) * (1 - α) *
          ((z + 1) ^ (-α) + (α / (1 + z)) * ∫ u in (0 : ℝ)..1, u * (z + u) ^ (-α)) := by
    intro z hz
    let F : ℝ → ℝ := fun u ↦
      (z + u) ^ (2 - α) / (2 - α) - z * (z + u) ^ (1 - α) / (1 - α)
    have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (u * (z + u) ^ (-α)) u := fun u hu ↦ by
      have hzu : 0 < z + u := by linarith [hu.1]
      have d1 := (hasDerivAt_add_rpow (c := z) (p := 2 - α) hzu).div_const (2 - α)
      have d2 := ((hasDerivAt_add_rpow (c := z) (p := 1 - α) hzu).const_mul z).div_const (1 - α)
      rw [show 2 - α - 1 = 1 - α by ring] at d1; rw [show 1 - α - 1 = -α by ring] at d2
      refine (d1.fun_sub d2).congr_deriv ?_
      have hp : (z + u) ^ (1 - α) = (z + u) * (z + u) ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hzu, Real.rpow_one]
      rw [hp]; field_simp [h1α.ne', h2α.ne']; ring
    have hc : ContinuousOn (fun u ↦ u * (z + u) ^ (-α)) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_add_rpow_Icc (-α) (by linarith))
    rw [integral_eq_sub_of_hasDerivAt_Icc zero_le_one hd hc]; simp only [F, add_zero]
    have hz1_pos : 0 < z + 1 := by linarith
    have hp1 : (z + 1) ^ (1 - α) = (z + 1) * (z + 1) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hz1_pos, Real.rpow_one]
    have hp2 : (z + 1) ^ (2 - α) = (z + 1) ^ 2 * (z + 1) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hz1_pos, Real.rpow_two]
    have hpz : z ^ (2 - α) = z * z ^ (1 - α) := by
      rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, Real.rpow_add hz, Real.rpow_one]
    rw [hp1, hp2, hpz]; field_simp [h1α.ne', h2α.ne', (show 1 + z ≠ 0 by linarith)]; ring
  have hv_id : ∀ z : ℝ, 0 < z →
      (2 - α) * (((z + 1 + x) ^ (1 - α) - (z + 1) ^ (1 - α)) / x) =
        (2 - α) * (1 - α) *
          ((z + 1) ^ (-α) -
            α * ∫ v in (0 : ℝ)..x, ((x - v) / x) * (z + 1 + v) ^ (-α - 1)) := by
    intro z hz
    let G : ℝ → ℝ := fun v ↦
      -((x - v) / x) * (z + 1 + v) ^ (-α) - (z + 1 + v) ^ (1 - α) / ((1 - α) * x)
    have hd : ∀ v ∈ Icc (0 : ℝ) x, HasDerivAt G
        (α * (((x - v) / x) * (z + 1 + v) ^ (-α - 1))) v := fun v hv ↦ by
      have hzv : 0 < z + 1 + v := by linarith [hv.1]
      have hlin : HasDerivAt (fun s ↦ -((x - s) / x)) (1 / x) v :=
        ((((hasDerivAt_const v x).fun_sub (hasDerivAt_id' v)).div_const x).fun_neg).congr_deriv
          (by field_simp [hx0.ne']; ring)
      have d1 := hlin.fun_mul (hasDerivAt_add_rpow (c := z + 1) (p := -α) hzv)
      have d2 := (hasDerivAt_add_rpow (c := z + 1) (p := 1 - α) hzv).div_const ((1 - α) * x)
      rw [show 1 - α - 1 = -α by ring] at d2
      exact (d1.fun_sub d2).congr_deriv (by field_simp [h1α.ne', hx0.ne']; ring)
    have hc : ContinuousOn (fun v ↦ ((x - v) / x) * (z + 1 + v) ^ (-α - 1)) (Icc 0 x) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).mul
        (continuousOn_add_rpow_Icc (-α - 1) (by linarith))
    have hint := integral_eq_sub_of_hasDerivAt_Icc hx0.le hd (continuousOn_const.mul hc)
    rw [intervalIntegral.integral_const_mul] at hint; rw [hint]
    simp only [G, sub_self, zero_div, neg_zero, zero_mul, zero_sub, sub_zero, add_zero]
    field_simp [h1α.ne', hx0.ne']; ring
  have hdiff_id : ∀ z : ℝ, 0 < z →
      (2 - α) * ((z + 1) ^ (1 - α) - z ^ (1 - α)) -
          (2 * ((z + 1) ^ (2 - α) - z ^ (2 - α)) -
            (2 - α) * ((z + 1) ^ (1 - α) + z ^ (1 - α))) / (1 + z) -
          (2 - α) * (((z + 1 + x) ^ (1 - α) - (z + 1) ^ (1 - α)) / x) =
        (2 - α) * (1 - α) *
          ((α / (1 + z)) * (∫ u in (0 : ℝ)..1, u * (z + u) ^ (-α)) +
            α * ∫ v in (0 : ℝ)..x, ((x - v) / x) * (z + 1 + v) ^ (-α - 1)) :=
    fun z hz ↦ by rw [hu_id z hz, hv_id z hz]; ring
  have hu_le : (∫ u in (0 : ℝ)..1, u * (r + u) ^ (-α)) ≤
      ∫ u in (0 : ℝ)..1, u * ((1 : ℝ) + u) ^ (-α) := by
    have hc_r : ContinuousOn (fun u : ℝ ↦ u * (r + u) ^ (-α)) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_add_rpow_Icc (-α) (by linarith))
    have hc_1 : ContinuousOn (fun u : ℝ ↦ u * ((1 : ℝ) + u) ^ (-α)) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_add_rpow_Icc (-α) (by linarith))
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc_r.intervalIntegrable_of_Icc zero_le_one)
      (hc_1.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith) (by linarith)) hu.1
  have hu_nn : 0 ≤ ∫ u in (0 : ℝ)..1, u * (r + u) ^ (-α) :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
      mul_nonneg hu.1 (Real.rpow_nonneg (by linarith [hu.1]) (-α))
  have hv_le : (∫ v in (0 : ℝ)..x, ((x - v) / x) * (r + 1 + v) ^ (-α - 1)) ≤
      ∫ v in (0 : ℝ)..x, ((x - v) / x) * ((1 : ℝ) + 1 + v) ^ (-α - 1) := by
    have hc_r : ContinuousOn (fun v : ℝ ↦ ((x - v) / x) * (r + 1 + v) ^ (-α - 1)) (Icc 0 x) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).mul
        (continuousOn_add_rpow_Icc (-α - 1) (by linarith))
    have hc_1 : ContinuousOn (fun v : ℝ ↦ ((x - v) / x) * ((1 : ℝ) + 1 + v) ^ (-α - 1))
        (Icc 0 x) :=
      ((continuousOn_const.sub continuousOn_id).div_const _).mul
        (continuousOn_add_rpow_Icc (-α - 1) (by linarith))
    refine intervalIntegral.integral_mono_on hx0.le (hc_r.intervalIntegrable_of_Icc hx0.le)
      (hc_1.intervalIntegrable_of_Icc hx0.le) fun v hv ↦
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [hv.1]) (by linarith) (by linarith))
          (div_nonneg (sub_nonneg.mpr hv.2) hx0.le)
  have hcoef_le : α / (1 + r) ≤ α / (1 + 1) :=
    div_le_div_of_nonneg_left hα0.le (by positivity) (by linarith)
  have hterm1_le : (α / (1 + r)) * (∫ u in (0 : ℝ)..1, u * (r + u) ^ (-α)) ≤
      (α / (1 + 1)) * ∫ u in (0 : ℝ)..1, u * (1 + u) ^ (-α) :=
    mul_le_mul hcoef_le hu_le hu_nn (by positivity)
  have hmain_le : (2 - α) * ((r + 1) ^ (1 - α) - r ^ (1 - α)) -
      (2 * ((r + 1) ^ (2 - α) - r ^ (2 - α)) -
        (2 - α) * ((r + 1) ^ (1 - α) + r ^ (1 - α))) / (1 + r) -
      (2 - α) * (((r + 1 + x) ^ (1 - α) - (r + 1) ^ (1 - α)) / x) ≤
      (2 - α) * (((1 : ℝ) + 1) ^ (1 - α) - (1 : ℝ) ^ (1 - α)) -
        (2 * (((1 : ℝ) + 1) ^ (2 - α) - (1 : ℝ) ^ (2 - α)) -
          (2 - α) * (((1 : ℝ) + 1) ^ (1 - α) + (1 : ℝ) ^ (1 - α))) / (1 + 1) -
        (2 - α) * ((((1 : ℝ) + 1 + x) ^ (1 - α) - ((1 : ℝ) + 1) ^ (1 - α)) / x) := by
    rw [hdiff_id r (by linarith), hdiff_id 1 zero_lt_one]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h2α.le h1α.le)
    linarith [hterm1_le, mul_le_mul_of_nonneg_left hv_le hα0.le]
  refine hmain_le.trans_eq ?_
  rw [show ((1 : ℝ) + 1) = 2 by norm_num, Real.one_rpow, Real.one_rpow,
    show (2 : ℝ) ^ (2 - α) = 2 * 2 ^ (1 - α) by
      rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]]
  ring

private lemma convex_boundary_scalar_nonneg {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ 2 * (2 - α) * (1 - splittingTheta α) -
      (2 - α) * (((1 + x) ^ (1 - α) - 1) / x) -
      ((1 - 3 * α / 2) * 2 ^ (1 - α) + α / 2 -
        (2 - α) * (((2 + x) ^ (1 - α) - 2 ^ (1 - α)) / x)) -
      (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) := by
  have hconst_pos : 0 < 2 * (2 - α) * (1 - splittingTheta α) - (2 - α) * (1 - α) -
      (1 - 3 * α / 2) * 2 ^ (1 - α) - α / 2 + (2 - α) * (1 - α) * 2 ^ (-α) := by
    have hθ : 2 * (2 - α) * (1 - splittingTheta α) =
        2 * (1 - α) - ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (1 + rhoBar) := by
      rw [splittingTheta_def, rhoBar_def]; field_simp [show 2 - α ≠ 0 by linarith]; ring
    have h2pow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one]
    have halg : 2 * (2 - α) * (1 - splittingTheta α) - (2 - α) * (1 - α) -
        (1 - 3 * α / 2) * 2 ^ (1 - α) - α / 2 + (2 - α) * (1 - α) * 2 ^ (-α) =
        ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) * (1 / 2 - 1 / (1 + rhoBar)) := by
      rw [hθ, h2pow, rhoBar_def]; ring
    rw [halg]; refine mul_pos (splittingTheta_num_pos hα0 hα1) ?_; rw [rhoBar_def]; norm_num
  let c := (1 + x) ^ (-1 - α)
  let g : ℝ → ℝ := fun t ↦
    (1 - α) * t - ((1 + t) ^ (1 - α) - 1) -
      ((1 - α) * 2 ^ (-α) * t - ((2 + t) ^ (1 - α) - 2 ^ (1 - α))) -
      (α * (1 - α) / 6) * c * t ^ 2
  let g' : ℝ → ℝ := fun t ↦
    (1 - α) - (1 - α) * (1 + t) ^ (-α) -
      ((1 - α) * 2 ^ (-α) - (1 - α) * (2 + t) ^ (-α)) - (α * (1 - α) / 3) * c * t
  let g'' : ℝ → ℝ := fun t ↦
    α * (1 - α) * ((1 + t) ^ (-1 - α) - (2 + t) ^ (-1 - α) - (1 / 3) * c)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp only [g', add_zero, Real.one_rpow, mul_one, mul_zero]; ring
  have hd1 : ∀ t ∈ Icc 0 x, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h2t : 0 < 2 + t := by linarith [ht.1]
    have d_1t := hasDerivAt_add_rpow (c := 1) (p := 1 - α) h1t
    have d_2t := hasDerivAt_add_rpow (c := 2) (p := 1 - α) h2t
    rw [show 1 - α - 1 = -α by ring] at d_1t d_2t
    have d_a : HasDerivAt (fun s ↦ (1 - α) * s - ((1 + s) ^ (1 - α) - 1))
        ((1 - α) - (1 - α) * (1 + t) ^ (-α)) t :=
      (((hasDerivAt_id' t).const_mul (1 - α)).fun_sub
        (d_1t.fun_sub (hasDerivAt_const t (1 : ℝ)))).congr_deriv (by ring)
    have d_b : HasDerivAt (fun s ↦ (1 - α) * 2 ^ (-α) * s - ((2 + s) ^ (1 - α) - 2 ^ (1 - α)))
        ((1 - α) * 2 ^ (-α) - (1 - α) * (2 + t) ^ (-α)) t :=
      (((hasDerivAt_id' t).const_mul ((1 - α) * 2 ^ (-α))).fun_sub
        (d_2t.fun_sub (hasDerivAt_const t ((2 : ℝ) ^ (1 - α))))).congr_deriv (by ring)
    have d_c : HasDerivAt (fun s ↦ (α * (1 - α) / 6) * c * s ^ 2)
        ((α * (1 - α) / 3) * c * t) t :=
      ((hasDerivAt_pow 2 t).const_mul ((α * (1 - α) / 6) * c)).congr_deriv (by ring)
    exact ((d_a.fun_sub d_b).fun_sub d_c).congr_deriv (by dsimp only [g'])
  have hd2 : ∀ t ∈ Icc 0 x, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h2t : 0 < 2 + t := by linarith [ht.1]
    have d_1t := (hasDerivAt_add_rpow (c := 1) (p := -α) h1t).const_mul (1 - α)
    have d_2t := (hasDerivAt_add_rpow (c := 2) (p := -α) h2t).const_mul (1 - α)
    rw [show -α - 1 = -1 - α by ring] at d_1t d_2t
    have d_a : HasDerivAt (fun s ↦ (1 - α) - (1 - α) * (1 + s) ^ (-α))
        ((1 - α) * α * (1 + t) ^ (-1 - α)) t :=
      ((hasDerivAt_const t (1 - α)).fun_sub d_1t).congr_deriv (by ring)
    have d_b : HasDerivAt (fun s ↦ (1 - α) * 2 ^ (-α) - (1 - α) * (2 + s) ^ (-α))
        ((1 - α) * α * (2 + t) ^ (-1 - α)) t :=
      ((hasDerivAt_const t ((1 - α) * 2 ^ (-α))).fun_sub d_2t).congr_deriv (by ring)
    have d_c : HasDerivAt (fun s ↦ (α * (1 - α) / 3) * c * s) ((α * (1 - α) / 3) * c) t :=
      ((hasDerivAt_id' t).const_mul ((α * (1 - α) / 3) * c)).congr_deriv (by ring)
    exact ((d_a.fun_sub d_b).fun_sub d_c).congr_deriv (by dsimp only [g'']; ring)
  have hnn : ∀ t ∈ Ioo 0 x, 0 ≤ g'' t := fun t ht ↦ by
    dsimp only [g'', c]
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have ht1 : t ≤ 1 := ht.2.le.trans hx1
    have hrpow_2t : (2 + t) ^ (-1 - α) ≤ (2 / 3 : ℝ) * (1 + t) ^ (-1 - α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (show (3 / 2 : ℝ) * (1 + t) ≤ 2 + t
        by linarith) (by linarith : -1 - α ≤ 0)
      rw [Real.mul_rpow (by norm_num) h1t.le] at h1
      have h32_pow : (3 / 2 : ℝ) ^ (-1 - α) ≤ 2 / 3 := by
        have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
          (by linarith : -1 - α ≤ -1)
        rwa [Real.rpow_neg_one, show ((3 / 2 : ℝ)⁻¹) = 2 / 3 by norm_num] at hp
      exact h1.trans (mul_le_mul_of_nonneg_right h32_pow (by positivity))
    have hc_le : (1 + x) ^ (-1 - α) ≤ (1 + t) ^ (-1 - α) :=
      Real.rpow_le_rpow_of_nonpos h1t (by linarith [ht.2]) (by linarith)
    exact mul_nonneg (mul_nonneg hα0.le (by linarith)) (by linarith)
  have hgx : 0 ≤ g x := nonneg_of_hasDerivAt_two_nonneg hx0.le hg0 hg'0 hd1 hd2 hnn
  have hgx_div : (α * (1 - α) / 6) * x * (1 + x) ^ (-1 - α) ≤
      ((1 - α) - ((1 + x) ^ (1 - α) - 1) / x) -
        ((1 - α) * 2 ^ (-α) - ((2 + x) ^ (1 - α) - 2 ^ (1 - α)) / x) := by
    have hmul : 0 ≤ g x / x := div_nonneg hgx hx0.le
    have hrew : g x / x = ((1 - α) - ((1 + x) ^ (1 - α) - 1) / x) -
        ((1 - α) * 2 ^ (-α) - ((2 + x) ^ (1 - α) - 2 ^ (1 - α)) / x) -
        (α * (1 - α) / 6) * x * (1 + x) ^ (-1 - α) := by
      dsimp only [g, c]; field_simp [hx0.ne']
    linarith
  have hgx_scaled := mul_le_mul_of_nonneg_left hgx_div (by linarith : (0 : ℝ) ≤ 2 - α)
  have hmargin : (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) ≤
      (2 - α) * ((α * (1 - α) / 6) * x * (1 + x) ^ (-1 - α)) := by
    have : 0 < α * (1 - α) * (2 - α) * x * (1 + x) ^ (-1 - α) := by
      have : 0 < 1 - α := by linarith
      have : 0 < 2 - α := by linarith
      positivity
    linarith
  linarith

private lemma auxKernelJ_convex_boundary (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 3 ≤ n)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n 1 - auxKernelJ M α n 2 ≤
      auxKernelJ M α (n - 1) 0 - auxKernelJ M α (n - 1) 1 := by
  set τ := M.step (n - 1); set r := M.ratio n; set ρ := M.ratio (n - 1)
  set x := M.step (n - 2) / τ; set S := τ ^ α * Real.Gamma (3 - α)
  have hτ : 0 < τ := M.step_pos (by omega)
  have hτ2 : 0 < M.step (n - 2) := M.step_pos (by omega)
  have hr1 : 1 ≤ r := hrat n (by omega) le_rfl
  have hρ1 : 1 ≤ ρ := hrat (n - 1) (by omega) (by omega)
  have hx0 : 0 < x := div_pos hτ2 hτ
  have hx_eq_inv : x = 1 / ρ := by
    dsimp only [x, ρ, τ]; rw [M.ratio_of_two_le (by omega), show n - 1 - 1 = n - 2 by omega]
    field_simp [hτ.ne', hτ2.ne']
  have hx1 : x ≤ 1 := by rw [hx_eq_inv]; exact div_le_one_of_le₀ hρ1 (by positivity)
  have hgam2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hgam3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hτ α) hgam3
  suffices hS : S * (auxKernelJ M α n 1 - auxKernelJ M α n 2) ≤
      S * (auxKernelJ M α (n - 1) 0 - auxKernelJ M α (n - 1) 1) by
    exact le_of_mul_le_mul_left hS hS_pos
  have hgam3_2 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring,
      Real.Gamma_add_one (by linarith : (2 : ℝ) - α ≠ 0)]
  have hτ_pow1 : τ ^ α * τ ^ (1 - α) = τ := by
    rw [← Real.rpow_add hτ, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hτ_pow2 : τ ^ α * τ ^ (2 - α) = τ ^ 2 := by
    rw [← Real.rpow_add hτ, show α + (2 - α) = 2 by ring, Real.rpow_two]
  have htn_1 : M.t n - M.t (n - 1) = r * τ := by
    rw [← M.step_of_one_le (by omega)]
    dsimp only [r, τ]; rw [M.ratio_of_two_le (by omega)]; exact (div_mul_cancel₀ _ hτ.ne').symm
  have htn_2 : M.t n - M.t (n - 2) = (r + 1) * τ := by
    have hs : M.t (n - 1) - M.t (n - 2) = τ := by
      have := (M.step_of_one_le (k := n - 1) (by omega)).symm
      rwa [show n - 1 - 1 = n - 2 by omega] at this
    linarith
  have htn_3 : M.t n - M.t (n - 3) = (r + 1 + x) * τ := by
    have hs : M.t (n - 2) - M.t (n - 3) = x * τ := by
      have h1 := (M.step_of_one_le (k := n - 2) (by omega)).symm
      rw [show n - 2 - 1 = n - 3 by omega] at h1
      rw [h1]; dsimp only [x]; exact (div_mul_cancel₀ _ hτ.ne').symm
    linarith
  have hc_n_1 : S * kernelC M α n 1 = (2 - α) * ((r + 1) ^ (1 - α) - r ^ (1 - α)) := by
    conv_lhs => arg 2; rw [show (1 : ℕ) = n - (n - 1) by omega,
      kernelC_sub_apply M α (by omega) (by omega)]
    rw [show n - 1 - 1 = n - 2 by omega, htn_1, htn_2,
      Real.mul_rpow (by positivity) hτ.le, Real.mul_rpow (by positivity) hτ.le]
    dsimp only [S]; rw [hgam3_2]; set p1 := (r + 1) ^ (1 - α); set p0 := r ^ (1 - α)
    calc
      τ ^ α * ((2 - α) * Real.Gamma (2 - α)) *
          ((p1 * τ ^ (1 - α) - p0 * τ ^ (1 - α)) / (τ * Real.Gamma (2 - α)))
          = ((τ ^ α * τ ^ (1 - α)) * (2 - α) * (p1 - p0) * Real.Gamma (2 - α)) /
              (τ * Real.Gamma (2 - α)) := by ring
      _ = (2 - α) * (p1 - p0) := by rw [hτ_pow1]; field_simp [hτ.ne', hgam2.ne']
  have hd_n_1 : S * kernelD M α n 1 =
      2 * ((r + 1) ^ (2 - α) - r ^ (2 - α)) -
        (2 - α) * ((r + 1) ^ (1 - α) + r ^ (1 - α)) := by
    conv_lhs => arg 2; rw [show (1 : ℕ) = n - (n - 1) by omega,
      kernelD_sub_apply M α (by omega) (by omega)]
    rw [show n - 1 - 1 = n - 2 by omega, htn_1, htn_2,
      Real.mul_rpow (by positivity) hτ.le, Real.mul_rpow (by positivity) hτ.le,
      Real.mul_rpow (by positivity) hτ.le, Real.mul_rpow (by positivity) hτ.le]
    dsimp only [S]
    set q1 := (r + 1) ^ (2 - α); set q0 := r ^ (2 - α)
    set p1 := (r + 1) ^ (1 - α); set p0 := r ^ (1 - α)
    calc
      τ ^ α * Real.Gamma (3 - α) *
          (2 * (q1 * τ ^ (2 - α) - q0 * τ ^ (2 - α)) / (τ ^ 2 * Real.Gamma (3 - α)) -
            (p1 * τ ^ (1 - α) + p0 * τ ^ (1 - α)) / (τ * Real.Gamma (2 - α)))
          = (2 * (q1 - q0) * (τ ^ α * τ ^ (2 - α)) * Real.Gamma (3 - α)) /
              (τ ^ 2 * Real.Gamma (3 - α)) -
            ((p1 + p0) * (τ ^ α * τ ^ (1 - α)) * ((2 - α) * Real.Gamma (2 - α))) /
              (τ * Real.Gamma (2 - α)) := by rw [hgam3_2]; ring
      _ = 2 * (q1 - q0) - (2 - α) * (p1 + p0) := by
          rw [hτ_pow2, hτ_pow1]; field_simp [hτ.ne', hgam2.ne', hgam3.ne']
  have hc_n_2 : S * kernelC M α n 2 =
      (2 - α) * (((r + 1 + x) ^ (1 - α) - (r + 1) ^ (1 - α)) / x) := by
    conv_lhs => arg 2; rw [show (2 : ℕ) = n - (n - 2) by omega,
      kernelC_sub_apply M α (by omega) (by omega)]
    rw [show n - 2 - 1 = n - 3 by omega, htn_2, htn_3,
      Real.mul_rpow (by positivity) hτ.le, Real.mul_rpow (by positivity) hτ.le]
    have hstep_n2 : M.step (n - 2) = x * τ := by
      dsimp only [x]; exact (div_mul_cancel₀ _ hτ.ne').symm
    rw [hstep_n2]; dsimp only [S]; rw [hgam3_2]
    set p2 := (r + 1 + x) ^ (1 - α); set p1 := (r + 1) ^ (1 - α)
    calc
      τ ^ α * ((2 - α) * Real.Gamma (2 - α)) *
          ((p2 * τ ^ (1 - α) - p1 * τ ^ (1 - α)) / ((x * τ) * Real.Gamma (2 - α)))
          = ((τ ^ α * τ ^ (1 - α)) * (2 - α) * (p2 - p1) * Real.Gamma (2 - α)) /
              (x * τ * Real.Gamma (2 - α)) := by ring
      _ = (2 - α) * ((p2 - p1) / x) := by rw [hτ_pow1]; field_simp [hτ.ne', hx0.ne', hgam2.ne']
  have hpen_le : S * (kernelC M α n 1 - kernelD M α n 1 / (1 + r) - kernelC M α n 2) ≤
      (1 - 3 * α / 2) * 2 ^ (1 - α) + α / 2 -
        (2 - α) * (((2 + x) ^ (1 - α) - 2 ^ (1 - α)) / x) := by
    have hexp : S * (kernelC M α n 1 - kernelD M α n 1 / (1 + r) - kernelC M α n 2) =
        S * kernelC M α n 1 - (S * kernelD M α n 1) / (1 + r) - S * kernelC M α n 2 := by ring
    rw [hexp, hc_n_1, hd_n_1, hc_n_2]; exact penultimate_scalar_bound hα0 hα1 hr1 hx0
  have hc_nm1_0 : S * (2 * (1 - splittingTheta α) * kernelC M α (n - 1) 0) =
      2 * (2 - α) * (1 - splittingTheta α) := by
    rw [kernelC_zero_apply M (by omega) hα1]
    have hτα_ne : M.step (n - 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ α).ne'
    dsimp only [S, τ]; rw [hgam3_2]; field_simp [hτα_ne, hgam2.ne']
  have hc_nm1_1 : S * kernelC M α (n - 1) 1 = (2 - α) * (((1 + x) ^ (1 - α) - 1) / x) := by
    have hc_sub := kernelC_sub_apply M α (n := n - 1) (k := n - 2) (by omega) (by omega)
    rw [show (n - 1) - (n - 2) = 1 by omega] at hc_sub; rw [hc_sub]
    have hs1 : M.t (n - 1) - M.t (n - 2) = τ := by
      have := (M.step_of_one_le (k := n - 1) (by omega)).symm
      rwa [show n - 1 - 1 = n - 2 by omega] at this
    have hs2 : M.t (n - 1) - M.t (n - 2 - 1) = (1 + x) * τ := by
      have ht3 := (M.step_of_one_le (k := n - 2) (by omega)).symm
      have hsum : M.t (n - 1) - M.t (n - 2 - 1) = τ + M.step (n - 2) := by linarith
      rw [hsum]; dsimp only [x]; field_simp [hτ.ne']
    have hstep_n2 : M.step (n - 2) = x * τ := by
      dsimp only [x]; exact (div_mul_cancel₀ _ hτ.ne').symm
    rw [hs1, hs2, hstep_n2, Real.mul_rpow (by positivity) hτ.le]
    dsimp only [S]; rw [hgam3_2]; set p1 := (1 + x) ^ (1 - α)
    calc
      τ ^ α * ((2 - α) * Real.Gamma (2 - α)) *
          ((p1 * τ ^ (1 - α) - τ ^ (1 - α)) / ((x * τ) * Real.Gamma (2 - α)))
          = ((τ ^ α * τ ^ (1 - α)) * (2 - α) * (p1 - 1) * Real.Gamma (2 - α)) /
              (x * τ * Real.Gamma (2 - α)) := by ring
      _ = (2 - α) * ((p1 - 1) / x) := by rw [hτ_pow1]; field_simp [hτ.ne', hx0.ne', hgam2.ne']
  have hd_dom : (1 / ρ) * kernelD M α n 2 ≤
      ((2 + ρ) / (ρ * (1 + ρ))) * kernelD M α (n - 1) 1 := by
    have hd_le : kernelD M α n 2 ≤ kernelD M α (n - 1) 1 := by
      have h := kernelD_dominance_step M hα0 hα1 hn (k := n - 2) (by omega) le_rfl
      rwa [show n - (n - 2) = 2 by omega, show n - 1 - (n - 2) = 1 by omega] at h
    have hd1_pos : 0 < kernelD M α (n - 1) 1 := by
      have hp := kernelD_pos M hα0 hα1 (n := n - 1) (k := n - 2) (by omega) (by omega) (by omega)
      rwa [show (n - 1) - (n - 2) = 1 by omega] at hp
    have hcoef_le : 1 / ρ ≤ (2 + ρ) / (ρ * (1 + ρ)) := by
      have hdiff : (2 + ρ) / (ρ * (1 + ρ)) - 1 / ρ = 1 / (ρ * (1 + ρ)) := by
        field_simp [(show 0 < ρ by linarith).ne', (show 0 < 1 + ρ by linarith).ne']; ring
      have hpos : 0 < 1 / (ρ * (1 + ρ)) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hd_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef_le hd1_pos.le)
  have hJ_n_diff : auxKernelJ M α n 1 - auxKernelJ M α n 2 ≤
      (kernelC M α n 1 - kernelD M α n 1 / (1 + r) - kernelC M α n 2) +
        (1 / ρ) * kernelD M α n 2 := by
    rw [auxKernelJ_of_pos M α n Nat.zero_lt_one, auxKernelJ_of_pos M α n zero_lt_two,
      kernelCTilde_def, kernelCTilde_def]
    simp only [show 1 < n by omega, show 2 < n by omega, ↓reduceIte,
      show n ≠ 1 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ n by omega,
      show n - 2 ≠ n by omega]
    rw [show n - (n - 1) + 1 = 2 by omega, show n - (n - 1) = 1 by omega,
      show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega]
    have hcoef : 1 / (ρ * (1 + ρ)) + 1 / (1 + ρ) = 1 / ρ := by
      field_simp [(show 0 < ρ by linarith).ne', (show 0 < 1 + ρ by linarith).ne']
    split_ifs with h_eq3
    · have hn3_eq : n = 3 := by omega
      subst hn3_eq; dsimp only [r, ρ] at hcoef ⊢
      have halg : kernelC M α 3 1 + kernelD M α 3 2 / (M.ratio 2 * (1 + M.ratio 2)) -
          kernelD M α 3 1 / (1 + M.ratio 3) -
          (kernelC M α 3 2 - kernelD M α 3 2 / (1 + M.ratio 2)) =
          (kernelC M α 3 1 - kernelD M α 3 1 / (1 + M.ratio 3) - kernelC M α 3 2) +
            (1 / (M.ratio 2 * (1 + M.ratio 2)) + 1 / (1 + M.ratio 2)) * kernelD M α 3 2 := by ring
      rw [halg, hcoef]
    · have hn4 : 4 ≤ n := by omega
      rw [show n - (n - 2) + 1 = 3 by omega, show n - (n - 2) = 2 by omega]
      have hd3_pos : 0 < kernelD M α n 3 / (M.ratio (n - 2) * (1 + M.ratio (n - 2))) := by
        have hd3 : 0 < kernelD M α n 3 := by
          have hp := kernelD_pos M hα0 hα1 (n := n) (k := n - 3) (by omega) (by omega) (by omega)
          rwa [show n - (n - 3) = 3 by omega] at hp
        have hr_n2 : 0 < M.ratio (n - 2) := M.ratio_pos (by omega)
        have h1r_n2 : 0 < 1 + M.ratio (n - 2) := M.one_add_ratio_pos (n - 2)
        positivity
      dsimp only [r, ρ] at hcoef ⊢
      have halg : kernelC M α n 1 + kernelD M α n 2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) -
          kernelD M α n 1 / (1 + M.ratio n) -
          (kernelC M α n 2 + kernelD M α n 3 / (M.ratio (n - 2) * (1 + M.ratio (n - 2))) -
            kernelD M α n 2 / (1 + M.ratio (n - 1))) =
          (kernelC M α n 1 - kernelD M α n 1 / (1 + M.ratio n) - kernelC M α n 2) +
            (1 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) + 1 / (1 + M.ratio (n - 1))) *
              kernelD M α n 2 -
            kernelD M α n 3 / (M.ratio (n - 2) * (1 + M.ratio (n - 2))) := by ring
      rw [halg, hcoef]; linarith
  have hJ_nm1_diff : S * (2 * (1 - splittingTheta α) * kernelC M α (n - 1) 0 -
        kernelC M α (n - 1) 1 + ((2 + ρ) / (ρ * (1 + ρ))) * kernelD M α (n - 1) 1) -
      (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) ≤
      S * (auxKernelJ M α (n - 1) 0 - auxKernelJ M α (n - 1) 1) := by
    rw [auxKernelJ_zero, auxKernelJ_of_pos M α (n - 1) Nat.zero_lt_one,
      kernelCTilde_def, kernelCTilde_def]
    simp only [show 0 < n - 1 by omega, show 1 < n - 1 by omega, ↓reduceIte,
      Nat.sub_zero, show n - 1 ≠ 1 by omega, show n - 1 - 1 ≠ n - 1 by omega]
    have hcoef : 2 / (ρ * (1 + ρ)) + 1 / (1 + ρ) = (2 + ρ) / (ρ * (1 + ρ)) := by
      field_simp [(show 0 < ρ by linarith).ne', (show 0 < 1 + ρ by linarith).ne']
    split_ifs with h_eq3
    · have hn3 : n - 1 = 2 := by omega
      dsimp only [ρ] at hcoef ⊢; rw [hn3] at hcoef ⊢
      have hrem_nn : 0 ≤ (α * (1 - α) * (2 - α) / 12) * x * (1 + x) ^ (-1 - α) := by
        have : 0 < 1 - α := by linarith
        have : 0 < 2 - α := by linarith
        positivity
      have halg : S * (2 * ((1 - splittingTheta α) * kernelC M α 2 0 +
          kernelD M α 2 1 / (M.ratio 2 * (1 + M.ratio 2))) -
          (kernelC M α 2 1 - kernelD M α 2 1 / (1 + M.ratio 2))) =
          S * (2 * (1 - splittingTheta α) * kernelC M α 2 0 - kernelC M α 2 1 +
            (2 / (M.ratio 2 * (1 + M.ratio 2)) + 1 / (1 + M.ratio 2)) * kernelD M α 2 1) := by
        ring
      rw [halg, hcoef]; linarith
    · have hn4 : 3 ≤ n - 1 := by omega
      rw [show (n - 1) - (n - 1 - 1) + 1 = 2 by omega,
        show (n - 1) - (n - 1 - 1) = 1 by omega,
        show n - 1 - 1 + 1 = n - 1 by omega,
        show n - 1 - 1 = n - 2 by omega]
      have hd2_up := rescaled_kernelD_two_upper M hα0 hα1 hn4 (hrat (n - 2) (by omega) (by omega))
      rw [show n - 1 - 1 = n - 2 by omega] at hd2_up
      dsimp only [S, x, τ, ρ] at hd2_up hcoef ⊢
      have halg : (M.step (n - 1) ^ α * Real.Gamma (3 - α)) *
          (2 * ((1 - splittingTheta α) * kernelC M α (n - 1) 0 +
            kernelD M α (n - 1) 1 / (M.ratio (n - 1) * (1 + M.ratio (n - 1)))) -
            (kernelC M α (n - 1) 1 +
              kernelD M α (n - 1) 2 / (M.ratio (n - 2) * (1 + M.ratio (n - 2))) -
              kernelD M α (n - 1) 1 / (1 + M.ratio (n - 1)))) =
          (M.step (n - 1) ^ α * Real.Gamma (3 - α)) *
            (2 * (1 - splittingTheta α) * kernelC M α (n - 1) 0 - kernelC M α (n - 1) 1 +
              (2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) + 1 / (1 + M.ratio (n - 1))) *
                kernelD M α (n - 1) 1) -
            (M.step (n - 1) ^ α * Real.Gamma (3 - α)) *
              (kernelD M α (n - 1) 2 / (M.ratio (n - 2) * (1 + M.ratio (n - 2)))) := by ring
      rw [halg, hcoef]; linarith
  have hscal := convex_boundary_scalar_nonneg hα0 hα1 hx0 hx1
  have hS_Jn := mul_le_mul_of_nonneg_left hJ_n_diff hS_pos.le
  have hS_dom := mul_le_mul_of_nonneg_left hd_dom hS_pos.le
  linarith [hS_Jn, hpen_le, hc_nm1_0, hc_nm1_1, hS_dom, hJ_nm1_diff, hscal]

/-- Discrete convexity $J_{n-k-1}^{(n)} - J_{n-k}^{(n)} \le J_{n-k-2}^{(n-1)} - J_{n-k-1}^{(n-1)}$
of the auxiliary convolution kernels for $3 \le n$, $1 \le k \le n - 2$, $\alpha \in (0, 1)$, and
$\rho_j \ge 1$. -/
theorem auxKernelJ_convex (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ M.ratio j) :
    auxKernelJ M α n (n - k - 1) - auxKernelJ M α n (n - k) ≤
      auxKernelJ M α (n - 1) (n - k - 2) - auxKernelJ M α (n - 1) (n - k - 1) := by
  rcases eq_or_lt_of_le hkn with hkn_eq | hlt
  · rw [show n - k - 2 = 0 by omega, show n - k - 1 = 1 by omega, show n - k = 2 by omega]
    exact auxKernelJ_convex_boundary M hα0 hα1 hn hrat
  · exact auxKernelJ_convex_interior M hα0 hα1 (by omega) hk1 (by omega)
      (fun j hj2 hjn1 ↦ hrat j hj2 (by omega))

end BoundaryAndMain

end Papers.arxiv_2508_17178
