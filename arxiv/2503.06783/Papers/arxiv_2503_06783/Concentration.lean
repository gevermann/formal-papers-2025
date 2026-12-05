module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06783.SharpExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Non-Asymptotic Concentration Inequalities for the Ewens--Pitman Model

Formalizes Section 4 and Theorem 1.2 (equations (4), (42), (43))
of *A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
(`arXiv:2503.06783`), together with genuine-carrier counterexamples to the unamended claims in
equations (39), (41), and Theorem 1.2 for $-\alpha < \theta < 0$.

## Main declarations

- `epConcentrationPrefactor`, `epConcentrationPrefactor_def`, `epConcentrationPrefactor_of_pos`,
  `epConcentrationPrefactor_zero`, `epConcentrationPrefactor_of_neg`,
  `epConcentrationPrefactor_mul_epCn_zero`: prefactor $P_n(\alpha, \theta)$ (repaired at
  $-\alpha < \theta < 0$ to $\Gamma(\theta/\alpha + 1)$).
- `epMeasure_blockRatio_ge_le_exp_mul_epMGF`: exponential Markov bound (equation (42)).
- `epMeasure_blockRatio_ge_le_of_theta_zero_of_pos`, `epMeasure_blockRatio_ge_le_of_theta_zero`:
  concentration inequalities at $\theta = 0$ (equation (43)).
- `ep_concentration_inequality`: general-$\theta$ concentration inequality (Theorem 1.2,
  equation (4)).
- `erratum_prmgfn0_lower_counterexample`, `erratum_prmgfn00_upper_counterexample`,
  `erratum_tci_neg_theta_counterexample`: genuine-carrier counterexamples on `EPΩ` at $n = 1$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 1.2 (lines 317–339, Theorem 1.2, equation (4)):
  `epConcentrationPrefactor`, `epConcentrationPrefactor_mul_epCn_zero`,
  `ep_concentration_inequality`.
- Section 4 (lines 699–715, equations (42), (43)):
  `epMeasure_blockRatio_ge_le_exp_mul_epMGF`, `epMeasure_blockRatio_ge_le_of_theta_zero_of_pos`,
  `epMeasure_blockRatio_ge_le_of_theta_zero`, `ep_concentration_inequality`.
-/

public section

namespace Papers.arxiv_2503_06783

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Nat Real

/-! ### Concentration Prefactor -/

/-- Concentration prefactor $P_n(\alpha, \theta)$ in Theorem 1.2 (equation (4)),
with the negative-$\theta$ branch $-\alpha < \theta < 0$ repaired from $1$ to
$\Gamma(\theta/\alpha + 1)$. -/
noncomputable def epConcentrationPrefactor (α θ : ℝ) (n : ℕ) : ℝ :=
  if 0 < θ then ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α)
  else if θ = 0 then 1
  else Real.Gamma (θ / α + 1)

/-- Definitional expansion of `epConcentrationPrefactor`. -/
theorem epConcentrationPrefactor_def (α θ : ℝ) (n : ℕ) :
    epConcentrationPrefactor α θ n =
      if 0 < θ then ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α)
      else if θ = 0 then 1
      else Real.Gamma (θ / α + 1) := by
  unfold epConcentrationPrefactor
  rfl

/-- Evaluation of `epConcentrationPrefactor` for $\theta > 0$. -/
theorem epConcentrationPrefactor_of_pos {α θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    epConcentrationPrefactor α θ n = ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α) := by
  simp only [epConcentrationPrefactor_def, hθ, ↓reduceIte]

/-- Evaluation of `epConcentrationPrefactor` at $\theta = 0$. -/
@[simp]
theorem epConcentrationPrefactor_zero (α : ℝ) (n : ℕ) :
    epConcentrationPrefactor α 0 n = 1 := by
  simp only [epConcentrationPrefactor_def, lt_irrefl, ↓reduceIte]

/-- Evaluation of `epConcentrationPrefactor` for $\theta < 0$. -/
theorem epConcentrationPrefactor_of_neg {α θ : ℝ} (hθ : θ < 0) (n : ℕ) :
    epConcentrationPrefactor α θ n = Real.Gamma (θ / α + 1) := by
  simp only [epConcentrationPrefactor_def, not_lt.mpr hθ.le, hθ.ne, ↓reduceIte]

/-- At $\theta = 0$, $P_n(\alpha, 0) c_n(\alpha, 0) = 1$ for all $1 \le n$. -/
theorem epConcentrationPrefactor_mul_epCn_zero (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    epConcentrationPrefactor α 0 n * epCn α 0 n = 1 := by
  rw [epConcentrationPrefactor_zero, epCn_zero_right α hn, one_mul]

private lemma epConcentrationPrefactor_pos {α θ : ℝ} (hα0 : 0 < α) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < epConcentrationPrefactor α θ n := by
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · rw [epConcentrationPrefactor_of_neg hθ_neg]
    have h1 : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    exact Real.Gamma_pos_of_pos (by linarith)
  · rw [epConcentrationPrefactor_zero]
    exact zero_lt_one
  · rw [epConcentrationPrefactor_of_pos hθ_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfl : (0 : ℝ) ≤ (Nat.floor (θ / α) : ℝ) := Nat.cast_nonneg _
    exact Real.rpow_pos_of_pos (by linarith) _

/-! ### Exponential Markov Inequality and Concentration at $\theta = 0$ -/

/-- Exponential Markov upper tail bound (equation (42)): for all $1 \le n$, $x \in \mathbb{R}$,
and $t > 0$,
$$\mathbb{P}_{\alpha,\theta}\!\left(\frac{K_n}{n} \ge x\right) \le e^{-n x t} m_n(t).$$ -/
theorem epMeasure_blockRatio_ge_le_exp_mul_epMGF {α θ : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (_hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (epMeasure α θ).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)} ≤
      Real.exp (-(n : ℝ) * x * t) * epMGF α θ n t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset : {ω : EPΩ | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)} =
      {ω : EPΩ | Real.exp ((n : ℝ) * x * t) ≤ Real.exp (t * (numBlocks n ω : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, le_div_iff₀ hn_pos]
    constructor
    · intro h
      have h' : (n : ℝ) * x ≤ (numBlocks n ω : ℝ) := by linarith
      calc (n : ℝ) * x * t ≤ (numBlocks n ω : ℝ) * t :=
            mul_le_mul_of_nonneg_right h' ht.le
        _ = t * (numBlocks n ω : ℝ) := mul_comm _ _
    · intro h
      have h' : (n : ℝ) * x * t ≤ (numBlocks n ω : ℝ) * t := by linarith
      have h'' : (n : ℝ) * x ≤ (numBlocks n ω : ℝ) := le_of_mul_le_mul_right h' ht
      linarith
  have hmarkov : Real.exp ((n : ℝ) * x * t) *
      (epMeasure α θ).real
        {ω | Real.exp ((n : ℝ) * x * t) ≤ Real.exp (t * (numBlocks n ω : ℝ))} ≤
      ∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) ∂epMeasure α θ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_numBlocks α θ n t) (Real.exp ((n : ℝ) * x * t))
  have hmgf : epMGF α θ n t = ∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) ∂epMeasure α θ := rfl
  rw [← hmgf] at hmarkov
  rw [hset]
  calc (epMeasure α θ).real
        {ω | Real.exp ((n : ℝ) * x * t) ≤ Real.exp (t * (numBlocks n ω : ℝ))}
      = Real.exp (-(n : ℝ) * x * t) *
          (Real.exp ((n : ℝ) * x * t) *
            (epMeasure α θ).real
              {ω | Real.exp ((n : ℝ) * x * t) ≤ Real.exp (t * (numBlocks n ω : ℝ))}) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : -(n : ℝ) * x * t + (n : ℝ) * x * t = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(n : ℝ) * x * t) * epMGF α θ n t :=
          mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

/-- Concentration bound at $\theta = 0$ for any positive tilt $t > 0$ (equation (43)):
$$\mathbb{P}_{\alpha,0}\!\left(\frac{K_n}{n} \ge x\right) \le
\frac{1}{\alpha} \exp\!\bigl(-n(x t - L_\alpha(t))\bigr).$$ -/
theorem epMeasure_blockRatio_ge_le_of_theta_zero_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (epMeasure α 0).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)} ≤
      (1 / α) * Real.exp (-(n : ℝ) * (x * t - cumulantLimit α t)) := by
  have hθ0 : -α < (0 : ℝ) := neg_lt_zero.mpr hα0
  have hd_pos : 0 < contractionFactor α t := contractionFactor_pos hα0 ht
  have hd_inv : ((contractionFactor α t) ^ n)⁻¹ = Real.exp ((n : ℝ) * cumulantLimit α t) := by
    rw [cumulantLimit_eq_neg_log_contractionFactor α ht, mul_neg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hd_pos]
  calc (epMeasure α 0).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)}
      ≤ Real.exp (-(n : ℝ) * x * t) * epMGF α 0 n t :=
          epMeasure_blockRatio_ge_le_exp_mul_epMGF hα0 hα1 hθ0 hn x ht
    _ ≤ Real.exp (-(n : ℝ) * x * t) * ((1 / α) * ((contractionFactor α t) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left (epMGF_theta_zero_lt_upper hα0 hα1 hn ht).le
            (Real.exp_pos _).le
    _ = (1 / α) * (Real.exp (-(n : ℝ) * x * t) * Real.exp ((n : ℝ) * cumulantLimit α t)) := by
          rw [hd_inv]; ring
    _ = (1 / α) * Real.exp (-(n : ℝ) * (x * t - cumulantLimit α t)) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- Concentration inequality at $\theta = 0$ (Section 4, line 712): for $\alpha \in (0, 1)$,
$1 \le n$, and $x \in (0, 1)$,
$$\mathbb{P}_{\alpha,0}\!\left(\frac{K_n}{n} \ge x\right) \le
\frac{1}{\alpha} \exp\bigl(-n I_\alpha(x)\bigr).$$ -/
theorem epMeasure_blockRatio_ge_le_of_theta_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (epMeasure α 0).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)} ≤
      (1 / α) * Real.exp (-(n : ℝ) * rateFn α x) := by
  obtain ⟨t, ⟨ht, hderiv⟩, _⟩ := existsUnique_deriv_cumulantLimit_eq hα0 hα1 hx0 hx1
  rw [rateFn_eq_sub_cumulantLimit hα0 hα1 ht hderiv]
  exact epMeasure_blockRatio_ge_le_of_theta_zero_of_pos hα0 hα1 hn x ht

/-! ### General-$\theta$ Concentration Inequality (Theorem 1.2) -/

private lemma gamma_add_nat_le_rpow_mul_gamma {x : ℝ} (hx : 0 < x) {j m : ℕ} (hjm : j ≤ m) :
    Real.Gamma (x + (j : ℝ)) ≤ (x + (m : ℝ)) ^ j * Real.Gamma x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hxm_pos : 0 < x + (m : ℝ) := by positivity
    have hxj_pos : 0 < x + (j : ℝ) := by positivity
    have hjm' : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hjm)
    have hrec : Real.Gamma (x + ((j + 1 : ℕ) : ℝ)) =
        (x + (j : ℝ)) * Real.Gamma (x + (j : ℝ)) := by
      rw [show x + ((j + 1 : ℕ) : ℝ) = (x + (j : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one hxj_pos.ne']
    rw [hrec, pow_succ']
    calc (x + (j : ℝ)) * Real.Gamma (x + (j : ℝ))
        ≤ (x + (m : ℝ)) * ((x + (m : ℝ)) ^ j * Real.Gamma x) :=
            mul_le_mul (by linarith) (ih (Nat.le_of_succ_le hjm))
              (Real.Gamma_pos_of_pos hxj_pos).le hxm_pos.le
      _ = (x + (m : ℝ)) * (x + (m : ℝ)) ^ j * Real.Gamma x := by ring

private lemma gamma_ratio_le_of_pos_aux {α θ : ℝ} (hα0 : 0 < α) (hθ : 0 < θ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.Gamma (θ / α + (k : ℝ)) / Real.Gamma (k : ℝ) ≤
      ((Nat.floor (θ / α) : ℝ) + (n : ℝ)) ^ (θ / α) := by
  set u : ℝ := θ / α
  have hu : 0 < u := div_pos hθ hα0
  set m : ℕ := Nat.floor u
  set s : ℝ := u - (m : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hu.le)
  have hs1 : s ≤ 1 := by
    have hlt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkm_pos : 0 < (k : ℝ) + (m : ℝ) := by positivity
  have hw := gamma_add_le_rpow_mul_gamma hkm_pos hs0 hs1
  have hnat := gamma_add_nat_le_rpow_mul_gamma hk_pos (le_refl m)
  have hGamma_le : Real.Gamma (u + (k : ℝ)) ≤ ((k : ℝ) + (m : ℝ)) ^ u * Real.Gamma (k : ℝ) := by
    have harg : u + (k : ℝ) = ((k : ℝ) + (m : ℝ)) + s := by simp only [s]; ring
    rw [harg]
    calc Real.Gamma (((k : ℝ) + (m : ℝ)) + s)
        ≤ ((k : ℝ) + (m : ℝ)) ^ s * Real.Gamma ((k : ℝ) + (m : ℝ)) := hw
      _ ≤ ((k : ℝ) + (m : ℝ)) ^ s * (((k : ℝ) + (m : ℝ)) ^ m * Real.Gamma (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hnat (Real.rpow_nonneg hkm_pos.le _)
      _ = (((k : ℝ) + (m : ℝ)) ^ (m : ℝ) * ((k : ℝ) + (m : ℝ)) ^ s) * Real.Gamma (k : ℝ) := by
            rw [← Real.rpow_natCast]; ring
      _ = ((k : ℝ) + (m : ℝ)) ^ u * Real.Gamma (k : ℝ) := by
            rw [← Real.rpow_add hkm_pos, show (m : ℝ) + s = u by simp only [s]; ring]
  have hdiv_le : Real.Gamma (u + (k : ℝ)) / Real.Gamma (k : ℝ) ≤ ((k : ℝ) + (m : ℝ)) ^ u :=
    (div_le_iff₀ (Real.Gamma_pos_of_pos hk_pos)).mpr hGamma_le
  have hkn_real : (k : ℝ) + (m : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  exact hdiv_le.trans (Real.rpow_le_rpow hkm_pos.le hkn_real hu.le)

private lemma gamma_ratio_le_of_neg_aux {α θ : ℝ} (hα0 : 0 < α) (hθ0 : -α < θ) (hθ1 : θ < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (θ / α + (k : ℝ)) / Real.Gamma (k : ℝ) ≤ Real.Gamma (θ / α + 1) := by
  set u : ℝ := θ / α
  have hu_gt : -1 < u := (lt_div_iff₀ hα0).mpr (by linarith)
  have hu_lt : u < 0 := div_neg_of_neg_of_pos hθ1 hα0
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have huk_pos : 0 < u + (k : ℝ) := by linarith
    have hGu : Real.Gamma (u + ((k + 1 : ℕ) : ℝ)) =
        (u + (k : ℝ)) * Real.Gamma (u + (k : ℝ)) := by
      rw [show u + ((k + 1 : ℕ) : ℝ) = (u + (k : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one huk_pos.ne']
    have hGk : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hk_pos.ne']
    have hratio_le : (u + (k : ℝ)) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    have hG_nonneg : 0 ≤ Real.Gamma (u + (k : ℝ)) / Real.Gamma (k : ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos huk_pos).le (Real.Gamma_pos_of_pos hk_pos).le
    calc Real.Gamma (u + ((k + 1 : ℕ) : ℝ)) / Real.Gamma ((k + 1 : ℕ) : ℝ)
        = ((u + (k : ℝ)) / (k : ℝ)) * (Real.Gamma (u + (k : ℝ)) / Real.Gamma (k : ℝ)) := by
            rw [hGu, hGk]; ring
      _ ≤ 1 * (Real.Gamma (u + (k : ℝ)) / Real.Gamma (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio_le hG_nonneg
      _ ≤ Real.Gamma (u + 1) := by rwa [one_mul]

private lemma epMGF_le_prefactor_mul_epCn_mul_epMGF_zero {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    epMGF α θ n t ≤ (epConcentrationPrefactor α θ n * epCn α θ n) * epMGF α 0 n t := by
  have hpoint : ∀ ω : EPΩ,
      Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ) ≤
        epConcentrationPrefactor α θ n := by
    intro ω
    rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
    · rw [epConcentrationPrefactor_of_neg hθ_neg]
      exact gamma_ratio_le_of_neg_aux hα0 hθ hθ_neg (one_le_numBlocks hn ω)
    · rw [epConcentrationPrefactor_zero]
      have hG_ne : Real.Gamma (numBlocks n ω : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (one_le_numBlocks hn ω))).ne'
      simp [hG_ne]
    · rw [epConcentrationPrefactor_of_pos hθ_pos]
      exact gamma_ratio_le_of_pos_aux hα0 hθ_pos (one_le_numBlocks hn ω) (numBlocks_le n ω)
  have hint_lhs : Integrable (fun ω : EPΩ ↦
      Real.exp (t * (numBlocks n ω : ℝ)) *
        (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ)))
      (epMeasure α 0) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    exact integrable_comp_eval (epMeasure α 0) m (fun Q : PartitionN m ↦
      Real.exp (t * (Q.parts.card : ℝ)) *
        (Real.Gamma (θ / α + (Q.parts.card : ℝ)) / Real.Gamma (Q.parts.card : ℝ)))
  have hint_rhs : Integrable (fun ω : EPΩ ↦
      epConcentrationPrefactor α θ n * Real.exp (t * (numBlocks n ω : ℝ))) (epMeasure α 0) :=
    (integrable_exp_mul_numBlocks α 0 n t).const_mul (epConcentrationPrefactor α θ n)
  have hint_le : (∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) *
      (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))
      ∂epMeasure α 0) ≤
      epConcentrationPrefactor α θ n * epMGF α 0 n t := by
    calc (∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))
          ∂epMeasure α 0)
        ≤ ∫ ω, epConcentrationPrefactor α θ n * Real.exp (t * (numBlocks n ω : ℝ))
            ∂epMeasure α 0 := by
          refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
          rw [mul_comm (epConcentrationPrefactor α θ n)]
          exact mul_le_mul_of_nonneg_left (hpoint ω) (Real.exp_pos _).le
      _ = epConcentrationPrefactor α θ n * epMGF α 0 n t := integral_const_mul _ _
  rw [epMGF_eq_epCn_mul_integral hα0 hα1 hθ hn t]
  calc epCn α θ n * ∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))
          ∂epMeasure α 0
      ≤ epCn α θ n * (epConcentrationPrefactor α θ n * epMGF α 0 n t) :=
          mul_le_mul_of_nonneg_left hint_le (epCn_pos hα0 hα1 hθ hn).le
    _ = (epConcentrationPrefactor α θ n * epCn α θ n) * epMGF α 0 n t := by ring

/-- Concentration inequality for the Ewens--Pitman block count $K_n$ (Theorem 1.2,
equation (4)): for $\alpha \in (0, 1)$, $\theta > -\alpha$, $x \in (0, 1)$, and $1 \le n$,
$$\mathbb{P}_{\alpha,\theta}\!\left(\frac{K_n}{n} \ge x\right) \le
\frac{P_n(\alpha, \theta) c_n(\alpha, \theta)}{\alpha} \exp\bigl(-n I_\alpha(x)\bigr).$$ -/
theorem ep_concentration_inequality {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {n : ℕ} (hn : 1 ≤ n) :
    (epMeasure α θ).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)} ≤
      (epConcentrationPrefactor α θ n * epCn α θ n / α) * Real.exp (-(n : ℝ) * rateFn α x) := by
  obtain ⟨t, ⟨ht, hderiv⟩, _⟩ := existsUnique_deriv_cumulantLimit_eq hα0 hα1 hx0 hx1
  have hθ0 : -α < (0 : ℝ) := neg_lt_zero.mpr hα0
  have hd_pos : 0 < contractionFactor α t := contractionFactor_pos hα0 ht
  have hd_inv : ((contractionFactor α t) ^ n)⁻¹ = Real.exp ((n : ℝ) * cumulantLimit α t) := by
    rw [cumulantLimit_eq_neg_log_contractionFactor α ht, mul_neg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hd_pos]
  have hpref_nonneg : 0 ≤ epConcentrationPrefactor α θ n * epCn α θ n :=
    mul_nonneg (epConcentrationPrefactor_pos hα0 hθ hn).le (epCn_pos hα0 hα1 hθ hn).le
  rw [rateFn_eq_sub_cumulantLimit hα0 hα1 ht hderiv]
  calc (epMeasure α θ).real {ω | x ≤ (numBlocks n ω : ℝ) / (n : ℝ)}
      ≤ Real.exp (-(n : ℝ) * x * t) * epMGF α θ n t :=
          epMeasure_blockRatio_ge_le_exp_mul_epMGF hα0 hα1 hθ hn x ht
    _ ≤ Real.exp (-(n : ℝ) * x * t) *
          ((epConcentrationPrefactor α θ n * epCn α θ n) * epMGF α 0 n t) :=
          mul_le_mul_of_nonneg_left
            (epMGF_le_prefactor_mul_epCn_mul_epMGF_zero hα0 hα1 hθ hn t) (Real.exp_pos _).le
    _ ≤ Real.exp (-(n : ℝ) * x * t) *
          ((epConcentrationPrefactor α θ n * epCn α θ n) *
            ((1 / α) * ((contractionFactor α t) ^ n)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (epMGF_theta_zero_lt_upper hα0 hα1 hn ht).le hpref_nonneg)
            (Real.exp_pos _).le
    _ = (epConcentrationPrefactor α θ n * epCn α θ n / α) *
          (Real.exp (-(n : ℝ) * x * t) * Real.exp ((n : ℝ) * cumulantLimit α t)) := by
          rw [hd_inv]; ring
    _ = (epConcentrationPrefactor α θ n * epCn α θ n / α) *
          Real.exp (-(n : ℝ) * (x * t - cumulantLimit α t)) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-! ### Genuine-Carrier Errata Counterexamples -/

private lemma epMGF_one_eq_exp (α θ t : ℝ) : epMGF α θ 1 t = Real.exp t := by
  have hfn : (fun ω : EPΩ ↦ Real.exp (t * (numBlocks 1 ω : ℝ))) = fun _ ↦ Real.exp t := by
    ext ω
    rw [numBlocks_one ω, Nat.cast_one, mul_one]
  change ∫ ω, Real.exp (t * (numBlocks 1 ω : ℝ)) ∂epMeasure α θ = Real.exp t
  rw [hfn, integral_const]
  simp [Measure.real]

private lemma epCn_one_eq_inv_gamma (α θ : ℝ) (hθ : 0 < θ + 1) :
    epCn α θ 1 = (Real.Gamma (θ / α + 1))⁻¹ := by
  rw [epCn_def]
  simp only [Nat.cast_one, Real.Gamma_one, one_mul, add_comm (1 : ℝ) θ]
  have hG_ne : Real.Gamma (θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  field_simp [hG_ne]

/-- Counterexample to the lower bound in equation (39) for $\theta > 0$ at $n = 1$,
$\alpha = 1/2$, $\theta = 1/4$, and $t = 1$, where $K_1 = 1 < 2$ and $\Gamma(3/2) < 1$. -/
theorem erratum_prmgfn0_lower_counterexample :
    epMGF (1 / 2) (1 / 4) 1 1 < epCn (1 / 2) (1 / 4) 1 * epMGF (1 / 2) 0 1 1 := by
  rw [epMGF_one_eq_exp, epMGF_one_eq_exp,
    epCn_one_eq_inv_gamma (1 / 2) (1 / 4) (by norm_num)]
  have harg : ((1 / 4 : ℝ) / (1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) + 1 := by norm_num
  have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) < 1 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqrt : Real.sqrt Real.pi < 2 := by
      nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_four]
    linarith
  have hG_pos : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  rw [harg]
  nlinarith [inv_mul_cancel₀ hG_pos.ne', Real.exp_pos (1 : ℝ)]

/-- Counterexample to the upper bound in equation (41) for $-\alpha < \theta < 0$ at $n = 1$,
$\alpha = 1/2$, $\theta = -1/4$, and $t = 1$, where $K_1 = 1 < 3$ and $\Gamma(1/2) > 1$. -/
theorem erratum_prmgfn00_upper_counterexample :
    epCn (1 / 2) (-1 / 4) 1 * epMGF (1 / 2) 0 1 1 < epMGF (1 / 2) (-1 / 4) 1 1 := by
  rw [epMGF_one_eq_exp, epMGF_one_eq_exp,
    epCn_one_eq_inv_gamma (1 / 2) (-1 / 4) (by norm_num)]
  have harg : ((-1 / 4 : ℝ) / (1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  have hG12 : 1 < Real.Gamma (1 / 2 : ℝ) := by
    rw [Real.Gamma_one_half_eq, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hG_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  rw [harg]
  nlinarith [inv_mul_cancel₀ hG_pos.ne', Real.exp_pos (1 : ℝ)]

/-- Counterexample to Theorem 1.2 (equation (4)) with the unamended prefactor
$P_1(\alpha, \theta) = 1$ for $-\alpha < \theta < 0$ at $n = 1$, $\alpha = 1/2$,
$\theta = -49/100$, and $x = 1/2$. -/
theorem erratum_tci_neg_theta_counterexample :
    ((1 : ℝ) * epCn (1 / 2) (-49 / 100) 1 / (1 / 2)) *
        Real.exp (-(1 : ℝ) * rateFn (1 / 2) (1 / 2)) <
      (epMeasure (1 / 2) (-49 / 100)).real {ω | (1 / 2 : ℝ) ≤ (numBlocks 1 ω : ℝ) / (1 : ℝ)} := by
  have hrhs : (epMeasure (1 / 2) (-49 / 100)).real
      {ω | (1 / 2 : ℝ) ≤ (numBlocks 1 ω : ℝ) / (1 : ℝ)} = 1 := by
    have huniv : {ω : EPΩ | (1 / 2 : ℝ) ≤ (numBlocks 1 ω : ℝ) / (1 : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, numBlocks_one ω, Nat.cast_one, div_one, Set.mem_univ, iff_true]
      norm_num
    rw [huniv]
    simp [Measure.real]
  rw [hrhs, epCn_one_eq_inv_gamma (1 / 2) (-49 / 100) (by norm_num)]
  have harg : ((-49 / 100 : ℝ) / (1 / 2 : ℝ) + 1) = 1 / 50 := by norm_num
  have hG_rec : Real.Gamma (51 / 50 : ℝ) = (1 / 50 : ℝ) * Real.Gamma (1 / 50 : ℝ) := by
    rw [show (51 / 50 : ℝ) = (1 / 50 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG51_lb : (1 / 2 : ℝ) * (Real.exp (-1) * (1 / 2)) ≤ Real.Gamma (51 / 50 : ℝ) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 51 / 50)]
    have h_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((51 / 50 : ℝ) - 1))
        (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num)
    have h_mono1 : (∫ t in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-t) * t ^ ((51 / 50 : ℝ) - 1)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((51 / 50 : ℝ) - 1) :=
      setIntegral_mono_set h_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos ht _).le)
        (Eventually.of_forall fun t ht ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1)
    have h_mono2 : (∫ _ in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-1) * (1 / 2 : ℝ)) ≤
        ∫ t in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-t) * t ^ ((51 / 50 : ℝ) - 1) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (h_int.mono_set fun t ht ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1)
        measurableSet_Ioc fun t ht ↦ ?_
      have hexp : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hrpow1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((51 / 50 : ℝ) - 1) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ ((51 / 50 : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have hrpow2 : (1 / 2 : ℝ) ^ ((51 / 50 : ℝ) - 1) ≤ t ^ ((51 / 50 : ℝ) - 1) :=
        Real.rpow_le_rpow (by norm_num) ht.1.le (by norm_num)
      have hrpow : (1 / 2 : ℝ) ≤ t ^ ((51 / 50 : ℝ) - 1) := hrpow1.trans hrpow2
      nlinarith [Real.exp_pos (-1)]
    have h_const : (∫ _ in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-1) * (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * (Real.exp (-1) * (1 / 2)) := by
      simp [Measure.real, Real.volume_Ioc]
      norm_num
    linarith
  have hexp_neg1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hG50_gt : 4 < Real.Gamma (1 / 50 : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 : (2.7182818286 : ℝ)⁻¹ ≤ Real.exp (-1) := by
      rw [hexp_neg1]
      exact (inv_le_inv₀ (by norm_num) h2).mpr h1.le
    linarith
  have hG50_pos : 0 < Real.Gamma (1 / 50 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hrate_pos : 0 < rateFn (1 / 2) (1 / 2) :=
    rateFn_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp_rate_lt : Real.exp (-(1 : ℝ) * rateFn (1 / 2) (1 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rw [harg]
  have hfront_lt : (1 : ℝ) * (Real.Gamma (1 / 50 : ℝ))⁻¹ / (1 / 2) < 1 := by
    have hinv_lt : (Real.Gamma (1 / 50 : ℝ))⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ hG50_pos (by norm_num)]
      linarith
    linarith
  have hfront_nonneg : 0 ≤ (1 : ℝ) * (Real.Gamma (1 / 50 : ℝ))⁻¹ / (1 / 2) := by positivity
  nlinarith [Real.exp_pos (-(1 : ℝ) * rateFn (1 / 2) (1 / 2))]

end Papers.arxiv_2503_06783
