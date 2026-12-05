module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.PathBounds

import PaperLib.Probability.Concentration.ProhorovPeeling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moderate-Deviation Exponential Tightness for Generalised Jackson Networks

This module formalizes Part 3 (`\eqref{eq:28}`) of `Theorem \ref{the:tight}` from A. Puhalskii,
*"On tightness and exponential tightness in generalised Jackson networks"* (`arXiv:2511.00873`,
Section 2 `\label{sec:main-results-1}` and Section 4, *"Proof of the main results."*), proving
moderate-deviation
exponential tightness
$$\lim_{x \to \infty} \limsup_{n \to \infty}
  \mathbf{P}\!\left(\frac{Q_{n,k}(0)}{b_n \sqrt{n}} \ge x\right)^{1 / b_n^2} = 0$$
for a sequence of stationary subcritical generalised Jackson networks in critical loading
$\frac{\sqrt{n}}{b_n}(\lambda_n - (I - P^\top)\mu_n) \to r < 0$ with $b_n \to \infty$ and
$b_n / \sqrt{n} \to 0$, under either:

1. **Polynomial moments** (`theorem_tight_part3a`, Part 3(a)): uniform $L^{2+\varepsilon}$ moments
   of generic interarrival and service times together with $\sqrt{\ln n} / b_n \to \infty$, proved
   via the maximal Fuk--Nagaev inequality (`measureReal_exists_partialSum_ge_le_fukNagaev`) and
   stationary geometric telescoping (`measureReal_Q_ge_le_tsum_oscillation`).
2. **Stretched-exponential moments** (`theorem_tight_part3b`, Part 3(b)): uniform
   $\exp(\alpha \cdot^\beta)$ moments ($\alpha > 0$, $\beta \in (0, 1]$) together with
   $n^{\beta/2} / b_n^{2-\beta} \to \infty$, proved via the maximal stretched-exponential Nagaev
   inequality (`measureReal_exists_partialSum_ge_le_stretchedExp`) and equilibrium excess moment
   transfer (`lintegral_exp_mul_rpow_equilibriumExcessLaw_le`).
3. **Combined statement** (`theorem_tight_part3`, `Theorem \ref{the:tight}` Part 3): disjunction
   of Parts 3(a) and 3(b).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section AnalyticHelpers

private lemma add_rpow_le_two_rpow_mul {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u + v) ^ r ≤ 2 ^ r * (u ^ r + v ^ r) := by
  calc (u + v) ^ r ≤ (2 * max u v) ^ r :=
        Real.rpow_le_rpow (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v]) hr
    _ = 2 ^ r * (max u v) ^ r := Real.mul_rpow (by norm_num) (le_trans hu (le_max_left u v))
    _ ≤ 2 ^ r * (u ^ r + v ^ r) := mul_le_mul_of_nonneg_left (by
        rcases le_total u v with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu r)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv r)) (by positivity)

private lemma rpow_add_le_of_le_one {u v β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (u + v) ^ β ≤ u ^ β + v ^ β := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hβ0.ne']
  · have h1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ≤ t ^ β := fun {t} ht0 ht1 ↦ by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      · simp [Real.zero_rpow hβ0.ne']
      · exact (Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge htp ht1 hβ1)
    have ht1 := h1 (div_nonneg hu hpos.le) ((div_le_one hpos).mpr (by linarith))
    have ht2 := h1 (div_nonneg hv hpos.le) ((div_le_one hpos).mpr (by linarith))
    rw [Real.div_rpow hu hpos.le β] at ht1; rw [Real.div_rpow hv hpos.le β] at ht2
    refine (one_le_div (Real.rpow_pos_of_pos hpos β)).mp ?_
    calc (1 : ℝ) = u / (u + v) + v / (u + v) := by rw [← add_div, div_self hpos.ne']
      _ ≤ (u ^ β + v ^ β) / (u + v) ^ β := by rw [add_div]; exact add_le_add ht1 ht2

private lemma rpow_le_one_add_rpow {x q p : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqp : q ≤ p) :
    x ^ q ≤ 1 + x ^ p := by
  rcases le_or_gt x 1 with hle | hgt
  · linarith [Real.rpow_le_one hx hle hq, Real.rpow_nonneg hx p]
  · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le hqp]

private lemma sq_le_one_add_abs_rpow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ p := by
  rw [← sq_abs x, ← Real.rpow_two |x|]; exact rpow_le_one_add_rpow (abs_nonneg x) zero_le_two hp

private lemma fukNagaev_const_pos {p : ℝ} (hp : 0 < p) :
    0 < (Real.exp p - 1 - p) / p ^ 2 := by
  have h := Real.sum_le_exp_of_nonneg hp.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.factorial_succ] at h; exact div_pos (by nlinarith) (sq_pos_of_pos hp)

private lemma abs_mul_sub_one_le {r r_max x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ r_max) (hx : 0 ≤ x) :
    |r * x - 1| ≤ r_max * x + 1 := by
  have h1 := abs_sub (r * x) (1 : ℝ)
  rw [abs_of_nonneg (mul_nonneg hr0 hx), abs_one] at h1
  linarith [mul_le_mul_of_nonneg_right hr hx]

private lemma rpow_mul_pow_comm {a ρ β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (m : ℕ) :
    (a * ρ ^ m) ^ β = a ^ β * (ρ ^ β) ^ m := by
  rw [Real.mul_rpow ha (pow_nonneg hρ m)]; congr 1
  rw [← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ, mul_comm, Real.rpow_mul hρ, Real.rpow_natCast]

private lemma log2_div_le_of_div {ρ c x : ℝ} (hρ : 1 < ρ) (hc : 0 < c)
    (h : Real.log 2 / (c * (ρ - 1)) ≤ x) : Real.log 2 / (ρ - 1) ≤ c * x := by
  rw [div_le_iff₀ (mul_pos hc (sub_pos.mpr hρ))] at h
  rw [div_le_iff₀ (sub_pos.mpr hρ)]; linarith

private lemma log2_div_le_mul_sq {ρ c x b : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hb : 1 ≤ b)
    (h : Real.log 2 / (ρ - 1) ≤ c * x) : Real.log 2 / (ρ - 1) ≤ c * b ^ 2 * x := by
  calc Real.log 2 / (ρ - 1) ≤ (c * x) * 1 := by linarith
    _ ≤ (c * x) * b ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hb) (by positivity)
    _ = c * b ^ 2 * x := by ring

private lemma mul_exp_neg_rpow_le {γ β u : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hu : 0 ≤ u) :
    u * Real.exp (-γ * u ^ β) ≤ (1 / (γ * β * Real.exp 1)) ^ (1 / β) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_mul]; positivity
  · let r : ℝ := 1 / β; let s : ℝ := γ * u ^ β
    have hr : 0 < r := one_div_pos.mpr hβ
    have hs : 0 < s := mul_pos hγ (Real.rpow_pos_of_pos hu_pos β)
    have hu_eq : u = (1 / γ) ^ r * s ^ r := by
      rw [← Real.mul_rpow (one_div_nonneg.mpr hγ.le) hs.le,
        show (1 / γ) * s = u ^ β by dsimp [s]; field_simp [hγ.ne'],
        ← Real.rpow_mul hu_pos.le, show β * r = 1 by dsimp [r]; field_simp [hβ.ne'],
        Real.rpow_one]
    have hsr : s ^ r * Real.exp (-s) ≤ (r / Real.exp 1) ^ r := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hs hr)
      rw [Real.log_div hs.ne' hr.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hr.le
      rw [show r * (s / r - 1) = s - r by field_simp [hr.ne']] at hmul
      rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos (div_pos hr (Real.exp_pos 1)),
        ← Real.exp_add, Real.log_div hr.ne' (Real.exp_pos 1).ne', Real.log_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [show -γ * u ^ β = -s by dsimp [s]; ring]
    calc u * Real.exp (-s) = (1 / γ) ^ r * (s ^ r * Real.exp (-s)) := by rw [hu_eq, mul_assoc]
      _ ≤ (1 / γ) ^ r * (r / Real.exp 1) ^ r := mul_le_mul_of_nonneg_left hsr (by positivity)
      _ = (1 / (γ * β * Real.exp 1)) ^ (1 / β) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; dsimp [r]; field_simp [hγ.ne', hβ.ne', (Real.exp_pos 1).ne']

private lemma md_gaussian_term_le {c_num κ b_val n_real S a' V C_V : ℝ}
    (hc_num : 0 < c_num) (hκ : 0 < κ) (hb : 0 ≤ b_val) (hn : 0 < n_real) (hS : 0 < S)
    (hCV : 0 < C_V) (hV_nn : 0 ≤ V) (hV_le : V ≤ C_V * n_real * S)
    (ha' : κ * b_val * Real.sqrt n_real * S ≤ a') :
    (if V = 0 then 0 else Real.exp (-c_num * a' ^ 2 / V)) ≤
      Real.exp (-(c_num * κ ^ 2 / C_V) * b_val ^ 2 * S) := by
  split_ifs with hV0
  · exact (Real.exp_pos _).le
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    refine Real.exp_le_exp.mpr ?_
    have ha_sq : κ ^ 2 * b_val ^ 2 * n_real * S ^ 2 ≤ a' ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hn.le] using pow_le_pow_left₀ (by positivity) ha' 2
    have hratio : (c_num * κ ^ 2 / C_V) * b_val ^ 2 * S ≤ c_num * a' ^ 2 / V :=
      calc (c_num * κ ^ 2 / C_V) * b_val ^ 2 * S
          = c_num * (κ ^ 2 * b_val ^ 2 * n_real * S ^ 2) / (C_V * n_real * S) := by
            field_simp [hCV.ne', hn.ne', hS.ne']
        _ ≤ c_num * a' ^ 2 / V :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_sq hc_num.le) hV_pos hV_le
    linarith [show -c_num * a' ^ 2 / V = -(c_num * a' ^ 2 / V) by ring]

private lemma summable_and_tsum_exp_neg_mul_pow_le {ρ c : ℝ} (hρ : 1 < ρ)
    (hc : Real.log 2 / (ρ - 1) ≤ c) :
    Summable (fun m : ℕ ↦ Real.exp (-c * ρ ^ m)) ∧
      (∑' m : ℕ, Real.exp (-c * ρ ^ m)) ≤ 2 * Real.exp (-c) := by
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hρ
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) hρ_sub) hc
  let q : ℝ := Real.exp (-c * (ρ - 1))
  have hq_le_half : q ≤ 1 / 2 := by
    have := (div_le_iff₀ hρ_sub).mp hc
    calc q ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hterm : ∀ m : ℕ, Real.exp (-c * ρ ^ m) ≤ Real.exp (-c) * q ^ m := fun m ↦ by
    have hbern : 1 + (m : ℝ) * (ρ - 1) ≤ ρ ^ m := by
      simpa only [add_sub_cancel] using one_add_mul_le_pow (a := ρ - 1) (by linarith) m
    calc Real.exp (-c * ρ ^ m) ≤ Real.exp (-c + (m : ℝ) * (-c * (ρ - 1))) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-c) * q ^ m := by rw [Real.exp_add, Real.exp_nat_mul]
  have hdom : Summable fun m : ℕ ↦ Real.exp (-c) * q ^ m :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm hdom
  refine ⟨hsum, (hsum.tsum_le_tsum hterm hdom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
  have hinv : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith [Real.exp_pos (-c)]

private lemma summable_and_tsum_inv_pow_rpow {ρ q : ℝ} (hρ : 1 < ρ) (hq : 0 < q) :
    Summable (fun m : ℕ ↦ ((ρ ^ m) ^ q)⁻¹) ∧
      (∑' m : ℕ, ((ρ ^ m) ^ q)⁻¹) = (1 - ρ ^ (-q))⁻¹ := by
  have hρ_pos : 0 < ρ := by linarith
  have heq : (fun m : ℕ ↦ ((ρ ^ m) ^ q)⁻¹) = fun m : ℕ ↦ (ρ ^ (-q)) ^ m := by
    ext m
    rw [← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg hρ_pos.le,
      ← Real.rpow_natCast (ρ ^ (-q)) m, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
  have hlt1 : ρ ^ (-q) < 1 := by
    rw [Real.rpow_neg hρ_pos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hρ hq)
  rw [heq]
  exact ⟨summable_geometric_of_lt_one (Real.rpow_nonneg hρ_pos.le _) hlt1,
    tsum_geometric_of_lt_one (Real.rpow_nonneg hρ_pos.le _) hlt1⟩

private lemma init_delay_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} (hX : Measurable X) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) {M_d t : ℝ} (hMd : 0 ≤ M_d) (ht : 0 < t)
    (hφt : 0 < φ t)
    (hlint : ∫⁻ ω, ENNReal.ofReal (φ (X ω : ℝ)) ∂P ≤ ENNReal.ofReal M_d) :
    P.real {ω | t < (X ω : ℝ)} ≤ M_d / φ t := by
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (φ (X ω : ℝ))) P :=
    ((hφ_meas.comp (measurable_coe_nnreal_real.comp hX)).ennreal_ofReal).aemeasurable
  have hsub : {ω | t < (X ω : ℝ)} ⊆
      {ω | ENNReal.ofReal (φ t) ≤ ENNReal.ofReal (φ (X ω : ℝ))} := fun ω hω ↦
    ENNReal.ofReal_le_ofReal (hφ_mono ht.le (NNReal.coe_nonneg (X ω)) hω.le)
  have hmark : ENNReal.ofReal (φ t) * P {ω | t < (X ω : ℝ)} ≤ ENNReal.ofReal M_d :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (φ t))).trans hlint)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφt.le, ENNReal.toReal_ofReal hMd,
    ← measureReal_def] at hreal
  exact (le_div_iff₀' hφt).mpr hreal

private lemma tendsto_const_rpow_inv_sq_one {C : ℝ} (hC : 0 < C) {b : ℕ → ℝ}
    (hb_top : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ C ^ ((b n) ^ 2)⁻¹) atTop (𝓝 1) := by
  have hr : Tendsto (fun n ↦ ((b n) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hb_top)
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hC.ne').tendsto.comp hr

private lemma tendsto_limsup_rpow_inv_sq_zero {f : ℝ → ℕ → ℝ} {b err : ℕ → ℝ}
    {c₁ C_G x₀ : ℝ} (hc₁ : 0 < c₁) (hC_G : 0 < C_G)
    (hf0 : ∀ x n, 0 ≤ f x n) (hf1 : ∀ x n, f x n ≤ 1)
    (hb_top : Tendsto b atTop atTop) (herr_nn : ∀ n, 0 ≤ err n)
    (herr_lim : Tendsto (fun n ↦ (err n) ^ ((b n) ^ 2)⁻¹) atTop (𝓝 0))
    (hbound : ∀ x ≥ x₀, ∀ᶠ n in atTop,
      f x n ≤ C_G * Real.exp (-c₁ * (b n) ^ 2 * x) + err n) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ (f x n) ^ ((b n) ^ 2)⁻¹) atTop) atTop (𝓝 0) := by
  have hlow : ∀ x : ℝ, 0 ≤ limsup (fun n : ℕ ↦ (f x n) ^ ((b n) ^ 2)⁻¹) atTop := fun x ↦ by
    refine Filter.le_limsup_of_le
      ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
        Real.rpow_le_one (hf0 x n) (hf1 x n) (inv_nonneg.mpr (sq_nonneg (b n))))⟩ fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := ha.exists; exact (Real.rpow_nonneg (hf0 x n) _).trans hn
  have hup : ∀ x ≥ x₀,
      limsup (fun n : ℕ ↦ (f x n) ^ ((b n) ^ 2)⁻¹) atTop ≤ Real.exp (-c₁ * x) := fun x hx ↦ by
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f x n) ^ ((b n) ^ 2)⁻¹) :=
      IsBoundedUnder.isCoboundedUnder_le
        ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ Real.rpow_nonneg (hf0 x n) _)⟩
    let g : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((b n) ^ 2)⁻¹ *
      (C_G ^ ((b n) ^ 2)⁻¹ * Real.exp (-c₁ * x) + (err n) ^ ((b n) ^ 2)⁻¹)
    have hle_g : ∀ᶠ n in atTop, (f x n) ^ ((b n) ^ 2)⁻¹ ≤ g n := by
      filter_upwards [hbound x hx, hb_top.eventually_gt_atTop (0 : ℝ)] with n hfn hbn
      have hr_nn : 0 ≤ ((b n) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg (b n))
      have h1 := Real.rpow_le_rpow (hf0 x n) hfn hr_nn
      have h2 := add_rpow_le_two_rpow_mul
        (mul_nonneg hC_G.le (Real.exp_pos (-c₁ * (b n) ^ 2 * x)).le) (herr_nn n) hr_nn
      have h3 : (C_G * Real.exp (-c₁ * (b n) ^ 2 * x)) ^ ((b n) ^ 2)⁻¹ =
          C_G ^ ((b n) ^ 2)⁻¹ * Real.exp (-c₁ * x) := by
        rw [Real.mul_rpow hC_G.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; field_simp [hbn.ne']
      simpa only [g, h3] using h1.trans h2
    have hg_lim : Tendsto g atTop (𝓝 (Real.exp (-c₁ * x))) := by
      simpa only [g, one_mul, add_zero] using
        (tendsto_const_rpow_inv_sq_one (by norm_num : (0 : ℝ) < 2) hb_top).mul
          (((tendsto_const_rpow_inv_sq_one hC_G hb_top).mul_const (Real.exp (-c₁ * x))).add
            herr_lim)
    refine le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hcob ?_
    filter_upwards [hle_g, (tendsto_order.mp hg_lim).2 (Real.exp (-c₁ * x) + η) (by linarith)]
      with n h1 h2 using h1.trans h2.le
  exact squeeze_zero' (Eventually.of_forall hlow) ((eventually_ge_atTop x₀).mono hup)
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁) tendsto_id))

end AnalyticHelpers

section MDSetup

private def IsGoodMDLevel {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (net : GeneralizedJacksonNetwork K Ω) (P : Measure Ω) (P₀ : Matrix (Fin K) (Fin K) ℝ)
    (c₀ r_max b_val n_real : ℝ) : Prop :=
  1 ≤ b_val ∧ 1 ≤ n_real ∧
  (∀ j : Fin K, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max) ∧
  (∀ j : Fin K, P₀.jacksonSlack * c₀ * b_val / Real.sqrt n_real ≤
    jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j /
      (net.routingMatrix P).jacksonWeights j) ∧
  2 ≤ (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) * b_val * Real.sqrt n_real ∧
  (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) * (b_val / Real.sqrt n_real) ≤ 1

private def IsPrimInc {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : GeneralizedJacksonNetwork K Ω) (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  (∃ j, Y = net.arrIncNeg P j ∨ Y = net.arrIncPos P j) ∨
  (∃ l, Y = net.servIncNeg P l ∨ Y = net.servIncPos P l) ∨
  (∃ l j, Y = net.routeIncPos P l j ∨ Y = net.routeIncNeg P l j)

private def HasGapMoments {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : GeneralizedJacksonNetwork K Ω) (P : Measure Ω) (ψ : ℝ → ℝ) (M₀ : ℝ) : Prop :=
  (∀ j, Integrable (fun ω ↦ ψ (net.arrGap j 1 ω : ℝ)) P) ∧
  (∀ j, ∫ ω, ψ (net.arrGap j 1 ω : ℝ) ∂P ≤ M₀) ∧
  (∀ l, Integrable (fun ω ↦ ψ (net.servGap l 1 ω : ℝ)) P) ∧
  (∀ l, ∫ ω, ψ (net.servGap l 1 ω : ℝ) ∂P ≤ M₀)

private lemma exists_uniform_moment_bound {K : ℕ} [NeZero K]
    {a b : Fin K → ℕ → ℝ} (ha : ∀ j, ∃ M, ∀ n, a j n ≤ M) (hb : ∀ j, ∃ M, ∀ n, b j n ≤ M) :
    ∃ M₀ ≥ (1 : ℝ), (∀ n j, a j n ≤ M₀) ∧ (∀ n j, b j n ≤ M₀) := by
  classical
  choose Ma hMa using ha; choose Mb hMb using hb
  refine ⟨max 1 (max (Finset.univ.sup' Finset.univ_nonempty Ma)
      (Finset.univ.sup' Finset.univ_nonempty Mb)), le_max_left _ _, fun n j ↦ ?_, fun n j ↦ ?_⟩
  · exact (hMa j n).trans (((Finset.le_sup' Ma (Finset.mem_univ j)).trans
      (le_max_left _ _)).trans (le_max_right _ _))
  · exact (hMb j n).trans (((Finset.le_sup' Mb (Finset.mem_univ j)).trans
      (le_max_right _ _)).trans (le_max_right _ _))

private lemma exists_md_network_params {K : ℕ} [NeZero K] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)}
    {P₀ : Matrix (Fin K) (Fin K) ℝ} (hP₀ : P₀.IsSubstochasticRouting)
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_div : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n : ℝ) / b n) •
        ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n))) atTop (𝓝 r)) :
    ∃ c₀ > 0, ∃ r_max ≥ 1,
      ∀ᶠ n in atTop, IsGoodMDLevel (net n) (P n) P₀ c₀ r_max (b n) (n : ℝ) := by
  have hδ_pos : 0 < P₀.jacksonSlack := hP₀.jacksonSlack_pos
  set κ_b : ℝ := P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))
  have hκ_b : 0 < κ_b := by positivity
  have hbn_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ b n := hb_top.eventually_ge_atTop (1 : ℝ)
  have hn_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn using by exact_mod_cast hn
  have hc_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) / b n := by
    filter_upwards [hbn_ge1, hn_ge1] with n hbn hn
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
  obtain ⟨c₀, hc₀, hdrift⟩ :=
    eventually_pos_lower_bound_jacksonEffectiveDrift hP₀ hc_pos hr_neg hr_lim
  let lam_m : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty lam
  let mu_m : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty mu
  let r_max : ℝ := max 1 (max lam_m mu_m)
  have hrates_ev : ∀ᶠ n in atTop,
      ∀ j : Fin K, (net n).arrRate (P n) j ≤ r_max ∧ (net n).servRate (P n) j ≤ r_max := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hlt1 : lam j < r_max := lt_of_lt_of_le
      (by dsimp [lam_m]; linarith [Finset.le_sup' lam (Finset.mem_univ j), hlam_pos j])
      ((le_max_left _ _).trans (le_max_right _ _))
    have hlt2 : mu j < r_max := lt_of_lt_of_le
      (by dsimp [mu_m]; linarith [Finset.le_sup' mu (Finset.mem_univ j), hmu_pos j])
      ((le_max_right _ _).trans (le_max_right _ _))
    exact ((tendsto_pi_nhds.mp hlam_lim j).eventually (ge_mem_nhds hlt1)).and
      ((tendsto_pi_nhds.mp hmu_lim j).eventually (ge_mem_nhds hlt2))
  have hbig_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ κ_b * b n * Real.sqrt (n : ℝ) := by
    filter_upwards [hb_top.eventually_ge_atTop (2 / κ_b), hn_ge1] with n hbn hn
    have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
    have h1 : 2 ≤ κ_b * b n := by
      have h := mul_le_mul_of_nonneg_left hbn hκ_b.le; rwa [mul_div_cancel₀ _ hκ_b.ne'] at h
    nlinarith
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, κ_b * (b n / Real.sqrt (n : ℝ)) ≤ 1 := by
    filter_upwards [hb_div.eventually (ge_mem_nhds (one_div_pos.mpr hκ_b))] with n hn
    have h := mul_le_mul_of_nonneg_left hn hκ_b.le; rwa [mul_one_div_cancel hκ_b.ne'] at h
  refine ⟨c₀, hc₀, r_max, le_max_left _ _, ?_⟩
  filter_upwards [hbn_ge1, hn_ge1, hrates_ev, hdrift, hbig_ev, hsmall_ev]
    with n hbn hn hrates hdr hbig hsmall
  refine ⟨hbn, hn, hrates, fun j ↦ ?_, hbig, hsmall⟩
  rw [hrouting n]
  have hw_pos : 0 < P₀.jacksonWeights j := hP₀.jacksonWeights_pos j
  have hdr_j : c₀ * b n / Real.sqrt (n : ℝ) ≤
      jacksonEffectiveDrift P₀ ((net n).arrRate (P n)) ((net n).servRate (P n)) j := by
    have h := hdr j; rwa [div_div_eq_mul_div] at h
  have hδ_le_inv : P₀.jacksonSlack ≤ (P₀.jacksonWeights j)⁻¹ := by
    rw [le_inv_comm₀ hδ_pos hw_pos]; exact hP₀.jacksonWeights_le_inv_jacksonSlack j
  calc P₀.jacksonSlack * c₀ * b n / Real.sqrt (n : ℝ)
      = P₀.jacksonSlack * (c₀ * b n / Real.sqrt (n : ℝ)) := by ring
    _ ≤ (P₀.jacksonWeights j)⁻¹ *
          jacksonEffectiveDrift P₀ ((net n).arrRate (P n)) ((net n).servRate (P n)) j :=
        mul_le_mul hδ_le_inv hdr_j (by positivity) (inv_nonneg.mpr hw_pos.le)
    _ = jacksonEffectiveDrift P₀ ((net n).arrRate (P n)) ((net n).servRate (P n)) j /
          P₀.jacksonWeights j := by rw [div_eq_inv_mul]

private lemma measureReal_Q_ge_le_of_md_bounds {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {P₀ : Matrix (Fin K) (Fin K) ℝ}
    (hrouting : net.routingMatrix P = P₀) {c₀ r_max b_val n_real x : ℝ}
    (hc₀ : 0 < c₀) (hx : 1 ≤ x) (hgood : IsGoodMDLevel net P P₀ c₀ r_max b_val n_real)
    {G D : ℕ → ℝ} (hG_sum : Summable G) (hD_sum : Summable D)
    (hpart : ∀ (m : ℕ) (Y : ℕ → Ω → ℝ), IsPrimInc net P Y → ∀ {N : ℕ} {a' : ℝ},
      (N : ℝ) ≤ (r_max * (P₀.jacksonSlack / c₀) + 2) * n_real *
        ((1 + P₀.jacksonSlack / 2) ^ m * x) →
      (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4)) / 2) * b_val * Real.sqrt n_real *
        ((1 + P₀.jacksonSlack / 2) ^ m * x) ≤ a' →
      P.real {ω | ∃ i ≤ N, a' ≤ ∑ r ∈ Finset.range i, Y r ω} ≤ G m)
    (hdel : ∀ (m : ℕ) (X₀ : Ω → ℝ≥0),
      ((∃ j, X₀ = net.arrGap j 0) ∨ (∃ l, X₀ = net.servGap l 0)) → ∀ {d : ℝ},
      (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4)) / (2 * r_max)) * b_val *
        Real.sqrt n_real * ((1 + P₀.jacksonSlack / 2) ^ m * x) ≤ d →
      P.real {ω | d < (X₀ ω : ℝ)} ≤ D m)
    (k : Fin K) :
    P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (b_val * Real.sqrt n_real)} ≤
      (4 * (K : ℝ) + 2 * (K : ℝ) ^ 2) * (∑' m : ℕ, G m) + 2 * (K : ℝ) * (∑' m : ℕ, D m) := by
  rcases hgood with ⟨hb, hn, hrates, hdrift, hbig, hsmall⟩
  have hP₀ : P₀.IsSubstochasticRouting := hrouting ▸ hnet.isSubstochasticRouting
  set δ : ℝ := P₀.jacksonSlack; set ρ : ℝ := 1 + δ / 2
  set κ_b : ℝ := δ ^ 3 / (6 * (4 * (K : ℝ) + 4))
  have hδ_pos : 0 < δ := hP₀.jacksonSlack_pos
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hset_eq : {ω | x ≤ (net.Q k 0 ω : ℝ) / (b_val * Real.sqrt n_real)} =
      {ω | b_val * Real.sqrt n_real * x ≤ (net.Q k 0 ω : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀ (mul_pos (by linarith : 0 < b_val) hsqrt_pos)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset_eq]
  set A_G : ℝ := 4 * (K : ℝ) + 2 * (K : ℝ) ^ 2
  let B : ℕ → ℝ := fun m ↦ A_G * G m + 2 * (K : ℝ) * D m
  have hB_sum : Summable B := (hG_sum.mul_left A_G).add (hD_sum.mul_left (2 * (K : ℝ)))
  have hstep : ∀ m : ℕ,
      P.real {ω | ((net.routingMatrix P).jacksonSlack ^ 2 / 6) *
          (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
          ((net.routingMatrix P).jacksonSlack * (b_val * Real.sqrt n_real * x)) ≤
          net.oscillation P
            (((net.routingMatrix P).jacksonSlack / (δ * c₀ * b_val / Real.sqrt n_real)) *
              (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
              ((net.routingMatrix P).jacksonSlack * (b_val * Real.sqrt n_real * x))).toNNReal ω} ≤
        B m := fun m ↦ by
    rw [hrouting]
    set S : ℝ := ρ ^ m * x
    have hS_ge1 : 1 ≤ S := by dsimp [S]; nlinarith [one_le_pow₀ (n := m) hρ_gt1.le]
    set a : ℝ := (δ ^ 2 / 6) * ρ ^ m * (δ * (b_val * Real.sqrt n_real * x))
    set T : ℝ≥0 := ((δ / (δ * c₀ * b_val / Real.sqrt n_real)) * ρ ^ m *
      (δ * (b_val * Real.sqrt n_real * x))).toNNReal
    set b_m : ℝ := a / (4 * (K : ℝ) + 4)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hbm_eq : b_m = κ_b * b_val * Real.sqrt n_real * S := by
      dsimp [b_m, a, S, κ_b]; field_simp [(show (4 * (K : ℝ) + 4) ≠ 0 by positivity)]
    have hT_coe : (T : ℝ) = (δ / c₀) * n_real * S := by
      have hval : (δ / (δ * c₀ * b_val / Real.sqrt n_real)) * ρ ^ m *
          (δ * (b_val * Real.sqrt n_real * x)) = (δ / c₀) * n_real * S := by
        dsimp [S]
        field_simp [hδ_pos.ne', hc₀.ne', (show b_val ≠ 0 by linarith), hsqrt_pos.ne']
        rw [Real.sq_sqrt (by linarith)]
      dsimp only [T]; rw [hval, Real.coe_toNNReal _ (by positivity)]
    have hbm_ge2 : 2 ≤ b_m := by rw [hbm_eq]; nlinarith
    have hbm_sub : (κ_b / 2) * b_val * Real.sqrt n_real * S ≤ b_m - 1 := by
      rw [show (κ_b / 2) * b_val * Real.sqrt n_real * S = b_m / 2 by rw [hbm_eq]; ring]; linarith
    have hbm_half : (κ_b / 2) * b_val * Real.sqrt n_real * S ≤ b_m / 2 := by rw [hbm_eq]; linarith
    have hbm_full : (κ_b / 2) * b_val * Real.sqrt n_real * S ≤ b_m := by
      rw [hbm_eq]; linarith [show 0 ≤ κ_b * b_val * Real.sqrt n_real * S by positivity]
    have hbm_le_nS : b_m ≤ n_real * S := by
      have h1 : b_m = (κ_b * (b_val / Real.sqrt n_real)) * (n_real * S) := by
        rw [hbm_eq]; field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt (by linarith)]
      rw [h1]; exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (one_mul _)
    have htb : ∀ {r : ℝ}, 0 < r → r ≤ r_max →
        ((⌈r * (T : ℝ) + b_m⌉₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (⌊r * (T : ℝ)⌋₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (⌊r * (T : ℝ) + b_m⌋₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (κ_b / (2 * r_max)) * b_val * Real.sqrt n_real * S ≤ b_m / (2 * r)) :=
      fun {r} hr hr_le ↦ by
        have hmain : r * (T : ℝ) + b_m + 1 ≤ (r_max * (δ / c₀) + 2) * n_real * S := by
          rw [hT_coe]
          have h1 := mul_le_mul_of_nonneg_right hr_le (by positivity : 0 ≤ (δ / c₀) * n_real * S)
          have h2 : (1 : ℝ) ≤ n_real * S := by nlinarith
          have h3 : (r_max * (δ / c₀) + 2) * n_real * S =
              r_max * ((δ / c₀) * n_real * S) + n_real * S + n_real * S := by ring
          linarith
        refine ⟨(Nat.ceil_lt_add_one (by positivity : 0 ≤ r * (T : ℝ) + b_m)).le.trans hmain,
          (Nat.floor_le (by positivity)).trans (by linarith [show 0 ≤ b_m by linarith]),
          (Nat.floor_le (by positivity)).trans (by linarith), ?_⟩
        rw [hbm_eq, show (κ_b / (2 * r_max)) * b_val * Real.sqrt n_real * S =
          (κ_b * b_val * Real.sqrt n_real * S) / (2 * r_max) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hosc := hnet.measureReal_oscillation_ge_le T ha_pos
    have hK : ∀ {f : Fin K → ℝ} {v : ℝ}, (∀ j, f j ≤ v) → ∑ j, f j ≤ (K : ℝ) * v := fun h ↦
      (Finset.sum_le_sum fun j _ ↦ h j).trans_eq (by simp)
    have hK2 : ∀ {f : Fin K → Fin K → ℝ} {v : ℝ}, (∀ l j, f l j ≤ v) →
        ∑ l, ∑ j, f l j ≤ (K : ℝ) ^ 2 * v := fun h ↦
      (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ h l j).trans_eq
        (by simp [sq, mul_assoc])
    have hT1 := hK fun j ↦
      hpart m _ (Or.inl ⟨j, Or.inl rfl⟩) (htb (hnet.arrRate_pos j) (hrates j).1).1 hbm_sub
    have hT2 := hK fun j ↦
      hdel m _ (Or.inl ⟨j, rfl⟩) (htb (hnet.arrRate_pos j) (hrates j).1).2.2.2
    have hT3 := hK fun j ↦
      hpart m _ (Or.inl ⟨j, Or.inr rfl⟩) (htb (hnet.arrRate_pos j) (hrates j).1).2.1 hbm_half
    have hT4 := hK fun l ↦ hpart m _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))
      (htb (hnet.servRate_pos l) (hrates l).2).1 hbm_sub
    have hT5 := hK fun l ↦
      hdel m _ (Or.inr ⟨l, rfl⟩) (htb (hnet.servRate_pos l) (hrates l).2).2.2.2
    have hT6 := hK fun l ↦ hpart m _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩))
      (htb (hnet.servRate_pos l) (hrates l).2).2.1 hbm_half
    have hT7 := hK2 fun l j ↦ hpart m _ (Or.inr (Or.inr ⟨l, j, Or.inl rfl⟩))
      (htb (hnet.servRate_pos l) (hrates l).2).2.2.1 hbm_full
    have hT8 := hK2 fun l j ↦ hpart m _ (Or.inr (Or.inr ⟨l, j, Or.inr rfl⟩))
      (htb (hnet.servRate_pos l) (hrates l).2).2.2.1 hbm_full
    dsimp only [B, A_G] at hosc ⊢; linarith
  refine (hnet.measureReal_Q_ge_le_tsum_oscillation k
    (by positivity : 0 < δ * c₀ * b_val / Real.sqrt n_real) hdrift
    (by positivity : 0 < b_val * Real.sqrt n_real * x) hB_sum hstep).trans_eq ?_
  dsimp only [B, A_G]
  rw [Summable.tsum_add (hG_sum.mul_left _) (hD_sum.mul_left _), tsum_mul_left, tsum_mul_left]

private lemma isProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} (hX : Measurable X) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma lintegral_map_inv_le_of_rate_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} (hX : Measurable X) (hmean_pos : 0 < ∫ ω, (X ω : ℝ) ∂P)
    (hmean_int : Integrable (fun ω ↦ (X ω : ℝ)) P)
    {r_max : ℝ} (hr_le : (∫ ω, (X ω : ℝ) ∂P)⁻¹ ≤ r_max) :
    (∫⁻ u, (u : ℝ≥0∞) ∂(P.map X))⁻¹ ≤ ENNReal.ofReal r_max := by
  have hmean_eq : ∫⁻ u, (u : ℝ≥0∞) ∂(P.map X) = ENNReal.ofReal (∫ ω, (X ω : ℝ) ∂P) := by
    rw [lintegral_map measurable_coe_nnreal_ennreal hX]
    simpa only [ENNReal.ofReal_coe_nnreal] using (ofReal_integral_eq_lintegral_ofReal hmean_int
      (ae_of_all _ fun ω ↦ NNReal.coe_nonneg (X ω))).symm
  rw [hmean_eq, ← ENNReal.ofReal_inv_of_pos hmean_pos]; exact ENNReal.ofReal_le_ofReal hr_le

private lemma lintegral_map_ofReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} (hX : Measurable X) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nn : ∀ t, 0 ≤ t → 0 ≤ ψ t) (hint : Integrable (fun ω ↦ ψ (X ω : ℝ)) P)
    {M : ℝ} (hM : ∫ ω, ψ (X ω : ℝ) ∂P ≤ M) :
    ∫⁻ u : ℝ≥0, ENNReal.ofReal (ψ (u : ℝ)) ∂(P.map X) ≤ ENNReal.ofReal M := by
  have hcomp : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (ψ (u : ℝ)) :=
    (hψ_meas.comp measurable_coe_nnreal_real).ennreal_ofReal
  rw [lintegral_map hcomp hX, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω ↦ hψ_nn _ (NNReal.coe_nonneg (X ω)))]
  exact ENNReal.ofReal_le_ofReal hM

private lemma arrGap_zero_lintegral_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} (hnet : IsStationarySubcriticalGJN net P)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (j : Fin K) :
    ∫⁻ ω, φ (net.arrGap j 0 ω : ℝ) ∂P =
      ∫⁻ t, φ t ∂(P.map (net.arrGap j 1)).equilibriumExcessLaw := by
  have hm : Measurable fun ω ↦ (net.arrGap j 0 ω : ℝ) :=
    measurable_coe_nnreal_real.comp (hnet.arrGap_meas j 0)
  rw [← (hnet.arrGap_zero_law j).map_eq, lintegral_map hφ hm]

private lemma primitive_even_moments {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_even : ∀ t, φ (-t) = φ t) (hφ_nn : ∀ t, 0 ≤ φ t) {M : ℝ}
    (harr : ∀ j, Integrable (fun ω ↦ φ (net.arrRate P j * (net.arrGap j 1 ω : ℝ) - 1)) P ∧
      ∫ ω, φ (net.arrRate P j * (net.arrGap j 1 ω : ℝ) - 1) ∂P ≤ M)
    (hserv : ∀ l, Integrable (fun ω ↦ φ (net.servRate P l * (net.servGap l 1 ω : ℝ) - 1)) P ∧
      ∫ ω, φ (net.servRate P l * (net.servGap l 1 ω : ℝ) - 1) ∂P ≤ M)
    (hroute : ∀ t, |t| ≤ 1 → φ t ≤ M) {Y : ℕ → Ω → ℝ} (hY_mem : IsPrimInc net P Y) :
    (∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧ (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ i, Integrable (fun ω ↦ φ (Y i ω)) P) ∧ (∀ i, ∫ ω, φ (Y i ω) ∂P ≤ M) := by
  have hneg : ∀ {Z W : Ω → ℝ}, (∀ ω, Z ω = -W ω) →
      (fun ω ↦ φ (Z ω)) = fun ω ↦ φ (W ω) := fun h ↦ by funext ω; rw [h ω, hφ_even]
  have hid : ∀ {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}, (∀ i, IdentDistrib (Z i) (Z 0) P P) →
      ((fun ω ↦ φ (Z 0 ω)) = fun ω ↦ φ (W ω)) →
      (Integrable (fun ω ↦ φ (W ω)) P ∧ ∫ ω, φ (W ω) ∂P ≤ M) →
      (∀ i, Integrable (fun ω ↦ φ (Z i ω)) P) ∧ (∀ i, ∫ ω, φ (Z i ω) ∂P ≤ M) :=
    fun hI h0 ⟨hi0, hm0⟩ ↦
      ⟨fun i ↦ ((hI i).comp hφ_meas).integrable_iff.mpr
          (by simpa only [Function.comp_def, h0] using hi0),
       fun i ↦ by
         have heq := ((hI i).comp hφ_meas).integral_eq
         simp only [Function.comp_def, h0] at heq; exact heq.trans_le hm0⟩
  have hrb : ∀ {Z : ℕ → Ω → ℝ}, (∀ i, Measurable (Z i)) → (∀ i ω, |Z i ω| ≤ 1) →
      (∀ i, Integrable (fun ω ↦ φ (Z i ω)) P) ∧ (∀ i, ∫ ω, φ (Z i ω) ∂P ≤ M) :=
    fun {Z} hZm hZ1 ↦ by
      have hi : ∀ i, Integrable (fun ω ↦ φ (Z i ω)) P := fun i ↦
        (integrable_const M).mono' (hφ_meas.comp (hZm i)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hroute _ (hZ1 i ω))
      refine ⟨hi, fun i ↦ ?_⟩
      have hle := integral_mono (hi i) (integrable_const M) fun ω ↦ hroute _ (hZ1 i ω)
      rwa [integral_const, probReal_univ, one_smul] at hle
  rcases hY_mem with ⟨j, hY⟩ | ⟨l, hY⟩ | ⟨l, j, hY⟩
  · have ⟨hi, hm⟩ := hid (hnet.identDistrib_arrIncPos j)
      (by funext ω; simp only [GeneralizedJacksonNetwork.arrIncPos_apply]) (harr j)
    rcases hY with rfl | rfl
    · exact ⟨hnet.measurable_arrIncNeg j, hnet.iIndepFun_arrIncNeg j, hnet.integral_arrIncNeg j,
        fun i ↦ by rw [hneg (net.arrIncNeg_eq_neg P j i)]; exact hi i,
        fun i ↦ by rw [hneg (net.arrIncNeg_eq_neg P j i)]; exact hm i⟩
    · exact ⟨hnet.measurable_arrIncPos j, hnet.iIndepFun_arrIncPos j,
        hnet.integral_arrIncPos j, hi, hm⟩
  · have ⟨hi, hm⟩ := hid (hnet.identDistrib_servIncPos l)
      (by funext ω; simp only [GeneralizedJacksonNetwork.servIncPos_apply]) (hserv l)
    rcases hY with rfl | rfl
    · exact ⟨hnet.measurable_servIncNeg l, hnet.iIndepFun_servIncNeg l, hnet.integral_servIncNeg l,
        fun i ↦ by rw [hneg (net.servIncNeg_eq_neg P l i)]; exact hi i,
        fun i ↦ by rw [hneg (net.servIncNeg_eq_neg P l i)]; exact hm i⟩
    · exact ⟨hnet.measurable_servIncPos l, hnet.iIndepFun_servIncPos l,
        hnet.integral_servIncPos l, hi, hm⟩
  · rcases hY with rfl | rfl
    · have ⟨hi, hm⟩ := hrb (hnet.measurable_routeIncPos l j) (hnet.abs_routeIncPos_le_one l j)
      exact ⟨hnet.measurable_routeIncPos l j, hnet.iIndepFun_routeIncPos l j,
        hnet.integral_routeIncPos l j, hi, hm⟩
    · have ⟨hi, hm⟩ := hrb (hnet.measurable_routeIncNeg l j) (hnet.abs_routeIncNeg_le_one l j)
      exact ⟨hnet.measurable_routeIncNeg l j, hnet.iIndepFun_routeIncNeg l j,
        hnet.integral_routeIncNeg l j, hi, hm⟩

end MDSetup

section Part3a

private lemma affine_rpow_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} (hX : Measurable X)
    {r r_max p M₀ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ r_max) (hp : 2 ≤ p)
    (hint : Integrable (fun ω ↦ (X ω : ℝ) ^ p) P) (hM : ∫ ω, (X ω : ℝ) ^ p ∂P ≤ M₀) :
    Integrable (fun ω ↦ |r * (X ω : ℝ) - 1| ^ p) P ∧
      ∫ ω, |r * (X ω : ℝ) - 1| ^ p ∂P ≤ 2 ^ p * (r_max ^ p * M₀ + 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hr_max0 : 0 ≤ r_max := hr0.trans hr
  have hmeas : Measurable fun ω ↦ |r * (X ω : ℝ) - 1| ^ p :=
    (continuous_abs.measurable.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp hX)).sub measurable_const)).pow_const
      p
  have hdom_int : Integrable (fun ω ↦ 2 ^ p * (r_max ^ p * (X ω : ℝ) ^ p + 1)) P :=
    ((hint.const_mul (r_max ^ p)).fun_add (integrable_const 1)).const_mul (2 ^ p)
  have hpt : ∀ ω, |r * (X ω : ℝ) - 1| ^ p ≤ 2 ^ p * (r_max ^ p * (X ω : ℝ) ^ p + 1) := fun ω ↦ by
    have hX_nn := NNReal.coe_nonneg (X ω)
    calc |r * (X ω : ℝ) - 1| ^ p ≤ (r_max * (X ω : ℝ) + 1) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_mul_sub_one_le hr0 hr hX_nn) hp0
      _ ≤ 2 ^ p * ((r_max * (X ω : ℝ)) ^ p + (1 : ℝ) ^ p) :=
          add_rpow_le_two_rpow_mul (mul_nonneg hr_max0 hX_nn) zero_le_one hp0
      _ = 2 ^ p * (r_max ^ p * (X ω : ℝ) ^ p + 1) := by
          rw [Real.mul_rpow hr_max0 hX_nn, Real.one_rpow]
  have hint_abs : Integrable (fun ω ↦ |r * (X ω : ℝ) - 1| ^ p) P :=
    hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hpt ω)
  refine ⟨hint_abs, ?_⟩
  have hmono := integral_mono hint_abs hdom_int hpt
  rw [integral_const_mul, integral_add (hint.const_mul _) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p)); gcongr

private lemma part3a_initDelay_step {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {ε r_max M₀ M_d κ b_val n_real ρ x d : ℝ} {m : ℕ}
    (hε : 0 < ε) (hr_max1 : 1 ≤ r_max) (hM₀1 : 1 ≤ M₀) (hMd_eq : M_d = 1 + M₀ + r_max * M₀)
    (hκ : 0 < κ) (hb : 1 ≤ b_val) (hn : 1 ≤ n_real) (hx : 1 ≤ x) (hρ : 1 < ρ)
    (hrates : ∀ j, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max)
    (hmom : HasGapMoments net P (fun t ↦ t ^ (2 + ε)) M₀)
    {X₀ : Ω → ℝ≥0} (hX₀ : (∃ j, X₀ = net.arrGap j 0) ∨ (∃ l, X₀ = net.servGap l 0))
    (hd : κ * b_val * Real.sqrt n_real * (ρ ^ m * x) ≤ d) :
    P.real {ω | d < (X₀ ω : ℝ)} ≤
      (M_d / κ ^ (1 + ε)) * n_real ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹ := by
  rcases hmom with ⟨hxi_int, hxi_M₀, heta_int, heta_M₀⟩
  have hψp : Measurable fun t : ℝ ↦ t ^ (2 + ε) := measurable_id.pow_const (2 + ε)
  have heq_bd : ∀ {X : Ω → ℝ≥0}, Measurable X → (0 < ∫ ω, (X ω : ℝ) ∂P) →
      Integrable (fun ω ↦ (X ω : ℝ)) P → (∫ ω, (X ω : ℝ) ∂P)⁻¹ ≤ r_max →
      Integrable (fun ω ↦ (X ω : ℝ) ^ (2 + ε)) P → (∫ ω, (X ω : ℝ) ^ (2 + ε) ∂P ≤ M₀) →
      ∫⁻ t, ENNReal.ofReal (t ^ (1 + ε)) ∂(P.map X).equilibriumExcessLaw ≤
        ENNReal.ofReal (r_max * M₀) := fun {X} hX hpos hint1 hr hintp hMp ↦ by
    have _ := isProb_map (P := P) hX
    rw [Measure.lintegral_rpow_equilibriumExcessLaw (P.map X) (by linarith),
      show 1 + ε + 1 = 2 + ε by ring]
    have hinv := lintegral_map_inv_le_of_rate_le hX hpos hint1 hr
    have hqinv : (ENNReal.ofReal (2 + ε))⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact ENNReal.one_le_ofReal.mpr (by linarith)
    have hmom' := lintegral_map_ofReal_le hX hψp (fun _ ht ↦ Real.rpow_nonneg ht _) hintp hMp
    calc (∫⁻ u, (u : ℝ≥0∞) ∂(P.map X))⁻¹ *
          ((ENNReal.ofReal (2 + ε))⁻¹ * ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (2 + ε)) ∂(P.map X))
        ≤ ENNReal.ofReal r_max * (1 * ENNReal.ofReal M₀) := by gcongr
      _ = ENNReal.ofReal (r_max * M₀) := by rw [one_mul, ← ENNReal.ofReal_mul (by linarith)]
  have hX₀_bd : Measurable X₀ ∧ ∫⁻ ω, ENNReal.ofReal ((X₀ ω : ℝ) ^ (1 + ε)) ∂P ≤
      ENNReal.ofReal M_d := by
    rw [hMd_eq]
    rcases hX₀ with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨hnet.arrGap_meas j 0, ?_⟩
      have hφ : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 + ε)) :=
        (measurable_id.pow_const (1 + ε)).ennreal_ofReal
      rw [arrGap_zero_lintegral_eq hnet hφ j]
      exact (heq_bd (hnet.arrGap_meas j 1) (hnet.arrGap_mean_pos j) (hnet.arrGap_mean_int j)
        (by simpa only [GeneralizedJacksonNetwork.arrRate_def] using (hrates j).1)
        (hxi_int j) (hxi_M₀ j)).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine ⟨hnet.servGap_meas l 0, ?_⟩
      have hFp := isProb_map (P := P) (hnet.servGap_meas l 1)
      have h1 := Measure.lintegral_rpow_le_of_tail_le_add_equilibriumExcessLaw
        (hnet.servGap_meas l 0) (by linarith : 0 < 1 + ε)
        (fun x hx ↦ hnet.measure_servGap_zero_gt_le l hx)
      have hmomF := lintegral_map_ofReal_le (hnet.servGap_meas l 1) hψp
        (fun _ ht ↦ Real.rpow_nonneg ht _) (heta_int l) (heta_M₀ l)
      have hterm1 : ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (1 + ε)) ∂(P.map (net.servGap l 1)) ≤
          ENNReal.ofReal (1 + M₀) := by
        have hpt : ∀ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (1 + ε)) ≤
            1 + ENNReal.ofReal ((u : ℝ) ^ (2 + ε)) := fun u ↦ by
          have hu := NNReal.coe_nonneg u
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hu (2 + ε))]
          exact ENNReal.ofReal_le_ofReal (rpow_le_one_add_rpow hu (by linarith) (by linarith))
        calc ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (1 + ε)) ∂(P.map (net.servGap l 1))
            ≤ ∫⁻ u : ℝ≥0, (1 + ENNReal.ofReal ((u : ℝ) ^ (2 + ε))) ∂(P.map (net.servGap l 1)) :=
              lintegral_mono hpt
          _ = 1 + ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (2 + ε)) ∂(P.map (net.servGap l 1)) := by
              rw [lintegral_add_left measurable_const, lintegral_one, hFp.measure_univ]
          _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M₀ := by rw [ENNReal.ofReal_one]; gcongr
          _ = ENNReal.ofReal (1 + M₀) := (ENNReal.ofReal_add zero_le_one (by linarith)).symm
      have hterm2 := heq_bd (hnet.servGap_meas l 1) (hnet.servGap_mean_pos l)
        (hnet.servGap_mean_int l)
        (by simpa only [GeneralizedJacksonNetwork.servRate_def] using (hrates l).2)
        (heta_int l) (heta_M₀ l)
      exact h1.trans ((add_le_add hterm1 hterm2).trans_eq
        (ENNReal.ofReal_add (by linarith) (by positivity)).symm)
  have hMd_nn : 0 ≤ M_d := by rw [hMd_eq]; positivity
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hφm : Measurable fun t : ℝ ↦ t ^ (1 + ε) := measurable_id.pow_const (1 + ε)
  have hmk := init_delay_markov hX₀_bd.1 hφm
    (fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by linarith))
    hMd_nn hd_pos (Real.rpow_pos_of_pos hd_pos _) hX₀_bd.2
  have hb_q : 1 ≤ b_val ^ (1 + ε) := Real.one_le_rpow hb (by linarith)
  have hn_q : n_real ^ (ε / 2) ≤ (Real.sqrt n_real) ^ (1 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hS_q : (ρ ^ m) ^ (1 + ε) ≤ (ρ ^ m * x) ^ (1 + ε) :=
    Real.rpow_le_rpow (pow_nonneg (by linarith) m)
      (le_mul_of_one_le_right (pow_nonneg (by linarith) m) hx) (by linarith)
  have hprod : (κ * b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ (1 + ε) =
      κ ^ (1 + ε) * b_val ^ (1 + ε) * (Real.sqrt n_real) ^ (1 + ε) * (ρ ^ m * x) ^ (1 + ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hsqrt_pos.le, Real.mul_rpow hκ.le (by linarith)]
  have hden : κ ^ (1 + ε) * n_real ^ (ε / 2) * (ρ ^ m) ^ (1 + ε) ≤ d ^ (1 + ε) :=
    calc κ ^ (1 + ε) * n_real ^ (ε / 2) * (ρ ^ m) ^ (1 + ε)
        = κ ^ (1 + ε) * 1 * n_real ^ (ε / 2) * (ρ ^ m) ^ (1 + ε) := by ring
      _ ≤ κ ^ (1 + ε) * b_val ^ (1 + ε) * (Real.sqrt n_real) ^ (1 + ε) * (ρ ^ m * x) ^ (1 + ε) :=
          by gcongr
      _ = (κ * b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ (1 + ε) := hprod.symm
      _ ≤ d ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hd (by linarith)
  calc P.real {ω | d < (X₀ ω : ℝ)} ≤ M_d / d ^ (1 + ε) := hmk
    _ ≤ M_d / (κ ^ (1 + ε) * n_real ^ (ε / 2) * (ρ ^ m) ^ (1 + ε)) :=
        div_le_div_of_nonneg_left hMd_nn (by positivity) hden
    _ = (M_d / κ ^ (1 + ε)) * n_real ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹ := by
        rw [Real.rpow_neg (by linarith), div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring

private lemma part3a_partialSum_step {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {ε r_max M₀ M_p C_N κ c₁ C_pow1 b_val n_real ρ x : ℝ}
    {m N : ℕ} {a' : ℝ} {Y : ℕ → Ω → ℝ} (hε : 0 < ε) (hCN : 0 < C_N) (hκ : 0 < κ)
    (hMp_eq : M_p = 2 ^ (2 + ε) * (r_max ^ (2 + ε) * M₀ + 1)) (hMp_ge1 : 1 ≤ M_p)
    (hc₁ : c₁ = 3 * κ ^ 2 / (16 * ((Real.exp (2 + ε) - 1 - (2 + ε)) / (2 + ε) ^ 2) *
      C_N * (1 + M_p)))
    (hCpow : C_pow1 = 2 * (4 : ℝ) ^ (2 + ε) * C_N * M_p / κ ^ (2 + ε))
    (hCpow_pos : 0 < C_pow1) (hb : 1 ≤ b_val) (hn : 1 ≤ n_real) (hx : 1 ≤ x) (hρ : 1 < ρ)
    (hrates : ∀ j, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max)
    (hmom : HasGapMoments net P (fun t ↦ t ^ (2 + ε)) M₀)
    (hY_mem : IsPrimInc net P Y) (hN : (N : ℝ) ≤ C_N * n_real * (ρ ^ m * x))
    (ha' : κ * b_val * Real.sqrt n_real * (ρ ^ m * x) ≤ a') :
    P.real {ω | ∃ i ≤ N, a' ≤ ∑ r ∈ Finset.range i, Y r ω} ≤
      Real.exp (-(c₁ * b_val ^ 2 * x) * ρ ^ m) +
        C_pow1 * n_real ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹ := by
  rcases hmom with ⟨hxi_int, hxi_M₀, heta_int, heta_M₀⟩
  obtain ⟨hYm, hind, hmean, hint_Y, hMp_Y⟩ := primitive_even_moments hnet
    (continuous_abs.measurable.pow_const (2 + ε)) (fun t ↦ by simp)
    (fun t ↦ Real.rpow_nonneg (abs_nonneg t) _)
    (fun j ↦ hMp_eq ▸ affine_rpow_moment_bound (hnet.arrGap_meas j 1)
      (hnet.arrRate_pos j).le (hrates j).1 (by linarith) (hxi_int j) (hxi_M₀ j))
    (fun l ↦ hMp_eq ▸ affine_rpow_moment_bound (hnet.servGap_meas l 1)
      (hnet.servRate_pos l).le (hrates l).2 (by linarith) (heta_int l) (heta_M₀ l))
    (fun t ht ↦ (Real.rpow_le_one (abs_nonneg t) ht (by linarith)).trans hMp_ge1) hY_mem
  have hV_Y : ∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ 1 + M_p := fun i ↦ by
    have hsq : Integrable (fun ω ↦ Y i ω ^ 2) P :=
      ((integrable_const (1 : ℝ)).fun_add (hint_Y i)).mono'
        ((hYm i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_one_add_abs_rpow (by linarith) _)
    have hle := integral_mono hsq ((integrable_const (1 : ℝ)).fun_add (hint_Y i))
      fun ω ↦ sq_le_one_add_abs_rpow (by linarith) (Y i ω)
    rw [integral_add (integrable_const 1) (hint_Y i), integral_const, probReal_univ,
      one_smul] at hle
    linarith [hMp_Y i]
  set p : ℝ := 2 + ε; set K_p : ℝ := (Real.exp p - 1 - p) / p ^ 2; set S : ℝ := ρ ^ m * x
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hS1 : 1 ≤ S := by dsimp [S]; nlinarith [one_le_pow₀ (n := m) hρ.le]
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hK_pos : 0 < K_p := fukNagaev_const_pos hp_pos
  have hfn := measureReal_exists_partialSum_ge_le_fukNagaev hYm hind (by linarith) hint_Y hmean N
    (lt_of_lt_of_le (by positivity) ha')
  set V_N : ℝ := ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂P
  set M_pN : ℝ := ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ p ∂P
  have hMpN_le : M_pN ≤ C_N * M_p * n_real * S :=
    ((Finset.sum_le_sum fun j _ ↦ hMp_Y j).trans_eq (by simp)).trans
      ((mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ M_p)).trans_eq (by ring))
  have hVN_le : V_N ≤ C_N * (1 + M_p) * n_real * S :=
    ((Finset.sum_le_sum fun j _ ↦ hV_Y j).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ 1 + M_p)).trans_eq (by ring))
  have hpow_part : 2 * (4 : ℝ) ^ p * M_pN / a' ^ p ≤
      C_pow1 * n_real ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹ := by
    have hS_inv : (S ^ (1 + ε))⁻¹ ≤ ((ρ ^ m) ^ (1 + ε))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (pow_pos (by linarith : 0 < ρ) m) _)
        (Real.rpow_le_rpow (pow_nonneg (by linarith) m)
          (le_mul_of_one_le_right (pow_nonneg (by linarith) m) hx) (by linarith))
    have ha_pow : κ ^ p * (n_real * n_real ^ (ε / 2)) * (S * S ^ (1 + ε)) ≤ a' ^ p := by
      have hb_p : 1 ≤ b_val ^ p := Real.one_le_rpow hb hp_pos.le
      have hsqrt_p : (Real.sqrt n_real) ^ p = n_real * n_real ^ (ε / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
          show (1 / 2 : ℝ) * p = 1 + ε / 2 by dsimp [p]; ring,
          Real.rpow_add (by linarith), Real.rpow_one]
      have hS_p : S ^ p = S * S ^ (1 + ε) := by
        rw [show p = 1 + (1 + ε) by dsimp [p]; ring, Real.rpow_add (by linarith), Real.rpow_one]
      have hprod : (κ * b_val * Real.sqrt n_real * S) ^ p =
          κ ^ p * b_val ^ p * (Real.sqrt n_real) ^ p * S ^ p := by
        rw [Real.mul_rpow (by positivity) (by linarith),
          Real.mul_rpow (by positivity) hsqrt_pos.le, Real.mul_rpow hκ.le (by linarith)]
      calc κ ^ p * (n_real * n_real ^ (ε / 2)) * (S * S ^ (1 + ε))
          = κ ^ p * 1 * (Real.sqrt n_real) ^ p * S ^ p := by rw [hsqrt_p, hS_p]; ring
        _ ≤ κ ^ p * b_val ^ p * (Real.sqrt n_real) ^ p * S ^ p := by gcongr
        _ = (κ * b_val * Real.sqrt n_real * S) ^ p := hprod.symm
        _ ≤ a' ^ p := Real.rpow_le_rpow (by positivity) ha' hp_pos.le
    calc 2 * (4 : ℝ) ^ p * M_pN / a' ^ p
        ≤ 2 * (4 : ℝ) ^ p * (C_N * M_p * n_real * S) /
            (κ ^ p * (n_real * n_real ^ (ε / 2)) * (S * S ^ (1 + ε))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMpN_le (by positivity))
            (by positivity) ha_pow
      _ = C_pow1 * n_real ^ (-(ε / 2)) * (S ^ (1 + ε))⁻¹ := by
          rw [hCpow, Real.rpow_neg (by linarith)]
          field_simp [(Real.rpow_pos_of_pos hκ p).ne', (show n_real ≠ 0 by linarith),
            (Real.rpow_pos_of_pos (by linarith : 0 < n_real) (ε / 2)).ne',
            (show S ≠ 0 by linarith), (Real.rpow_pos_of_pos (by linarith : 0 < S) (1 + ε)).ne']
      _ ≤ C_pow1 * n_real ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹ :=
          mul_le_mul_of_nonneg_left hS_inv (by positivity)
  have hgauss_part : (if V_N = 0 then 0 else Real.exp (-3 * a' ^ 2 / (16 * K_p * V_N))) ≤
      Real.exp (-(c₁ * b_val ^ 2 * x) * ρ ^ m) := by
    have hVN_nn : 0 ≤ V_N := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y j ω)
    have hg := md_gaussian_term_le (c_num := 3) (V := 16 * K_p * V_N)
      (C_V := 16 * K_p * C_N * (1 + M_p)) (by norm_num) hκ (by linarith) (by linarith)
      (by linarith) (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_left hVN_le (by positivity : 0 ≤ 16 * K_p)).trans_eq (by ring)) ha'
    have hcond : (V_N = 0) ↔ (16 * K_p * V_N = 0) := by
      simp [mul_eq_zero, (by positivity : (16 * K_p) ≠ 0)]
    rw [if_congr hcond rfl rfl]
    exact hg.trans_eq (by rw [hc₁]; congr 1; dsimp [S]; ring)
  exact hfn.trans ((add_le_add hpow_part hgauss_part).trans_eq (add_comm _ _))

private lemma part3a_eventually_bound {K : ℕ} [NeZero K] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ} (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {b : ℕ → ℝ} {ε c₀ r_max M₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) (hr_max1 : 1 ≤ r_max)
    (hM₀1 : 1 ≤ M₀)
    (hev : ∀ᶠ n in atTop, IsGoodMDLevel (net n) (P n) P₀ c₀ r_max (b n) (n : ℝ))
    (hmom : ∀ n, HasGapMoments (net n) (P n) (fun t ↦ t ^ (2 + ε)) M₀) (k : Fin K) :
    ∃ c₁ > 0, ∃ C_G > 0, ∃ C_P > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ᶠ n in atTop,
      (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / (b n * Real.sqrt (n : ℝ))} ≤
        C_G * Real.exp (-c₁ * (b n) ^ 2 * x) + C_P * (n : ℝ) ^ (-(ε / 2)) := by
  have hP₀ : P₀.IsSubstochasticRouting := hrouting 0 ▸ (hnet 0).isSubstochasticRouting
  have hδ_pos : 0 < P₀.jacksonSlack := hP₀.jacksonSlack_pos
  let ρ : ℝ := 1 + P₀.jacksonSlack / 2
  let κ_b : ℝ := P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))
  let C_N : ℝ := r_max * (P₀.jacksonSlack / c₀) + 2
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  obtain ⟨M_p, hMp_eq⟩ : ∃ x : ℝ, x = 2 ^ (2 + ε) * (r_max ^ (2 + ε) * M₀ + 1) := ⟨_, rfl⟩
  obtain ⟨M_d, hMd_eq⟩ : ∃ x : ℝ, x = 1 + M₀ + r_max * M₀ := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁_eq⟩ : ∃ x : ℝ, x = 3 * (κ_b / 2) ^ 2 /
      (16 * ((Real.exp (2 + ε) - 1 - (2 + ε)) / (2 + ε) ^ 2) * C_N * (1 + M_p)) := ⟨_, rfl⟩
  obtain ⟨C_pow1, hCpow_eq⟩ : ∃ x : ℝ,
      x = 2 * (4 : ℝ) ^ (2 + ε) * C_N * M_p / (κ_b / 2) ^ (2 + ε) := ⟨_, rfl⟩
  obtain ⟨C_del, hCdel_eq⟩ : ∃ x : ℝ, x = M_d / (κ_b / (2 * r_max)) ^ (1 + ε) := ⟨_, rfl⟩
  obtain ⟨A_G, hAG_eq⟩ : ∃ x : ℝ, x = 4 * (K : ℝ) + 2 * (K : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C_P, hCP_eq⟩ : ∃ x : ℝ,
      x = (A_G * C_pow1 + 2 * (K : ℝ) * C_del) * (1 - ρ ^ (-(1 + ε)))⁻¹ := ⟨_, rfl⟩
  have hK_pos := fukNagaev_const_pos (by linarith : 0 < 2 + ε)
  have hMp_ge1 : 1 ≤ M_p := by
    rw [hMp_eq]
    have h2 : (1 : ℝ) ≤ r_max ^ (2 + ε) * M₀ + 1 := by
      have : 0 ≤ r_max ^ (2 + ε) * M₀ := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith)) h2
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hκ_b : 0 < κ_b := by dsimp [κ_b]; positivity
  have hCN : 0 < C_N := by dsimp [C_N]; positivity
  have hMd_pos : 0 < M_d := by rw [hMd_eq]; positivity
  have hc₁ : 0 < c₁ := by rw [hc₁_eq]; positivity
  have hCpow_pos : 0 < C_pow1 := by rw [hCpow_eq]; positivity
  have hCdel_pos : 0 < C_del := by rw [hCdel_eq]; positivity
  have hAG_pos : 0 < A_G := by rw [hAG_eq]; positivity
  have hCP_pos : 0 < C_P := by
    rw [hCP_eq]
    have hlt1 : ρ ^ (-(1 + ε)) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hρ_gt1 (by linarith))
    exact mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hlt1))
  obtain ⟨hsum_pow, htsum_pow⟩ := summable_and_tsum_inv_pow_rpow hρ_gt1 (by linarith : 0 < 1 + ε)
  refine ⟨c₁, hc₁, 2 * A_G, by positivity, C_P, hCP_pos, max 1 (Real.log 2 / (c₁ * (ρ - 1))),
    fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_log := log2_div_le_of_div hρ_gt1 hc₁ ((le_max_right _ _).trans hx)
  filter_upwards [hev] with n hgood
  have ⟨hbn, hn, hrates, _, _, _⟩ := hgood
  obtain ⟨hsum_g, htsum_g⟩ := summable_and_tsum_exp_neg_mul_pow_le hρ_gt1
    (log2_div_le_mul_sq hc₁ (by linarith) hbn hx_log)
  let G : ℕ → ℝ := fun m ↦ Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m) +
    C_pow1 * (n : ℝ) ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹
  let D : ℕ → ℝ := fun m ↦ C_del * (n : ℝ) ^ (-(ε / 2)) * ((ρ ^ m) ^ (1 + ε))⁻¹
  refine (measureReal_Q_ge_le_of_md_bounds (G := G) (D := D) (hnet n) (hrouting n) hc₀ hx1 hgood
    (hsum_g.add (hsum_pow.mul_left _)) (hsum_pow.mul_left _)
    (fun m Y hY_mem {N} {a'} hN ha' ↦ part3a_partialSum_step (hnet n) hε hCN (by positivity)
      hMp_eq hMp_ge1 hc₁_eq hCpow_eq hCpow_pos hbn hn hx1 hρ_gt1 hrates (hmom n) hY_mem hN ha')
    (fun m X₀ hX₀ {d} hd ↦ by
      simpa only [D, hCdel_eq] using part3a_initDelay_step (hnet n) hε hr_max1 hM₀1 hMd_eq
        (by positivity) hbn hn hx1 hρ_gt1 hrates (hmom n) hX₀ hd) k).trans ?_
  have hGt : ∑' m : ℕ, G m = (∑' m : ℕ, Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m)) +
      C_pow1 * (n : ℝ) ^ (-(ε / 2)) * (1 - ρ ^ (-(1 + ε)))⁻¹ := by
    dsimp only [G]; rw [Summable.tsum_add hsum_g (hsum_pow.mul_left _), tsum_mul_left, htsum_pow]
  have hDt : ∑' m : ℕ, D m = C_del * (n : ℝ) ^ (-(ε / 2)) * (1 - ρ ^ (-(1 + ε)))⁻¹ := by
    dsimp only [D]; rw [tsum_mul_left, htsum_pow]
  rw [← hAG_eq, hGt, hDt]
  calc A_G * ((∑' m : ℕ, Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m)) +
          C_pow1 * (n : ℝ) ^ (-(ε / 2)) * (1 - ρ ^ (-(1 + ε)))⁻¹) +
        2 * (K : ℝ) * (C_del * (n : ℝ) ^ (-(ε / 2)) * (1 - ρ ^ (-(1 + ε)))⁻¹)
      = A_G * (∑' m : ℕ, Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m)) +
          C_P * (n : ℝ) ^ (-(ε / 2)) := by rw [hCP_eq]; ring
    _ ≤ A_G * (2 * Real.exp (-(c₁ * (b n) ^ 2 * x))) + C_P * (n : ℝ) ^ (-(ε / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left htsum_g hAG_pos.le) le_rfl
    _ = (2 * A_G) * Real.exp (-c₁ * (b n) ^ 2 * x) + C_P * (n : ℝ) ^ (-(ε / 2)) := by
        rw [show -(c₁ * (b n) ^ 2 * x) = -c₁ * (b n) ^ 2 * x by ring]; ring

/-- **Moderate-deviation exponential tightness under polynomial moments**: for a sequence of
stationary subcritical generalised Jackson networks in moderate-deviation critical loading
$\frac{\sqrt{n}}{b_n}(\lambda_n - (I - P_0^\top)\mu_n) \to r < 0$ with $b_n \to \infty$,
$b_n / \sqrt{n} \to 0$, uniformly bounded $(2+\varepsilon)$-th moments of generic interarrival and
service times ($\varepsilon > 0$), and $\sqrt{\ln n} / b_n \to \infty$,
$$\lim_{x \to \infty} \limsup_{n \to \infty}
  \mathbf{P}_n\!\left(\frac{Q_{n,k}(0)}{b_n \sqrt{n}} \ge x\right)^{1 / b_n^2} = 0.$$ -/
theorem theorem_tight_part3a {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ}
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_div : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n : ℝ) / b n) •
        ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n))) atTop (𝓝 r))
    {ε : ℝ} (hε : 0 < ε)
    (hxi_int : ∀ n k, Integrable (fun ω ↦ ((net n).arrGap k 1 ω : ℝ) ^ (2 + ε)) (P n))
    (hxi_sup : ∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).arrGap k 1 ω : ℝ) ^ (2 + ε) ∂(P n) ≤ M)
    (heta_int : ∀ n k, Integrable (fun ω ↦ ((net n).servGap k 1 ω : ℝ) ^ (2 + ε)) (P n))
    (heta_sup : ∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).servGap k 1 ω : ℝ) ^ (2 + ε) ∂(P n) ≤ M)
    (hlog : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / b n) atTop atTop)
    (k : Fin K) :
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / (b n * Real.sqrt (n : ℝ))}) ^
          ((b n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  have _ : NeZero K := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2).ne'⟩
  have hP₀ : P₀.IsSubstochasticRouting := hrouting 0 ▸ (hnet 0).isSubstochasticRouting
  obtain ⟨c₀, hc₀, r_max, hr_max1, hev⟩ :=
    exists_md_network_params hP₀ hrouting hlam_pos hmu_pos hlam_lim hmu_lim
      hb_top hb_div hr_neg hr_lim
  obtain ⟨M₀, hM₀1, hxi_M₀, heta_M₀⟩ := exists_uniform_moment_bound hxi_sup heta_sup
  obtain ⟨c₁, hc₁, C_G, hCG, C_P, hCP, x₀, hbound⟩ := part3a_eventually_bound hnet hrouting
    hε hc₀ hr_max1 hM₀1 hev (fun n ↦ ⟨hxi_int n, hxi_M₀ n, heta_int n, heta_M₀ n⟩) k
  have herr_lim : Tendsto (fun n : ℕ ↦ (C_P * (n : ℝ) ^ (-(ε / 2))) ^ ((b n) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦
        Real.exp (-(ε / 2) * (Real.sqrt (Real.log (n : ℝ)) / b n) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog))
    have hmul_lim : Tendsto (fun n : ℕ ↦ C_P ^ ((b n) ^ 2)⁻¹ *
        Real.exp (-(ε / 2) * (Real.sqrt (Real.log (n : ℝ)) / b n) ^ 2)) atTop (𝓝 0) := by
      simpa only [one_mul, mul_zero] using (tendsto_const_rpow_inv_sq_one hCP hb_top).mul hexp_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ), hb_top.eventually_gt_atTop (0 : ℝ)] with n hn hbn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [Real.mul_rpow hCP.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
    congr 2; rw [div_pow, Real.sq_sqrt (Real.log_pos hn_gt1).le]; field_simp [hbn.ne']
  exact tendsto_limsup_rpow_inv_sq_zero hc₁ hCG (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_le_one) hb_top
    (fun n ↦ mul_nonneg hCP.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) herr_lim hbound

end Part3a

section Part3b

private lemma affine_stretchedExp_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} (hX : Measurable X)
    {r r_max α β M₀ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ r_max) (hr_max1 : 1 ≤ r_max)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hint : Integrable (fun ω ↦ Real.exp (α * (X ω : ℝ) ^ β)) P)
    (hM : ∫ ω, Real.exp (α * (X ω : ℝ) ^ β) ∂P ≤ M₀) :
    Integrable (fun ω ↦ Real.exp ((α / r_max ^ β) * |r * (X ω : ℝ) - 1| ^ β)) P ∧
      ∫ ω, Real.exp ((α / r_max ^ β) * |r * (X ω : ℝ) - 1| ^ β) ∂P ≤
        Real.exp (α / r_max ^ β) * M₀ := by
  set α' : ℝ := α / r_max ^ β
  have hr_max_pos : 0 < r_max := by linarith
  have hα'_pos : 0 < α' := div_pos hα (Real.rpow_pos_of_pos hr_max_pos β)
  have hmeas : Measurable fun ω ↦ Real.exp (α' * |r * (X ω : ℝ) - 1| ^ β) :=
    ((((continuous_abs.measurable.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp hX)).sub measurable_const)).pow_const
      β).const_mul α').exp)
  have hdom_int : Integrable (fun ω ↦ Real.exp α' * Real.exp (α * (X ω : ℝ) ^ β)) P :=
    hint.const_mul (Real.exp α')
  have hpt : ∀ ω, Real.exp (α' * |r * (X ω : ℝ) - 1| ^ β) ≤
      Real.exp α' * Real.exp (α * (X ω : ℝ) ^ β) := fun ω ↦ by
    have hX_nn := NNReal.coe_nonneg (X ω)
    have hrpow : |r * (X ω : ℝ) - 1| ^ β ≤ r_max ^ β * (X ω : ℝ) ^ β + 1 := by
      calc |r * (X ω : ℝ) - 1| ^ β ≤ (r_max * (X ω : ℝ) + 1) ^ β :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_mul_sub_one_le hr0 hr hX_nn) hβ0.le
        _ ≤ (r_max * (X ω : ℝ)) ^ β + (1 : ℝ) ^ β :=
            rpow_add_le_of_le_one (mul_nonneg hr_max_pos.le hX_nn) zero_le_one hβ0 hβ1
        _ = r_max ^ β * (X ω : ℝ) ^ β + 1 := by
            rw [Real.mul_rpow hr_max_pos.le hX_nn, Real.one_rpow]
    have hmul : α' * |r * (X ω : ℝ) - 1| ^ β ≤ α' + α * (X ω : ℝ) ^ β := by
      have h := mul_le_mul_of_nonneg_left hrpow hα'_pos.le
      have hsimp : α' * (r_max ^ β * (X ω : ℝ) ^ β + 1) = α' + α * (X ω : ℝ) ^ β := by
        dsimp [α']; field_simp [(Real.rpow_pos_of_pos hr_max_pos β).ne']; ring
      linarith
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hmul
  have hint_exp : Integrable (fun ω ↦ Real.exp (α' * |r * (X ω : ℝ) - 1| ^ β)) P :=
    hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hint_exp, ?_⟩
  have hmono := integral_mono hint_exp hdom_int hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le)

private lemma part3b_initDelay_step {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {α β r_max M₀ M_d κ c₃ b_val n_real ρ x d : ℝ} {m : ℕ}
    (hα : 0 < α) (hβ0 : 0 < β) (hr_max1 : 1 ≤ r_max) (hM₀1 : 1 ≤ M₀)
    (hMd_eq : M_d = 1 + M₀ + r_max *
      (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α / 2) ^ (⌈1 / β⌉₊)) * M₀)
    (hκ : 0 < κ) (hc₃_le : c₃ ≤ (α / 2) * κ ^ β) (hb : 1 ≤ b_val) (hn : 1 ≤ n_real)
    (hx : 1 ≤ x) (hρ : 1 < ρ)
    (hrates : ∀ j, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max)
    (hmom : HasGapMoments net P (fun t ↦ Real.exp (α * t ^ β)) M₀)
    {X₀ : Ω → ℝ≥0} (hX₀ : (∃ j, X₀ = net.arrGap j 0) ∨ (∃ l, X₀ = net.servGap l 0))
    (hd : κ * b_val * Real.sqrt n_real * (ρ ^ m * x) ≤ d) :
    P.real {ω | d < (X₀ ω : ℝ)} ≤
      M_d * Real.exp (-(c₃ * (b_val * Real.sqrt n_real * x) ^ β) * (ρ ^ β) ^ m) := by
  rcases hmom with ⟨hxi_int, hxi_M₀, heta_int, heta_M₀⟩
  set C_eq : ℝ := 1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α / 2) ^ (⌈1 / β⌉₊)
  have hC_nn : 0 ≤ C_eq := by
    have : 0 < α - α / 2 := by linarith
    dsimp [C_eq]; positivity
  have hψe : Measurable fun t : ℝ ↦ Real.exp (α * t ^ β) :=
    ((measurable_id.pow_const β).const_mul α).exp
  have heq_bd : ∀ {X : Ω → ℝ≥0}, Measurable X → (0 < ∫ ω, (X ω : ℝ) ∂P) →
      Integrable (fun ω ↦ (X ω : ℝ)) P → (∫ ω, (X ω : ℝ) ∂P)⁻¹ ≤ r_max →
      Integrable (fun ω ↦ Real.exp (α * (X ω : ℝ) ^ β)) P →
      (∫ ω, Real.exp (α * (X ω : ℝ) ^ β) ∂P ≤ M₀) →
      ∫⁻ t, ENNReal.ofReal (Real.exp ((α / 2) * t ^ β)) ∂(P.map X).equilibriumExcessLaw ≤
        ENNReal.ofReal (r_max * C_eq * M₀) := fun {X} hX hpos hint1 hr hinte hMe ↦ by
    have _ := isProb_map (P := P) hX
    have hinv := lintegral_map_inv_le_of_rate_le hX hpos hint1 hr
    have hmom' := lintegral_map_ofReal_le hX hψe (fun _ _ ↦ (Real.exp_pos _).le) hinte hMe
    calc ∫⁻ t, ENNReal.ofReal (Real.exp ((α / 2) * t ^ β)) ∂(P.map X).equilibriumExcessLaw
        ≤ (∫⁻ u, (u : ℝ≥0∞) ∂(P.map X))⁻¹ * ENNReal.ofReal C_eq *
            ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (α * (u : ℝ) ^ β)) ∂(P.map X) :=
          Measure.lintegral_exp_mul_rpow_equilibriumExcessLaw_le (P.map X)
            (by linarith : 0 < α / 2) (by linarith : α / 2 < α) hβ0
      _ ≤ ENNReal.ofReal r_max * ENNReal.ofReal C_eq * ENNReal.ofReal M₀ := by gcongr
      _ = ENNReal.ofReal (r_max * C_eq * M₀) := by
          rw [← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hC_nn)]
  have hX₀_bd : Measurable X₀ ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp ((α / 2) * (X₀ ω : ℝ) ^ β)) ∂P ≤
      ENNReal.ofReal M_d := by
    rw [hMd_eq]
    rcases hX₀ with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨hnet.arrGap_meas j 0, ?_⟩
      have hφ : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((α / 2) * t ^ β)) :=
        (((measurable_id.pow_const β).const_mul (α / 2)).exp).ennreal_ofReal
      rw [arrGap_zero_lintegral_eq hnet hφ j]
      exact (heq_bd (hnet.arrGap_meas j 1) (hnet.arrGap_mean_pos j) (hnet.arrGap_mean_int j)
        (by simpa only [GeneralizedJacksonNetwork.arrRate_def] using (hrates j).1)
        (hxi_int j) (hxi_M₀ j)).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine ⟨hnet.servGap_meas l 0, ?_⟩
      have h1 := Measure.lintegral_exp_mul_rpow_le_of_tail_le_add_equilibriumExcessLaw
        (hnet.servGap_meas l 0) (by linarith : 0 < α / 2) hβ0
        (fun x hx ↦ hnet.measure_servGap_zero_gt_le l hx)
      have hmomF := lintegral_map_ofReal_le (hnet.servGap_meas l 1) hψe
        (fun _ _ ↦ (Real.exp_pos _).le) (heta_int l) (heta_M₀ l)
      have hterm1 : ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp ((α / 2) * (u : ℝ) ^ β)) ∂
          (P.map (net.servGap l 1)) ≤ ENNReal.ofReal M₀ :=
        (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_nonneg (NNReal.coe_nonneg u) β)))).trans hmomF
      have hterm2 := heq_bd (hnet.servGap_meas l 1) (hnet.servGap_mean_pos l)
        (hnet.servGap_mean_int l)
        (by simpa only [GeneralizedJacksonNetwork.servRate_def] using (hrates l).2)
        (heta_int l) (heta_M₀ l)
      rw [measure_univ] at h1
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((α / 2) * (net.servGap l 0 ω : ℝ) ^ β)) ∂P
          ≤ 1 + ENNReal.ofReal M₀ + ENNReal.ofReal (r_max * C_eq * M₀) := h1.trans (by gcongr)
        _ = ENNReal.ofReal (1 + M₀ + r_max * C_eq * M₀) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by positivity)]
  have hMd_nn : 0 ≤ M_d := by rw [hMd_eq]; positivity
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hφm : Measurable fun t : ℝ ↦ Real.exp ((α / 2) * t ^ β) :=
    ((measurable_id.pow_const β).const_mul (α / 2)).exp
  have hmk := init_delay_markov hX₀_bd.1 hφm
    (fun _ ha _ _ hab ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hβ0.le) (by linarith)))
    hMd_nn hd_pos (Real.exp_pos _) hX₀_bd.2
  rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hmk
  refine hmk.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMd_nn)
  have hd_rpow : κ ^ β * (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β ≤ d ^ β := by
    rw [← Real.mul_rpow hκ.le (by positivity : 0 ≤ b_val * Real.sqrt n_real * (ρ ^ m * x))]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0.le
  have hU_nn : 0 ≤ (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β :=
    Real.rpow_nonneg (by positivity) β
  have h1 : c₃ * (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β ≤ (α / 2) * d ^ β :=
    calc c₃ * (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β
        ≤ ((α / 2) * κ ^ β) * (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β :=
          mul_le_mul_of_nonneg_right hc₃_le hU_nn
      _ = (α / 2) * (κ ^ β * (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β) := by ring
      _ ≤ (α / 2) * d ^ β := mul_le_mul_of_nonneg_left hd_rpow (by linarith)
  have hU_eq : (b_val * Real.sqrt n_real * (ρ ^ m * x)) ^ β =
      (b_val * Real.sqrt n_real * x) ^ β * (ρ ^ β) ^ m := by
    rw [show b_val * Real.sqrt n_real * (ρ ^ m * x) = (b_val * Real.sqrt n_real * x) * ρ ^ m by
      ring, rpow_mul_pow_comm (by positivity) (by linarith) m]
  rw [hU_eq] at h1; linarith

private lemma part3b_partialSum_step {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P)
    {α β r_max M₀ α' M' C_N κ c₁ c₂ c₃ C_S b_val n_real ρ x : ℝ} {m N : ℕ} {a' : ℝ}
    {Y : ℕ → Ω → ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr_max1 : 1 ≤ r_max) (hM₀1 : 1 ≤ M₀)
    (hα'_eq : α' = α / r_max ^ β) (hα'_pos : 0 < α') (hM'_eq : M' = Real.exp α' * M₀)
    (hM'1 : 1 ≤ M') (hCN : 0 < C_N) (hκ : 0 < κ)
    (hc₁ : c₁ = κ ^ 2 / (2 * C_N * (M' * (4 / (α' * β * Real.exp 1)) ^ (2 / β))))
    (hc₂ : 0 < c₂) (hc₂_le : c₂ ≤ α' * κ ^ β / 4) (hc₃ : c₃ = c₂ / 2)
    (hCS : C_S = C_N * M' * (1 / ((c₂ / 4) * (β / 2) * Real.exp 1)) ^ (2 / β) *
      (1 / ((c₂ / 4) * β * Real.exp 1)) ^ (1 / β) + 1)
    (hb : 1 ≤ b_val) (hn : 1 ≤ n_real) (hx : 1 ≤ x) (hρ : 1 < ρ)
    (hrates : ∀ j, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max)
    (hmom : HasGapMoments net P (fun t ↦ Real.exp (α * t ^ β)) M₀)
    (hY_mem : IsPrimInc net P Y) (hN : (N : ℝ) ≤ C_N * n_real * (ρ ^ m * x))
    (ha' : κ * b_val * Real.sqrt n_real * (ρ ^ m * x) ≤ a') :
    P.real {ω | ∃ i ≤ N, a' ≤ ∑ r ∈ Finset.range i, Y r ω} ≤
      Real.exp (-(c₁ * b_val ^ 2 * x) * ρ ^ m) +
        C_S * Real.exp (-(c₃ * (b_val * Real.sqrt n_real * x) ^ β) * (ρ ^ β) ^ m) := by
  rcases hmom with ⟨hxi_int, hxi_M₀, heta_int, heta_M₀⟩
  obtain ⟨hYm, hind, hmean, hint_Y, hM_Y⟩ := primitive_even_moments hnet
    (((continuous_abs.measurable.pow_const β).const_mul α').exp)
    (fun t ↦ by simp) (fun t ↦ (Real.exp_pos _).le)
    (fun j ↦ hM'_eq ▸ hα'_eq ▸ affine_stretchedExp_moment_bound (hnet.arrGap_meas j 1)
      (hnet.arrRate_pos j).le (hrates j).1 hr_max1 hα hβ0 hβ1 (hxi_int j) (hxi_M₀ j))
    (fun l ↦ hM'_eq ▸ hα'_eq ▸ affine_stretchedExp_moment_bound (hnet.servGap_meas l 1)
      (hnet.servRate_pos l).le (hrates l).2 hr_max1 hα hβ0 hβ1 (heta_int l) (heta_M₀ l))
    (fun t ht ↦ (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (abs_nonneg t) ht hβ0.le) hα'_pos.le).trans_eq (mul_one _))).trans
      (hM'_eq ▸ le_mul_of_one_le_right (Real.exp_pos _).le hM₀1)) hY_mem
  set S : ℝ := ρ ^ m * x
  set B_se : ℝ := M' * (4 / (α' * β * Real.exp 1)) ^ (2 / β)
  set C_abs1 : ℝ := (1 / ((c₂ / 4) * β * Real.exp 1)) ^ (1 / β)
  set C_abs2 : ℝ := (1 / ((c₂ / 4) * (β / 2) * Real.exp 1)) ^ (2 / β)
  set U : ℝ := (b_val * Real.sqrt n_real * S) ^ β
  have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ.le) hx
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt n_real := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hb_sqrt : 1 ≤ b_val * Real.sqrt n_real := one_le_mul_of_one_le_of_one_le hb hsqrt_ge1
  have hB_pos : 0 < B_se := by dsimp [B_se]; positivity
  have hU_nn : 0 ≤ U := Real.rpow_nonneg (by positivity) β
  have hse := measureReal_exists_partialSum_ge_le_stretchedExp hYm hind hα'_pos hβ0 hβ1 hM'1
    hint_Y hM_Y hmean N (lt_of_lt_of_le (by positivity) ha')
  have ha'_rpow : κ ^ β * U ≤ a' ^ β := by
    rw [← Real.mul_rpow hκ.le (by positivity : 0 ≤ b_val * Real.sqrt n_real * S)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0.le
  have hmid : Real.exp (-α' * a' ^ β / 4) ≤ Real.exp (-(c₂ / 2) * U) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₂ * U ≤ α' * a' ^ β / 4 :=
      calc c₂ * U ≤ (α' * κ ^ β / 4) * U := mul_le_mul_of_nonneg_right hc₂_le hU_nn
        _ = α' * (κ ^ β * U) / 4 := by ring
        _ ≤ α' * a' ^ β / 4 := by gcongr
    linarith [mul_nonneg (by linarith : 0 ≤ c₂ / 2) hU_nn]
  have hfirst : (N : ℝ) * M' * Real.exp (-α' * a' ^ β) ≤
      (C_N * M' * C_abs2 * C_abs1) * Real.exp (-(c₂ / 2) * U) := by
    have hS_le_U : S ^ β ≤ U :=
      Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_left (by linarith) hb_sqrt) hβ0.le
    have hn_le_U : n_real ^ (β / 2) ≤ U := by
      have h1 : Real.sqrt n_real ≤ b_val * Real.sqrt n_real * S :=
        calc Real.sqrt n_real = 1 * Real.sqrt n_real * 1 := by ring
          _ ≤ b_val * Real.sqrt n_real * S := by gcongr
      calc n_real ^ (β / 2) = (Real.sqrt n_real) ^ β := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ U := Real.rpow_le_rpow hsqrt_pos.le h1 hβ0.le
    have hc₂4_nn : 0 ≤ c₂ / 4 := by linarith
    have hA1 : S * Real.exp (-(c₂ / 4) * U) ≤ C_abs1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hS_le_U hc₂4_nn])) (by linarith)).trans
        (mul_exp_neg_rpow_le (by linarith) hβ0 (by linarith))
    have hA2 : n_real * Real.exp (-(c₂ / 4) * U) ≤ C_abs2 := by
      have h2 := mul_exp_neg_rpow_le (γ := c₂ / 4) (β := β / 2) (u := n_real)
        (by linarith) (by linarith) (by linarith)
      rw [show (1 : ℝ) / (β / 2) = 2 / β by ring] at h2
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hn_le_U hc₂4_nn])) (by linarith)).trans h2
    have hexp_le : Real.exp (-α' * a' ^ β) ≤ Real.exp (-c₂ * U) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 4 * c₂ * U ≤ α' * a' ^ β :=
        calc 4 * c₂ * U = 4 * (c₂ * U) := by ring
          _ ≤ 4 * ((α' * κ ^ β / 4) * U) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₂_le hU_nn) (by norm_num)
          _ = α' * (κ ^ β * U) := by ring
          _ ≤ α' * a' ^ β := mul_le_mul_of_nonneg_left ha'_rpow hα'_pos.le
      linarith [mul_nonneg hc₂.le hU_nn]
    have hsplit : Real.exp (-c₂ * U) =
        Real.exp (-(c₂ / 4) * U) * Real.exp (-(c₂ / 4) * U) * Real.exp (-(c₂ / 2) * U) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (N : ℝ) * M' * Real.exp (-α' * a' ^ β)
        ≤ (C_N * n_real * S) * M' * Real.exp (-c₂ * U) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hN (by linarith)) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = (C_N * M') * ((n_real * Real.exp (-(c₂ / 4) * U)) * (S * Real.exp (-(c₂ / 4) * U))) *
            Real.exp (-(c₂ / 2) * U) := by rw [hsplit]; ring
      _ ≤ (C_N * M') * (C_abs2 * C_abs1) * Real.exp (-(c₂ / 2) * U) := by
          have hmul := mul_le_mul hA2 hA1 (mul_nonneg (by linarith) (Real.exp_pos _).le)
            (by dsimp [C_abs2]; positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul (by positivity)) (Real.exp_pos _).le
      _ = (C_N * M' * C_abs2 * C_abs1) * Real.exp (-(c₂ / 2) * U) := by ring
  have hgauss : (if N = 0 then 0 else Real.exp (-a' ^ 2 / (2 * (N : ℝ) * B_se))) ≤
      Real.exp (-(c₁ * b_val ^ 2 * x) * ρ ^ m) := by
    have hg := md_gaussian_term_le (c_num := 1) (V := 2 * (N : ℝ) * B_se) (C_V := 2 * C_N * B_se)
      zero_lt_one hκ (by linarith) (by linarith) (by linarith) (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN zero_le_two) hB_pos.le).trans_eq
        (by ring)) ha'
    have hcond : (N = 0) ↔ (2 * (N : ℝ) * B_se = 0) := by simp [mul_eq_zero, hB_pos.ne']
    rw [if_congr hcond rfl (show Real.exp (-a' ^ 2 / (2 * (N : ℝ) * B_se)) =
      Real.exp (-1 * a' ^ 2 / (2 * (N : ℝ) * B_se)) by congr 1; ring)]
    exact hg.trans_eq (by rw [hc₁]; congr 1; dsimp [S]; ring)
  have hU_eq : -(c₂ / 2) * U = -(c₃ * (b_val * Real.sqrt n_real * x) ^ β) * (ρ ^ β) ^ m := by
    have hU : U = (b_val * Real.sqrt n_real * x) ^ β * (ρ ^ β) ^ m := by
      dsimp [U, S]
      rw [show b_val * Real.sqrt n_real * (ρ ^ m * x) = (b_val * Real.sqrt n_real * x) * ρ ^ m by
        ring, rpow_mul_pow_comm (by positivity) (by linarith) m]
    rw [hU, hc₃]; ring
  refine hse.trans ?_; rw [hCS, ← hU_eq]
  exact (add_le_add (add_le_add hfirst hmid) hgauss).trans_eq (by ring)

private lemma part3b_eventually_bound {K : ℕ} [NeZero K] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ} (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {b : ℕ → ℝ} {α β c₀ r_max M₀ : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc₀ : 0 < c₀) (hr_max1 : 1 ≤ r_max) (hM₀1 : 1 ≤ M₀)
    (hev : ∀ᶠ n in atTop, IsGoodMDLevel (net n) (P n) P₀ c₀ r_max (b n) (n : ℝ))
    (hmom : ∀ n, HasGapMoments (net n) (P n) (fun t ↦ Real.exp (α * t ^ β)) M₀) (k : Fin K) :
    ∃ c₁ > 0, ∃ c₃ > 0, ∃ C_G > 0, ∃ C_S > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ᶠ n in atTop,
      (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / (b n * Real.sqrt (n : ℝ))} ≤
        C_G * Real.exp (-c₁ * (b n) ^ 2 * x) +
          C_S * Real.exp (-c₃ * (b n * Real.sqrt (n : ℝ)) ^ β) := by
  have hP₀ : P₀.IsSubstochasticRouting := hrouting 0 ▸ (hnet 0).isSubstochasticRouting
  have hδ_pos : 0 < P₀.jacksonSlack := hP₀.jacksonSlack_pos
  let ρ : ℝ := 1 + P₀.jacksonSlack / 2; let ρ_β : ℝ := ρ ^ β
  let κ_b : ℝ := P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))
  let C_N : ℝ := r_max * (P₀.jacksonSlack / c₀) + 2
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_β_gt1 : 1 < ρ_β := Real.one_lt_rpow hρ_gt1 hβ0
  obtain ⟨α', hα'_eq⟩ : ∃ x : ℝ, x = α / r_max ^ β := ⟨_, rfl⟩
  obtain ⟨M', hM'_eq⟩ : ∃ x : ℝ, x = Real.exp α' * M₀ := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁_eq⟩ : ∃ x : ℝ,
      x = (κ_b / 2) ^ 2 / (2 * C_N * (M' * (4 / (α' * β * Real.exp 1)) ^ (2 / β))) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂_eq⟩ : ∃ x : ℝ,
      x = min (α' * (κ_b / 2) ^ β / 4) ((α / 2) * (κ_b / (2 * r_max)) ^ β) := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃_eq⟩ : ∃ x : ℝ, x = c₂ / 2 := ⟨_, rfl⟩
  obtain ⟨C_S, hCS_eq⟩ : ∃ x : ℝ, x = C_N * M' *
      (1 / ((c₂ / 4) * (β / 2) * Real.exp 1)) ^ (2 / β) *
      (1 / ((c₂ / 4) * β * Real.exp 1)) ^ (1 / β) + 1 := ⟨_, rfl⟩
  obtain ⟨M_d, hMd_eq⟩ : ∃ x : ℝ, x = 1 + M₀ + r_max *
      (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α / 2) ^ (⌈1 / β⌉₊)) * M₀ := ⟨_, rfl⟩
  obtain ⟨A_G, hAG_eq⟩ : ∃ x : ℝ, x = 4 * (K : ℝ) + 2 * (K : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨A_S, hAS_eq⟩ : ∃ x : ℝ, x = A_G * C_S + 2 * (K : ℝ) * M_d := ⟨_, rfl⟩
  have hα'_pos : 0 < α' := by rw [hα'_eq]; exact div_pos hα (Real.rpow_pos_of_pos (by linarith) β)
  have hM'1 : 1 ≤ M' := by
    rw [hM'_eq]; exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp hα'_pos.le) hM₀1
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hκ_b : 0 < κ_b := by dsimp [κ_b]; positivity
  have hCN : 0 < C_N := by dsimp [C_N]; positivity
  have hc₁ : 0 < c₁ := by rw [hc₁_eq]; positivity
  have hc₂ : 0 < c₂ := by rw [hc₂_eq]; exact lt_min (by positivity) (by positivity)
  have hc₃ : 0 < c₃ := by rw [hc₃_eq]; linarith
  have hCS_pos : 0 < C_S := by rw [hCS_eq]; positivity
  have hMd_pos : 0 < M_d := by
    have : 0 < α - α / 2 := by linarith
    rw [hMd_eq]; positivity
  have hAG_pos : 0 < A_G := by rw [hAG_eq]; positivity
  have hAS_pos : 0 < A_S := by rw [hAS_eq]; positivity
  refine ⟨c₁, hc₁, c₃, hc₃, 2 * A_G, by positivity, 2 * A_S, by positivity,
    max 1 (max (Real.log 2 / (c₁ * (ρ - 1))) ((Real.log 2 / (c₃ * (ρ_β - 1))) ^ (1 / β))),
    fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_log1 := log2_div_le_of_div hρ_gt1 hc₁
    (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hx_log2 : Real.log 2 / (ρ_β - 1) ≤ c₃ * x ^ β := by
    have hlog_pos : 0 < Real.log 2 / (c₃ * (ρ_β - 1)) :=
      div_pos (Real.log_pos (by norm_num)) (mul_pos hc₃ (sub_pos.mpr hρ_β_gt1))
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlog_pos.le _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx) hβ0.le
    rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
    exact log2_div_le_of_div hρ_β_gt1 hc₃ h2
  filter_upwards [hev] with n hgood
  have ⟨hbn, hn, hrates, _, _, _⟩ := hgood
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hb_sqrt : 1 ≤ b n * Real.sqrt (n : ℝ) := one_le_mul_of_one_le_of_one_le hbn hsqrt_ge1
  have hc3_cond : Real.log 2 / (ρ_β - 1) ≤ c₃ * (b n * Real.sqrt (n : ℝ) * x) ^ β :=
    hx_log2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_left (by linarith) hb_sqrt) hβ0.le) hc₃.le)
  obtain ⟨hsum_g, htsum_g⟩ := summable_and_tsum_exp_neg_mul_pow_le hρ_gt1
    (log2_div_le_mul_sq hc₁ (by linarith) hbn hx_log1)
  obtain ⟨hsum_s, htsum_s⟩ := summable_and_tsum_exp_neg_mul_pow_le hρ_β_gt1 hc3_cond
  let G : ℕ → ℝ := fun m ↦ Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m) +
    C_S * Real.exp (-(c₃ * (b n * Real.sqrt (n : ℝ) * x) ^ β) * ρ_β ^ m)
  let D : ℕ → ℝ := fun m ↦ M_d * Real.exp (-(c₃ * (b n * Real.sqrt (n : ℝ) * x) ^ β) * ρ_β ^ m)
  refine (measureReal_Q_ge_le_of_md_bounds (G := G) (D := D) (hnet n) (hrouting n) hc₀ hx1 hgood
    (hsum_g.add (hsum_s.mul_left C_S)) (hsum_s.mul_left M_d)
    (fun m Y hY_mem {N} {a'} hN ha' ↦ part3b_partialSum_step (hnet n) hα hβ0 hβ1 hr_max1 hM₀1
      hα'_eq hα'_pos hM'_eq hM'1 hCN (by positivity) hc₁_eq hc₂ (hc₂_eq ▸ min_le_left _ _)
      hc₃_eq hCS_eq hbn hn hx1 hρ_gt1 hrates (hmom n) hY_mem hN ha')
    (fun m X₀ hX₀ {d} hd ↦ part3b_initDelay_step (hnet n) hα hβ0 hr_max1 hM₀1 hMd_eq
      (by positivity) ((by rw [hc₃_eq]; linarith : c₃ ≤ c₂).trans (hc₂_eq ▸ min_le_right _ _))
      hbn hn hx1 hρ_gt1 hrates (hmom n) hX₀ hd) k).trans ?_
  set Sg : ℝ := ∑' m : ℕ, Real.exp (-(c₁ * (b n) ^ 2 * x) * ρ ^ m)
  set Ss : ℝ := ∑' m : ℕ, Real.exp (-(c₃ * (b n * Real.sqrt (n : ℝ) * x) ^ β) * ρ_β ^ m)
  have hGt : ∑' m : ℕ, G m = Sg + C_S * Ss := by
    dsimp only [G, Sg, Ss]; rw [Summable.tsum_add hsum_g (hsum_s.mul_left _), tsum_mul_left]
  have hDt : ∑' m : ℕ, D m = M_d * Ss := by dsimp only [D, Ss]; rw [tsum_mul_left]
  have hdrop_x : Real.exp (-(c₃ * (b n * Real.sqrt (n : ℝ) * x) ^ β)) ≤
      Real.exp (-c₃ * (b n * Real.sqrt (n : ℝ)) ^ β) := Real.exp_le_exp.mpr (by
    have := Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_right (by positivity : 0 ≤ b n * Real.sqrt (n : ℝ)) hx1) hβ0.le
    nlinarith)
  rw [← hAG_eq, hGt, hDt]
  calc A_G * (Sg + C_S * Ss) + 2 * (K : ℝ) * (M_d * Ss)
      = A_G * Sg + A_S * Ss := by rw [hAS_eq]; ring
    _ ≤ A_G * (2 * Real.exp (-(c₁ * (b n) ^ 2 * x))) +
          A_S * (2 * Real.exp (-c₃ * (b n * Real.sqrt (n : ℝ)) ^ β)) := add_le_add
        (mul_le_mul_of_nonneg_left htsum_g hAG_pos.le)
        (mul_le_mul_of_nonneg_left
          (htsum_s.trans (mul_le_mul_of_nonneg_left hdrop_x zero_le_two)) hAS_pos.le)
    _ = (2 * A_G) * Real.exp (-c₁ * (b n) ^ 2 * x) +
          (2 * A_S) * Real.exp (-c₃ * (b n * Real.sqrt (n : ℝ)) ^ β) := by
        rw [show -(c₁ * (b n) ^ 2 * x) = -c₁ * (b n) ^ 2 * x by ring]; ring

/-- **Moderate-deviation exponential tightness under stretched-exponential moments**: for a
sequence of stationary subcritical generalised Jackson networks in moderate-deviation critical
loading $\frac{\sqrt{n}}{b_n}(\lambda_n - (I - P_0^\top)\mu_n) \to r < 0$ with $b_n \to \infty$,
$b_n / \sqrt{n} \to 0$, uniformly bounded stretched-exponential moments
$\sup_n \mathbf{E}[\exp(\alpha \xi_{n,k}^\beta)] < \infty$ and
$\sup_n \mathbf{E}[\exp(\alpha \eta_{n,k}^\beta)] < \infty$ ($\alpha > 0$, $\beta \in (0, 1]$),
and $n^{\beta/2} / b_n^{2-\beta} \to \infty$,
$$\lim_{x \to \infty} \limsup_{n \to \infty}
  \mathbf{P}_n\!\left(\frac{Q_{n,k}(0)}{b_n \sqrt{n}} \ge x\right)^{1 / b_n^2} = 0.$$ -/
theorem theorem_tight_part3b {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ}
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_div : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n : ℝ) / b n) •
        ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n))) atTop (𝓝 r))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hxi_int : ∀ n k, Integrable (fun ω ↦ Real.exp (α * ((net n).arrGap k 1 ω : ℝ) ^ β)) (P n))
    (hxi_sup : ∀ k, ∃ M : ℝ, ∀ n,
      ∫ ω, Real.exp (α * ((net n).arrGap k 1 ω : ℝ) ^ β) ∂(P n) ≤ M)
    (heta_int : ∀ n k, Integrable (fun ω ↦ Real.exp (α * ((net n).servGap k 1 ω : ℝ) ^ β)) (P n))
    (heta_sup : ∀ k, ∃ M : ℝ, ∀ n,
      ∫ ω, Real.exp (α * ((net n).servGap k 1 ω : ℝ) ^ β) ∂(P n) ≤ M)
    (hscale : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β / 2) / (b n) ^ (2 - β)) atTop atTop)
    (k : Fin K) :
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / (b n * Real.sqrt (n : ℝ))}) ^
          ((b n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  have _ : NeZero K := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2).ne'⟩
  have hP₀ : P₀.IsSubstochasticRouting := hrouting 0 ▸ (hnet 0).isSubstochasticRouting
  obtain ⟨c₀, hc₀, r_max, hr_max1, hev⟩ :=
    exists_md_network_params hP₀ hrouting hlam_pos hmu_pos hlam_lim hmu_lim
      hb_top hb_div hr_neg hr_lim
  obtain ⟨M₀, hM₀1, hxi_M₀, heta_M₀⟩ := exists_uniform_moment_bound hxi_sup heta_sup
  obtain ⟨c₁, hc₁, c₃, hc₃, C_G, hCG, C_S, hCS, x₀, hbound⟩ := part3b_eventually_bound hnet hrouting
    hα hβ0 hβ1 hc₀ hr_max1 hM₀1 hev (fun n ↦ ⟨hxi_int n, hxi_M₀ n, heta_int n, heta_M₀ n⟩) k
  have herr_lim : Tendsto (fun n : ℕ ↦
      (C_S * Real.exp (-c₃ * (b n * Real.sqrt (n : ℝ)) ^ β)) ^ ((b n) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦
        Real.exp (-c₃ * ((n : ℝ) ^ (β / 2) / (b n) ^ (2 - β)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₃) hscale)
    have hmul_lim : Tendsto (fun n : ℕ ↦ C_S ^ ((b n) ^ 2)⁻¹ *
        Real.exp (-c₃ * ((n : ℝ) ^ (β / 2) / (b n) ^ (2 - β)))) atTop (𝓝 0) := by
      simpa only [one_mul, mul_zero] using (tendsto_const_rpow_inv_sq_one hCS hb_top).mul hexp_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hb_top.eventually_gt_atTop (0 : ℝ)] with n hn hbn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.mul_rpow hCS.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    have h1 : (b n * Real.sqrt (n : ℝ)) ^ β * ((b n) ^ 2)⁻¹ =
        (n : ℝ) ^ (β / 2) / (b n) ^ (2 - β) := by
      rw [Real.mul_rpow hbn.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * β = β / 2 by ring,
        ← Real.rpow_natCast (b n) 2, Real.rpow_sub hbn, Nat.cast_ofNat]
      field_simp [(Real.rpow_pos_of_pos hbn 2).ne', (Real.rpow_pos_of_pos hbn β).ne']
    rw [← h1]; ring
  exact tendsto_limsup_rpow_inv_sq_zero hc₁ hCG (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_le_one) hb_top (fun _ ↦ by positivity) herr_lim hbound

end Part3b

section Combined

/-- **Moderate-deviation exponential tightness**: combines the polynomial-moment regime
($L^{2+\varepsilon}$ moments with $\sqrt{\ln n}/b_n \to \infty$) and the
stretched-exponential-moment regime (order $\beta \in (0, 1]$ with
$n^{\beta/2}/b_n^{2-\beta} \to \infty$). -/
theorem theorem_tight_part3 {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ}
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_div : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n : ℝ) / b n) •
        ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n))) atTop (𝓝 r))
    (hcond :
      (∃ ε > (0 : ℝ),
        (∀ n k, Integrable (fun ω ↦ ((net n).arrGap k 1 ω : ℝ) ^ (2 + ε)) (P n)) ∧
        (∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).arrGap k 1 ω : ℝ) ^ (2 + ε) ∂(P n) ≤ M) ∧
        (∀ n k, Integrable (fun ω ↦ ((net n).servGap k 1 ω : ℝ) ^ (2 + ε)) (P n)) ∧
        (∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).servGap k 1 ω : ℝ) ^ (2 + ε) ∂(P n) ≤ M) ∧
        Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / b n) atTop atTop) ∨
      (∃ α > (0 : ℝ), ∃ β ∈ Set.Ioc (0 : ℝ) 1,
        (∀ n k, Integrable (fun ω ↦ Real.exp (α * ((net n).arrGap k 1 ω : ℝ) ^ β)) (P n)) ∧
        (∀ k, ∃ M : ℝ, ∀ n,
          ∫ ω, Real.exp (α * ((net n).arrGap k 1 ω : ℝ) ^ β) ∂(P n) ≤ M) ∧
        (∀ n k, Integrable (fun ω ↦ Real.exp (α * ((net n).servGap k 1 ω : ℝ) ^ β)) (P n)) ∧
        (∀ k, ∃ M : ℝ, ∀ n,
          ∫ ω, Real.exp (α * ((net n).servGap k 1 ω : ℝ) ^ β) ∂(P n) ≤ M) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β / 2) / (b n) ^ (2 - β)) atTop atTop))
    (k : Fin K) :
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / (b n * Real.sqrt (n : ℝ))}) ^
          ((b n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  rcases hcond with ⟨ε, hε, hxi_int, hxi_sup, heta_int, heta_sup, hlog⟩ |
      ⟨α, hα, β, ⟨hβ0, hβ1⟩, hxi_int, hxi_sup, heta_int, heta_sup, hscale⟩
  · exact theorem_tight_part3a hnet hrouting hlam_pos hmu_pos hlam_lim hmu_lim hb_top hb_div
      hr_neg hr_lim hε hxi_int hxi_sup heta_int heta_sup hlog k
  · exact theorem_tight_part3b hnet hrouting hlam_pos hmu_pos hlam_lim hmu_lim hb_top hb_div
      hr_neg hr_lim hα hβ0 hβ1 hxi_int hxi_sup heta_int heta_sup hscale k

end Combined

end Papers.arxiv_2511_00873
