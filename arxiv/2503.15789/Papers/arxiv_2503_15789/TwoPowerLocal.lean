module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Local Analysis for Sums of Two Real Powers

Formalizes the Section 4 definitions and local analytic estimates for sums of two nonnegative real
$\theta$-powers from Siddharth Iyer, *Distribution of $\theta$-powers and their sums*
(`arXiv:2503.15789v1`, 2025).

## Main declarations

* `twoPowerSumSet`: the set $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ of sums of two
  $\theta$-powers.
* `gapExponent`: the gap exponent function $\Psi(\theta)$.
* `approxBase`, `baseError`: the base integer $s_\theta(x)$ and approximation error $E_\theta(x)$.
* `baseError_nonpos_of_lt_one`, `baseError_nonneg_of_one_lt`: sign bounds for $E_\theta(x)$.
* `exists_abs_baseError_le`, `approxBase_asymp`: size estimate
  $|E_\theta(x)| \ll x^{1 - 1/\theta}$ and asymptotic bounds $s_\theta(x) \asymp x^{1/\theta}$.
* `symPowerSum`, `localSymSum`: the symmetric two-power sums $H_{\theta, Q}(t)$ and
  $I_{\theta, x}(t)$.
* `strictAntiOn_symPowerSum`, `strictMonoOn_symPowerSum`: strict monotonicity of $H_{\theta, Q}$
  on $[0, Q]$ for $\theta \in (0, 1)$ and $\theta \in (1, 2)$.
* `localOffset`, `existsUnique_localSymSum_eq`, `localOffset_spec`,
  `tendsto_localOffset_div_approxBase`: existence, uniqueness, and $o(s_\theta(x))$ decay of the
  continuous offset $k_\theta(x)$.
* `unitSymSum`, `hasDerivAt_unitSymSum`, `unitSymSum_taylor_bounds`: the normalized symmetric
  sum $G_\theta(z)$ and its second-order Taylor and first-derivative bounds on $[0, \varepsilon]$
  for $\varepsilon \in (0, 1/2]$.
* `exists_localOffset_le_rpow`: the upper bound $k_\theta(x) \ll x^{1/(2\theta)}$ for large $x$.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`):

* Section 1 / Section 4 (lines 313–329, 573–702): `twoPowerSumSet`, `gapExponent`,
  `approxBase`, `baseError`, `symPowerSum`, `localSymSum`, `localOffset`, `unitSymSum`
* Lemma `\ref{Errorsignlem}`: `baseError_nonpos_of_lt_one`, `baseError_nonneg_of_one_lt`
* Lemma `\ref{Errorsizelem}`: `exists_abs_baseError_le`, `approxBase_asymp`
* Lemma `\ref{incdeclem}`: `strictAntiOn_symPowerSum`, `strictMonoOn_symPowerSum`
* Lemma `\ref{kthetasize1}`: `existsUnique_localSymSum_eq`, `localOffset_spec`,
  `tendsto_localOffset_div_approxBase`
* Lemma `\ref{Glocbound}`: `unitSymSum_taylor_bounds`
* Lemma `\ref{kthetabound}`: `exists_localOffset_le_rpow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15789

open Filter Topology

/-- The set of sums of two nonnegative integer $\theta$-powers:
$\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$. -/
@[expose] def twoPowerSumSet (θ : ℝ) : Set ℝ :=
  {z : ℝ | ∃ u v : ℕ, z = (u : ℝ) ^ θ + (v : ℝ) ^ θ}

theorem twoPowerSumSet_def (θ : ℝ) :
    twoPowerSumSet θ = {z : ℝ | ∃ u v : ℕ, z = (u : ℝ) ^ θ + (v : ℝ) ^ θ} := by
  rfl

@[simp, grind =]
theorem mem_twoPowerSumSet_iff {θ z : ℝ} :
    z ∈ twoPowerSumSet θ ↔ ∃ u v : ℕ, z = (u : ℝ) ^ θ + (v : ℝ) ^ θ :=
  Iff.rfl

/-- The exponent $\Psi(\theta)$ governing gaps in the set of sums of two $\theta$-powers. -/
@[expose] noncomputable def gapExponent (θ : ℝ) : ℝ :=
  if θ < 1 then 1 - 3 / (2 * θ)
  else if θ = 1 then 0
  else if θ < 2 then 1 - 3 / (2 * θ)
  else 1 - 2 / θ + 1 / θ ^ 2

theorem gapExponent_def (θ : ℝ) :
    gapExponent θ =
      if θ < 1 then 1 - 3 / (2 * θ)
      else if θ = 1 then 0
      else if θ < 2 then 1 - 3 / (2 * θ)
      else 1 - 2 / θ + 1 / θ ^ 2 := by
  rfl

@[simp, grind =]
theorem gapExponent_of_lt_one {θ : ℝ} (hθ : θ < 1) :
    gapExponent θ = 1 - 3 / (2 * θ) := by
  simp [gapExponent, hθ]

@[simp, grind =]
theorem gapExponent_one : gapExponent 1 = 0 := by
  simp [gapExponent]

theorem gapExponent_of_one_lt_of_lt_two {θ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2) :
    gapExponent θ = 1 - 3 / (2 * θ) := by
  simp [gapExponent, not_lt.mpr hθ1.le, hθ1.ne', hθ2]

theorem gapExponent_of_two_le {θ : ℝ} (hθ : 2 ≤ θ) :
    gapExponent θ = 1 - 2 / θ + 1 / θ ^ 2 := by
  have h1 : ¬ θ < 1 := by linarith
  have hne : θ ≠ 1 := by linarith
  have h2 : ¬ θ < 2 := by linarith
  simp [gapExponent, h1, hne, h2]

/-- The approximating integer base $s_\theta(x)$: $\lceil (x/2)^{1/\theta} \rceil$ for
$\theta < 1$, and $\lfloor (x/2)^{1/\theta} \rfloor$ for $\theta \ge 1$. -/
@[expose] noncomputable def approxBase (θ x : ℝ) : ℕ :=
  if θ < 1 then ⌈(x / 2) ^ (1 / θ)⌉₊ else ⌊(x / 2) ^ (1 / θ)⌋₊

theorem approxBase_def (θ x : ℝ) :
    approxBase θ x = if θ < 1 then ⌈(x / 2) ^ (1 / θ)⌉₊ else ⌊(x / 2) ^ (1 / θ)⌋₊ := by
  rfl

/-- The approximation error $E_\theta(x) = x - 2 s_\theta(x)^\theta$. -/
@[expose] noncomputable def baseError (θ x : ℝ) : ℝ :=
  x - 2 * (approxBase θ x : ℝ) ^ θ

theorem baseError_def (θ x : ℝ) :
    baseError θ x = x - 2 * (approxBase θ x : ℝ) ^ θ := by
  rfl

/-- For $\theta > 0$ and $x \ge 2$, the approximating integer base satisfies
$1 \le s_\theta(x)$. -/
theorem one_le_approxBase {θ x : ℝ} (hθ : 0 < θ) (hx : 2 ≤ x) : 1 ≤ approxBase θ x := by
  have hx2 : 1 ≤ x / 2 := by linarith
  have hpow : 1 ≤ (x / 2) ^ (1 / θ) :=
    Real.one_le_rpow hx2 (div_nonneg zero_le_one hθ.le)
  rw [approxBase_def]
  split_ifs
  · exact Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hpow)
  · exact Nat.le_floor (by exact_mod_cast hpow)

/-- Sign of the error $E_\theta(x)$ for $0 < \theta < 1$: $E_\theta(x) \le 0$ when $x \ge 2$. -/
theorem baseError_nonpos_of_lt_one {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 2 ≤ x) :
    baseError θ x ≤ 0 := by
  have hx0 : 0 ≤ x / 2 := by linarith
  have hceil : (x / 2) ^ (1 / θ) ≤ (approxBase θ x : ℝ) := by
    rw [approxBase_def, ite_eq_left hθ1]
    exact Nat.le_ceil _
  have hpow : x / 2 ≤ (approxBase θ x : ℝ) ^ θ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hceil hθ0.le
    rwa [← Real.rpow_mul hx0, one_div_mul_cancel hθ0.ne', Real.rpow_one] at h1
  rw [baseError_def]
  linarith

/-- Sign of the error $E_\theta(x)$ for $1 < \theta$: $0 \le E_\theta(x)$ when $x \ge 2$. -/
theorem baseError_nonneg_of_one_lt {θ x : ℝ} (hθ1 : 1 < θ) (hx : 2 ≤ x) :
    0 ≤ baseError θ x := by
  have hθ0 : 0 < θ := by linarith
  have hx0 : 0 ≤ x / 2 := by linarith
  have hfloor : (approxBase θ x : ℝ) ≤ (x / 2) ^ (1 / θ) := by
    rw [approxBase_def, ite_eq_right (not_lt.mpr hθ1.le)]
    exact Nat.floor_le (Real.rpow_nonneg hx0 _)
  have hpow : (approxBase θ x : ℝ) ^ θ ≤ x / 2 := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor hθ0.le
    rwa [← Real.rpow_mul hx0, one_div_mul_cancel hθ0.ne', Real.rpow_one] at h1
  rw [baseError_def]
  linarith

private lemma approxBase_sub_rpow_abs_le_one (θ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    |(x / 2) ^ (1 / θ) - (approxBase θ x : ℝ)| ≤ 1 := by
  have h0 : 0 ≤ (x / 2) ^ (1 / θ) := Real.rpow_nonneg (by linarith) _
  rw [approxBase_def]
  split_ifs
  · have hle : (x / 2) ^ (1 / θ) ≤ (⌈(x / 2) ^ (1 / θ)⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈(x / 2) ^ (1 / θ)⌉₊ : ℝ) - (x / 2) ^ (1 / θ) < 1 := by
      have := Nat.ceil_lt_add_one h0
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hlt.le
  · have hle : (⌊(x / 2) ^ (1 / θ)⌋₊ : ℝ) ≤ (x / 2) ^ (1 / θ) := Nat.floor_le h0
    have hlt : (x / 2) ^ (1 / θ) - (⌊(x / 2) ^ (1 / θ)⌋₊ : ℝ) < 1 := by
      have := Nat.lt_floor_add_one ((x / 2) ^ (1 / θ))
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hlt.le

private lemma half_rpow_eq (θ x : ℝ) (hx : 0 ≤ x) :
    (x / 2) ^ (1 / θ) = (2 : ℝ) ^ (-1 / θ) * x ^ (1 / θ) := by
  rw [div_eq_mul_inv, mul_comm x 2⁻¹, Real.mul_rpow (by norm_num) hx,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div]

/-- Asymptotic comparability of $s_\theta(x)$ with $x^{1/\theta}$ for $x \ge 2$ and
$\theta > 0$: there exist constants $0 < c_1, c_2$ such that
$c_1 x^{1/\theta} \le s_\theta(x) \le c_2 x^{1/\theta}$ for all $x \ge 2$. -/
theorem approxBase_asymp {θ : ℝ} (hθ : 0 < θ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : ℝ, 2 ≤ x →
        c₁ * x ^ (1 / θ) ≤ (approxBase θ x : ℝ) ∧ (approxBase θ x : ℝ) ≤ c₂ * x ^ (1 / θ) := by
  refine ⟨(1 / 2) * (2 : ℝ) ^ (-1 / θ), 2 * (2 : ℝ) ^ (-1 / θ), by positivity, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hrpow_ge_one : 1 ≤ (x / 2) ^ (1 / θ) :=
    Real.one_le_rpow hx2 (div_nonneg zero_le_one hθ.le)
  have hdiff := approxBase_sub_rpow_abs_le_one θ hx
  have hlow : (1 / 2) * (x / 2) ^ (1 / θ) ≤ (approxBase θ x : ℝ) := by
    have h1 := (abs_le.mp hdiff).2
    have hge1 : (1 : ℝ) ≤ (approxBase θ x : ℝ) := by
      exact_mod_cast one_le_approxBase hθ hx
    linarith
  have hupp : (approxBase θ x : ℝ) ≤ 2 * (x / 2) ^ (1 / θ) := by
    have h1 := (abs_le.mp hdiff).1
    linarith [hrpow_ge_one]
  rw [half_rpow_eq θ x hx0] at hlow hupp
  exact ⟨by linarith, by linarith⟩

/-- Size bound for $E_\theta(x)$: for $\theta > 0$ with $\theta \ne 1$, there exists $C > 0$ such
that $|E_\theta(x)| \le C x^{1 - 1/\theta}$ for all $x \ge 2$. -/
theorem exists_abs_baseError_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |baseError θ x| ≤ C * x ^ (1 - 1 / θ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hasymp⟩ := approxBase_asymp hθ0
  let a₁ : ℝ := min c₁ ((2 : ℝ) ^ (-1 / θ))
  let a₂ : ℝ := max c₂ ((2 : ℝ) ^ (-1 / θ))
  let M : ℝ := max (a₁ ^ (θ - 1)) (a₂ ^ (θ - 1))
  have ha₁ : 0 < a₁ := lt_min hc₁ (by positivity)
  have ha₂ : 0 < a₂ := lt_max_of_lt_left hc₂
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos ha₁ _) (le_max_left _ _)
  refine ⟨2 * θ * M, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x ^ (1 / θ) := Real.rpow_pos_of_pos hx0 _
  have hrpow : (x / 2) ^ (1 / θ) = (2 : ℝ) ^ (-1 / θ) * x ^ (1 / θ) :=
    half_rpow_eq θ x hx0.le
  have hs_low : a₁ * x ^ (1 / θ) ≤ (approxBase θ x : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hxp.le).trans (hasymp x hx).1
  have hs_upp : (approxBase θ x : ℝ) ≤ a₂ * x ^ (1 / θ) :=
    (hasymp x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxp.le)
  have hr_low : a₁ * x ^ (1 / θ) ≤ (x / 2) ^ (1 / θ) := by
    rw [hrpow]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hxp.le
  have hr_upp : (x / 2) ^ (1 / θ) ≤ a₂ * x ^ (1 / θ) := by
    rw [hrpow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hxp.le
  have hbase_eq : baseError θ x = 2 * (((x / 2) ^ (1 / θ)) ^ θ - (approxBase θ x : ℝ) ^ θ) := by
    rw [baseError_def, ← Real.rpow_mul (by linarith), one_div_mul_cancel hθ0.ne', Real.rpow_one]
    ring
  rw [hbase_eq, abs_mul, abs_of_pos two_pos]
  let u : ℝ := min ((x / 2) ^ (1 / θ)) (approxBase θ x : ℝ)
  let v : ℝ := max ((x / 2) ^ (1 / θ)) (approxBase θ x : ℝ)
  have hu_low : a₁ * x ^ (1 / θ) ≤ u := le_min hr_low hs_low
  have hv_upp : v ≤ a₂ * x ^ (1 / θ) := max_le hr_upp hs_upp
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos ha₁ hxp) hu_low
  have hdiff : v - u ≤ 1 := by
    rw [max_sub_min_eq_abs, abs_sub_comm]
    exact approxBase_sub_rpow_abs_le_one θ hx
  have hpow_diff : |((x / 2) ^ (1 / θ)) ^ θ - (approxBase θ x : ℝ) ^ θ| = v ^ θ - u ^ θ := by
    rcases le_total ((x / 2) ^ (1 / θ)) (approxBase θ x : ℝ) with h | h
    · have huv : u = (x / 2) ^ (1 / θ) ∧ v = (approxBase θ x : ℝ) :=
        ⟨min_eq_left h, max_eq_right h⟩
      rw [huv.1, huv.2, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) h hθ0.le)
    · have huv : u = (approxBase θ x : ℝ) ∧ v = (x / 2) ^ (1 / θ) :=
        ⟨min_eq_right h, max_eq_left h⟩
      rw [huv.1, huv.2, abs_of_nonneg]
      exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) h hθ0.le)
  rw [hpow_diff]
  have hmvt : v ^ θ - u ^ θ ≤ θ * M * x ^ (1 - 1 / θ) := by
    rcases eq_or_lt_of_le (min_le_max : u ≤ v) with heq | hlt
    · dsimp only [u, v] at heq ⊢
      rw [heq, sub_self]
      positivity
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
        (fun t ↦ θ * t ^ (θ - 1)) hlt
        (fun t ht ↦
          (Real.hasDerivAt_rpow_const
            (Or.inl (lt_of_lt_of_le hu_pos ht.1).ne')).continuousAt.continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hu_pos ht.1).ne'))
      have hc_low : a₁ * x ^ (1 / θ) ≤ c := hu_low.trans hc.1.le
      have hc_upp : c ≤ a₂ * x ^ (1 / θ) := hc.2.le.trans hv_upp
      have hc_pos : 0 < c := lt_trans hu_pos hc.1
      have hc_pow : c ^ (θ - 1) ≤ M * x ^ (1 - 1 / θ) := by
        have hmul : (a₁ * x ^ (1 / θ)) ^ (θ - 1) = a₁ ^ (θ - 1) * x ^ (1 - 1 / θ) := by
          rw [Real.mul_rpow ha₁.le hxp.le, ← Real.rpow_mul hx0.le]
          congr 2
          field_simp [hθ0.ne']
        have hmul2 : (a₂ * x ^ (1 / θ)) ^ (θ - 1) = a₂ ^ (θ - 1) * x ^ (1 - 1 / θ) := by
          rw [Real.mul_rpow ha₂.le hxp.le, ← Real.rpow_mul hx0.le]
          congr 2
          field_simp [hθ0.ne']
        rcases lt_or_gt_of_ne hθ1 with h1 | h1
        · have hle : c ^ (θ - 1) ≤ (a₁ * x ^ (1 / θ)) ^ (θ - 1) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos ha₁ hxp) hc_low (by linarith)
          rw [hmul] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have hle : c ^ (θ - 1) ≤ (a₂ * x ^ (1 / θ)) ^ (θ - 1) :=
            Real.rpow_le_rpow hc_pos.le hc_upp (by linarith)
          rw [hmul2] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hvu_pos : 0 < v - u := sub_pos.mpr hlt
      have heq : v ^ θ - u ^ θ = θ * c ^ (θ - 1) * (v - u) := by
        rw [eq_div_iff hvu_pos.ne'] at hslope
        linarith
      rw [heq]
      calc θ * c ^ (θ - 1) * (v - u)
          ≤ θ * c ^ (θ - 1) * 1 :=
            mul_le_mul_of_nonneg_left hdiff (mul_nonneg hθ0.le (Real.rpow_nonneg hc_pos.le _))
        _ = θ * c ^ (θ - 1) := mul_one _
        _ ≤ θ * (M * x ^ (1 - 1 / θ)) := mul_le_mul_of_nonneg_left hc_pow hθ0.le
        _ = θ * M * x ^ (1 - 1 / θ) := by ring
  calc 2 * (v ^ θ - u ^ θ)
      ≤ 2 * (θ * M * x ^ (1 - 1 / θ)) := mul_le_mul_of_nonneg_left hmvt zero_le_two
    _ = 2 * θ * M * x ^ (1 - 1 / θ) := by ring

/-- The symmetric two-power sum $H_{\theta, Q}(t) = (Q + t)^\theta + (Q - t)^\theta$. -/
@[expose] noncomputable def symPowerSum (θ Q t : ℝ) : ℝ :=
  (Q + t) ^ θ + (Q - t) ^ θ

theorem symPowerSum_def (θ Q t : ℝ) :
    symPowerSum θ Q t = (Q + t) ^ θ + (Q - t) ^ θ := by
  rfl

/-- The local symmetric sum centered at $s_\theta(x)$:
$I_{\theta, x}(t) = (s_\theta(x) + t)^\theta + (s_\theta(x) - t)^\theta$. -/
@[expose] noncomputable def localSymSum (θ x t : ℝ) : ℝ :=
  symPowerSum θ (approxBase θ x) t

theorem localSymSum_def (θ x t : ℝ) :
    localSymSum θ x t = symPowerSum θ (approxBase θ x) t := by
  rfl

private lemma hasDerivAt_symPowerSum {θ Q t : ℝ} (hQt_pos : 0 < Q + t) (hQt_sub : 0 < Q - t) :
    HasDerivAt (symPowerSum θ Q)
      (θ * ((Q + t) ^ (θ - 1) - (Q - t) ^ (θ - 1))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Q + s) ^ θ) (θ * (Q + t) ^ (θ - 1)) t := by
    have hadd : HasDerivAt (fun s : ℝ ↦ Q + s) 1 t := (hasDerivAt_id t).const_add Q
    simpa [one_mul, mul_one] using hadd.rpow_const (Or.inl hQt_pos.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ (Q - s) ^ θ) (-θ * (Q - t) ^ (θ - 1)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ Q - s) (-1) t := (hasDerivAt_id t).const_sub Q
    simpa [mul_neg, neg_mul] using hsub.rpow_const (Or.inl hQt_sub.ne')
  have hsum : HasDerivAt (symPowerSum θ Q)
      (θ * (Q + t) ^ (θ - 1) + -θ * (Q - t) ^ (θ - 1)) t := h1.add h2
  convert hsum using 1
  ring

private lemma continuousOn_symPowerSum {θ Q : ℝ} (hθ : 0 < θ) :
    ContinuousOn (symPowerSum θ Q) (Set.Icc 0 Q) := by
  refine ContinuousOn.add ?_ ?_
  · exact ((continuousOn_const.add continuousOn_id).rpow_const
      (fun t ht ↦ Or.inr (by linarith [ht.1]))).congr (fun _ _ ↦ rfl)
  · exact ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun t _ ↦ Or.inr hθ.le)).congr (fun _ _ ↦ rfl)

/-- For $0 < \theta < 1$ and $Q > 0$, $H_{\theta, Q}$ is strictly decreasing on $[0, Q]$. -/
theorem strictAntiOn_symPowerSum {θ Q : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hQ : 0 < Q) :
    StrictAntiOn (symPowerSum θ Q) (Set.Icc 0 Q) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Q) (continuousOn_symPowerSum hθ0) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd := hasDerivAt_symPowerSum (θ := θ) (Q := Q) (t := t)
    (by linarith [ht.1]) (by linarith [ht.2])
  rw [hd.deriv]
  have hlt : (Q + t) ^ (θ - 1) < (Q - t) ^ (θ - 1) :=
    Real.rpow_lt_rpow_of_neg (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
  exact mul_neg_of_pos_of_neg hθ0 (sub_neg.mpr hlt)

/-- For $1 < \theta < 2$ and $Q > 0$, $H_{\theta, Q}$ is strictly increasing on $[0, Q]$. -/
theorem strictMonoOn_symPowerSum {θ Q : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2) (hQ : 0 < Q) :
    StrictMonoOn (symPowerSum θ Q) (Set.Icc 0 Q) := by
  have hθ0 : 0 < θ := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Q) (continuousOn_symPowerSum hθ0) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd := hasDerivAt_symPowerSum (θ := θ) (Q := Q) (t := t)
    (by linarith [ht.1]) (by linarith [ht.2])
  rw [hd.deriv]
  have hlt : (Q - t) ^ (θ - 1) < (Q + t) ^ (θ - 1) :=
    Real.rpow_lt_rpow (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
  exact mul_pos hθ0 (sub_pos.mpr hlt)

/-- The continuous offset $k_\theta(x) \in [0, s_\theta(x)]$ satisfying
$I_{\theta, x}(k_\theta(x)) = x$ when such a value exists, and $0$ otherwise. -/
@[expose] noncomputable def localOffset (θ x : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Set.Icc 0 (approxBase θ x : ℝ), localSymSum θ x t = x
    then Classical.choose h else 0

theorem localOffset_def (θ x : ℝ) :
    localOffset θ x = by
      classical
      exact if h : ∃ t ∈ Set.Icc 0 (approxBase θ x : ℝ), localSymSum θ x t = x
        then Classical.choose h else 0 := by
  rfl

private lemma localSymSum_at_zero (θ x : ℝ) :
    localSymSum θ x 0 = 2 * (approxBase θ x : ℝ) ^ θ := by
  simp [localSymSum_def, symPowerSum_def, two_mul]

private lemma localSymSum_at_eps {θ x ε : ℝ} (hθ0 : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    localSymSum θ x (ε * (approxBase θ x : ℝ)) - localSymSum θ x 0 =
      (approxBase θ x : ℝ) ^ θ * ((1 + ε) ^ θ + (1 - ε) ^ θ - 2) := by
  have hs0 : 0 ≤ (approxBase θ x : ℝ) := Nat.cast_nonneg _
  rw [localSymSum_def, symPowerSum_def, localSymSum_at_zero]
  have h1 : (approxBase θ x : ℝ) + ε * (approxBase θ x : ℝ) = (approxBase θ x : ℝ) * (1 + ε) := by
    ring
  have h2 : (approxBase θ x : ℝ) - ε * (approxBase θ x : ℝ) = (approxBase θ x : ℝ) * (1 - ε) := by
    ring
  rw [h1, h2]
  rcases eq_or_lt_of_le hs0 with hzero | _
  · simp [← hzero, Real.zero_rpow hθ0.ne']
  · rw [Real.mul_rpow hs0 (by linarith), Real.mul_rpow hs0 (by linarith)]
    ring

private lemma symPowerSum_one_sub_two_ne_zero {θ ε : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1)
    (hθ2 : θ < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + ε) ^ θ + (1 - ε) ^ θ - 2 ≠ 0 := by
  have h0 : symPowerSum θ 1 0 = 2 := by
    simp only [symPowerSum_def, add_zero, sub_zero, Real.one_rpow]
    norm_num
  have hε_mem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
  · have hanti := strictAntiOn_symPowerSum hθ0 hlt1 zero_lt_one h0_mem hε_mem hε0
    rw [h0, symPowerSum_def] at hanti
    linarith
  · have hmono := strictMonoOn_symPowerSum hgt1 hθ2 zero_lt_one h0_mem hε_mem hε0
    rw [h0, symPowerSum_def] at hmono
    linarith

private lemma exists_localSymSum_eq_in_Icc {θ ε : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1)
    (hθ2 : θ < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N ≥ (2 : ℝ), ∀ x ≥ N, ∃ t ∈ Set.Icc 0 (ε * (approxBase θ x : ℝ)),
      localSymSum θ x t = x := by
  obtain ⟨c₁, _, hc₁, _, hasymp⟩ := approxBase_asymp hθ0
  obtain ⟨C, hC, hE⟩ := exists_abs_baseError_le hθ0 hθne
  let K : ℝ := c₁ ^ θ * |(1 + ε) ^ θ + (1 - ε) ^ θ - 2|
  have hne : |(1 + ε) ^ θ + (1 - ε) ^ θ - 2| ≠ 0 :=
    abs_ne_zero.mpr (symPowerSum_one_sub_two_ne_zero hθ0 hθne hθ2 hε0 hε1)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hc₁ θ) (lt_of_le_of_ne (abs_nonneg _) hne.symm)
  let N : ℝ := max 2 ((C / K) ^ θ)
  refine ⟨N, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hs_pos : 0 < (approxBase θ x : ℝ) := by exact_mod_cast one_le_approxBase hθ0 hx2
  have hs_low : c₁ * x ^ (1 / θ) ≤ (approxBase θ x : ℝ) := (hasymp x hx2).1
  have hs_pow : c₁ ^ θ * x ≤ (approxBase θ x : ℝ) ^ θ := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hc₁.le (Real.rpow_nonneg hx0.le _)) hs_low hθ0.le
    rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
      one_div_mul_cancel hθ0.ne', Real.rpow_one] at h1
    exact h1
  have hCK : C / K ≤ x ^ (1 / θ) := by
    have hle : (C / K) ^ θ ≤ x := (le_max_right _ _).trans hx
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC.le hK.le) θ) hle
      (div_nonneg zero_le_one hθ0.le)
    rwa [← Real.rpow_mul (div_nonneg hC.le hK.le), mul_one_div_cancel hθ0.ne',
      Real.rpow_one] at h1
  have hEx_le_Kx : |baseError θ x| ≤ K * x := by
    have h1 := hE x hx2
    have hxpow : x ^ (1 - 1 / θ) = x / x ^ (1 / θ) := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
    rw [hxpow] at h1
    have h2 : C * (x / x ^ (1 / θ)) ≤ C * (x / (C / K)) := by
      gcongr
    have h3 : C * (x / (C / K)) = K * x := by
      field_simp [hC.ne', hK.ne']
    exact h1.trans (h2.trans_eq h3)
  have hdiff_ge :
      |baseError θ x| ≤ |localSymSum θ x (ε * (approxBase θ x : ℝ)) - localSymSum θ x 0| := by
    rw [localSymSum_at_eps hθ0 hε0 hε1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos θ)]
    have h4 : K * x ≤ (approxBase θ x : ℝ) ^ θ * |(1 + ε) ^ θ + (1 - ε) ^ θ - 2| := by
      calc K * x = (c₁ ^ θ * x) * |(1 + ε) ^ θ + (1 - ε) ^ θ - 2| := by
            dsimp only [K]; ring
        _ ≤ (approxBase θ x : ℝ) ^ θ * |(1 + ε) ^ θ + (1 - ε) ^ θ - 2| :=
            mul_le_mul_of_nonneg_right hs_pow (abs_nonneg _)
    exact hEx_le_Kx.trans h4
  have h0_le : (0 : ℝ) ≤ ε * (approxBase θ x : ℝ) := mul_nonneg hε0.le hs_pos.le
  have hcont : ContinuousOn (localSymSum θ x) (Set.uIcc 0 (ε * (approxBase θ x : ℝ))) := by
    rw [Set.uIcc_of_le h0_le]
    refine (continuousOn_symPowerSum hθ0).mono ?_
    exact Set.Icc_subset_Icc_right (mul_le_of_le_one_left hs_pos.le hε1.le)
  have hI0 : localSymSum θ x 0 = x - baseError θ x := by
    rw [localSymSum_at_zero, baseError_def]
    ring
  have hmem_Icc : x ∈ Set.Icc (min (localSymSum θ x 0) (localSymSum θ x (ε * (approxBase θ x : ℝ))))
      (max (localSymSum θ x 0) (localSymSum θ x (ε * (approxBase θ x : ℝ)))) := by
    rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
    · have hE_nonpos := baseError_nonpos_of_lt_one hθ0 hlt1 hx2
      have hI_anti : localSymSum θ x (ε * (approxBase θ x : ℝ)) ≤ localSymSum θ x 0 := by
        refine (strictAntiOn_symPowerSum hθ0 hlt1 hs_pos).antitoneOn ?_ ?_ h0_le
        · exact ⟨le_rfl, hs_pos.le⟩
        · exact ⟨h0_le, mul_le_of_le_one_left hs_pos.le hε1.le⟩
      have habs : |localSymSum θ x (ε * (approxBase θ x : ℝ)) - localSymSum θ x 0| =
          localSymSum θ x 0 - localSymSum θ x (ε * (approxBase θ x : ℝ)) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hI_anti)]
      rw [habs, abs_of_nonpos hE_nonpos] at hdiff_ge
      have hx_ge : localSymSum θ x (ε * (approxBase θ x : ℝ)) ≤ x := by linarith
      have hx_le : x ≤ localSymSum θ x 0 := by linarith
      rw [min_eq_right hI_anti, max_eq_left hI_anti]
      exact ⟨hx_ge, hx_le⟩
    · have hE_nonneg := baseError_nonneg_of_one_lt hgt1 hx2
      have hI_mono : localSymSum θ x 0 ≤ localSymSum θ x (ε * (approxBase θ x : ℝ)) := by
        refine (strictMonoOn_symPowerSum hgt1 hθ2 hs_pos).monotoneOn ?_ ?_ h0_le
        · exact ⟨le_rfl, hs_pos.le⟩
        · exact ⟨h0_le, mul_le_of_le_one_left hs_pos.le hε1.le⟩
      have habs : |localSymSum θ x (ε * (approxBase θ x : ℝ)) - localSymSum θ x 0| =
          localSymSum θ x (ε * (approxBase θ x : ℝ)) - localSymSum θ x 0 :=
        abs_of_nonneg (sub_nonneg.mpr hI_mono)
      rw [habs, abs_of_nonneg hE_nonneg] at hdiff_ge
      have hx_ge : localSymSum θ x 0 ≤ x := by linarith
      have hx_le : x ≤ localSymSum θ x (ε * (approxBase θ x : ℝ)) := by linarith
      rw [min_eq_left hI_mono, max_eq_right hI_mono]
      exact ⟨hx_ge, hx_le⟩
  have hivt := intermediate_value_uIcc hcont (by simpa [Set.uIcc] using hmem_Icc)
  rwa [Set.uIcc_of_le h0_le] at hivt

/-- Existence and uniqueness of the continuous offset $k_\theta(x) \in [0, s_\theta(x)]$
solving $I_{\theta, x}(t) = x$ for all sufficiently large $x \ge N$. -/
theorem existsUnique_localSymSum_eq {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ2 : θ < 2) :
    ∃ N ≥ (2 : ℝ), ∀ x ≥ N, ∃! t ∈ Set.Icc 0 (approxBase θ x : ℝ), localSymSum θ x t = x := by
  obtain ⟨N, hN2, hEx⟩ := exists_localSymSum_eq_in_Icc hθ0 hθne hθ2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, hN2, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hN2.trans hx
  have hs_pos : 0 < (approxBase θ x : ℝ) := by exact_mod_cast one_le_approxBase hθ0 hx2
  obtain ⟨t, ht, htx⟩ := hEx x hx
  have ht_mem : t ∈ Set.Icc 0 (approxBase θ x : ℝ) :=
    ⟨ht.1, ht.2.trans (by linarith)⟩
  refine ⟨t, ⟨ht_mem, htx⟩, fun s ⟨hs_mem, hsx⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
  · exact (strictAntiOn_symPowerSum hθ0 hlt1 hs_pos).injOn hs_mem ht_mem (hsx.trans htx.symm)
  · exact (strictMonoOn_symPowerSum hgt1 hθ2 hs_pos).injOn hs_mem ht_mem (hsx.trans htx.symm)

/-- Defining property of $k_\theta(x)$ for sufficiently large $x$:
there exists $N \ge 2$ such that for all $x \ge N$, $k_\theta(x) \in [0, s_\theta(x)]$ and
$I_{\theta, x}(k_\theta(x)) = x$. -/
theorem localOffset_spec {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ2 : θ < 2) :
    ∃ N ≥ (2 : ℝ), ∀ x ≥ N,
      localOffset θ x ∈ Set.Icc 0 (approxBase θ x : ℝ) ∧ localSymSum θ x (localOffset θ x) = x := by
  classical
  obtain ⟨N, hN2, huniq⟩ := existsUnique_localSymSum_eq hθ0 hθne hθ2
  refine ⟨N, hN2, fun x hx ↦ ?_⟩
  have hex : ∃ t ∈ Set.Icc 0 (approxBase θ x : ℝ), localSymSum θ x t = x := by
    obtain ⟨t, ht, _⟩ := huniq x hx
    exact ⟨t, ht⟩
  rw [localOffset_def]
  simp only [dite_eq_left, hex]
  exact Classical.choose_spec hex

/-- Little-o decay of the continuous offset: $k_\theta(x) / s_\theta(x) \to 0$ as
$x \to \infty$ for $\theta \in (0, 1) \cup (1, 2)$. -/
theorem tendsto_localOffset_div_approxBase {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ2 : θ < 2) :
    Tendsto (fun x ↦ localOffset θ x / (approxBase θ x : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨N₁, hN₁2, hEx⟩ := exists_localSymSum_eq_in_Icc hθ0 hθne hθ2 hε0 hε1
  obtain ⟨N₂, hN₂2, huniq⟩ := existsUnique_localSymSum_eq hθ0 hθne hθ2
  refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : N₂ ≤ x := (le_max_right _ _).trans hx
  have hx_ge2 : 2 ≤ x := hN₁2.trans hx1
  have hs_pos : 0 < (approxBase θ x : ℝ) := by exact_mod_cast one_le_approxBase hθ0 hx_ge2
  obtain ⟨t, ht_eps, htx⟩ := hEx x hx1
  have ht_mem : t ∈ Set.Icc 0 (approxBase θ x : ℝ) :=
    ⟨ht_eps.1, ht_eps.2.trans (mul_le_of_le_one_left hs_pos.le hε1.le)⟩
  have hex : ∃ s ∈ Set.Icc 0 (approxBase θ x : ℝ), localSymSum θ x s = x := ⟨t, ht_mem, htx⟩
  have hk_mem : localOffset θ x ∈ Set.Icc 0 (approxBase θ x : ℝ) := by
    classical
    rw [localOffset_def]
    simp only [dite_eq_left, hex]
    exact (Classical.choose_spec hex).1
  have hk_eq_x : localSymSum θ x (localOffset θ x) = x := by
    classical
    rw [localOffset_def]
    simp only [dite_eq_left, hex]
    exact (Classical.choose_spec hex).2
  have hk_eq_t : localOffset θ x = t := by
    obtain ⟨u, _, hu⟩ := huniq x hx2
    exact (hu _ ⟨hk_mem, hk_eq_x⟩).trans (hu _ ⟨ht_mem, htx⟩).symm
  rw [Real.dist_eq, sub_zero, hk_eq_t, abs_div, abs_of_pos hs_pos,
    abs_of_nonneg ht_eps.1, div_lt_iff₀ hs_pos]
  calc t ≤ ε * (approxBase θ x : ℝ) := ht_eps.2
    _ ≤ (δ / 2) * (approxBase θ x : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hs_pos.le
    _ < δ * (approxBase θ x : ℝ) := mul_lt_mul_of_pos_right (half_lt_self hδ) hs_pos

/-- The normalized symmetric power sum $G_\theta(z) = (1 + z)^\theta + (1 - z)^\theta$. -/
@[expose] noncomputable def unitSymSum (θ z : ℝ) : ℝ :=
  (1 + z) ^ θ + (1 - z) ^ θ

theorem unitSymSum_def (θ z : ℝ) :
    unitSymSum θ z = (1 + z) ^ θ + (1 - z) ^ θ := by
  rfl

/-- Explicit derivative formula for $G_\theta(z)$ when $1 + z \ne 0$ and $1 - z \ne 0$. -/
theorem hasDerivAt_unitSymSum {θ z : ℝ} (hz1 : 1 + z ≠ 0) (hz2 : 1 - z ≠ 0) :
    HasDerivAt (unitSymSum θ) (θ * (1 + z) ^ (θ - 1) - θ * (1 - z) ^ (θ - 1)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ θ) (θ * (1 + z) ^ (θ - 1)) z := by
    simpa [one_mul, mul_one] using ((hasDerivAt_id z).const_add 1).rpow_const (Or.inl hz1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ θ) (-θ * (1 - z) ^ (θ - 1)) z := by
    simpa [mul_neg, neg_mul] using ((hasDerivAt_id z).const_sub 1).rpow_const (Or.inl hz2)
  have hsum : HasDerivAt (unitSymSum θ)
      (θ * (1 + z) ^ (θ - 1) + -θ * (1 - z) ^ (θ - 1)) z := h1.add h2
  convert hsum using 1
  ring

private noncomputable def unitSymSumD1 (θ z : ℝ) : ℝ :=
  θ * (1 + z) ^ (θ - 1) - θ * (1 - z) ^ (θ - 1)

private noncomputable def unitSymSumD2 (θ z : ℝ) : ℝ :=
  θ * (θ - 1) * (1 + z) ^ (θ - 2) + θ * (θ - 1) * (1 - z) ^ (θ - 2)

private noncomputable def unitSymSumD3 (θ z : ℝ) : ℝ :=
  θ * (θ - 1) * (θ - 2) * (1 + z) ^ (θ - 3) - θ * (θ - 1) * (θ - 2) * (1 - z) ^ (θ - 3)

private lemma hasDerivAt_unitSymSumD1 {θ z : ℝ} (hz1 : 1 + z ≠ 0) (hz2 : 1 - z ≠ 0) :
    HasDerivAt (unitSymSumD1 θ) (unitSymSumD2 θ z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ θ * (1 + t) ^ (θ - 1))
      (θ * (θ - 1) * (1 + z) ^ (θ - 2)) z := by
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (θ - 1))
        ((θ - 1) * (1 + z) ^ (θ - 1 - 1)) z := by
      simpa [one_mul, mul_one] using
        ((hasDerivAt_id z).const_add 1).rpow_const (p := θ - 1) (Or.inl hz1)
    convert h0.const_mul θ using 1
    ring_nf
  have h2 : HasDerivAt (fun t : ℝ ↦ θ * (1 - t) ^ (θ - 1))
      (-θ * (θ - 1) * (1 - z) ^ (θ - 2)) z := by
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (θ - 1))
        (-(θ - 1) * (1 - z) ^ (θ - 1 - 1)) z := by
      simpa [mul_neg, neg_mul] using
        ((hasDerivAt_id z).const_sub 1).rpow_const (p := θ - 1) (Or.inl hz2)
    convert h0.const_mul θ using 1
    ring_nf
  have hsub : HasDerivAt (unitSymSumD1 θ)
      (θ * (θ - 1) * (1 + z) ^ (θ - 2) - -θ * (θ - 1) * (1 - z) ^ (θ - 2)) z := h1.sub h2
  convert hsub using 1
  dsimp only [unitSymSumD2]
  ring

private lemma hasDerivAt_unitSymSumD2 {θ z : ℝ} (hz1 : 1 + z ≠ 0) (hz2 : 1 - z ≠ 0) :
    HasDerivAt (unitSymSumD2 θ) (unitSymSumD3 θ z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ θ * (θ - 1) * (1 + t) ^ (θ - 2))
      (θ * (θ - 1) * (θ - 2) * (1 + z) ^ (θ - 3)) z := by
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (θ - 2))
        ((θ - 2) * (1 + z) ^ (θ - 2 - 1)) z := by
      simpa [one_mul, mul_one] using
        ((hasDerivAt_id z).const_add 1).rpow_const (p := θ - 2) (Or.inl hz1)
    convert h0.const_mul (θ * (θ - 1)) using 1
    ring_nf
  have h2 : HasDerivAt (fun t : ℝ ↦ θ * (θ - 1) * (1 - t) ^ (θ - 2))
      (-θ * (θ - 1) * (θ - 2) * (1 - z) ^ (θ - 3)) z := by
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (θ - 2))
        (-(θ - 2) * (1 - z) ^ (θ - 2 - 1)) z := by
      simpa [mul_neg, neg_mul] using
        ((hasDerivAt_id z).const_sub 1).rpow_const (p := θ - 2) (Or.inl hz2)
    convert h0.const_mul (θ * (θ - 1)) using 1
    ring_nf
  have hsum : HasDerivAt (unitSymSumD2 θ)
      (θ * (θ - 1) * (θ - 2) * (1 + z) ^ (θ - 3) +
        -θ * (θ - 1) * (θ - 2) * (1 - z) ^ (θ - 3)) z := h1.add h2
  convert hsum using 1
  dsimp only [unitSymSumD3]
  ring

private lemma abs_unitSymSumD3_le {θ c : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |unitSymSumD3 θ c| ≤ 192 := by
  have h1c_low : (1 : ℝ) / 2 ≤ 1 + c := by linarith [hc.1]
  have h2c_low : (1 : ℝ) / 2 ≤ 1 - c := by linarith [hc.2]
  have hexp : θ - 3 ≤ 0 := by linarith
  have hp1 : (1 + c) ^ (θ - 3) ≤ (1 / 2 : ℝ) ^ (θ - 3) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h1c_low hexp
  have hp2 : (1 - c) ^ (θ - 3) ≤ (1 / 2 : ℝ) ^ (θ - 3) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h2c_low hexp
  have hp_bound : (1 / 2 : ℝ) ^ (θ - 3) ≤ 8 := by
    have h_eq : (1 / 2 : ℝ) ^ (θ - 3) = (2 : ℝ) ^ (3 - θ) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
    rw [h_eq]
    calc (2 : ℝ) ^ (3 - θ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      _ = 8 := by norm_num
  have hcoeff : |θ * (θ - 1) * (θ - 2)| ≤ 12 := by
    have ha : |θ| ≤ 2 := by rw [abs_of_pos hθ0]; exact hθ2.le
    have hb : |θ - 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hcd : |θ - 2| ≤ 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hmul : |θ| * |θ - 1| * |θ - 2| ≤ 2 * 1 * 2 :=
      mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) hcd
        (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul]
    linarith
  dsimp only [unitSymSumD3]
  have hfact :
      |θ * (θ - 1) * (θ - 2) * (1 + c) ^ (θ - 3) - θ * (θ - 1) * (θ - 2) * (1 - c) ^ (θ - 3)| =
        |θ * (θ - 1) * (θ - 2)| * |(1 + c) ^ (θ - 3) - (1 - c) ^ (θ - 3)| := by
    rw [← mul_sub, abs_mul]
  rw [hfact]
  calc |θ * (θ - 1) * (θ - 2)| * |(1 + c) ^ (θ - 3) - (1 - c) ^ (θ - 3)|
      ≤ 12 * (|(1 + c) ^ (θ - 3)| + |(1 - c) ^ (θ - 3)|) := by
          gcongr
          exact abs_sub _ _
    _ = 12 * ((1 + c) ^ (θ - 3) + (1 - c) ^ (θ - 3)) := by
          rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    _ ≤ 12 * (8 + 8) := by
          gcongr
          · exact hp1.trans hp_bound
          · exact hp2.trans hp_bound
    _ = 192 := by norm_num

private lemma contDiffOn_unitSymSum {θ : ℝ} :
    ContDiffOn ℝ 3 (unitSymSum θ) (Set.Icc (0 : ℝ) (1 / 2)) := by
  have h1 : ContDiffOn ℝ 3 (fun z : ℝ ↦ (1 + z) ^ θ) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne (fun z hz ↦ by
      change (1 : ℝ) + z ≠ 0; linarith [hz.1])
  have h2 : ContDiffOn ℝ 3 (fun z : ℝ ↦ (1 - z) ^ θ) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne (fun z hz ↦ by
      change (1 : ℝ) - z ≠ 0; linarith [hz.2])
  exact h1.add h2

private lemma iteratedDeriv_unitSymSum_three {θ c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    iteratedDeriv 3 (unitSymSum θ) c = unitSymSumD3 θ c := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have heq0 : Set.EqOn (deriv (unitSymSum θ)) (unitSymSumD1 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_unitSymSum (by linarith [hz.1]) (by linarith [hz.2])).deriv
  have heq1 : Set.EqOn (deriv (unitSymSumD1 θ)) (unitSymSumD2 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_unitSymSumD1 (by linarith [hz.1]) (by linarith [hz.2])).deriv
  have heq2 : Set.EqOn (deriv (unitSymSumD2 θ)) (unitSymSumD3 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_unitSymSumD2 (by linarith [hz.1]) (by linarith [hz.2])).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 c := hopen.mem_nhds hc_mem
  have hd1 : EventuallyEq (𝓝 c) (deriv (unitSymSum θ)) (unitSymSumD1 θ) :=
    Filter.eventuallyEq_of_mem hnhds heq0
  have hd1' : EventuallyEq (𝓝 c) (deriv (deriv (unitSymSum θ))) (deriv (unitSymSumD1 θ)) := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hd1] with y hy
    exact hy.deriv_eq
  have hd2 : EventuallyEq (𝓝 c) (deriv (unitSymSumD1 θ)) (unitSymSumD2 θ) :=
    Filter.eventuallyEq_of_mem hnhds heq1
  rw [(hd1'.trans hd2).deriv_eq]
  exact heq2 hc_mem

private lemma contDiffAt_unitSymSum_zero {θ : ℝ} :
    ContDiffAt ℝ 3 (unitSymSum θ) 0 := by
  have h1 : ContDiffAt ℝ 3 (fun z : ℝ ↦ (1 + z) ^ θ) 0 :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num)
  have h2 : ContDiffAt ℝ 3 (fun z : ℝ ↦ (1 - z) ^ θ) 0 :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num)
  exact h1.add h2

private lemma contDiffAt_unitSymSumD1_zero {θ : ℝ} :
    ContDiffAt ℝ 2 (unitSymSumD1 θ) 0 := by
  have h1 : ContDiffAt ℝ 2 (fun z : ℝ ↦ θ * (1 + z) ^ (θ - 1)) 0 :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num))
  have h2 : ContDiffAt ℝ 2 (fun z : ℝ ↦ θ * (1 - z) ^ (θ - 1)) 0 :=
    contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num))
  exact h1.sub h2

private lemma contDiffOn_unitSymSumD1 {θ : ℝ} :
    ContDiffOn ℝ 2 (unitSymSumD1 θ) (Set.Icc (0 : ℝ) (1 / 2)) := by
  have h1 : ContDiffOn ℝ 2 (fun z : ℝ ↦ θ * (1 + z) ^ (θ - 1)) (Set.Icc (0 : ℝ) (1 / 2)) :=
    contDiffOn_const.mul
      ((contDiffOn_const.add contDiffOn_id).rpow_const_of_ne (fun z hz ↦ by
        change (1 : ℝ) + z ≠ 0; linarith [hz.1]))
  have h2 : ContDiffOn ℝ 2 (fun z : ℝ ↦ θ * (1 - z) ^ (θ - 1)) (Set.Icc (0 : ℝ) (1 / 2)) :=
    contDiffOn_const.mul
      ((contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne (fun z hz ↦ by
        change (1 : ℝ) - z ≠ 0; linarith [hz.2]))
  exact h1.sub h2

private lemma iteratedDeriv_unitSymSumD1_two {θ c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    iteratedDeriv 2 (unitSymSumD1 θ) c = unitSymSumD3 θ c := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have heq1 : Set.EqOn (deriv (unitSymSumD1 θ)) (unitSymSumD2 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_unitSymSumD1 (by linarith [hz.1]) (by linarith [hz.2])).deriv
  have heq2 : Set.EqOn (deriv (unitSymSumD2 θ)) (unitSymSumD3 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_unitSymSumD2 (by linarith [hz.1]) (by linarith [hz.2])).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hd2 : EventuallyEq (𝓝 c) (deriv (unitSymSumD1 θ)) (unitSymSumD2 θ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hc_mem) heq1
  rw [hd2.deriv_eq]
  exact heq2 hc_mem

/-- Second-order Taylor approximation for $G_\theta(z)$ and derivative bound on
$[0, \varepsilon]$ for $0 < \theta < 2$ and $\varepsilon \in (0, 1/2]$. -/
theorem unitSymSum_taylor_bounds {θ ε : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {z : ℝ} (hz : z ∈ Set.Icc 0 ε) :
    |unitSymSum θ z - 2 - θ * (θ - 1) * z ^ 2| ≤ 64 * ε * z ^ 2 ∧
      |deriv (unitSymSum θ) z| ≤ (2 * θ * |θ - 1| + 96 * ε) * z := by
  have hz_half : z ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hz.1, hz.2.trans hε⟩
  have hG0 : unitSymSum θ 0 = 2 := by
    simp [unitSymSum_def]
    norm_num
  have hd0 : deriv (unitSymSum θ) 0 = 0 := by
    have hd := (hasDerivAt_unitSymSum (θ := θ) (z := 0) (by norm_num) (by norm_num)).deriv
    simpa [sub_self] using hd
  have hD1_0 : unitSymSumD1 θ 0 = 0 := by simp [unitSymSumD1]
  have hD2_0 : unitSymSumD2 θ 0 = 2 * θ * (θ - 1) := by
    simp only [unitSymSumD2, add_zero, sub_zero, Real.one_rpow, mul_one]
    ring
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq0 : Set.EqOn (deriv (unitSymSum θ)) (unitSymSumD1 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro t ht
    exact (hasDerivAt_unitSymSum (by linarith [ht.1]) (by linarith [ht.2])).deriv
  have heq1 : Set.EqOn (deriv (unitSymSumD1 θ)) (unitSymSumD2 θ) (Set.Ioo (-1 : ℝ) 1) := by
    intro t ht
    exact (hasDerivAt_unitSymSumD1 (by linarith [ht.1]) (by linarith [ht.2])).deriv
  have hd1_at0 : iteratedDeriv 1 (unitSymSum θ) 0 = 0 := by
    rw [iteratedDeriv_one]
    exact hd0
  have hd2_at0 : iteratedDeriv 2 (unitSymSum θ) 0 = 2 * θ * (θ - 1) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds h0_mem
    rw [(Filter.eventuallyEq_of_mem hnhds heq0).deriv_eq, heq1 h0_mem, hD2_0]
  have hbound1 : |unitSymSum θ z - 2 - θ * (θ - 1) * z ^ 2| ≤ 64 * ε * z ^ 2 := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · simp [hG0]
    · have hcont : ContDiffOn ℝ ((2 : ℕ) + 1 : ℕ) (unitSymSum θ) (Set.uIcc 0 z) := by
        rw [Set.uIcc_of_le hz.1]
        exact contDiffOn_unitSymSum.mono (Set.Icc_subset_Icc_right hz_half.2)
      obtain ⟨c, hc, hrem⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (f := unitSymSum θ) (x := z) (x₀ := 0)
          (n := 2) hz_pos.ne hcont
      rw [Set.uIoo_of_le hz.1] at hc
      have hc_half : c ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hc.1.le, hc.2.le.trans hz_half.2⟩
      have hc_oo : c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans_le hz_half.2⟩
      have hcd3 : |iteratedDeriv 3 (unitSymSum θ) c| ≤ 192 := by
        rw [iteratedDeriv_unitSymSum_three hc_oo]
        exact abs_unitSymSumD3_le hθ0 hθ2 hc_half
      have htaylor_eval : taylorWithinEval (unitSymSum θ) 2 (Set.uIcc 0 z) 0 z =
          2 + θ * (θ - 1) * z ^ 2 := by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have huIcc : UniqueDiffOn ℝ (Set.uIcc 0 z) := uniqueDiffOn_uIcc hz_pos.ne
        have h0_in : (0 : ℝ) ∈ Set.uIcc 0 z := Set.left_mem_uIcc
        have hit0 : iteratedDerivWithin 0 (unitSymSum θ) (Set.uIcc 0 z) 0 = 2 := by
          simp [iteratedDerivWithin_zero, hG0]
        have hit1 : iteratedDerivWithin 1 (unitSymSum θ) (Set.uIcc 0 z) 0 = 0 := by
          rw [iteratedDerivWithin_eq_iteratedDeriv huIcc
            (contDiffAt_unitSymSum_zero.of_le (by norm_num)) h0_in]
          exact hd1_at0
        have hit2 : iteratedDerivWithin 2 (unitSymSum θ) (Set.uIcc 0 z) 0 = 2 * θ * (θ - 1) := by
          rw [iteratedDerivWithin_eq_iteratedDeriv huIcc
            (contDiffAt_unitSymSum_zero.of_le (by norm_num)) h0_in]
          exact hd2_at0
        simp only [hit0, hit1, hit2, smul_eq_mul, sub_zero]
        norm_num
        ring
      rw [htaylor_eval] at hrem
      have hsub_eq : unitSymSum θ z - 2 - θ * (θ - 1) * z ^ 2 =
          iteratedDeriv 3 (unitSymSum θ) c * z ^ 3 / 6 := by
        have h3fact : (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num
        rw [sub_zero, h3fact] at hrem
        linarith
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_nonneg (pow_nonneg hz.1 3)]
      calc |iteratedDeriv 3 (unitSymSum θ) c| * z ^ 3 / 6
          ≤ 192 * z ^ 3 / 6 := by gcongr
        _ = 32 * z * z ^ 2 := by ring
        _ ≤ 64 * ε * z ^ 2 := by nlinarith [hz.2, sq_nonneg z]
  have hbound2 : |deriv (unitSymSum θ) z| ≤ (2 * θ * |θ - 1| + 96 * ε) * z := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · simp [hd0]
    · have hz_oo : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz_half.2]⟩
      rw [heq0 hz_oo]
      have hcont : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) (unitSymSumD1 θ) (Set.uIcc 0 z) := by
        rw [Set.uIcc_of_le hz.1]
        exact contDiffOn_unitSymSumD1.mono (Set.Icc_subset_Icc_right hz_half.2)
      obtain ⟨c, hc, hrem⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (f := unitSymSumD1 θ) (x := z) (x₀ := 0)
          (n := 1) hz_pos.ne hcont
      rw [Set.uIoo_of_le hz.1] at hc
      have hc_half : c ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hc.1.le, hc.2.le.trans hz_half.2⟩
      have hc_oo : c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans_le hz_half.2⟩
      have hcd3 : |iteratedDeriv 2 (unitSymSumD1 θ) c| ≤ 192 := by
        rw [iteratedDeriv_unitSymSumD1_two hc_oo]
        exact abs_unitSymSumD3_le hθ0 hθ2 hc_half
      have htaylor_eval : taylorWithinEval (unitSymSumD1 θ) 1 (Set.uIcc 0 z) 0 z =
          2 * θ * (θ - 1) * z := by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
        have huIcc : UniqueDiffOn ℝ (Set.uIcc 0 z) := uniqueDiffOn_uIcc hz_pos.ne
        have h0_in : (0 : ℝ) ∈ Set.uIcc 0 z := Set.left_mem_uIcc
        have hit0 : iteratedDerivWithin 0 (unitSymSumD1 θ) (Set.uIcc 0 z) 0 = 0 := by
          simp [iteratedDerivWithin_zero, hD1_0]
        have hit1 : iteratedDerivWithin 1 (unitSymSumD1 θ) (Set.uIcc 0 z) 0 =
            2 * θ * (θ - 1) := by
          rw [iteratedDerivWithin_eq_iteratedDeriv huIcc
            (contDiffAt_unitSymSumD1_zero.of_le (by norm_num)) h0_in, iteratedDeriv_one]
          exact (hasDerivAt_unitSymSumD1 (θ := θ) (z := 0) (by norm_num) (by norm_num)).deriv.trans
            hD2_0
        simp only [hit0, hit1, smul_eq_mul, sub_zero]
        norm_num
        ring
      rw [htaylor_eval] at hrem
      have hsub_eq : unitSymSumD1 θ z =
          2 * θ * (θ - 1) * z + iteratedDeriv 2 (unitSymSumD1 θ) c * z ^ 2 / 2 := by
        have h2fact : (((1 + 1 : ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num
        rw [sub_zero, h2fact] at hrem
        linarith
      rw [hsub_eq]
      calc |2 * θ * (θ - 1) * z + iteratedDeriv 2 (unitSymSumD1 θ) c * z ^ 2 / 2|
          ≤ |2 * θ * (θ - 1) * z| + |iteratedDeriv 2 (unitSymSumD1 θ) c * z ^ 2 / 2| :=
            abs_add_le _ _
        _ = 2 * θ * |θ - 1| * z + |iteratedDeriv 2 (unitSymSumD1 θ) c| * z ^ 2 / 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hθ0,
              abs_of_nonneg hz.1, abs_div, abs_mul, abs_two,
              abs_of_nonneg (sq_nonneg z)]
        _ ≤ 2 * θ * |θ - 1| * z + 192 * z ^ 2 / 2 := by gcongr
        _ = 2 * θ * |θ - 1| * z + 96 * z * z := by ring
        _ ≤ 2 * θ * |θ - 1| * z + 96 * ε * z := by
            gcongr
            exact hz.2
        _ = (2 * θ * |θ - 1| + 96 * ε) * z := by ring
  exact ⟨hbound1, hbound2⟩

/-- Upper bound on the continuous offset: for $\theta \in (0, 1) \cup (1, 2)$, there exist
$N \ge 2$ and $C > 0$ such that $k_\theta(x) \le C x^{1/(2\theta)}$ for all $x \ge N$. -/
theorem exists_localOffset_le_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ2 : θ < 2) :
    ∃ N ≥ (2 : ℝ), ∃ C > 0, ∀ x ≥ N, localOffset θ x ≤ C * x ^ (1 / (2 * θ)) := by
  let ε : ℝ := min (θ * |θ - 1| / 128) (1 / 2)
  have hθ_sub_pos : 0 < |θ - 1| := abs_pos.mpr (sub_ne_zero.mpr hθne)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_le_coef : 64 * ε ≤ θ * |θ - 1| / 2 := by
    have h1 : ε ≤ θ * |θ - 1| / 128 := min_le_left _ _
    linarith
  obtain ⟨N₁, hN₁2, hspec⟩ := localOffset_spec hθ0 hθne hθ2
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_localOffset_div_approxBase hθ0 hθne hθ2) ε hε0
  obtain ⟨c₁, c₂, hc₁, hc₂, hasymp⟩ := approxBase_asymp hθ0
  obtain ⟨C_E, hCE, hE⟩ := exists_abs_baseError_le hθ0 hθne
  let N : ℝ := max N₁ N₂
  let C : ℝ := Real.sqrt (2 * C_E / (θ * |θ - 1| * c₁ ^ θ) * c₂ ^ 2) + 1
  have hN2 : 2 ≤ N := hN₁2.trans (le_max_left _ _)
  refine ⟨N, hN2, C, by positivity, fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : N₂ ≤ x := (le_max_right _ _).trans hx
  have hx_ge2 : 2 ≤ x := hN₁2.trans hx1
  have hx0 : 0 < x := by linarith
  have hs_pos : 0 < (approxBase θ x : ℝ) := by exact_mod_cast one_le_approxBase hθ0 hx_ge2
  have hk_mem : localOffset θ x ∈ Set.Icc 0 (approxBase θ x : ℝ) := (hspec x hx1).1
  have hk_eq : localSymSum θ x (localOffset θ x) = x := (hspec x hx1).2
  let z : ℝ := localOffset θ x / (approxBase θ x : ℝ)
  have hz0 : 0 ≤ z := div_nonneg hk_mem.1 hs_pos.le
  have hdist := hN₂ x hx2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0] at hdist
  have hz_mem : z ∈ Set.Icc 0 ε := ⟨hz0, hdist.le⟩
  have hG_eq : unitSymSum θ z = x / (approxBase θ x : ℝ) ^ θ := by
    have hsθ_pos : 0 < (approxBase θ x : ℝ) ^ θ := Real.rpow_pos_of_pos hs_pos θ
    rw [eq_div_iff hsθ_pos.ne']
    conv_rhs => rw [← hk_eq, localSymSum_def, symPowerSum_def]
    rw [unitSymSum_def]
    have h1 : 1 + z = ((approxBase θ x : ℝ) + localOffset θ x) / (approxBase θ x : ℝ) := by
      dsimp only [z]
      field_simp [hs_pos.ne']
    have h2 : 1 - z = ((approxBase θ x : ℝ) - localOffset θ x) / (approxBase θ x : ℝ) := by
      dsimp only [z]
      field_simp [hs_pos.ne']
    rw [h1, h2, Real.div_rpow (by linarith [hk_mem.1]) hs_pos.le,
      Real.div_rpow (by linarith [hk_mem.2]) hs_pos.le]
    field_simp [hsθ_pos.ne']
  have hG_sub : unitSymSum θ z - 2 = baseError θ x / (approxBase θ x : ℝ) ^ θ := by
    have hsθ_ne : (approxBase θ x : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hs_pos θ).ne'
    rw [hG_eq, baseError_def]
    field_simp [hsθ_ne]
  have hquad : (θ * |θ - 1| / 2) * z ^ 2 ≤ |baseError θ x| / (approxBase θ x : ℝ) ^ θ := by
    have htaylor := (unitSymSum_taylor_bounds hθ0 hθ2 hε0 hε_le_half hz_mem).1
    rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
    · have habs : |θ - 1| = 1 - θ := by rw [abs_of_neg (by linarith)]; ring
      have hupp := (abs_le.mp htaylor).2
      have h1 : unitSymSum θ z - 2 ≤ (θ * (θ - 1) + 64 * ε) * z ^ 2 := by linarith
      have h2 : θ * (θ - 1) + 64 * ε ≤ -(θ * |θ - 1| / 2) := by
        rw [habs]
        have hcoef : 64 * ε ≤ θ * (1 - θ) / 2 := by rwa [habs] at hε_le_coef
        have hneg : θ * (θ - 1) = -(θ * (1 - θ)) := by ring
        linarith
      have h3 : unitSymSum θ z - 2 ≤ -(θ * |θ - 1| / 2) * z ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg z))
      rw [hG_sub] at h3
      have hE_neg : |baseError θ x| = -baseError θ x :=
        abs_of_nonpos (baseError_nonpos_of_lt_one hθ0 hlt1 hx_ge2)
      rw [hE_neg, neg_div]
      linarith
    · have habs : |θ - 1| = θ - 1 := abs_of_pos (by linarith)
      have hlow := (abs_le.mp htaylor).1
      have h1 : (θ * (θ - 1) - 64 * ε) * z ^ 2 ≤ unitSymSum θ z - 2 := by linarith
      have h2 : θ * |θ - 1| / 2 ≤ θ * (θ - 1) - 64 * ε := by
        rw [habs]
        have hcoef : 64 * ε ≤ θ * (θ - 1) / 2 := by rwa [habs] at hε_le_coef
        linarith
      have h3 : (θ * |θ - 1| / 2) * z ^ 2 ≤ unitSymSum θ z - 2 :=
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg z)).trans h1
      rw [hG_sub] at h3
      have hE_pos : |baseError θ x| = baseError θ x :=
        abs_of_nonneg (baseError_nonneg_of_one_lt hgt1 hx_ge2)
      rwa [hE_pos]
  have hs_low : c₁ * x ^ (1 / θ) ≤ (approxBase θ x : ℝ) := (hasymp x hx_ge2).1
  have hs_upp : (approxBase θ x : ℝ) ≤ c₂ * x ^ (1 / θ) := (hasymp x hx_ge2).2
  have hsθ_low : c₁ ^ θ * x ≤ (approxBase θ x : ℝ) ^ θ := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hc₁.le (Real.rpow_nonneg hx0.le _)) hs_low hθ0.le
    rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
      one_div_mul_cancel hθ0.ne', Real.rpow_one] at h1
    exact h1
  have hk_sq : (localOffset θ x) ^ 2 ≤
      (2 * C_E / (θ * |θ - 1| * c₁ ^ θ) * c₂ ^ 2) * x ^ (1 / θ) := by
    have hcoef_pos : 0 < θ * |θ - 1| / 2 := by positivity
    have hmul : (localOffset θ x) ^ 2 = z ^ 2 * (approxBase θ x : ℝ) ^ 2 := by
      dsimp only [z]
      field_simp [hs_pos.ne']
    have hz_sq : z ^ 2 ≤ (2 * C_E * x ^ (1 - 1 / θ)) / (θ * |θ - 1| * (c₁ ^ θ * x)) := by
      have h1 : z ^ 2 ≤ (|baseError θ x| / (approxBase θ x : ℝ) ^ θ) / (θ * |θ - 1| / 2) :=
        (le_div_iff₀' hcoef_pos).mpr hquad
      have h2 : |baseError θ x| / (approxBase θ x : ℝ) ^ θ ≤
          (C_E * x ^ (1 - 1 / θ)) / (c₁ ^ θ * x) :=
        div_le_div₀ (by positivity) (hE x hx_ge2) (by positivity) hsθ_low
      have h3 : (|baseError θ x| / (approxBase θ x : ℝ) ^ θ) / (θ * |θ - 1| / 2) ≤
          (C_E * x ^ (1 - 1 / θ)) / (c₁ ^ θ * x) / (θ * |θ - 1| / 2) :=
        div_le_div_of_nonneg_right h2 hcoef_pos.le
      refine h1.trans (h3.trans_eq ?_)
      ring
    have hs2 : (approxBase θ x : ℝ) ^ 2 ≤ c₂ ^ 2 * x ^ (2 / θ) := by
      calc (approxBase θ x : ℝ) ^ 2 ≤ (c₂ * x ^ (1 / θ)) ^ 2 :=
            pow_le_pow_left₀ hs_pos.le hs_upp 2
        _ = c₂ ^ 2 * (x ^ (1 / θ)) ^ 2 := by ring
        _ = c₂ ^ 2 * x ^ (2 / θ) := by
            rw [← Real.rpow_natCast (x ^ (1 / θ)) 2, ← Real.rpow_mul hx0.le]
            congr 2
            ring
    have hprod := mul_le_mul hz_sq hs2 (sq_nonneg _) (by positivity)
    have hpow_simp : x ^ (1 - 1 / θ) / x * x ^ (2 / θ) = x ^ (1 / θ) := by
      have hsub : x ^ (1 - 1 / θ) / x = x ^ (-(1 / θ)) := by
        rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_neg hx0.le, div_div, mul_comm _ x,
          ← div_div, div_self hx0.ne', one_div]
      rw [hsub, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [hmul]
    refine hprod.trans_eq ?_
    calc (2 * C_E * x ^ (1 - 1 / θ)) / (θ * |θ - 1| * (c₁ ^ θ * x)) * (c₂ ^ 2 * x ^ (2 / θ))
        = (2 * C_E / (θ * |θ - 1| * c₁ ^ θ) * c₂ ^ 2) * (x ^ (1 - 1 / θ) / x * x ^ (2 / θ)) := by
            ring
      _ = (2 * C_E / (θ * |θ - 1| * c₁ ^ θ) * c₂ ^ 2) * x ^ (1 / θ) := by rw [hpow_simp]
  have hsqrt := Real.sqrt_le_sqrt hk_sq
  rw [Real.sqrt_sq hk_mem.1, Real.sqrt_mul (by positivity)] at hsqrt
  have hsqrt_x : Real.sqrt (x ^ (1 / θ)) = x ^ (1 / (2 * θ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  rw [hsqrt_x] at hsqrt
  have hC_le : Real.sqrt (2 * C_E / (θ * |θ - 1| * c₁ ^ θ) * c₂ ^ 2) ≤ C := by
    dsimp only [C]
    linarith
  exact hsqrt.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hx0.le _))

end Papers.arxiv_2503_15789
