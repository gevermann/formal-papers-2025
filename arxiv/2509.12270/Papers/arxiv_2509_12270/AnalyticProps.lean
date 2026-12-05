module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Octavian Agratini, Radu
   Paltanea, "A complete asymptotic expansion for the semi-exponential Post-Widder operators",
   arXiv:2509.12270, https://arxiv.org/abs/2509.12270. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12270.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Properties of the Semi-Exponential Post--Widder Operators

Well-definedness, integral and Bessel representations, positivity, monotonicity,
Cauchy--Schwarz inequality, and kernel/operator differential equations for $P_n^\beta$ on the
exponential-growth spaces $E_A[0, \infty)$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_12270.integrableOn_rescaled_of_expGrowth`,
  `Papers.arxiv_2509_12270.summable_semiExpPW_of_expGrowth`,
  `Papers.arxiv_2509_12270.integrableOn_mul_exp_neg_div_of_expGrowth`,
  `Papers.arxiv_2509_12270.semiExpPW_eq_usual`: well-definedness on $E_A[0, \infty)$ for
  $n > A x$ and equivalence of the rescaled and usual series forms.
- `Papers.arxiv_2509_12270.summable_semiExpKernel_series`,
  `Papers.arxiv_2509_12270.integrableOn_semiExpKernel_mul`,
  `Papers.arxiv_2509_12270.semiExpPW_eq_integral_kernel`: kernel integral representation
  $(P_n^\beta f)(x) = \int_0^\infty W_\beta(n, x, t) f(t)\,dt$.
- `Papers.arxiv_2509_12270.semiExpPW_add`, `Papers.arxiv_2509_12270.semiExpPW_smul`,
  `Papers.arxiv_2509_12270.semiExpPW_sub`, `Papers.arxiv_2509_12270.semiExpPW_nonneg`,
  `Papers.arxiv_2509_12270.semiExpPW_mono`, `Papers.arxiv_2509_12270.abs_semiExpPW_le`,
  `Papers.arxiv_2509_12270.sq_semiExpPW_mul_le`: linearity, positivity, monotonicity, and
  Cauchy--Schwarz inequality for $P_n^\beta$.
- `Papers.arxiv_2509_12270.semiExpPW_zero_beta`,
  `Papers.arxiv_2509_12270.kernelSeries_eq_besselI`,
  `Papers.arxiv_2509_12270.semiExpKernel_eq_besselI`,
  `Papers.arxiv_2509_12270.semiExpPW_eq_integral_besselI`,
  `Papers.arxiv_2509_12270.regularizedHGFun_eq_rpow_besselI`,
  `Papers.arxiv_2509_12270.semiExpPW_eq_postWidder_hypergeom`: classical Post--Widder
  ($\beta = 0$) integral representation, modified Bessel $I_{n-1}$, and ${}_0F_1$
  representations.
- `Papers.arxiv_2509_12270.semiExpKernel_hasDerivAt`,
  `Papers.arxiv_2509_12270.semiExpPW_hasDerivAt`,
  `Papers.arxiv_2509_12270.semiExpPW_monom_recurrence`: differential equations for
  $W_\beta$ and $P_n^\beta$, and the monomial moment recurrence.

## Source correspondence

Source: `semi-exp-type-PW-V12-arXiv.tex` (`arXiv:2509.12270`):

- Section 1 (lines 144--236): kernel differential equation (lines 144--146), Eq. (1), Eq. (2),
  Eq. (3),
  classical Post--Widder $\beta = 0$ integral representation (lines 188--194), modified Bessel
  $I_{n-1}$ identities (lines 195--212), ${}_0F_1$ relation (lines 213--226), and Eq. (4).
- Section 3 (lines 436--441): monomial moment recurrence `semiExpPW_monom_recurrence`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_12270

section Helpers

private lemma gamma_nat_add {n : ℕ} (hn : 1 ≤ n) (ν : ℕ) :
    Real.Gamma ((n : ℝ) + ν) = ((n - 1 + ν).factorial : ℝ) := by
  have hcast : (n : ℝ) + ν = ((n - 1 + ν : ℕ) : ℝ) + 1 := by
    have : n - 1 + ν + 1 = n + ν := by omega
    exact_mod_cast this.symm
  rw [hcast, Real.Gamma_nat_eq_factorial]

private lemma psi_mul_mem_expGrowthSubmodule {f : ℝ → ℝ} {A ε : ℝ} (hε : 0 < ε) (x : ℝ)
    (hf : f ∈ expGrowthSubmodule A) :
    (fun t ↦ psi x t * f t) ∈ expGrowthSubmodule (A + ε) := by
  rw [mem_expGrowthSubmodule] at hf ⊢
  rcases hf with ⟨hf_loc, C, hC, hf_bd⟩
  have hcont : ContinuousOn (psi x) (Set.Ici 0) := by
    rw [psi_def]; exact (continuous_id.sub continuous_const).continuousOn
  refine ⟨hf_loc.continuousOn_mul hcont isClosed_Ici.isLocallyClosed,
    C * (1 / ε + |x| + 1), by positivity, fun t ht ↦ ?_⟩
  have h1 : t ≤ (1 / ε) * Real.exp (ε * t) := by
    calc t = (1 / ε) * (ε * t) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * Real.exp (ε * t) := by gcongr; linarith [Real.add_one_le_exp (ε * t)]
  have h2 : |x| ≤ |x| * Real.exp (ε * t) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hε.le ht))
  have hexp0 : 0 ≤ Real.exp (ε * t) := (Real.exp_pos _).le
  have hpsi : |psi x t| ≤ (1 / ε + |x| + 1) * Real.exp (ε * t) := by
    rw [psi_apply]
    calc |t - x| ≤ |t| + |x| := abs_sub _ _
      _ = t + |x| := by rw [abs_of_nonneg ht]
      _ ≤ (1 / ε) * Real.exp (ε * t) + |x| * Real.exp (ε * t) := add_le_add h1 h2
      _ ≤ (1 / ε + |x| + 1) * Real.exp (ε * t) := by nlinarith
  calc |psi x t * f t| = |psi x t| * |f t| := abs_mul _ _
    _ ≤ ((1 / ε + |x| + 1) * Real.exp (ε * t)) * (C * Real.exp (A * t)) :=
      mul_le_mul hpsi (hf_bd t ht) (abs_nonneg _) (by positivity)
    _ = C * (1 / ε + |x| + 1) * Real.exp ((A + ε) * t) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma aestronglyMeasurable_Ioi {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0)) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
  hf.aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self

end Helpers

section IntegrabilityAndUsualForm

/-- Integrability of the `ν`-th unrescaled integrand on `(0, ∞)` for $f \in E_A[0, \infty)$
whenever $0 < x$ and $A x < n$. -/
theorem integrableOn_mul_exp_neg_div_of_expGrowth {n : ℕ} {f : ℝ → ℝ} {A x : ℝ} (hx : 0 < x)
    (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) (ν : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t)
      (Set.Ioi 0) := by
  rw [mem_expGrowthSubmodule] at hf
  rcases hf with ⟨hf_loc, C, hC, hf_bd⟩
  have hb : 0 < (n : ℝ) / x - A := sub_pos.mpr ((lt_div_iff₀ hx).mpr hAx)
  have hdom := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) hb).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t)
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x)))
      |>.aestronglyMeasurable.mul (aestronglyMeasurable_Ioi hf_loc)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _),
    abs_of_pos (Real.exp_pos _)]
  calc t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * |f t|
      ≤ t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * (C * Real.exp (A * t)) := by
        gcongr; exact hf_bd t ht0
    _ = C * (t ^ (n - 1 + ν) * Real.exp (-(((n : ℝ) / x - A) * t))) := by
        rw [show t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * (C * Real.exp (A * t)) =
            C * (t ^ (n - 1 + ν) * (Real.exp (-(n : ℝ) * t / x) * Real.exp (A * t))) by ring,
          ← Real.exp_add]
        congr 3; ring

/-- Integrability of the `ν`-th rescaled integrand on `(0, ∞)` for $f \in E_A[0, \infty)$
whenever $1 \le n$, $0 \le x$, and $A x < n$. -/
theorem integrableOn_rescaled_of_expGrowth {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) (ν : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) one_pos).mul_const
      (f 0)).congr (ae_of_all _ fun t ↦ by simp)
  · have hc : 0 < x / (n : ℝ) := by positivity
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * u / x) * f u) 0 hc).mpr
      (by simpa only [mul_zero] using integrableOn_mul_exp_neg_div_of_expGrowth hx_pos hf hAx ν)
    refine (hcomp.const_mul ((x / (n : ℝ)) ^ (n - 1 + ν))⁻¹).congr (ae_of_all _ fun t ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hpow_ne : (x / (n : ℝ)) ^ (n - 1 + ν) ≠ 0 := by positivity
    dsimp only
    rw [mul_pow, show -(n : ℝ) * (x / (n : ℝ) * t) / x = -t by field_simp [hn_ne, hx_ne],
      show x / (n : ℝ) * t = x * t / n by ring]
    field_simp [hpow_ne]

private lemma semiExpPW_term_norm_le (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x C : ℝ}
    (hx : 0 ≤ x) (hC : 0 < C) (hf_bd : ∀ t ≥ 0, |f t| ≤ C * Real.exp (A * t))
    (hAx : A * x < n) (ν : ℕ) :
    ‖((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)‖ ≤
      (C / (1 - A * x / (n : ℝ)) ^ n) *
        ((|β * x| / (1 - A * x / (n : ℝ))) ^ ν / (ν.factorial : ℝ)) := by
  set a : ℝ := 1 - A * x / (n : ℝ)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < n)).mpr hAx)
  have hdom_int := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) ha).const_mul C
  have hint_le : ∫ t in Set.Ioi (0 : ℝ),
      ‖t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), C * (t ^ (n - 1 + ν) * Real.exp (-(a * t))) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _),
      abs_of_pos (Real.exp_pos _)]
    calc t ^ (n - 1 + ν) * Real.exp (-t) * |f (x * t / n)|
        ≤ t ^ (n - 1 + ν) * Real.exp (-t) * (C * Real.exp (A * (x * t / n))) := by
          gcongr; exact hf_bd _ (by positivity)
      _ = C * (t ^ (n - 1 + ν) * Real.exp (-(a * t))) := by
          rw [show t ^ (n - 1 + ν) * Real.exp (-t) * (C * Real.exp (A * (x * t / n))) =
              C * (t ^ (n - 1 + ν) * (Real.exp (-t) * Real.exp (A * (x * t / n)))) by ring,
            ← Real.exp_add]
          congr 3; dsimp [a]; ring
  have heval : ∫ t in Set.Ioi (0 : ℝ), C * (t ^ (n - 1 + ν) * Real.exp (-(a * t))) =
      C * (((n - 1 + ν).factorial : ℝ) / a ^ (n + ν)) := by
    rw [MeasureTheory.integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) ha,
      show n - 1 + ν + 1 = n + ν by omega]
  have hnorm_int := (norm_integral_le_integral_norm _).trans (hint_le.trans_eq heval)
  rw [norm_mul, gamma_nat_add hn ν, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))]
  calc (|β * x| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
        ‖∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)‖
      ≤ (|β * x| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
          (C * (((n - 1 + ν).factorial : ℝ) / a ^ (n + ν))) := by gcongr
    _ = (C / a ^ n) * ((|β * x| / a) ^ ν / (ν.factorial : ℝ)) := by
        have hfac : ((n - 1 + ν).factorial : ℝ) ≠ 0 := by positivity
        rw [pow_add, div_pow]; field_simp [hfac, ha.ne']

/-- Summability of the series defining $(P_n^\beta f)(x)$ for $f \in E_A[0, \infty)$ when
$1 \le n$, $0 \le x$, and $A x < n$. -/
theorem summable_semiExpPW_of_expGrowth (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    Summable (fun ν : ℕ ↦
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) := by
  rw [mem_expGrowthSubmodule] at hf
  rcases hf with ⟨_, C, hC, hf_bd⟩
  exact ((Real.summable_pow_div_factorial (|β * x| / (1 - A * x / (n : ℝ)))).mul_left
    (C / (1 - A * x / (n : ℝ)) ^ n)).of_norm_bounded fun ν ↦
    semiExpPW_term_norm_le β hn hx hC hf_bd hAx ν

/-- Equivalence between the rescaled series definition and the unrescaled series representation for
$1 \le n$, $0 < x$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_eq_usual (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 < x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n f x =
      Real.exp (-β * x) * ((n : ℝ) / x) ^ n *
        ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t := by
  rw [semiExpPW_eq_of_pos β hn]
  have hsum := summable_semiExpPW_of_expGrowth β hn hx.le hf hAx
  have hterm (ν : ℕ) :
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n) =
        ((n : ℝ) / x) ^ n *
          ((((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t) := by
    have hc : 0 < x / (n : ℝ) := by positivity
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * u / x) * f u) 0 hc
    simp only [mul_zero, smul_eq_mul] at hcv
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx.ne'
    have hpow_ne : (x / (n : ℝ)) ^ (n - 1 + ν) ≠ 0 := by positivity
    have hcv' : (x / (n : ℝ)) ^ (n - 1 + ν) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n) =
        (x / (n : ℝ))⁻¹ *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * u / x) * f u := by
      rw [← MeasureTheory.integral_const_mul, ← hcv]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_pow, show -(n : ℝ) * (x / (n : ℝ) * t) / x = -t by field_simp [hn_ne, hx_ne],
        show x / (n : ℝ) * t = x * t / n by ring]; ring
    have h1 := congrArg (((x / (n : ℝ)) ^ (n - 1 + ν))⁻¹ * ·) hcv'
    rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul, ← mul_assoc] at h1
    have hpow_eq : ((x / (n : ℝ)) ^ (n - 1 + ν))⁻¹ * (x / (n : ℝ))⁻¹ = ((n : ℝ) / x) ^ (n + ν) := by
      rw [inv_div, ← inv_pow, inv_div, ← pow_succ, show n - 1 + ν + 1 = n + ν by omega]
    rw [h1, hpow_eq, pow_add,
      show (n : ℝ) * β = β * x * ((n : ℝ) / x) by field_simp [hx_ne], mul_pow]
    ring
  have hsum_right : Summable (fun ν : ℕ ↦
      (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t) := by
    have heq : (fun ν : ℕ ↦
        (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t) =
        fun ν : ℕ ↦ (((n : ℝ) / x) ^ n)⁻¹ *
          (((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) := by
      ext ν; rw [hterm ν, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [heq]; exact hsum.mul_left _
  simp_rw [hterm]
  rw [hsum_right.tsum_mul_left, mul_assoc]

end IntegrabilityAndUsualForm

section KernelRepresentation

/-- Summability of the power series in the kernel $W_\beta(n, x, t)$ for $1 \le n$ and
$0 \le t$. -/
theorem summable_semiExpKernel_series (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun ν : ℕ ↦
      (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) * t ^ (n - 1 + ν)) := by
  have hsum := (Real.summable_pow_div_factorial (|(n : ℝ) * β| * t)).mul_left (t ^ (n - 1))
  refine hsum.of_norm_bounded fun ν ↦ ?_
  rw [gamma_nat_add hn ν, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ)),
    abs_of_nonneg (pow_nonneg ht _), pow_add, mul_pow]
  have hfac : (1 : ℝ) ≤ ((n - 1 + ν).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n - 1 + ν))
  calc (|(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
        (t ^ (n - 1) * t ^ ν)
      ≤ (|(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * 1)) * (t ^ (n - 1) * t ^ ν) := by gcongr
    _ = t ^ (n - 1) * (|(n : ℝ) * β| ^ ν * t ^ ν / (ν.factorial : ℝ)) := by rw [mul_one]; ring

private lemma kernelSeries_eq_rpow_regularizedHGFun (β : ℝ) (n : ℕ) (t : ℝ) :
    (∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        t ^ (n - 1 + ν)) =
      t ^ (n - 1) * (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re := by
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (n : ℝ) ((n : ℝ) * β * t)
  rw [Complex.ofReal_natCast] at hsum
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun ν ↦ ?_
  rw [pow_add, mul_pow]; ring

private lemma semiExpKernel_eq_regularizedHGFun (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    semiExpKernel β n x t =
      Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n * t ^ (n - 1) *
        (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re := by
  rw [semiExpKernel_eq_of_pos hn hx ht, kernelSeries_eq_rpow_regularizedHGFun β n t]; ring

private lemma continuousOn_semiExpKernel (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (semiExpKernel β n x) (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦
      Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n * t ^ (n - 1) *
        (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n * t ^ (n - 1)).mul
      (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
        (f := fun t : ℝ ↦ ((n : ℝ), (n : ℝ) * β * t)) (by fun_prop))
  exact hcont.continuousOn.congr fun t ht ↦ semiExpKernel_eq_regularizedHGFun β hn hx ht

private lemma kernelSeries_abs_le (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : 0 < ε) :
    |(Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re| ≤
      ((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t) := by
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (n : ℝ) ((n : ℝ) * β * t)
  rw [Complex.ofReal_natCast] at hsum
  set u : ℝ := Real.sqrt (|(n : ℝ) * β| * t)
  have hterm_le (ν : ℕ) :
      ‖((n : ℝ) * β * t) ^ ν / ((ν.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν))‖ ≤
        ((n - 1).factorial : ℝ)⁻¹ * Real.exp u * (u ^ ν / (ν.factorial : ℝ)) := by
    rw [gamma_nat_add hn ν, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))]
    have hchoose : (n - 1).factorial * ν.factorial ≤ (n - 1 + ν).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 ≤ n - 1 + ν)
      rw [Nat.add_sub_cancel_left] at hmul
      have hpos : 0 < (n - 1 + ν).choose (n - 1) := Nat.choose_pos (by omega)
      nlinarith
    have hle : ((n - 1).factorial : ℝ) * ((ν.factorial : ℝ) * (ν.factorial : ℝ)) ≤
        (ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ) := by
      have hle_real : ((n - 1).factorial : ℝ) * (ν.factorial : ℝ) ≤
          ((n - 1 + ν).factorial : ℝ) := by exact_mod_cast hchoose
      nlinarith [show (0 : ℝ) < ν.factorial by positivity]
    have hfac_inv : ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))⁻¹ ≤
        ((n - 1).factorial : ℝ)⁻¹ * ((ν.factorial : ℝ) * (ν.factorial : ℝ))⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) hle
    have harg_abs : |(n : ℝ) * β * t| ^ ν = u ^ (2 * ν) := by
      rw [pow_mul, Real.sq_sqrt (by positivity), abs_mul, abs_of_nonneg ht]
    have hpow_le := Real.pow_div_factorial_le_exp u (Real.sqrt_nonneg _) ν
    calc |(n : ℝ) * β * t| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))
        = u ^ (2 * ν) * ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))⁻¹ := by
          rw [harg_abs, div_eq_mul_inv]
      _ ≤ u ^ (2 * ν) *
            (((n - 1).factorial : ℝ)⁻¹ * ((ν.factorial : ℝ) * (ν.factorial : ℝ))⁻¹) := by
          gcongr
      _ = ((n - 1).factorial : ℝ)⁻¹ * (u ^ ν / (ν.factorial : ℝ)) *
            (u ^ ν / (ν.factorial : ℝ)) := by
          rw [two_mul, pow_add]; ring
      _ ≤ ((n - 1).factorial : ℝ)⁻¹ * Real.exp u * (u ^ ν / (ν.factorial : ℝ)) := by gcongr
  have hsum_bd := (Real.summable_pow_div_factorial u).mul_left
    (((n - 1).factorial : ℝ)⁻¹ * Real.exp u)
  have hnorm_sum := hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htsum_bd : |(Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re| ≤
      ((n - 1).factorial : ℝ)⁻¹ * Real.exp (2 * u) := by
    rw [← hsum.tsum_eq]
    have h1 := (Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hnorm_sum
    have h2 := hnorm_sum.tsum_le_tsum hterm_le hsum_bd
    have hexp_tsum : ∑' ν : ℕ, u ^ ν / (ν.factorial : ℝ) = Real.exp u := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h3 : ∑' ν : ℕ, ((n - 1).factorial : ℝ)⁻¹ * Real.exp u * (u ^ ν / (ν.factorial : ℝ)) =
        ((n - 1).factorial : ℝ)⁻¹ * Real.exp (2 * u) := by
      rw [tsum_mul_left, hexp_tsum, mul_assoc, ← Real.exp_add, ← two_mul]
    exact h1.trans (h2.trans_eq h3)
  have hamgm : 2 * u ≤ |(n : ℝ) * β| / ε + ε * t := by
    have hsq1 : (Real.sqrt (ε * t)) ^ 2 = ε * t := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (|(n : ℝ) * β| / ε)) ^ 2 = |(n : ℝ) * β| / ε :=
      Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt (ε * t) * Real.sqrt (|(n : ℝ) * β| / ε) = u := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hε.ne']
    linarith [two_mul_le_add_sq (Real.sqrt (ε * t)) (Real.sqrt (|(n : ℝ) * β| / ε))]
  calc |(Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re|
      ≤ ((n - 1).factorial : ℝ)⁻¹ * Real.exp (2 * u) := htsum_bd
    _ ≤ ((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε + ε * t) := by gcongr
    _ = ((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t) := by
        rw [Real.exp_add]; ring

private lemma semiExpKernel_abs_le (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {a₀ b₀ y t ε : ℝ}
    (ha₀ : 0 < a₀) (hy₁ : a₀ ≤ y) (hy₂ : y ≤ b₀) (ht : 0 < t) (hε : 0 < ε) :
    |semiExpKernel β n y t| ≤
      Real.exp (|β| * b₀ + |(n : ℝ) * β| / ε) * ((n : ℝ) / a₀) ^ n *
        ((n - 1).factorial : ℝ)⁻¹ * (t ^ (n - 1) * Real.exp (-(((n : ℝ) / b₀ - ε) * t))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha₀ hy₁
  have ht0 : 0 ≤ t := ht.le
  rw [semiExpKernel_eq_regularizedHGFun β hn hy_pos ht, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg (by positivity) _),
    abs_of_nonneg (pow_nonneg ht0 _)]
  have hexp_y : Real.exp (-β * y - (n : ℝ) * t / y) ≤
      Real.exp (|β| * b₀) * Real.exp (-(n : ℝ) * t / b₀) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : -β * y ≤ |β| * b₀ := by
      have := le_abs_self (-β * y)
      rw [abs_mul, abs_neg, abs_of_pos hy_pos] at this
      nlinarith [abs_nonneg β]
    have h2 : (n : ℝ) * t / b₀ ≤ (n : ℝ) * t / y :=
      div_le_div_of_nonneg_left (by positivity) hy_pos hy₂
    have h2' : -(n : ℝ) * t / y ≤ -(n : ℝ) * t / b₀ := by
      simpa only [neg_mul, neg_div] using neg_le_neg h2
    calc -β * y - (n : ℝ) * t / y = -β * y + -(n : ℝ) * t / y := by ring
      _ ≤ |β| * b₀ + -(n : ℝ) * t / b₀ := add_le_add h1 h2'
  have hpow_y : ((n : ℝ) / y) ^ n ≤ ((n : ℝ) / a₀) ^ n := by gcongr
  have hser := kernelSeries_abs_le β hn ht0 hε
  calc Real.exp (-β * y - (n : ℝ) * t / y) * ((n : ℝ) / y) ^ n * t ^ (n - 1) *
        |(Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re|
      ≤ (Real.exp (|β| * b₀) * Real.exp (-(n : ℝ) * t / b₀)) * ((n : ℝ) / a₀) ^ n *
          t ^ (n - 1) *
          (((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t)) := by
        gcongr
    _ = Real.exp (|β| * b₀ + |(n : ℝ) * β| / ε) * ((n : ℝ) / a₀) ^ n *
          ((n - 1).factorial : ℝ)⁻¹ * (t ^ (n - 1) * Real.exp (-(((n : ℝ) / b₀ - ε) * t))) := by
        rw [show (Real.exp (|β| * b₀) * Real.exp (-(n : ℝ) * t / b₀)) * ((n : ℝ) / a₀) ^ n *
            t ^ (n - 1) *
            (((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t)) =
            ((n : ℝ) / a₀) ^ n * ((n - 1).factorial : ℝ)⁻¹ * t ^ (n - 1) *
            (Real.exp (|β| * b₀) * Real.exp (-(n : ℝ) * t / b₀) *
              Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t)) by ring,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          show |β| * b₀ + -(n : ℝ) * t / b₀ + |(n : ℝ) * β| / ε + ε * t =
            (|β| * b₀ + |(n : ℝ) * β| / ε) + -(((n : ℝ) / b₀ - ε) * t) by ring,
          Real.exp_add]
        ring

/-- Integrability of `W_β(n, x, t) * f t` on `(0, ∞)` for $f \in E_A[0, \infty)$ whenever
$1 \le n$, $0 < x$, and $A x < n$. -/
theorem integrableOn_semiExpKernel_mul (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 < x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    IntegrableOn (fun t : ℝ ↦ semiExpKernel β n x t * f t) (Set.Ioi 0) := by
  rw [mem_expGrowthSubmodule] at hf
  rcases hf with ⟨hf_loc, C, hC, hf_bd⟩
  set ε : ℝ := ((n : ℝ) / x - A) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [(lt_div_iff₀ hx).mpr hAx]
  set M : ℝ := Real.exp (|β| * x + |(n : ℝ) * β| / ε) * ((n : ℝ) / x) ^ n *
    ((n - 1).factorial : ℝ)⁻¹ * C
  have hdom := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) hε).const_mul M
  have hmeas := ((continuousOn_semiExpKernel β hn hx).aestronglyMeasurable measurableSet_Ioi).mul
    (aestronglyMeasurable_Ioi hf_loc)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hk := semiExpKernel_abs_le β hn hx le_rfl le_rfl ht hε
  have hf_t := hf_bd t ht0
  rw [Real.norm_eq_abs, abs_mul]
  calc |semiExpKernel β n x t| * |f t|
      ≤ (Real.exp (|β| * x + |(n : ℝ) * β| / ε) * ((n : ℝ) / x) ^ n *
          ((n - 1).factorial : ℝ)⁻¹ * (t ^ (n - 1) * Real.exp (-(((n : ℝ) / x - ε) * t)))) *
          (C * Real.exp (A * t)) :=
        mul_le_mul hk hf_t (abs_nonneg _) (by positivity)
    _ = M * (t ^ (n - 1) * Real.exp (-(ε * t))) := by
        dsimp [M]
        rw [show Real.exp (|β| * x + |(n : ℝ) * β| / ε) * ((n : ℝ) / x) ^ n *
            ((n - 1).factorial : ℝ)⁻¹ * (t ^ (n - 1) * Real.exp (-(((n : ℝ) / x - ε) * t))) *
            (C * Real.exp (A * t)) =
            Real.exp (|β| * x + |(n : ℝ) * β| / ε) * ((n : ℝ) / x) ^ n *
              ((n - 1).factorial : ℝ)⁻¹ * C *
              (t ^ (n - 1) * (Real.exp (-(((n : ℝ) / x - ε) * t)) * Real.exp (A * t))) by ring,
          ← Real.exp_add]
        congr 3; dsimp [ε]; ring

/-- Kernel integral representation $(P_n^\beta f)(x) = \int_0^\infty W_\beta(n, x, t) f(t)\,dt$
for $1 \le n$, $0 < x$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_eq_integral_kernel (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 < x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n f x = ∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * f t := by
  rw [semiExpPW_eq_usual β hn hx hf hAx]
  have hf_mem := hf
  rw [mem_expGrowthSubmodule] at hf_mem
  rcases hf_mem with ⟨_, C, hC, hf_bd⟩
  set F : ℕ → ℝ → ℝ := fun ν t ↦
    (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
      (t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t)
  have hF_int (ν : ℕ) : Integrable (F ν) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_mul_exp_neg_div_of_expGrowth hx hf hAx ν).const_mul _
  set b : ℝ := (n : ℝ) / x - A
  have hb : 0 < b := sub_pos.mpr ((lt_div_iff₀ hx).mpr hAx)
  have hF_norm_le (ν : ℕ) : ∫ t in Set.Ioi (0 : ℝ), ‖F ν t‖ ≤
      (C / b ^ n) * ((|(n : ℝ) * β| / b) ^ ν / (ν.factorial : ℝ)) := by
    have hdom := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) hb).const_mul C)
      |>.const_mul (|(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ)))
    have hint_le := integral_mono_ae (hF_int ν).norm hdom (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [gamma_nat_add hn ν, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ)),
        abs_of_nonneg (pow_nonneg ht0 _), abs_of_pos (Real.exp_pos _)]
      calc |(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ)) *
            (t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * |f t|)
          ≤ |(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ)) *
              (t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * (C * Real.exp (A * t))) := by
            gcongr; exact hf_bd t ht0
        _ = (|(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
              (C * (t ^ (n - 1 + ν) * Real.exp (-(b * t)))) := by
            congr 1
            rw [show t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * (C * Real.exp (A * t)) =
                C * (t ^ (n - 1 + ν) * (Real.exp (-(n : ℝ) * t / x) * Real.exp (A * t))) by ring,
              ← Real.exp_add]
            congr 3; dsimp [b]; ring)
    have heval : ∫ t in Set.Ioi (0 : ℝ),
        (|(n : ℝ) * β| ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
          (C * (t ^ (n - 1 + ν) * Real.exp (-(b * t)))) =
        (C / b ^ n) * ((|(n : ℝ) * β| / b) ^ ν / (ν.factorial : ℝ)) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) hb,
        show n - 1 + ν + 1 = n + ν by omega]
      have hfac : ((n - 1 + ν).factorial : ℝ) ≠ 0 := by positivity
      rw [pow_add, div_pow]; field_simp [hfac, hb.ne']
    exact hint_le.trans_eq heval
  have hF_sum : Summable fun ν ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F ν t‖ :=
    ((Real.summable_pow_div_factorial (|(n : ℝ) * β| / b)).mul_left _).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [semiExpKernel_eq_of_pos hn hx ht]
  have hF_eq : (fun ν : ℕ ↦ F ν t) = fun ν : ℕ ↦
      ((((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) * t ^ (n - 1 + ν)) *
        (Real.exp (-(n : ℝ) * t / x) * f t) := by ext ν; dsimp [F]; ring
  rw [hF_eq, (summable_semiExpKernel_series β hn ht.le).tsum_mul_right,
    show -β * x - (n : ℝ) * t / x = -β * x + -(n : ℝ) * t / x by ring, Real.exp_add]
  ring

end KernelRepresentation

section LinearityPositivityCauchySchwarz

/-- Additivity of $P_n^\beta$ on $E_A[0, \infty)$ for $1 \le n$, $0 \le x$, and $A x < n$. -/
theorem semiExpPW_add (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {A x : ℝ} (hx : 0 ≤ x)
    (hf : f ∈ expGrowthSubmodule A) (hg : g ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n (f + g) x = semiExpPW β n f x + semiExpPW β n g x := by
  rw [semiExpPW_eq_of_pos β hn, semiExpPW_eq_of_pos β hn, semiExpPW_eq_of_pos β hn]
  have hf_sum := summable_semiExpPW_of_expGrowth β hn hx hf hAx
  have hg_sum := summable_semiExpPW_of_expGrowth β hn hx hg hAx
  have hterm (ν : ℕ) :
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * (f + g) (x * t / n)) =
        ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) +
          ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * g (x * t / n)) := by
    have hsplit : (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * (f + g) (x * t / n)) =
        fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n) +
          t ^ (n - 1 + ν) * Real.exp (-t) * g (x * t / n) := by
      ext t; simp only [Pi.add_apply]; ring
    rw [hsplit, MeasureTheory.integral_add (integrableOn_rescaled_of_expGrowth hn hx hf hAx ν)
      (integrableOn_rescaled_of_expGrowth hn hx hg hAx ν), mul_add]
  simp_rw [hterm]
  rw [hf_sum.tsum_add hg_sum, mul_add]

/-- Scalar homogeneity of $P_n^\beta$ on $E_A[0, \infty)$ for $1 \le n$, $0 \le x$, and
$A x < n$. -/
theorem semiExpPW_smul (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {f : ℝ → ℝ} {A x : ℝ} (hx : 0 ≤ x)
    (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n (c • f) x = c * semiExpPW β n f x := by
  rw [semiExpPW_eq_of_pos β hn, semiExpPW_eq_of_pos β hn]
  have hf_sum := summable_semiExpPW_of_expGrowth β hn hx hf hAx
  have hterm (ν : ℕ) :
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * (c • f) (x * t / n) =
        c * (((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) := by
    have hpull : (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * (c • f) (x * t / n)) =
        fun t : ℝ ↦ c * (t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)) := by
      ext t; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hpull, MeasureTheory.integral_const_mul]; ring
  simp_rw [hterm]
  rw [hf_sum.tsum_mul_left]; ring

/-- Subtractivity of $P_n^\beta$ on $E_A[0, \infty)$ for $1 \le n$, $0 \le x$, and $A x < n$. -/
theorem semiExpPW_sub (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {A x : ℝ} (hx : 0 ≤ x)
    (hf : f ∈ expGrowthSubmodule A) (hg : g ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n (f - g) x = semiExpPW β n f x - semiExpPW β n g x := by
  have hfg : f - g = f + (-1 : ℝ) • g := by ext t; simp [sub_eq_add_neg]
  rw [hfg, semiExpPW_add β hn hx hf ((expGrowthSubmodule A).smul_mem (-1) hg) hAx,
    semiExpPW_smul β hn (-1) hx hg hAx]
  ring

/-- Positivity of $P_n^\beta$ when $\beta \ge 0$, $1 \le n$, $0 \le x$, and $A x < n$. -/
theorem semiExpPW_nonneg {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    0 ≤ semiExpPW β n f x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [semiExpPW_zero β hn]; exact hf_nn 0 le_rfl
  · rw [semiExpPW_eq_integral_kernel β hn hx_pos hf hAx]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (semiExpKernel_nonneg hβ n x t) (hf_nn t ht.le)

/-- Monotonicity of $P_n^\beta$ when $\beta \ge 0$, $1 \le n$, $0 \le x$, and $A x < n$. -/
theorem semiExpPW_mono {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hg : g ∈ expGrowthSubmodule A)
    (hAx : A * x < n) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    semiExpPW β n f x ≤ semiExpPW β n g x := by
  have hdiff := semiExpPW_nonneg hβ hn hx ((expGrowthSubmodule A).sub_mem hg hf) hAx
    fun t ht ↦ sub_nonneg.mpr (hfg t ht)
  rw [semiExpPW_sub β hn hx hg hf hAx] at hdiff
  linarith

/-- Absolute value bound $|(P_n^\beta f)(x)| \le (P_n^\beta g)(x)$ whenever $\beta \ge 0$ and
$|f(t)| \le g(t)$ for all $t \ge 0$. -/
theorem abs_semiExpPW_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hg : g ∈ expGrowthSubmodule A)
    (hAx : A * x < n) (hfg : ∀ t ≥ 0, |f t| ≤ g t) :
    |semiExpPW β n f x| ≤ semiExpPW β n g x := by
  have h1 := semiExpPW_mono hβ hn hx hf hg hAx fun t ht ↦ (le_abs_self _).trans (hfg t ht)
  have h2 := semiExpPW_mono hβ hn hx ((expGrowthSubmodule A).smul_mem (-1) hf) hg hAx
    fun t ht ↦ by simpa [Pi.smul_apply] using (neg_le_abs _).trans (hfg t ht)
  rw [semiExpPW_smul β hn (-1) hx hf hAx] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma locallyIntegrableOn_Ici_of_aestronglyMeasurable {F : ℝ → ℝ} {C A : ℝ}
    (hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0)))
    (hbd : ∀ t ≥ 0, |F t| ≤ C * Real.exp (A * t)) :
    LocallyIntegrableOn F (Set.Ici 0) := by
  rw [MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k hk_sub hk_comp
  obtain ⟨R, hR⟩ := hk_comp.isBounded.exists_pos_norm_le
  set M : ℝ := max C 0 * max (Real.exp (A * R)) (Real.exp (A * (-R)))
  have hmeas_ici : AEStronglyMeasurable F (volume.restrict (Set.Ici 0)) := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ M) k).integrableOn_compact
    hk_comp).mono' (hmeas_ici.mono_set hk_sub) ?_
  filter_upwards [ae_restrict_mem hk_comp.measurableSet] with t ht
  have ht0 : 0 ≤ t := hk_sub ht
  have ht_norm : |t| ≤ R := hR.2 t ht
  have hA_bd : Real.exp (A * t) ≤ max (Real.exp (A * R)) (Real.exp (A * (-R))) := by
    by_cases hA : 0 ≤ A
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith [(le_abs_self t).trans ht_norm]))
    · have : A ≤ 0 := le_of_not_ge hA
      exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [neg_le_abs t]))
  rw [Real.norm_eq_abs]
  exact (hbd t ht0).trans (mul_le_mul (le_max_left C 0) hA_bd (Real.exp_pos _).le (by positivity))

private lemma memLp_sqrt_kernel_mul {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {x A : ℝ}
    (hx : 0 < x) {g : ℝ → ℝ} (hg : (fun t ↦ (g t) ^ 2) ∈ expGrowthSubmodule (2 * A))
    (hAx : 2 * A * x < n) :
    MemLp (fun t ↦ Real.sqrt (semiExpKernel β n x t) * |g t|) 2
      (volume.restrict (Set.Ioi 0)) := by
  have hint := integrableOn_semiExpKernel_mul β hn hx hg hAx
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.sqrt (semiExpKernel β n x t) * |g t|)
      (volume.restrict (Set.Ioi 0)) := by
    have heq : (fun t ↦ Real.sqrt (semiExpKernel β n x t) * |g t|) =
        fun t ↦ Real.sqrt (semiExpKernel β n x t * (g t) ^ 2) := by
      ext t; rw [Real.sqrt_mul (semiExpKernel_nonneg hβ n x t), Real.sqrt_sq_eq_abs]
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  exact (MeasureTheory.memLp_two_iff_integrable_sq hmeas).mpr
    (hint.congr (ae_of_all _ fun t ↦ by
      dsimp only
      rw [mul_pow, Real.sq_sqrt (semiExpKernel_nonneg hβ n x t), sq_abs]))

/-- Cauchy--Schwarz inequality for the positive semi-exponential Post--Widder operator $P_n^\beta$
(`0 ≤ β`, `1 ≤ n`, `0 < x`). -/
theorem sq_semiExpPW_mul_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) {x A B : ℝ} (hx : 0 < x)
    {g h : ℝ → ℝ}
    (hg_loc : LocallyIntegrableOn (fun t ↦ (g t) ^ 2) (Set.Ici 0))
    (hh_loc : LocallyIntegrableOn (fun t ↦ (h t) ^ 2) (Set.Ici 0))
    (hg_bd : ∃ C₁ > 0, ∀ t ≥ 0, |g t| ≤ C₁ * Real.exp (A * t))
    (hh_bd : ∃ C₂ > 0, ∀ t ≥ 0, |h t| ≤ C₂ * Real.exp (B * t))
    (hAx : 2 * A * x < n) (hBx : 2 * B * x < n) :
    (semiExpPW β n (fun t ↦ g t * h t) x) ^ 2 ≤
      semiExpPW β n (fun t ↦ (g t) ^ 2) x * semiExpPW β n (fun t ↦ (h t) ^ 2) x := by
  rcases hg_bd with ⟨C₁, hC₁, hg_bd⟩
  rcases hh_bd with ⟨C₂, hC₂, hh_bd⟩
  have hg2_mem : (fun t ↦ (g t) ^ 2) ∈ expGrowthSubmodule (2 * A) := by
    refine mem_expGrowthSubmodule.mpr ⟨hg_loc, C₁ ^ 2, by positivity, fun t ht ↦ ?_⟩
    rw [abs_pow]
    calc |g t| ^ 2 ≤ (C₁ * Real.exp (A * t)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hg_bd t ht) 2
      _ = C₁ ^ 2 * Real.exp (2 * A * t) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hh2_mem : (fun t ↦ (h t) ^ 2) ∈ expGrowthSubmodule (2 * B) := by
    refine mem_expGrowthSubmodule.mpr ⟨hh_loc, C₂ ^ 2, by positivity, fun t ht ↦ ?_⟩
    rw [abs_pow]
    calc |h t| ^ 2 ≤ (C₂ * Real.exp (B * t)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hh_bd t ht) 2
      _ = C₂ ^ 2 * Real.exp (2 * B * t) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hg2_nn := semiExpPW_nonneg hβ hn hx.le hg2_mem hAx fun t _ ↦ sq_nonneg _
  have hh2_nn := semiExpPW_nonneg hβ hn hx.le hh2_mem hBx fun t _ ↦ sq_nonneg _
  by_cases hmeas : AEStronglyMeasurable (fun t ↦ g t * h t) (volume.restrict (Set.Ioi 0))
  · have hgh_bd : ∀ t ≥ 0, |g t * h t| ≤ (C₁ * C₂) * Real.exp ((A + B) * t) := fun t ht ↦ by
      rw [abs_mul]
      calc |g t| * |h t| ≤ (C₁ * Real.exp (A * t)) * (C₂ * Real.exp (B * t)) :=
            mul_le_mul (hg_bd t ht) (hh_bd t ht) (abs_nonneg _) (by positivity)
        _ = (C₁ * C₂) * Real.exp ((A + B) * t) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
    have hgh_mem : (fun t ↦ g t * h t) ∈ expGrowthSubmodule (A + B) :=
      mem_expGrowthSubmodule.mpr ⟨locallyIntegrableOn_Ici_of_aestronglyMeasurable hmeas hgh_bd,
        C₁ * C₂, by positivity, hgh_bd⟩
    rw [semiExpPW_eq_integral_kernel β hn hx hgh_mem (by linarith),
      semiExpPW_eq_integral_kernel β hn hx hg2_mem hAx,
      semiExpPW_eq_integral_kernel β hn hx hh2_mem hBx]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_sqrt_kernel_mul hβ hn hx hg2_mem hAx)
      (memLp_sqrt_kernel_mul hβ hn hx hh2_mem hBx)
    have hnorm : |∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * (g t * h t)| ≤
        ∫ t in Set.Ioi (0 : ℝ), |semiExpKernel β n x t * (g t * h t)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t ↦ semiExpKernel β n x t * (g t * h t))
    have habs_eq : ∫ t in Set.Ioi (0 : ℝ), |semiExpKernel β n x t * (g t * h t)| =
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.sqrt (semiExpKernel β n x t) * |g t|) *
            (Real.sqrt (semiExpKernel β n x t) * |h t|) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (semiExpKernel_nonneg hβ n x t)]
      calc semiExpKernel β n x t * (|g t| * |h t|)
          = (Real.sqrt (semiExpKernel β n x t) * Real.sqrt (semiExpKernel β n x t)) *
              (|g t| * |h t|) := by rw [Real.mul_self_sqrt (semiExpKernel_nonneg hβ n x t)]
        _ = (Real.sqrt (semiExpKernel β n x t) * |g t|) *
              (Real.sqrt (semiExpKernel β n x t) * |h t|) := by ring
    have heq_u : ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt (semiExpKernel β n x t) * |g t|) ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * (g t) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [mul_pow, Real.sq_sqrt (semiExpKernel_nonneg hβ n x t), sq_abs]
    have heq_v : ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt (semiExpKernel β n x t) * |h t|) ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * (h t) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [mul_pow, Real.sq_sqrt (semiExpKernel_nonneg hβ n x t), sq_abs]
    rw [heq_u, heq_v] at hcs
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hnorm.trans_eq habs_eq) 2).trans hcs
  · have hzero : semiExpPW β n (fun t ↦ g t * h t) x = 0 := by
      rw [semiExpPW_eq_of_pos β hn]
      have hint_zero (ν : ℕ) : ∫ t in Set.Ioi (0 : ℝ),
          t ^ (n - 1 + ν) * Real.exp (-t) * (g (x * t / n) * h (x * t / n)) = 0 := by
        refine MeasureTheory.integral_undef fun h_int ↦ hmeas ?_
        have hc : 0 < (n : ℝ) / x := by positivity
        have hcomp := (integrableOn_Ioi_comp_mul_left_iff
          (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) *
            (g (x * t / n) * h (x * t / n))) 0 hc).mpr
          (by rw [mul_zero]; exact h_int)
        have hcont : ContinuousOn
            (fun t : ℝ ↦ (((n : ℝ) / x * t) ^ (n - 1 + ν) * Real.exp (-((n : ℝ) / x * t)))⁻¹)
            (Set.Ioi 0) :=
          ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
            mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by positivity) ht.ne')) (Real.exp_ne_zero _)
        refine ((hcont.aestronglyMeasurable measurableSet_Ioi).mul
          hcomp.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hx_ne : x ≠ 0 := hx.ne'
        have hne : ((n : ℝ) / x * t) ^ (n - 1 + ν) * Real.exp (-((n : ℝ) / x * t)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by positivity) ht.ne')) (Real.exp_ne_zero _)
        dsimp only [Pi.mul_apply]
        rw [show x * ((n : ℝ) / x * t) / n = t by field_simp [hn_ne, hx_ne],
          ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      simp [hint_zero]
    rw [hzero, sq, mul_zero]
    exact mul_nonneg hg2_nn hh2_nn

end LinearityPositivityCauchySchwarz

section BesselAndHypergeometric

/-- Classical Post--Widder integral representation at $\beta = 0$:
$$(P_n^0 f)(x) = \frac{1}{\Gamma(n)} \left(\frac{n}{x}\right)^n
  \int_0^\infty t^{n-1} e^{-n t / x} f(t)\,dt$$
for $1 \le n$, $0 < x$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_zero_beta {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ} (hx : 0 < x)
    (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW 0 n f x =
      (Real.Gamma (n : ℝ))⁻¹ * ((n : ℝ) / x) ^ n *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-(n : ℝ) * t / x) * f t := by
  rw [semiExpPW_eq_usual 0 hn hx hf hAx]
  have htsum :
      (∑' ν : ℕ, (((n : ℝ) * 0) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-(n : ℝ) * t / x) * f t) =
      (Real.Gamma (n : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-(n : ℝ) * t / x) * f t := by
    rw [tsum_eq_single 0]
    · simp [div_eq_mul_inv]
    · intro ν hν
      simp [mul_zero, zero_pow hν]
  rw [htsum]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  ring

/-- Series-to-Bessel identity:
$n^n \sum_{\nu=0}^\infty \frac{(n\beta)^\nu}{\nu! \Gamma(n+\nu)} t^{n+\nu-1}
  = n (n t / \beta)^{(n-1)/2} I_{n-1}(2\sqrt{n\beta t})$
for $1 \le n$, $\beta > 0$, and $t > 0$. -/
theorem kernelSeries_eq_besselI {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) ^ n *
        ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          t ^ (n - 1 + ν) =
      (n : ℝ) * ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
        Real.besselI ((n - 1 : ℕ) : ℝ) (2 * Real.sqrt ((n : ℝ) * β * t)) := by
  set z : ℝ := 2 * Real.sqrt ((n : ℝ) * β * t)
  have hbessel := (Real.hasSum_besselI_natCast (n - 1) z).mul_left
    ((n : ℝ) * ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2))
  have hterm (ν : ℕ) :
      (n : ℝ) * ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
          ((z / 2) ^ (2 * ν + (n - 1)) / ((ν.factorial : ℝ) * ((ν + (n - 1)).factorial : ℝ))) =
        (n : ℝ) ^ n *
          ((((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) * t ^ (n - 1 + ν)) := by
    have hz2 : z / 2 = Real.sqrt ((n : ℝ) * β * t) := by dsimp [z]; ring
    have hsqrt_pow : (Real.sqrt ((n : ℝ) * β * t)) ^ (2 * ν + (n - 1)) =
        ((n : ℝ) * β * t) ^ ν * ((n : ℝ) * β * t) ^ (((n : ℝ) - 1) / 2) := by
      rw [pow_add, pow_mul, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (Real.sqrt ((n : ℝ) * β * t)) (n - 1),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Nat.cast_sub hn, Nat.cast_one]
      ring_nf
    have hrpow_prod : ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
        ((n : ℝ) * β * t) ^ (((n : ℝ) - 1) / 2) = ((n : ℝ) * t) ^ (n - 1) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show (n : ℝ) * t / β * ((n : ℝ) * β * t) = ((n : ℝ) * t) ^ 2 by field_simp [hβ.ne'],
        ← Real.rpow_natCast ((n : ℝ) * t) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring,
        Real.rpow_natCast]
    have hfac_eq : ((ν + (n - 1)).factorial : ℝ) = Real.Gamma ((n : ℝ) + ν) := by
      rw [add_comm, gamma_nat_add hn ν]
    have hn_pow : (n : ℝ) * (n : ℝ) ^ (n - 1) = (n : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hz2, hsqrt_pow, hfac_eq]
    calc (n : ℝ) * ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
          (((n : ℝ) * β * t) ^ ν * ((n : ℝ) * β * t) ^ (((n : ℝ) - 1) / 2) /
            ((ν.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν)))
        = (n : ℝ) * (((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
            ((n : ℝ) * β * t) ^ (((n : ℝ) - 1) / 2)) *
            (((n : ℝ) * β * t) ^ ν / ((ν.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν))) := by ring
      _ = ((n : ℝ) * (n : ℝ) ^ (n - 1)) *
            ((((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
              (t ^ (n - 1) * t ^ ν)) := by rw [hrpow_prod, mul_pow, mul_pow]; ring
      _ = (n : ℝ) ^ n *
            ((((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
              t ^ (n - 1 + ν)) := by rw [hn_pow, pow_add]
  rw [← (summable_semiExpKernel_series β hn ht.le).tsum_mul_left, ← hbessel.tsum_eq]
  exact tsum_congr fun ν ↦ (hterm ν).symm

/-- Modified Bessel representation of the kernel $W_\beta(n, x, t)$ for $1 \le n$ and
$\beta, x, t > 0$. -/
theorem semiExpKernel_eq_besselI {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    semiExpKernel β n x t =
      (n : ℝ) / x ^ n * Real.exp (-β * x - (n : ℝ) * t / x) *
        ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
        Real.besselI ((n - 1 : ℕ) : ℝ) (2 * Real.sqrt ((n : ℝ) * β * t)) := by
  rw [semiExpKernel_eq_of_pos hn hx ht, div_pow]
  have hker := kernelSeries_eq_besselI hβ hn ht
  calc Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) ^ n / x ^ n) *
        ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          t ^ (n - 1 + ν)
      = (Real.exp (-β * x - (n : ℝ) * t / x) / x ^ n) *
          ((n : ℝ) ^ n * ∑' ν : ℕ,
            (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) * t ^ (n - 1 + ν)) := by
        ring
    _ = (n : ℝ) / x ^ n * Real.exp (-β * x - (n : ℝ) * t / x) *
          ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) *
          Real.besselI ((n - 1 : ℕ) : ℝ) (2 * Real.sqrt ((n : ℝ) * β * t)) := by
        rw [hker]; ring

/-- Alternative Bessel $I_{n-1}$ integral representation of $(P_n^\beta f)(x)$ for $1 \le n$,
$\beta > 0$, $x > 0$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_eq_integral_besselI {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {A x : ℝ} (hx : 0 < x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n f x =
      (n : ℝ) / x ^ n * Real.exp (-β * x) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((n : ℝ) * t / β) ^ (((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * t / x) *
            Real.besselI ((n - 1 : ℕ) : ℝ) (2 * Real.sqrt ((n : ℝ) * β * t)) * f t := by
  rw [semiExpPW_eq_integral_kernel β hn hx hf hAx, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [semiExpKernel_eq_besselI hβ hn hx ht,
    show -β * x - (n : ℝ) * t / x = -β * x + -(n : ℝ) * t / x by ring, Real.exp_add]
  ring

/-- Relation between ${}_0F_1(; n; z)$ and the modified Bessel function $I_{n-1}(2\sqrt{z})$ for
$1 \le n$ and $z > 0$. -/
theorem regularizedHGFun_eq_rpow_besselI {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    Real.Gamma (n : ℝ) * (Complex.regularizedHGFun 0 {(n : ℂ)} (z : ℂ)).re =
      Real.Gamma (n : ℝ) / z ^ (((n : ℝ) - 1) / 2) *
        Real.besselI ((n - 1 : ℕ) : ℝ) (2 * Real.sqrt z) := by
  have hx : 0 < 2 * Real.sqrt z := by positivity
  have h := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (n : ℝ) hx
  have harg : (2 * Real.sqrt z) ^ 2 / 4 = z := by rw [mul_pow, Real.sq_sqrt hz.le]; ring
  have hord : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hrpow : (Real.sqrt z) ^ (1 - (n : ℝ)) = (z ^ (((n : ℝ) - 1) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le, ← Real.rpow_neg hz.le]; congr 1; ring
  rw [harg, show 2 * Real.sqrt z / 2 = Real.sqrt z by ring, hrpow, hord,
    Complex.ofReal_natCast] at h
  rw [h, hord]; ring

/-- Relation between $P_n^\beta$ and the classical Post--Widder operator $P_n^0$:
$(P_n^\beta f)(x) = e^{-\beta x} (P_n^0({}_0F_1(; n; n\beta \cdot) f))(x)$
for $1 \le n$, $0 \le x$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_eq_postWidder_hypergeom (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ}
    (hx : 0 ≤ x) (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    semiExpPW β n f x =
      Real.exp (-β * x) *
        semiExpPW 0 n
          (fun t ↦
            Real.Gamma (n : ℝ) *
              (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re * f t)
          x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have h0 : (Complex.regularizedHGFun 0 {(n : ℂ)} (0 : ℂ)).re = (Real.Gamma (n : ℝ))⁻¹ := by
      simpa [Complex.ofReal_natCast] using
        Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (n : ℝ)
    simp only [semiExpPW_zero β hn, mul_zero, Complex.ofReal_zero, Real.exp_zero, one_mul,
      semiExpPW_zero 0 hn, h0, mul_inv_cancel₀ hG_pos.ne']
  · set ε : ℝ := ((n : ℝ) / x - A) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [(lt_div_iff₀ hx_pos).mpr hAx]
    have hf_mem := hf
    rw [mem_expGrowthSubmodule] at hf_mem
    rcases hf_mem with ⟨hf_loc, C, hC, hf_bd⟩
    set g : ℝ → ℝ := fun t ↦
      Real.Gamma (n : ℝ) *
        (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re * f t
    have hg_mem : g ∈ expGrowthSubmodule (A + ε) := by
      rw [mem_expGrowthSubmodule]
      have hcont : ContinuousOn
          (fun t : ℝ ↦ Real.Gamma (n : ℝ) *
            (Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re)
          (Set.Ici 0) :=
        (continuous_const.mul (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
          (f := fun t : ℝ ↦ ((n : ℝ), (n : ℝ) * β * t)) (by fun_prop))).continuousOn
      have hG_eq : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
        simpa using gamma_nat_add hn 0
      set M : ℝ := C * Real.exp (|(n : ℝ) * β| / ε)
      refine ⟨hf_loc.continuousOn_mul hcont isClosed_Ici.isLocallyClosed,
        M, by positivity, fun t ht ↦ ?_⟩
      have hser := kernelSeries_abs_le β hn ht hε
      have hf_t := hf_bd t ht
      dsimp [g]
      rw [abs_mul, abs_mul, abs_of_pos hG_pos, hG_eq]
      calc ((n - 1).factorial : ℝ) *
            |(Complex.regularizedHGFun 0 {(n : ℂ)} (((n : ℝ) * β * t : ℝ) : ℂ)).re| * |f t|
          ≤ ((n - 1).factorial : ℝ) *
              (((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t)) *
              (C * Real.exp (A * t)) := by gcongr
        _ = M * Real.exp ((A + ε) * t) := by
            have hfac : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
            dsimp [M]
            rw [show ((n - 1).factorial : ℝ) *
                (((n - 1).factorial : ℝ)⁻¹ * Real.exp (|(n : ℝ) * β| / ε) * Real.exp (ε * t)) *
                (C * Real.exp (A * t)) =
                (((n - 1).factorial : ℝ) * ((n - 1).factorial : ℝ)⁻¹) *
                  (C * Real.exp (|(n : ℝ) * β| / ε) *
                    (Real.exp (ε * t) * Real.exp (A * t))) by ring,
              mul_inv_cancel₀ hfac, one_mul, ← Real.exp_add]
            ring_nf
    have hAεx : (A + ε) * x < n := by
      have : (A + ε) * x = (A * x + (n : ℝ)) / 2 := by dsimp [ε]; field_simp [hx_pos.ne']; ring
      linarith
    rw [semiExpPW_eq_integral_kernel β hn hx_pos hf hAx,
      semiExpPW_eq_integral_kernel 0 hn hx_pos hg_mem hAεx, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htsum : (∑' ν : ℕ, (((n : ℝ) * 0) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          t ^ (n - 1 + ν)) = t ^ (n - 1) / Real.Gamma (n : ℝ) := by
      rw [tsum_eq_single 0]
      · simp [div_eq_mul_inv, mul_comm]
      · intro ν hν; simp [mul_zero, zero_pow hν]
    have hker0 : semiExpKernel 0 n x t =
        Real.exp (-(n : ℝ) * t / x) * ((n : ℝ) / x) ^ n * (t ^ (n - 1) / Real.Gamma (n : ℝ)) := by
      rw [semiExpKernel_eq_of_pos hn hx_pos ht, htsum]
      simp only [neg_zero, zero_mul, zero_sub, neg_div, neg_mul]
    rw [hker0, semiExpKernel_eq_regularizedHGFun β hn hx_pos ht]
    dsimp [g]
    rw [show -β * x - (n : ℝ) * t / x = -β * x + -(n : ℝ) * t / x by ring, Real.exp_add]
    field_simp [hG_pos.ne']

end BesselAndHypergeometric

section DifferentialEquations

/-- First-order partial differential equation for the kernel $W_\beta(n, x, t)$:
$\frac{\partial}{\partial x} W_\beta(n, x, t) =
  \left(\frac{n(t - x)}{x^2} - \beta\right) W_\beta(n, x, t)$
for $1 \le n$, $x > 0$, and $t > 0$. -/
theorem semiExpKernel_hasDerivAt (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {x t : ℝ} (hx : 0 < x)
    (ht : 0 < t) :
    HasDerivAt (fun y ↦ semiExpKernel β n y t)
      (((n : ℝ) * (t - x) / x ^ 2 - β) * semiExpKernel β n x t) x := by
  set S : ℝ := ∑' ν : ℕ,
    (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) * t ^ (n - 1 + ν)
  have h1 : HasDerivAt (fun y : ℝ ↦ -β * y - (n : ℝ) * t / y)
      (-β + (n : ℝ) * t / x ^ 2) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ -β * y) (-β) x := by
      simpa using (hasDerivAt_id x).const_mul (-β)
    have hb : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * t / y) (-((n : ℝ) * t) / x ^ 2) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul ((n : ℝ) * t)
    convert ha.sub hb using 1; ring
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-β * y - (n : ℝ) * t / y))
      ((-β + (n : ℝ) * t / x ^ 2) * Real.exp (-β * x - (n : ℝ) * t / x)) x := by
    convert h1.exp using 1; ring
  have hdiv : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-(n : ℝ) / x ^ 2) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul (n : ℝ)
  have hprod := (hexp.mul (hdiv.pow n)).mul_const S
  have hev : (fun y : ℝ ↦ semiExpKernel β n y t) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Real.exp (-β * y - (n : ℝ) * t / y) * ((n : ℝ) / y) ^ n * S := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact semiExpKernel_eq_of_pos hn hy ht
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [semiExpKernel_eq_of_pos hn hx ht,
    show (∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
      t ^ (n - 1 + ν)) = S from rfl]
  simp only [Pi.pow_apply]
  rw [show ((n : ℝ) / x) ^ n = ((n : ℝ) / x) * ((n : ℝ) / x) ^ (n - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hn]]
  field_simp [hx.ne']; ring

/-- First-order differential equation for the operator $P_n^\beta$:
$(P_n^\beta f)'(x) = n x^{-2} (P_n^\beta(\psi_x f))(x) - \beta (P_n^\beta f)(x)$
for $1 \le n$, $0 < x$, $f \in E_A[0, \infty)$, and $A x < n$. -/
theorem semiExpPW_hasDerivAt (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {A x : ℝ} (hx : 0 < x)
    (hf : f ∈ expGrowthSubmodule A) (hAx : A * x < n) :
    HasDerivAt (semiExpPW β n f)
      ((n : ℝ) / x ^ 2 * semiExpPW β n (fun t ↦ psi x t * f t) x - β * semiExpPW β n f x) x := by
  have hf_mem := hf
  rw [mem_expGrowthSubmodule] at hf_mem
  rcases hf_mem with ⟨hf_loc, C, hC, hf_bd⟩
  set a₀ : ℝ := x / 2
  set b₀ : ℝ := if 0 < A then (x + (n : ℝ) / A) / 2 else x + 1
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hxb₀ : x < b₀ := by
    dsimp [b₀]; split_ifs with hA
    · linarith [(lt_div_iff₀ hA).mpr (by linarith : x * A < (n : ℝ))]
    · linarith
  have hb₀_pos : 0 < b₀ := hx.trans hxb₀
  have hAb₀ : A * b₀ < n := by
    dsimp [b₀]; split_ifs with hA
    · have : A * ((x + (n : ℝ) / A) / 2) = (A * x + n) / 2 := by field_simp [hA.ne']
      linarith
    · have : A * (x + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hA) (by positivity)
      linarith [show (0 : ℝ) < n by positivity]
  set s : Set ℝ := Set.Ioo a₀ b₀
  have hs_nhds : s ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by dsimp [a₀]; linarith, hxb₀⟩
  have hs_bound : ∀ y ∈ s, A * y < n := fun y hy ↦ by
    by_cases hA : 0 ≤ A
    · exact (mul_le_mul_of_nonneg_left hy.2.le hA).trans_lt hAb₀
    · have : A * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) (ha₀.trans hy.1).le
      linarith [show (0 : ℝ) < n by positivity]
  set ε : ℝ := ((n : ℝ) / b₀ - A) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [(lt_div_iff₀ hb₀_pos).mpr hAb₀]
  set K : ℝ := Real.exp (|β| * b₀ + |(n : ℝ) * β| / ε) * ((n : ℝ) / a₀) ^ n *
    ((n - 1).factorial : ℝ)⁻¹ * C
  set bound : ℝ → ℝ := fun t ↦
    K * ((n : ℝ) / a₀ ^ 2 * (t ^ n * Real.exp (-(ε * t))) +
      ((n : ℝ) / a₀ + |β|) * (t ^ (n - 1) * Real.exp (-(ε * t))))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have h1 := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hε).const_mul
      ((n : ℝ) / a₀ ^ 2)).const_mul K
    have h2 := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) hε).const_mul
      ((n : ℝ) / a₀ + |β|)).const_mul K
    exact (h1.add h2).congr (ae_of_all _ fun t ↦ by dsimp [bound]; ring)
  set F : ℝ → ℝ → ℝ := fun y t ↦ semiExpKernel β n y t * f t
  set F' : ℝ → ℝ → ℝ := fun y t ↦ (((n : ℝ) * (t - y) / y ^ 2 - β) * semiExpKernel β n y t) * f t
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs_nhds] with y hy
    exact (integrableOn_semiExpKernel_mul β hn (ha₀.trans hy.1) hf (hs_bound y hy)).1
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ ((n : ℝ) * (t - x) / x ^ 2 - β) * semiExpKernel β n x t)
        (Set.Ioi 0) :=
      ((continuous_const.mul (continuous_id.sub continuous_const) |>.div_const _).sub
        continuous_const).continuousOn.mul (continuousOn_semiExpKernel β hn hx)
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mul (aestronglyMeasurable_Ioi hf_loc)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ s, ‖F' y t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht0 : 0 ≤ t := le_of_lt ht
    have hy_pos : 0 < y := ha₀.trans hy.1
    have hk := semiExpKernel_abs_le β hn ha₀ hy.1.le hy.2.le ht hε
    have hf_t := hf_bd t ht0
    have hpref : |(n : ℝ) * (t - y) / y ^ 2 - β| ≤ (n : ℝ) / a₀ ^ 2 * t + ((n : ℝ) / a₀ + |β|) := by
      have heq : (n : ℝ) * (t - y) / y ^ 2 - β = (n : ℝ) / y ^ 2 * t - ((n : ℝ) / y + β) := by
        field_simp [hy_pos.ne']; ring
      have h1 : |(n : ℝ) / y ^ 2 * t| ≤ (n : ℝ) / a₀ ^ 2 * t := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_pos ht]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha₀.le hy.1.le 2)) ht0
      have h2 : |(n : ℝ) / y + β| ≤ (n : ℝ) / a₀ + |β| := by
        have h2a : |(n : ℝ) / y| ≤ (n : ℝ) / a₀ := by
          rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left (by positivity) ha₀ hy.1.le
        exact (abs_add_le _ _).trans (add_le_add h2a le_rfl)
      rw [heq]; exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hpow_n : t * t ^ (n - 1) = t ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul, abs_mul]
    calc |(n : ℝ) * (t - y) / y ^ 2 - β| * |semiExpKernel β n y t| * |f t|
        ≤ ((n : ℝ) / a₀ ^ 2 * t + ((n : ℝ) / a₀ + |β|)) *
            (Real.exp (|β| * b₀ + |(n : ℝ) * β| / ε) * ((n : ℝ) / a₀) ^ n *
              ((n - 1).factorial : ℝ)⁻¹ * (t ^ (n - 1) * Real.exp (-(((n : ℝ) / b₀ - ε) * t)))) *
            (C * Real.exp (A * t)) := by gcongr
      _ = bound t := by
          have hexp : Real.exp (-(((n : ℝ) / b₀ - ε) * t)) * Real.exp (A * t) =
              Real.exp (-(ε * t)) := by rw [← Real.exp_add]; congr 1; dsimp [ε]; ring
          rw [show ((n : ℝ) / a₀ ^ 2 * t + ((n : ℝ) / a₀ + |β|)) *
                (Real.exp (|β| * b₀ + |(n : ℝ) * β| / ε) * ((n : ℝ) / a₀) ^ n *
                  ((n - 1).factorial : ℝ)⁻¹ *
                  (t ^ (n - 1) * Real.exp (-(((n : ℝ) / b₀ - ε) * t)))) *
                (C * Real.exp (A * t)) =
                K * ((n : ℝ) / a₀ ^ 2 * ((t * t ^ (n - 1)) *
                    (Real.exp (-(((n : ℝ) / b₀ - ε) * t)) * Real.exp (A * t))) +
                  ((n : ℝ) / a₀ + |β|) * (t ^ (n - 1) *
                    (Real.exp (-(((n : ℝ) / b₀ - ε) * t)) * Real.exp (A * t)))) by
              dsimp [K]; ring,
            hexp, hpow_n]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ y ∈ s, HasDerivAt (fun y ↦ F y t) (F' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun y hy ↦ (semiExpKernel_hasDerivAt β hn (ha₀.trans hy.1) ht).mul_const (f t)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (integrableOn_semiExpKernel_mul β hn hx hf hAx) hF'_meas h_bound hbound_int h_diff).2
  have hev : (fun y : ℝ ↦ semiExpPW β n f y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F y t := by
    filter_upwards [hs_nhds] with y hy
    exact semiExpPW_eq_integral_kernel β hn (ha₀.trans hy.1) hf (hs_bound y hy)
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  set εx : ℝ := ((n : ℝ) / x - A) / 2
  have hεx : 0 < εx := by dsimp [εx]; linarith [(lt_div_iff₀ hx).mpr hAx]
  have hpsi_mem := psi_mul_mem_expGrowthSubmodule hεx x hf
  have hAεx : (A + εx) * x < n := by
    have : (A + εx) * x = (A * x + (n : ℝ)) / 2 := by dsimp [εx]; field_simp [hx.ne']; ring
    linarith
  have hsplit : (fun t : ℝ ↦ F' x t) = fun t : ℝ ↦
      ((n : ℝ) / x ^ 2) * (semiExpKernel β n x t * (psi x t * f t)) -
        β * (semiExpKernel β n x t * f t) := by
    ext t; dsimp [F']; rw [psi_apply]; ring
  rw [hsplit, MeasureTheory.integral_sub
      ((integrableOn_semiExpKernel_mul β hn hx hpsi_mem hAεx).const_mul _)
      ((integrableOn_semiExpKernel_mul β hn hx hf hAx).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← semiExpPW_eq_integral_kernel β hn hx hpsi_mem hAεx,
    ← semiExpPW_eq_integral_kernel β hn hx hf hAx]

/-- Monomial moment recurrence:
$n (P_n^\beta e_{r+1})(x) = x^2 (P_n^\beta e_r)'(x) + (\beta x^2 + n x) (P_n^\beta e_r)(x)$
for $1 \le n$, $x > 0$, and $r : \mathbb{N}$. -/
theorem semiExpPW_monom_recurrence (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (r : ℕ) :
    (n : ℝ) * semiExpPW β n (monom (r + 1)) x =
      x ^ 2 * deriv (semiExpPW β n (monom r)) x +
        (β * x ^ 2 + (n : ℝ) * x) * semiExpPW β n (monom r) x := by
  set A : ℝ := (n : ℝ) / (2 * x)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAx : A * x < n := by
    have : A * x = (n : ℝ) / 2 := by dsimp [A]; field_simp [hx.ne']
    linarith [show (0 : ℝ) < n by positivity]
  have hr_mem := monom_mem_expGrowthSubmodule r hA
  have hr1_mem := monom_mem_expGrowthSubmodule (r + 1) hA
  have hderiv := (semiExpPW_hasDerivAt β hn hx hr_mem hAx).deriv
  have hpsi_eq : (fun t ↦ psi x t * monom r t) = monom (r + 1) - x • monom r := by
    ext t; simp only [psi_apply, monom_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ']
    ring
  rw [hpsi_eq, semiExpPW_sub β hn hx.le hr1_mem ((expGrowthSubmodule A).smul_mem x hr_mem) hAx,
    semiExpPW_smul β hn x hx.le hr_mem hAx] at hderiv
  rw [hderiv]; field_simp [hx.ne']; ring

end DifferentialEquations

end Papers.arxiv_2509_12270

end
