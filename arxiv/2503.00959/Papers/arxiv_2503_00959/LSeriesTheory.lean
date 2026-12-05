module

/- Source paper attribution (adapted work):
   Adapted from: David Loeffler and Michael Stoll, "Formalizing zeta and L-functions in Lean",
   arXiv:2503.00959, https://arxiv.org/abs/2503.00959 (Annals of Formalized Mathematics 1,
   2025, DOI https://doi.org/10.46298/afm.15328). Original paper copyright (c) 2025 David
   Loeffler and Michael Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: AI-generated Lean 4
   formalization adapted from the source article; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Nonvanishing

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Analytic Continuation, L-Series Infrastructure, and Gomes–Kontorovich Equivalence

Formalization of Sections 1–2 of David Loeffler and Michael Stoll, *Formalizing zeta and
L-functions in Lean* (`arXiv:2503.00959`, DOI `https://doi.org/10.46298/afm.15328`,
`lean_zeta_func.tex`, lines 70–183):

1. Uniqueness of the analytic continuation of `riemannZeta` on $\mathbb{C} \setminus \{1\}$ and
   of `DirichletCharacter.LFunction χ` (either on $\mathbb{C}$ when $\chi \neq 1$, or on
   $\mathbb{C} \setminus \{1\}$ for general $\chi$) from their Dirichlet series representations on
   $\mathrm{Re}(s) > 1$.
2. Explicit coprime Dirichlet series $\sum_{n \ge 1,\, \gcd(n, N) = 1} \chi(n) / n^s$ matching
   `χ.LFunction s` for $\mathrm{Re}(s) > 1$, Euler products for both `riemannZeta` and Dirichlet
   $L$-series / $L$-functions (`LSeries_eulerProduct` and `LFunction`), nonvanishing on
   $\mathrm{Re}(s) \ge 1$, and critical-strip equivalence for `RiemannHypothesis`.
3. The Gomes–Kontorovich `DirichletEtaRiemannHypothesis` predicate defined directly via the
   conditionally convergent alternating partial sums
   $\sum_{n=0}^{N-1} (-1)^n / (n + 1)^s \to 0$ on the critical strip $0 < \mathrm{Re}(s) < 1$,
   proved equivalent to Mathlib's `RiemannHypothesis`, together with a concrete counterexample at
   `dirichletEtaLineZero 1` showing non-equivalence if $\mathrm{Re}(s) = 1$ were included.
4. Core `LSeries` design properties from Section 2: insensitivity to `f 0`, equivalence with the
   positive-natural sum `∑' n : ℕ+, f n / (n : ℂ) ^ s`, zero value outside summability, uniform
   `↗f` coercions, multiplicative inversion `L ↗χ s * L (↗χ * ↗μ) s = 1`, and twisted von Mangoldt
   logarithmic derivatives.

## Main declarations

- `riemannZeta_analyticOnNhd_and_series`: explicit holomorphy `AnalyticOnNhd ℂ riemannZeta {1}ᶜ`
  and Dirichlet series identity `riemannZeta s = ∑' n : ℕ+, 1 / (n : ℂ) ^ s` for `1 < s.re`.
- `riemannZeta_eqOn_of_analyticContinuation`: uniqueness of analytic continuation for `riemannZeta`
  on `{1}ᶜ`.
- `dirichletCharacter_LFunction_eq_tsum_coprime`: coprime Dirichlet series formula for
  `χ.LFunction` on `1 < s.re`.
- `dirichletCharacter_LFunction_eqOn_of_analyticContinuation`,
  `dirichletCharacter_LFunction_eq_of_analytic_of_ne_one`: uniqueness of analytic continuation for
  Dirichlet $L$-functions on `{1}ᶜ` and on all of $\mathbb{C}$ when $\chi \neq 1$.
- `riemannZeta_eulerProduct_coprime_equiv`: summary package of Euler product, functional equation,
  nonvanishing on `1 ≤ s.re`, and critical-strip equivalence for `RiemannHypothesis`.
- `dirichletCharacter_LSeries_eulerProduct`, `dirichletCharacter_LFunction_eulerProduct`: Euler
  products (`Tendsto`, `HasProd`, `tprod`, and `exp`/`log` form) for Dirichlet $L$-series and
  Dirichlet $L$-functions on `1 < s.re`.
- `DirichletEtaRiemannHypothesis`, `dirichletEtaRiemannHypothesis_def`,
  `dirichletEtaRiemannHypothesis_iff`, `dirichletEtaRiemannHypothesis_iff_riemannHypothesis`,
  `not_dirichletEtaRiemannHypothesis_closedRightStrip`: Gomes–Kontorovich alternating-series
  Riemann hypothesis, its equivalence with `RiemannHypothesis`, and sharpness at
  $\mathrm{Re}(s) = 1$.
- `LSeries_eq_tsum_pnat`, `LSeries_zero_at_index_independent`, `LSeries_eq_zero_of_divergent`,
  `LSeries_dirichlet_mul_moebius`, `LSeries_twist_vonMangoldt_identity`,
  `LSeries_coercion_compat`: Section 2 `LSeries` design identities and `↗` coercion laws.

## Source correspondence

- `lean_zeta_func.tex` Section 1.1 (lines 73–84): `riemannZeta_analyticOnNhd_and_series`,
  `riemannZeta_eqOn_of_analyticContinuation`, `dirichletCharacter_LFunction_eq_tsum_coprime`,
  `dirichletCharacter_LFunction_eqOn_of_analyticContinuation`,
  `dirichletCharacter_LFunction_eq_of_analytic_of_ne_one`.
- `lean_zeta_func.tex` Section 1.2 (lines 91–110): `riemannZeta_eulerProduct_coprime_equiv`,
  `dirichletCharacter_LFunction_eulerProduct`.
- `lean_zeta_func.tex` Section 1.3 (lines 117–120): `DirichletEtaRiemannHypothesis`,
  `dirichletEtaRiemannHypothesis_iff_riemannHypothesis`,
  `not_dirichletEtaRiemannHypothesis_closedRightStrip`.
- `lean_zeta_func.tex` Section 2 (lines 164–177): `dirichletCharacter_LSeries_eulerProduct`,
  `LSeries_eq_tsum_pnat`, `LSeries_zero_at_index_independent`, `LSeries_eq_zero_of_divergent`,
  `LSeries_dirichlet_mul_moebius`, `LSeries_twist_vonMangoldt_identity`,
  `LSeries_coercion_compat`.

## Formalization Notes

None for Sections 1–2.
-/

@[expose] public section

open Complex Filter Topology
open scoped LSeries.notation

namespace Arxiv250300959

section AnalyticContinuationUniqueness

/-- **Existence of analytic continuation and $\mathbb{N}^+$ Dirichlet series for `riemannZeta`**
(Section 1.1, line 73): `riemannZeta` is holomorphic on $\mathbb{C} \setminus \{1\}$ and equals
$\sum_{n=1}^{\infty} n^{-s}$ on $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_analyticOnNhd_and_series :
    AnalyticOnNhd ℂ riemannZeta {1}ᶜ ∧
      ∀ s : ℂ, 1 < s.re → riemannZeta s = ∑' n : ℕ+, 1 / (n : ℂ) ^ s := by
  refine ⟨analyticOn_riemannZeta, fun s hs ↦ ?_⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    ← (Equiv.pnatEquivNat).tsum_eq fun m ↦ 1 / ((m : ℂ) + 1) ^ s]
  exact tsum_congr fun n ↦ by
    have hn : (n.natPred + 1 : ℂ) = (n : ℂ) := by exact_mod_cast n.natPred_add_one
    simp [Equiv.pnatEquivNat, hn]

/-- **Uniqueness of analytic continuation for the Riemann zeta function**: any function
$f : \mathbb{C} \to \mathbb{C}$ analytic on $\mathbb{C} \setminus \{1\}$ that agrees with
$\sum_{n=1}^{\infty} n^{-s}$ on the half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1\}$
coincides with `riemannZeta` on all of $\mathbb{C} \setminus \{1\}$. -/
theorem riemannZeta_eqOn_of_analyticContinuation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {1}ᶜ)
    (hser : ∀ s : ℂ, 1 < s.re → f s = ∑' n : ℕ+, 1 / (n : ℂ) ^ s) :
    Set.EqOn f riemannZeta {1}ᶜ := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : f =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)] with s hs
    rw [hser s hs, riemannZeta_analyticOnNhd_and_series.2 s hs]
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOn_riemannZeta hpc h2mem hev

/-- For $\mathrm{Re}(s) > 1$ and any Dirichlet character $\chi$ modulo $N \ge 1$, the analytic
continuation `DirichletCharacter.LFunction χ s` agrees with the coprime Dirichlet series
$\sum_{n \ge 1,\, \gcd(n, N) = 1} \chi(n) / n^s$. -/
theorem dirichletCharacter_LFunction_eq_tsum_coprime {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = ∑' n : ℕ, if 1 ≤ n ∧ n.Coprime N then χ n / (n : ℂ) ^ s else 0 := by
  rw [χ.LFunction_eq_LSeries hs, LSeries]
  refine tsum_congr fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    by_cases hcop : n.Coprime N
    · simp [LSeries.term_of_ne_zero hn0, hpos, hcop]
    · have hnu : ¬ IsUnit (n : ZMod N) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [LSeries.term_of_ne_zero hn0, χ.map_nonunit hnu, zero_div,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcop]

/-- **Uniqueness of analytic continuation for Dirichlet $L$-functions on
$\mathbb{C} \setminus \{1\}$**: any function analytic on $\mathbb{C} \setminus \{1\}$ agreeing with
the coprime Dirichlet series $\sum_{n \ge 1,\, \gcd(n, N) = 1} \chi(n) / n^s$ for
$\mathrm{Re}(s) > 1$ coincides with `χ.LFunction` on all of $\mathbb{C} \setminus \{1\}$. -/
theorem dirichletCharacter_LFunction_eqOn_of_analyticContinuation {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {1}ᶜ)
    (hser : ∀ s : ℂ, 1 < s.re →
      f s = ∑' n : ℕ, if 1 ≤ n ∧ n.Coprime N then χ n / (n : ℂ) ^ s else 0) :
    Set.EqOn f χ.LFunction {1}ᶜ := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have hL : AnalyticOnNhd ℂ χ.LFunction {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun s hs ↦ (χ.differentiableAt_LFunction s (.inl hs)).differentiableWithinAt)
      isOpen_compl_singleton
  have hev : f =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)] with s hs
    rw [hser s hs, dirichletCharacter_LFunction_eq_tsum_coprime χ hs]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hL hpc (by norm_num) hev

/-- For a nonprincipal Dirichlet character $\chi \neq 1$, any entire function agreeing with the
coprime Dirichlet series of $\chi$ on $\mathrm{Re}(s) > 1$ coincides with `χ.LFunction` on all of
$\mathbb{C}$. -/
theorem dirichletCharacter_LFunction_eq_of_analytic_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hser : ∀ s : ℂ, 1 < s.re →
      f s = ∑' n : ℕ, if 1 ≤ n ∧ n.Coprime N then χ n / (n : ℂ) ^ s else 0) :
    f = χ.LFunction := by
  ext s
  have hcont_f : Continuous f := hf.continuous
  have hcont_L : Continuous χ.LFunction :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous
  have han : AnalyticOnNhd ℂ f {1}ᶜ :=
    hf.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ _)
  have heqOn : Set.EqOn f χ.LFunction {1}ᶜ :=
    dirichletCharacter_LFunction_eqOn_of_analyticContinuation χ han hser
  exact congrFun (hcont_f.ext_on (dense_compl_singleton (1 : ℂ)) hcont_L heqOn) s

/-- Summary package of the Section 1.2 results for `riemannZeta` (and Euler products):
$\zeta(2) = \pi^2/6$, the Euler product limit for $\mathrm{Re}(s) > 1$, the functional equation,
nonvanishing on the closed half-plane $\mathrm{Re}(s) \ge 1$, and equivalence of `RiemannHypothesis`
with critical-strip confinement. -/
theorem riemannZeta_eulerProduct_coprime_equiv :
    (riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6) ∧
    (∀ s : ℂ, 1 < s.re →
      Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-s))⁻¹)
        atTop (𝓝 (riemannZeta s))) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → s ≠ 1 →
      riemannZeta (1 - s) =
        2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          Complex.cos (Real.pi * s / 2) * riemannZeta s) ∧
    (∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0) ∧
    (_root_.RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :=
  ⟨riemannZeta_two, fun _ hs ↦ riemannZeta_eulerProduct hs,
    fun _ hs hs' ↦ riemannZeta_one_sub hs hs',
    fun _ hs ↦ riemannZeta_ne_zero_of_one_le_re hs, riemannHypothesis_iff_strip⟩

/-- **Euler product for Dirichlet $L$-series** (Section 2, lines 176–177): for every Dirichlet
character $\chi$ modulo $N$ and $\mathrm{Re}(s) > 1$, the finite prime product, `HasProd`, `tprod`,
and `exp`/`log` Euler products all converge to `L ↗χ s`. -/
theorem dirichletCharacter_LSeries_eulerProduct {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
        atTop (𝓝 (L ↗χ s)) ∧
      HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (L ↗χ s) ∧
      (∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹) = L ↗χ s ∧
      Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-s))) = L ↗χ s :=
  ⟨DirichletCharacter.LSeries_eulerProduct χ hs,
   DirichletCharacter.LSeries_eulerProduct_hasProd χ hs,
   DirichletCharacter.LSeries_eulerProduct_tprod χ hs,
   DirichletCharacter.LSeries_eulerProduct_exp_log χ hs⟩

/-- **Euler product for Dirichlet $L$-functions** (Sections 1.2 & 6, lines 110 & 301): for every
modulus $N \ge 1$, every Dirichlet character $\chi$ modulo $N$, and $\mathrm{Re}(s) > 1$, the Euler
product representations all evaluate to `χ.LFunction s`. -/
theorem dirichletCharacter_LFunction_eulerProduct {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
        atTop (𝓝 (χ.LFunction s)) ∧
      HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (χ.LFunction s) ∧
      (∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹) = χ.LFunction s ∧
      Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-s))) =
        χ.LFunction s := by
  simpa only [χ.LFunction_eq_LSeries hs] using dirichletCharacter_LSeries_eulerProduct χ hs

end AnalyticContinuationUniqueness

section GomesKontorovichEquivalence

open PaperLib.DirichletEta

/-- The **Gomes–Kontorovich formulation of the Riemann hypothesis** via the conditionally
convergent alternating Dirichlet eta series: for every $s$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$, if the alternating partial sums
$\sum_{n=0}^{N-1} (-1)^n / (n + 1)^s$ converge to $0$, then $\mathrm{Re}(s) = 1 / 2$. -/
def DirichletEtaRiemannHypothesis : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
      atTop (𝓝 0) → s.re = 1 / 2

/-- Definitional equality for `DirichletEtaRiemannHypothesis`. -/
lemma dirichletEtaRiemannHypothesis_def :
    DirichletEtaRiemannHypothesis =
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
          atTop (𝓝 0) → s.re = 1 / 2 :=
  rfl

/-- Unfolding characterization of `DirichletEtaRiemannHypothesis`. -/
theorem dirichletEtaRiemannHypothesis_iff :
    DirichletEtaRiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
          atTop (𝓝 0) → s.re = 1 / 2 :=
  Iff.rfl

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, the alternating partial sums of the
Dirichlet eta series converge to $0$ if and only if `dirichletEta s = 0`. -/
private lemma tendsto_eta_partialSums_zero_iff {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
        atTop (𝓝 0) ↔
      dirichletEta s = 0 := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
      atTop (𝓝 (dirichletEta s)) :=
    tendsto_dirichletEta_sum_range_of_re_pos hs
  exact ⟨fun h0 ↦ tendsto_nhds_unique hsum h0, fun h0 ↦ h0 ▸ hsum⟩

/-- **Equivalence with the Gomes–Kontorovich formulation of the Riemann hypothesis** (Section 1.3):
the alternating-series predicate `DirichletEtaRiemannHypothesis` is equivalent in Lean with
standard axioms to Mathlib's `_root_.RiemannHypothesis`. -/
theorem dirichletEtaRiemannHypothesis_iff_riemannHypothesis :
    DirichletEtaRiemannHypothesis ↔ _root_.RiemannHypothesis := by
  rw [dirichletEtaRiemannHypothesis_iff, riemannHypothesis_iff_strip]
  refine ⟨fun h s hs0 hs1 hζ ↦ ?_, fun h s hs0 hs1 heta ↦ ?_⟩
  · refine h s hs0 hs1 ?_
    rw [tendsto_eta_partialSums_zero_iff hs0]
    exact dirichletEta_eq_zero_of_riemannZeta_eq_zero hζ
  · rw [tendsto_eta_partialSums_zero_iff hs0] at heta
    exact h s hs0 hs1
      ((dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_ne_one hs1.ne).mp heta)

/-- Extending the alternating-series zero condition up to $\mathrm{Re}(s) \le 1$ destroys the
equivalence unconditionally: at $s_1 = 1 + i\frac{2\pi}{\log 2}$, we have $\mathrm{Re}(s_1) = 1$,
the alternating partial sums converge to $0$, yet $\zeta(s_1) \neq 0$ and
$\mathrm{Re}(s_1) \neq 1 / 2$. -/
theorem not_dirichletEtaRiemannHypothesis_closedRightStrip :
    ¬ (∀ s : ℂ, 0 < s.re → s.re ≤ 1 →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
        atTop (𝓝 0) → s.re = 1 / 2) := by
  intro h
  have h1 : 0 < (dirichletEtaLineZero 1).re := by rw [dirichletEtaLineZero_re]; norm_num
  have h2 : (dirichletEtaLineZero 1).re ≤ 1 := by rw [dirichletEtaLineZero_re]
  have h3 : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ dirichletEtaLineZero 1)
      atTop (𝓝 0) :=
    (tendsto_eta_partialSums_zero_iff h1).mpr dirichletEta_dirichletEtaLineZero_one
  have hre := h (dirichletEtaLineZero 1) h1 h2 h3
  rw [dirichletEtaLineZero_re] at hre
  norm_num at hre

end GomesKontorovichEquivalence

section LSeriesDesign

/-- Section 2 equivalence with the $\mathbb{N}^+$ design: for every coefficient function
$f : \mathbb{N} \to \mathbb{C}$ and $s \in \mathbb{C}$, `LSeries f s` equals the topological sum
over positive natural numbers `∑' n : ℕ+, f n / (n : ℂ) ^ s`. -/
theorem LSeries_eq_tsum_pnat (f : ℕ → ℂ) (s : ℂ) :
    LSeries f s = ∑' n : ℕ+, f n / (n : ℂ) ^ s := by
  have h0 : LSeries.term f s 0 = 0 := LSeries.term_zero f s
  have hterm : (fun m : ℕ ↦ LSeries.term f s (m + 1)) =
      fun m : ℕ ↦ f (m + 1) / ((m + 1 : ℕ) : ℂ) ^ s := by
    ext m
    exact LSeries.term_of_ne_zero (Nat.succ_ne_zero m) f s
  have hsum_iff : Summable (LSeries.term f s) ↔ Summable (fun n : ℕ+ ↦ f n / (n : ℂ) ^ s) := by
    rw [← summable_nat_add_iff (f := LSeries.term f s) 1, hterm,
      ← (Equiv.pnatEquivNat).summable_iff (f := fun m : ℕ ↦ f (m + 1) / ((m + 1 : ℕ) : ℂ) ^ s)]
    refine summable_congr fun n ↦ ?_
    have hn : ((n.natPred : ℕ) + 1 : ℂ) = (n : ℂ) := by exact_mod_cast n.natPred_add_one
    simp [Equiv.pnatEquivNat, hn]
  by_cases hsum : Summable (LSeries.term f s)
  · rw [LSeries, hsum.tsum_eq_zero_add, h0, zero_add, hterm,
      ← (Equiv.pnatEquivNat).tsum_eq fun m : ℕ ↦ f (m + 1) / ((m + 1 : ℕ) : ℂ) ^ s]
    exact tsum_congr fun n ↦ by
      have hn : n.natPred + 1 = (n : ℕ) := n.natPred_add_one
      simp [Equiv.pnatEquivNat, hn]
  · rw [LSeries, tsum_eq_zero_of_not_summable hsum,
      tsum_eq_zero_of_not_summable (mt hsum_iff.mpr hsum)]

/-- Section 2 insensitivity to the value at zero: modifying $f$ at $0$ does not change
`LSeries f`, `LSeriesSummable f`, or `LSeriesHasSum f`. -/
theorem LSeries_zero_at_index_independent (f : ℕ → ℂ) (c : ℂ) (s : ℂ) :
    LSeries (Function.update f 0 c) s = LSeries f s ∧
      (LSeriesSummable (Function.update f 0 c) s ↔ LSeriesSummable f s) ∧
      ∀ a : ℂ, (LSeriesHasSum (Function.update f 0 c) s a ↔ LSeriesHasSum f s a) := by
  have hcongr : ∀ {n : ℕ}, n ≠ 0 → Function.update f 0 c n = f n := fun hn ↦
    Function.update_of_ne hn c f
  exact ⟨LSeries_congr hcongr s, LSeriesSummable_congr s hcongr,
    fun a ↦ LSeriesHasSum_congr s a hcongr⟩

/-- Section 2 divergence default: if the $L$-series does not converge absolutely at $s$, then
`LSeries f s = 0`; when `LSeriesSummable f s` holds, `LSeriesHasSum f s (LSeries f s)` holds. -/
theorem LSeries_eq_zero_of_divergent (f : ℕ → ℂ) (s : ℂ) :
    (¬ LSeriesSummable f s → LSeries f s = 0) ∧
      (LSeriesSummable f s → LSeriesHasSum f s (LSeries f s)) :=
  ⟨LSeries.eq_zero_of_not_LSeriesSummable f s, LSeriesSummable.LSeriesHasSum⟩

/-- Section 2 multiplicative inversion with Möbius twist: for every Dirichlet character
$\chi$ modulo $N$ and $\mathrm{Re}(s) > 1$, `L ↗χ s * L (↗χ * ↗μ) s = 1`. -/
theorem LSeries_dirichlet_mul_moebius {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    L ↗χ s * L (↗χ * ↗(ArithmeticFunction.moebius : ArithmeticFunction ℤ)) s = 1 :=
  DirichletCharacter.LSeries.mul_mu_eq_one χ hs

/-- Section 2 logarithmic derivative identity: for every Dirichlet character $\chi$ modulo $N$
and $\mathrm{Re}(s) > 1$, `L ↗(χ * Λ) s = -deriv (L ↗χ) s / L ↗χ s`. -/
theorem LSeries_twist_vonMangoldt_identity {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    L (↗χ * ↗ArithmeticFunction.vonMangoldt) s = -deriv (L ↗χ) s / L ↗χ s :=
  DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

/-- Section 2 `↗` coercion compatibility: `↗` injects arithmetic functions, Dirichlet characters,
and the indicator of `{1}` uniformly into `ℕ → ℂ`, satisfying `↗χ n = χ n` and
`↗(χ * Λ) n = χ n * (Λ n : ℂ)` for all `n : ℕ`. -/
theorem LSeries_coercion_compat {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ↗(1 : ArithmeticFunction ℂ) = δ ∧
      (↗(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ℕ → ℂ) =ᶠ[atTop] 1 ∧
      L ↗(ArithmeticFunction.zeta : ArithmeticFunction ℕ) = L 1 ∧
      (∀ n : ℕ, ↗χ n = χ n) ∧
      L (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
        L (↗χ * ↗ArithmeticFunction.vonMangoldt) :=
  ⟨ArithmeticFunction.one_eq_delta,
    eventually_atTop.mpr ⟨1, fun _ hn ↦ ArithmeticFunction.const_one_eq_zeta (by omega) |>.symm⟩,
    ArithmeticFunction.LSeries_zeta_eq, fun _ ↦ rfl, rfl⟩

end LSeriesDesign

end Arxiv250300959
