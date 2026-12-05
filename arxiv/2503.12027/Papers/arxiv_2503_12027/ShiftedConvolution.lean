module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, K Vishnu Namboothiri, "Two
   identities involving Cohen-Ramanujan expansions", arXiv:2503.12027,
   https://arxiv.org/abs/2503.12027. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cohen–Ramanujan Expansions and Shifted Convolution Asymptotics

This module formalizes Cohen–Ramanujan series expansions of arithmetic functions together with
shifted orthogonality, uniform $L^2$ correlation bounds, and the shifted convolution limit and
asymptotic equivalence for functions admitting absolutely convergent Cohen–Ramanujan expansions
(Chandran and Namboothiri, `arXiv:2503.12027`).

1. **Cohen–Ramanujan expansion predicates**: defines both the direct-argument expansion
   `HasCohenRamanujanExpansion` ($f(n) = \sum_{r} \widehat{f}(r)\,c_r^s(n)$ for $n \ge 1$) and
   the $s$-th-power-argument expansion `HasPowCohenRamanujanExpansion`
   ($f(n) = \sum_{r} \widehat{f}(r)\,c_r^s(n^s)$ for $n \ge 1$), together with unfolding APIs and
   single-mode positive and negative benchmarks.
2. **Shifted full-period orthogonality and Cesàro correlation**: proves the exact full-period
   shifted identity
   $\sum_{n=1}^{R^s} c_r^s(n)\,c_k^s(n + h) = \delta_{r,k}\,R^s\,c_r^s(h)$ whenever $r \mid R$
   and $k \mid R$, and deduces the Cesàro limit
   $\lim_{N \to \infty} N^{-1} \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) = \delta_{r,k}\,c_r^s(h)$.
3. **Uniform $L^2$ mean-square and Cauchy–Schwarz correlation bounds**: proves
   $\sum_{n=1}^M \lVert c_r^s(n) \rVert^2 \le M\,r^s\,\tau_s(r^s)^2$ and the uniform shifted
   correlation estimate
   $\left\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \right\rVert \le
   N\,\sqrt{h + 1}\,(r^s k^s)^{1/2}\,\tau_s(r^s)\,\tau_s(k^s)$.
4. **Shifted convolution theorem and main-term non-vanishing**: proves the unconditional Cesàro
   limit
   $\lim_{N \to \infty} N^{-1} \sum_{n=1}^N f(n)\,g(n + h) =
   \sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ under standard Lean axioms via Tannery's
   dominated convergence theorem, deduces both `Asymptotics.IsEquivalent` and the ratio-limit
   formulation whenever the main-term constant is non-zero, and exhibits an explicit counterexample
   showing that both asymptotic formulations fail when the main-term constant vanishes.

## Main declarations

- `Papers.arxiv_2503_12027.HasCohenRamanujanExpansion`,
  `Papers.arxiv_2503_12027.HasPowCohenRamanujanExpansion`: absolutely convergent direct-argument
  and $s$-th-power-argument Cohen–Ramanujan expansion predicates.
- `Papers.arxiv_2503_12027.sum_Icc_cohenRamanujanSum_mul_shift`,
  `Papers.arxiv_2503_12027.tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift`: full-period
  shifted orthogonality and Cesàro correlation limit for `Complex.cohenRamanujanSum`.
- `Papers.arxiv_2503_12027.sum_Icc_norm_sq_cohenRamanujanSum_le`,
  `Papers.arxiv_2503_12027.norm_sum_Icc_cohenRamanujanSum_mul_shift_le`: uniform $L^2$ and
  Cauchy–Schwarz correlation bounds.
- `Papers.arxiv_2503_12027.summable_diag_cohenRamanujan_mul`,
  `Papers.arxiv_2503_12027.tendsto_shifted_convolution_cohenRamanujan`,
  `Papers.arxiv_2503_12027.isEquivalent_shifted_convolution_cohenRamanujan`,
  `Papers.arxiv_2503_12027.tendsto_ratio_shifted_convolution_cohenRamanujan`: diagonal
  summability, unconditional Cesàro limit, and guarded asymptotic equivalence and ratio limit.
- `Papers.arxiv_2503_12027.shifted_convolution_zero_main_term_counterexample`: explicit
  counterexample to unguarded asymptotic equivalence when the main-term series vanishes.

## Source correspondence

- Abstract and Section 1 (`2025-11-15-asymptotic-two-identities.tex`, lines 60–85):
  `HasCohenRamanujanExpansion`, `HasPowCohenRamanujanExpansion`.
- Section 2, Definition 2.1 (`2025-11-15-asymptotic-two-identities.tex`, lines 196–200):
  reuses `ArithmeticFunction.powDivisorCount` and
  `ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero` from
  `PaperLib.NumberTheory.CohenRamanujan.Basic`.
- Section 2, Theorem 2.2 (`\label{con-sum}`, citing Chandran–Namboothiri 2025 Theorem 1.2,
  `2025-11-15-asymptotic-two-identities.tex`, lines 202–210):
  `summable_diag_cohenRamanujan_mul`, `tendsto_shifted_convolution_cohenRamanujan`,
  `isEquivalent_shifted_convolution_cohenRamanujan`,
  `tendsto_ratio_shifted_convolution_cohenRamanujan`,
  `shifted_convolution_zero_main_term_counterexample`.

## Formalization Notes

- In `arXiv:2503.12027` (`2025-11-15-asymptotic-two-identities.tex`), the abstract and Theorem
  2.2 write Cohen–Ramanujan expansions in the form
  $f(n) = \sum_r \widehat{f}(r)\,c_r^s(n)$, whereas Section 1 (line 82) and Theorem 1.1 expand
  in $c_r^s(n^s)$; both conventions are formalized explicitly via
  `HasCohenRamanujanExpansion` and `HasPowCohenRamanujanExpansion`.
- Theorem 2.2 states the asymptotic relation
  $\sum_{n \le N} f(n)\,g(n + h) \sim N \sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ (with
  $F(x) \sim G(x)$ defined in Section 1, line 122, by $\lim_{x \to \infty} F(x)/G(x) = 1$) without
  assuming $\sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h) \ne 0$. Under the stated hypotheses,
  the unconditional conclusion is the Cesàro limit
  `tendsto_shifted_convolution_cohenRamanujan`; when the main-term constant vanishes, both
  `Asymptotics.IsEquivalent` and the ratio limit to $1$ fail, as witnessed by
  `shifted_convolution_zero_main_term_counterexample` ($s = 1$, $h = 1$, $f(n) = 1$,
  $g(n) = (-1)^n$). Adding the non-vanishing hypothesis yields both
  `isEquivalent_shifted_convolution_cohenRamanujan` and
  `tendsto_ratio_shifted_convolution_cohenRamanujan`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12027

open PaperLib
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Topology

/-! ### Cohen–Ramanujan Expansion Predicates and Benchmarks -/

/-- An arithmetic function $f : \mathbb{N} \to \mathbb{C}$ admits an absolutely convergent
order-$s$ Cohen–Ramanujan expansion with coefficient sequence $\widehat{f} : \mathbb{N} \to
\mathbb{C}$ if for every integer $n \ge 1$, the series $\sum_{r=0}^\infty \widehat{f}(r)\,c_r^s(n)$
is absolutely summable and converges to $f(n)$. -/
def HasCohenRamanujanExpansion (s : ℕ) (f fHat : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r (n : ℤ)‖) ∧
      f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)

/-- Definitional expansion of `HasCohenRamanujanExpansion`. -/
theorem hasCohenRamanujanExpansion_def (s : ℕ) (f fHat : ℕ → ℂ) :
    HasCohenRamanujanExpansion s f fHat =
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r (n : ℤ)‖) ∧
          f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) :=
  rfl

/-- Pointwise characterization of `HasCohenRamanujanExpansion`. -/
@[simp, grind =]
theorem hasCohenRamanujanExpansion_iff (s : ℕ) (f fHat : ℕ → ℂ) :
    HasCohenRamanujanExpansion s f fHat ↔
      ∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r (n : ℤ)‖) ∧
          f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r (n : ℤ) :=
  Iff.rfl

/-- An arithmetic function $f : \mathbb{N} \to \mathbb{C}$ admits an absolutely convergent
$s$-th-power-argument Cohen–Ramanujan expansion with coefficient sequence
$\widehat{f} : \mathbb{N} \to \mathbb{C}$ if for every integer $n \ge 1$, the series
$\sum_{r=0}^\infty \widehat{f}(r)\,c_r^s(n^s)$ is absolutely summable and converges to $f(n)$. -/
def HasPowCohenRamanujanExpansion (s : ℕ) (f fHat : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)‖) ∧
      f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)

/-- Definitional expansion of `HasPowCohenRamanujanExpansion`. -/
theorem hasPowCohenRamanujanExpansion_def (s : ℕ) (f fHat : ℕ → ℂ) :
    HasPowCohenRamanujanExpansion s f fHat =
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)‖) ∧
          f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)) :=
  rfl

/-- Pointwise characterization of `HasPowCohenRamanujanExpansion`. -/
@[simp, grind =]
theorem hasPowCohenRamanujanExpansion_iff (s : ℕ) (f fHat : ℕ → ℂ) :
    HasPowCohenRamanujanExpansion s f fHat ↔
      ∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)‖) ∧
          f n = ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ) :=
  Iff.rfl

/-- Single-mode benchmark: for any $s, r_0 \in \mathbb{N}$ and $c \in \mathbb{C}$, the function
$n \mapsto c\,c_{r_0}^s(n)$ has Cohen–Ramanujan expansion with coefficient sequence
`Pi.single r₀ c`. -/
theorem hasCohenRamanujanExpansion_single (s r₀ : ℕ) (c : ℂ) :
    HasCohenRamanujanExpansion s
      (fun n : ℕ ↦ c * Complex.cohenRamanujanSum s r₀ (n : ℤ)) (Pi.single r₀ c) := by
  intro n _
  refine ⟨summable_of_ne_finset_zero (s := {r₀}) fun r hr ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hr
    simp [Pi.single_eq_of_ne hr]
  · rw [tsum_eq_single r₀ fun r hr ↦ by simp [Pi.single_eq_of_ne hr], Pi.single_eq_same]

/-- Single-mode $s$-th-power benchmark: for any $s, r_0 \in \mathbb{N}$ and $c \in \mathbb{C}$,
$n \mapsto c\,c_{r_0}^s(n^s)$ admits an $s$-th-power Cohen–Ramanujan expansion with coefficient
sequence `Pi.single r₀ c`. -/
theorem hasPowCohenRamanujanExpansion_single (s r₀ : ℕ) (c : ℂ) :
    HasPowCohenRamanujanExpansion s
      (fun n : ℕ ↦ c * Complex.cohenRamanujanSum s r₀ ((n ^ s : ℕ) : ℤ)) (Pi.single r₀ c) := by
  intro n _
  refine ⟨summable_of_ne_finset_zero (s := {r₀}) fun r hr ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hr
    simp [Pi.single_eq_of_ne hr]
  · rw [tsum_eq_single r₀ fun r hr ↦ by simp [Pi.single_eq_of_ne hr], Pi.single_eq_same]

/-- Constant-function benchmark: for $1 \le s$, the constant function $n \mapsto c$ admits a
Cohen–Ramanujan expansion supported at $r = 1$ via `Pi.single 1 c`. -/
theorem hasCohenRamanujanExpansion_const {s : ℕ} (hs : 1 ≤ s) (c : ℂ) :
    HasCohenRamanujanExpansion s (fun _ : ℕ ↦ c) (Pi.single 1 c) := by
  convert hasCohenRamanujanExpansion_single s 1 c with n
  rw [Complex.cohenRamanujanSum_one_middle hs, mul_one]

/-- Negative benchmark: at degenerate order $s = 0$, no non-zero constant function admits a
Cohen–Ramanujan expansion because `Complex.cohenRamanujanSum 0 r n = 0` for all $r, n$. -/
theorem not_hasCohenRamanujanExpansion_zero_left {c : ℂ} (hc : c ≠ 0) (fHat : ℕ → ℂ) :
    ¬ HasCohenRamanujanExpansion 0 (fun _ : ℕ ↦ c) fHat := by
  intro h
  have h1 := (h 1 le_rfl).2
  simp only [Complex.cohenRamanujanSum_zero_left, mul_zero, tsum_zero] at h1
  exact hc h1

/-! ### Shifted Full-Period Orthogonality and Cesàro Correlation Limit -/

private lemma sum_Icc_stdExp_mul_eq {N : ℕ} {α : ℝ}
    (hper : CircleMethod.stdExp ((N : ℝ) * α) = 1) :
    ∑ m ∈ Finset.Icc 1 N, CircleMethod.stdExp ((m : ℝ) * α) =
      if CircleMethod.stdExp α = 1 then (N : ℂ) else 0 := by
  set ω : ℂ := CircleMethod.stdExp α
  have hpow : ∀ m : ℕ, CircleMethod.stdExp ((m : ℝ) * α) = ω ^ m :=
    fun m ↦ CircleMethod.stdExp_nat_mul m α
  have hωN : ω ^ N = 1 := by rw [← hpow N]; exact hper
  have hreindex : ∑ m ∈ Finset.Icc 1 N, ω ^ m = ω * ∑ j ∈ Finset.range N, ω ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
        by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [← pow_succ', Nat.sub_add_cancel hm.1])
  simp_rw [hpow]
  rw [hreindex]
  by_cases hω : ω = 1
  · rw [ite_eq_left hω, hω, one_mul]; simp
  · rw [ite_eq_right hω]
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω), mul_zero]

private lemma stdExp_sub_div_eq_one_iff {s r k a b : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (ha2 : a ≤ r ^ s) (hb2 : b ≤ k ^ s) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    CircleMethod.stdExp ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ)) = 1 ↔
      a * k ^ s = b * r ^ s := by
  have hrs_r : ((r ^ s : ℕ) : ℝ) ≠ 0 := by positivity
  have hks_r : ((k ^ s : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hα_eq : (a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ) = (m : ℝ) :=
      Complex.ofReal_injective (by simpa using mul_left_cancel₀ hpiI (hm.trans (by ring)))
    have ha_pos : 0 < (a : ℝ) / ((r ^ s : ℕ) : ℝ) := by positivity
    have ha_le : (a : ℝ) / ((r ^ s : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ha2)
    have hb_pos : 0 < (b : ℝ) / ((k ^ s : ℕ) : ℝ) := by positivity
    have hb_le : (b : ℝ) / ((k ^ s : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hb2)
    have hm0 : m = 0 := by
      have h1' : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
      have h2' : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega
    rw [hm0, Int.cast_zero] at hα_eq
    exact_mod_cast (div_eq_div_iff hrs_r hks_r).mp (sub_eq_zero.mp hα_eq)
  · have hdiv : (a : ℝ) / ((r ^ s : ℕ) : ℝ) = (b : ℝ) / ((k ^ s : ℕ) : ℝ) :=
      (div_eq_div_iff hrs_r hks_r).mpr (by exact_mod_cast heq)
    rw [hdiv, sub_self, CircleMethod.stdExp_zero]

private lemma eq_of_mul_pow_eq_of_genGcd {s r k a b : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (ha : Nat.genGcd s a (r ^ s) = 1) (hb : Nat.genGcd s b (k ^ s) = 1)
    (heq : a * k ^ s = b * r ^ s) : r = k := by
  have hrs0 : r ^ s ≠ 0 := pow_ne_zero s (by omega)
  have hks0 : k ^ s ≠ 0 := pow_ne_zero s (by omega)
  set g := r.gcd k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hr
  set r' := r / g
  set k' := k / g
  have hcop : Nat.Coprime r' k' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hr_eq : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r k)).symm
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r k)).symm
  have hcancel : a * k' ^ s = b * r' ^ s := by
    rw [hr_eq, hk_eq, mul_pow, mul_pow] at heq
    have hgs_pos : 0 < g ^ s := pow_pos hg_pos s
    exact Nat.eq_of_mul_eq_mul_left hgs_pos (by linear_combination heq)
  have hr'1 : r' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (ha ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hrs0)).mpr
      ⟨(hcop.pow s s).dvd_of_dvd_mul_right (hcancel.symm ▸ dvd_mul_left (r' ^ s) b),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r k)) s⟩))).resolve_right
    (by omega)
  have hk'1 : k' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (hb ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hks0)).mpr
      ⟨(hcop.symm.pow s s).dvd_of_dvd_mul_right (hcancel ▸ dvd_mul_left (k' ^ s) a),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r k)) s⟩))).resolve_right
    (by omega)
  rw [hr_eq, hk_eq, hr'1, hk'1]

/-- **Shifted full-period orthogonality of Cohen–Ramanujan sums**: for $1 \le s$, $1 \le R$,
divisors $r \mid R$ and $k \mid R$, and any integer shift $h \in \mathbb{Z}$,
$$\sum_{n=1}^{R^s} c_r^s(n)\,c_k^s(n + h) = \delta_{r,k}\,R^s\,c_r^s(h).$$ -/
theorem sum_Icc_cohenRamanujanSum_mul_shift {s R r k : ℕ} (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hr : r ∣ R) (hk : k ∣ R) (h : ℤ) :
    ∑ n ∈ Finset.Icc 1 (R ^ s),
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n : ℤ) + h) =
      if r = k then ((R ^ s : ℕ) : ℂ) * Complex.cohenRamanujanSum s r h else 0 := by
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hr; omega
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hk; omega
  have hrs_pos : 0 < r ^ s := pow_pos hr_pos s
  let Sr := (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)
  let Sk := (Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1)
  have hmul_expand : ∀ n ∈ Finset.Icc 1 (R ^ s),
      Complex.cohenRamanujanSum s r (n : ℤ) * Complex.cohenRamanujanSum s k ((n : ℤ) + h) =
        ∑ a ∈ Sr, ∑ b ∈ Sk,
          CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((k ^ s : ℕ) : ℝ))) *
            CircleMethod.stdExp
              ((n : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ))) := by
    intro n _
    rw [(Complex.conj_cohenRamanujanSum s k ((n : ℤ) + h)).symm,
      Complex.cohenRamanujanSum_def, ite_eq_right (by omega),
      Complex.cohenRamanujanSum_def, ite_eq_right (by omega), map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [starRingEnd_apply, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add,
      ← CircleMethod.stdExp_add]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hmul_expand, Finset.sum_comm]
  have hcomm2 :
      (∑ a ∈ Sr, ∑ n ∈ Finset.Icc 1 (R ^ s), ∑ b ∈ Sk,
        CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((k ^ s : ℕ) : ℝ))) *
          CircleMethod.stdExp
            ((n : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ)))) =
      ∑ a ∈ Sr, ∑ b ∈ Sk,
        CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((k ^ s : ℕ) : ℝ))) *
          ∑ n ∈ Finset.Icc 1 (R ^ s), CircleMethod.stdExp
            ((n : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hcomm2]
  have hinner : ∀ a ∈ Sr, ∀ b ∈ Sk,
      ∑ n ∈ Finset.Icc 1 (R ^ s),
        CircleMethod.stdExp
          ((n : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ))) =
        if a * k ^ s = b * r ^ s then ((R ^ s : ℕ) : ℂ) else 0 := by
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have hper : CircleMethod.stdExp (((R ^ s : ℕ) : ℝ) *
        ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ))) = 1 := by
      have hrs_r : ((r ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hks_r : ((k ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul_r := Nat.cast_div (pow_dvd_pow_of_dvd hr s) hrs_r
      have hmul_k := Nat.cast_div (pow_dvd_pow_of_dvd hk s) hks_r
      have hint : ((R ^ s : ℕ) : ℝ) *
          ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ)) =
          (((a * (R ^ s / r ^ s) : ℕ) : ℤ) - ((b * (R ^ s / k ^ s) : ℕ) : ℤ) : ℤ) := by
        rw [mul_sub, show ((R ^ s : ℕ) : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ)) =
            (a : ℝ) * (((R ^ s : ℕ) : ℝ) / ((r ^ s : ℕ) : ℝ)) by ring,
          show ((R ^ s : ℕ) : ℝ) * ((b : ℝ) / ((k ^ s : ℕ) : ℝ)) =
            (b : ℝ) * (((R ^ s : ℕ) : ℝ) / ((k ^ s : ℕ) : ℝ)) by ring, ← hmul_r, ← hmul_k]
        push_cast; rfl
      rw [hint]; exact CircleMethod.stdExp_intCast _
    rw [sum_Icc_stdExp_mul_eq hper]
    have hiff := stdExp_sub_div_eq_one_iff hr_pos hk_pos ha.1.2 hb.1.2 ha.1.1 hb.1.1
    by_cases hmul : a * k ^ s = b * r ^ s
    · rw [ite_eq_left (hiff.mpr hmul), ite_eq_left hmul]
    · rw [ite_eq_right (mt hiff.mp hmul), ite_eq_right hmul]
  have hrew :
      (∑ a ∈ Sr, ∑ b ∈ Sk,
        CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((k ^ s : ℕ) : ℝ))) *
          ∑ n ∈ Finset.Icc 1 (R ^ s), CircleMethod.stdExp
            ((n : ℝ) * ((a : ℝ) / ((r ^ s : ℕ) : ℝ) - (b : ℝ) / ((k ^ s : ℕ) : ℝ)))) =
      ∑ a ∈ Sr, ∑ b ∈ Sk,
        CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((k ^ s : ℕ) : ℝ))) *
          (if a * k ^ s = b * r ^ s then ((R ^ s : ℕ) : ℂ) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hinner a ha b hb]
  rw [hrew]
  by_cases hrk : r = k
  · subst hrk; rw [ite_eq_left rfl]
    have hdiag : ∀ a ∈ Sr,
        (∑ b ∈ Sr, CircleMethod.stdExp (-((h : ℝ) * (b : ℝ) / ((r ^ s : ℕ) : ℝ))) *
          (if a * r ^ s = b * r ^ s then ((R ^ s : ℕ) : ℂ) else 0)) =
          ((R ^ s : ℕ) : ℂ) *
            CircleMethod.stdExp (((-h : ℤ) : ℝ) * (a : ℝ) / ((r ^ s : ℕ) : ℝ)) := by
      intro a ha
      have hmul_iff : ∀ b : ℕ, a * r ^ s = b * r ^ s ↔ b = a := fun b ↦
        ⟨fun h' ↦ (Nat.mul_right_cancel hrs_pos h').symm, fun h' ↦ by rw [h']⟩
      simp_rw [hmul_iff, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Sr a, ite_eq_left ha, mul_comm]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    have hcr : ∑ a ∈ Sr, CircleMethod.stdExp (((-h : ℤ) : ℝ) * (a : ℝ) / ((r ^ s : ℕ) : ℝ)) =
        Complex.cohenRamanujanSum s r (-h) := by
      rw [Complex.cohenRamanujanSum_def, ite_eq_right (by omega)]
    rw [hcr, Complex.cohenRamanujanSum_neg_right]
  · rw [ite_eq_right hrk]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    rw [ite_eq_right fun heq ↦ hrk (eq_of_mul_pow_eq_of_genGcd hs hr_pos hk_pos ha.2 hb.2 heq),
      mul_zero]

private lemma tendsto_inv_mul_sum_Icc_of_periodic {P : ℕ} (hP : 1 ≤ P) {F : ℕ → ℂ} {L : ℂ}
    (hper : ∀ n : ℕ, F (n + P) = F n)
    (hsum : ∑ n ∈ Finset.Icc 1 P, F n = (P : ℂ) * L) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F n)
      Filter.atTop (𝓝 L) := by
  have hper_mul : ∀ q n : ℕ, F (n + P * q) = F n := by
    intro q
    induction q with
    | zero => intro n; simp
    | succ q ih =>
      intro n
      rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hsum_blocks : ∀ q : ℕ, ∑ n ∈ Finset.Ico 1 (P * q + 1), F n = (q : ℂ) * ((P : ℂ) * L) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Finset.sum_Ico_consecutive F (n := P * q + 1) (by omega) (by omega), ih]
      have hshift : ∑ n ∈ Finset.Ico (P * q + 1) (P * q + P + 1), F n =
          ∑ n ∈ Finset.Ico 1 (P + 1), F (n + P * q) := by
        have h := Finset.sum_Ico_add' F 1 (P + 1) (P * q)
        simpa only [Nat.add_comm 1 (P * q), Nat.add_right_comm P 1 (P * q),
          Nat.add_comm P (P * q)] using h.symm
      have hIcoP : Finset.Ico 1 (P + 1) = Finset.Icc 1 P := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hshift, Finset.sum_congr rfl fun n _ ↦ hper_mul q n, hIcoP, hsum]
      push_cast; ring
  let B : ℝ := ∑ r ∈ Finset.range P, ‖F r‖
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF_le : ∀ n : ℕ, ‖F n‖ ≤ B := by
    intro n
    have hn_eq : F n = F (n % P) := by
      conv_lhs => rw [← Nat.div_add_mod n P, add_comm]
      exact hper_mul (n / P) (n % P)
    rw [hn_eq]
    exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt n hP))
  let C : ℝ := (P : ℝ) * B + (P : ℝ) * ‖L‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ C * (N : ℝ)⁻¹) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, F n) - L =
        ((N : ℂ)⁻¹) * ((∑ n ∈ Finset.Icc 1 N, F n) - (N : ℂ) * L) := by
      rw [mul_sub, inv_mul_cancel_left₀ hN0]
    set A := P * (N / P)
    have hAN : A + N % P = N := Nat.div_add_mod N P
    have hA_le : A ≤ N := by omega
    have hIcoN : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsplit : ∑ n ∈ Finset.Icc 1 N, F n =
        ((N / P : ℕ) : ℂ) * ((P : ℂ) * L) + ∑ n ∈ Finset.Ico (A + 1) (N + 1), F n := by
      rw [hIcoN, ← Finset.sum_Ico_consecutive F (n := A + 1) (by omega) (by omega),
        hsum_blocks (N / P)]
    have hNL : (N : ℂ) * L = ((N / P : ℕ) : ℂ) * ((P : ℂ) * L) + ((N % P : ℕ) : ℂ) * L := by
      conv_lhs => rw [← hAN]
      dsimp only [A]; push_cast; ring
    have hrem_norm : ‖(∑ n ∈ Finset.Icc 1 N, F n) - (N : ℂ) * L‖ ≤ C := by
      rw [hsplit, hNL, add_sub_add_left_eq_sub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc
          ‖∑ n ∈ Finset.Ico (A + 1) (N + 1), F n‖
            ≤ ∑ n ∈ Finset.Ico (A + 1) (N + 1), ‖F n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico (A + 1) (N + 1), B := Finset.sum_le_sum fun n _ ↦ hF_le n
          _ = (((N + 1) - (A + 1) : ℕ) : ℝ) * B := by simp
          _ ≤ (P : ℝ) * B := by
            have hcard : (N + 1) - (A + 1) ≤ P := by
              have hlt : N % P < P := Nat.mod_lt N hP
              omega
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB_nonneg
      · rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mod_lt N hP).le) (norm_nonneg L)
    rw [norm_norm, hsub, norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right hrem_norm (by positivity)
  · simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- **Cesàro shifted correlation limit for Cohen–Ramanujan sums**: for $1 \le s$, $1 \le r$,
$1 \le k$, and $h \in \mathbb{Z}$,
$$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) = \delta_{r,k}\,c_r^s(h).$$ -/
theorem tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift {s r k : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k) (h : ℤ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n : ℤ) + h))
      Filter.atTop
      (𝓝 (if r = k then Complex.cohenRamanujanSum s r h else 0)) := by
  set R := r.lcm k
  have hR : 1 ≤ R := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hrR : r ∣ R := Nat.dvd_lcm_left r k
  have hkR : k ∣ R := Nat.dvd_lcm_right r k
  set P := R ^ s
  have hP : 1 ≤ P := Nat.one_le_pow s R hR
  refine tendsto_inv_mul_sum_Icc_of_periodic hP (fun n ↦ ?_) ?_
  · obtain ⟨q₁, hq₁⟩ := pow_dvd_pow_of_dvd hrR s
    obtain ⟨q₂, hq₂⟩ := pow_dvd_pow_of_dvd hkR s
    have h1 : Complex.cohenRamanujanSum s r ((n + P : ℕ) : ℤ) =
        Complex.cohenRamanujanSum s r (n : ℤ) := by
      have heq : ((n + P : ℕ) : ℤ) = (n : ℤ) + (q₁ : ℤ) * ((r ^ s : ℕ) : ℤ) := by
        change ((n + R ^ s : ℕ) : ℤ) = _
        rw [hq₁]; push_cast; ring
      rw [heq, Complex.cohenRamanujanSum_add_mul_right]
    have h2 : Complex.cohenRamanujanSum s k (((n + P : ℕ) : ℤ) + h) =
        Complex.cohenRamanujanSum s k ((n : ℤ) + h) := by
      have heq : ((n + P : ℕ) : ℤ) + h = ((n : ℤ) + h) + (q₂ : ℤ) * ((k ^ s : ℕ) : ℤ) := by
        change ((n + R ^ s : ℕ) : ℤ) + h = _
        rw [hq₂]; push_cast; ring
      rw [heq, Complex.cohenRamanujanSum_add_mul_right]
    rw [h1, h2]
  · rw [sum_Icc_cohenRamanujanSum_mul_shift hs hR hrR hkR h]
    split_ifs <;> simp [P]

/-! ### Uniform $L^2$ Mean-Square and Cauchy–Schwarz Correlation Bounds -/

private lemma abs_moebius_le_one (m : ℕ) : |μ m| ≤ 1 := by
  have hsq : μ m ^ 2 ≤ 1 := by
    rw [ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Uniform $L^2$ mean-square bound for Cohen–Ramanujan sums**: for all $s, r, M \in \mathbb{N}$,
$$\sum_{n=1}^M \lVert c_r^s(n) \rVert^2 \le M\,r^s\,\tau_s(r^s)^2.$$ -/
theorem sum_Icc_norm_sq_cohenRamanujanSum_le (s r M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 ≤
      (M : ℝ) * (r ^ s : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2 := by
  by_cases h0 : s = 0 ∨ r = 0
  · have hzero : ∀ n : ℕ, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 = 0 := by
      intro n
      rcases h0 with rfl | rfl <;> simp
    simp_rw [hzero]
    rw [Finset.sum_const_zero]
    positivity
  · have hs : 1 ≤ s := by omega
    have hr : 1 ≤ r := by omega
    have hpt : ∀ n : ℕ, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ≤
        ∑ d ∈ r.divisors, (if d ^ s ∣ n then ((d ^ s : ℕ) : ℝ) else 0) := by
      intro n
      rw [Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast, Int.cohenRamanujanSum_def,
        ite_eq_right h0]
      have hfilt : r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)) =
          r.divisors.filter (fun d ↦ d ^ s ∣ n) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_filter, Int.natCast_dvd_natCast]
      rw [hfilt, ← Int.cast_abs, ← Finset.sum_filter]
      have hint :
          |∑ d ∈ r.divisors.filter (fun d ↦ d ^ s ∣ n), μ (r / d) * ((d ^ s : ℕ) : ℤ)| ≤
            ∑ d ∈ r.divisors.filter (fun d ↦ d ^ s ∣ n), ((d ^ s : ℕ) : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ by
          rw [abs_mul, abs_of_nonneg (a := ((d ^ s : ℕ) : ℤ)) (Nat.cast_nonneg _)]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (abs_moebius_le_one _) (Nat.cast_nonneg _))
      refine (Int.cast_le (R := ℝ).mpr hint).trans_eq ?_
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Int.cast_natCast _
    have hsq : ∀ n : ℕ, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 ≤
        ∑ d₁ ∈ r.divisors, ∑ d₂ ∈ r.divisors,
          (if d₁ ^ s ∣ n ∧ d₂ ^ s ∣ n then ((d₁ ^ s * d₂ ^ s : ℕ) : ℝ) else 0) := by
      intro n
      refine (pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2).trans_eq ?_
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
      by_cases h₁ : d₁ ^ s ∣ n <;> by_cases h₂ : d₂ ^ s ∣ n <;> simp [h₁, h₂, Nat.cast_mul]
    refine (Finset.sum_le_sum fun n _ ↦ hsq n).trans ?_
    rw [Finset.sum_comm]
    have hcomm :
        (∑ d₁ ∈ r.divisors, ∑ n ∈ Finset.Icc 1 M, ∑ d₂ ∈ r.divisors,
          (if d₁ ^ s ∣ n ∧ d₂ ^ s ∣ n then ((d₁ ^ s * d₂ ^ s : ℕ) : ℝ) else 0)) =
        ∑ d₁ ∈ r.divisors, ∑ d₂ ∈ r.divisors, ∑ n ∈ Finset.Icc 1 M,
          (if d₁ ^ s ∣ n ∧ d₂ ^ s ∣ n then ((d₁ ^ s * d₂ ^ s : ℕ) : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm]
    have hinner : ∀ d₁ ∈ r.divisors, ∀ d₂ ∈ r.divisors,
        ∑ n ∈ Finset.Icc 1 M,
          (if d₁ ^ s ∣ n ∧ d₂ ^ s ∣ n then ((d₁ ^ s * d₂ ^ s : ℕ) : ℝ) else 0) ≤
        (M : ℝ) * (r ^ s : ℝ) := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
      have hds₁ : 1 ≤ d₁ ^ s := Nat.one_le_pow s d₁ hd₁_pos
      have hds₂ : 1 ≤ d₂ ^ s := Nat.one_le_pow s d₂ hd₂_pos
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Nat.card_Icc_dvd_and_dvd hds₁ hds₂]
      set L := (d₁ ^ s).lcm (d₂ ^ s)
      set G := Nat.genGcd s (d₁ ^ s) (d₂ ^ s)
      have hG_le : G ≤ r ^ s :=
        (Nat.le_of_dvd hds₁ (Nat.genGcd_dvd_left hs)).trans
          (Nat.pow_le_pow_left (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd₁)) s)
      have hnat : (M / L) * (d₁ ^ s * d₂ ^ s) ≤ M * r ^ s := by
        calc
          (M / L) * (d₁ ^ s * d₂ ^ s)
            = (M / L) * (G * L) := by rw [Nat.genGcd_pow_mul_lcm hs d₁ d₂]
          _ = (L * (M / L)) * G := by ring
          _ ≤ M * G := Nat.mul_le_mul_right G (Nat.mul_div_le M L)
          _ ≤ M * r ^ s := Nat.mul_le_mul_left M hG_le
      exact_mod_cast hnat
    refine (Finset.sum_le_sum fun d₁ hd₁ ↦
      Finset.sum_le_sum fun d₂ hd₂ ↦ hinner d₁ hd₁ d₂ hd₂).trans_eq ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← ArithmeticFunction.sigma_zero_apply,
      ← ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs r]
    ring

/-- **Uniform Cauchy–Schwarz shifted correlation bound**: for all $s, r, k, h \in \mathbb{N}$ and
$1 \le N$,
$$\left\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \right\rVert \le
  N\,\sqrt{h + 1}\,(r^s k^s)^{1/2}\,\tau_s(r^s)\,\tau_s(k^s).$$ -/
theorem norm_sum_Icc_cohenRamanujanSum_mul_shift_le (s r k h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ≤
      (N : ℝ) * Real.sqrt ((h : ℝ) + 1) * (((r ^ s * k ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
  have hcs :
      ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ≤
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N,
            ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h1 := sum_Icc_norm_sq_cohenRamanujanSum_le s r N
  have h2 : ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2 ≤
      (N : ℝ) * ((h : ℝ) + 1) * (k ^ s : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2 := by
    have hreidx : ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2 =
        ∑ m ∈ Finset.Icc (1 + h) (N + h), ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 :=
      Finset.sum_bij (fun n _ ↦ n + h)
        (fun n hn ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega))
        (fun a _ b _ hab ↦ Nat.add_right_cancel hab)
        (fun m hm ↦ ⟨m - h, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    have hsub : ∑ m ∈ Finset.Icc (1 + h) (N + h), ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 (N + h), ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) le_rfl) (fun _ _ _ ↦ sq_nonneg _)
    have hNh : ((N + h : ℕ) : ℝ) ≤ (N : ℝ) * ((h : ℝ) + 1) := by
      have hnat : N + h ≤ N * (h + 1) := by
        rw [Nat.mul_add, Nat.mul_one, add_comm (N * h)]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left h hN) N
      exact_mod_cast hnat
    refine (hreidx.trans_le (hsub.trans (sum_Icc_norm_sq_cohenRamanujanSum_le s k (N + h)))).trans
      ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNh (by positivity)) (sq_nonneg _)
  refine hcs.trans ?_
  set τr : ℝ := (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)
  set τk : ℝ := (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)
  have hτr : 0 ≤ τr := Nat.cast_nonneg _
  have hτk : 0 ≤ τk := Nat.cast_nonneg _
  refine (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity),
    show (N : ℝ) * (r ^ s : ℝ) * τr ^ 2 * ((N : ℝ) * ((h : ℝ) + 1) * (k ^ s : ℝ) * τk ^ 2) =
      ((N : ℝ) * τr * τk) ^ 2 * (((h : ℝ) + 1) * ((r ^ s * k ^ s : ℕ) : ℝ)) by
      push_cast; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((r ^ s * k ^ s : ℕ) : ℝ)]
  ring

/-! ### Shifted Convolution Limit, Guarded Asymptotics, and Zero-Main-Term Counterexample -/

/-- **Diagonal summability of the shifted convolution main term**: under the product divisor-weight
summability condition, the series $\sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ is
absolutely summable for every shift $h \in \mathbb{Z}$ and order $1 \le s$. -/
theorem summable_diag_cohenRamanujan_mul {s : ℕ} {fHat gHat : ℕ → ℂ} (hs : 1 ≤ s)
    (hweight : Summable (fun rk : ℕ × ℕ ↦
      ‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ s * rk.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rk.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rk.2 ^ s) : ℝ)))
    (h : ℤ) :
    Summable (fun r : ℕ ↦ ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖) := by
  have hdiag := hweight.comp_injective (i := fun r : ℕ ↦ (r, r))
    (fun _ _ hab ↦ (Prod.mk.inj hab).1)
  refine hdiag.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
  dsimp only [Function.comp_def]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Complex.cohenRamanujanSum_zero_right, mul_zero, norm_zero]
    positivity
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hτ_one : (1 : ℝ) ≤ ArithmeticFunction.powDivisorCount s (r ^ s) :=
      Nat.one_le_cast.mpr (ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s r hr1))
    have hrpow : (((r ^ s * r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) = (r ^ s : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show ((r ^ s * r ^ s : ℕ) : ℝ) = (r ^ s : ℝ) ^ 2 by push_cast; ring,
        Real.sqrt_sq (by positivity)]
    rw [norm_mul, norm_mul, hrpow]
    calc
      ‖fHat r‖ * ‖gHat r‖ * ‖Complex.cohenRamanujanSum s r h‖
        ≤ ‖fHat r‖ * ‖gHat r‖ *
            ((r ^ s : ℝ) * ArithmeticFunction.powDivisorCount s (r ^ s)) :=
          mul_le_mul_of_nonneg_left
            (Complex.norm_cohenRamanujanSum_le_pow_mul_powDivisorCount s r h) (by positivity)
      _ = (‖fHat r‖ * ‖gHat r‖ * (r ^ s : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) * 1 := by ring
      _ ≤ (‖fHat r‖ * ‖gHat r‖ * (r ^ s : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) :=
          mul_le_mul_of_nonneg_left hτ_one (by positivity)

/-- **Unconditional Cesàro shifted convolution limit for Cohen–Ramanujan expansions**: if $f$ and
$g$ admit absolutely convergent order-$s$ Cohen–Ramanujan expansions ($1 \le s$) satisfying the
product divisor-weight summability bound, then for every shift $h \in \mathbb{N}$,
$$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N f(n)\,g(n + h) =
  \sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h).$$ -/
theorem tendsto_shifted_convolution_cohenRamanujan {s : ℕ} {f fHat g gHat : ℕ → ℂ}
    (hs : 1 ≤ s)
    (hf : HasCohenRamanujanExpansion s f fHat)
    (hg : HasCohenRamanujanExpansion s g gHat)
    (hweight : Summable (fun rk : ℕ × ℕ ↦
      ‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ s * rk.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rk.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rk.2 ^ s) : ℝ)))
    (h : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n * g (n + h))
      Filter.atTop
      (𝓝 (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ))) := by
  let S : ℕ → ℕ × ℕ → ℂ := fun N rk ↦
    ((N : ℂ)⁻¹) * ((fHat rk.1 * gHat rk.2) *
      ∑ n ∈ Finset.Icc 1 N, Complex.cohenRamanujanSum s rk.1 (n : ℤ) *
        Complex.cohenRamanujanSum s rk.2 ((n + h : ℕ) : ℤ))
  let L : ℕ × ℕ → ℂ := fun rk ↦
    if rk.1 = rk.2 then fHat rk.1 * gHat rk.2 * Complex.cohenRamanujanSum s rk.1 (h : ℤ) else 0
  let bound : ℕ × ℕ → ℝ := fun rk ↦
    Real.sqrt ((h : ℝ) + 1) *
      (‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ s * rk.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rk.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rk.2 ^ s) : ℝ))
  have hpt : ∀ rk : ℕ × ℕ, Filter.Tendsto (fun N : ℕ ↦ S N rk) Filter.atTop (𝓝 (L rk)) := by
    rintro ⟨r, k⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · have hS0 : (fun N : ℕ ↦ S N (0, k)) = 0 := by
        ext N; simp [S]
      have hL0 : L (0, k) = 0 := by simp [L]
      rw [hS0, hL0]; exact tendsto_const_nhds
    · rcases eq_or_ne k 0 with rfl | hk0
      · have hS0 : (fun N : ℕ ↦ S N (r, 0)) = 0 := by
          ext N; simp [S]
        have hL0 : L (r, 0) = 0 := by simp [L, hr0]
        rw [hS0, hL0]; exact tendsto_const_nhds
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hlim := (tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift hs hr1 hk1 (h : ℤ))
          |>.const_mul (fHat r * gHat k)
        have hS_eq : (fun N : ℕ ↦ S N (r, k)) = fun N : ℕ ↦
            (fHat r * gHat k) * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s r (n : ℤ) *
                Complex.cohenRamanujanSum s k ((n : ℤ) + (h : ℤ))) := by
          ext N; simp only [S, Nat.cast_add]; ring
        have hL_eq : L (r, k) =
            (fHat r * gHat k) * (if r = k then Complex.cohenRamanujanSum s r (h : ℤ) else 0) := by
          dsimp only [L]; split_ifs <;> ring
        rw [hS_eq, hL_eq]
        exact hlim
  have hdom : ∀ᶠ N : ℕ in Filter.atTop, ∀ rk : ℕ × ℕ, ‖S N rk‖ ≤ bound rk := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN rk
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [show ‖S N rk‖ = (N : ℝ)⁻¹ * (‖fHat rk.1‖ * ‖gHat rk.2‖ *
        ‖∑ n ∈ Finset.Icc 1 N, Complex.cohenRamanujanSum s rk.1 (n : ℤ) *
          Complex.cohenRamanujanSum s rk.2 ((n + h : ℕ) : ℤ)‖) by
      simp only [S, norm_mul, norm_inv, Complex.norm_natCast]]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (norm_sum_Icc_cohenRamanujanSum_mul_shift_le s rk.1 rk.2 h hN) (by positivity))
      (by positivity)).trans_eq ?_
    dsimp only [bound]
    field_simp [hN_pos.ne']
  have htannery := tendsto_tsum_of_dominated_convergence (hweight.mul_left _) hpt hdom
  have hL_tsum : (∑' rk : ℕ × ℕ, L rk) =
      ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) := by
    have hinj : Function.Injective (fun r : ℕ ↦ (r, r)) := fun _ _ hab ↦ (Prod.mk.inj hab).1
    rw [← hinj.tsum_eq fun rk hrk ↦ by
      rw [Function.mem_support] at hrk
      by_cases heq : rk.1 = rk.2
      · exact ⟨rk.1, Prod.ext rfl heq⟩
      · exact absurd (by simp [L, heq]) hrk]
    exact tsum_congr fun r ↦ by simp [L]
  rw [← hL_tsum]
  refine htannery.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      f n * g (n + h) = ∑' rk : ℕ × ℕ,
        (fHat rk.1 * gHat rk.2) * (Complex.cohenRamanujanSum s rk.1 (n : ℤ) *
          Complex.cohenRamanujanSum s rk.2 ((n + h : ℕ) : ℤ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨hf_sum, hf_eq⟩ := hf n hn1
    obtain ⟨hg_sum, hg_eq⟩ := hg (n + h) (by omega)
    rw [hf_eq, hg_eq, tsum_mul_tsum_of_summable_norm hf_sum hg_sum]
    exact tsum_congr fun _ ↦ by ring
  have hsumm : ∀ n ∈ Finset.Icc 1 N,
      Summable (fun rk : ℕ × ℕ ↦ (fHat rk.1 * gHat rk.2) *
        (Complex.cohenRamanujanSum s rk.1 (n : ℤ) *
          Complex.cohenRamanujanSum s rk.2 ((n + h : ℕ) : ℤ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hprod := summable_mul_of_summable_norm (hf n hn1).1 (hg (n + h) (by omega)).1
    exact hprod.congr fun _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum hsumm, ← tsum_mul_left]
  exact tsum_congr fun rk ↦ by simp only [S, Finset.mul_sum]

/-- **Ratio-limit shifted convolution theorem for Cohen–Ramanujan expansions**: under the
hypotheses of `tendsto_shifted_convolution_cohenRamanujan` together with non-vanishing of the
main-term constant $\sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h) \ne 0$,
$$\lim_{N \to \infty}
  \frac{\sum_{n=1}^N f(n)\,g(n + h)}{N \sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)}
  = 1.$$ -/
theorem tendsto_ratio_shifted_convolution_cohenRamanujan {s : ℕ} {f fHat g gHat : ℕ → ℂ}
    (hs : 1 ≤ s)
    (hf : HasCohenRamanujanExpansion s f fHat)
    (hg : HasCohenRamanujanExpansion s g gHat)
    (hweight : Summable (fun rk : ℕ × ℕ ↦
      ‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ s * rk.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rk.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rk.2 ^ s) : ℝ)))
    (h : ℕ)
    (hne : ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) /
        ((N : ℂ) * ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)))
      Filter.atTop (𝓝 1) := by
  set C : ℂ := ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)
  have hlim := (tendsto_shifted_convolution_cohenRamanujan hs hf hg hweight h).mul_const C⁻¹
  rw [mul_inv_cancel₀ hne] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Asymptotic equivalence for shifted convolutions of Cohen–Ramanujan expansions**: under the
hypotheses of `tendsto_shifted_convolution_cohenRamanujan` together with non-vanishing of the
main-term constant $\sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h) \ne 0$,
$$\sum_{n=1}^N f(n)\,g(n + h) \sim N \sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$$
along `Filter.atTop`. -/
theorem isEquivalent_shifted_convolution_cohenRamanujan {s : ℕ} {f fHat g gHat : ℕ → ℂ}
    (hs : 1 ≤ s)
    (hf : HasCohenRamanujanExpansion s f fHat)
    (hg : HasCohenRamanujanExpansion s g gHat)
    (hweight : Summable (fun rk : ℕ × ℕ ↦
      ‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ s * rk.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rk.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rk.2 ^ s) : ℝ)))
    (h : ℕ)
    (hne : ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + h))
      (fun N : ℕ ↦ (N : ℂ) * ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_ratio_shifted_convolution_cohenRamanujan hs hf hg hweight h hne)

/-- **Zero-main-term counterexample to unguarded asymptotic equivalence**: at $s = 1$ and $h = 1$,
the constant function $f(n) = 1$ (with $\widehat{f} = \mathbf{1}_{\{1\}}$) and the alternating
character $g(n) = (-1)^n = c_2^1(n)$ (with $\widehat{g} = \mathbf{1}_{\{2\}}$) satisfy both
absolutely convergent Cohen–Ramanujan expansion hypotheses and the product divisor-weight
summability hypothesis, have vanishing main-term series
$\sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^1(1) = 0$, and fail both `Asymptotics.IsEquivalent` and
ratio convergence to $1$ because $\sum_{n=1}^{2m+1} f(n)\,g(n + 1) = 1 \ne 0$ for every
$m \in \mathbb{N}$. -/
theorem shifted_convolution_zero_main_term_counterexample :
    let f : ℕ → ℂ := fun _ ↦ 1
    let fHat : ℕ → ℂ := Pi.single 1 1
    let g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n
    let gHat : ℕ → ℂ := Pi.single 2 1
    HasCohenRamanujanExpansion 1 f fHat ∧
      HasCohenRamanujanExpansion 1 g gHat ∧
      Summable (fun rk : ℕ × ℕ ↦
        ‖fHat rk.1‖ * ‖gHat rk.2‖ * (((rk.1 ^ 1 * rk.2 ^ 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (ArithmeticFunction.powDivisorCount 1 (rk.1 ^ 1) : ℝ) *
          (ArithmeticFunction.powDivisorCount 1 (rk.2 ^ 1) : ℝ)) ∧
      (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum 1 r (1 : ℤ)) = 0 ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + 1))
          (fun N : ℕ ↦ (N : ℂ) *
            ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum 1 r (1 : ℤ)) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n * g (n + 1)) /
            ((N : ℂ) * ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum 1 r (1 : ℤ)))
          Filter.atTop (𝓝 1) := by
  dsimp only
  have hf : HasCohenRamanujanExpansion 1 (fun _ : ℕ ↦ (1 : ℂ)) (Pi.single 1 1) :=
    hasCohenRamanujanExpansion_const le_rfl 1
  have hg_eq : ∀ n : ℕ, (-1 : ℂ) ^ n = 1 * Complex.cohenRamanujanSum 1 2 (n : ℤ) := by
    intro n
    rw [one_mul, Complex.cohenRamanujanSum_prime Nat.prime_two, pow_one, Nat.cast_ofNat]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hdvd : (2 : ℤ) ∣ ((2 * m : ℕ) : ℤ) := ⟨m, by push_cast; ring⟩
      rw [ite_eq_left hdvd, pow_mul]
      norm_num
    · have hndvd : ¬ ((2 : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hndvd, pow_add, pow_mul, pow_one]
      norm_num
  have hg : HasCohenRamanujanExpansion 1 (fun n : ℕ ↦ (-1 : ℂ) ^ n) (Pi.single 2 1) := by
    convert hasCohenRamanujanExpansion_single 1 2 1 with n
    exact hg_eq n
  have hweight : Summable (fun rk : ℕ × ℕ ↦
      ‖(Pi.single 1 (1 : ℂ) : ℕ → ℂ) rk.1‖ * ‖(Pi.single 2 (1 : ℂ) : ℕ → ℂ) rk.2‖ *
        (((rk.1 ^ 1 * rk.2 ^ 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount 1 (rk.1 ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (rk.2 ^ 1) : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {(1, 2)}) fun rk hrk ↦ ?_
    rw [Finset.mem_singleton] at hrk
    by_cases h1 : rk.1 = 1
    · have h2 : rk.2 ≠ 2 := fun h2 ↦ hrk (Prod.ext h1 h2)
      simp [Pi.single_eq_of_ne h2]
    · simp [Pi.single_eq_of_ne h1]
  have hmain : (∑' r : ℕ, (Pi.single 1 (1 : ℂ) : ℕ → ℂ) r *
      (Pi.single 2 (1 : ℂ) : ℕ → ℂ) r * Complex.cohenRamanujanSum 1 r (1 : ℤ)) = 0 := by
    have hzero : ∀ r : ℕ, (Pi.single 1 (1 : ℂ) : ℕ → ℂ) r *
        (Pi.single 2 (1 : ℂ) : ℕ → ℂ) r * Complex.cohenRamanujanSum 1 r (1 : ℤ) = 0 := by
      intro r
      by_cases hr1 : r = 1
      · subst hr1; simp
      · simp [Pi.single_eq_of_ne hr1]
    simp_rw [hzero, tsum_zero]
  have hodd : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 (2 * m + 1), (1 : ℂ) * (-1 : ℂ) ^ (n + 1) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have htop1 : 1 ≤ 2 * m + 2 := by omega
      have htop2 : 1 ≤ 2 * m + 3 := by omega
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_Icc_succ_top htop2,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_Icc_succ_top htop1, ih]
      have hpair : (1 : ℂ) * (-1 : ℂ) ^ (2 * m + 1 + 1 + 1) +
          (1 : ℂ) * (-1 : ℂ) ^ (2 * m + 1 + 1 + 1 + 1) = 0 := by
        calc
          (1 : ℂ) * (-1 : ℂ) ^ (2 * m + 3) + (1 : ℂ) * (-1 : ℂ) ^ (2 * m + 4)
            = (-1 : ℂ) ^ (2 * m) * ((-1 : ℂ) ^ 3 + (-1 : ℂ) ^ 4) := by ring
          _ = 0 := by norm_num
      rw [add_assoc, hpair, add_zero]
  refine ⟨hf, hg, hweight, hmain, ?_, ?_⟩
  · intro hequiv
    have hrhs0 : (fun N : ℕ ↦ (N : ℂ) * ∑' r : ℕ, (Pi.single 1 (1 : ℂ) : ℕ → ℂ) r *
        (Pi.single 2 (1 : ℂ) : ℕ → ℂ) r * Complex.cohenRamanujanSum 1 r (1 : ℤ)) = 0 := by
      ext N; rw [hmain, mul_zero]; rfl
    rw [hrhs0, Asymptotics.isEquivalent_zero_iff_eventually_zero, Filter.EventuallyEq,
      Filter.eventually_atTop] at hequiv
    obtain ⟨M, hM⟩ := hequiv
    have hval := hM (2 * M + 1) (by omega)
    rw [Pi.zero_apply, hodd M] at hval
    exact one_ne_zero hval
  · intro htend
    have hfun0 : (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (1 : ℂ) * (-1 : ℂ) ^ (n + 1)) /
        ((N : ℂ) * ∑' r : ℕ, (Pi.single 1 (1 : ℂ) : ℕ → ℂ) r *
          (Pi.single 2 (1 : ℂ) : ℕ → ℂ) r * Complex.cohenRamanujanSum 1 r (1 : ℤ))) =
        fun _ : ℕ ↦ (0 : ℂ) := by
      ext N; rw [hmain, mul_zero, div_zero]
    rw [hfun0] at htend
    exact one_ne_zero (tendsto_nhds_unique htend tendsto_const_nhds)

end Papers.arxiv_2503_12027
