module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07474.ModFourCharL
public import Papers.arxiv_2506_07474.NegOneSqSupport

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Dirichlet Series $F(s)$, Euler Product for $F(s)^2$, and $G(s)$

This module develops the analytic and Euler-product structure of the Dirichlet series
$F(s) = \sum_{q=1}^\infty a_q q^{-s}$ ($a_q = \mathbf{1}_{s_q \neq 0}$) from Section 2 of
Sudhir Pujahari and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of scattering
geodesics on modular surface"* (`arXiv:2506.07474`):

* the real Euler-product constant $\alpha = \frac{3}{2\pi} \prod_{p \equiv 1 \pmod 4}
  (1 - p^{-2})^{-1/2}$ (`negOneSqDensityConst`) and its reformulation in terms of $G(1)$;
* the decomposition $F(s) = (1 + 2^{-s}) \sum_{q \in \mathcal{O}} q^{-s}$ for $\Re(s) > 1$
  (`negOneSqLSeries_eq_mul_primesOneModFourLSeries`) and the Euler product for
  $\sum_{q \in \mathcal{O}} q^{-s}$ (`primesOneModFourLSeries_hasProd`);
* the nonvanishing and analyticity of $G(s) = \prod_{p \equiv 1 \pmod 4} (1 - p^{-2s})^{-1}$ on
  $\Re(s) > 1/2$ (`oneModFourZetaTwoFactor_ne_zero`, `analyticOnNhd_oneModFourZetaTwoFactor`);
* the squared Euler-product identity $F(s)^2 = (1 + 2^{-s}) L(s, \chi) \zeta(s) G(s) / \zeta(2s)$
  on $\Re(s) > 1$ (`negOneSqLSeries_sq_eq`).

## Main declarations

- `Papers.arxiv_2506_07474.negOneSqDensityConst`,
  `Papers.arxiv_2506_07474.negOneSqDensityConst_eq`
- `Papers.arxiv_2506_07474.negOneSqLSeries`,
  `Papers.arxiv_2506_07474.primesOneModFourLSeries`,
  `Papers.arxiv_2506_07474.oneModFourZetaTwoFactor`
- `Papers.arxiv_2506_07474.negOneSqLSeries_eq_mul_primesOneModFourLSeries`,
  `Papers.arxiv_2506_07474.primesOneModFourLSeries_hasProd`,
  `Papers.arxiv_2506_07474.oneModFourZetaTwoFactor_ne_zero`,
  `Papers.arxiv_2506_07474.analyticOnNhd_oneModFourZetaTwoFactor`,
  `Papers.arxiv_2506_07474.negOneSqLSeries_sq_eq`,
  `Papers.arxiv_2506_07474.oneModFourZetaTwoFactor_one_eq`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Section 2 (lines 366–422):
- Constant $\alpha$ (lines 367, 421): `negOneSqDensityConst`, `negOneSqDensityConst_eq`.
- Decomposition of $F(s)$ (lines 373–384): `negOneSqLSeries`, `primesOneModFourLSeries`,
  `negOneSqLSeries_eq_mul_primesOneModFourLSeries`.
- Squared Euler product $(F(s))^2$ and auxiliary product $G(s)$ (lines 387–412):
  `oneModFourZetaTwoFactor`, `primesOneModFourLSeries_hasProd`, `oneModFourZetaTwoFactor_ne_zero`,
  `analyticOnNhd_oneModFourZetaTwoFactor`, `negOneSqLSeries_sq_eq`,
  `oneModFourZetaTwoFactor_one_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07474

open Filter
open scoped Topology

/-! ### Dirichlet Series $F(s)$, Euler Product for $F(s)^2$, and Auxiliary Factor $G(s)$ -/

/-- The real Euler-product constant $\alpha = \frac{3}{2\pi} \prod_{p \equiv 1 \pmod 4}
(1 - p^{-2})^{-1/2}$ from Proposition 2.2. -/
noncomputable def negOneSqDensityConst : ℝ :=
  (3 / (2 * Real.pi)) *
    ∏' p : Nat.Primes,
      if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) else 1

/-- Definitional unfolding of `negOneSqDensityConst`. -/
lemma negOneSqDensityConst_def :
    negOneSqDensityConst =
      (3 / (2 * Real.pi)) *
        ∏' p : Nat.Primes,
          if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) else 1 := by
  rfl

/-- The Dirichlet series $F(s) = \sum_{q=1}^\infty a_q q^{-s}$ associated with $a_q$. -/
noncomputable def negOneSqLSeries (s : ℂ) : ℂ :=
  LSeries (fun q ↦ (negOneSqIndicator q : ℂ)) s

/-- Definitional unfolding of `negOneSqLSeries`. -/
lemma negOneSqLSeries_def (s : ℂ) :
    negOneSqLSeries s = LSeries (fun q ↦ (negOneSqIndicator q : ℂ)) s := by
  rfl

/-- The Dirichlet series $\sum_{q \in \mathcal{O}} q^{-s}$. -/
noncomputable def primesOneModFourLSeries (s : ℂ) : ℂ :=
  LSeries (primesOneModFourSet.indicator (fun _ ↦ (1 : ℂ))) s

/-- Definitional unfolding of `primesOneModFourLSeries`. -/
lemma primesOneModFourLSeries_def (s : ℂ) :
    primesOneModFourLSeries s =
      LSeries (primesOneModFourSet.indicator (fun _ ↦ (1 : ℂ))) s := by
  rfl

/-- The auxiliary Euler product $G(s) = \prod_{p \equiv 1 \pmod 4} (1 - p^{-2s})^{-1}$. -/
noncomputable def oneModFourZetaTwoFactor (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1

/-- Definitional unfolding of `oneModFourZetaTwoFactor`. -/
lemma oneModFourZetaTwoFactor_def (s : ℂ) :
    oneModFourZetaTwoFactor s =
      ∏' p : Nat.Primes, if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1 := by
  rfl

private lemma norm_natCast_cpow_lt_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : (-s).re ≠ 0 := by simp; linarith
  rw [Complex.norm_natCast_cpow_of_re_ne_zero p hre, Complex.neg_re]
  have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  exact Real.rpow_lt_one_of_one_lt_of_neg h1p (by linarith)

private lemma summable_primesOneModFourHom {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖primesOneModFourSet.indicator (fun m : ℕ ↦ (m : ℂ) ^ (-s)) n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_cases hn : n ∈ primesOneModFourSet
  · simp [Set.indicator_of_mem hn]
  · simp [Set.indicator_of_notMem hn]

private noncomputable def primesOneModFourHom {s : ℂ} (_hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun := primesOneModFourSet.indicator (fun n : ℕ ↦ (n : ℂ) ^ (-s))
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m ∈ primesOneModFourSet <;> by_cases hn : n ∈ primesOneModFourSet
    · have hmn : m * n ∈ primesOneModFourSet := mul_mem_primesOneModFourSet_iff.mpr ⟨hm, hn⟩
      simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hn, Set.indicator_of_mem hmn]
      simpa only [← Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_mul] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)
    · have hmn : m * n ∉ primesOneModFourSet := fun h ↦
        hn (mul_mem_primesOneModFourSet_iff.mp h).2
      simp [hm, hn, hmn]
    · have hmn : m * n ∉ primesOneModFourSet := fun h ↦
        hm (mul_mem_primesOneModFourSet_iff.mp h).1
      simp [hm, hn, hmn]
    · have hmn : m * n ∉ primesOneModFourSet := fun h ↦
        hm (mul_mem_primesOneModFourSet_iff.mp h).1
      simp [hm, hn, hmn]

private lemma summable_negOneSq_term_split {s : ℂ} (hs : 1 < s.re) :
    Summable (primesOneModFourSet.indicator (fun q : ℕ ↦ (q : ℂ) ^ (-s))) ∧
    Summable ({q : ℕ | 2 ∣ q ∧ q / 2 ∈ primesOneModFourSet}.indicator
      (fun q : ℕ ↦ (q : ℂ) ^ (-s))) := by
  have h1 : Summable (primesOneModFourSet.indicator (fun q : ℕ ↦ (q : ℂ) ^ (-s))) :=
    (summable_primesOneModFourHom hs).of_norm
  have hnorm2 : Summable (fun q : ℕ ↦
      ‖{q : ℕ | 2 ∣ q ∧ q / 2 ∈ primesOneModFourSet}.indicator
        (fun m : ℕ ↦ (m : ℂ) ^ (-s)) q‖) := by
    refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
    simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    by_cases hq : q ∈ {q : ℕ | 2 ∣ q ∧ q / 2 ∈ primesOneModFourSet}
    · rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq
      · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq, norm_zero]
      exact norm_nonneg _
  exact ⟨h1, hnorm2.of_norm⟩

/-- Decomposition $F(s) = (1 + 2^{-s}) \sum_{q \in \mathcal{O}} q^{-s}$ for $\Re(s) > 1$. -/
theorem negOneSqLSeries_eq_mul_primesOneModFourLSeries {s : ℂ} (hs : 1 < s.re) :
    negOneSqLSeries s = (1 + (2 : ℂ) ^ (-s)) * primesOneModFourLSeries s := by
  obtain ⟨h1, h2⟩ := summable_negOneSq_term_split hs
  have hF_term : ∀ q : ℕ, LSeries.term (fun n ↦ (negOneSqIndicator n : ℂ)) s q =
      primesOneModFourSet.indicator (fun m : ℕ ↦ (m : ℂ) ^ (-s)) q +
      {m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet}.indicator
        (fun m : ℕ ↦ (m : ℂ) ^ (-s)) q := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hq0, negOneSqIndicator_def]
      by_cases hA : q ∈ primesOneModFourSet
      · have hne : negOneSqCount q ≠ 0 := (prop_sqdes q).mpr (Or.inl hA)
        have hnot2 : ¬ (2 ∣ q) := two_not_dvd_of_mem_primesOneModFourSet hA
        have hB : q ∉ {m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet} := fun h ↦ hnot2 h.1
        rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hB]
        simp [hne, Complex.cpow_neg, div_eq_mul_inv]
      · by_cases hB : 2 ∣ q ∧ q / 2 ∈ primesOneModFourSet
        · have hne : negOneSqCount q ≠ 0 := (prop_sqdes q).mpr (Or.inr hB)
          have hB' : q ∈ {m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet} := hB
          rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB']
          simp [hne, Complex.cpow_neg, div_eq_mul_inv]
        · have heq : negOneSqCount q = 0 := by
            by_contra hne
            rcases (prop_sqdes q).mp hne with h | h
            · exact hA h
            · exact hB h
          have hB' : q ∉ {m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet} := hB
          rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB']
          simp [heq]
  have hO_eq : primesOneModFourLSeries s =
      ∑' q : ℕ, primesOneModFourSet.indicator (fun m : ℕ ↦ (m : ℂ) ^ (-s)) q := by
    rw [primesOneModFourLSeries_def, LSeries]
    refine tsum_congr fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hq0]
      by_cases hq : q ∈ primesOneModFourSet
      · simp only [Set.indicator_of_mem hq, Complex.cpow_neg, div_eq_mul_inv, one_mul]
      · simp only [Set.indicator_of_notMem hq, zero_div]
  have heven_eq :
      (∑' q : ℕ,
        {m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet}.indicator
          (fun m : ℕ ↦ (m : ℂ) ^ (-s)) q) =
        (2 : ℂ) ^ (-s) * primesOneModFourLSeries s := by
    rw [hO_eq, ← tsum_mul_left]
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
      dsimp only at hab
      omega
    have hsup : Function.support
        ({m : ℕ | 2 ∣ m ∧ m / 2 ∈ primesOneModFourSet}.indicator
          (fun m : ℕ ↦ (m : ℂ) ^ (-s))) ⊆
        Set.range (fun m : ℕ ↦ 2 * m) := by
      intro q hq
      rw [Function.mem_support, Set.indicator_apply_ne_zero] at hq
      rcases hq.1 with ⟨⟨m, rfl⟩, _⟩
      exact ⟨m, rfl⟩
    rw [← hinj.tsum_eq hsup]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m ∈ primesOneModFourSet
    · have hm2 : 2 * m ∈ {k : ℕ | 2 ∣ k ∧ k / 2 ∈ primesOneModFourSet} :=
        ⟨dvd_mul_right 2 m, by simpa using hm⟩
      rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      simpa only [Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_mul] using
        Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2) m.cast_nonneg (-s)
    · have hm2 : 2 * m ∉ {k : ℕ | 2 ∣ k ∧ k / 2 ∈ primesOneModFourSet} := by
        intro h
        exact hm (by simpa using h.2)
      rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm, mul_zero]
  rw [negOneSqLSeries_def, LSeries, tsum_congr hF_term, h1.tsum_add h2, ← hO_eq, heven_eq]
  ring

/-- Euler product factorization of $\sum_{q \in \mathcal{O}} q^{-s}$ for $\Re(s) > 1$. -/
theorem primesOneModFourLSeries_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-s))⁻¹ else 1)
      (primesOneModFourLSeries s) := by
  have hs_ne : s ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    linarith
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := primesOneModFourHom hs_ne) (summable_primesOneModFourHom hs)
  have hsum_eq : (∑' n : ℕ, primesOneModFourHom hs_ne n) = primesOneModFourLSeries s := by
    rw [primesOneModFourLSeries_def, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn0]
      dsimp only [primesOneModFourHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      by_cases hn : n ∈ primesOneModFourSet
      · simp only [Set.indicator_of_mem hn, Complex.cpow_neg, div_eq_mul_inv, one_mul]
      · simp only [Set.indicator_of_notMem hn, zero_div]
  rw [hsum_eq] at hp
  refine hp.congr_fun fun p ↦ ?_
  dsimp only [primesOneModFourHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_cases hp4 : (p : ℕ) % 4 = 1
  · have hmem : (p : ℕ) ∈ primesOneModFourSet :=
      (prime_mem_primesOneModFourSet_iff p.prop).mpr hp4
    rw [Set.indicator_of_mem hmem]
    simp [hp4]
  · have hnot : (p : ℕ) ∉ primesOneModFourSet :=
      fun h ↦ hp4 ((prime_mem_primesOneModFourSet_iff p.prop).mp h)
    rw [Set.indicator_of_notMem hnot]
    simp [hp4]

private lemma oneModFourZetaTwoFactor_summable_log_norm {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun p : Nat.Primes ↦
      ‖if (p : ℕ) % 4 = 1 then Complex.log (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 0‖) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hsum : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-2 * s.re)) := by
    refine Nat.Primes.summable_rpow.mpr ?_
    linarith
  refine (hsum.mul_left (3 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
  split_ifs with hp4
  · have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
    have h2s0 : 0 < (2 * s).re := by linarith
    have hz : ‖(p : ℂ) ^ (-2 * s)‖ = ((p : ℕ) : ℝ) ^ (-2 * s.re) := by
      have hre : (-2 * s).re ≠ 0 := by simp; linarith
      simpa [Complex.neg_re] using Complex.norm_natCast_cpow_of_re_ne_zero (p : ℕ) hre
    have hlt1 : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
      simpa [neg_mul] using norm_natCast_cpow_lt_one hp2 h2s0
    have hnorm_half : ‖-(p : ℂ) ^ (-2 * s)‖ ≤ 1 / 2 := by
      rw [norm_neg, hz]
      have h2le : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
      have hpow1 : ((p : ℕ) : ℝ) ^ (-2 * s.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hpow2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        exact inv_anti₀ zero_lt_two h2le
      norm_num at hpow2
      linarith
    have hneg_lt : ‖-(p : ℂ) ^ (-2 * s)‖ < 1 := by
      simpa [norm_neg] using hlt1
    have hmem : 1 - (p : ℂ) ^ (-2 * s) ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hneg_lt
    have hlog_inv : Complex.log (1 - (p : ℂ) ^ (-2 * s))⁻¹ =
        -Complex.log (1 + (-(p : ℂ) ^ (-2 * s))) := by
      rw [← sub_eq_add_neg, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)]
    rw [hlog_inv, norm_neg]
    have hbound := Complex.norm_log_one_add_half_le_self hnorm_half
    rw [norm_neg, hz] at hbound
    exact hbound
  · simp only [norm_zero]
    positivity

private lemma oneModFourZetaTwoFactor_hasProd {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1)
      (oneModFourZetaTwoFactor s) := by
  have hlog : Summable (fun p : Nat.Primes ↦
      Complex.log (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1)) := by
    refine (oneModFourZetaTwoFactor_summable_log_norm hs).of_norm.congr fun p ↦ ?_
    split_ifs <;> simp [Complex.log_one]
  have hmul : Multipliable (fun p : Nat.Primes ↦
      if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1) :=
    Complex.multipliable_of_summable_log hlog
  rw [oneModFourZetaTwoFactor_def]
  exact hmul.hasProd

/-- For $\Re(s) > 1/2$, $G(s) \neq 0$. -/
theorem oneModFourZetaTwoFactor_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    oneModFourZetaTwoFactor s ≠ 0 := by
  have hlog : Summable (fun p : Nat.Primes ↦
      Complex.log (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1)) := by
    refine (oneModFourZetaTwoFactor_summable_log_norm hs).of_norm.congr fun p ↦ ?_
    split_ifs <;> simp [Complex.log_one]
  have hne : ∀ p : Nat.Primes,
      (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1) ≠ 0 := by
    intro p
    split_ifs
    · apply inv_ne_zero
      intro h0
      have heq : (p : ℂ) ^ (-2 * s) = 1 := (sub_eq_zero.mp h0).symm
      have hlt : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
        simpa [neg_mul] using
          norm_natCast_cpow_lt_one p.prop.two_le (by simp; linarith : 0 < (2 * s).re)
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    · exact one_ne_zero
  rw [oneModFourZetaTwoFactor_def, ← Complex.cexp_tsum_eq_tprod hne hlog]
  exact Complex.exp_ne_zero _

/-- Analyticity of $G(s)$ on the half-plane $\Re(s) > 1/2$. -/
theorem analyticOnNhd_oneModFourZetaTwoFactor :
    AnalyticOnNhd ℂ oneModFourZetaTwoFactor {s : ℂ | 1 / 2 < s.re} := by
  rw [Complex.analyticOnNhd_iff_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_re)]
  intro s₀ hs₀
  have hσ₀ : 1 / 2 < s₀.re := hs₀
  let σ : ℝ := (1 / 2 + s₀.re) / 2
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < s₀.re := by dsimp [σ]; linarith
  let U : Set ℂ := {w : ℂ | σ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := hσ_lt
  let F : Nat.Primes → ℂ → ℂ := fun p w ↦
    if (p : ℕ) % 4 = 1 then -Complex.log (1 - (p : ℂ) ^ (-2 * w)) else 0
  let u : Nat.Primes → ℝ := fun p ↦
    if (p : ℕ) % 4 = 1 then (3 / 2 : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) else 0
  have hu_sum : Summable u := by
    have hsum : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-2 * σ)) :=
      Nat.Primes.summable_rpow.mpr (by linarith)
    refine (hsum.mul_left (3 / 2)).of_nonneg_of_le
      (fun p ↦ by dsimp [u]; split_ifs <;> positivity)
      (fun p ↦ by dsimp [u]; split_ifs <;> [exact le_rfl; positivity])
  have hF_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (F p) U := by
    intro p w hw
    dsimp [U] at hw
    dsimp [F]
    split_ifs
    · refine DifferentiableAt.differentiableWithinAt ?_
      have hw_pos : 0 < (2 * w).re := by simp; linarith
      have hlt : ‖(p : ℂ) ^ (-2 * w)‖ < 1 := by
        simpa [neg_mul] using norm_natCast_cpow_lt_one p.prop.two_le hw_pos
      have hneg_lt : ‖-(p : ℂ) ^ (-2 * w)‖ < 1 := by
        simpa [norm_neg] using hlt
      have hmem : 1 - (p : ℂ) ^ (-2 * w) ∈ Complex.slitPlane := by
        simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hneg_lt
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-2 * z)) w :=
        (differentiableAt_const _).sub
          ((differentiableAt_id.const_mul (-2 : ℂ)).const_cpow (Or.inl hp0))
      exact (hsub.clog hmem).neg
    · exact differentiableWithinAt_const _
  have hF_le : ∀ (p : Nat.Primes) (w : ℂ), w ∈ U → ‖F p w‖ ≤ u p := by
    intro p w hw
    dsimp [U] at hw
    dsimp [F, u]
    split_ifs
    · have hw_pos : 0 < (2 * w).re := by simp; linarith
      have hre : (-2 * w).re ≠ 0 := by simp; linarith
      have hnorm : ‖(p : ℂ) ^ (-2 * w)‖ = ((p : ℕ) : ℝ) ^ (-2 * w.re) := by
        simpa [Complex.neg_re] using Complex.norm_natCast_cpow_of_re_ne_zero (p : ℕ) hre
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have h1_le : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
      have hle_half : ‖-(p : ℂ) ^ (-2 * w)‖ ≤ 1 / 2 := by
        rw [norm_neg, hnorm]
        have h1 : ((p : ℕ) : ℝ) ^ (-2 * w.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
        have h2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, Real.rpow_neg_one]
          exact inv_anti₀ zero_lt_two hp2
        norm_num at h2
        linarith
      have hbound := Complex.norm_log_one_add_half_le_self hle_half
      rw [← sub_eq_add_neg, norm_neg, hnorm] at hbound
      rw [norm_neg]
      have hexp : ((p : ℕ) : ℝ) ^ (-2 * w.re) ≤ ((p : ℕ) : ℝ) ^ (-2 * σ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
      linarith
    · simp
  have hsum_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' p : Nat.Primes, F p w) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff hU_open hF_le
  have hexp_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp (∑' p : Nat.Primes, F p w)) s₀ :=
    (hsum_diff s₀ hs₀U).differentiableAt (hU_open.mem_nhds hs₀U) |>.cexp
  have hcongr : (fun w : ℂ ↦ Complex.exp (∑' p : Nat.Primes, F p w)) =ᶠ[𝓝 s₀]
      oneModFourZetaTwoFactor := by
    filter_upwards [hU_open.mem_nhds hs₀U] with w hw
    dsimp [U] at hw
    have hw_half : 1 / 2 < w.re := by linarith
    have hw_pos : 0 < (2 * w).re := by simp; linarith [hw_half]
    have hF_eq : ∀ p : Nat.Primes,
        F p w =
          Complex.log (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * w))⁻¹ else 1) := by
      intro p
      dsimp [F]
      split_ifs
      · have hlt : ‖(p : ℂ) ^ (-2 * w)‖ < 1 := by
          simpa [neg_mul] using norm_natCast_cpow_lt_one p.prop.two_le hw_pos
        have hneg_lt : ‖-(p : ℂ) ^ (-2 * w)‖ < 1 := by
          simpa [norm_neg] using hlt
        have hmem : 1 - (p : ℂ) ^ (-2 * w) ∈ Complex.slitPlane := by
          simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hneg_lt
        rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)]
      · simp [Complex.log_one]
    have hlog_sum : Summable (fun p : Nat.Primes ↦
        Complex.log (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * w))⁻¹ else 1)) := by
      refine (oneModFourZetaTwoFactor_summable_log_norm hw_half).of_norm.congr fun p ↦ ?_
      split_ifs <;> simp [Complex.log_one]
    have hne : ∀ p : Nat.Primes,
        (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * w))⁻¹ else 1) ≠ 0 := by
      intro p
      split_ifs
      · apply inv_ne_zero
        intro h0
        have heq : (p : ℂ) ^ (-2 * w) = 1 := (sub_eq_zero.mp h0).symm
        have hlt : ‖(p : ℂ) ^ (-2 * w)‖ < 1 := by
          simpa [neg_mul] using norm_natCast_cpow_lt_one p.prop.two_le hw_pos
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      · exact one_ne_zero
    simp_rw [hF_eq]
    rw [Complex.cexp_tsum_eq_tprod hne hlog_sum, oneModFourZetaTwoFactor_def]
  exact (hexp_diff.congr_of_eventuallyEq hcongr.symm).differentiableWithinAt

private lemma eulerFactor_sq_identity {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (if p % 4 = 1 then ((1 - (p : ℂ) ^ (-s))⁻¹) ^ 2 else 1) =
      (if p = 2 then (1 + (2 : ℂ) ^ (-s))⁻¹ else 1) *
        (1 - modFourChar p * (p : ℂ) ^ (-s))⁻¹ *
        (1 - (p : ℂ) ^ (-s))⁻¹ *
        (if p % 4 = 1 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1) *
        (1 - (p : ℂ) ^ (-2 * s)) := by
  have hs0 : 0 < s.re := by linarith
  have h2s0 : 0 < (2 * s).re := by simp; linarith
  have h1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have hlt := norm_natCast_cpow_lt_one hp.two_le hs0
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h2 : 1 + (p : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have hlt := norm_natCast_cpow_lt_one hp.two_le hs0
    have heq : (p : ℂ) ^ (-s) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h0)
    rw [heq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h3 : 1 - (p : ℂ) ^ (-2 * s) ≠ 0 := by
    intro h0
    have hlt : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
      simpa [neg_mul] using norm_natCast_cpow_lt_one hp.two_le h2s0
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hp_sq : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-2 * s) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    ring
  rw [← hp_sq] at h3 ⊢
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [modFourChar_natCast 2]
    norm_num at h1 h2 h3 ⊢
    field_simp [h1, h2, h3]
    ring
  · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h41 | h43
    · have hp2 : p ≠ 2 := by omega
      rw [modFourChar_natCast p]
      simp [hp2, hodd, h41]
      field_simp [h1, h3]
    · have hp2 : p ≠ 2 := by omega
      rw [modFourChar_natCast p]
      simp [hp2, hodd, h43]
      field_simp [h1, h2, h3]
      ring

/-- Euler-product identity on $\Re(s) > 1$:
$F(s)^2 = (1 + 2^{-s}) L(s, \chi) \zeta(s) G(s) / \zeta(2s)$. -/
theorem negOneSqLSeries_sq_eq {s : ℂ} (hs : 1 < s.re) :
    negOneSqLSeries s ^ 2 =
      (1 + (2 : ℂ) ^ (-s)) * DirichletCharacter.LFunction modFourChar s *
        riemannZeta s * oneModFourZetaTwoFactor s / riemannZeta (2 * s) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hhalf : 1 / 2 < s.re := by linarith
  have hpO := primesOneModFourLSeries_hasProd hs
  have hpO_sq : HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then ((1 - (p : ℂ) ^ (-s))⁻¹) ^ 2 else 1)
      (primesOneModFourLSeries s ^ 2) := by
    refine (hpO.pow 2).congr_fun fun p ↦ ?_
    split_ifs <;> simp
  have hp2_one : HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) = 2 then (1 + (2 : ℂ) ^ (-s))⁻¹ else 1)
      ((1 + (2 : ℂ) ^ (-s))⁻¹) := by
    refine hasProd_single (⟨2, Nat.prime_two⟩ : Nat.Primes) (fun p hp ↦ ?_)
    have hne : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
    simp [hne]
  have hpχ : HasProd (fun p : Nat.Primes ↦
        (1 - modFourChar (p : ℕ) * (p : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction modFourChar s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries modFourChar hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd modFourChar hs
  have hpζ : HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs
  have hpG := oneModFourZetaTwoFactor_hasProd hhalf
  have hpζ2_inv : HasProd (fun p : Nat.Primes ↦ 1 - (p : ℂ) ^ (-2 * s))
      ((riemannZeta (2 * s))⁻¹) := by
    have hne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s
    have hprod := (riemannZeta_eulerProduct_hasProd h2s).inv₀ hne
    refine hprod.congr_fun fun p ↦ ?_
    simp [inv_inv, neg_mul]
  have hprod_rhs := (((hp2_one.mul hpχ).mul hpζ).mul hpG).mul hpζ2_inv
  have hprod_eq : HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then ((1 - (p : ℂ) ^ (-s))⁻¹) ^ 2 else 1)
      ((1 + (2 : ℂ) ^ (-s))⁻¹ * DirichletCharacter.LFunction modFourChar s *
        riemannZeta s * oneModFourZetaTwoFactor s * (riemannZeta (2 * s))⁻¹) :=
    hprod_rhs.congr_fun fun p ↦ eulerFactor_sq_identity p.prop hs
  have hO_sq_eq := hpO_sq.unique hprod_eq
  rw [negOneSqLSeries_eq_mul_primesOneModFourLSeries hs, mul_pow, hO_sq_eq]
  have h12 : 1 + (2 : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have hlt := norm_natCast_cpow_lt_one (p := 2) (by omega) (by linarith : 0 < s.re)
    simp only [Nat.cast_ofNat] at hlt
    have heq : (2 : ℂ) ^ (-s) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h0)
    rw [heq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  field_simp [h12]

private lemma oneModFour_realFactor_pos (p : Nat.Primes) :
    0 < (if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1) := by
  split_ifs
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hsq : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 2 := by nlinarith
    have hsub : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    exact inv_pos.mpr hsub
  · exact one_pos

private lemma oneModFour_realFactor_coe (p : Nat.Primes) :
    ((if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 : ℝ) : ℂ) =
      if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * (1 : ℂ)))⁻¹ else 1 := by
  split_ifs
  · have hcpow : ((p : ℕ) : ℂ) ^ (-2 * (1 : ℂ)) = ((1 / ((p : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [mul_one, Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast, one_div]
      push_cast
      rfl
    rw [hcpow]
    push_cast
    rfl
  · simp

private lemma oneModFour_realFactor_hasProd :
    HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1)
      (∏' p : Nat.Primes,
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1) := by
  let g : Nat.Primes → ℝ := fun p ↦
    if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1
  have hg_pos : ∀ p : Nat.Primes, 0 < g p := oneModFour_realFactor_pos
  have hnorm_sum := oneModFourZetaTwoFactor_summable_log_norm (s := 1) (by norm_num)
  have hlog_norm : Summable (fun p : Nat.Primes ↦ ‖Real.log (g p)‖) := by
    refine hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    have hcoe := oneModFour_realFactor_coe p
    have hlog_eq : ((Real.log (g p) : ℝ) : ℂ) =
        Complex.log (if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * (1 : ℂ)))⁻¹ else 1) := by
      rw [Complex.ofReal_log (hg_pos p).le, hcoe]
    rw [← Complex.norm_real, hlog_eq]
    split_ifs <;> simp [Complex.log_one]
  exact (Real.multipliable_of_summable_log hg_pos hlog_norm.of_norm).hasProd

/-- Real-product representation of $G(1) = \prod_{p \equiv 1 \pmod 4} (1 - p^{-2})^{-1}$. -/
theorem oneModFourZetaTwoFactor_one_eq :
    oneModFourZetaTwoFactor 1 =
      ((∏' p : Nat.Primes,
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 : ℝ) : ℂ) := by
  have hreal := oneModFour_realFactor_hasProd
  have hcomplex := hreal.map Complex.ofRealHom Complex.continuous_ofReal
  have hcomplex' : HasProd (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 1 then (1 - (p : ℂ) ^ (-2 * (1 : ℂ)))⁻¹ else 1)
      ((∏' p : Nat.Primes,
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 : ℝ) : ℂ) :=
    hcomplex.congr_fun fun p ↦ (oneModFour_realFactor_coe p).symm
  exact (oneModFourZetaTwoFactor_hasProd (s := 1) (by norm_num)).unique hcomplex'

/-- Lower bound $1 \le \prod_{p \equiv 1 \pmod 4} (1 - p^{-2})^{-1}$. -/
lemma one_le_tprod_oneModFourZetaTwo :
    1 ≤ ∏' p : Nat.Primes,
      if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 := by
  have hreal := oneModFour_realFactor_hasProd
  have hge1 : ∀ s : Finset Nat.Primes,
      1 ≤ ∏ p ∈ s, if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 := by
    intro s
    refine Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p _ ↦ ?_
    split_ifs
    · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hsq : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 2 := by nlinarith
      have hsub_pos : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      have hsub_le : 1 - 1 / ((p : ℕ) : ℝ) ^ 2 ≤ 1 := sub_le_self _ (by positivity)
      exact one_le_inv_iff₀.mpr ⟨hsub_pos, hsub_le⟩
    · exact le_rfl
  exact ge_of_tendsto hreal (Filter.Eventually.of_forall hge1)

/-- Expression of $\alpha$ in terms of the real Euler product at $s = 1$. -/
theorem negOneSqDensityConst_eq :
    negOneSqDensityConst =
      Real.sqrt ((9 / (4 * Real.pi)) *
        ∏' p : Nat.Primes,
          if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1) /
        Real.sqrt Real.pi := by
  let g : Nat.Primes → ℝ := fun p ↦
    if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1
  have hreal : HasProd g (∏' p : Nat.Primes, g p) := oneModFour_realFactor_hasProd
  have htend_sqrt :
      HasProd (fun p : Nat.Primes ↦ Real.sqrt (g p))
        (Real.sqrt (∏' p : Nat.Primes, g p)) := by
    have hcont := (Real.continuous_sqrt.tendsto (∏' p : Nat.Primes, g p)).comp hreal
    refine hcont.congr fun s ↦ ?_
    dsimp [Function.comp_def]
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.sqrt_mul (oneModFour_realFactor_pos p).le, ih]
  have hhasprod_sqrt :
      HasProd (fun p : Nat.Primes ↦
          if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) else 1)
        (Real.sqrt (∏' p : Nat.Primes, g p)) := by
    refine htend_sqrt.congr_fun fun p ↦ ?_
    dsimp [g]
    split_ifs
    · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hsq : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 2 := by nlinarith
      have hsub_pos : 0 < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hsub_pos.le, ← Real.rpow_neg hsub_pos.le]
    · simp
  have htprod_sqrt :
      (∏' p : Nat.Primes,
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) else 1) =
        Real.sqrt (∏' p : Nat.Primes, g p) :=
    hhasprod_sqrt.tprod_eq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hP_nonneg : 0 ≤ ∏' p : Nat.Primes, g p :=
    le_trans zero_le_one one_le_tprod_oneModFourZetaTwo
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [negOneSqDensityConst_def, htprod_sqrt]
  dsimp [g]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show 4 * Real.pi = 2 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  field_simp [hsqrt_pi]
  rw [Real.sq_sqrt hpi.le]
  ring

end Papers.arxiv_2506_07474
