module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanBiholomorphism
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2505_20489.HartogsTriangle
public import Papers.arxiv_2505_20489.NumeratorPolynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2505_20489.EffectiveKernel
import Papers.arxiv_2505_20489.HartogsPolarNorm
import Papers.arxiv_2505_20489.ZerosCaseOne
import Papers.arxiv_2505_20489.ZerosCaseTwo

/-!
# Lu Qi-Keng Zeros of the Bergman Kernel on Rational Hartogs Triangles

This module combines the diagonal zero-set reduction for the effective Bergman kernel of
$\mathbb{H}_{m/n}$ with the unit-circle nonvanishing analyses for $m - n = 1$ and $m - n = 2$ to
establish the Lu Qi-Keng zero-existence theorems, progress on `(Q1)`, the negative resolution of
`(Q2)`, the unit-circle nonvanishing conjecture, and the counterexample and sharp repair
for rational exponents $\gamma = m / n < 1$ from Luke D. Edholm and Vikram T. Mathew,
*Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains*
(`main.tex`, `arXiv:2505.20489`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20489.exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero`,
  `exists_bergmanKernel_hartogsTriangle_caseTwo_eq_zero`: interior Bergman kernel zeros on
  $\mathbb{H}_{(\ell+1)/\ell}$ and $\mathbb{H}_{(2\ell+1)/(2\ell-1)}$ for every $\ell \ge 1$.
* `half_zeros_inside_and_bergmanKernel_zeros_of_sub_eq_one_or_two`: unified theorem showing that
  when $\gcd(m, n) = 1$, $0 < n < m$, and $m - n \in \{1, 2\}$, exactly $m - n$ roots of $Q_{m,n}$
  (half of its $2(m - n)$ roots) lie in the punctured unit disc $\mathbb{D}^*$ (and in the full
  unit disc $\mathbb{D}$), yielding interior Bergman kernel zeros on $\mathbb{H}_{m/n}$.
* `exists_bergmanKernel_hartogsTriangle_eq_zero_of_two_le`: interior Bergman kernel zeros on
  $\mathbb{H}_\gamma$ for all real $\gamma \ge 2$.
* `exists_rat_bergmanKernel_zeros_in_Ioo_one_add`,
  `infinite_rat_Ioo_one_two_bergmanKernel_zeros`, `tendsto_caseOne_rat_one`,
  `caseOne_rat_mem_Ioc_and_exists_bergmanKernel_eq_zero`, `tendsto_caseTwo_rat_one`,
  `not_exists_eps_nonvanishing_Ioo_one_add`: infinitely many rational exponents in $(1, 2)$ with
  Bergman kernel zeros, accumulation at $1$ from above, and negative answer to `(Q2)`.
* `NonvanishingUnitCircleConjecture`, `nonvanishingUnitCircleConjecture_def`,
  `card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture`: the conjecture that $Q_{m,n}$
  is nonvanishing on $\{|s| = 1\}$ for all coprime $0 < n < m$, and its conditional consequence
  giving $m - n$ roots in $\mathbb{D}^*$ and Bergman kernel zeros on $\mathbb{H}_{m/n}$.
* `exists_bergmanKernel_eq_zero_of_isBiholomorphicOn`,
  `exists_bergmanKernel_hartogsTriangle_iff_reduce`: biholomorphic zero-preservation helper and
  reduction of the Lu Qi-Keng problem on $\mathbb{H}_\gamma$ ($\gamma > 0$) to
  $\mathbb{H}_{\mathrm{reduce}(\gamma)}$ with reduced exponent $\ge 1$.
* `conjecture_implication_counterexample_one_half`,
  `nonempty_hartogsTriangle_one_half`,
  `exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture`: counterexample at
  $\gamma = 1/2$ to the unrestricted positive-rational claim in `main.tex:1337` and the sharp
  conditional characterization $K_{m/n}$ has zeros $\iff m \ge 2$ for coprime $m, n \ge 1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* Prior status `(a)`, `(b)`, biholomorphic reduction, `(Q1)`, and `(Q2)` (`main.tex:236-259, 364`):
  `exists_bergmanKernel_hartogsTriangle_eq_zero_of_two_le`,
  `exists_bergmanKernel_eq_zero_of_isBiholomorphicOn`,
  `exists_bergmanKernel_hartogsTriangle_iff_reduce`,
  `exists_rat_bergmanKernel_zeros_in_Ioo_one_add`,
  `infinite_rat_Ioo_one_two_bergmanKernel_zeros`, `tendsto_caseOne_rat_one`,
  `caseOne_rat_mem_Ioc_and_exists_bergmanKernel_eq_zero`, `tendsto_caseTwo_rat_one`,
  `not_exists_eps_nonvanishing_Ioo_one_add`.
* `\label{T:half-zeros-inside-intro}` (`main.tex:357-361`):
  `half_zeros_inside_and_bergmanKernel_zeros_of_sub_eq_one_or_two`.
* `\label{C:LQK-k=1}` (`main.tex:1166-1178`):
  `exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero`.
* `\label{C:LQK-k=2}` (`main.tex:1305-1310`):
  `exists_bergmanKernel_hartogsTriangle_caseTwo_eq_zero`.
* `\label{Conj:non-vanishing}` and discussion (`main.tex:1328-1337`):
  `NonvanishingUnitCircleConjecture`, `nonvanishingUnitCircleConjecture_def`,
  `card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture`,
  `conjecture_implication_counterexample_one_half`, `nonempty_hartogsTriangle_one_half`,
  `exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Polynomial Real

namespace Papers.arxiv_2505_20489

/-! ### 1. Private Root-Counting and Zero-Existence Helper -/

private lemma card_roots_and_bergmanKernel_zeros_of_no_unitCircle_roots {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n)
    (hno : ∀ s : ℂ, ‖s‖ = 1 → ¬(Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).IsRoot s) :
    ((Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).roots.filter
        fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1).card = m - n ∧
      ((Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).roots.filter
        fun z : ℂ ↦ ‖z‖ < 1).card = m - n ∧
      ∃ z ∈ hartogsTriangle ((m : ℝ) / n), ∃ w ∈ hartogsTriangle ((m : ℝ) / n),
        Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w = 0 := by
  set pC : ℂ[X] := Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)
  have hp0 : pC ≠ 0 := Polynomial.map_ne_zero (diagPolyQ_ne_zero hn hmn hcop)
  have hcirc : (pC.roots.filter fun z : ℂ ↦ ‖z‖ = 1).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hnorm
    exact hno z hnorm ((Polynomial.mem_roots hp0).mp hz)
  have hlt_card : (pC.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card = m - n := by
    have hpart := diagPolyQ_natDegree_partition hn hmn hcop
    change 2 * (m - n) = 2 * (pC.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card +
      (pC.roots.filter fun z : ℂ ↦ ‖z‖ = 1).card at hpart
    rw [hcirc, add_zero] at hpart
    omega
  have hzero_not_root : ¬pC.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [pC]
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_eq_zero]
    exact (coeff_diagPolyQ_zero_pos hn hmn hcop).ne'
  have hfilter_eq :
      (pC.roots.filter fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1) =
        (pC.roots.filter fun z : ℂ ↦ ‖z‖ < 1) := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := by
      intro h0
      subst h0
      exact hzero_not_root ((Polynomial.mem_roots hp0).mp hz)
    simp [norm_pos_iff.mpr hz_ne]
  have hpunct_card : (pC.roots.filter fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1).card = m - n := by
    rw [hfilter_eq, hlt_card]
  have hpos : 0 < (pC.roots.filter fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1).card := by
    rw [hpunct_card]
    omega
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [Multiset.mem_filter] at hs
  have hroot : pC.IsRoot s := (Polynomial.mem_roots hp0).mp hs.1
  have hzero := exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root hn hmn hcop
    hs.2.1 hs.2.2 hroot
  exact ⟨hpunct_card, hlt_card, hzero⟩

/-! ### 2. Bergman Kernel Zeros for $m - n = 1$ and $m - n = 2$ -/

section CaseOneAndTwo

/-- For every positive integer $\ell$, the Bergman kernel of $\mathbb{H}_{(\ell+1)/\ell}$ has
zeros inside $\mathbb{H}_{(\ell+1)/\ell} \times \mathbb{H}_{(\ell+1)/\ell}$. -/
theorem exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ z ∈ hartogsTriangle (((ℓ + 1 : ℕ) : ℝ) / ℓ),
      ∃ w ∈ hartogsTriangle (((ℓ + 1 : ℕ) : ℝ) / ℓ),
        Complex.bergmanKernel volume (hartogsTriangle (((ℓ + 1 : ℕ) : ℝ) / ℓ)) z w = 0 := by
  have hs := rootCaseOne_mem_puncturedBall hℓ
  have hs_lt : ‖((rootCaseOne ℓ : ℝ) : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hs.1
  have hs_pos : 0 < ‖((rootCaseOne ℓ : ℝ) : ℂ)‖ := norm_pos_iff.mpr (by simpa using hs.2)
  exact exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root hℓ (Nat.lt_succ_self ℓ)
    (by simp) hs_pos hs_lt (diagPolyQ_caseOne_isRoot_rootCaseOne hℓ)

/-- For every positive integer $\ell$, the Bergman kernel of $\mathbb{H}_{(2\ell+1)/(2\ell-1)}$
has zeros inside $\mathbb{H}_{(2\ell+1)/(2\ell-1)} \times \mathbb{H}_{(2\ell+1)/(2\ell-1)}$. -/
theorem exists_bergmanKernel_hartogsTriangle_caseTwo_eq_zero {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ z ∈ hartogsTriangle (((2 * ℓ + 1 : ℕ) : ℝ) / (2 * ℓ - 1 : ℕ)),
      ∃ w ∈ hartogsTriangle (((2 * ℓ + 1 : ℕ) : ℝ) / (2 * ℓ - 1 : ℕ)),
        Complex.bergmanKernel volume
          (hartogsTriangle (((2 * ℓ + 1 : ℕ) : ℝ) / (2 * ℓ - 1 : ℕ))) z w = 0 := by
  obtain ⟨s, hs, hroot⟩ := diagPolyQ_caseTwo_exists_root_puncturedBall hℓ
  have hs_lt : ‖s‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hs.1
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr (by simpa using hs.2)
  exact exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root (m := 2 * ℓ + 1)
    (n := 2 * ℓ - 1) (by omega) (by omega) (coprime_two_mul_add_one_sub_one hℓ) hs_pos hs_lt hroot

/-- If $0 < n < m$ are coprime integers with $m - n \in \{1, 2\}$, then $Q_{m,n}$ has exactly
$m - n$ roots (half of its degree $2(m - n)$) inside the punctured unit disc $\mathbb{D}^*$ (and
inside the full unit disc $\mathbb{D}$), and consequently the Bergman kernel of
$\mathbb{H}_{m/n}$ vanishes at an interior pair $(z, w) \in \mathbb{H}_{m/n} \times
\mathbb{H}_{m/n}$. -/
theorem half_zeros_inside_and_bergmanKernel_zeros_of_sub_eq_one_or_two {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) (hsub : m - n = 1 ∨ m - n = 2) :
    ((Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).roots.filter
        fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1).card = m - n ∧
      ((Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).roots.filter
        fun z : ℂ ↦ ‖z‖ < 1).card = m - n ∧
      ∃ z ∈ hartogsTriangle ((m : ℝ) / n), ∃ w ∈ hartogsTriangle ((m : ℝ) / n),
        Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w = 0 := by
  refine card_roots_and_bergmanKernel_zeros_of_no_unitCircle_roots hn hmn hcop ?_
  rcases hsub with h1 | h2
  · have hm_eq : m = n + 1 := by omega
    subst hm_eq
    exact diagPolyQ_caseOne_no_unitCircle_roots hn
  · have hodd : n % 2 = 1 := by
      by_contra hne
      have heven : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have hm_even : 2 ∣ m := by
        obtain ⟨k, hk⟩ := heven
        exact ⟨k + 1, by omega⟩
      have hgcd : 2 ∣ Nat.gcd m n := Nat.dvd_gcd hm_even heven
      rw [hcop.gcd_eq_one] at hgcd
      omega
    let ℓ : ℕ := (n + 1) / 2
    have hℓ : 0 < ℓ := by omega
    have hn_eq : n = 2 * ℓ - 1 := by omega
    have hm_eq : m = 2 * ℓ + 1 := by omega
    rw [hm_eq, hn_eq]
    exact diagPolyQ_caseTwo_no_unitCircle_roots hℓ

end CaseOneAndTwo

/-! ### 3. Range $\gamma \ge 2$, Infinitely Many Zeros in $(1, 2)$, and Resolution of `(Q2)` -/

section RangeAndQuestions

/-- For every real $\gamma \ge 2$, the Bergman kernel of $\mathbb{H}_\gamma$ has zeros inside
$\mathbb{H}_\gamma \times \mathbb{H}_\gamma$. -/
theorem exists_bergmanKernel_hartogsTriangle_eq_zero_of_two_le {γ : ℝ} (hγ : 2 ≤ γ) :
    ∃ z ∈ hartogsTriangle γ, ∃ w ∈ hartogsTriangle γ,
      Complex.bergmanKernel volume (hartogsTriangle γ) z w = 0 := by
  rcases eq_or_lt_of_le hγ with rfl | hgt
  · have h2 : (((1 + 1 : ℕ) : ℝ) / (1 : ℕ)) = (2 : ℝ) := by norm_num
    simpa only [h2] using exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero (ℓ := 1) (by decide)
  · obtain ⟨z₂, w₂, hz₂_pos, hz₂_lt, hw₂_pos, hw₂_lt, h0⟩ :=
      exists_bergmanKernel_hartogsTriangle_s_zero_eq_zero hgt
    have hγ0 : γ ≠ 0 := by linarith
    refine ⟨WithLp.toLp 2 ![0, z₂], ?_, WithLp.toLp 2 ![0, w₂], ?_, h0⟩
    · rw [mem_hartogsTriangle_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Real.zero_rpow hγ0]
      exact ⟨hz₂_pos, hz₂_lt⟩
    · rw [mem_hartogsTriangle_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Real.zero_rpow hγ0]
      exact ⟨hw₂_pos, hw₂_lt⟩

/-- For every $\varepsilon > 0$, there exists a rational $q \in (1, \min(1 + \varepsilon, 2))$
such that the Bergman kernel of $\mathbb{H}_q$ vanishes inside $\mathbb{H}_q \times
\mathbb{H}_q$. -/
theorem exists_rat_bergmanKernel_zeros_in_Ioo_one_add {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) < 1 + ε ∧ (q : ℝ) < 2 ∧
      ∃ z ∈ hartogsTriangle (q : ℝ), ∃ w ∈ hartogsTriangle (q : ℝ),
        Complex.bergmanKernel volume (hartogsTriangle (q : ℝ)) z w = 0 := by
  obtain ⟨ℓ, hℓ_gt⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hℓ_gt
  have hℓ_gt_inv : 1 / ε < (ℓ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
  have hℓ : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    simp [hℓ0] at hℓ_gt1
    linarith
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  refine ⟨((ℓ + 1 : ℕ) : ℚ) / (ℓ : ℚ), ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [one_lt_div hℓR]
    linarith
  · push_cast
    have hrew : ((ℓ : ℝ) + 1) / (ℓ : ℝ) = 1 + 1 / (ℓ : ℝ) := by
      field_simp [hℓR.ne']
    rw [hrew]
    have hinv_lt : 1 / (ℓ : ℝ) < ε := by
      rw [div_lt_iff₀ hℓR]
      have := (div_lt_iff₀ hε).mp hℓ_gt_inv
      linarith
    linarith
  · push_cast
    rw [div_lt_iff₀ hℓR]
    linarith
  · have hcast : ((((ℓ + 1 : ℕ) : ℚ) / (ℓ : ℚ) : ℚ) : ℝ) = (((ℓ + 1 : ℕ) : ℝ) / ℓ) := by
      push_cast
      rfl
    rw [hcast]
    exact exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero hℓ

/-- There are infinitely many rational exponents $q \in (1, 2)$ for which the Bergman kernel of
$\mathbb{H}_q$ has zeros inside $\mathbb{H}_q \times \mathbb{H}_q$. -/
theorem infinite_rat_Ioo_one_two_bergmanKernel_zeros :
    Set.Infinite {q : ℚ | 1 < (q : ℝ) ∧ (q : ℝ) < 2 ∧
      ∃ z ∈ hartogsTriangle (q : ℝ), ∃ w ∈ hartogsTriangle (q : ℝ),
        Complex.bergmanKernel volume (hartogsTriangle (q : ℝ)) z w = 0} := by
  let f : ℕ → ℚ := fun k ↦ ((k + 3 : ℕ) : ℚ) / ((k + 2 : ℕ) : ℚ)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    dsimp only [f] at h
    have h1 : ((k₁ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((k₂ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2] at h
    have hnat : (k₁ + 3) * (k₂ + 2) = (k₂ + 3) * (k₁ + 2) := by exact_mod_cast h
    nlinarith
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  have hcast : (f k : ℝ) = (((k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    dsimp only [f]
    push_cast
    ring
  have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast, one_lt_div hk_pos]
    push_cast
    linarith
  · rw [hcast, div_lt_iff₀ hk_pos]
    push_cast
    linarith
  · rw [hcast]
    exact exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero (ℓ := k + 2) (by omega)

/-- The sequence of rational exponents $(\ell + 2) / (\ell + 1)$ converges to $1$ as
$\ell \to \infty$. -/
theorem tendsto_caseOne_rat_one :
    Filter.Tendsto (fun ℓ : ℕ ↦ (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) + 1 / ((ℓ : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine hlim.congr fun ℓ ↦ ?_
  have hden : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-- Every term $(\ell + 2) / (\ell + 1)$ of the sequence converging to $1$ lies in $(1, 2]$ and
its generalized Hartogs triangle has an interior Bergman kernel zero. -/
theorem caseOne_rat_mem_Ioc_and_exists_bergmanKernel_eq_zero (ℓ : ℕ) :
    (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) ∈ Set.Ioc (1 : ℝ) 2 ∧
      ∃ z ∈ hartogsTriangle (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ)),
        ∃ w ∈ hartogsTriangle (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ)),
          Complex.bergmanKernel volume
            (hartogsTriangle (((ℓ + 2 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ))) z w = 0 := by
  have hden : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [one_lt_div hden]
    push_cast
    linarith
  · rw [div_le_iff₀ hden]
    push_cast
    linarith
  · exact exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero (ℓ := ℓ + 1) (Nat.succ_pos ℓ)

/-- The sequence of odd-ratio exponents $(2(\ell + 1) + 1) / (2(\ell + 1) - 1)$ also converges to
$1$ as $\ell \to \infty$. -/
theorem tendsto_caseTwo_rat_one :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ (((2 * (ℓ + 1) + 1 : ℕ) : ℝ) / ((2 * (ℓ + 1) - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hden_top : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) * (ℓ : ℝ) + 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ ↦ ?_)
      tendsto_natCast_atTop_atTop
    have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    linarith
  have hdiv : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) / (2 * (ℓ : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_top
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) + 2 / (2 * (ℓ : ℝ) + 1))
      Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine hlim.congr fun ℓ ↦ ?_
  have hsub : ((2 * (ℓ + 1) - 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) + 1 := by
    have hnat : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    rw [hnat]
    push_cast
    ring
  have hpos : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
  rw [hsub]
  push_cast
  field_simp [hpos]
  ring

/-- Negative resolution of the nonvanishing neighborhood question: there is no $\varepsilon > 0$
such that the Bergman kernel of $\mathbb{H}_\gamma$ is nowhere vanishing for all
$\gamma \in (1, 1 + \varepsilon)$. -/
theorem not_exists_eps_nonvanishing_Ioo_one_add :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 1 < γ → γ < 1 + ε →
      ∀ z ∈ hartogsTriangle γ, ∀ w ∈ hartogsTriangle γ,
        Complex.bergmanKernel volume (hartogsTriangle γ) z w ≠ 0 := by
  rintro ⟨ε, hε, hne⟩
  obtain ⟨q, h1, h2, -, z, hz, w, hw, h0⟩ := exists_rat_bergmanKernel_zeros_in_Ioo_one_add hε
  exact hne (q : ℝ) h1 h2 z hz w hw h0

end RangeAndQuestions

/-! ### 4. Unit-Circle Nonvanishing Conjecture, Biholomorphic Transfer, and Sharp `γ < 1` Repair -/

section ConjectureAndRepair

/-- The unit-circle nonvanishing conjecture for the diagonal Bergman numerator polynomials: for
every coprime pair of positive integers $m > n$, the palindromic polynomial $Q_{m,n}$ has no
complex roots on the unit circle $\{s \in \mathbb{C} : \|s\| = 1\}$. -/
def NonvanishingUnitCircleConjecture : Prop :=
  ∀ m n : ℕ, 0 < n → n < m → Nat.Coprime m n →
    ∀ s : ℂ, ‖s‖ = 1 → ¬(Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).IsRoot s

/-- Definitional unfolding of `NonvanishingUnitCircleConjecture`. -/
theorem nonvanishingUnitCircleConjecture_def :
    NonvanishingUnitCircleConjecture =
      (∀ m n : ℕ, 0 < n → n < m → Nat.Coprime m n →
        ∀ s : ℂ, ‖s‖ = 1 → ¬(Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).IsRoot s) := by
  rfl

/-- Conditional consequence of `NonvanishingUnitCircleConjecture`: for every coprime pair
$0 < n < m$, the polynomial $Q_{m,n}$ has exactly $m - n$ roots (counting multiplicity) inside
$\mathbb{D}^*$, and the Bergman kernel of $\mathbb{H}_{m/n}$ vanishes inside
$\mathbb{H}_{m/n} \times \mathbb{H}_{m/n}$. -/
theorem card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture
    (hConj : NonvanishingUnitCircleConjecture) {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) :
    ((Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).roots.filter
        fun z : ℂ ↦ 0 < ‖z‖ ∧ ‖z‖ < 1).card = m - n ∧
      ∃ z ∈ hartogsTriangle ((m : ℝ) / n), ∃ w ∈ hartogsTriangle ((m : ℝ) / n),
        Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w = 0 := by
  have hno : ∀ s : ℂ, ‖s‖ = 1 → ¬(Polynomial.map (algebraMap ℝ ℂ) (diagPolyQ m n)).IsRoot s := by
    rw [nonvanishingUnitCircleConjecture_def] at hConj
    exact hConj m n hn hmn hcop
  have h := card_roots_and_bergmanKernel_zeros_of_no_unitCircle_roots hn hmn hcop hno
  exact ⟨h.1, h.2.2⟩

/-- Biholomorphic zero-preservation for Bergman kernels: if `f` maps an open domain `U`
biholomorphically onto an open domain `V`, then the Bergman kernel of `U` vanishes somewhere in
`U × U` if and only if the Bergman kernel of `V` vanishes somewhere in `V × V`. -/
theorem exists_bergmanKernel_eq_zero_of_isBiholomorphicOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : Complex.IsBiholomorphicOn f U V) :
    (∃ z ∈ U, ∃ w ∈ U, Complex.bergmanKernel μ U z w = 0) ↔
      (∃ z ∈ V, ∃ w ∈ V, Complex.bergmanKernel μ V z w = 0) := by
  have hbij := (Complex.isBiholomorphicOn_iff.mp hf).2.1
  have hiff : ∀ {z w : E}, z ∈ U → w ∈ U →
      (Complex.bergmanKernel μ U z w = 0 ↔ Complex.bergmanKernel μ V (f z) (f w) = 0) := by
    intro z w hz hw
    rw [Complex.bergmanKernel_eq_of_isBiholomorphicOn hU hV hf hz hw, mul_eq_zero, mul_eq_zero]
    have hJz : LinearMap.det (fderiv ℂ f z).toLinearMap ≠ 0 :=
      Complex.det_fderiv_ne_zero_of_isBiholomorphicOn hU hV hf hz
    have hJw : conj (LinearMap.det (fderiv ℂ f w).toLinearMap) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr
        (Complex.det_fderiv_ne_zero_of_isBiholomorphicOn hU hV hf hw)
    exact ⟨fun h ↦ h.resolve_right (by tauto), Or.inl⟩
  constructor
  · rintro ⟨z, hz, w, hw, h0⟩
    exact ⟨f z, hbij.mapsTo hz, f w, hbij.mapsTo hw, (hiff hz hw).mp h0⟩
  · rintro ⟨z', hz', w', hw', h0⟩
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hz'
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hw'
    exact ⟨z, hz, w, hw, (hiff hz hw).mpr h0⟩

/-- Reduction of the Lu Qi-Keng zero-existence problem on $\mathbb{H}_\gamma$ ($\gamma > 0$) to
the biholomorphically equivalent domain $\mathbb{H}_{\gamma'}$ with
$\gamma' = \mathrm{hartogsReduceParam}(\gamma) \ge 1$. -/
theorem exists_bergmanKernel_hartogsTriangle_iff_reduce {γ : ℝ} (hγ : 0 < γ) :
    (∃ z ∈ hartogsTriangle γ, ∃ w ∈ hartogsTriangle γ,
        Complex.bergmanKernel volume (hartogsTriangle γ) z w = 0) ↔
      (∃ z ∈ hartogsTriangle (hartogsReduceParam γ),
        ∃ w ∈ hartogsTriangle (hartogsReduceParam γ),
        Complex.bergmanKernel volume (hartogsTriangle (hartogsReduceParam γ)) z w = 0) :=
  exists_bergmanKernel_eq_zero_of_isBiholomorphicOn (isOpen_hartogsTriangle hγ)
    (isOpen_hartogsTriangle (lt_of_lt_of_le one_pos (one_le_hartogsReduceParam hγ)))
    (isBiholomorphicOn_hartogsTriangle_reduce hγ)

/-- Counterexample showing that the Bergman kernel of $\mathbb{H}_{1/2}$ is nowhere vanishing even
though $1 / 2$ is a positive rational number distinct from $1$. -/
theorem conjecture_implication_counterexample_one_half :
    ((1 : ℝ) / (2 : ℕ) > 0) ∧ ((1 : ℝ) / (2 : ℕ) ≠ 1) ∧
      ∀ z ∈ hartogsTriangle ((1 : ℝ) / (2 : ℕ)), ∀ w ∈ hartogsTriangle ((1 : ℝ) / (2 : ℕ)),
        Complex.bergmanKernel volume (hartogsTriangle ((1 : ℝ) / (2 : ℕ))) z w ≠ 0 :=
  ⟨by norm_num, by norm_num, fun _ hz _ hw ↦
    bergmanKernel_hartogsTriangle_inv_nat_ne_zero (n := 2) (by decide) hz hw⟩

/-- Non-vacuity witness confirming that $\mathbb{H}_{1/2}$ is nonempty. -/
theorem nonempty_hartogsTriangle_one_half :
    (hartogsTriangle ((1 : ℝ) / (2 : ℕ))).Nonempty :=
  nonempty_hartogsTriangle (by norm_num)

/-- Sharp conditional characterization of Bergman kernel zeros for all positive rational exponents:
assuming `NonvanishingUnitCircleConjecture`, for coprime positive integers $m, n$, the Bergman
kernel of $\mathbb{H}_{m/n}$ has zeros inside $\mathbb{H}_{m/n} \times \mathbb{H}_{m/n}$ if and
only if $m \ge 2$ (equivalently, $m / n$ is not of the reciprocal-integer form $1 / n$). -/
theorem exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture
    (hConj : NonvanishingUnitCircleConjecture) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (∃ z ∈ hartogsTriangle ((m : ℝ) / n), ∃ w ∈ hartogsTriangle ((m : ℝ) / n),
        Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w = 0) ↔ 2 ≤ m := by
  constructor
  · rintro ⟨z, hz, w, hw, h0⟩
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    simp only [Nat.cast_one] at hz hw h0
    exact bergmanKernel_hartogsTriangle_inv_nat_ne_zero hn hz hw h0
  · intro hm2
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · exact (card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture hConj hn hnm hcop).2
    · have h1 : n = 1 := by simpa [Nat.Coprime] using hcop
      omega
    · obtain ⟨hmod_pos, hmod_lt, hcop_mod, -, hbihol⟩ :=
        isBiholomorphicOn_hartogsTriangle_rat_lt_one hm2 hmn hcop
      have hγ1 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
      have hγ2 : 0 < (m : ℝ) / ((n % m : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hmod_pos)
      rw [exists_bergmanKernel_eq_zero_of_isBiholomorphicOn
        (isOpen_hartogsTriangle hγ1) (isOpen_hartogsTriangle hγ2) hbihol]
      exact (card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture
        hConj hmod_pos hmod_lt hcop_mod).2

end ConjectureAndRepair

end Papers.arxiv_2505_20489
