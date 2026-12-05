module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2505_02685.CensoredWalk

import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2505_02685.DomainExtension
import Papers.arxiv_2505_02685.HypercubeSpectralGap
import Papers.arxiv_2505_02685.MonotoneFKG

/-!
# Main Spectral Expansion, Mixing Time, and Approximate FKG Equivalences

Assembles the main results of `arXiv:2505.02685v2`: the lower bound on the censored Dirichlet form
from the approximate FKG ratio (`\label{thm:FKG-to-spectral-gap}`), the robust Poincaré inequality
on monotone subsets of the hypercube (`\label{thm:main}`), the $O(n \mu(A)^{-1} \log(2^n \mu(A)))$
mixing-time bound (`\label{thm:intro-mixing-time}`) and its Ding–Mossel consequence
(`\label{thm:ding-mossel}`), the reverse spectral-gap bound (`\label{thm:spectral-gap-to-FKG}`),
and the two-sided characterization $(1 + \delta(A))/n \le \gamma(H_A) \le 1 + \delta(A)$.

## Main declarations

- `one_add_approxFKGRatio_mul_subsetVar_le_censoredEnergy`,
  `one_add_approxFKGRatio_div_le_censoredSpectralGap`: Section 1.4 / Section 3.3 lower bound
  $(1 + \delta(A)) \mathrm{Var}_A[f] \le \mathcal{E}_A(f)$ and
  $(1 + \delta(A))/n \le \gamma(H_A)$.
- `one_sub_sqrt_one_sub_cubeDensity_mul_subsetVar_le_censoredEnergy`,
  `subsetVar_le_inv_one_sub_sqrt_mul_censoredEnergy`,
  `one_sub_sqrt_one_sub_cubeDensity_div_le_censoredSpectralGap`,
  `cubeDensity_div_two_mul_le_censoredSpectralGap`, `subsetVar_univ_le_censoredEnergy_univ`:
  robust Poincaré inequality (`\label{thm:main}`), spectral gap lower bounds, and full-cube
  classical Poincaré recovery.
- `censoredMixingTime_le`, `censoredMixingTime_le_ding_mossel`: mixing-time bounds
  (`\label{thm:intro-mixing-time}` and `\label{thm:ding-mossel}`).
- `exists_not_isConstOnSubset_censoredEnergy_le`, `censoredSpectralGap_le_one_add_approxFKGRatio`,
  `censoredSpectralGap_bounds_by_approxFKGRatio`: reverse bound (`\label{thm:spectral-gap-to-FKG}`)
  and two-sided spectral-gap characterization by $\delta(A)$.

## Source correspondence

- Section 1 (`\label{thm:ding-mossel}`, `\label{thm:intro-mixing-time}`, `\label{thm:main}`,
  `\label{thm:FKG-to-spectral-gap}`, `\label{thm:spectral-gap-to-FKG}`).
- Section 3.3 (proof of `\label{thm:FKG-to-spectral-gap}`).
- Section 6.2 (proof of `\label{thm:spectral-gap-to-FKG}`).
-/

public section

namespace Papers.arxiv_2505_02685

open BooleanFunction
open scoped BigOperators

/-! ### Section 3.3: From Approximate FKG Ratio to Spectral Gap -/

section FKGToSpectralGap
variable {n : ℕ}

/-- Lower bound on the censored Dirichlet form in terms of the approximate FKG ratio: for any
monotone upper set $A \subseteq \{0, 1\}^n$ with $|A| \ge 2$ and every $f : A \to \mathbb{R}$,
$(1 + \delta(A))\,\mathrm{Var}_A[f] \le \mathcal{E}_A(f)$. -/
theorem one_add_approxFKGRatio_mul_subsetVar_le_censoredEnergy
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) (f : A → ℝ) :
    (1 + approxFKGRatio A) * subsetVar A f ≤ censoredEnergy A f := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hμ_pos : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  by_cases hf : IsConstOnSubset f
  · rcases hf with ⟨c, hc⟩
    rw [show f = fun _ ↦ c from funext hc, subsetVar_const, censoredEnergy_const, mul_zero]
  · obtain ⟨g₀, hg₀_mono, hg₀_sq⟩ := exists_monotone_subsetL2Norm_sub_sq_le hA f
    obtain ⟨h₀, hh₀_mono, hh₀_sq⟩ := exists_monotone_subsetL2Norm_sub_sq_le hA (-f)
    have hE_ge : subsetL2Norm A (f - g₀) ^ 2 + subsetL2Norm A (-f - h₀) ^ 2 ≤
        censoredEnergy A f := by
      have hdecomp := cubeDensity_mul_censoredEnergy_eq_upwardEnergy_add hmono f
      have hdir_f := distToMono_sq_le_upwardEnergy (extendByMin A f)
      have hdir_nf := distToMono_sq_le_upwardEnergy (extendByMin A (-f))
      have hmul : cubeDensity A * (subsetL2Norm A (f - g₀) ^ 2 +
          subsetL2Norm A (-f - h₀) ^ 2) ≤ cubeDensity A * censoredEnergy A f := by
        rw [hdecomp]
        have h1 : cubeDensity A * subsetL2Norm A (f - g₀) ^ 2 ≤
            distToMono (extendByMin A f) ^ 2 := (le_inv_mul_iff₀ hμ_pos).mp hg₀_sq
        have h2 : cubeDensity A * subsetL2Norm A (-f - h₀) ^ 2 ≤
            distToMono (extendByMin A (-f)) ^ 2 := (le_inv_mul_iff₀ hμ_pos).mp hh₀_sq
        linarith
      exact le_of_mul_le_mul_left hmul hμ_pos
    obtain ⟨g_arb, hg_arb_mono, hg_arb_nc⟩ := exists_monotone_and_not_isConstOnSubset hA2
    have hpick : ∀ (u v₀ : A → ℝ), Monotone v₀ →
        ∃ v : A → ℝ, Monotone v ∧ ¬ IsConstOnSubset v ∧
          subsetAffineMonoDist A u v ^ 2 ≤ subsetL2Norm A (u - v₀) ^ 2 := fun u v₀ hv₀ ↦ by
      by_cases hc : IsConstOnSubset v₀
      · refine ⟨g_arb, hg_arb_mono, hg_arb_nc,
          pow_le_pow_left₀ (subsetAffineMonoDist_nonneg _ _ _)
            (subsetAffineMonoDist_le_of_isConstOnSubset A u g_arb hc) 2⟩
      · refine ⟨v₀, hv₀, hc,
          pow_le_pow_left₀ (subsetAffineMonoDist_nonneg _ _ _)
            (subsetAffineMonoDist_le_subsetL2Norm_sub A u v₀) 2⟩
    obtain ⟨g, hg_mono, hg_nc, hτg⟩ := hpick f g₀ hg₀_mono
    obtain ⟨h, hh_mono, hh_nc, hτh⟩ := hpick (-f) h₀ hh₀_mono
    have hnh_nc : ¬ IsConstOnSubset (-h) := by rwa [isConstOnSubset_neg_pi_iff]
    have hτg_eq := subsetAffineMonoDist_sq_eq hA f hg_nc
    have hτh_eq := subsetAffineMonoDist_sq_eq hA (-f) hh_nc
    rw [subsetVar_neg_pi, subsetCorr_neg_left_pi, ← subsetCorr_neg_right_pi] at hτh_eq
    have htrig := sq_max_subsetCorr_add_sq_max_subsetCorr_le hA hf hg_nc hnh_nc
    have hmax_neg : max 0 (subsetCorr A g (-h)) = -min 0 (subsetCorr A g h) := by
      rw [subsetCorr_neg_right_pi]
      rcases le_total (subsetCorr A g h) 0 with hc | hc
      · rw [min_eq_right hc, max_eq_right (neg_nonneg.mpr hc)]
      · rw [min_eq_left hc, max_eq_left (neg_nonpos.mpr hc), neg_zero]
    have hδ_le : approxFKGRatio A ≤ min 0 (subsetCorr A g h) :=
      approxFKGRatio_le_min_subsetCorr hg_mono hg_nc hh_mono hh_nc
    have hcoeff : 1 + approxFKGRatio A ≤
        (1 - max 0 (subsetCorr A f g) ^ 2) + (1 - max 0 (subsetCorr A f (-h)) ^ 2) := by
      linarith
    calc
      (1 + approxFKGRatio A) * subsetVar A f
          ≤ ((1 - max 0 (subsetCorr A f g) ^ 2) +
              (1 - max 0 (subsetCorr A f (-h)) ^ 2)) * subsetVar A f :=
            mul_le_mul_of_nonneg_right hcoeff (subsetVar_nonneg A f)
      _ = subsetAffineMonoDist A f g ^ 2 + subsetAffineMonoDist A (-f) h ^ 2 := by
            rw [hτg_eq, hτh_eq]; ring
      _ ≤ subsetL2Norm A (f - g₀) ^ 2 + subsetL2Norm A (-f - h₀) ^ 2 := add_le_add hτg hτh
      _ ≤ censoredEnergy A f := hE_ge

/-- Spectral-gap lower bound in terms of the approximate FKG ratio: for every monotone upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, $(1 + \delta(A))/n \le \gamma(H_A)$. -/
theorem one_add_approxFKGRatio_div_le_censoredSpectralGap
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    (1 + approxFKGRatio A) / (n : ℝ) ≤ censoredSpectralGap A := by
  have hn : 0 < n := pos_of_two_le_card_boolCube hA2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_censoredSpectralGap_iff hA2]
  intro f
  rw [div_mul_cancel₀ _ hnR.ne']
  exact one_add_approxFKGRatio_mul_subsetVar_le_censoredEnergy hmono hA2 f

end FKGToSpectralGap

/-! ### Section 1: Robust Poincaré Inequality and Mixing-Time Bounds -/

section MainPoincareAndMixing
variable {n : ℕ}

private lemma half_mul_le_one_sub_sqrt_one_sub {μ : ℝ} (h1 : μ ≤ 1) :
    μ / 2 ≤ 1 - Real.sqrt (1 - μ) := by
  have hsq : Real.sqrt (1 - μ) ≤ 1 - μ / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg μ]
  linarith

private lemma one_sub_sqrt_one_sub_pos {μ : ℝ} (hpos : 0 < μ) (h1 : μ ≤ 1) :
    0 < 1 - Real.sqrt (1 - μ) := by
  linarith [half_mul_le_one_sub_sqrt_one_sub h1]

/-- Multiplicative form of the robust Poincaré inequality: for every nonempty monotone upper set
$A \subseteq \{0, 1\}^n$ and every $f : A \to \mathbb{R}$,
$(1 - \sqrt{1 - \mu(A)})\,\mathrm{Var}_A[f] \le \mathcal{E}_A(f)$. -/
theorem one_sub_sqrt_one_sub_cubeDensity_mul_subsetVar_le_censoredEnergy
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) (f : A → ℝ) :
    (1 - Real.sqrt (1 - cubeDensity A)) * subsetVar A f ≤ censoredEnergy A f := by
  by_cases hA2 : 2 ≤ A.card
  · have hδ := neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio hmono hA2
    have hcoeff : 1 - Real.sqrt (1 - cubeDensity A) ≤ 1 + approxFKGRatio A := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (subsetVar_nonneg A f)).trans
      (one_add_approxFKGRatio_mul_subsetVar_le_censoredEnergy hmono hA2 f)
  · have hcard1 : A.card = 1 := by have := hA.card_pos; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hconst : IsConstOnSubset f := ⟨f ⟨a, ha ▸ Finset.mem_singleton_self a⟩, fun x ↦ by
      have hx : x.1 = a := Finset.mem_singleton.mp (ha ▸ x.2)
      congr 1; exact Subtype.ext hx⟩
    rw [(subsetVar_eq_zero_iff_isConstOnSubset hA).mpr hconst, mul_zero]
    exact censoredEnergy_nonneg A f

/-- Robust Poincaré inequality on monotone subsets of the Boolean hypercube: for every nonempty
monotone upper set $A \subseteq \{0, 1\}^n$ and every function $f : A \to \mathbb{R}$,
$\mathrm{Var}_A[f] \le \frac{1}{1 - \sqrt{1 - \mu(A)}}\,\mathcal{E}_A(f)$. -/
theorem subsetVar_le_inv_one_sub_sqrt_mul_censoredEnergy
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) (f : A → ℝ) :
    subsetVar A f ≤ (1 / (1 - Real.sqrt (1 - cubeDensity A))) * censoredEnergy A f := by
  have hpos : 0 < 1 - Real.sqrt (1 - cubeDensity A) :=
    one_sub_sqrt_one_sub_pos (cubeDensity_pos_iff.mpr hA) (cubeDensity_le_one A)
  rw [one_div, le_inv_mul_iff₀ hpos]
  exact one_sub_sqrt_one_sub_cubeDensity_mul_subsetVar_le_censoredEnergy hmono hA f

/-- Spectral-gap form of the robust Poincaré inequality: for every monotone upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$,
$\frac{1 - \sqrt{1 - \mu(A)}}{n} \le \gamma(H_A)$. -/
theorem one_sub_sqrt_one_sub_cubeDensity_div_le_censoredSpectralGap
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    (1 - Real.sqrt (1 - cubeDensity A)) / (n : ℝ) ≤ censoredSpectralGap A := by
  have hn : 0 < n := pos_of_two_le_card_boolCube hA2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  rw [le_censoredSpectralGap_iff hA2]
  intro f
  rw [div_mul_cancel₀ _ hnR.ne']
  exact one_sub_sqrt_one_sub_cubeDensity_mul_subsetVar_le_censoredEnergy hmono hA f

/-- Linear-in-density spectral-gap lower bound: for every monotone upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, $\frac{\mu(A)}{2n} \le \gamma(H_A)$. -/
theorem cubeDensity_div_two_mul_le_censoredSpectralGap
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    cubeDensity A / (2 * (n : ℝ)) ≤ censoredSpectralGap A := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_two_le_card_boolCube hA2)
  have hhalf := half_mul_le_one_sub_sqrt_one_sub (cubeDensity_le_one A)
  calc
    cubeDensity A / (2 * (n : ℝ)) = (cubeDensity A / 2) / (n : ℝ) := by rw [div_div]
    _ ≤ (1 - Real.sqrt (1 - cubeDensity A)) / (n : ℝ) := div_le_div_of_nonneg_right hhalf hnR.le
    _ ≤ censoredSpectralGap A :=
        one_sub_sqrt_one_sub_cubeDensity_div_le_censoredSpectralGap hmono hA2

/-- Classical Poincaré inequality on the full Boolean hypercube $\{0, 1\}^n$, recovered as the
$A = \{0, 1\}^n$ specialization of the robust Poincaré inequality:
$\mathrm{Var}_{\{0, 1\}^n}[f] \le \mathcal{E}_{\{0, 1\}^n}(f)$. -/
theorem subsetVar_univ_le_censoredEnergy_univ
    (f : ↥(Finset.univ : Finset (Fin n → Bool)) → ℝ) :
    subsetVar Finset.univ f ≤ censoredEnergy Finset.univ f := by
  have hmono : IsUpperSet ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simp [isUpperSet_univ]
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have h := subsetVar_le_inv_one_sub_sqrt_mul_censoredEnergy hmono hne f
  simpa [cubeDensity_univ] using h

/-- Mixing-time upper bound for the censored hypercube random walk: for every nonempty monotone
upper set $A \subseteq \{0, 1\}^n$,
$t_{\mathrm{mix}} \le \frac{2n}{\mu(A)} \log(4 \cdot 2^n \mu(A))$. -/
theorem censoredMixingTime_le
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) :
    (censoredMixingTime A : ℝ) ≤
      (2 * (n : ℝ) / cubeDensity A) * Real.log (4 * (2 : ℝ) ^ n * cubeDensity A) := by
  have hμ_pos : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  by_cases hA2 : 2 ≤ A.card
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_two_le_card_boolCube hA2)
    have hγ_pos : 0 < cubeDensity A / (2 * (n : ℝ)) := by positivity
    have hmix := censoredMixingTime_le_of_spectralGap_ge hmono hA2 hγ_pos
      (cubeDensity_div_two_mul_le_censoredSpectralGap hmono hA2)
    rwa [one_div_div] at hmix
  · have hA1 : A.card ≤ 1 := by omega
    rw [censoredMixingTime_eq_zero_of_card_le_one hA1, Nat.cast_zero]
    have harg : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ n * cubeDensity A := by
      rw [mul_assoc 4, ← card_eq_two_pow_mul_cubeDensity A]
      have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
      linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg harg)

/-- Ding–Mossel quadratic mixing-time upper bound deduced as a consequence of the linear bound:
for every nonempty monotone upper set $A \subseteq \{0, 1\}^n$,
$t_{\mathrm{mix}} \le 512 \cdot (n / \mu(A))^2 \log(4 \cdot 2^n \mu(A))$. -/
theorem censoredMixingTime_le_ding_mossel
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) :
    (censoredMixingTime A : ℝ) ≤
      512 * ((n : ℝ) / cubeDensity A) ^ 2 * Real.log (4 * (2 : ℝ) ^ n * cubeDensity A) := by
  have hμ_pos : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hμ_le : cubeDensity A ≤ 1 := cubeDensity_le_one A
  have harg : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ n * cubeDensity A := by
    rw [mul_assoc 4, ← card_eq_two_pow_mul_cubeDensity A]
    have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * (2 : ℝ) ^ n * cubeDensity A) := Real.log_nonneg harg
  refine (censoredMixingTime_le hmono hA).trans (mul_le_mul_of_nonneg_right ?_ hlog_nn)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hratio : (1 : ℝ) ≤ (n : ℝ) / cubeDensity A := (one_le_div hμ_pos).mpr (hμ_le.trans hn1)
    have hsq : (n : ℝ) / cubeDensity A ≤ ((n : ℝ) / cubeDensity A) ^ 2 := by nlinarith
    rw [mul_div_assoc]
    nlinarith

end MainPoincareAndMixing

/-! ### Section 6.2: Necessity of Approximate FKG and Two-Sided Characterization -/

section SpectralGapToFKG
variable {n : ℕ}

private lemma continuous_subsetExpect {α : Type*} (A : Finset α) :
    Continuous (subsetExpect A) := by
  have hsum : ∀ s : Finset A, Continuous (fun f : A → ℝ ↦ ∑ x ∈ s, f x) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun x t hxt ih ↦ ?_
    simp_rw [Finset.sum_insert hxt]
    exact (continuous_apply x).add ih
  have heq : subsetExpect A = fun f : A → ℝ ↦ (∑ x : A, f x) / (A.card : ℝ) :=
    funext (subsetExpect_def A)
  rw [heq]
  exact (hsum Finset.univ).div_const _

private lemma continuous_subsetCov {α : Type*} (A : Finset α) :
    Continuous (fun p : (A → ℝ) × (A → ℝ) ↦ subsetCov A p.1 p.2) := by
  have hsum : ∀ s : Finset A,
      Continuous (fun p : (A → ℝ) × (A → ℝ) ↦
        ∑ x ∈ s, (p.1 x - subsetExpect A p.1) * (p.2 x - subsetExpect A p.2)) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun x t hxt ih ↦ ?_
    simp_rw [Finset.sum_insert hxt]
    have h1 : Continuous (fun p : (A → ℝ) × (A → ℝ) ↦ p.1 x - subsetExpect A p.1) :=
      ((continuous_apply x).comp continuous_fst).sub
        ((continuous_subsetExpect A).comp continuous_fst)
    have h2 : Continuous (fun p : (A → ℝ) × (A → ℝ) ↦ p.2 x - subsetExpect A p.2) :=
      ((continuous_apply x).comp continuous_snd).sub
        ((continuous_subsetExpect A).comp continuous_snd)
    exact (h1.mul h2).add ih
  have heq : (fun p : (A → ℝ) × (A → ℝ) ↦ subsetCov A p.1 p.2) =
      fun p : (A → ℝ) × (A → ℝ) ↦
        (∑ x : A, (p.1 x - subsetExpect A p.1) * (p.2 x - subsetExpect A p.2)) / (A.card : ℝ) :=
    funext fun p ↦ by rw [subsetCov_def, subsetExpect_def]
  rw [heq]
  exact (hsum Finset.univ).div_const _

private lemma continuous_subsetVar {α : Type*} (A : Finset α) :
    Continuous (subsetVar A) := by
  have heq : subsetVar A = fun f : A → ℝ ↦ subsetCov A f f := funext (subsetVar_def A)
  rw [heq]
  exact (continuous_subsetCov A).comp (continuous_id.prodMk continuous_id)

private lemma exists_std_monotone_cov_eq_approxFKGRatio {A : Finset (Fin n → Bool)}
    (hA2 : 2 ≤ A.card) (hneg : approxFKGRatio A < 0) :
    ∃ g h : A → ℝ, Monotone g ∧ Monotone h ∧ subsetVar A g = 1 ∧ subsetVar A h = 1 ∧
      subsetCov A g h = approxFKGRatio A := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let S : Set (A → ℝ) := {g : A → ℝ | Monotone g ∧ subsetExpect A g = 0 ∧ subsetVar A g = 1}
  have hS_closed : IsClosed S := by
    have hmono_cl : IsClosed {g : A → ℝ | Monotone g} := by
      have heq : {g : A → ℝ | Monotone g} =
          ⋂ (x : A) (y : A) (_ : x ≤ y), {g : A → ℝ | g x ≤ g y} := by ext g; simp [Monotone]
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply x) (continuous_apply y)
    have hexp_cl : IsClosed {g : A → ℝ | subsetExpect A g = 0} :=
      isClosed_eq (continuous_subsetExpect A) continuous_const
    have hvar_cl : IsClosed {g : A → ℝ | subsetVar A g = 1} :=
      isClosed_eq (continuous_subsetVar A) continuous_const
    exact hmono_cl.inter (hexp_cl.inter hvar_cl)
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : A ↦ Set.Icc (-Real.sqrt (A.card : ℝ))
      (Real.sqrt (A.card : ℝ)) := by
    intro g ⟨_, hexp, hvar⟩ x _
    have hsq_sum : (∑ y : A, g y ^ 2) = (A.card : ℝ) := by
      rw [subsetVar_eq_subsetExpect_sq_sub hA, hexp, sq, mul_zero, sub_zero, subsetExpect_def,
        div_eq_one_iff_eq hcard_pos.ne'] at hvar
      exact hvar
    have hgx_sq : g x ^ 2 ≤ (A.card : ℝ) := by
      rw [← hsq_sum]
      exact Finset.single_le_sum (fun y _ ↦ sq_nonneg (g y)) (Finset.mem_univ x)
    exact abs_le.mp (Real.abs_le_sqrt hgx_sq)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hstd : ∀ {u : A → ℝ}, Monotone u → ¬ IsConstOnSubset u →
      ∃ u' ∈ S, ∀ v : A → ℝ, subsetCorr A u' v = subsetCorr A u v := by
    intro u hu_mono hu_nc
    have hvu : 0 < subsetVar A u := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hu_nc
    let s : ℝ := Real.sqrt (subsetVar A u)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hvu
    let u' : A → ℝ := fun x ↦ s⁻¹ * (u x - subsetExpect A u)
    have hu'_mono : Monotone u' := fun x y hxy ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hu_mono hxy) _) (inv_nonneg.mpr hs_pos.le)
    have hu'_exp : subsetExpect A u' = 0 := by
      simp only [u', subsetExpect_smul, subsetExpect_sub, subsetExpect_const hA, sub_self, mul_zero]
    have hu'_var : subsetVar A u' = 1 := by
      simp only [u', subsetVar_smul, subsetVar_sub_const, inv_pow]
      rw [Real.sq_sqrt hvu.le, inv_mul_cancel₀ hvu.ne']
    refine ⟨u', ⟨hu'_mono, hu'_exp, hu'_var⟩, fun v ↦ ?_⟩
    rw [subsetCorr_def, subsetCorr_def, hu'_var, one_mul]
    have hcov : subsetCov A u' v = s⁻¹ * subsetCov A u v := by
      have hsub : subsetCov A (fun x ↦ u x - subsetExpect A u) v = subsetCov A u v := by
        simp [sub_eq_add_neg]
      rw [show u' = fun x ↦ s⁻¹ * (u x - subsetExpect A u) from rfl, subsetCov_smul_left, hsub]
    rw [hcov, Real.sqrt_mul hvu.le]
    rcases eq_or_lt_of_le (subsetVar_nonneg A v) with hv0 | hv_pos
    · rw [← hv0, Real.sqrt_zero, mul_zero, div_zero, div_zero]
    · have hsv : 0 < Real.sqrt (subsetVar A v) := Real.sqrt_pos.mpr hv_pos
      dsimp only [s]
      field_simp [hs_pos.ne', hsv.ne']
  obtain ⟨g₀, hg₀_mono, hg₀_nc⟩ := exists_monotone_and_not_isConstOnSubset hA2
  obtain ⟨g₀', hg₀'_mem, _⟩ := hstd hg₀_mono hg₀_nc
  have hSS_compact : IsCompact (S ×ˢ S) := hS_compact.prod hS_compact
  have hSS_nonempty : (S ×ˢ S).Nonempty := ⟨(g₀', g₀'), hg₀'_mem, hg₀'_mem⟩
  obtain ⟨⟨g, h⟩, ⟨hgS, hhS⟩, hmin⟩ :=
    hSS_compact.exists_isMinOn hSS_nonempty (continuous_subsetCov A).continuousOn
  have hg_nc : ¬ IsConstOnSubset g :=
    (subsetVar_pos_iff_not_isConstOnSubset hA).mp (by rw [hgS.2.2]; exact zero_lt_one)
  have hh_nc : ¬ IsConstOnSubset h :=
    (subsetVar_pos_iff_not_isConstOnSubset hA).mp (by rw [hhS.2.2]; exact zero_lt_one)
  have hcov_eq_corr : subsetCov A g h = subsetCorr A g h := by
    rw [subsetCorr_def, hgS.2.2, hhS.2.2, mul_one, Real.sqrt_one, div_one]
  refine ⟨g, h, hgS.1, hhS.1, hgS.2.2, hhS.2.2, le_antisymm ?_ ?_⟩
  · have hle_all : ∀ u v : A → ℝ, Monotone u → ¬ IsConstOnSubset u →
        Monotone v → ¬ IsConstOnSubset v → subsetCov A g h ≤ subsetCorr A u v := by
      intro u v hu hu_nc hv hv_nc
      obtain ⟨u', hu'S, hu'_corr⟩ := hstd hu hu_nc
      obtain ⟨v', hv'S, hv'_corr⟩ := hstd hv hv_nc
      have hcorr_uv : subsetCorr A u v = subsetCov A u' v' := by
        rw [← hu'_corr v, subsetCorr_comm, ← hv'_corr u', subsetCorr_comm, subsetCorr_def,
          hu'S.2.2, hv'S.2.2, mul_one, Real.sqrt_one, div_one]
      rw [hcorr_uv]
      exact hmin (Set.mk_mem_prod hu'S hv'S)
    by_contra! hgt
    have hcov_le0 : subsetCov A g h ≤ 0 := by
      by_cases hc : subsetCov A g h ≤ 0
      · exact hc
      · push Not at hc
        have h0le : (0 : ℝ) ≤ approxFKGRatio A :=
          (le_approxFKGRatio_iff hA2 le_rfl).mpr fun u v hu hu_nc hv hv_nc ↦
            hc.le.trans (hle_all u v hu hu_nc hv hv_nc)
        linarith
    have hcov_le_δ : subsetCov A g h ≤ approxFKGRatio A :=
      (le_approxFKGRatio_iff hA2 hcov_le0).mpr hle_all
    linarith
  · rw [hcov_eq_corr]
    exact approxFKGRatio_le_subsetCorr hgS.1 hg_nc hhS.1 hh_nc

/-- Reverse spectral-gap bound via the approximate FKG ratio: for every monotone upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, there exists a non-constant function
$f : A \to \mathbb{R}$ satisfying
$\mathcal{E}_A(f) \le (1 + \delta(A)) \cdot n \cdot \mathrm{Var}_A[f]$. -/
theorem exists_not_isConstOnSubset_censoredEnergy_le
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    ∃ f : A → ℝ, ¬ IsConstOnSubset f ∧
      censoredEnergy A f ≤ (1 + approxFKGRatio A) * (n : ℝ) * subsetVar A f := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hμ_pos : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hstep : ∀ (f g h : A → ℝ), Monotone g → Monotone h →
      censoredEnergy A f ≤
        (n : ℝ) * (subsetAffineMonoDist A f g ^ 2 + subsetAffineMonoDist A (-f) h ^ 2) := by
    intro f g h hg hh
    have hmul : cubeDensity A * censoredEnergy A f ≤
        cubeDensity A * ((n : ℝ) *
          (subsetAffineMonoDist A f g ^ 2 + subsetAffineMonoDist A (-f) h ^ 2)) := by
      rw [cubeDensity_mul_censoredEnergy_eq_upwardEnergy_add hmono f]
      have h1 := upwardEnergy_le_mul_distToMono_sq (extendByMin A f)
      have h2 := upwardEnergy_le_mul_distToMono_sq (extendByMin A (-f))
      have h3 := distToMono_extendByMin_sq_le_subsetAffineMonoDist hmono hA f hg
      have h4 := distToMono_extendByMin_sq_le_subsetAffineMonoDist hmono hA (-f) hh
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_of_mul_le_mul_left hmul hμ_pos
  rcases eq_or_lt_of_le (approxFKGRatio_le_zero A) with hδ0 | hδ_neg
  · obtain ⟨g, hg_mono, hg_nc⟩ := exists_monotone_and_not_isConstOnSubset hA2
    refine ⟨g, hg_nc, ?_⟩
    have hvg_pos : 0 < subsetVar A g := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hg_nc
    have hτ1 : subsetAffineMonoDist A g g = 0 := by
      refine le_antisymm ?_ (subsetAffineMonoDist_nonneg _ _ _)
      have hle := subsetAffineMonoDist_le_subsetL2Norm_sub A g g
      have h0 : subsetL2Norm A (g - g) = 0 := by simp [subsetL2Norm_def, subsetExpect_def]
      exact hle.trans_eq h0
    have hτ2 : subsetAffineMonoDist A (-g) g ^ 2 = subsetVar A g := by
      rw [subsetAffineMonoDist_sq_eq hA (-g) hg_nc, subsetVar_neg_pi, subsetCorr_neg_left_pi]
      have hcorr : subsetCorr A g g = 1 := by
        rw [subsetCorr_def, ← subsetVar_def, Real.sqrt_mul_self (subsetVar_nonneg A g),
          div_self hvg_pos.ne']
      rw [hcorr, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
      ring
    have hbd := hstep g g g hg_mono hg_mono
    rw [hτ1, zero_pow two_ne_zero, zero_add, hτ2] at hbd
    rw [hδ0]; linarith
  · obtain ⟨g, h, hg_mono, hh_mono, hvg, hvh, hcov⟩ :=
      exists_std_monotone_cov_eq_approxFKGRatio hA2 hδ_neg
    have hg_nc : ¬ IsConstOnSubset g :=
      (subsetVar_pos_iff_not_isConstOnSubset hA).mp (by rw [hvg]; exact zero_lt_one)
    have hh_nc : ¬ IsConstOnSubset h :=
      (subsetVar_pos_iff_not_isConstOnSubset hA).mp (by rw [hvh]; exact zero_lt_one)
    let f : A → ℝ := g - h
    have hf_fun : f = fun x ↦ g x - h x := rfl
    have hvf : subsetVar A f = 2 - 2 * approxFKGRatio A := by
      rw [hf_fun, subsetVar_sub A g h, hvg, hvh, hcov]; ring
    have hvf_pos : 0 < subsetVar A f := by rw [hvf]; linarith
    have hf_nc : ¬ IsConstOnSubset f := (subsetVar_pos_iff_not_isConstOnSubset hA).mp hvf_pos
    have hnf_fun : (-f : A → ℝ) = fun x ↦ h x - g x := by ext x; simp [f]
    have hcov_fg : subsetCov A f g = 1 - approxFKGRatio A := by
      rw [hf_fun, subsetCov_sub_left A g h g, ← subsetVar_def, hvg, subsetCov_comm A h g, hcov]
    have hcov_nfh : subsetCov A (-f) h = 1 - approxFKGRatio A := by
      rw [hnf_fun, subsetCov_sub_left A h g h, ← subsetVar_def, hvh, hcov]
    have hcorr_fg_nn : 0 ≤ subsetCorr A f g := by
      rw [subsetCorr_def, hcov_fg]
      exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hcorr_nfh_nn : 0 ≤ subsetCorr A (-f) h := by
      rw [subsetCorr_def, hcov_nfh]
      exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hcorr_fg_sq : subsetCorr A f g ^ 2 = (1 - approxFKGRatio A) / 2 := by
      rw [subsetCorr_def, hcov_fg, hvf, hvg, mul_one, div_pow, Real.sq_sqrt (by linarith)]
      have hne : (2 - 2 * approxFKGRatio A : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    have hcorr_nfh_sq : subsetCorr A (-f) h ^ 2 = (1 - approxFKGRatio A) / 2 := by
      rw [subsetCorr_def, hcov_nfh, subsetVar_neg_pi, hvf, hvh, mul_one, div_pow,
        Real.sq_sqrt (by linarith)]
      have hne : (2 - 2 * approxFKGRatio A : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    have hτ1 : subsetAffineMonoDist A f g ^ 2 =
        (1 - (1 - approxFKGRatio A) / 2) * subsetVar A f := by
      rw [subsetAffineMonoDist_sq_eq hA f hg_nc, max_eq_right hcorr_fg_nn, hcorr_fg_sq]
    have hτ2 : subsetAffineMonoDist A (-f) h ^ 2 =
        (1 - (1 - approxFKGRatio A) / 2) * subsetVar A f := by
      rw [subsetAffineMonoDist_sq_eq hA (-f) hh_nc, subsetVar_neg_pi, max_eq_right hcorr_nfh_nn,
        hcorr_nfh_sq]
    refine ⟨f, hf_nc, ?_⟩
    have hbd := hstep f g h hg_mono hh_mono
    rw [hτ1, hτ2] at hbd
    exact hbd.trans_eq (by ring)

/-- Spectral-gap upper bound in terms of the approximate FKG ratio: for every monotone upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, $\gamma(H_A) \le 1 + \delta(A)$. -/
theorem censoredSpectralGap_le_one_add_approxFKGRatio
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    censoredSpectralGap A ≤ 1 + approxFKGRatio A := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_two_le_card_boolCube hA2)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f, hf_nc, hE_le⟩ := exists_not_isConstOnSubset_censoredEnergy_le hmono hA2
  have hvf : 0 < subsetVar A f := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hf_nc
  refine (censoredSpectralGap_le_of_not_isConstOnSubset hf_nc).trans ?_
  have hdiv : censoredEnergy A f / subsetVar A f ≤ (1 + approxFKGRatio A) * (n : ℝ) :=
    (div_le_iff₀ hvf).mpr hE_le
  calc
    (1 / (n : ℝ)) * (censoredEnergy A f / subsetVar A f)
        ≤ (1 / (n : ℝ)) * ((1 + approxFKGRatio A) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 1 + approxFKGRatio A := by field_simp [hnR.ne']

/-- Two-sided characterization of the censored spectral gap by the approximate FKG ratio: for
every monotone upper set $A \subseteq \{0, 1\}^n$ with $|A| \ge 2$,
$(1 + \delta(A))/n \le \gamma(H_A) \le 1 + \delta(A)$. -/
theorem censoredSpectralGap_bounds_by_approxFKGRatio
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    (1 + approxFKGRatio A) / (n : ℝ) ≤ censoredSpectralGap A ∧
      censoredSpectralGap A ≤ 1 + approxFKGRatio A :=
  ⟨one_add_approxFKGRatio_div_le_censoredSpectralGap hmono hA2,
   censoredSpectralGap_le_one_add_approxFKGRatio hmono hA2⟩

end SpectralGapToFKG

end Papers.arxiv_2505_02685
