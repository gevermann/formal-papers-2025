module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropies, Sorted Key Enumerations, and Arikan's Inequality

Formalization of Section 2 (Definition 2.1, entropy limits and product additivity, monotonicity
for non-uniform distributions, and Lemma 2.2 / Arikan's Inequality) of Glaser, May, and
Nowakowski, *Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys*
(`arXiv:2509.06549`).

## Main definitions

* `Papers.arxiv_2509_06549.shannonEntropy`: Shannon entropy `H(D)` in bits (reusing
  `Cslib.Probability.PMF.entropy`).
* `Papers.arxiv_2509_06549.minEntropy`: min-entropy `H_min(D)` in bits (reusing
  `Cslib.Probability.PMF.minEntropy`).
* `Papers.arxiv_2509_06549.renyiEntropy`: Rényi entropy `H_α(D)` in bits (Definition 2.1).
* `Papers.arxiv_2509_06549.IsUniformOnSupport`: uniformity of a distribution on its support.
* `Papers.arxiv_2509_06549.KeyEnum`: decreasing-probability enumeration `GetKey_D` of the
  finite support of a distribution `D`.
* `Papers.arxiv_2509_06549.guessingMoment`: `ρ`-th guessing moment `∑_i i^ρ p_i`.

## Main results

* `Papers.arxiv_2509_06549.tendsto_renyiEntropy_zero`,
  `Papers.arxiv_2509_06549.tendsto_renyiEntropy_one`,
  `Papers.arxiv_2509_06549.tendsto_renyiEntropy_atTop`: limiting values of `H_α(D)` at
  `α → 0⁺`, `α → 1`, and `α → ∞`.
* `Papers.arxiv_2509_06549.renyiEntropy_iid`: additivity `H_α(χ^n) = n H_α(χ)`.
* `Papers.arxiv_2509_06549.renyiEntropy_strictAnti_of_not_isUniformOnSupport`: strict
  monotonicity `H_β(D) < H_α(D)` for `α < β` whenever `D` is non-uniform on its support.
* `Papers.arxiv_2509_06549.arikan_inequality`: Arikan's Inequality (Lemma 2.2).
-/

public section

namespace Papers.arxiv_2509_06549

open Finset Filter Real
open scoped ENNReal Topology

variable {κ : Type*}

/-! ### Support finset and cardinality -/

/-- The finite support of a distribution `p` as a `Finset`. -/
noncomputable def supportFinset [Finite κ] (p : PMF κ) : Finset κ :=
  p.support.toFinite.toFinset

/-- Cardinality `|K|` of the support of a finite-support distribution `p`. -/
noncomputable def supportCard [Finite κ] (p : PMF κ) : ℕ :=
  (supportFinset p).card

theorem mem_supportFinset [Finite κ] (p : PMF κ) (x : κ) :
    x ∈ supportFinset p ↔ x ∈ p.support := by
  simp [supportFinset]

theorem supportFinset_nonempty [Finite κ] (p : PMF κ) : (supportFinset p).Nonempty := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact ⟨x, (mem_supportFinset p x).mpr hx⟩

theorem supportCard_pos [Finite κ] (p : PMF κ) : 0 < supportCard p :=
  Finset.card_pos.mpr (supportFinset_nonempty p)

theorem one_le_supportCard [Finite κ] (p : PMF κ) : 1 ≤ supportCard p :=
  supportCard_pos p

theorem supportCard_le_card [Fintype κ] (p : PMF κ) : supportCard p ≤ Fintype.card κ :=
  Finset.card_le_univ (supportFinset p)

theorem toReal_pos_of_mem_supportFinset [Finite κ] (p : PMF κ) {x : κ}
    (hx : x ∈ supportFinset p) : 0 < (p x).toReal :=
  ENNReal.toReal_pos ((mem_supportFinset p x).mp hx) (PMF.apply_ne_top p x)

theorem sum_supportFinset_toReal [Finite κ] (p : PMF κ) :
    ∑ x ∈ supportFinset p, (p x).toReal = 1 := by
  classical
  let := Fintype.ofFinite κ
  rw [← Cslib.Probability.PMF.sum_toReal p]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [mem_supportFinset] at hx
  rw [(p.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]

theorem one_lt_supportCard_iff [Finite κ] (p : PMF κ) :
    1 < supportCard p ↔ ∃ x ∈ p.support, ∃ y ∈ p.support, x ≠ y := by
  rw [supportCard, Finset.one_lt_card]
  simp only [mem_supportFinset]

theorem supportFinset_iid [Finite κ] (χ : PMF κ) (n : ℕ) :
    supportFinset (Cslib.Probability.PMF.iid χ n) =
      Fintype.piFinset (fun _ : Fin n ↦ supportFinset χ) := by
  classical
  ext v
  simp only [mem_supportFinset, Cslib.Probability.PMF.mem_support_iid_iff,
    Fintype.mem_piFinset]

theorem supportCard_iid [Finite κ] (χ : PMF κ) (n : ℕ) :
    supportCard (Cslib.Probability.PMF.iid χ n) = (supportCard χ) ^ n := by
  classical
  rw [supportCard, supportFinset_iid, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-! ### Entropies (Definition 2.1) -/

/-- Shannon entropy `H(D)` in bits (Definition 2.1(2)), reusing `Cslib.Probability.PMF.entropy`. -/
noncomputable abbrev shannonEntropy [Finite κ] (p : PMF κ) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Min-entropy `H_min(D)` in bits (Definition 2.1(3)), reusing
`Cslib.Probability.PMF.minEntropy`. -/
noncomputable abbrev minEntropy (p : PMF κ) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- Rényi entropy `H_α(D)` in bits (Definition 2.1(1)), extended continuously to `α = 1` by
Shannon entropy `H(D)` and evaluating to `log₂ |K|` at `α = 0`. -/
noncomputable def renyiEntropy [Finite κ] (α : ℝ) (p : PMF κ) : ℝ :=
  if α = 1 then shannonEntropy p
  else Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) / (1 - α)

theorem renyiEntropy_one [Finite κ] (p : PMF κ) : renyiEntropy 1 p = shannonEntropy p := by
  simp [renyiEntropy]

theorem renyiEntropy_zero [Finite κ] (p : PMF κ) :
    renyiEntropy 0 p = Real.logb 2 (supportCard p) := by
  simp [renyiEntropy, supportCard]

theorem renyiEntropy_of_ne_one [Finite κ] {α : ℝ} (hα : α ≠ 1) (p : PMF κ) :
    renyiEntropy α p = Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) / (1 - α) := by
  simp [renyiEntropy, hα]

theorem renyiEntropy_eq_sum_univ [Fintype κ] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (p : PMF κ) :
    renyiEntropy α p = Real.logb 2 (∑ x : κ, (p x).toReal ^ α) / (1 - α) := by
  rw [renyiEntropy_of_ne_one hα1]
  congr 2
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [mem_supportFinset] at hx
  rw [(p.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, Real.zero_rpow hα0.ne']

/-- Exponential power identity `2^(ρ H_{1/(1+ρ)}(D)) = (∑ p_x^(1/(1+ρ)))^(1+ρ)` for `ρ > 0`. -/
theorem two_rpow_mul_renyiEntropy [Finite κ] (p : PMF κ) {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) ^ (ρ * renyiEntropy (1 / (1 + ρ)) p) =
      (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hne : (1 : ℝ) / (1 + ρ) ≠ 1 := by
    intro h
    have : (1 : ℝ) = 1 + ρ := by
      have := (div_eq_iff h1ρ.ne').mp h
      linarith
    linarith
  have hsum_pos : 0 < ∑ x ∈ supportFinset p, (p x).toReal ^ (1 / (1 + ρ)) :=
    Finset.sum_pos (fun x hx => Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hx) _)
      (supportFinset_nonempty p)
  have hexp : ρ * (Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / (1 + ρ))) /
      (1 - 1 / (1 + ρ))) =
      Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / (1 + ρ))) * (1 + ρ) := by
    have hsub : 1 - 1 / (1 + ρ) = ρ / (1 + ρ) := by field_simp; ring
    rw [hsub]
    field_simp
  rw [renyiEntropy_of_ne_one hne, hexp, Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos (by norm_num) hsum_pos]

/-! ### Uniformity on support and log-moment convexity -/

/-- A distribution is uniform on its support if all supported outcomes carry equal mass. -/
def IsUniformOnSupport (p : PMF κ) : Prop :=
  ∀ x ∈ p.support, ∀ y ∈ p.support, p x = p y

theorem isUniformOnSupport_iff_toReal (p : PMF κ) :
    IsUniformOnSupport p ↔ ∀ x ∈ p.support, ∀ y ∈ p.support, (p x).toReal = (p y).toReal := by
  constructor
  · intro h x hx y hy
    rw [h x hx y hy]
  · intro h x hx y hy
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top p y)).mp
      (h x hx y hy)

theorem toReal_eq_inv_supportCard_of_isUniformOnSupport [Finite κ] {p : PMF κ}
    (hu : IsUniformOnSupport p) {x : κ} (hx : x ∈ p.support) :
    (p x).toReal = (supportCard p : ℝ)⁻¹ := by
  have hsum := sum_supportFinset_toReal p
  have hconst : ∑ y ∈ supportFinset p, (p y).toReal = (supportCard p : ℝ) * (p x).toReal := by
    rw [supportCard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hu y ((mem_supportFinset p y).mp hy) x hx]
  have hpos : (supportCard p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportCard_pos p).ne'
  rw [hconst] at hsum
  exact eq_inv_of_mul_eq_one_right (by linarith)

theorem renyiEntropy_of_isUniformOnSupport [Finite κ] {p : PMF κ}
    (hu : IsUniformOnSupport p) (α : ℝ) :
    renyiEntropy α p = Real.logb 2 (supportCard p) := by
  by_cases h1 : α = 1
  · subst h1
    rw [renyiEntropy_one, shannonEntropy]
    classical
    let := Fintype.ofFinite κ
    rw [Cslib.Probability.PMF.entropy_eq_sum_surprisal]
    have hsum : ∑ a : κ, (p a).toReal * Cslib.Probability.PMF.surprisal p a =
        ∑ a ∈ supportFinset p, (p a).toReal * Real.logb 2 (supportCard p) := by
      rw [← Finset.sum_subset (Finset.subset_univ (supportFinset p))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ∈ p.support := (mem_supportFinset p a).mp ha
        rw [Cslib.Probability.PMF.surprisal, toReal_eq_inv_supportCard_of_isUniformOnSupport hu ha',
          Real.logb_inv, neg_neg]
      · intro a _ ha
        rw [mem_supportFinset] at ha
        rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul]
    rw [hsum, ← Finset.sum_mul, sum_supportFinset_toReal, one_mul]
  · rw [renyiEntropy_of_ne_one h1]
    have hKpos : (0 : ℝ) < supportCard p := Nat.cast_pos.mpr (supportCard_pos p)
    have hsum : ∑ x ∈ supportFinset p, (p x).toReal ^ α =
        (supportCard p : ℝ) ^ (1 - α) := by
      have hc : ∑ x ∈ supportFinset p, (p x).toReal ^ α =
          (supportCard p : ℝ) * ((supportCard p : ℝ)⁻¹) ^ α := by
        calc ∑ x ∈ supportFinset p, (p x).toReal ^ α
            = ∑ _x ∈ supportFinset p, ((supportCard p : ℝ)⁻¹) ^ α :=
              Finset.sum_congr rfl fun x hx => by
                rw [toReal_eq_inv_supportCard_of_isUniformOnSupport hu
                  ((mem_supportFinset p x).mp hx)]
          _ = (supportCard p : ℝ) * ((supportCard p : ℝ)⁻¹) ^ α := by
              rw [Finset.sum_const, nsmul_eq_mul, supportCard]
      rw [hc, Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (supportCard p : ℝ)]
      rw [← Real.rpow_add hKpos, sub_eq_add_neg]
    rw [hsum, Real.logb_rpow_eq_mul_logb_of_pos hKpos]
    have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp

/-- Auxiliary cumulant generating function `ψ(t) = log (∑_{x ∈ supp p} p(x)^t)`. -/
private noncomputable def logMoment [Finite κ] (p : PMF κ) (t : ℝ) : ℝ :=
  Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ t)

private theorem sum_rpow_pos [Finite κ] (p : PMF κ) (t : ℝ) :
    0 < ∑ x ∈ supportFinset p, (p x).toReal ^ t :=
  Finset.sum_pos (fun _ hx => Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hx) t)
    (supportFinset_nonempty p)

private theorem logMoment_one [Finite κ] (p : PMF κ) : logMoment p 1 = 0 := by
  simp [logMoment, sum_supportFinset_toReal]

private theorem hasDerivAt_sum_rpow [Finite κ] (p : PMF κ) (t : ℝ) :
    HasDerivAt (fun s => ∑ x ∈ supportFinset p, (p x).toReal ^ s)
      (∑ x ∈ supportFinset p, (p x).toReal ^ t * Real.log (p x).toReal) t := by
  have hterm : ∀ x ∈ supportFinset p,
      HasDerivAt (fun s => (p x).toReal ^ s) ((p x).toReal ^ t * Real.log (p x).toReal) t :=
    fun x hx => by
      simpa [mul_comm] using (hasDerivAt_id' t).const_rpow (toReal_pos_of_mem_supportFinset p hx)
  exact HasDerivAt.fun_sum hterm

private theorem hasDerivAt_sum_rpow_mul_log [Finite κ] (p : PMF κ) (t : ℝ) :
    HasDerivAt (fun s => ∑ x ∈ supportFinset p, (p x).toReal ^ s * Real.log (p x).toReal)
      (∑ x ∈ supportFinset p, (p x).toReal ^ t * (Real.log (p x).toReal) ^ 2) t := by
  have hterm : ∀ x ∈ supportFinset p,
      HasDerivAt (fun s => (p x).toReal ^ s * Real.log (p x).toReal)
        ((p x).toReal ^ t * (Real.log (p x).toReal) ^ 2) t := fun x hx => by
    have h := ((hasDerivAt_id' t).const_rpow (toReal_pos_of_mem_supportFinset p hx)).mul_const
      (Real.log (p x).toReal)
    convert h using 1
    ring
  exact HasDerivAt.fun_sum hterm

private theorem hasDerivAt_logMoment [Finite κ] (p : PMF κ) (t : ℝ) :
    HasDerivAt (logMoment p)
      ((∑ x ∈ supportFinset p, (p x).toReal ^ t * Real.log (p x).toReal) /
        (∑ x ∈ supportFinset p, (p x).toReal ^ t)) t := by
  unfold logMoment
  exact (hasDerivAt_sum_rpow p t).log (sum_rpow_pos p t).ne'

private theorem hasDerivAt_deriv_logMoment [Finite κ] (p : PMF κ) (t : ℝ) :
    HasDerivAt (deriv (logMoment p))
      (((∑ x ∈ supportFinset p, (p x).toReal ^ t) *
          (∑ x ∈ supportFinset p, (p x).toReal ^ t * (Real.log (p x).toReal) ^ 2) -
        (∑ x ∈ supportFinset p, (p x).toReal ^ t * Real.log (p x).toReal) ^ 2) /
        (∑ x ∈ supportFinset p, (p x).toReal ^ t) ^ 2) t := by
  have hderiv_eq : deriv (logMoment p) = fun s =>
      (∑ x ∈ supportFinset p, (p x).toReal ^ s * Real.log (p x).toReal) /
        (∑ x ∈ supportFinset p, (p x).toReal ^ s) :=
    funext fun s => (hasDerivAt_logMoment p s).deriv
  rw [hderiv_eq]
  have h := (hasDerivAt_sum_rpow_mul_log p t).div (hasDerivAt_sum_rpow p t) (sum_rpow_pos p t).ne'
  convert h using 1
  ring

private theorem variance_identity {ι : Type*} (s : Finset ι) (w v : ι → ℝ) :
    (∑ x ∈ s, w x) * (∑ y ∈ s, w y * (v y) ^ 2) - (∑ x ∈ s, w x * v x) ^ 2 =
      (1 / 2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, w x * w y * (v x - v y) ^ 2 := by
  have hexp : ∀ x y, w x * w y * (v x - v y) ^ 2 =
      w x * (w y * v y ^ 2) + w y * (w x * v x ^ 2) - 2 * ((w x * v x) * (w y * v y)) := by
    intro x y; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

private theorem deriv2_logMoment_nonneg [Finite κ] (p : PMF κ) (t : ℝ) :
    0 ≤ deriv (deriv (logMoment p)) t := by
  rw [(hasDerivAt_deriv_logMoment p t).deriv]
  apply div_nonneg
  · rw [variance_identity]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_)
    have hx' := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hx) t
    have hy' := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hy) t
    positivity
  · positivity

private theorem deriv2_logMoment_pos_of_not_uniform [Finite κ] {p : PMF κ}
    (hnu : ¬ IsUniformOnSupport p) (t : ℝ) :
    0 < deriv (deriv (logMoment p)) t := by
  rw [(hasDerivAt_deriv_logMoment p t).deriv]
  apply div_pos _ (pow_pos (sum_rpow_pos p t) 2)
  rw [variance_identity]
  apply mul_pos (by norm_num)
  rw [isUniformOnSupport_iff_toReal] at hnu
  push Not at hnu
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := hnu
  have hx₀' : x₀ ∈ supportFinset p := (mem_supportFinset p x₀).mpr hx₀
  have hy₀' : y₀ ∈ supportFinset p := (mem_supportFinset p y₀).mpr hy₀
  have hlog_ne : Real.log (p x₀).toReal ≠ Real.log (p y₀).toReal := fun h =>
    hne (Real.log_injOn_pos (toReal_pos_of_mem_supportFinset p hx₀')
      (toReal_pos_of_mem_supportFinset p hy₀') h)
  have hterm_pos : 0 < (p x₀).toReal ^ t * (p y₀).toReal ^ t *
      (Real.log (p x₀).toReal - Real.log (p y₀).toReal) ^ 2 := by
    have h1 := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hx₀') t
    have h2 := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hy₀') t
    have h3 : 0 < (Real.log (p x₀).toReal - Real.log (p y₀).toReal) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hlog_ne)
    positivity
  have hnonneg : ∀ x ∈ supportFinset p, ∀ y ∈ supportFinset p,
      0 ≤ (p x).toReal ^ t * (p y).toReal ^ t *
        (Real.log (p x).toReal - Real.log (p y).toReal) ^ 2 :=
    fun x hx y hy => by
      have h1 := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hx) t
      have h2 := Real.rpow_pos_of_pos (toReal_pos_of_mem_supportFinset p hy) t
      positivity
  calc (0 : ℝ) < (p x₀).toReal ^ t * (p y₀).toReal ^ t *
          (Real.log (p x₀).toReal - Real.log (p y₀).toReal) ^ 2 := hterm_pos
    _ ≤ ∑ y ∈ supportFinset p, (p x₀).toReal ^ t * (p y).toReal ^ t *
          (Real.log (p x₀).toReal - Real.log (p y).toReal) ^ 2 :=
        Finset.single_le_sum (fun y hy => hnonneg x₀ hx₀' y hy) hy₀'
    _ ≤ ∑ x ∈ supportFinset p, ∑ y ∈ supportFinset p, (p x).toReal ^ t * (p y).toReal ^ t *
          (Real.log (p x).toReal - Real.log (p y).toReal) ^ 2 :=
        Finset.single_le_sum (fun x hx => Finset.sum_nonneg fun y hy => hnonneg x hx y hy) hx₀'

private theorem convexOn_logMoment [Finite κ] (p : PMF κ) :
    ConvexOn ℝ Set.univ (logMoment p) := by
  have hdiff : Differentiable ℝ (logMoment p) :=
    fun t => (hasDerivAt_logMoment p t).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (logMoment p)) :=
    fun t => (hasDerivAt_deriv_logMoment p t).differentiableAt
  refine convexOn_of_deriv2_nonneg convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn hdiff2.differentiableOn ?_
  intro t _
  exact deriv2_logMoment_nonneg p t

private theorem strictConvexOn_logMoment_of_not_uniform [Finite κ] {p : PMF κ}
    (hnu : ¬ IsUniformOnSupport p) : StrictConvexOn ℝ Set.univ (logMoment p) := by
  have hdiff : Differentiable ℝ (logMoment p) :=
    fun t => (hasDerivAt_logMoment p t).differentiableAt
  refine strictConvexOn_of_deriv2_pos convex_univ hdiff.continuous.continuousOn ?_
  intro t _
  exact deriv2_logMoment_pos_of_not_uniform hnu t

private theorem deriv_logMoment_one [Finite κ] (p : PMF κ) :
    deriv (logMoment p) 1 = -Real.log 2 * shannonEntropy p := by
  rw [(hasDerivAt_logMoment p 1).deriv]
  simp only [Real.rpow_one, sum_supportFinset_toReal, div_one]
  classical
  let := Fintype.ofFinite κ
  rw [shannonEntropy, Cslib.Probability.PMF.entropy_eq_sum]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show ∑ x ∈ supportFinset p, (p x).toReal * Real.log (p x).toReal =
      -(∑ x : κ, Real.negMulLog (p x).toReal) by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ (supportFinset p))]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [Real.negMulLog]
    · intro x _ hx
      rw [mem_supportFinset] at hx
      simp [(p.apply_eq_zero_iff x).mpr hx, Real.negMulLog]]
  field_simp

private theorem renyiEntropy_eq_neg_slope [Finite κ] (p : PMF κ) {α : ℝ} (hα : α ≠ 1) :
    renyiEntropy α p = -slope (logMoment p) 1 α / Real.log 2 := by
  rw [renyiEntropy_of_ne_one hα, slope_def_field, logMoment_one, sub_zero, Real.logb, logMoment]
  have h1 : α - 1 = -(1 - α) := by ring
  rw [h1]
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-! ### Entropy limits (Section 2) -/

/-- Limiting value at `α → 0⁺`: `lim_{α → 0⁺} H_α(D) = log₂ |K|`. -/
theorem tendsto_renyiEntropy_zero [Finite κ] (p : PMF κ) :
    Tendsto (fun α => renyiEntropy α p) (𝓝[>] 0) (𝓝 (Real.logb 2 (supportCard p))) := by
  have hsum_diff : Differentiable ℝ (fun α : ℝ => ∑ x ∈ supportFinset p, (p x).toReal ^ α) :=
    fun t => (hasDerivAt_sum_rpow p t).differentiableAt
  have hsum_cont := hsum_diff.continuous
  have hsum0 : ∑ x ∈ supportFinset p, (p x).toReal ^ (0 : ℝ) ≠ 0 := by
    have hK : (supportCard p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (supportCard_pos p).ne'
    simpa [supportCard] using hK
  have hlog : ContinuousAt
      (fun α : ℝ => Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) 0 :=
    ((Real.continuousAt_log hsum0).comp (f := fun α : ℝ =>
      ∑ x ∈ supportFinset p, (p x).toReal ^ α) hsum_cont.continuousAt).div_const (Real.log 2)
  have hcont : ContinuousAt
      (fun α : ℝ => Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) / (1 - α)) 0 :=
    hlog.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hval : Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ (0 : ℝ)) / (1 - 0) =
      Real.logb 2 (supportCard p) := by
    simp [supportCard]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 1))] with α hα
  exact (renyiEntropy_of_ne_one hα p).symm

/-- Limiting value at `α → 1`: `lim_{α → 1} H_α(D) = H(D)`. -/
theorem tendsto_renyiEntropy_one [Finite κ] (p : PMF κ) :
    Tendsto (fun α => renyiEntropy α p) (𝓝[≠] 1) (𝓝 (shannonEntropy p)) := by
  have hd : HasDerivAt (logMoment p) (deriv (logMoment p) 1) 1 := by
    rw [(hasDerivAt_logMoment p 1).deriv]
    exact hasDerivAt_logMoment p 1
  have hslope : Tendsto (slope (logMoment p) 1) (𝓝[≠] 1) (𝓝 (deriv (logMoment p) 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hneg := hslope.neg.div_const (Real.log 2)
  have hlim : -deriv (logMoment p) 1 / Real.log 2 = shannonEntropy p := by
    rw [deriv_logMoment_one]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  rw [hlim] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (renyiEntropy_eq_neg_slope p hα).symm

/-- Limiting value at `α → ∞`: `lim_{α → ∞} H_α(D) = H_min(D)`. -/
theorem tendsto_renyiEntropy_atTop [Finite κ] (p : PMF κ) :
    Tendsto (fun α => renyiEntropy α p) atTop (𝓝 (minEntropy p)) := by
  obtain ⟨a₀, ha₀, hsur⟩ := Cslib.Probability.PMF.exists_surprisal_eq_minEntropy p
  have ha₀' : a₀ ∈ supportFinset p := (mem_supportFinset p a₀).mpr ha₀
  have hp₀ : 0 < (p a₀).toReal := toReal_pos_of_mem_supportFinset p ha₀'
  have hpmax : ∀ x ∈ supportFinset p, (p x).toReal ≤ (p a₀).toReal := fun x hx => by
    have hle : Cslib.Probability.PMF.minEntropy p ≤ Cslib.Probability.PMF.surprisal p x :=
      Cslib.Probability.PMF.minEntropy_le_surprisal p ((mem_supportFinset p x).mp hx)
    rw [← hsur, Cslib.Probability.PMF.surprisal, Cslib.Probability.PMF.surprisal, neg_le_neg_iff]
      at hle
    exact (Real.logb_le_logb (by norm_num) (toReal_pos_of_mem_supportFinset p hx) hp₀).mp hle
  have hlogp₀ : -Real.logb 2 (p a₀).toReal = minEntropy p := hsur
  -- Squeeze `H_α(p)` between `α/(α-1) H_min(p) - log₂|K|/(α-1)` and `α/(α-1) H_min(p)`.
  have hlow : Tendsto (fun α : ℝ => (α / (α - 1)) * minEntropy p -
      Real.logb 2 (supportCard p) / (α - 1)) atTop (𝓝 (minEntropy p)) := by
    have h1 : Tendsto (fun α : ℝ => α / (α - 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun α : ℝ => (1 : ℝ) + 1 / (α - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_id.atTop_add tendsto_const_nhds))
      rw [add_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
      have hne : α - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : Tendsto (fun α : ℝ => Real.logb 2 (supportCard p) / (α - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (h1.mul_const (minEntropy p)).sub h2
  have hhigh : Tendsto (fun α : ℝ => (α / (α - 1)) * minEntropy p) atTop (𝓝 (minEntropy p)) := by
    have h1 : Tendsto (fun α : ℝ => α / (α - 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun α : ℝ => (1 : ℝ) + 1 / (α - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_id.atTop_add tendsto_const_nhds))
      rw [add_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
      have hne : α - 1 ≠ 0 := by linarith
      field_simp; ring
    simpa using h1.mul_const (minEntropy p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
    have hα0 : 0 < α := by linarith
    have hα1 : α ≠ 1 := by linarith
    have hsub : 0 < α - 1 := by linarith
    rw [renyiEntropy_of_ne_one hα1]
    have hsum_le : ∑ x ∈ supportFinset p, (p x).toReal ^ α ≤
        (supportCard p : ℝ) * (p a₀).toReal ^ α := by
      calc ∑ x ∈ supportFinset p, (p x).toReal ^ α
          ≤ ∑ _x ∈ supportFinset p, (p a₀).toReal ^ α :=
            Finset.sum_le_sum fun x hx =>
              Real.rpow_le_rpow ENNReal.toReal_nonneg (hpmax x hx) hα0.le
        _ = (supportCard p : ℝ) * (p a₀).toReal ^ α := by
            rw [Finset.sum_const, nsmul_eq_mul, supportCard]
    have hlog_le : Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) ≤
        Real.logb 2 (supportCard p) + α * Real.logb 2 (p a₀).toReal := by
      have hKpos : (0 : ℝ) < supportCard p := Nat.cast_pos.mpr (supportCard_pos p)
      calc Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)
          ≤ Real.logb 2 ((supportCard p : ℝ) * (p a₀).toReal ^ α) :=
            Real.logb_le_logb_of_le (by norm_num) (sum_rpow_pos p α) hsum_le
        _ = Real.logb 2 (supportCard p) + Real.logb 2 ((p a₀).toReal ^ α) :=
            Real.logb_mul hKpos.ne' (Real.rpow_pos_of_pos hp₀ α).ne'
        _ = Real.logb 2 (supportCard p) + α * Real.logb 2 (p a₀).toReal := by
            rw [Real.logb_rpow_eq_mul_logb_of_pos hp₀]
    have hdiv : Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) / (1 - α) =
        -(Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) / (α - 1) := by
      have : 1 - α = -(α - 1) := by ring
      rw [this, div_neg, neg_div]
    rw [hdiv, ← hlogp₀]
    have hstep : -(Real.logb 2 (supportCard p) + α * Real.logb 2 (p a₀).toReal) / (α - 1) ≤
        -(Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) / (α - 1) :=
      div_le_div_of_nonneg_right (neg_le_neg hlog_le) hsub.le
    calc (α / (α - 1)) * (-Real.logb 2 (p a₀).toReal) - Real.logb 2 (supportCard p) / (α - 1)
        = -(Real.logb 2 (supportCard p) + α * Real.logb 2 (p a₀).toReal) / (α - 1) := by ring
      _ ≤ -(Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) / (α - 1) := hstep
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
    have hα1 : α ≠ 1 := by linarith
    have hsub : 0 < α - 1 := by linarith
    rw [renyiEntropy_of_ne_one hα1]
    have hsum_ge : (p a₀).toReal ^ α ≤ ∑ x ∈ supportFinset p, (p x).toReal ^ α :=
      Finset.single_le_sum (fun x hx => (Real.rpow_pos_of_pos
        (toReal_pos_of_mem_supportFinset p hx) α).le) ha₀'
    have hlog_ge : α * Real.logb 2 (p a₀).toReal ≤
        Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos hp₀]
      exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hp₀ α) hsum_ge
    have hdiv : Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α) / (1 - α) =
        -(Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) / (α - 1) := by
      have : 1 - α = -(α - 1) := by ring
      rw [this, div_neg, neg_div]
    rw [hdiv, ← hlogp₀]
    calc -(Real.logb 2 (∑ x ∈ supportFinset p, (p x).toReal ^ α)) / (α - 1)
        ≤ -(α * Real.logb 2 (p a₀).toReal) / (α - 1) :=
          div_le_div_of_nonneg_right (neg_le_neg hlog_ge) hsub.le
      _ = (α / (α - 1)) * (-Real.logb 2 (p a₀).toReal) := by ring

/-! ### Monotonicity and positivity of Rényi entropy -/

/-- Rényi entropy `α ↦ H_α(D)` is antitone on `ℝ` (in particular,
`H(D) ≤ H_{2/3}(D) ≤ H_{1/2}(D) ≤ log₂ |K|`). -/
theorem renyiEntropy_antitone [Finite κ] (p : PMF κ) : Antitone (fun α => renyiEntropy α p) := by
  have hconv := convexOn_logMoment p
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: `deriv (logMoment p) 1 ≤ slope (logMoment p) 1 β` for `1 < β`, and vice versa.
  have hle_right : ∀ {β : ℝ}, 1 < β → deriv (logMoment p) 1 ≤ slope (logMoment p) 1 β :=
    fun hβ => hconv.deriv_le_slope (Set.mem_univ 1) (Set.mem_univ _) hβ
      (hasDerivAt_logMoment p 1).differentiableAt
  have hle_left : ∀ {α : ℝ}, α < 1 → slope (logMoment p) 1 α ≤ deriv (logMoment p) 1 := by
    intro α hα
    rw [slope_comm]
    exact hconv.slope_le_deriv (Set.mem_univ α) (Set.mem_univ 1) hα
      (hasDerivAt_logMoment p 1).differentiableAt
  intro α β hαβ
  dsimp only
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact le_rfl
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropy_one, renyiEntropy_eq_neg_slope p hlt.ne']
    have h := hle_right hlt
    rw [deriv_logMoment_one] at h
    exact (div_le_iff₀ hlog2).mpr (by linarith)
  by_cases hβ1 : β = 1
  · subst hβ1
    rw [renyiEntropy_one, renyiEntropy_eq_neg_slope p hlt.ne]
    have h := hle_left hlt
    rw [deriv_logMoment_one] at h
    exact (le_div_iff₀ hlog2).mpr (by linarith)
  rw [renyiEntropy_eq_neg_slope p hα1, renyiEntropy_eq_neg_slope p hβ1]
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) hlog2.le
  simpa only [slope_def_field] using
    hconv.secant_mono (Set.mem_univ 1) (Set.mem_univ α) (Set.mem_univ β) hα1 hβ1 hlt.le

/-- For every distribution `D` that is not uniform on its support, Rényi entropy `α ↦ H_α(D)` is
strictly decreasing on `ℝ`. -/
theorem renyiEntropy_strictAnti_of_not_isUniformOnSupport [Finite κ] {p : PMF κ}
    (hnu : ¬ IsUniformOnSupport p) : StrictAnti (fun α => renyiEntropy α p) := by
  have hsconv := strictConvexOn_logMoment_of_not_uniform hnu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt_right : ∀ {β : ℝ}, 1 < β → deriv (logMoment p) 1 < slope (logMoment p) 1 β := by
    intro β hβ
    have hm : 1 < (1 + β) / 2 := by linarith
    have hm2 : (1 + β) / 2 < β := by linarith
    have h1 := hsconv.convexOn.deriv_le_slope (Set.mem_univ 1) (Set.mem_univ _) hm
      (hasDerivAt_logMoment p 1).differentiableAt
    have h2 : slope (logMoment p) 1 ((1 + β) / 2) < slope (logMoment p) 1 β := by
      simpa only [slope_def_field] using
        hsconv.secant_strict_mono (Set.mem_univ 1) (Set.mem_univ _) (Set.mem_univ β)
          hm.ne' hβ.ne' hm2
    exact h1.trans_lt h2
  have hlt_left : ∀ {α : ℝ}, α < 1 → slope (logMoment p) 1 α < deriv (logMoment p) 1 := by
    intro α hα
    have hm : α < (α + 1) / 2 := by linarith
    have hm2 : (α + 1) / 2 < 1 := by linarith
    have h1 : slope (logMoment p) 1 α < slope (logMoment p) 1 ((α + 1) / 2) := by
      simpa only [slope_def_field] using
        hsconv.secant_strict_mono (Set.mem_univ 1) (Set.mem_univ α) (Set.mem_univ _)
          hα.ne hm2.ne hm
    have h2 : slope (logMoment p) 1 ((α + 1) / 2) ≤ deriv (logMoment p) 1 := by
      rw [slope_comm]
      exact hsconv.convexOn.slope_le_deriv (Set.mem_univ _) (Set.mem_univ 1) hm2
        (hasDerivAt_logMoment p 1).differentiableAt
    exact h1.trans_le h2
  intro α β hlt
  dsimp only
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropy_one, renyiEntropy_eq_neg_slope p hlt.ne']
    have h := hlt_right hlt
    rw [deriv_logMoment_one] at h
    exact (div_lt_iff₀ hlog2).mpr (by linarith)
  by_cases hβ1 : β = 1
  · subst hβ1
    rw [renyiEntropy_one, renyiEntropy_eq_neg_slope p hlt.ne]
    have h := hlt_left hlt
    rw [deriv_logMoment_one] at h
    exact (lt_div_iff₀ hlog2).mpr (by linarith)
  rw [renyiEntropy_eq_neg_slope p hα1, renyiEntropy_eq_neg_slope p hβ1]
  refine div_lt_div_of_pos_right (neg_lt_neg ?_) hlog2
  simpa only [slope_def_field] using
    hsconv.secant_strict_mono (Set.mem_univ 1) (Set.mem_univ α) (Set.mem_univ β) hα1 hβ1 hlt

/-- For every non-uniform distribution, `H(D) < H_{2/3}(D) < H_{1/2}(D) < log₂ |K|`. -/
theorem shannon_lt_renyi_two_thirds_lt_half_lt_log_card [Finite κ] {p : PMF κ}
    (hnu : ¬ IsUniformOnSupport p) :
    shannonEntropy p < renyiEntropy (2 / 3) p ∧
      renyiEntropy (2 / 3) p < renyiEntropy (1 / 2) p ∧
      renyiEntropy (1 / 2) p < Real.logb 2 (supportCard p) := by
  have hanti := renyiEntropy_strictAnti_of_not_isUniformOnSupport hnu
  refine ⟨?_, hanti (by norm_num), ?_⟩
  · simpa [renyiEntropy_one] using hanti (by norm_num : (2 / 3 : ℝ) < 1)
  · simpa [renyiEntropy_zero] using hanti (by norm_num : (0 : ℝ) < 1 / 2)

theorem minEntropy_le_renyiEntropy [Finite κ] (p : PMF κ) (α : ℝ) :
    minEntropy p ≤ renyiEntropy α p := by
  have hlim := tendsto_renyiEntropy_atTop p
  have hev : ∀ᶠ β in atTop, renyiEntropy β p ≤ renyiEntropy α p := by
    filter_upwards [Filter.eventually_ge_atTop α] with β hβ
    exact renyiEntropy_antitone p hβ
  exact le_of_tendsto hlim hev

theorem renyiEntropy_nonneg [Finite κ] (p : PMF κ) (α : ℝ) :
    0 ≤ renyiEntropy α p :=
  (Cslib.Probability.PMF.minEntropy_nonneg p).trans (minEntropy_le_renyiEntropy p α)

theorem renyiEntropy_pos_of_one_lt_supportCard [Finite κ] {p : PMF κ}
    (hcard : 1 < supportCard p) {α : ℝ} (hα1 : α < 1) :
    0 < renyiEntropy α p := by
  classical
  rw [renyiEntropy_of_ne_one hα1.ne]
  apply div_pos _ (by linarith)
  rw [Real.logb_pos_iff (by norm_num) (sum_rpow_pos p α)]
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_supportCard_iff p).mp hcard
  have hx' : x ∈ supportFinset p := (mem_supportFinset p x).mpr hx
  have hy' : y ∈ supportFinset p := (mem_supportFinset p y).mpr hy
  have hpx_pos : 0 < (p x).toReal := toReal_pos_of_mem_supportFinset p hx'
  have hpy_pos : 0 < (p y).toReal := toReal_pos_of_mem_supportFinset p hy'
  have hpx_lt : (p x).toReal < 1 := by
    have hsum := sum_supportFinset_toReal p
    have htwo : (p x).toReal + (p y).toReal ≤ ∑ z ∈ supportFinset p, (p z).toReal := by
      rw [← Finset.sum_pair (f := fun z => (p z).toReal) hxy]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset_iff.mpr ⟨hx', Finset.singleton_subset_iff.mpr hy'⟩)
        fun _ _ _ => ENNReal.toReal_nonneg
    linarith
  have hstrict : (p x).toReal < (p x).toReal ^ α := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hpx_pos hpx_lt hα1
  have hle : ∀ z ∈ supportFinset p, (p z).toReal ≤ (p z).toReal ^ α := fun z hz => by
    have hpz_pos : 0 < (p z).toReal := toReal_pos_of_mem_supportFinset p hz
    have hpz_le : (p z).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one p z
    rcases eq_or_lt_of_le hpz_le with h1 | hlt
    · simp [h1]
    · simpa [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_gt hpz_pos hlt hα1).le
  rw [← sum_supportFinset_toReal p]
  exact Finset.sum_lt_sum hle ⟨x, hx', hstrict⟩

/-! ### Product distribution additivity -/

private theorem prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
      (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Additivity of Shannon entropy on i.i.d. product distributions `H(χ^n) = n H(χ)`. -/
theorem shannonEntropy_iid [Finite κ] (χ : PMF κ) (n : ℕ) :
    shannonEntropy (Cslib.Probability.PMF.iid χ n) = n * shannonEntropy χ := by
  rw [shannonEntropy, Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.entropy_pi,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Additivity of Rényi entropy on i.i.d. product distributions `H_α(χ^n) = n H_α(χ)`. -/
theorem renyiEntropy_iid [Finite κ] (α : ℝ) (χ : PMF κ) (n : ℕ) :
    renyiEntropy α (Cslib.Probability.PMF.iid χ n) = n * renyiEntropy α χ := by
  by_cases h1 : α = 1
  · subst h1
    simpa [renyiEntropy_one] using shannonEntropy_iid χ n
  rw [renyiEntropy_of_ne_one h1, renyiEntropy_of_ne_one h1]
  have hsum : ∑ v ∈ supportFinset (Cslib.Probability.PMF.iid χ n),
      (Cslib.Probability.PMF.iid χ n v).toReal ^ α =
      (∑ x ∈ supportFinset χ, (χ x).toReal ^ α) ^ n := by
    classical
    let := Fintype.ofFinite κ
    rw [supportFinset_iid]
    have hterm : ∀ v ∈ Fintype.piFinset (fun _ : Fin n ↦ supportFinset χ),
        (Cslib.Probability.PMF.iid χ n v).toReal ^ α =
          ∏ i : Fin n, (χ (v i)).toReal ^ α := by
      intro v _
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod,
        prod_rpow_nonneg _ _ _ (fun _ _ => ENNReal.toReal_nonneg)]
    rw [Finset.sum_congr rfl hterm]
    have hind : ∑ v ∈ Fintype.piFinset (fun _ : Fin n ↦ supportFinset χ),
        ∏ i : Fin n, (χ (v i)).toReal ^ α =
        ∑ v : Fin n → κ, ∏ i : Fin n,
          if v i ∈ supportFinset χ then (χ (v i)).toReal ^ α else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun v hv => Finset.prod_congr rfl fun i _ => ?_
        simp [Fintype.mem_piFinset.mp hv i]
      · intro v _ hv
        rw [Fintype.mem_piFinset] at hv
        push Not at hv
        obtain ⟨i, hi⟩ := hv
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hind, ← Fintype.prod_sum (fun (_ : Fin n) (x : κ) =>
      if x ∈ supportFinset χ then (χ x).toReal ^ α else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (supportFinset χ))]
    · exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hx; simp [hx]
  rw [hsum, Real.logb_pow]
  ring

/-- Additivity of min-entropy on i.i.d. product distributions `H_min(χ^n) = n H_min(χ)`. -/
theorem minEntropy_iid [Finite κ] (χ : PMF κ) (n : ℕ) :
    minEntropy (Cslib.Probability.PMF.iid χ n) = n * minEntropy χ := by
  have h1 := tendsto_renyiEntropy_atTop (Cslib.Probability.PMF.iid χ n)
  have h2 : Tendsto (fun α => renyiEntropy α (Cslib.Probability.PMF.iid χ n)) atTop
      (𝓝 (n * minEntropy χ)) := by
    simp_rw [renyiEntropy_iid]
    exact (tendsto_renyiEntropy_atTop χ).const_mul (n : ℝ)
  exact tendsto_nhds_unique h1 h2

/-! ### Decreasing-probability key enumeration (`GetKey_D`) and Arikan's Inequality -/

/-- A decreasing-probability enumeration `GetKey_D` of the finite support of `p` (0-indexed:
index `i : Fin (supportCard p)` represents the `(i + 1)`-th most likely key). -/
@[ext] structure KeyEnum [Finite κ] (p : PMF κ) where
  /-- Bijection from `Fin |K|` onto `p.support`. -/
  toEquiv : Fin (supportCard p) ≃ p.support
  /-- Keys are ordered in non-increasing order of probability. -/
  antitone_prob : ∀ i j : Fin (supportCard p), i ≤ j → p (toEquiv j).1 ≤ p (toEquiv i).1

/-- The `(i + 1)`-th largest probability mass `p_{i+1}` under a key enumeration `e`. -/
noncomputable def KeyEnum.prob [Finite κ] {p : PMF κ} (e : KeyEnum p)
    (i : Fin (supportCard p)) : ℝ :=
  (p (e.toEquiv i).1).toReal

/-- Unfolding identity for `KeyEnum.prob`. -/
theorem KeyEnum.prob_eq [Finite κ] {p : PMF κ} (e : KeyEnum p) (i : Fin (supportCard p)) :
    e.prob i = (p (e.toEquiv i).1).toReal := by
  unfold KeyEnum.prob; rfl

theorem KeyEnum.prob_pos [Finite κ] {p : PMF κ} (e : KeyEnum p) (i : Fin (supportCard p)) :
    0 < e.prob i :=
  ENNReal.toReal_pos (e.toEquiv i).2 (PMF.apply_ne_top p _)

theorem KeyEnum.prob_antitone [Finite κ] {p : PMF κ} (e : KeyEnum p) : Antitone e.prob :=
  fun _ _ hij => ENNReal.toReal_mono (PMF.apply_ne_top p _) (e.antitone_prob _ _ hij)

theorem KeyEnum.sum_prob [Finite κ] {p : PMF κ} (e : KeyEnum p) :
    ∑ i : Fin (supportCard p), e.prob i = 1 := by
  rw [← sum_supportFinset_toReal p]
  refine Finset.sum_bij (fun i _ => (e.toEquiv i).1)
    (fun i _ => (mem_supportFinset p _).mpr (e.toEquiv i).2)
    (fun i₁ _ i₂ _ h => e.toEquiv.injective (Subtype.ext h))
    (fun x hx => ⟨e.toEquiv.symm ⟨x, (mem_supportFinset p x).mp hx⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

/-- Every finite-support distribution admits a decreasing-probability enumeration `GetKey_D`. -/
theorem exists_keyEnum [Finite κ] (p : PMF κ) : Nonempty (KeyEnum p) := by
  classical
  let : Fintype p.support := Fintype.ofFinite p.support
  have hcard : Fintype.card p.support = supportCard p :=
    Fintype.card_of_subtype (supportFinset p) (mem_supportFinset p)
  let e₀ : Fin (supportCard p) ≃ p.support := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin (supportCard p) → (ℝ≥0∞)ᵒᵈ := fun i => OrderDual.toDual (p (e₀ i).1)
  let σ : Equiv.Perm (Fin (supportCard p)) := Tuple.sort f
  refine ⟨⟨σ.trans e₀, fun i j hij => ?_⟩⟩
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  exact hmono hij

/-- Two antitone permutations of the same tuple on `Fin K` take identical values pointwise. -/
private theorem antitone_comp_perm_eq {K : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin K → α} (hf : Antitone f) {σ : Equiv.Perm (Fin K)} (hσ : Antitone (f ∘ σ)) :
    ∀ i : Fin K, f (σ i) = f i := by
  classical
  intro i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub1 : (Finset.univ.filter fun j : Fin K => j ≤ i) ⊆
        Finset.univ.filter fun j : Fin K => f (σ i) < f j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hlt.trans_le (hf hj)
    have hsub2 : (Finset.univ.filter fun j : Fin K => f (σ i) < f (σ j)) ⊆
        Finset.univ.filter fun j : Fin K => j < i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      push Not at hji
      exact not_lt_of_ge (hσ hji) hj
    have heq : (Finset.univ.filter fun j : Fin K => f (σ i) < f (σ j)).card =
        (Finset.univ.filter fun j : Fin K => f (σ i) < f j).card := by
      refine Finset.card_bij (fun j _ => σ j) (fun j hj => by simpa using hj)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
    have hc1 : (Finset.univ.filter fun j : Fin K => j ≤ i).card = i.val + 1 := by
      rw [show (Finset.univ.filter fun j : Fin K => j ≤ i) = Finset.Iic i from by ext; simp]
      simp [Fin.card_Iic]
    have hc2 : (Finset.univ.filter fun j : Fin K => j < i).card = i.val := by
      rw [show (Finset.univ.filter fun j : Fin K => j < i) = Finset.Iio i from by ext; simp]
      simp [Fin.card_Iio]
    have h1 := Finset.card_le_card hsub1
    have h2 := Finset.card_le_card hsub2
    omega
  · have hsub1 : (Finset.univ.filter fun j : Fin K => j ≤ i) ⊆
        Finset.univ.filter fun j : Fin K => f i < f (σ j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hgt.trans_le (hσ hj)
    have hsub2 : (Finset.univ.filter fun j : Fin K => f i < f j) ⊆
        Finset.univ.filter fun j : Fin K => j < i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      push Not at hji
      exact not_lt_of_ge (hf hji) hj
    have heq : (Finset.univ.filter fun j : Fin K => f i < f (σ j)).card =
        (Finset.univ.filter fun j : Fin K => f i < f j).card := by
      refine Finset.card_bij (fun j _ => σ j) (fun j hj => by simpa using hj)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
    have hc1 : (Finset.univ.filter fun j : Fin K => j ≤ i).card = i.val + 1 := by
      rw [show (Finset.univ.filter fun j : Fin K => j ≤ i) = Finset.Iic i from by ext; simp]
      simp [Fin.card_Iic]
    have hc2 : (Finset.univ.filter fun j : Fin K => j < i).card = i.val := by
      rw [show (Finset.univ.filter fun j : Fin K => j < i) = Finset.Iio i from by ext; simp]
      simp [Fin.card_Iio]
    have h1 := Finset.card_le_card hsub1
    have h2 := Finset.card_le_card hsub2
    omega

/-- Any two decreasing-probability enumerations of `p` yield the exact same sorted probability
sequence `p_1 ≥ p_2 ≥ … ≥ p_{|K|}`. -/
theorem KeyEnum.prob_eq_prob [Finite κ] {p : PMF κ} (e₁ e₂ : KeyEnum p)
    (i : Fin (supportCard p)) : e₁.prob i = e₂.prob i := by
  let σ : Equiv.Perm (Fin (supportCard p)) := e₂.toEquiv.trans e₁.toEquiv.symm
  have hcomp : e₂.prob = e₁.prob ∘ σ := by
    ext j
    simp [KeyEnum.prob, σ]
  have h := antitone_comp_perm_eq e₁.prob_antitone (hcomp ▸ e₂.prob_antitone) i
  simpa [hcomp] using h.symm

/-- The `ρ`-th guessing moment `∑_{i=1}^{|K|} i^ρ p_i` of a finite-support distribution `p`,
independent of tie-breaking in `GetKey_D`. -/
noncomputable def guessingMoment [Finite κ] (p : PMF κ) (ρ : ℝ) : ℝ :=
  let e := (exists_keyEnum p).some
  ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i

theorem guessingMoment_eq_sum [Finite κ] {p : PMF κ} (e : KeyEnum p) (ρ : ℝ) :
    guessingMoment p ρ = ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i := by
  unfold guessingMoment
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [KeyEnum.prob_eq_prob _ e i]

theorem guessingMoment_ge_one [Finite κ] (p : PMF κ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 ≤ guessingMoment p ρ := by
  obtain ⟨e⟩ := exists_keyEnum p
  rw [guessingMoment_eq_sum e, ← e.sum_prob]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ^ ρ :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos i.val) hρ
  nlinarith [e.prob_pos i]

theorem one_lt_guessingMoment [Finite κ] {p : PMF κ} (hcard : 1 < supportCard p)
    {ρ : ℝ} (hρ : 0 < ρ) : 1 < guessingMoment p ρ := by
  obtain ⟨e⟩ := exists_keyEnum p
  rw [guessingMoment_eq_sum e, ← e.sum_prob]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (supportCard p))),
      e.prob i ≤ ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i := fun i _ => by
    have h1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ^ ρ :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos i.val) hρ.le
    nlinarith [e.prob_pos i]
  let i1 : Fin (supportCard p) := ⟨1, hcard⟩
  refine Finset.sum_lt_sum hle ⟨i1, Finset.mem_univ _, ?_⟩
  have h2 : (1 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) ^ ρ := by
    have : (1 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) := by norm_num [i1]
    exact Real.one_lt_rpow this hρ
  nlinarith [e.prob_pos i1]

/-- Elementary harmonic-sum bound `∑_{i=1}^K 1/i ≤ 1 + log₂ K` for `K ≥ 1`. -/
private theorem sum_inv_le_one_add_logb {K : ℕ} (hK : 0 < K) :
    ∑ i : Fin K, (((i.val + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.logb 2 K := by
  have hln : ∑ i : Fin K, (((i.val + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log K := by
    induction K with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp
      · rw [Fin.sum_univ_castSucc]
        have hih := ih hn
        simp only [Fin.val_castSucc, Fin.val_last]
        have hstep : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log (n + 1 : ℕ) - Real.log (n : ℕ) := by
          have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hn1R : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hexp : (n : ℝ) / (n + 1 : ℕ) ≤ Real.exp (-(((n + 1 : ℕ) : ℝ))⁻¹) := by
            have h1 := Real.add_one_le_exp (-(((n + 1 : ℕ) : ℝ))⁻¹)
            have h2 : (n : ℝ) / (n + 1 : ℕ) = -(((n + 1 : ℕ) : ℝ))⁻¹ + 1 := by
              push_cast; field_simp; ring
            linarith
          have hlog := Real.log_le_log (div_pos hnR hn1R) hexp
          rw [Real.log_div hnR.ne' hn1R.ne', Real.log_exp] at hlog
          linarith
        linarith
  have hlog_le : Real.log K ≤ Real.logb 2 K := by
    rw [Real.logb]
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  linarith

/-- **Lemma 2.2 (Arikan's Inequality)** (`main.tex:535-543`, `lemma:Arikan`).
For every finite-support distribution `D` and every `ρ > 0`, the `ρ`-th guessing moment satisfies
`(2^(ρ H_{1/(1+ρ)}(D))) / (1 + log₂ |K|)^ρ ≤ ∑_i i^ρ p_i ≤ 2^(ρ H_{1/(1+ρ)}(D))`. -/
theorem arikan_inequality [Finite κ] (p : PMF κ) {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) ^ (ρ * renyiEntropy (1 / (1 + ρ)) p) / (1 + Real.logb 2 (supportCard p)) ^ ρ ≤
        guessingMoment p ρ ∧
      guessingMoment p ρ ≤ (2 : ℝ) ^ (ρ * renyiEntropy (1 / (1 + ρ)) p) := by
  obtain ⟨e⟩ := exists_keyEnum p
  rw [guessingMoment_eq_sum e, two_rpow_mul_renyiEntropy p hρ]
  have h1ρ : 0 < 1 + ρ := by linarith
  have hsum_eq : ∑ x ∈ supportFinset p, (p x).toReal ^ (1 / (1 + ρ)) =
      ∑ i : Fin (supportCard p), (e.prob i) ^ (1 / (1 + ρ)) := by
    symm
    refine Finset.sum_bij (fun i _ => (e.toEquiv i).1)
      (fun i _ => (mem_supportFinset p _).mpr (e.toEquiv i).2)
      (fun i₁ _ i₂ _ h => e.toEquiv.injective (Subtype.ext h))
      (fun x hx => ⟨e.toEquiv.symm ⟨x, (mem_supportFinset p x).mp hx⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]
  set S : ℝ := ∑ i : Fin (supportCard p), (e.prob i) ^ (1 / (1 + ρ))
  have hS_pos : 0 < S := by
    have i0 : Fin (supportCard p) := ⟨0, supportCard_pos p⟩
    exact Finset.sum_pos' (fun i _ => (Real.rpow_pos_of_pos (e.prob_pos i) _).le)
      ⟨i0, Finset.mem_univ _, Real.rpow_pos_of_pos (e.prob_pos i0) _⟩
  constructor
  · -- Lower bound via Hölder's inequality with exponents `1 + ρ` and `(1 + ρ) / ρ`.
    have hconj : Real.HolderConjugate (1 + ρ) ((1 + ρ) / ρ) := by
      refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
      field_simp
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin (supportCard p) => (((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i) ^ (1 / (1 + ρ)))
      (fun i : Fin (supportCard p) => ((((i.val + 1 : ℕ) : ℝ))⁻¹) ^ (ρ / (1 + ρ))) hconj
    have hlhs : S = ∑ i : Fin (supportCard p),
        (((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i) ^ (1 / (1 + ρ)) *
          ((((i.val + 1 : ℕ) : ℝ))⁻¹) ^ (ρ / (1 + ρ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (0 : ℝ) < (i.val + 1 : ℕ) := by positivity
      have hp : 0 < e.prob i := e.prob_pos i
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hi ρ).le hp.le, ← Real.rpow_mul hi.le,
        Real.inv_rpow hi.le, ← Real.rpow_neg hi.le]
      have hcancel : (↑(i.val + 1) : ℝ) ^ (ρ * (1 / (1 + ρ))) *
          (↑(i.val + 1) : ℝ) ^ (-(ρ / (1 + ρ))) = 1 := by
        rw [← Real.rpow_add hi]
        have : ρ * (1 / (1 + ρ)) + -(ρ / (1 + ρ)) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc (e.prob i) ^ (1 / (1 + ρ))
          = 1 * (e.prob i) ^ (1 / (1 + ρ)) := (one_mul _).symm
        _ = (↑(i.val + 1) : ℝ) ^ (ρ * (1 / (1 + ρ))) * (↑(i.val + 1) : ℝ) ^ (-(ρ / (1 + ρ))) *
            (e.prob i) ^ (1 / (1 + ρ)) := by rw [hcancel]
        _ = _ := by ring
    have hterm1 : (∑ i : Fin (supportCard p),
        |(((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i) ^ (1 / (1 + ρ))| ^ (1 + ρ)) =
        ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : 0 < ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) ρ) (e.prob_pos i)
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_mul hpos.le,
        one_div_mul_cancel h1ρ.ne', Real.rpow_one]
    have hterm2 : (∑ i : Fin (supportCard p),
        |((((i.val + 1 : ℕ) : ℝ))⁻¹) ^ (ρ / (1 + ρ))| ^ ((1 + ρ) / ρ)) =
        ∑ i : Fin (supportCard p), (((i.val + 1 : ℕ) : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : (0 : ℝ) < (((i.val + 1 : ℕ) : ℝ))⁻¹ := by positivity
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_mul hpos.le]
      have hexp : (ρ / (1 + ρ)) * ((1 + ρ) / ρ) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rw [← hlhs, hterm1, hterm2] at hholder
    have hM_nonneg : 0 ≤ ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (e.prob_pos i).le
    have hH_nonneg : 0 ≤ ∑ i : Fin (supportCard p), (((i.val + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_nonneg fun i _ => by positivity
    have hpow := Real.rpow_le_rpow hS_pos.le hholder h1ρ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hM_nonneg _) (Real.rpow_nonneg hH_nonneg _),
      ← Real.rpow_mul hM_nonneg, ← Real.rpow_mul hH_nonneg,
      one_div_mul_cancel h1ρ.ne', Real.rpow_one] at hpow
    have hexp2 : 1 / ((1 + ρ) / ρ) * (1 + ρ) = ρ := by field_simp
    rw [hexp2] at hpow
    have hH_le : (∑ i : Fin (supportCard p), (((i.val + 1 : ℕ) : ℝ))⁻¹) ^ ρ ≤
        (1 + Real.logb 2 (supportCard p)) ^ ρ :=
      Real.rpow_le_rpow hH_nonneg (sum_inv_le_one_add_logb (supportCard_pos p)) hρ.le
    have hdenom_pos : 0 < (1 + Real.logb 2 (supportCard p)) ^ ρ := by
      have hlog0 : 0 ≤ Real.logb 2 (supportCard p) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_supportCard p)
      exact Real.rpow_pos_of_pos (by linarith) ρ
    rw [div_le_iff₀ hdenom_pos]
    exact hpow.trans (mul_le_mul_of_nonneg_left hH_le hM_nonneg)
  · -- Upper bound: since `p_j ≥ p_i` for `j ≤ i`, `(i+1) p_i^(1/(1+ρ)) ≤ S`.
    have hi_bound : ∀ i : Fin (supportCard p),
        ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i ≤ S ^ ρ * (e.prob i) ^ (1 / (1 + ρ)) := by
      intro i
      have hpi : 0 < e.prob i := e.prob_pos i
      have hprefix : ((i.val + 1 : ℕ) : ℝ) * (e.prob i) ^ (1 / (1 + ρ)) ≤ S := by
        have hsub : (Finset.Iic i).card = i.val + 1 := by simp [Fin.card_Iic]
        calc ((i.val + 1 : ℕ) : ℝ) * (e.prob i) ^ (1 / (1 + ρ))
            = ∑ _j ∈ Finset.Iic i, (e.prob i) ^ (1 / (1 + ρ)) := by
              rw [Finset.sum_const, hsub, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Iic i, (e.prob j) ^ (1 / (1 + ρ)) :=
              Finset.sum_le_sum fun j hj => Real.rpow_le_rpow hpi.le
                (e.prob_antitone (Finset.mem_Iic.mp hj)) (by positivity)
          _ ≤ S := Finset.sum_le_univ_sum_of_nonneg fun j =>
              (Real.rpow_pos_of_pos (e.prob_pos j) _).le
      have hdiv : ((i.val + 1 : ℕ) : ℝ) ≤ S / (e.prob i) ^ (1 / (1 + ρ)) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hpi _)).mpr hprefix
      have hrpow := Real.rpow_le_rpow (by positivity) hdiv hρ.le
      rw [Real.div_rpow hS_pos.le (Real.rpow_pos_of_pos hpi _).le, ← Real.rpow_mul hpi.le] at hrpow
      have hmul := mul_le_mul_of_nonneg_right hrpow hpi.le
      refine hmul.trans_eq ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [div_eq_iff (Real.rpow_pos_of_pos hpi _).ne', ← Real.rpow_add hpi]
      have hexp : 1 / (1 + ρ) + 1 / (1 + ρ) * ρ = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    calc ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ ρ * e.prob i
        ≤ ∑ i : Fin (supportCard p), S ^ ρ * (e.prob i) ^ (1 / (1 + ρ)) :=
          Finset.sum_le_sum fun i _ => hi_bound i
      _ = S ^ ρ * S := by rw [← Finset.mul_sum]
      _ = S ^ (1 + ρ) := by
          rw [add_comm, Real.rpow_add hS_pos, Real.rpow_one]

end Papers.arxiv_2509_06549
