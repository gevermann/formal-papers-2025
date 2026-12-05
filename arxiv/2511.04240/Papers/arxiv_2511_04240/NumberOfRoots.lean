/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04240.ExceptionalPoly
public import Papers.arxiv_2511_04240.Models

import PaperLib.Dynamics.NilfactorGowers.NarrowPrimeProgression
import PaperLib.Probability.AntiConcentration.FiniteFieldRademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2511_04240.Equidistribution
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Expected Number of Roots and Double Roots of Random Multiplicative Polynomials

This module formalizes Section 3 (`pr:exceptional`) and Section 4 (`sc:number-of-roots`,
`lm:number-exceptional`, `pr:number-roots-random-poly`) of Péter P. Varjú and Max Wenqiang Xu,
*A random polynomial with multiplicative coefficients is almost surely irreducible*
(`arXiv:2511.04240`, `Fekete_Polynomial.tex`).

## Main declarations

* `toReal_multMeasure_rademacherSum_zmod_pow_le`: Proposition `pr:exceptional`,
  the finite-field Littlewood–Offord bound $\mathbb{P}[\sum_{i \in I} X_i a^i = x] \le 129
  |I|^{-1/2}$ over an odd prime field $\mathbb{F}_q$ for $1 \le |I| \le q$ and $a \neq 0$.
* `Papers.arxiv_2511_04240.exists_card_upperPrimeSlice_ge`: Prime Number Theorem lower bound
  $|(d+1)/2 < p \le d| \ge d / (3 \log d)$ on `Papers.arxiv_2511_04240.upperPrimeSlice d` for all
  sufficiently large $d$.
* `Papers.arxiv_2511_04240.isPowerExceptional`, `Papers.arxiv_2511_04240.isPowerExceptional_def`,
  `Papers.arxiv_2511_04240.isPowerExceptional_iff`,
  `exists_card_isPowerExceptional_le`: counting residues $a \in \mathbb{F}_q$
  for which some power $a^k$ ($1 \le k \le K$) is $l$-exceptional, bounded by
  $K^2 C q^{1 / (l + 1)}$.
* `Papers.arxiv_2511_04240.exists_expected_roots_and_doubleRoots_bound`: Proposition
  `pr:number-roots-random-poly`, proving $|\mathbb{E}[B_R(q)] - 1| < d^{-1/2 + \varepsilon}$ and
  $\mathbb{E}[|\{a \in \mathbb{F}_q : R(a) = R'(a) = 0\}|] < d^{-1/2 + \varepsilon}$ uniformly
  for any `IsRandomMultSeq X` (covering both `multCoeff` and `sqfreeMultCoeff`).
* `Papers.arxiv_2511_04240.exists_expected_roots_and_doubleRoots_witness`: joint intended-domain
  non-vacuity witness showing all hypotheses of `pr:number-roots-random-poly` are simultaneously
  satisfied for every $l \ge 11$ and both multiplicative models.

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
* Section 3 (`\label{pr:exceptional}`, lines 771–784):
  `Papers.arxiv_2511_04240.toReal_multMeasure_rademacherSum_zmod_pow_le`.
* Section 4 (`\label{sc:number-of-roots}`, lines 808–966):
  - `\label{lm:number-exceptional}` (lines 865–877):
    `Papers.arxiv_2511_04240.exists_card_isPowerExceptional_le`.
  - `\label{pr:number-roots-random-poly}` (lines 821–830 and proof lines 879–966):
    `Papers.arxiv_2511_04240.exists_expected_roots_and_doubleRoots_bound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal

namespace Papers.arxiv_2511_04240

/-! ### Proposition `pr:exceptional`: Finite-Field Littlewood–Offord Bound -/

section ExceptionalRademacher

/-- **Proposition `pr:exceptional`:** for an odd prime `q`, `a : ZMod q` with `a ≠ 0`, a finite
index set `I : Finset ℕ` with `1 ≤ I.card` and `I.card ≤ q`, and any `x : ZMod q`,
`(multMeasure {ω | ∑ i ∈ I, (primeSign ω i : ZMod q) * a ^ i = x}).toReal ≤ 129 * I.card ^ (-1/2)`.
-/
theorem toReal_multMeasure_rademacherSum_zmod_pow_le
    {q : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2)
    (I : Finset ℕ) (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (x : ZMod q) :
    (multMeasure {ω : SampleSpace |
        (∑ i ∈ I, (primeSign ω i : ZMod q) * a ^ i) = x}).toReal ≤
      129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let f : (I → Bool) → ZMod q := fun ε ↦
    ∑ i : I, (if ε i then (1 : ZMod q) else -1) * a ^ (i : ℕ)
  have hset :
      {ω : SampleSpace | (∑ i ∈ I, (primeSign ω i : ZMod q) * a ^ i) = x} =
        {ω : SampleSpace | f (fun p ↦ ω p.1) = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsum : (∑ i ∈ I, (primeSign ω i : ZMod q) * a ^ i) = f (fun p ↦ ω p.1) := by
      dsimp only [f]
      rw [← Finset.sum_coe_sort I (fun i ↦ (primeSign ω i : ZMod q) * a ^ i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hω : ω i.1 = true <;> simp [hω]
    rw [hsum]
  rw [hset]
  refine toReal_multMeasure_eq_le_of_fiber_card_le I f (fun _ ↦ x)
    (fun z ↦ by by_cases hz : x = z <;> simp [hz]) (fun _ ↦ rfl) (fun z ↦ ?_)
  have h6 := card_filter_rademacherSum_zmod_pow_le hq_odd I hI_pos hI_le ha z
  have hnonneg : 0 ≤ (I.card : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  exact h6.trans (by linarith)

end ExceptionalRademacher

/-! ### Prime Lower Bound on `upperPrimeSlice` -/

section UpperPrimeSliceDensity

private lemma mem_upperPrimeSlice_iff {d p : ℕ} :
    p ∈ upperPrimeSlice d ↔ (d + 1) / 2 + 1 ≤ p ∧ p ≤ d ∧ Nat.Prime p := by
  change p ∈ (Finset.Icc ((d + 1) / 2 + 1) d).filter Nat.Prime ↔ _
  simp [Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma card_primesLE_rat_eq (n : ℕ) :
    (TauCeti.primesLE ℚ (n : ℝ)).card = ((Finset.Icc 1 n).filter Nat.Prime).card := by
  refine Finset.card_bij (fun v _ ↦ Rat.HeightOneSpectrum.natGenerator v) ?_ ?_ ?_
  · intro v hv
    rw [TauCeti.mem_normLE, Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    have hp := Rat.HeightOneSpectrum.prime_natGenerator v
    have hle : Rat.HeightOneSpectrum.natGenerator v ≤ n := by exact_mod_cast hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩
  · intro v₁ _ v₂ _ h
    have hpe : Rat.HeightOneSpectrum.primesEquiv v₁ = Rat.HeightOneSpectrum.primesEquiv v₂ :=
      Subtype.ext h
    exact Rat.HeightOneSpectrum.primesEquiv.injective hpe
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp.2⟩
    have hv_gen : Rat.HeightOneSpectrum.natGenerator v = p :=
      congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp.2⟩)
    refine ⟨v, ?_, hv_gen⟩
    rw [TauCeti.mem_normLE, Rat.HeightOneSpectrum.absNorm_asIdeal, hv_gen]
    exact_mod_cast hp.1.2

private lemma primeCount_rat_univ_eq (n : ℕ) :
    TauCeti.primeCount ℚ Set.univ (n : ℝ) = (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
  rw [TauCeti.primeCount_eq_card]
  simp [card_primesLE_rat_eq]

private lemma card_upperPrimeSlice_real_eq (d : ℕ) :
    ((upperPrimeSlice d).card : ℝ) =
      TauCeti.primeCount ℚ Set.univ (d : ℝ) -
        TauCeti.primeCount ℚ Set.univ (((d + 1) / 2 : ℕ) : ℝ) := by
  rw [primeCount_rat_univ_eq d, primeCount_rat_univ_eq ((d + 1) / 2)]
  have hsub : (Finset.Icc 1 ((d + 1) / 2)).filter Nat.Prime ⊆
      (Finset.Icc 1 d).filter Nat.Prime := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
  have hsdiff :
      ((Finset.Icc 1 d).filter Nat.Prime) \ ((Finset.Icc 1 ((d + 1) / 2)).filter Nat.Prime) =
        upperPrimeSlice d := by
    ext p
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc,
      mem_upperPrimeSlice_iff]
    exact ⟨fun ⟨⟨⟨_, hpd⟩, hp⟩, hn⟩ ↦ ⟨by by_contra; exact hn ⟨⟨hp.one_le, by omega⟩, hp⟩,
      hpd, hp⟩, fun ⟨hlo, hpd, hp⟩ ↦ ⟨⟨⟨hp.one_le, hpd⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩⟩
  have hnat : ((Finset.Icc 1 ((d + 1) / 2)).filter Nat.Prime).card + (upperPrimeSlice d).card =
      ((Finset.Icc 1 d).filter Nat.Prime).card := by
    rw [add_comm, ← hsdiff, Finset.card_sdiff_add_card_eq_card hsub]
  have hcast : (((Finset.Icc 1 ((d + 1) / 2)).filter Nat.Prime).card : ℝ) +
      ((upperPrimeSlice d).card : ℝ) = (((Finset.Icc 1 d).filter Nat.Prime).card : ℝ) :=
    mod_cast hnat
  linarith

/-- For all sufficiently large `d`, `upperPrimeSlice d` (the primes in `((d + 1) / 2, d]`) has
cardinality at least `d / (3 * Real.log d)`. -/
theorem exists_card_upperPrimeSlice_ge :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      (d : ℝ) / (3 * Real.log (d : ℝ)) ≤ ((upperPrimeSlice d).card : ℝ) := by
  have hbound := (TauCeti.primeCount_univ_isEquivalent_div_log ℚ).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 20)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨X₁, hX₁⟩ := hbound
  let d₀ : ℕ := max (max 4 100) (max (2 ^ 20) (2 * Nat.ceil (max X₁ 2)))
  refine ⟨d₀, le_trans (by norm_num : 4 ≤ 4) (by simp [d₀]), fun d hd ↦ ?_⟩
  have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (by simp [d₀]) hd
  have hd20 : (2 : ℝ) ^ 20 ≤ (d : ℝ) := by exact_mod_cast le_trans (by simp [d₀]) hd
  have hhalf_ge_X : max X₁ 2 ≤ ((d : ℝ) + 1) / 2 := by
    have hdX : 2 * (Nat.ceil (max X₁ 2) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_trans (by simp [d₀]) hd
    linarith [Nat.le_ceil (max X₁ 2)]
  have hhalf_ge_X₁ : X₁ ≤ ((d : ℝ) + 1) / 2 := (le_max_left X₁ 2).trans hhalf_ge_X
  have hhalf_ge_2 : (2 : ℝ) ≤ ((d : ℝ) + 1) / 2 := (le_max_right X₁ 2).trans hhalf_ge_X
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlog_half_pos : 0 < Real.log (((d : ℝ) + 1) / 2) := Real.log_pos (by linarith)
  have hlo_bound : (19 / 20 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) ≤
      TauCeti.primeCount ℚ Set.univ (d : ℝ) := by
    have hbd := hX₁ (d : ℝ) (hhalf_ge_X₁.trans (by linarith))
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by positivity) hlog_d_pos.le), abs_sub_le_iff] at hbd
    linarith
  have hhi_bound : TauCeti.primeCount ℚ Set.univ (((d : ℝ) + 1) / 2) ≤
      (21 / 20 : ℝ) * ((((d : ℝ) + 1) / 2) / Real.log (((d : ℝ) + 1) / 2)) := by
    have hbd := hX₁ (((d : ℝ) + 1) / 2) hhalf_ge_X₁
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by positivity) hlog_half_pos.le), abs_sub_le_iff] at hbd
    linarith
  have hmono : TauCeti.primeCount ℚ Set.univ (((d + 1) / 2 : ℕ) : ℝ) ≤
      TauCeti.primeCount ℚ Set.univ (((d : ℝ) + 1) / 2) := by
    refine TauCeti.primeCount_mono Set.univ ?_
    have hmul : (2 : ℝ) * (((d + 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_le (d + 1) 2
    linarith
  have hlog_cmp : (19 / 20 : ℝ) * Real.log (d : ℝ) ≤ Real.log (((d : ℝ) + 1) / 2) := by
    have hlog20 : 20 * Real.log 2 ≤ Real.log (d : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hd20
    have hhalf_mono : Real.log ((d : ℝ) / 2) ≤ Real.log (((d : ℝ) + 1) / 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (by positivity) (by norm_num)] at hhalf_mono; linarith
  have hfrac_cmp : (((d : ℝ) + 1) / 2) / Real.log (((d : ℝ) + 1) / 2) ≤
      ((101 / 200 : ℝ) * (d : ℝ)) / ((19 / 20 : ℝ) * Real.log (d : ℝ)) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_cmp
  have hsub_le : TauCeti.primeCount ℚ Set.univ (((d + 1) / 2 : ℕ) : ℝ) ≤
      (2121 / 3800 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by
    calc TauCeti.primeCount ℚ Set.univ (((d + 1) / 2 : ℕ) : ℝ)
        ≤ TauCeti.primeCount ℚ Set.univ (((d : ℝ) + 1) / 2) := hmono
      _ ≤ (21 / 20 : ℝ) * ((((d : ℝ) + 1) / 2) / Real.log (((d : ℝ) + 1) / 2)) := hhi_bound
      _ ≤ (21 / 20 : ℝ) * (((101 / 200 : ℝ) * (d : ℝ)) / ((19 / 20 : ℝ) * Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac_cmp (by norm_num)
      _ = (2121 / 3800 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by ring
  rw [card_upperPrimeSlice_real_eq]
  have hq_pos : 0 ≤ (d : ℝ) / Real.log (d : ℝ) := by positivity
  calc (d : ℝ) / (3 * Real.log (d : ℝ))
      = (1 / 3 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by ring
    _ ≤ (19 / 20 - 2121 / 3800 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hq_pos
    _ ≤ TauCeti.primeCount ℚ Set.univ (d : ℝ) -
          TauCeti.primeCount ℚ Set.univ (((d + 1) / 2 : ℕ) : ℝ) := by linarith

end UpperPrimeSliceDensity

/-! ### Counting `K`-Power-Exceptional Residues -/

section PowerExceptionalCounting

/-- A residue `a : ZMod q` is `(l, K)`-power-exceptional if some power `a ^ k` with `1 ≤ k ≤ K`
is `l`-exceptional in the sense of `Papers.arxiv_2511_04240.IsExceptionalResidue`. -/
def isPowerExceptional (l K q : ℕ) (a : ZMod q) : Prop :=
  ∃ k ∈ Finset.Icc 1 K, IsExceptionalResidue l q (a ^ k)

/-- Definitional unfolding of `Papers.arxiv_2511_04240.isPowerExceptional`. -/
theorem isPowerExceptional_def (l K q : ℕ) (a : ZMod q) :
    isPowerExceptional l K q a =
      (∃ k ∈ Finset.Icc 1 K, IsExceptionalResidue l q (a ^ k)) :=
  rfl

/-- Characterization of `Papers.arxiv_2511_04240.isPowerExceptional`. -/
@[simp, grind =]
theorem isPowerExceptional_iff {l K q : ℕ} {a : ZMod q} :
    isPowerExceptional l K q a ↔
      ∃ k ∈ Finset.Icc 1 K, IsExceptionalResidue l q (a ^ k) :=
  Iff.rfl

private lemma card_filter_pow_eq_le {q : ℕ} [Fact (Nat.Prime q)] {k : ℕ} (hk : 1 ≤ k)
    (b : ZMod q) :
    (Finset.univ.filter fun a : ZMod q ↦ a ^ k = b).card ≤ k := by
  classical
  let P : (ZMod q)[X] := Polynomial.X ^ k - Polynomial.C b
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : (ZMod q)[X] ↦ f.coeff k) h0
    have hk_ne : k ≠ 0 := by omega
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_C, hk_ne, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hP_deg : P.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le k) (by simp))
  have hsub : (Finset.univ.filter fun a : ZMod q ↦ a ^ k = b) ⊆ P.roots.toFinset := fun a ha ↦ by
    rw [Finset.mem_filter] at ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by simp [P, ha.2]))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))

/-- **Counting `K`-power-exceptional residues (`lm:number-exceptional`):** for every `l : ℕ`,
there exists `C > 0` such that for every prime `q` and every `K : ℕ`, the number of residues
`a : ZMod q` satisfying `isPowerExceptional l K q a` is at most
`K ^ 2 * C * q ^ (1 / (l + 1))`. -/
theorem exists_card_isPowerExceptional_le (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q K : ℕ) [Fact (Nat.Prime q)]
      [DecidablePred (isPowerExceptional l K q)],
        ((Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a).card : ℝ) ≤
          (K : ℝ) ^ 2 * C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_card_exceptionalResidues_le l
  refine ⟨C, hC_pos, fun q K _ _ ↦ ?_⟩
  classical
  let E₀ : Finset (ZMod q) := Finset.univ.filter fun b : ZMod q ↦ IsExceptionalResidue l q b
  have hsub :
      (Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a) ⊆
        (Finset.Icc 1 K).biUnion fun k ↦
          E₀.biUnion fun b ↦ Finset.univ.filter fun a : ZMod q ↦ a ^ k = b := by
    intro a ha
    rw [Finset.mem_filter, isPowerExceptional_iff] at ha
    obtain ⟨k, hk, hbk⟩ := ha.2
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨a ^ k, by simp [E₀, hbk], by simp⟩⟩
  have hcard_nat :
      (Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a).card ≤ K ^ 2 * E₀.card := by
    calc (Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a).card
        ≤ ((Finset.Icc 1 K).biUnion fun k ↦
            E₀.biUnion fun b ↦ Finset.univ.filter fun a : ZMod q ↦ a ^ k = b).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ b ∈ E₀,
            (Finset.univ.filter fun a : ZMod q ↦ a ^ k = b).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, ∑ _b ∈ E₀, K := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [Finset.mem_Icc] at hk
          exact (card_filter_pow_eq_le hk.1 b).trans hk.2
      _ = K ^ 2 * E₀.card := by
          simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          rw [show K + 1 - 1 = K by omega]; ring
  have hE₀ : (E₀.card : ℝ) ≤ C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by simpa [E₀] using hC q
  calc ((Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a).card : ℝ)
      ≤ ((K ^ 2 * E₀.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (K : ℝ) ^ 2 * (E₀.card : ℝ) := by push_cast; ring
    _ ≤ (K : ℝ) ^ 2 * (C * (q : ℝ) ^ (1 / ((l : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hE₀ (by positivity)
    _ = (K : ℝ) ^ 2 * C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by ring

end PowerExceptionalCounting

/-! ### Proposition `pr:number-roots-random-poly`: Expected Roots and Double Roots -/

section ExpectedRoots

private lemma measurableSet_fin_eval (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {q : ℕ} (d : ℕ) (F : (Fin (d + 1) → ℤ) → ZMod q) (x : ZMod q) :
    MeasurableSet {ω : SampleSpace | F (fun n : Fin (d + 1) ↦ X ω (n + 1)) = x} := by
  classical
  have hUnion : F ⁻¹' {x} = ⋃ v ∈ F ⁻¹' {x}, ({v} : Set (Fin (d + 1) → ℤ)) := by ext v; simp
  have hF_meas : MeasurableSet (F ⁻¹' {x}) := by
    rw [hUnion]
    refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
    have hpi : ({v} : Set (Fin (d + 1) → ℤ)) = Set.univ.pi (fun i ↦ ({v i} : Set ℤ)) := by
      ext w; simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (v i)
  exact hF_meas.preimage (Measurable.of_eval fun i ↦ IsRandomMultSeq.measurable (i.1 + 1))

private lemma measurableSet_eval_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (q d : ℕ) (a x : ZMod q) :
    MeasurableSet {ω : SampleSpace |
      (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = x} := by
  let F : (Fin (d + 1) → ℤ) → ZMod q := fun v ↦
    ∑ n : Fin (d + 1), (v n : ZMod q) * a ^ (n : ℕ)
  have hset : {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = x} =
      {ω : SampleSpace | F (fun n : Fin (d + 1) ↦ X ω (n + 1)) = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hdeg : (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).natDegree <
        d + 1 :=
      (Polynomial.natDegree_map_le.trans (natDegree_randShiftPoly_le X d ω)).trans_lt
        (Nat.lt_succ_self d)
    have hev : (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a =
        F (fun n : Fin (d + 1) ↦ X ω (n + 1)) := by
      rw [Polynomial.eval_eq_sum_range' hdeg]
      dsimp only [F]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (X ω (n + 1) : ZMod q) * a ^ n) (d + 1)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp [Polynomial.coeff_map, randShiftPoly_coeff, hnd]
    rw [hev]
  rw [hset]
  exact measurableSet_fin_eval X d F x

private lemma measurableSet_deriv_eval_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (q d : ℕ) (a x : ZMod q) :
    MeasurableSet {ω : SampleSpace |
      (Polynomial.map (Int.castRingHom (ZMod q))
        (randShiftPoly X d ω)).derivative.eval a = x} := by
  let F : (Fin (d + 1) → ℤ) → ZMod q := fun v ↦
    ∑ n : Fin d, (v ⟨n.1 + 1, by omega⟩ : ZMod q) * ((n.1 + 1 : ℕ) : ZMod q) * a ^ n.1
  have hset : {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = x} =
      {ω : SampleSpace | F (fun n : Fin (d + 1) ↦ X ω (n + 1)) = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hdeg : (Polynomial.map (Int.castRingHom (ZMod q))
        (randShiftPoly X d ω)).derivative.natDegree < d + 1 :=
      (((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)).trans
        (Polynomial.natDegree_map_le.trans (natDegree_randShiftPoly_le X d ω))).trans_lt
        (Nat.lt_succ_self d)
    have hev : (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a =
        F (fun n : Fin (d + 1) ↦ X ω (n + 1)) := by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ]
      have hlast : (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.coeff d * a ^ d = 0 := by
        simp [Polynomial.coeff_derivative, Polynomial.coeff_map, randShiftPoly_coeff]
      rw [hlast, add_zero]
      dsimp only [F]
      rw [Fin.sum_univ_eq_sum_range
        (fun n ↦ (X ω (n + 2) : ZMod q) * ((n + 1 : ℕ) : ZMod q) * a ^ n) d]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnd : n + 1 ≤ d := Finset.mem_range.mp hn
      simp [Polynomial.coeff_derivative, Polynomial.coeff_map, randShiftPoly_coeff, hnd]
    rw [hev]
  rw [hset]
  exact measurableSet_fin_eval X d F x

private lemma integral_card_filter_eq_sum_toReal {q : ℕ} [NeZero q]
    (P : SampleSpace → ZMod q → Prop) [∀ ω, DecidablePred (P ω)]
    (hmeas : ∀ a : ZMod q, MeasurableSet {ω : SampleSpace | P ω a}) :
    (∫ ω, ((Finset.univ.filter fun a : ZMod q ↦ P ω a).card : ℝ) ∂multMeasure) =
      ∑ a : ZMod q, (multMeasure {ω : SampleSpace | P ω a}).toReal := by
  have hfun : (fun ω : SampleSpace ↦ ((Finset.univ.filter fun a : ZMod q ↦ P ω a).card : ℝ)) =
      fun ω ↦ ∑ a : ZMod q, ({ω' : SampleSpace | P ω' a}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : P ω a <;> simp [h]
  rw [hfun, integral_finsetSum (μ := multMeasure) (Finset.univ : Finset (ZMod q))
    (fun a _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator (hmeas a), setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma toReal_multMeasure_randShiftPoly_eval_zero_le
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {q d : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) (hq_gt : d < q) (hd : 4 ≤ d)
    (hslice_ge : (d : ℝ) / (3 * Real.log (d : ℝ)) ≤ ((upperPrimeSlice d).card : ℝ))
    (a : ZMod q) :
    (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal ≤
      1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  rcases eq_or_ne a 0 with rfl | ha
  · have hzero : {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).eval (0 : ZMod q) = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero, randShiftPoly_eval_zero, map_one]
      exact one_ne_zero
    rw [hzero, measure_empty, ENNReal.toReal_zero]; positivity
  · have hslice_pos : 1 ≤ (upperPrimeSlice d).card :=
      Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hslice_ge)
    have hslice_le : (upperPrimeSlice d).card ≤ q := by
      have hsub : upperPrimeSlice d ⊆ Finset.Icc 1 d := fun p hp ↦ by
        rw [mem_upperPrimeSlice_iff] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.2.one_le, hp.2.1⟩
      exact (Finset.card_le_card hsub).trans (by simpa using hq_gt.le)
    have hpt : (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal ≤
        6 * ((upperPrimeSlice d).card : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine toReal_multMeasure_randShiftPoly_eval_le X q d a (fun z ↦ ?_) 0
      have hfilt :
          (Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
              (upperPrimeJetFun d a ε).1 = z) =
            (Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
              (∑ p : upperPrimeSlice d, (if ε p then (1 : ZMod q) else -1) * a ^ (p.1 - 1)) =
                z) := by
        ext ε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fst_upperPrimeJetFun]
        have hsum : (∑ p : upperPrimeSlice d, (if ε p then (1 : ℤ) else -1) • a ^ (p.1 - 1)) =
            ∑ p : upperPrimeSlice d, (if ε p then (1 : ZMod q) else -1) * a ^ (p.1 - 1) :=
          Finset.sum_congr rfl fun p _ ↦ by cases ε p <;> simp
        rw [hsum]
      rw [hfilt]
      exact card_filter_rademacherSum_zmod_le hq_odd (upperPrimeSlice d) hslice_pos hslice_le
        (fun p ↦ a ^ (p - 1)) (fun _ _ ↦ pow_ne_zero _ ha) z
    have hrpow_le : ((upperPrimeSlice d).card : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((d : ℝ) / (3 * Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hslice_ge (by norm_num)
    have hrpow_eq : ((d : ℝ) / (3 * Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt 3 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsqrt3 : (3 : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt 3 := by rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [Real.rpow_neg (by positivity), one_div, ← Real.inv_rpow (by positivity), inv_div,
        Real.div_rpow (by positivity) hd_pos.le, Real.mul_rpow (by norm_num) hlog_pos.le,
        hsqrt3, div_eq_mul_inv, Real.rpow_neg hd_pos.le]
    have hsqrt_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc (multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal
        ≤ 6 * ((upperPrimeSlice d).card : ℝ) ^ (-(1 / 2 : ℝ)) := hpt
      _ ≤ 6 * ((d : ℝ) / (3 * Real.log (d : ℝ))) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ = (6 * Real.sqrt 3) * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hrpow_eq]; ring
      _ ≤ 1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr; linarith

private lemma exists_nat_threshold_log_rpow_mul_rpow_neg_lt (A α η : ℝ)
    (hα : 0 < α) (hη : 0 < η) :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → (Real.log (d : ℝ)) ^ A * (d : ℝ) ^ (-α) < η := by
  by_cases hA : A ≤ 0
  · refine ⟨max 3 (Nat.ceil (η ^ (-1 / α)) + 1), le_max_left _ _, fun d hd ↦ ?_⟩
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_left _ _).trans hd
    have hlog1 : 1 ≤ Real.log (d : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hd3
    have hd_gt : η ^ (-1 / α) < (d : ℝ) := by
      have : (Nat.ceil (η ^ (-1 / α)) : ℝ) + 1 ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
      linarith [Nat.le_ceil (η ^ (-1 / α))]
    have hrpow_lt : (d : ℝ) ^ (-α) < η := by
      have hneg := Real.rpow_lt_rpow_of_neg (by positivity) hd_gt (neg_lt_zero.mpr hα)
      rwa [← Real.rpow_mul hη.le, show (-1 / α) * (-α) = 1 by field_simp, Real.rpow_one] at hneg
    calc (Real.log (d : ℝ)) ^ A * (d : ℝ) ^ (-α)
        ≤ 1 * (d : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hlog1 hA) (by positivity)
      _ < η := by linarith
  · push Not at hA
    let β : ℝ := α / (2 * A); have hβ : 0 < β := by positivity
    let C : ℝ := (1 / β) ^ A; have hC : 0 < C := by positivity
    refine ⟨max 3 (Nat.ceil ((C / η) ^ (2 / α)) + 1), le_max_left _ _, fun d hd ↦ ?_⟩
    have hd3 : 3 ≤ d := (le_max_left _ _).trans hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 ≤ Real.log (d : ℝ) := (Real.log_pos (by exact_mod_cast (by omega : 1 < d))).le
    have hlog_le : Real.log (d : ℝ) ≤ (1 / β) * (d : ℝ) ^ β := by
      have h1 : β * Real.log (d : ℝ) = Real.log ((d : ℝ) ^ β) := (Real.log_rpow hd_pos β).symm
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos β)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hβ]; linarith
    have hlog_pow : (Real.log (d : ℝ)) ^ A ≤ C * (d : ℝ) ^ (α / 2) := by
      have hpow := Real.rpow_le_rpow hlog_pos hlog_le hA.le
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd_pos.le,
        show β * A = α / 2 by dsimp [β]; field_simp] at hpow
    have hd_gt : (C / η) ^ (2 / α) < (d : ℝ) := by
      have : (Nat.ceil ((C / η) ^ (2 / α)) : ℝ) + 1 ≤ d := by
        exact_mod_cast (le_max_right _ _).trans hd
      linarith [Nat.le_ceil ((C / η) ^ (2 / α))]
    have hrpow_lt : (d : ℝ) ^ (-α / 2) < η / C := by
      have hneg := Real.rpow_lt_rpow_of_neg (by positivity) hd_gt (show -α / 2 < 0 by linarith)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / α) * (-α / 2) = -1 by field_simp, Real.rpow_neg_one, inv_div] at hneg
    calc (Real.log (d : ℝ)) ^ A * (d : ℝ) ^ (-α)
        ≤ (C * (d : ℝ) ^ (α / 2)) * (d : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right hlog_pow (by positivity)
      _ = C * (d : ℝ) ^ (-α / 2) := by rw [mul_assoc, ← Real.rpow_add hd_pos]; congr 2; ring
      _ < C * (η / C) := mul_lt_mul_of_pos_left hrpow_lt hC
      _ = η := mul_div_cancel₀ η hC.ne'

private lemma unexceptional_eval0_and_double_bounds
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {q d : ℕ} [Fact (Nat.Prime q)] {a : ZMod q}
    (hunif : ∀ x₁ x₂ : ZMod q,
      |(multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = x₁ ∧
          (Polynomial.map (Int.castRingHom (ZMod q))
            (randShiftPoly X d ω)).derivative.eval a = x₂}).toReal -
        (1 / ((q : ℝ) ^ 2))| < (q : ℝ) ^ (-10 : ℤ)) :
    |(multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal -
      1 / (q : ℝ)| < (q : ℝ) ^ (-9 : ℤ) ∧
    (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = 0}).toReal ≤ 2 / (q : ℝ) ^ 2 := by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  let ev : ZMod q → Set SampleSpace := fun x₂ ↦ {ω : SampleSpace |
    (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
    (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).derivative.eval a = x₂}
  have hdisj_ev : {ω : SampleSpace |
      (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0} =
      ⋃ x₂ ∈ (Finset.univ : Finset (ZMod q)), ev x₂ := by ext ω; simp [ev]
  have hprob_sum : (multMeasure {ω : SampleSpace |
      (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal =
      ∑ x₂ : ZMod q, (multMeasure (ev x₂)).toReal := by
    rw [hdisj_ev, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    · intro x₂ _ y₂ _ hxy; rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hxy (h1.2.symm.trans h2.2)
    · intro x₂ _; exact (measurableSet_eval_randShiftPoly X q d a 0).inter
        (measurableSet_deriv_eval_randShiftPoly X q d a x₂)
  have hsum_inv : ∑ _x₂ : ZMod q, (1 / (q : ℝ) ^ 2) = 1 / (q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp
  refine ⟨?_, ?_⟩
  · rw [hprob_sum, ← hsum_inv, ← Finset.sum_sub_distrib]
    calc |∑ x₂ : ZMod q, ((multMeasure (ev x₂)).toReal - 1 / (q : ℝ) ^ 2)|
        ≤ ∑ x₂ : ZMod q, |(multMeasure (ev x₂)).toReal - 1 / (q : ℝ) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _x₂ : ZMod q, (q : ℝ) ^ (-10 : ℤ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x₂ _ ↦ hunif 0 x₂
      _ = (q : ℝ) ^ (-9 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
            show (-9 : ℤ) = 1 + (-10 : ℤ) by norm_num, zpow_add₀ hq_pos.ne', zpow_one]
  · have hbd := (abs_sub_le_iff.mp (hunif 0 0).le).1
    have hq10_le : (q : ℝ) ^ (-10 : ℤ) ≤ 1 / (q : ℝ) ^ 2 := by
      have hq2 : (q : ℝ) ^ (-2 : ℤ) = 1 / (q : ℝ) ^ 2 := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, one_div]
      exact hq2 ▸ zpow_le_zpow_right₀ (by exact_mod_cast hq_prime.one_lt.le) (by norm_num)
    have h2q : 1 / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2 = 2 / (q : ℝ) ^ 2 := by ring
    linarith

private lemma exceptional_roots_sum_lt
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {l q d : ℕ} [Fact (Nat.Prime q)] {C₁ M₁ M₂ ε : ℝ}
    (hq_odd : q ≠ 2) (hdq : d < q) (hd16 : 16 ≤ d) (hl3 : 3 ≤ l)
    (hinv_l_lt : (1 : ℝ) / (l : ℝ) < ε)
    (hlog_q_le_eps : Real.log (q : ℝ) ≤ (l : ℝ) * ε * Real.log (d : ℝ))
    (hslice_ge : (d : ℝ) / (3 * Real.log (d : ℝ)) ≤ ((upperPrimeSlice d).card : ℝ))
    (hM₁_eq : M₁ = 1000 * M₂) (hM₂_pos : 0 < M₂)
    (hlog_dE : (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
      (d : ℝ) ^ (-(1 / ((l : ℝ) * ((l : ℝ) + 1)))) < 1 / (2 * M₁))
    {E : Finset (ZMod q)}
    (hE_card : (E.card : ℝ) ≤ M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) *
      (q : ℝ) ^ (1 / ((l : ℝ) + 1))) :
    ∑ a ∈ E, (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal <
      (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  have hq_prime : Nat.Prime q := Fact.out
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hq_rpow_le : (q : ℝ) ^ (1 / ((l : ℝ) + 1)) ≤
      (d : ℝ) ^ ((l : ℝ) / ((l : ℝ) + 1) * ε) := by
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hd_pos, Real.exp_le_exp]
    calc Real.log (q : ℝ) * (1 / ((l : ℝ) + 1))
        ≤ ((l : ℝ) * ε * Real.log (d : ℝ)) * (1 / ((l : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hlog_q_le_eps (by positivity)
      _ = Real.log (d : ℝ) * ((l : ℝ) / ((l : ℝ) + 1) * ε) := by ring
  have hd_eps_gap : (d : ℝ) ^ ((l : ℝ) / ((l : ℝ) + 1) * ε) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (d : ℝ) ^ (-1 / ((l : ℝ) * ((l : ℝ) + 1))) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
    refine Real.rpow_le_rpow_of_exponent_le hd1.le ?_
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    rw [show (l : ℝ) / ((l : ℝ) + 1) * ε + -(1 / 2 : ℝ) =
        (-ε / ((l : ℝ) + 1)) + (-(1 / 2 : ℝ) + ε) by field_simp; ring]
    have hneg_le : -ε / ((l : ℝ) + 1) ≤ -1 / ((l : ℝ) * ((l : ℝ) + 1)) := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((l : ℝ) + 1)
          = (1 / (l : ℝ)) * ((l : ℝ) * ((l : ℝ) + 1)) := by
            have hl_ne : (l : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ ε * ((l : ℝ) * ((l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hinv_l_lt.le (by positivity)
    linarith
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₁_log : M₁ * (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
      (d : ℝ) ^ (-1 / ((l : ℝ) * ((l : ℝ) + 1))) < 1 / 2 := by
    calc M₁ * (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) * (d : ℝ) ^ (-1 / ((l : ℝ) * ((l : ℝ) + 1)))
        = M₁ * ((Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
            (d : ℝ) ^ (-(1 / ((l : ℝ) * ((l : ℝ) + 1))))) := by rw [neg_div]; ring
      _ < M₁ * (1 / (2 * M₁)) := mul_lt_mul_of_pos_left hlog_dE hM₁_pos
      _ = 1 / 2 := by have hne : M₁ ≠ 0 := hM₁_pos.ne'; field_simp
  have hlog_add : (Real.log (d : ℝ)) ^ (2 * C₁) * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) =
      (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) := (Real.rpow_add hlog_d_pos _ _).symm
  calc ∑ a ∈ E, (multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal
      ≤ ∑ _a ∈ E, 1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦
          toReal_multMeasure_randShiftPoly_eval_zero_le X hq_odd hdq (by omega) hslice_ge a
    _ = (E.card : ℝ) * (1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (q : ℝ) ^ (1 / ((l : ℝ) + 1))) *
          (1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hE_card (by positivity)
    _ ≤ (M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ ((l : ℝ) / ((l : ℝ) + 1) * ε)) *
          (1000 * (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = M₁ * (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
          ((d : ℝ) ^ ((l : ℝ) / ((l : ℝ) + 1) * ε) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [hM₁_eq, ← hlog_add]; ring
    _ ≤ M₁ * (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
          ((d : ℝ) ^ (-1 / ((l : ℝ) * ((l : ℝ) + 1))) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left hd_eps_gap (by positivity)
    _ = (M₁ * (Real.log (d : ℝ)) ^ (2 * C₁ + 1 / 2) *
          (d : ℝ) ^ (-1 / ((l : ℝ) * ((l : ℝ) + 1)))) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by ring
    _ < (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
        mul_lt_mul_of_pos_right hM₁_log (by positivity)

private lemma roots_err_lt_of_bounds
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {l q d : ℕ} [Fact (Nat.Prime q)] {C₁ M₂ ε : ℝ}
    (hdq : d < q) (hd16 : 16 ≤ d) (hl3 : 3 ≤ l) (hε_pos : 0 < ε) (hM₂_pos : 0 < M₂)
    (hlog_dE2 : (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / (4 * M₂))
    {U E : Finset (ZMod q)}
    (hpart : ∀ g : ZMod q → ℝ, ∑ a : ZMod q, g a = ∑ a ∈ U, g a + ∑ a ∈ E, g a)
    (hU_card_le : (U.card : ℝ) ≤ (q : ℝ))
    (hU_eval0 : ∀ a ∈ U,
      |(multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal -
        1 / (q : ℝ)| < (q : ℝ) ^ (-9 : ℤ))
    (hE_card : (E.card : ℝ) ≤ M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) *
      (q : ℝ) ^ (1 / ((l : ℝ) + 1)))
    (hE_sum : ∑ a ∈ E, (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal <
      (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε)) :
    |(∫ ω, ((Finset.univ.filter fun a : ZMod q ↦
        ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0).card : ℝ)
        ∂multMeasure) - 1| < (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  let pr : ZMod q → ℝ := fun a ↦ (multMeasure {ω : SampleSpace |
    (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal
  have hq_prime : Nat.Prime q := Fact.out
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hpow_le : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
  have h_roots_int := integral_card_filter_eq_sum_toReal
    (fun ω a ↦ ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0)
    (measurableSet_eval_randShiftPoly X q d · 0)
  have h_one : (1 : ℝ) = ∑ _a : ZMod q, (1 / (q : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp
  have hU_err : |∑ a ∈ U, (pr a - 1 / (q : ℝ))| < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    have hq8 : (q : ℝ) ^ (-8 : ℤ) ≤ (d : ℝ) ^ (-8 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_nonpos hd_pos (by exact_mod_cast hdq.le) (by norm_num)
    have h4 : (4 : ℝ) ^ (-15 / 2 : ℝ) < 1 / 4 := by
      rw [show (-15 / 2 : ℝ) = -1 + (-13 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_neg_one]
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4)
        (by norm_num : (-13 / 2 : ℝ) < 0)]
    have h15 : (d : ℝ) ^ (-15 / 2 : ℝ) < 1 / 4 :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast (by omega : 4 ≤ d) : (4 : ℝ) ≤ d) (by norm_num)) h4
    have hd8 : (d : ℝ) ^ (-8 : ℤ) < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      calc (d : ℝ) ^ (-8 : ℤ) = (d : ℝ) ^ (-15 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_intCast, ← Real.rpow_add hd_pos]; norm_num
        _ < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right h15 (by positivity)
        _ ≤ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    calc |∑ a ∈ U, (pr a - 1 / (q : ℝ))|
        ≤ ∑ a ∈ U, |pr a - 1 / (q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ U, (q : ℝ) ^ (-9 : ℤ) := Finset.sum_le_sum fun a ha ↦ (hU_eval0 a ha).le
      _ = (U.card : ℝ) * (q : ℝ) ^ (-9 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (q : ℝ) ^ (-9 : ℤ) := mul_le_mul_of_nonneg_right hU_card_le (by positivity)
      _ = (q : ℝ) ^ (-8 : ℤ) := by
          rw [show (-8 : ℤ) = 1 + (-9 : ℤ) by norm_num, zpow_add₀ hq_pos.ne', zpow_one]
      _ ≤ (d : ℝ) ^ (-8 : ℤ) := hq8
      _ < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := hd8
  have hE_q_err : |∑ _a ∈ E, (1 / (q : ℝ))| < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_const, nsmul_eq_mul]
    have hq_exp : (q : ℝ) ^ (1 / ((l : ℝ) + 1)) * (1 / (q : ℝ)) ≤ (d : ℝ) ^ (-3 / 4 : ℝ) := by
      have h1 : (q : ℝ) ^ (1 / ((l : ℝ) + 1)) * (1 / (q : ℝ)) =
          (q : ℝ) ^ (-(l : ℝ) / ((l : ℝ) + 1)) := by
        conv_lhs => rhs; rw [one_div, ← Real.rpow_neg_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]; congr 1
        have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have hle_exp : -(l : ℝ) / ((l : ℝ) + 1) ≤ -3 / 4 := by
        have hl3R : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      calc (q : ℝ) ^ (1 / ((l : ℝ) + 1)) * (1 / (q : ℝ))
          = (q : ℝ) ^ (-(l : ℝ) / ((l : ℝ) + 1)) := h1
        _ ≤ (q : ℝ) ^ (-3 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq_prime.one_lt.le) hle_exp
        _ ≤ (d : ℝ) ^ (-3 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hd_pos (by exact_mod_cast hdq.le) (by norm_num)
    have hM₂_lt : M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-1 / 4 : ℝ) < 1 / 4 := by
      calc M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-1 / 4 : ℝ)
          = M₂ * ((Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [neg_div]; ring
        _ < M₂ * (1 / (4 * M₂)) := mul_lt_mul_of_pos_left hlog_dE2 hM₂_pos
        _ = 1 / 4 := by have hne : M₂ ≠ 0 := hM₂_pos.ne'; field_simp
    calc (E.card : ℝ) * (1 / (q : ℝ))
        ≤ (M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (q : ℝ) ^ (1 / ((l : ℝ) + 1))) *
            (1 / (q : ℝ)) := mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) *
            ((q : ℝ) ^ (1 / ((l : ℝ) + 1)) * (1 / (q : ℝ))) := by ring
      _ ≤ M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hq_exp (by positivity)
      _ = (M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (d : ℝ) ^ (-1 / 4 : ℝ)) *
            (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [show (d : ℝ) ^ (-3 / 4 : ℝ) = (d : ℝ) ^ (-1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) by
            rw [← Real.rpow_add hd_pos]; norm_num]; ring
      _ < (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right hM₂_lt (by positivity)
      _ ≤ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have hE_abs : |∑ a ∈ E, pr a| < (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]; exact hE_sum
  rw [h_roots_int]
  change |∑ a : ZMod q, pr a - 1| < _
  conv_lhs => rw [h_one, hpart, hpart (fun _ ↦ 1 / (q : ℝ))]
  let S₁ := ∑ a ∈ U, (pr a - 1 / (q : ℝ))
  let S₂ := ∑ a ∈ E, pr a
  let S₃ := ∑ _a ∈ E, (1 / (q : ℝ))
  rw [show (∑ a ∈ U, pr a + S₂) - (∑ _a ∈ U, (1 / (q : ℝ)) + S₃) = S₁ + S₂ - S₃ by
    dsimp [S₁]; rw [Finset.sum_sub_distrib]; ring]
  have htri : |S₁ + S₂ - S₃| ≤ |S₁| + |S₂| + |S₃| :=
    (abs_sub (S₁ + S₂) S₃).trans (by linarith [abs_add_le S₁ S₂])
  linarith

private lemma doubleRoots_lt_of_bounds
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {q d : ℕ} [Fact (Nat.Prime q)] {ε : ℝ} (hdq : d < q) (hd16 : 16 ≤ d) (hε_pos : 0 < ε)
    {U E : Finset (ZMod q)}
    (hpart : ∀ g : ZMod q → ℝ, ∑ a : ZMod q, g a = ∑ a ∈ U, g a + ∑ a ∈ E, g a)
    (hU_card_le : (U.card : ℝ) ≤ (q : ℝ))
    (hU_double : ∀ a ∈ U,
      (multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
          (Polynomial.map (Int.castRingHom (ZMod q))
            (randShiftPoly X d ω)).derivative.eval a = 0}).toReal ≤ 2 / (q : ℝ) ^ 2)
    (hE_double : ∑ a ∈ E, (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = 0}).toReal <
      (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε)) :
    (∫ ω, ((Finset.univ.filter fun a : ZMod q ↦
        ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0 ∧
        ((randShiftPoly X d ω).derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card : ℝ)
        ∂multMeasure) < (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  have hq_prime : Nat.Prime q := Fact.out
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have h_double_int :
      (∫ ω, ((Finset.univ.filter fun a : ZMod q ↦
          ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0 ∧
          ((randShiftPoly X d ω).derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card : ℝ)
          ∂multMeasure) =
        ∑ a : ZMod q, (multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
          (Polynomial.map (Int.castRingHom (ZMod q))
            (randShiftPoly X d ω)).derivative.eval a = 0}).toReal := by
    simp only [← Polynomial.derivative_map]
    exact integral_card_filter_eq_sum_toReal
      (fun ω a ↦ ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0 ∧
        ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).derivative.eval a = 0)
      fun a ↦ (measurableSet_eval_randShiftPoly X q d a 0).inter
        (measurableSet_deriv_eval_randShiftPoly X q d a 0)
  have h_two_div_q : 2 / (q : ℝ) < (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    have hd_sqrt : 4 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ^ 2 ≤ d))
    have h_mul : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add hd_pos]; norm_num
    have h2d : 2 / (d : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hd_pos.le, ← one_div, div_le_iff₀ hd_pos]
      have h_rhs : (1 / 2 : ℝ) * (1 / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) =
          (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← h_mul]
        have hpos : (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
        field_simp
      linarith
    have hq_lt : 2 / (q : ℝ) < 2 / (d : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) hd_pos (by exact_mod_cast hdq)
    have hpow_le : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
    linarith
  have hU_sum : ∑ a ∈ U, (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = 0}).toReal ≤ 2 / (q : ℝ) := by
    calc ∑ a ∈ U, _ ≤ ∑ _a ∈ U, 2 / (q : ℝ) ^ 2 := Finset.sum_le_sum hU_double
      _ = (U.card : ℝ) * (2 / (q : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hU_card_le (by positivity)
      _ = 2 / (q : ℝ) := by field_simp
  rw [h_double_int, hpart]
  linarith

private lemma exists_narrow_prime_ap_for_slice
    {l q d : ℕ} [Fact (Nat.Prime q)] {C₁ : ℝ}
    (hd16 : 16 ≤ d) (hl11 : 11 ≤ l)
    (hlog_q_lt : 10 * Real.log (q : ℝ) < (l : ℝ) * Real.log (d : ℝ))
    (hslice_ge : (d : ℝ) / (3 * Real.log (d : ℝ)) ≤ ((upperPrimeSlice d).card : ℝ))
    (hlog_ap : Real.log (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) < 7 / (360 * (l : ℝ) ^ 3))
    (hap : ∀ (m : ℕ) (I : Finset ℕ), (∀ p ∈ I, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
      (1 / 10 : ℝ) * (d : ℝ) / Real.log (d : ℝ) + (m : ℝ) * ((3 * l ^ 3 : ℕ) : ℝ) < (I.card : ℝ) →
      ∃ P : Fin m → ℕ × ℕ,
        (∀ i : Fin m, Nat.IsNarrowArithProg I (3 * l ^ 3)
          (C₁ * (Real.log (d : ℝ)) ^ C₁) (P i).1 (P i).2) ∧
        Pairwise fun i j ↦ Disjoint
          (Nat.arithProgFinset (P i).1 (P i).2 (3 * l ^ 3))
          (Nat.arithProgFinset (P j).1 (P j).2 (3 * l ^ 3))) :
    let m : ℕ := Nat.ceil ((q : ℝ) ^ (5 / ((l : ℝ) + 1)))
    let K : ℕ := ⌊C₁ * (Real.log (d : ℝ)) ^ C₁⌋₊
    1 ≤ K ∧ (K : ℝ) ≤ C₁ * (Real.log (d : ℝ)) ^ C₁ ∧
      (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ) ∧
      ∃ P : Fin m → ℕ × ℕ,
        (∀ t : Fin m, 1 ≤ (P t).2 ∧ (P t).2 ≤ K ∧
          ∀ j < 3 * l ^ 3, (P t).1 + j * (P t).2 ∈ upperPrimeSlice d) ∧
        Pairwise fun s t ↦ Disjoint
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2)
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2) := by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hq_exp_lt_sqrt : (q : ℝ) ^ (5 / ((l : ℝ) + 1)) < (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hd_pos, Real.exp_lt_exp]
    have h5l : (5 : ℝ) / ((l : ℝ) + 1) < (5 : ℝ) / (l : ℝ) := by gcongr; linarith
    calc Real.log (q : ℝ) * (5 / ((l : ℝ) + 1))
        ≤ Real.log (q : ℝ) * (5 / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left h5l.le (Real.log_pos (by exact_mod_cast hq_prime.one_lt)).le
      _ < (((l : ℝ) / 10) * Real.log (d : ℝ)) * (5 / (l : ℝ)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = Real.log (d : ℝ) * (1 / 2 : ℝ) := by
          have hl0 : (l : ℝ) ≠ 0 := by positivity
          field_simp; ring
  let m : ℕ := Nat.ceil ((q : ℝ) ^ (5 / ((l : ℝ) + 1)))
  have hm_le_two_sqrt : (m : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hm_lt : (m : ℝ) < (d : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      linarith [hq_exp_lt_sqrt,
        Nat.ceil_lt_add_one (Real.rpow_nonneg hq_pos.le (5 / ((l : ℝ) + 1)))]
    linarith [Real.one_le_rpow hd1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hslice_sub : ∀ p ∈ upperPrimeSlice d, p ∈ Finset.Icc 1 d ∧ Nat.Prime p := fun p hp ↦ by
    rw [mem_upperPrimeSlice_iff] at hp; exact ⟨Finset.mem_Icc.mpr ⟨hp.2.2.one_le, hp.2.1⟩, hp.2.2⟩
  have hslice_ap_cond :
      (1 / 10 : ℝ) * (d : ℝ) / Real.log (d : ℝ) + (m : ℝ) * ((3 * l ^ 3 : ℕ) : ℝ) <
        ((upperPrimeSlice d).card : ℝ) := by
    have hmL : (m : ℝ) * ((3 * l ^ 3 : ℕ) : ℝ) ≤ 6 * (l : ℝ) ^ 3 * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show ((3 * l ^ 3 : ℕ) : ℝ) = 3 * (l : ℝ) ^ 3 by push_cast; ring]
      nlinarith [show (0 : ℝ) ≤ 3 * (l : ℝ) ^ 3 by positivity]
    have hsqrt_div : 6 * (l : ℝ) ^ 3 * (d : ℝ) ^ (1 / 2 : ℝ) <
        (7 / 30 : ℝ) * (d : ℝ) / Real.log (d : ℝ) := by
      rw [lt_div_iff₀ hlog_d_pos]
      have hmul := mul_lt_mul_of_pos_left hlog_ap (show (0 : ℝ) < 6 * (l : ℝ) ^ 3 by positivity)
      have hl_ne : (l : ℝ) ≠ 0 := by positivity
      rw [show (6 * (l : ℝ) ^ 3) * (7 / (360 * (l : ℝ) ^ 3)) = 7 / 60 by
        field_simp; norm_num] at hmul
      have hmul_d := mul_lt_mul_of_pos_right hmul hd_pos
      have hpow_d : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; norm_num
      calc 6 * (l : ℝ) ^ 3 * (d : ℝ) ^ (1 / 2 : ℝ) * Real.log (d : ℝ)
          = 6 * (l : ℝ) ^ 3 * (Real.log (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) := by
            rw [← hpow_d]; ring
        _ < (7 / 60 : ℝ) * (d : ℝ) := hmul_d
        _ < (7 / 30 : ℝ) * (d : ℝ) := by linarith
    calc (1 / 10 : ℝ) * (d : ℝ) / Real.log (d : ℝ) + (m : ℝ) * ((3 * l ^ 3 : ℕ) : ℝ)
        < (1 / 10 : ℝ) * (d : ℝ) / Real.log (d : ℝ) + (7 / 30 : ℝ) * (d : ℝ) / Real.log (d : ℝ) :=
          by linarith
      _ = (d : ℝ) / (3 * Real.log (d : ℝ)) := by ring
      _ ≤ ((upperPrimeSlice d).card : ℝ) := hslice_ge
  obtain ⟨P, hPap, hPdisj⟩ := hap m (upperPrimeSlice d) hslice_sub hslice_ap_cond
  let i0 : Fin m := ⟨0, Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hq_pos _)⟩
  refine ⟨le_trans (hPap i0).pos_step (Nat.le_floor (hPap i0).step_lt.le),
    Nat.floor_le ((Nat.cast_nonneg (P i0).2).trans (hPap i0).step_lt.le), Nat.le_ceil _, P,
    fun t ↦ ⟨(hPap t).pos_step, Nat.le_floor (hPap t).step_lt.le, fun j hj ↦ (hPap t).mem hj⟩,
    fun s t hst ↦ by simpa [Nat.arithProgFinset_def] using hPdisj hst⟩

/-- **Proposition `pr:number-roots-random-poly`:** for any random multiplicative sequence
`[IsRandomMultSeq X]` and any integer `l ≥ 1`, there exist thresholds `d₀, q₀ ≥ 2` (depending only
on `l`) such that for every `ε ∈ (0, 1 / 10)`, every odd prime `q ≥ q₀`, and every `d ≥ d₀` with
`d < q` and `ε⁻¹ * (log q / log d) ≤ l`, the expected number of distinct roots of
`R(x) = P_{d+1}(x)/x` in `F_q` is within `d ^ (-1/2 + ε)` of `1`, and the expected number of
double roots of `R` in `F_q` is strictly less than `d ^ (-1/2 + ε)`. -/
theorem exists_expected_roots_and_doubleRoots_bound
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (l : ℕ) (hl : 1 ≤ l) :
    ∃ d₀ q₀ : ℕ, 2 ≤ d₀ ∧ 2 ≤ q₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
        ∀ (q : ℕ) [Fact (Nat.Prime q)] (d : ℕ),
          q ≠ 2 → q₀ ≤ q → d₀ ≤ d → d < q →
          ε⁻¹ * (Real.log (q : ℝ) / Real.log (d : ℝ)) ≤ (l : ℝ) →
          |((∫ ω, ((Finset.univ.filter fun a : ZMod q ↦
              ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0).card : ℝ)
              ∂multMeasure) - 1)| < (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ∧
          (∫ ω, ((Finset.univ.filter fun a : ZMod q ↦
              ((randShiftPoly X d ω).map (Int.castRingHom (ZMod q))).eval a = 0 ∧
              ((randShiftPoly X d ω).derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card :
              ℝ) ∂multMeasure) < (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  by_cases hl11 : 11 ≤ l
  · obtain ⟨q₁, _, hq₁⟩ :=
      exists_prime_threshold_upperPrimeJetFun_equidistribution l (by omega)
    obtain ⟨C₁, _, d₁, _, hd₁⟩ :=
      Nat.exists_disjoint_narrow_prime_ap_finset (3 * l ^ 3) (1 / 10) (by norm_num)
    obtain ⟨d_prime, _, hd_prime⟩ := exists_card_upperPrimeSlice_ge
    obtain ⟨C₂, _, hC₂⟩ := exists_card_isPowerExceptional_le l
    obtain ⟨d_ap, _, hd_ap⟩ := exists_nat_threshold_log_rpow_mul_rpow_neg_lt
      (1 : ℝ) (1 / 2 : ℝ) (7 / (360 * (l : ℝ) ^ 3)) (by positivity) (by positivity)
    let M₂ : ℝ := C₁ ^ 2 * C₂; let M₁ : ℝ := 1000 * M₂
    obtain ⟨d_E, _, hd_E⟩ := exists_nat_threshold_log_rpow_mul_rpow_neg_lt
      (2 * C₁ + 1 / 2) (1 / ((l : ℝ) * ((l : ℝ) + 1))) (1 / (2 * M₁))
      (by positivity) (by positivity)
    obtain ⟨d_E2, _, hd_E2⟩ := exists_nat_threshold_log_rpow_mul_rpow_neg_lt
      (2 * C₁) (1 / 4 : ℝ) (1 / (4 * M₂)) (by positivity) (by positivity)
    let d₀ : ℕ := max (max 16 (max d₁ d_prime)) (max d_ap (max d_E d_E2))
    refine ⟨d₀, max 2 q₁, le_trans (by norm_num : 2 ≤ 16) (by simp [d₀]), le_max_left 2 q₁, ?_⟩
    intro ε hε_pos hε_lt q hq d hq_odd hq_ge hd_ge hdq hε_le
    classical
    have hd16 : 16 ≤ d := le_trans (by simp [d₀]) hd_ge
    have hdd₁ : d₁ ≤ d := le_trans (by simp [d₀]) hd_ge
    have hddp : d_prime ≤ d := le_trans (by simp [d₀]) hd_ge
    have hdd_ap : d_ap ≤ d := le_trans (by simp [d₀]) hd_ge
    have hdd_E : d_E ≤ d := le_trans (by simp [d₀]) hd_ge
    have hdd_E2 : d_E2 ≤ d := le_trans (by simp [d₀]) hd_ge
    have hqq₁ : q₁ ≤ q := (le_max_right 2 q₁).trans hq_ge
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
    have hlog_ratio_gt : 1 < Real.log (q : ℝ) / Real.log (d : ℝ) :=
      (one_lt_div hlog_d_pos).mpr (Real.log_lt_log hd_pos (by exact_mod_cast hdq))
    have hinv_l_lt : (1 : ℝ) / (l : ℝ) < ε := by
      have h1 := mul_lt_mul_of_pos_left hlog_ratio_gt (inv_pos.mpr hε_pos)
      rw [one_div, inv_lt_comm₀ (by positivity) hε_pos]; linarith
    have hlog_q_lt : 10 * Real.log (q : ℝ) < (l : ℝ) * Real.log (d : ℝ) := by
      have h10_lt : (10 : ℝ) < ε⁻¹ := by rw [← one_div, lt_div_iff₀ hε_pos]; linarith
      have h3 : 10 * (Real.log (q : ℝ) / Real.log (d : ℝ)) < (l : ℝ) :=
        (mul_lt_mul_of_pos_right h10_lt (by positivity)).trans_le hε_le
      rwa [mul_div_assoc', div_lt_iff₀ hlog_d_pos] at h3
    have hlog_q_le_eps : Real.log (q : ℝ) ≤ (l : ℝ) * ε * Real.log (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hε_le hε_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul, div_le_iff₀ hlog_d_pos] at h1
      linarith
    have hslice_ge := hd_prime d hddp
    obtain ⟨hK_pos, hK_real_le, hm_ge, P, hP_ok, hP_disj⟩ :=
      exists_narrow_prime_ap_for_slice hd16 hl11 hlog_q_lt hslice_ge
        (by simpa using hd_ap d hdd_ap) (hd₁ d hdd₁)
    let m : ℕ := Nat.ceil ((q : ℝ) ^ (5 / ((l : ℝ) + 1)))
    let K : ℕ := ⌊C₁ * (Real.log (d : ℝ)) ^ C₁⌋₊
    let U : Finset (ZMod q) := Finset.univ.filter fun a : ZMod q ↦ ¬ isPowerExceptional l K q a
    let E : Finset (ZMod q) := Finset.univ.filter fun a : ZMod q ↦ isPowerExceptional l K q a
    have hU_bounds : ∀ a ∈ U,
        |(multMeasure {ω : SampleSpace |
            (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0}).toReal -
          1 / (q : ℝ)| < (q : ℝ) ^ (-9 : ℤ) ∧
        (multMeasure {ω : SampleSpace |
            (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
            (Polynomial.map (Int.castRingHom (ZMod q))
              (randShiftPoly X d ω)).derivative.eval a = 0}).toReal ≤ 2 / (q : ℝ) ^ 2 := by
      intro a haU; rw [Finset.mem_filter, isPowerExceptional_iff] at haU
      refine unexceptional_eval0_and_double_bounds X fun x₁ x₂ ↦
        abs_toReal_multMeasure_randShiftPoly_jet_sub_lt X q d a (fun z ↦
          hq₁ q hqq₁ d (by omega) K hK_pos a (fun k hk hbad ↦ haU.2 ⟨k, hk, hbad⟩)
            m hm_ge P hP_ok hP_disj z) x₁ x₂
    have hE_card : (E.card : ℝ) ≤ M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) *
        (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
      have hK_sq : (K : ℝ) ^ 2 ≤ C₁ ^ 2 * (Real.log (d : ℝ)) ^ (2 * C₁) := by
        calc (K : ℝ) ^ 2 ≤ (C₁ * (Real.log (d : ℝ)) ^ C₁) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg K) hK_real_le 2
          _ = C₁ ^ 2 * (Real.log (d : ℝ)) ^ (2 * C₁) := by
              rw [mul_pow]; congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_d_pos.le]; congr 1; push_cast; ring
      calc (E.card : ℝ) ≤ (K : ℝ) ^ 2 * C₂ * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
            simpa [E] using hC₂ q K
        _ ≤ (C₁ ^ 2 * (Real.log (d : ℝ)) ^ (2 * C₁)) * C₂ * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
            gcongr
        _ = M₂ * (Real.log (d : ℝ)) ^ (2 * C₁) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
            dsimp [M₂]; ring
    have hE_sum_roots := exceptional_roots_sum_lt X hq_odd hdq hd16 (by omega) hinv_l_lt
      hlog_q_le_eps hslice_ge rfl (by positivity : 0 < M₂) (hd_E d hdd_E) hE_card
    have hE_sum_double : ∑ a ∈ E, (multMeasure {ω : SampleSpace |
          (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = 0 ∧
          (Polynomial.map (Int.castRingHom (ZMod q))
            (randShiftPoly X d ω)).derivative.eval a = 0}).toReal <
        (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      lt_of_le_of_lt (Finset.sum_le_sum fun a _ ↦
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ h ↦ h.1))) hE_sum_roots
    have hpart : ∀ g : ZMod q → ℝ, ∑ a : ZMod q, g a = ∑ a ∈ U, g a + ∑ a ∈ E, g a := fun g ↦
      (Finset.sum_filter_not_add_sum_filter Finset.univ
        (fun a : ZMod q ↦ isPowerExceptional l K q a) g).symm
    have hU_card_le : (U.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])
    exact ⟨roots_err_lt_of_bounds X hdq hd16 (by omega) hε_pos (by positivity : 0 < M₂)
        (hd_E2 d hdd_E2) hpart hU_card_le (fun a ha ↦ (hU_bounds a ha).1) hE_card hE_sum_roots,
      doubleRoots_lt_of_bounds X hdq hd16 hε_pos hpart hU_card_le
        (fun a ha ↦ (hU_bounds a ha).2) hE_sum_double⟩
  · refine ⟨2, 2, le_rfl, le_rfl, fun ε hε_pos hε_lt q _ d _ _ hd_ge hdq hε_le ↦ ?_⟩
    exfalso
    have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hlog_ratio_gt : 1 < Real.log (q : ℝ) / Real.log (d : ℝ) :=
      (one_lt_div hlog_d_pos).mpr (Real.log_lt_log (by positivity) (by exact_mod_cast hdq))
    have h10_lt : (10 : ℝ) < ε⁻¹ := by rw [← one_div, lt_div_iff₀ hε_pos]; linarith
    have hl_gt : (10 : ℝ) < (l : ℝ) := by
      nlinarith [mul_lt_mul' h10_lt.le hlog_ratio_gt (by positivity) (by positivity)]
    exact absurd (by exact_mod_cast hl_gt : 10 < l) hl11

end ExpectedRoots

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for `exists_expected_roots_and_doubleRoots_bound`:
for every `l ≥ 11`, any thresholds `d₀, q₀` admit `ε ∈ (0, 1 / 10)`, an odd prime `q ≥ q₀`, and
`d ≥ d₀` with `d < q` and `ε⁻¹ * (log q / log d) ≤ l`, simultaneously satisfying all hypotheses of
`pr:number-roots-random-poly` for both `multCoeff` and `sqfreeMultCoeff`. -/
theorem exists_expected_roots_and_doubleRoots_witness (l d₀ q₀ : ℕ) (hl : 11 ≤ l) :
    ∃ (ε : ℝ), 0 < ε ∧ ε < 1 / 10 ∧
      ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (d : ℕ),
        q ≠ 2 ∧ q₀ ≤ q ∧ d₀ ≤ d ∧ d < q ∧
        ε⁻¹ * (Real.log (q : ℝ) / Real.log (d : ℝ)) ≤ (l : ℝ) := by
  let d : ℕ := max d₀ (max q₀ (2 ^ 25))
  have hd2 : 2 ^ 25 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨q, hq_prime, hdq, hq2d⟩ := Nat.exists_prime_lt_and_le_two_mul d (by positivity)
  refine ⟨2 / 21, by norm_num, by norm_num, q, ⟨hq_prime⟩, d, by omega,
    ((le_max_left q₀ (2 ^ 25)).trans (le_max_right _ _)).trans hdq.le, le_max_left _ _, hdq, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hlog_d_ge : 25 * Real.log 2 ≤ Real.log (d : ℝ) := by
    simpa [Real.log_pow] using
      Real.log_le_log (by positivity) (by exact_mod_cast hd2 : (2 : ℝ) ^ 25 ≤ d)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := lt_of_lt_of_le (by positivity) hlog_d_ge
  have hlog_q_le : Real.log (q : ℝ) ≤ Real.log 2 + Real.log (d : ℝ) :=
    (Real.log_le_log (by exact_mod_cast hq_prime.pos) (by exact_mod_cast hq2d)).trans_eq
      (Real.log_mul (by norm_num) hd_pos.ne')
  have hratio : Real.log (q : ℝ) / Real.log (d : ℝ) ≤ 26 / 25 := by
    rw [div_le_iff₀ hlog_d_pos]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  calc (2 / 21 : ℝ)⁻¹ * (Real.log (q : ℝ) / Real.log (d : ℝ))
      ≤ (21 / 2 : ℝ) * (26 / 25 : ℝ) := by norm_num; linarith
    _ ≤ 11 := by norm_num
    _ ≤ (l : ℝ) := by exact_mod_cast hl

end NonVacuityWitness

end Papers.arxiv_2511_04240

end
