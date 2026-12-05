module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2507_20141.Defs
public import Papers.arxiv_2507_20141.ErrataPoly
public import TauCeti.FieldTheory.Minpoly.Primitive

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2507_20141.Errata
import Papers.arxiv_2507_20141.ErrataRoots
import TauCeti.NumberTheory.Height.Absolute

/-!
# Counterexample to Literal `\eqref{disc-inequality}` and Literal Corollary 1

This module combines the degree-$71519$ polynomial `corOnePolyPert` and archimedean upper bounds
from `ErrataPoly.lean` with the $5$-adic root classification `fiveAdic_root_structure` from
`ErrataRoots.lean` to disprove both the literal discriminant inequality `\eqref{disc-inequality}`
(`p-adic.tex` lines 450 and 502) and the literal `inLocalFieldSet` statement of Corollary
`\ref{corollary 1}` (`p-adic.tex` lines 232–237) in Anup B. Dixit and Sushant Kala,
*A $p$-adic criterion for Lehmer's conjecture* (`arXiv:2507.20141`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_20141.not_disc_inequality_inLocalFieldSet` and
  `Papers.arxiv_2507_20141.not_disc_inequality_inLocalFieldSet_tsum`: strict violation of
  `\eqref{disc-inequality}` in both finite-prime-set and infinite-sum forms.
* `Papers.arxiv_2507_20141.not_literal_corollary_one` and
  `Papers.arxiv_2507_20141.not_literal_corollary_one_tsum`: strict violation of the literal
  `inLocalFieldSet` form of Corollary `\ref{corollary 1}` in both finite-prime-set and
  infinite-sum forms.

## Source correspondence

* Section 1 (`p-adic.tex`, lines 232–237): refutation of the
  literal `inLocalFieldSet` statement of Corollary `\ref{corollary 1}`.
* Section 3 (`p-adic.tex`, lines 450–452, 502): refutation of
  `\eqref{disc-inequality}` and its application to Corollary `\ref{corollary 1}`.

## Formalization Notes

See `README.md#formalization-notes` (§§3–4): proves strict failure of `\eqref{disc-inequality}`
and literal Corollary `\ref{corollary 1}` on `corOnePolyPert`; see `DiscriminantBound.lean` and
`MultiPrime.lean` for the repaired fiber-corrected statements using `exactLocalFiber`.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_20141

local instance instFactPrimeFiveCorOne : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section MainCounterexampleTheorems

private def primeRange (N : ℕ) : Finset Nat.Primes := (Finset.range N).subtype Nat.Prime

private lemma not_mem_primeRange {N : ℕ} {p : Nat.Primes} (hp : p ∉ primeRange N) :
    N ≤ (p : ℕ) := by
  have h : (⟨(p : ℕ), p.2⟩ : {n : ℕ // n.Prime}) ∉ (Finset.range N).subtype Nat.Prime := hp
  rwa [Finset.mem_subtype, Finset.mem_range, not_lt] at h

private def discSumAt
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : AlgebraicClosure ℚ) (p : Nat.Primes) : ℝ :=
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
    let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
    (localResidueFiberSum (p : ℕ) (ip (p : ℕ)) K.1 α : ℝ) *
      (Real.log ((p : ℕ) : ℝ) / (localRamificationIndex (p : ℕ) K.1 : ℝ))

private def literalSumAt
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : AlgebraicClosure ℚ) (p : Nat.Primes) : ℝ :=
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
    ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
      let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
      (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
        (localResidueCard (p : ℕ) K.1 : ℝ) -
        ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
        (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) / (localDegree (p : ℕ) K.1 : ℝ)))

private lemma numerical_counterexample_gap :
    2 * (corOneDegree : ℝ) *
        ((corOneShiftExp : ℝ) * 7 / 3 + (corOneBaseCount : ℝ) * 16 + 95 * 3 + 2) +
      (corOneDegree : ℝ) * 17 <
      95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * (9 / 4 : ℝ)) := by
  rw [corOneDegree_eq, corOneBaseCount_eq, corOneShiftExp_eq]
  norm_num

private lemma log_five_gt_nine_fourths_log_two : (9 / 4 : ℝ) * Real.log 2 < Real.log 5 := by
  have h1 := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 9 < (5 : ℝ) ^ 4 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  norm_num at h1
  linarith

private lemma quad_five_mono {s : ℝ} (hs : (60000 : ℝ) ≤ s) :
    (60000 : ℝ) ^ 2 / 5 - 60000 ≤ s ^ 2 / 5 - s := by
  nlinarith

private lemma discSumAt_nonneg
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : AlgebraicClosure ℚ) (p : Nat.Primes) : 0 ≤ discSumAt ip α p := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  refine Finset.sum_nonneg fun K _ ↦ ?_
  have : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
  positivity

private lemma sum_five_lower_of_bounds (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[5])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α corOnePolyPert = 0)
    (g : {K // K ∈ generatedLocalFields 5 ip α} → ℝ) (hg_nonneg : ∀ K, 0 ≤ g K)
    (hg_ge : ∀ K, (corOneBaseCount : ℝ) ≤ (inLocalFieldSet 5 ip K.1 α).card →
      (let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 K.2
       localResidueCard 5 K.1 = 5) →
      ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5 *
        (let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 K.2
         (1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ)) ≤ g K) :
    95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * (9 / 4 : ℝ) * Real.log 2) <
      ∑ K ∈ (generatedLocalFields 5 ip α).attach, g K := by
  obtain ⟨hK_all, T, hT_sub, hT_sum⟩ := fiveAdic_root_structure ip hα
  let injT : {K // K ∈ T} ↪ {K // K ∈ generatedLocalFields 5 ip α} :=
    ⟨fun K ↦ ⟨K.1, hT_sub K.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hT_le :
      (∑ K ∈ T.attach, g (injT K)) ≤ ∑ K ∈ (generatedLocalFields 5 ip α).attach, g K := by
    rw [← Finset.sum_map T.attach injT g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_attach _ _)
      fun K _ _ ↦ hg_nonneg K
  have hsum_T :
      95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5) ≤
        ∑ K ∈ T.attach, g (injT K) := by
    calc 95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5)
        = ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5 *
            ∑ K ∈ T.attach,
              (let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 (hT_sub K.2)
               (1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ)) := by rw [hT_sum]; ring
      _ = ∑ K ∈ T.attach,
            ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5 *
              (let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 (hT_sub K.2)
               (1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ K ∈ T.attach, g (injT K) := Finset.sum_le_sum fun K _ ↦ by
          obtain ⟨hcard_ge, _, hres5⟩ := hK_all K.1 (hT_sub K.2)
          exact hg_ge (injT K) (by exact_mod_cast hcard_ge) hres5
  have hstrict := mul_lt_mul_of_pos_left log_five_gt_nine_fourths_log_two
    (show 0 < 95 * ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) by
      rw [corOneBaseCount_eq]; norm_num)
  linarith [hsum_T.trans hT_le]

private lemma discSumAt_five_lower
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α corOnePolyPert = 0) :
    95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * (9 / 4 : ℝ) * Real.log 2) <
      discSumAt ip α ⟨5, Nat.prime_five⟩ := by
  obtain ⟨-, -, hα_int, -, -, -, -⟩ := corOnePolyPert_root_properties α hα
  have hcc : (corOneBaseCount : ℝ) = 60000 := by rw [corOneBaseCount_eq]; norm_num
  have h5 := sum_five_lower_of_bounds (ip 5) hα
    (fun K ↦ let _ := finiteDimensional_of_mem_generatedLocalFields 5 (ip 5) K.1 K.2
      (localResidueFiberSum 5 (ip 5) K.1 α : ℝ) *
        (Real.log (5 : ℝ) / (localRamificationIndex 5 K.1 : ℝ)))
    (fun K ↦ by have : (0 : ℝ) ≤ Real.log 5 := Real.log_nonneg (by norm_num); positivity)
    (fun K hcard_ge hres5 ↦ by
      let _ := finiteDimensional_of_mem_generatedLocalFields 5 (ip 5) K.1 K.2
      have hfib := localResidueFiberSum_ge_of_integral 5 (ip 5) K.1 fun β hβ ↦
        padicValAlgCl_nonneg_of_isIntegral_int 5 ((isIntegral_of_mem_conjugateSet hα_int
          ((mem_inLocalFieldSet_iff 5 (ip 5) K.1 α β).mp hβ).1).map (ip 5))
      rw [hres5] at hfib
      have hs_ge : (60000 : ℝ) ≤ ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by linarith
      have hquad : (corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ) ≤
          (localResidueFiberSum 5 (ip 5) K.1 α : ℝ) := by
        rw [hcc]
        exact (quad_five_mono hs_ge).trans (by exact_mod_cast hfib)
      have hlog5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
      calc ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5 *
              ((1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ))
          = ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) *
              (Real.log 5 / (localRamificationIndex 5 K.1 : ℝ)) := by ring
        _ ≤ (localResidueFiberSum 5 (ip 5) K.1 α : ℝ) *
              (Real.log 5 / (localRamificationIndex 5 K.1 : ℝ)) := by gcongr)
  simpa [discSumAt] using h5

/-- Failure of the overlapping `inLocalFieldSet` discriminant inequality: there exists a nonzero
algebraic integer $\alpha$ (not a root of unity) such that for every finite set of primes $P$
containing $5$, $\log |D(m_\alpha)| < \sum_{p \in P} \sum_{K \in \mathcal{Q}_{p,\alpha}}
(\sum_{x \in \mathbb{F}_{q_K}} N_{K,x}(N_{K,x} - 1)) \frac{\log p}{e_K}$. -/
theorem not_disc_inequality_inLocalFieldSet
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      ∀ P : Finset Nat.Primes, ⟨5, Nat.prime_five⟩ ∈ P →
        Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| <
          ∑ p ∈ P,
            (have : Fact (p : ℕ).Prime := ⟨p.2⟩
             ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
               let _ :=
                 finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
               (localResidueFiberSum (p : ℕ) (ip (p : ℕ)) K.1 α : ℝ) *
                 (Real.log ((p : ℕ) : ℝ) / (localRamificationIndex (p : ℕ) K.1 : ℝ))) := by
  obtain ⟨α, hα⟩ := exists_corOnePolyPert_root
  obtain ⟨hα0, hα_alg, hα_int, hα_not_fin, -, hprim, hdeg⟩ := corOnePolyPert_root_properties α hα
  have hlog_discr := log_discr_corOnePolyPert_lt hα_alg hprim hdeg
  have hgap := mul_lt_mul_of_pos_right numerical_counterexample_gap
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have h5_lower := discSumAt_five_lower ip hα
  refine ⟨α, hα0, hα_alg, hα_int, hα_not_fin, fun P h5P ↦ ?_⟩
  have h5_le : discSumAt ip α ⟨5, Nat.prime_five⟩ ≤ ∑ p ∈ P, discSumAt ip α p :=
    Finset.single_le_sum (fun p _ ↦ discSumAt_nonneg ip α p) h5P
  change Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| < ∑ p ∈ P, discSumAt ip α p
  linarith

/-- Infinite-sum (`∑' p : Nat.Primes`) form of `not_disc_inequality_inLocalFieldSet`, showing that
the local-residue discriminant lower bound has finite support (bounded by `|D(m_α)|`) and is
strictly larger than `log |D(m_α)|`. -/
theorem not_disc_inequality_inLocalFieldSet_tsum
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      Summable (fun p : Nat.Primes ↦
        have : Fact (p : ℕ).Prime := ⟨p.2⟩
        ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
          (localResidueFiberSum (p : ℕ) (ip (p : ℕ)) K.1 α : ℝ) *
            (Real.log ((p : ℕ) : ℝ) / (localRamificationIndex (p : ℕ) K.1 : ℝ))) ∧
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| <
        ∑' p : Nat.Primes,
          (have : Fact (p : ℕ).Prime := ⟨p.2⟩
           ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
             let _ :=
               finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
             (localResidueFiberSum (p : ℕ) (ip (p : ℕ)) K.1 α : ℝ) *
               (Real.log ((p : ℕ) : ℝ) / (localRamificationIndex (p : ℕ) K.1 : ℝ))) := by
  obtain ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hP⟩ := not_disc_inequality_inLocalFieldSet ip
  have hs_summ : Summable (discSumAt ip α) := by
    refine summable_of_ne_finset_zero
        (s := primeRange ((TauCeti.primitiveMinpoly α).discr.natAbs + 1)) fun p hp ↦ ?_
    have hlt := Nat.lt_of_succ_le (not_mem_primeRange hp)
    dsimp only [discSumAt]
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
    simp [localResidueFiberSum_eq_zero_of_lt_discr (p : ℕ) (ip (p : ℕ)) K.1 hα_alg hα_int hlt]
  let p5 : Nat.Primes := ⟨5, Nat.prime_five⟩
  have h5_le : discSumAt ip α p5 ≤ ∑' p : Nat.Primes, discSumAt ip α p :=
    hs_summ.le_tsum p5 fun p _ ↦ discSumAt_nonneg ip α p
  have hlt5 := hP {p5} (Finset.mem_singleton_self p5)
  change Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| <
    ∑ p ∈ ({p5} : Finset Nat.Primes), discSumAt ip α p at hlt5
  simp only [Finset.sum_singleton] at hlt5
  exact ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hs_summ, hlt5.trans_le h5_le⟩

private lemma literalSumAt_five_lower
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α corOnePolyPert = 0) :
    (1 / ((corOneDegree : ℝ) ^ 2)) *
        (95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) *
          (9 / 4 : ℝ) * Real.log 2)) <
      literalSumAt ip α ⟨5, Nat.prime_five⟩ := by
  obtain ⟨-, -, -, -, -, -, hdeg⟩ := corOnePolyPert_root_properties α hα
  have hcc : (corOneBaseCount : ℝ) = 60000 := by rw [corOneBaseCount_eq]; norm_num
  have h5 := sum_five_lower_of_bounds (ip 5) hα
    (fun K ↦ let _ := finiteDimensional_of_mem_generatedLocalFields 5 (ip 5) K.1 K.2
      (((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) ^ 2 / (localResidueCard 5 K.1 : ℝ) -
        ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ)) *
        (Real.log (localResidueCard 5 K.1 : ℝ) / (localDegree 5 K.1 : ℝ)))
    (fun K ↦ by
      dsimp only
      let _ := finiteDimensional_of_mem_generatedLocalFields 5 (ip 5) K.1 K.2
      obtain ⟨hcard_ge, _, hres5⟩ := (fiveAdic_root_structure (ip 5) hα).1 K.1 K.2
      rw [log_localResidueCard_div_localDegree, hres5]
      have hs_ge : (60000 : ℝ) ≤ ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by
        have hcard_R : (corOneBaseCount : ℝ) ≤ ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by
          exact_mod_cast hcard_ge
        linarith
      have hquad : 0 ≤ ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) ^ 2 / (5 : ℝ) -
          ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by
        have : (0 : ℝ) ≤ (60000 : ℝ) ^ 2 / 5 - 60000 := by norm_num
        linarith [quad_five_mono hs_ge]
      exact mul_nonneg hquad (div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)))
    (fun K hcard_ge hres5 ↦ by
      dsimp only
      let _ := finiteDimensional_of_mem_generatedLocalFields 5 (ip 5) K.1 K.2
      rw [log_localResidueCard_div_localDegree, hres5]
      have hs_ge : (60000 : ℝ) ≤ ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by linarith
      have hquad : (corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ) ≤
          ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) ^ 2 / (5 : ℝ) -
            ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) := by
        rw [hcc]
        exact quad_five_mono hs_ge
      have hlog5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
      calc ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) * Real.log 5 *
              ((1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ))
          = ((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) *
              (Real.log 5 / (localRamificationIndex 5 K.1 : ℝ)) := by ring
        _ ≤ (((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ) ^ 2 / (5 : ℝ) -
              ((inLocalFieldSet 5 (ip 5) K.1 α).card : ℝ)) *
              (Real.log (5 : ℝ) / (localRamificationIndex 5 K.1 : ℝ)) := by gcongr)
  dsimp only [literalSumAt]
  rw [hdeg]
  exact lt_max_of_lt_right (mul_lt_mul_of_pos_left (by simpa using h5)
    (one_div_pos.mpr (by rw [corOneDegree_eq]; positivity)))

private lemma literalSumAt_eq_zero_of_natDegree_sq_le
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : AlgebraicClosure ℚ} {p : Nat.Primes} (hp_ge : (minpoly ℚ α).natDegree ^ 2 ≤ (p : ℕ)) :
    literalSumAt ip α p = 0 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  dsimp only [literalSumAt]
  refine max_eq_left
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun K _ ↦ ?_))
  let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
  have hp2 : (2 : ℝ) ≤ (localResidueCard (p : ℕ) K.1 : ℝ) := by
    exact_mod_cast two_le_localResidueCard (p : ℕ) K.1
  refine mul_nonpos_of_nonpos_of_nonneg ?_
    (div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
  let m : ℕ := (inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [m, hm0]
  · have hm_sq : m ^ 2 ≤ localResidueCard (p : ℕ) K.1 :=
      (Nat.pow_le_pow_left (card_inLocalFieldSet_le (p : ℕ) (ip (p : ℕ)) K.1 α) 2).trans
        (hp_ge.trans (by
          rw [localResidueCard_def]
          calc (p : ℕ) = (p : ℕ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℕ) ^ localInertiaDegree (p : ℕ) K.1 :=
                Nat.pow_le_pow_right p.2.pos (localInertiaDegree_pos (p : ℕ) K.1)))
    have hdiv_le_one : (m : ℝ) ^ 2 / (localResidueCard (p : ℕ) K.1 : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact_mod_cast hm_sq
    exact sub_nonpos.mpr (hdiv_le_one.trans (by exact_mod_cast hm_pos))

private lemma absLogHeight_lt_literalSumAt_five
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α corOnePolyPert = 0) :
    NumberField.absLogHeight₁ α <
      (1 / 2 : ℝ) * literalSumAt ip α ⟨5, Nat.prime_five⟩ -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
  obtain ⟨-, -, -, -, -, hprim, hdeg⟩ := corOnePolyPert_root_properties α hα
  have hM_lt := log_mahlerMeasure_corOnePolyPert_lt hprim
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α, hdeg] at hM_lt
  have hlogd := log_corOneDegree_lt
  have hd_pos : (0 : ℝ) < (corOneDegree : ℝ) := by rw [corOneDegree_eq]; positivity
  have h5_lower := literalSumAt_five_lower ip hα
  have hcomb : 2 * (corOneDegree : ℝ) * ((corOneDegree : ℝ) * NumberField.absLogHeight₁ α) +
      (corOneDegree : ℝ) * Real.log (corOneDegree : ℝ) <
      (corOneDegree : ℝ) ^ 2 * literalSumAt ip α ⟨5, Nat.prime_five⟩ := by
    have hgap := mul_lt_mul_of_pos_right numerical_counterexample_gap
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have h5_mul : 95 * (((corOneBaseCount : ℝ) ^ 2 / 5 - (corOneBaseCount : ℝ)) *
          (9 / 4 : ℝ) * Real.log 2) <
        (corOneDegree : ℝ) ^ 2 * literalSumAt ip α ⟨5, Nat.prime_five⟩ := by
      simpa [mul_assoc, mul_left_comm, mul_comm, hd_pos.ne'] using
        mul_lt_mul_of_pos_left h5_lower (sq_pos_of_pos hd_pos)
    have h1 := mul_lt_mul_of_pos_left hM_lt (show (0 : ℝ) < 2 * (corOneDegree : ℝ) by positivity)
    have h2 := mul_lt_mul_of_pos_left hlogd hd_pos
    linarith
  have hdiv := div_lt_div_of_pos_right hcomb
    (show (0 : ℝ) < 2 * (corOneDegree : ℝ) ^ 2 by positivity)
  rw [show (2 * (corOneDegree : ℝ) * ((corOneDegree : ℝ) * NumberField.absLogHeight₁ α) +
      (corOneDegree : ℝ) * Real.log (corOneDegree : ℝ)) / (2 * (corOneDegree : ℝ) ^ 2) =
      NumberField.absLogHeight₁ α + Real.log (corOneDegree : ℝ) / (2 * (corOneDegree : ℝ)) by
    field_simp [hd_pos.ne'],
    show ((corOneDegree : ℝ) ^ 2 * literalSumAt ip α ⟨5, Nat.prime_five⟩) /
        (2 * (corOneDegree : ℝ) ^ 2) =
      (1 / 2 : ℝ) * literalSumAt ip α ⟨5, Nat.prime_five⟩ by
    field_simp [hd_pos.ne']] at hdiv
  rw [hdeg]
  linarith

/-- Failure of the overlapping `inLocalFieldSet` multi-prime height lower bound: there exists a
nonzero algebraic integer $\alpha$ (not a root of unity) such that for every finite set of primes
$P$ containing $5$, $h(\alpha)$ is strictly smaller than the overlapping `inLocalFieldSet`
right-hand side summed over $p \in P$. -/
theorem not_literal_corollary_one
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      ∀ P : Finset Nat.Primes, ⟨5, Nat.prime_five⟩ ∈ P →
        NumberField.absLogHeight₁ α <
          (1 / 2 : ℝ) * ∑ p ∈ P,
            (have : Fact (p : ℕ).Prime := ⟨p.2⟩
             max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
               ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
                 let _ :=
                   finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
                 (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
                   (localResidueCard (p : ℕ) K.1 : ℝ) -
                   ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
                   (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                     (localDegree (p : ℕ) K.1 : ℝ)))) -
            Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
  obtain ⟨α, hα⟩ := exists_corOnePolyPert_root
  obtain ⟨hα0, hα_alg, hα_int, hα_not_fin, -, -, -⟩ := corOnePolyPert_root_properties α hα
  have h5_lt := absLogHeight_lt_literalSumAt_five ip hα
  refine ⟨α, hα0, hα_alg, hα_int, hα_not_fin, fun P h5P ↦ ?_⟩
  have h5_le : literalSumAt ip α ⟨5, Nat.prime_five⟩ ≤ ∑ p ∈ P, literalSumAt ip α p :=
    Finset.single_le_sum (fun p _ ↦ by dsimp only [literalSumAt]; exact le_max_left 0 _) h5P
  change NumberField.absLogHeight₁ α <
    (1 / 2 : ℝ) * ∑ p ∈ P, literalSumAt ip α p -
      Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ))
  linarith

/-- Infinite-sum (`∑' p : Nat.Primes`) form of `not_literal_corollary_one`, showing that the
overlapping `inLocalFieldSet` summand is summable (vanishing for `p ≥ d^2`) and strictly exceeds
`absLogHeight₁ α`. -/
theorem not_literal_corollary_one_tsum
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      Summable (fun p : Nat.Primes ↦
        have : Fact (p : ℕ).Prime := ⟨p.2⟩
        max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
          ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
            let _ :=
              finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
            (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
              (localResidueCard (p : ℕ) K.1 : ℝ) -
              ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
              (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                (localDegree (p : ℕ) K.1 : ℝ)))) ∧
      NumberField.absLogHeight₁ α <
        (1 / 2 : ℝ) * ∑' p : Nat.Primes,
          (have : Fact (p : ℕ).Prime := ⟨p.2⟩
           max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
             ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
               let _ :=
                 finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
               (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
                 (localResidueCard (p : ℕ) K.1 : ℝ) -
                 ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
                 (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                   (localDegree (p : ℕ) K.1 : ℝ)))) -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
  obtain ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hP⟩ := not_literal_corollary_one ip
  have hs_summ : Summable (literalSumAt ip α) :=
    summable_of_ne_finset_zero (s := primeRange ((minpoly ℚ α).natDegree ^ 2)) fun p hp ↦
      literalSumAt_eq_zero_of_natDegree_sq_le ip (not_mem_primeRange hp)
  let p5 : Nat.Primes := ⟨5, Nat.prime_five⟩
  have h5_le : literalSumAt ip α p5 ≤ ∑' p : Nat.Primes, literalSumAt ip α p :=
    hs_summ.le_tsum p5 fun p _ ↦ by dsimp only [literalSumAt]; exact le_max_left 0 _
  have hlt5 := hP {p5} (Finset.mem_singleton_self p5)
  change NumberField.absLogHeight₁ α <
    (1 / 2 : ℝ) * ∑ p ∈ ({p5} : Finset Nat.Primes), literalSumAt ip α p -
      Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) at hlt5
  simp only [Finset.sum_singleton] at hlt5
  have hlt_tsum : NumberField.absLogHeight₁ α <
      (1 / 2 : ℝ) * ∑' p : Nat.Primes, literalSumAt ip α p -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
    linarith
  exact ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hs_summ, hlt_tsum⟩

end MainCounterexampleTheorems

end Papers.arxiv_2507_20141
