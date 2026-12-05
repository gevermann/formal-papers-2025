module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Theory, Average Min-Entropy, and Lindsey's Lemma

This module formalizes Section 2 (`preliminary.tex`) of *Lower Bounds for Linear Operators*
(`arXiv:2509.02730`), building directly on the finite PMF entropy, conditional entropy, mutual
information, KL-divergence, Pinsker, collision-probability, min-entropy, and `𝔽₂` character
orthogonality libraries in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2509_02730.shannonEntropy`, `condEntropy`, `mutualInformation`,
  `condMutualInformation`, `minEntropy`: direct recalls of the canonical `Cslib.Probability.PMF`
  information measures (in bits).
* `Papers.arxiv_2509_02730.klDivBits`: base-2 Kullback–Leibler divergence on finite PMFs.
* `Papers.arxiv_2509_02730.renyi2Entropy`: Rényi-2 (collision) entropy `H₂(p) = -log₂ ‖p‖₂²`.
* `Papers.arxiv_2509_02730.avgMinEntropy`: average min-entropy
  `H̃_∞(A | B) = -log₂ E_b[2^{-H_∞(A | B = b)}]` (Dodis–Ostrovsky–Reyzin–Smith).
* `Papers.arxiv_2509_02730.chi`, `hadamardMatrix`: Walsh–Hadamard character
  `χ_u(x) = (-1)^(u ⬝ᵥ x)` over `𝔽₂ⁿ`.

## Main results

* `conditioning_decreases_entropy` (`fact:conditioningentropy`),
  `condMutualInformation_eq_expect_klDivBits` (`fact:KL_Mutual`),
  `pinsker_inequality` (`fact:pinsker`),
  `condMutualInformation_chain_rule` (`fact:chainrule`),
  `condMutualInformation_le_of_cond_indep` (`fact:chainrule1`),
  `condMutualInformation_ge_of_cond_indep` (`fact:chainrule2`),
  `minEntropy_le_renyi2Entropy` and `renyi2Entropy_le_shannonEntropy` (`fact:renyi`).
* `exists_event_high_minEntropy_of_klDivBits_lt` (`cl:lowL2`): KL-divergence-to-uniform implies a
  high-probability event with large conditional min-entropy.
* `expect_collisionProbability_le_two_pow_neg_avgMinEntropy` (`prop:l-2-min`),
  `avgMinEntropy_ge_minEntropy_sub` (`lem:dors`, Lemma 2.2 of Dodis et al. 2008),
  `expect_collisionProbability_le_two_pow_neg_minEntropy_add` (`lem:collision`).
* `lindsey_hadamard_l2` and `lindsey_hadamard_pmf` (`cl:hadamard`, Lindsey's Lemma).
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

variable {α β γ δ Ω : Type*}

/-! ### Section 2.1: Entropy, Mutual Information, KL-Divergence, Pinsker, and Chain Rules -/

/-- Shannon entropy of a finite random variable, in bits (`preliminary.tex`, Definition). -/
public noncomputable abbrev shannonEntropy [Finite α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Conditional Shannon entropy `H(X | Y)` of a joint law `(Y, X)`, in bits
(`preliminary.tex`, Definition). -/
public noncomputable abbrev condEntropy [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  Cslib.Probability.PMF.conditionalEntropy joint

/-- **Fact (`fact:conditioningentropy`)**: Conditioning decreases entropy, `H(X | Y) ≤ H(X)`. -/
public theorem conditioning_decreases_entropy [Finite α] [Finite β] (joint : PMF (α × β)) :
    condEntropy joint ≤ shannonEntropy (joint.map Prod.snd) :=
  Cslib.Probability.PMF.conditionalEntropy_le_entropy_map_snd joint

/-- Mutual information `I(X; Y)` of a joint law, in bits (`preliminary.tex`, Definition). -/
public noncomputable abbrev mutualInformation [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  Cslib.Probability.PMF.mutualInfo joint

/-- Conditional mutual information `I(X; Y | Z)` of a joint law `(Z, X, Y)`, in bits
(`preliminary.tex`, Definition). -/
public noncomputable abbrev condMutualInformation [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) : ℝ :=
  Cslib.Probability.PMF.condMutualInfo joint

/-- Conditional mutual information equals the drop in conditional entropy:
`I(X; Y | Z) = H(X | Z) - H(X | Y, Z)` (`preliminary.tex`, Definition). -/
public theorem condMutualInformation_eq_condEntropy_sub [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → γ) (X : Ω → α) (Y : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (Z ω, X ω, Y ω)) =
      condEntropy (ν.map fun ω ↦ (Z ω, X ω)) -
        condEntropy (ν.map fun ω ↦ ((Z ω, Y ω), X ω)) := by
  rw [condMutualInformation, condMutualInfo_map, condEntropy, condEntropy,
    conditionalEntropy, conditionalEntropy, PMF.map_comp, PMF.map_comp]
  have h1 : entropy (ν.map fun ω ↦ ((Z ω, Y ω), X ω)) =
      entropy (ν.map fun ω ↦ (Z ω, X ω, Y ω)) := by
    refine entropy_map_eq_of_comp ν (F := fun ω ↦ (Z ω, X ω, Y ω))
      (e := fun t ↦ ((t.1, t.2.2), t.2.1)) ?_ (fun _ _ ↦ rfl)
    intro ⟨z₁, x₁, y₁⟩ ⟨z₂, x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  change entropy (ν.map fun ω ↦ (Z ω, X ω)) + entropy (ν.map fun ω ↦ (Z ω, Y ω)) -
      entropy (ν.map fun ω ↦ (Z ω, X ω, Y ω)) - entropy (ν.map Z) =
    (entropy (ν.map fun ω ↦ (Z ω, X ω)) - entropy (ν.map Z)) -
      (entropy (ν.map fun ω ↦ ((Z ω, Y ω), X ω)) - entropy (ν.map fun ω ↦ (Z ω, Y ω)))
  linarith

/-- Chain-rule formula for conditional entropy: `H(X | Y) = H(Y, X) - H(Y)`. -/
public theorem condEntropy_eq_sub [Finite α] [Finite β] (joint : PMF (α × β)) :
    condEntropy joint = entropy joint - entropy (joint.map Prod.fst) := by
  rw [condEntropy, conditionalEntropy]

/-- Entropy expansion of mutual information: `I(A; B) = H(A) + H(B) - H(A, B)`. -/
public theorem mutualInformation_map_eq [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    mutualInformation (ν.map fun ω ↦ (A ω, B ω)) =
      entropy (ν.map A) + entropy (ν.map B) - entropy (ν.map fun ω ↦ (A ω, B ω)) := by
  rw [mutualInformation, mutualInfo_map]

/-- Mutual information equals marginal entropy minus conditional entropy:
`I(Y; X) = H(X) - H(X | Y)`. -/
public theorem mutualInformation_eq_entropy_sub_condEntropy [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    mutualInformation joint = entropy (joint.map Prod.snd) - condEntropy joint := by
  rw [mutualInformation, condEntropy, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]

/-- Entropy expansion of conditional mutual information:
`I(X; Y | Z) = H(Z, X) + H(Z, Y) - H(Z, X, Y) - H(Z)`. -/
public theorem condMutualInformation_map_eq [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → γ) (X : Ω → α) (Y : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (Z ω, X ω, Y ω)) =
      entropy (ν.map fun ω ↦ (Z ω, X ω)) + entropy (ν.map fun ω ↦ (Z ω, Y ω)) -
        entropy (ν.map fun ω ↦ (Z ω, X ω, Y ω)) - entropy (ν.map Z) := by
  rw [condMutualInformation, condMutualInfo_map]

/-- Base-2 Kullback–Leibler divergence `D(p ‖ q) = ∑ x, p(x) log₂(p(x) / q(x))` on a finite
type (`preliminary.tex`, Definition). -/
public noncomputable def klDivBits [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal)

/-- `klDivBits` equals the natural-log KL divergence sum divided by `log 2`. -/
public theorem klDivBits_eq_sum_log_div_log_two [Fintype α] (p q : PMF α) :
    klDivBits p q = (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 := by
  simp only [klDivBits, Real.logb, mul_div_assoc, Finset.sum_div]

/-- Bridge between `klDivBits` and Mathlib's `InformationTheory.klDiv` on finite PMFs. -/
public theorem klDivBits_eq_toReal_klDiv_div_log_two [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p q : PMF α} (h : p.support ⊆ q.support) :
    klDivBits p q = (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / Real.log 2 := by
  rw [klDivBits_eq_sum_log_div_log_two, toReal_klDiv_toMeasure h]

/-- Base-2 KL divergence is nonnegative whenever `p.support ⊆ q.support`. -/
public theorem klDivBits_nonneg [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ klDivBits p q := by
  rw [klDivBits_eq_sum_log_div_log_two]
  exact div_nonneg (sum_mul_log_div_nonneg h) (Real.log_nonneg (by norm_num))

/-- KL divergence from the uniform distribution on a finite set `S` containing `p.support` is
`log₂ |S| - H(p)`. -/
public theorem klDivBits_uniformOfFinset [Fintype α] (p : PMF α) {S : Finset α}
    (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α)) :
    klDivBits p (uniformOfFinset S hS) = Real.logb 2 S.card - shannonEntropy p := by
  classical
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hterm (a : α) :
      (p a).toReal * Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) =
        (p a).toReal * Real.logb 2 S.card - (p a).toReal * surprisal p a := by
    by_cases hp : p a = 0
    · simp [hp]
    · have haS : a ∈ S := hsupp ((PMF.mem_support_iff p a).mpr hp)
      have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p a)
      have hu : ((uniformOfFinset S hS) a).toReal = (S.card : ℝ)⁻¹ := by
        simp [uniformOfFinset_apply, haS]
      rw [hu, div_inv_eq_mul, Real.logb_mul hp_pos.ne' hcard_pos.ne', surprisal]
      ring
  rw [klDivBits, shannonEntropy, entropy_eq_sum_surprisal]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Mutual information equals the base-2 KL divergence of the joint law from the product of its
marginals. -/
public theorem mutualInformation_eq_klDivBits_prod [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    mutualInformation joint =
      klDivBits joint ((joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have h1 := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  rw [← toMeasure_bind_pair] at h1
  have hmi : mutualInformation joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
    rw [mutualInformation, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy]
    ring
  rw [hmi, h1, klDivBits_eq_toReal_klDiv_div_log_two (support_subset_bind_map_prodMk joint)]

/-- Mutual information equals the expected KL divergence between the conditional and marginal
distributions: `I(A; B) = E_b[D(A|_{B=b} ‖ A)]`. -/
public theorem mutualInformation_eq_expect_klDivBits [Fintype α] [Fintype β]
    (joint : PMF (β × α)) :
    mutualInformation joint =
      ∑ b, ((joint.map Prod.fst) b).toReal *
        klDivBits (conditionalSnd joint b) (joint.map Prod.snd) := by
  have hterm (b : β) :
      ((joint.map Prod.fst) b).toReal *
        klDivBits (conditionalSnd joint b) (joint.map Prod.snd) =
      (∑ a, (joint (b, a)).toReal * surprisal (joint.map Prod.snd) a) -
        ((joint.map Prod.fst) b).toReal * entropy (conditionalSnd joint b) := by
    by_cases hb : (joint.map Prod.fst) b = 0
    · have hzero (a : α) : joint (b, a) = 0 := by
        have hle := apply_le_map_fst joint b a
        rw [hb] at hle
        exact le_antisymm hle bot_le
      simp [hb, hzero]
    · have hb_pos : 0 < ((joint.map Prod.fst) b).toReal :=
        ENNReal.toReal_pos hb (PMF.apply_ne_top _ _)
      have hb_supp : b ∈ (joint.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hb
      rw [klDivBits, entropy_eq_sum_surprisal, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hba : joint (b, a) = 0
      · have hcond : conditionalSnd joint b a = 0 := by
          rw [conditionalSnd_apply joint b hb_supp a, hba, ENNReal.zero_div]
        simp [hba, hcond]
      · have hcond_ne : conditionalSnd joint b a ≠ 0 := by
          rw [← PMF.mem_support_iff, mem_support_conditionalSnd_iff joint b hb_supp a,
            PMF.mem_support_iff]
          exact hba
        have hsnd_ne : (joint.map Prod.snd) a ≠ 0 := by
          intro h0
          exact hba (le_antisymm (h0 ▸ le_map_apply joint Prod.snd (b, a)) bot_le)
        have hcond_pos : 0 < (conditionalSnd joint b a).toReal :=
          ENNReal.toReal_pos hcond_ne (PMF.apply_ne_top _ _)
        have hsnd_pos : 0 < ((joint.map Prod.snd) a).toReal :=
          ENNReal.toReal_pos hsnd_ne (PMF.apply_ne_top _ _)
        have hmul : ((joint.map Prod.fst) b).toReal * (conditionalSnd joint b a).toReal =
            (joint (b, a)).toReal := by
          rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
        rw [Real.logb_div hcond_pos.ne' hsnd_pos.ne', surprisal, surprisal]
        linear_combination
          -(Real.logb 2 ((joint.map Prod.snd) a).toReal) * hmul
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ b, ∑ a, (joint (b, a)).toReal * surprisal (joint.map Prod.snd) a) =
        entropy (joint.map Prod.snd) := by
    rw [entropy_eq_sum_surprisal, sum_map_mul joint Prod.snd (surprisal (joint.map Prod.snd)),
      Fintype.sum_prod_type]
  rw [hsum1, ← conditionalEntropy_eq_sum, mutualInformation,
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]

/-- Conditional mutual information decomposes as the average of mutual informations conditioned on
each value of `C`. -/
public theorem condMutualInformation_map_eq_sum_mutualInformation [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c, ((ν.map C) c).toReal *
        mutualInformation ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
          fun ω ↦ (A ω, B ω)) := by
  have hCA := entropy_map_prodMk_eq_add_sum ν C A
  have hCB := entropy_map_prodMk_eq_add_sum ν C B
  have hCAB := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (A ω, B ω))
  simp_rw [mutualInformation, mutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [condMutualInformation, condMutualInfo_map]
  linarith

/-- **Fact (`fact:KL_Mutual`)**: Conditional mutual information equals the expected base-2 KL
divergence `I(A; B | C) = E_{b, c}[D(A|_{B=b, C=c} ‖ A|_{C=c})]`. -/
public theorem condMutualInformation_eq_expect_klDivBits [Fintype γ] [Fintype α] [Fintype β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c, ((ν.map C) c).toReal *
        ∑ b, (((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map B) b).toReal *
          klDivBits
            (conditionalSnd ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
              fun ω ↦ (B ω, A ω)) b)
            ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map A) := by
  rw [condMutualInformation_map_eq_sum_mutualInformation]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  set μ := conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c
  have hswap : mutualInformation (μ.map fun ω ↦ (A ω, B ω)) =
      mutualInformation (μ.map fun ω ↦ (B ω, A ω)) := by
    rw [mutualInformation, mutualInformation, mutualInfo_map, mutualInfo_map,
      entropy_map_eq_of_comp μ (F := fun ω ↦ (A ω, B ω)) (G := fun ω ↦ (B ω, A ω))
        (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl)]
    ring
  rw [hswap, mutualInformation_eq_expect_klDivBits]
  simp only [PMF.map_comp]
  rfl

/-- The `ℓ₁` distance between two finite PMFs equals twice their statistical (total variation)
distance. -/
public theorem sum_abs_sub_eq_two_mul_dist [Fintype α] (p q : PMF α) :
    ∑ a, |(p a).toReal - (q a).toReal| = 2 * dist p q := by
  rw [dist_eq]
  ring

/-- **Fact (`fact:pinsker`)**: Pinsker's inequality in bits,
`‖p - q‖_TV = (1/2) ‖p - q‖_1 ≤ √(D(p ‖ q) / (2 log₂ e))`. -/
public theorem pinsker_inequality [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt (klDivBits p q / (2 * Real.logb 2 (Real.exp 1))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_e : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hdiv : klDivBits p q / (2 * Real.logb 2 (Real.exp 1)) =
      (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 := by
    rw [klDivBits_eq_sum_log_div_log_two, hlogb_e]
    field_simp [hlog2_pos.ne']
  rw [hdiv]
  exact Real.le_sqrt_of_sq_le (by linarith [two_mul_dist_sq_le_sum_mul_log_div h])

/-- Convenient `ℓ₁` corollary of Pinsker's inequality in bits:
`‖p - q‖₁ ≤ 2 √(D(p ‖ q))`. -/
public theorem l1_dist_le_two_sqrt_klDivBits [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    ∑ a, |(p a).toReal - (q a).toReal| ≤ 2 * Real.sqrt (klDivBits p q) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogb_e : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hkl_nonneg : 0 ≤ klDivBits p q := klDivBits_nonneg h
  have hle : klDivBits p q / (2 * Real.logb 2 (Real.exp 1)) ≤ klDivBits p q := by
    rw [hlogb_e, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc]
    have hcoeff : Real.log 2 / 2 ≤ 1 := by linarith
    calc klDivBits p q * 2⁻¹ * Real.log 2
        = klDivBits p q * (Real.log 2 / 2) := by ring
      _ ≤ klDivBits p q * 1 := mul_le_mul_of_nonneg_left hcoeff hkl_nonneg
      _ = klDivBits p q := mul_one _
  rw [sum_abs_sub_eq_two_mul_dist]
  exact mul_le_mul_of_nonneg_left ((pinsker_inequality h).trans (Real.sqrt_le_sqrt hle))
    (by norm_num)

/-- **Fact (`fact:chainrule`)**: Chain rule for conditional mutual information,
`I((A, D); B | C) = I(D; B | C) + I(A; B | (C, D))`. -/
public theorem condMutualInformation_chain_rule [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (D : Ω → δ) (B : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) =
      condMutualInformation (ν.map fun ω ↦ (C ω, D ω, B ω)) +
        condMutualInformation (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) := by
  simp only [condMutualInformation, condMutualInfo_map]
  have h1 : entropy (ν.map fun ω ↦ ((C ω, D ω), A ω)) =
      entropy (ν.map fun ω ↦ (C ω, A ω, D ω)) := by
    refine entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω, D ω))
      (e := fun t ↦ ((t.1, t.2.2), t.2.1)) ?_ (fun _ _ ↦ rfl)
    intro ⟨c₁, a₁, d₁⟩ ⟨c₂, a₂, d₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  have h2 : entropy (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) =
      entropy (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) := by
    refine entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, (A ω, D ω), B ω))
      (e := fun t ↦ ((t.1, t.2.1.2), t.2.1.1, t.2.2)) ?_ (fun _ _ ↦ rfl)
    intro ⟨c₁, ⟨a₁, d₁⟩, b₁⟩ ⟨c₂, ⟨a₂, d₂⟩, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext (Prod.ext h.2.1 h.1.2) h.2.2)
  have h3 : entropy (ν.map fun ω ↦ ((C ω, D ω), B ω)) =
      entropy (ν.map fun ω ↦ (C ω, D ω, B ω)) :=
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, D ω, B ω))
      (e := (Equiv.prodAssoc γ δ β).symm)
      (Equiv.prodAssoc γ δ β).symm.injective (fun _ _ ↦ rfl)
  linarith

/-- Symmetry in the two unconditioned arguments of conditional mutual information. -/
public theorem condMutualInformation_swap [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInformation (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      condMutualInformation (ν.map fun ω ↦ (C ω, B ω, A ω)) := by
  simp only [condMutualInformation, condMutualInfo_map]
  have h : entropy (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      entropy (ν.map fun ω ↦ (C ω, B ω, A ω)) := by
    refine entropy_map_eq_of_comp ν (e := fun t ↦ (t.1, t.2.2, t.2.1)) ?_ (fun _ _ ↦ rfl)
    intro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  linarith

/-- **Fact (`fact:chainrule1`)**: If `I(B; D | C) = 0`, then `I(A; B | C) ≤ I(A; B | (C, D))`. -/
public theorem condMutualInformation_le_of_cond_indep [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ)
    (hind : condMutualInformation (ν.map fun ω ↦ (C ω, B ω, D ω)) = 0) :
    condMutualInformation (ν.map fun ω ↦ (C ω, A ω, B ω)) ≤
      condMutualInformation (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) := by
  have h1 := condMutualInformation_chain_rule ν C A D B
  have h2 := condMutualInformation_chain_rule ν C D A B
  have hswapAD : condMutualInformation (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) =
      condMutualInformation (ν.map fun ω ↦ (C ω, (D ω, A ω), B ω)) := by
    simp only [condMutualInformation, condMutualInfo_map]
    have e1 : entropy (ν.map fun ω ↦ (C ω, A ω, D ω)) =
        entropy (ν.map fun ω ↦ (C ω, D ω, A ω)) := by
      refine entropy_map_eq_of_comp ν (e := fun t ↦ (t.1, t.2.2, t.2.1)) ?_ (fun _ _ ↦ rfl)
      intro ⟨c₁, a₁, d₁⟩ ⟨c₂, a₂, d₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    have e2 : entropy (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) =
        entropy (ν.map fun ω ↦ (C ω, (D ω, A ω), B ω)) := by
      refine entropy_map_eq_of_comp ν (e := fun t ↦ (t.1, (t.2.1.2, t.2.1.1), t.2.2))
        ?_ (fun _ _ ↦ rfl)
      intro ⟨c₁, ⟨a₁, d₁⟩, b₁⟩ ⟨c₂, ⟨a₂, d₂⟩, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.1.2 h.2.1.1) h.2.2)
    linarith
  have hDB : condMutualInformation (ν.map fun ω ↦ (C ω, D ω, B ω)) = 0 := by
    rw [condMutualInformation_swap]; exact hind
  have hnn : 0 ≤ condMutualInformation (ν.map fun ω ↦ ((C ω, A ω), D ω, B ω)) :=
    condMutualInfo_nonneg _
  linarith

/-- **Fact (`fact:chainrule2`)**: If `I(B; D | (A, C)) = 0`, then
`I(A; B | (C, D)) ≤ I(A; B | C)`. -/
public theorem condMutualInformation_ge_of_cond_indep [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ)
    (hind : condMutualInformation (ν.map fun ω ↦ ((C ω, A ω), B ω, D ω)) = 0) :
    condMutualInformation (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) ≤
      condMutualInformation (ν.map fun ω ↦ (C ω, A ω, B ω)) := by
  have h1 := condMutualInformation_chain_rule ν C A D B
  have h2 := condMutualInformation_chain_rule ν C D A B
  have hswapAD : condMutualInformation (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) =
      condMutualInformation (ν.map fun ω ↦ (C ω, (D ω, A ω), B ω)) := by
    simp only [condMutualInformation, condMutualInfo_map]
    have e1 : entropy (ν.map fun ω ↦ (C ω, A ω, D ω)) =
        entropy (ν.map fun ω ↦ (C ω, D ω, A ω)) := by
      refine entropy_map_eq_of_comp ν (e := fun t ↦ (t.1, t.2.2, t.2.1)) ?_ (fun _ _ ↦ rfl)
      intro ⟨c₁, a₁, d₁⟩ ⟨c₂, a₂, d₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    have e2 : entropy (ν.map fun ω ↦ (C ω, (A ω, D ω), B ω)) =
        entropy (ν.map fun ω ↦ (C ω, (D ω, A ω), B ω)) := by
      refine entropy_map_eq_of_comp ν (e := fun t ↦ (t.1, (t.2.1.2, t.2.1.1), t.2.2))
        ?_ (fun _ _ ↦ rfl)
      intro ⟨c₁, ⟨a₁, d₁⟩, b₁⟩ ⟨c₂, ⟨a₂, d₂⟩, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.1.2 h.2.1.1) h.2.2)
    linarith
  have hDB : condMutualInformation (ν.map fun ω ↦ ((C ω, A ω), D ω, B ω)) = 0 := by
    rw [condMutualInformation_swap]; exact hind
  have hnn : 0 ≤ condMutualInformation (ν.map fun ω ↦ (C ω, D ω, B ω)) :=
    condMutualInfo_nonneg _
  linarith

/-! ### Section 2.2: Rényi-2 Entropy, Min-Entropy, Average Min-Entropy, and Lindsey's Lemma -/

/-- Min-entropy `H_∞(p)` of a discrete distribution, in bits (`preliminary.tex`, Definition). -/
public noncomputable abbrev minEntropy (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- Rényi-2 (collision) entropy `H₂(p) = -log₂ (∑ a, p(a)²)` (`preliminary.tex`, Definition). -/
public noncomputable def renyi2Entropy (p : PMF α) : ℝ :=
  -Real.logb 2 (collisionProbability p)

/-- `2^{-H₂(p)}` equals the collision probability `∑ a, p(a)²`. -/
public theorem two_rpow_neg_renyi2Entropy (p : PMF α) :
    (2 : ℝ) ^ (-renyi2Entropy p) = collisionProbability p := by
  rw [renyi2Entropy, neg_neg,
    Real.rpow_logb two_pos (by norm_num) (collisionProbability_pos p)]

/-- **Fact (`fact:renyi`, part 1)**: `H_∞(p) ≤ H₂(p)`. -/
public theorem minEntropy_le_renyi2Entropy (p : PMF α) :
    minEntropy p ≤ renyi2Entropy p := by
  rw [renyi2Entropy, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (collisionProbability_pos p)]
  exact collisionProbability_le_rpow_neg_minEntropy p

/-- **Fact (`fact:renyi`, part 2)**: `H₂(p) ≤ H(p)`. -/
public theorem renyi2Entropy_le_shannonEntropy [Finite α] (p : PMF α) :
    renyi2Entropy p ≤ shannonEntropy p := by
  let _ := Fintype.ofFinite α
  set c := collisionProbability p
  have hc_pos : 0 < c := collisionProbability_pos p
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum :
      ∑ a, (p a).toReal * Real.log ((p a).toReal / c) ≤ 0 := by
    have hpt (a : α) :
        (p a).toReal * Real.log ((p a).toReal / c) ≤ (p a).toReal ^ 2 / c - (p a).toReal := by
      by_cases hp : p a = 0
      · simp [hp]
      · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p a)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hc_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hrhs : (p a).toReal * ((p a).toReal / c - 1) =
            (p a).toReal ^ 2 / c - (p a).toReal := by ring
        linarith
    calc ∑ a, (p a).toReal * Real.log ((p a).toReal / c)
        ≤ ∑ a, ((p a).toReal ^ 2 / c - (p a).toReal) := Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (∑ a, (p a).toReal ^ 2) / c - ∑ a, (p a).toReal := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = c / c - 1 := by rw [← collisionProbability_eq_sum, sum_toReal]
      _ = 0 := by rw [div_self hc_pos.ne', sub_self]
  have hlhs :
      ∑ a, (p a).toReal * Real.log ((p a).toReal / c) =
        Real.log 2 * (renyi2Entropy p - shannonEntropy p) := by
    have hpt (a : α) :
        (p a).toReal * Real.log ((p a).toReal / c) =
          -(Real.negMulLog (p a).toReal) - (p a).toReal * Real.log c := by
      by_cases hp : p a = 0
      · simp [hp]
      · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p a)
        rw [Real.log_div hp_pos.ne' hc_pos.ne', Real.negMulLog]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_toReal,
      one_mul]
    rw [renyi2Entropy, shannonEntropy, entropy_eq_sum, Real.logb]
    field_simp [hlog2_pos.ne']
    ring
  rw [hlhs] at hsum
  nlinarith

/-- Conditional specialization of `fact:renyi`: `H_∞(A | B = b) ≤ H₂(A | B = b)` for any `b`. -/
public theorem minEntropy_le_renyi2Entropy_cond (joint : PMF (β × α)) (b : β) :
    minEntropy (conditionalSnd joint b) ≤ renyi2Entropy (conditionalSnd joint b) :=
  minEntropy_le_renyi2Entropy (conditionalSnd joint b)

/-- Min-entropy of the uniform distribution on a nonempty finite type is `log₂ |α|`. -/
public theorem minEntropy_uniformOfFintype_eq [Fintype α] [Nonempty α] :
    minEntropy (uniformOfFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [minEntropy, minEntropy_uniformOfFintype]

/-- Elementary log-sum bound on a subset `E ⊆ S` against the uniform distribution on `S`:
`∑ a ∈ E, p(a) log₂(p(a) · |S|) ≥ p(E) log₂(p(E))`. -/
private theorem sum_subset_kl_ge_mul_logb (p : PMF α) {S E : Finset α}
    (hS : S.Nonempty) (hES : E ⊆ S) :
    let q := ∑ a ∈ E, (p a).toReal
    q * Real.logb 2 q ≤
      ∑ a ∈ E, (p a).toReal * Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
  classical
  intro q
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hq_nonneg : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · have hzero : ∀ a ∈ E, (p a).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hq0.symm
    have hlhs : q * Real.logb 2 q = 0 := by rw [← hq0, zero_mul]
    rw [hlhs]
    exact (Finset.sum_eq_zero fun a ha ↦ by rw [hzero a ha, zero_mul]).ge
  · -- Apply `log((q / |S|) / p(a)) ≤ (q / |S|) / p(a) - 1` on supported `a ∈ E`.
    have hineq :
        ∑ a ∈ E, (p a).toReal * Real.log ((q / S.card) / (p a).toReal) ≤ 0 := by
      have hpt (a : α) (ha : a ∈ E) :
          (p a).toReal * Real.log ((q / S.card) / (p a).toReal) ≤
            q / S.card - (p a).toReal := by
        by_cases hp : (p a).toReal = 0
        · rw [hp, zero_mul, sub_zero]
          positivity
        · have hp_pos : 0 < (p a).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hq_pos hcard_pos) hp_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
          have hrhs : (p a).toReal * ((q / S.card) / (p a).toReal - 1) =
              q / S.card - (p a).toReal := by
            field_simp [hp_pos.ne']
          linarith
      calc ∑ a ∈ E, (p a).toReal * Real.log ((q / S.card) / (p a).toReal)
          ≤ ∑ a ∈ E, (q / S.card - (p a).toReal) := Finset.sum_le_sum hpt
        _ = (E.card : ℝ) * (q / S.card) - q := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (q / S.card) - q := by
            have hcard_le : (E.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hES
            have := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hq_pos.le hcard_pos.le)
            linarith
        _ = 0 := by
            rw [mul_div_cancel₀ _ hcard_pos.ne', sub_self]
    have hrewrite :
        ∑ a ∈ E, (p a).toReal * Real.log ((q / S.card) / (p a).toReal) =
          q * Real.log q -
            ∑ a ∈ E, (p a).toReal *
              Real.log ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
      have hpt (a : α) (ha : a ∈ E) :
          (p a).toReal * Real.log ((q / S.card) / (p a).toReal) =
            (p a).toReal * Real.log q -
              (p a).toReal * Real.log ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
        by_cases hp : p a = 0
        · simp [hp]
        · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p a)
          have haS : a ∈ S := hES ha
          have hu : ((uniformOfFinset S hS) a).toReal = (S.card : ℝ)⁻¹ := by
            simp [uniformOfFinset_apply, haS]
          rw [hu, div_inv_eq_mul, Real.log_div (div_pos hq_pos hcard_pos).ne' hp_pos.ne',
            Real.log_div hq_pos.ne' hcard_pos.ne', Real.log_mul hp_pos.ne' hcard_pos.ne']
          ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hnat : q * Real.log q ≤
        ∑ a ∈ E, (p a).toReal *
          Real.log ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnat hlog2_pos.le
    simp only [Real.logb]
    rw [← mul_div_assoc]
    refine hdiv.trans_eq ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_div_assoc]

/-- Elementary monotonicity bound for `u ↦ u * log₂ u`: for `0 ≤ u ≤ v` with `0 < v`,
`u * log₂ u ≥ v * log₂ v + (u - v) * (1 / log 2 + log₂ v)`. -/
private theorem mul_logb_ge_tangent {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    v * Real.logb 2 v + (u - v) * ((Real.log 2)⁻¹ + Real.logb 2 v) ≤ u * Real.logb 2 u := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : v * Real.log v + (u - v) * (1 + Real.log v) ≤ u * Real.log u := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp only [zero_mul, Real.log_zero, zero_sub, neg_mul]
      linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
      have hrhs : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
      rw [Real.log_div hv.ne' hu_pos.ne'] at hmul
      linarith
  have hdiv := div_le_div_of_nonneg_right hnat hlog2_pos.le
  simp only [Real.logb]
  have h1 : (v * Real.log v + (u - v) * (1 + Real.log v)) / Real.log 2 =
      v * (Real.log v / Real.log 2) + (u - v) * ((Real.log 2)⁻¹ + Real.log v / Real.log 2) := by
    field_simp [hlog2_pos.ne']
  have h2 : u * Real.log u / Real.log 2 = u * (Real.log u / Real.log 2) := by ring
  linarith

/-- **Claim (`cl:lowL2`, sharp `≤` form)**: If `D(p ‖ U_S) ≤ t` with `t > 1` and `α_p > 2`,
there exists an event `E ⊆ S` with `p(E) ≥ 1 - 1 / α_p` and
`H_∞(p|_E) ≥ log₂ |S| - 2 α_p t`. -/
public theorem exists_event_high_minEntropy_of_klDivBits_le [Fintype α]
    (p : PMF α) {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α))
    {t α_p : ℝ} (ht : 1 < t) (hα : 2 < α_p)
    (hkl : klDivBits p (uniformOfFinset S hS) ≤ t) :
    ∃ (E : Finset α) (hE : ∃ a ∈ (E : Set α), a ∈ p.support),
      E ⊆ S ∧
      1 - 1 / α_p ≤ (p.toOuterMeasure (E : Set α)).toReal ∧
      Real.logb 2 S.card - 2 * α_p * t ≤ minEntropy (p.filter (E : Set α) hE) := by
  classical
  have hα_pos : 0 < α_p := by linarith
  have hv_gt_half : (1 : ℝ) / 2 < 1 - 1 / α_p := by
    have : 1 / α_p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hα
    linarith
  have hv_pos : 0 < 1 - 1 / α_p := by linarith
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set v : ℝ := 1 - 1 / α_p
  set c : ℝ := 2 * α_p * t + Real.logb 2 v
  set E : Finset α := S.filter fun a ↦ (p a).toReal ≤ (2 : ℝ) ^ c / S.card
  have hES : E ⊆ S := Finset.filter_subset _ S
  -- Step 1: Show `p(E) ≥ v = 1 - 1 / α_p` by contradiction using the log-sum inequality.
  have hq_ge : v ≤ (p.toOuterMeasure (E : Set α)).toReal := by
    by_contra hlt
    push Not at hlt
    set q : ℝ := (p.toOuterMeasure (E : Set α)).toReal
    set r : ℝ := 1 - q
    have hq_eq : q = ∑ a ∈ E, (p a).toReal := by
      rw [show q = (p.toOuterMeasure (E : Set α)).toReal from rfl, toOuterMeasure_apply_toReal]
      calc _ = ∑ a : α, if a ∈ E then (p a).toReal else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha]
        _ = ∑ a ∈ E, (p a).toReal := by simp [Finset.sum_ite_mem]
    have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
    have hr_gt : 1 / α_p < r := by simp only [r, v] at hlt ⊢; linarith
    have hS_mass : ∑ a ∈ S, (p a).toReal = 1 := by
      rw [← sum_toReal p]
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
      have hp0 : p a = 0 := (p.apply_eq_zero_iff a).mpr fun ha ↦ haS (hsupp ha)
      simp [hp0]
    have hr_eq : r = ∑ a ∈ S \ E, (p a).toReal := by
      have hadd := Finset.sum_sdiff hES (f := fun a ↦ (p a).toReal)
      linarith
    -- Split `klDivBits` into `S \ E` and `E`.
    have hkl_split :
        klDivBits p (uniformOfFinset S hS) =
          (∑ a ∈ S \ E, (p a).toReal *
              Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal)) +
          (∑ a ∈ E, (p a).toReal *
              Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal)) := by
      rw [klDivBits]
      have hsub : ∑ a, (p a).toReal *
            Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) =
          ∑ a ∈ S, (p a).toReal *
            Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
        have hp0 : p a = 0 := (p.apply_eq_zero_iff a).mpr fun ha ↦ haS (hsupp ha)
        simp [hp0]
      rw [hsub, ← Finset.sum_sdiff hES]
    -- On `S \ E`, every point has `log₂(p(a) · |S|) > c`.
    have hheavy : r * c ≤ ∑ a ∈ S \ E, (p a).toReal *
        Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
      rw [hr_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_sdiff] at ha
      have haS : a ∈ S := ha.1
      have haNotE : ¬ (p a).toReal ≤ (2 : ℝ) ^ c / S.card := by
        intro hle
        exact ha.2 (Finset.mem_filter.mpr ⟨haS, hle⟩)
      push Not at haNotE
      have hp_pos : 0 < (p a).toReal := lt_trans (by positivity) haNotE
      have hu : ((uniformOfFinset S hS) a).toReal = (S.card : ℝ)⁻¹ := by
        simp [uniformOfFinset_apply, haS]
      have hgt : (2 : ℝ) ^ c < (p a).toReal / ((uniformOfFinset S hS) a).toReal := by
        rw [hu, div_inv_eq_mul]
        exact (div_lt_iff₀ hcard_pos).mp haNotE
      have hlog_ge : c ≤ Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) :=
        (Real.le_logb_iff_rpow_le (by norm_num) (lt_trans (by positivity) hgt)).mpr hgt.le
      exact mul_le_mul_of_nonneg_left hlog_ge hp_pos.le
    -- On `E`, the log-sum inequality gives `≥ q * log₂ q`.
    have hlight : q * Real.logb 2 q ≤ ∑ a ∈ E, (p a).toReal *
        Real.logb 2 ((p a).toReal / ((uniformOfFinset S hS) a).toReal) := by
      simpa only [hq_eq] using sum_subset_kl_ge_mul_logb p hS hES
    -- Combine via tangent bound at `v = 1 - 1 / α_p`.
    have htan := mul_logb_ge_tangent hq_nonneg hlt.le hv_pos
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
      have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [one_div, Real.log_inv] at h1
      linarith
    have hinv_log2_lt : (Real.log 2)⁻¹ < 2 := by
      rw [inv_lt_comm₀ (Real.log_pos (by norm_num)) (by norm_num)]
      simpa only [one_div] using hlog2_gt
    have hlogb_v : -1 < Real.logb 2 v := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hv_pos]
      norm_num
      exact hv_gt_half
    have hslope : 0 < c - ((Real.log 2)⁻¹ + Real.logb 2 v) := by
      have : 4 < 2 * α_p * t := by nlinarith
      simp only [c]; linarith
    have hcomb :
        r * c + q * Real.logb 2 q ≥
          (1 / α_p) * c + v * Real.logb 2 v +
            (r - 1 / α_p) * (c - ((Real.log 2)⁻¹ + Real.logb 2 v)) := by
      have hqv : q - v = -(r - 1 / α_p) := by simp only [r, v]; ring
      nlinarith [htan]
    have hbase : (1 / α_p) * c + v * Real.logb 2 v = 2 * t + Real.logb 2 v := by
      simp only [c, v]
      field_simp [hα_pos.ne']
      ring
    have hpos_extra : 0 < (r - 1 / α_p) * (c - ((Real.log 2)⁻¹ + Real.logb 2 v)) :=
      mul_pos (by linarith) hslope
    linarith
  -- Step 2: Deduce `E` hits `p.support` and bound `minEntropy (p.filter E hE)`.
  have hE : ∃ a ∈ (E : Set α), a ∈ p.support :=
    (toOuterMeasure_toReal_pos_iff p (E : Set α)).mp (lt_of_lt_of_le hv_pos hq_ge)
  refine ⟨E, hE, hES, hq_ge, ?_⟩
  rw [le_minEntropy_iff]
  intro a
  rw [filter_apply_toReal]
  split_ifs with ha
  · have haE : a ∈ E := ha
    have hpa : (p a).toReal ≤ (2 : ℝ) ^ c / S.card := (Finset.mem_filter.mp haE).2
    have hdiv : (p a).toReal / (p.toOuterMeasure (E : Set α)).toReal ≤
        ((2 : ℝ) ^ c / S.card) / v :=
      div_le_div₀ (by positivity) hpa hv_pos hq_ge
    refine hdiv.trans_eq ?_
    rw [show c = 2 * α_p * t + Real.logb 2 v from rfl, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hv_pos,
      show -(Real.logb 2 S.card - 2 * α_p * t) = 2 * α_p * t + -Real.logb 2 S.card by ring,
      Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hcard_pos]
    field_simp [hv_pos.ne', hcard_pos.ne']
  · positivity

/-- **Claim (`cl:lowL2`)**: Exact statement from `preliminary.tex` (lines 120–126) for
`D(p ‖ U_S) < t` with `t > 1` and `α_p > 2`. -/
public theorem exists_event_high_minEntropy_of_klDivBits_lt [Fintype α]
    (p : PMF α) {S : Finset α} (hS : S.Nonempty) (hsupp : p.support ⊆ (S : Set α))
    {t α_p : ℝ} (ht : 1 < t) (hα : 2 < α_p)
    (hkl : klDivBits p (uniformOfFinset S hS) < t) :
    ∃ (E : Finset α) (hE : ∃ a ∈ (E : Set α), a ∈ p.support),
      E ⊆ S ∧
      1 - 1 / α_p ≤ (p.toOuterMeasure (E : Set α)).toReal ∧
      Real.logb 2 S.card - 2 * α_p * t ≤ minEntropy (p.filter (E : Set α) hE) :=
  exists_event_high_minEntropy_of_klDivBits_le p hS hsupp ht hα hkl.le

/-- Average min-entropy `H̃_∞(A | B) = -log₂ E_{b ~ B}[2^{-H_∞(A | B = b)}]` for a joint law
`joint : PMF (β × α)` with conditioning variable `B` in the first component
(`preliminary.tex`, Definition, lines 151–155). -/
public noncomputable def avgMinEntropy [Fintype β] (joint : PMF (β × α)) : ℝ :=
  -Real.logb 2 (∑ b, ((joint.map Prod.fst) b).toReal *
    (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)))

/-- The expectation inside `avgMinEntropy` is strictly positive. -/
public theorem sum_rpow_neg_minEntropy_pos [Fintype β] (joint : PMF (β × α)) :
    0 < ∑ b, ((joint.map Prod.fst) b).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)) := by
  obtain ⟨⟨b₀, a₀⟩, hba⟩ := joint.support_nonempty
  have hb₀ : (joint.map Prod.fst) b₀ ≠ 0 := by
    intro h0
    exact (PMF.mem_support_iff joint (b₀, a₀)).mp hba
      (le_antisymm (h0 ▸ apply_le_map_fst joint b₀ a₀) bot_le)
  have hterm_pos : 0 < ((joint.map Prod.fst) b₀).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b₀)) :=
    mul_pos (ENNReal.toReal_pos hb₀ (PMF.apply_ne_top _ _)) (by positivity)
  exact lt_of_lt_of_le hterm_pos <|
    Finset.single_le_sum (f := fun b ↦ ((joint.map Prod.fst) b).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) (Finset.mem_univ b₀)

/-- `2^{-H̃_∞(A | B)} = E_{b ~ B}[2^{-H_∞(A | B = b)}]`. -/
public theorem two_rpow_neg_avgMinEntropy [Fintype β] (joint : PMF (β × α)) :
    (2 : ℝ) ^ (-avgMinEntropy joint) =
      ∑ b, ((joint.map Prod.fst) b).toReal *
        (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)) := by
  rw [avgMinEntropy, neg_neg,
    Real.rpow_logb two_pos (by norm_num) (sum_rpow_neg_minEntropy_pos joint)]

/-- **Proposition (`prop:l-2-min`)**: Expected conditional collision probability is bounded by
`2^{-H̃_∞(A | B)}`. -/
public theorem expect_collisionProbability_le_two_pow_neg_avgMinEntropy [Fintype β]
    (joint : PMF (β × α)) :
    ∑ b, ((joint.map Prod.fst) b).toReal * collisionProbability (conditionalSnd joint b) ≤
      (2 : ℝ) ^ (-avgMinEntropy joint) := by
  rw [two_rpow_neg_avgMinEntropy]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (collisionProbability_le_rpow_neg_minEntropy (conditionalSnd joint b)) ENNReal.toReal_nonneg

/-- Marginal min-entropy is at most joint min-entropy: `H_∞(A) ≤ H_∞(B, A)`. -/
public theorem minEntropy_map_snd_le_minEntropy (joint : PMF (β × α)) :
    minEntropy (joint.map Prod.snd) ≤ minEntropy joint := by
  rw [le_minEntropy_iff]
  rintro ⟨b, a⟩
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (le_map_apply joint Prod.snd (b, a))).trans
    (toReal_apply_le_rpow_neg_minEntropy (joint.map Prod.snd) a)

/-- **Lemma (`lem:dors`, Lemma 2.2 of Dodis–Ostrovsky–Reyzin–Smith 2008)**:
If `B` takes values in a set `S` of size at most `2^λ`, then
`H̃_∞(A | B) ≥ H_∞(B, A) - λ ≥ H_∞(A) - λ`. -/
public theorem avgMinEntropy_ge_minEntropy_sub_of_support_subset [Fintype β] [Finite α]
    (joint : PMF (β × α)) {S : Finset β} (hsupp : (joint.map Prod.fst).support ⊆ (S : Set β))
    {lam : ℝ} (hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ lam) :
    minEntropy joint - lam ≤ avgMinEntropy joint := by
  classical
  rw [avgMinEntropy, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (sum_rpow_neg_minEntropy_pos joint)]
  have hpt (b : β) :
      ((joint.map Prod.fst) b).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)) ≤
        if b ∈ S then (2 : ℝ) ^ (-minEntropy joint) else 0 := by
    by_cases hb : b ∈ (joint.map Prod.fst).support
    · have hbS : b ∈ S := hsupp hb
      rw [ite_eq_left hbS]
      obtain ⟨a, ha_supp, ha_eq⟩ := exists_surprisal_eq_minEntropy (conditionalSnd joint b)
      have ha_mass : ((conditionalSnd joint b) a).toReal =
          (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)) := by
        rw [minEntropy, ← ha_eq, surprisal, neg_neg,
          Real.rpow_logb two_pos (by norm_num)
            (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha_supp) (PMF.apply_ne_top _ _))]
      rw [← ha_mass, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
      exact toReal_apply_le_rpow_neg_minEntropy joint (b, a)
    · have hb0 : (joint.map Prod.fst) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
      rw [hb0, ENNReal.toReal_zero, zero_mul]
      split_ifs <;> positivity
  calc ∑ b, ((joint.map Prod.fst) b).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b))
      ≤ ∑ b, (if b ∈ S then (2 : ℝ) ^ (-minEntropy joint) else 0) :=
        Finset.sum_le_sum fun b _ ↦ hpt b
    _ = (S.card : ℝ) * (2 : ℝ) ^ (-minEntropy joint) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ lam * (2 : ℝ) ^ (-minEntropy joint) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℝ) ^ (-(minEntropy joint - lam)) := by
        rw [← Real.rpow_add two_pos]; ring_nf

/-- **Lemma (`lem:dors`)**, standard full-type version: if `|β| ≤ 2^λ`, then
`H_∞(A) - λ ≤ H_∞(B, A) - λ ≤ H̃_∞(A | B)`. -/
public theorem avgMinEntropy_ge_minEntropy_sub [Fintype β] [Finite α]
    (joint : PMF (β × α)) {lam : ℝ} (hcard : (Fintype.card β : ℝ) ≤ (2 : ℝ) ^ lam) :
    minEntropy (joint.map Prod.snd) - lam ≤ minEntropy joint - lam ∧
      minEntropy joint - lam ≤ avgMinEntropy joint := by
  refine ⟨sub_le_sub_right (minEntropy_map_snd_le_minEntropy joint) lam, ?_⟩
  exact avgMinEntropy_ge_minEntropy_sub_of_support_subset joint (S := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (by simpa using hcard)

/-- **Lemma (`lem:collision`)**: If `B` has at most `2^λ` possible values, then
`E_{b ~ B}[∑_a Pr[A = a | B = b]²] ≤ 2^{-H_∞(A) + λ}`. -/
public theorem expect_collisionProbability_le_two_pow_neg_minEntropy_add [Fintype β] [Finite α]
    (joint : PMF (β × α)) {lam : ℝ} (hcard : (Fintype.card β : ℝ) ≤ (2 : ℝ) ^ lam) :
    ∑ b, ((joint.map Prod.fst) b).toReal * collisionProbability (conditionalSnd joint b) ≤
      (2 : ℝ) ^ (-minEntropy (joint.map Prod.snd) + lam) := by
  have h1 := expect_collisionProbability_le_two_pow_neg_avgMinEntropy joint
  have h2 := avgMinEntropy_ge_minEntropy_sub joint hcard
  have hle : minEntropy (joint.map Prod.snd) - lam ≤ avgMinEntropy joint := h2.1.trans h2.2
  refine h1.trans ?_
  rw [show -minEntropy (joint.map Prod.snd) + lam =
    -(minEntropy (joint.map Prod.snd) - lam) by ring]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle)

/-! ### Walsh–Hadamard Character and Lindsey's Lemma (`cl:hadamard`) -/

/-- The Walsh–Hadamard character `χ_u(x) = (-1)^(u ⬝ᵥ x)` on `𝔽₂ⁿ`. -/
@[expose] public def chi {n : ℕ} (u x : Fin n → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (u ⬝ᵥ x).val

/-- `χ_u(x)` takes values in `{±1}`. -/
public theorem chi_eq_one_or_neg_one {n : ℕ} (u x : Fin n → ZMod 2) :
    chi u x = 1 ∨ chi u x = -1 := by
  unfold chi
  exact neg_one_pow_eq_or ℝ (u ⬝ᵥ x).val

/-- `|χ_u(x)| = 1`. -/
@[simp] public theorem abs_chi {n : ℕ} (u x : Fin n → ZMod 2) : |chi u x| = 1 := by
  rcases chi_eq_one_or_neg_one u x with h | h <;> simp [h]

/-- `χ_u(x) = 1 ↔ u ⬝ᵥ x = 0` and `χ_u(x) = -1 ↔ u ⬝ᵥ x = 1`. -/
public theorem chi_eq_ite {n : ℕ} (u x : Fin n → ZMod 2) :
    chi u x = if u ⬝ᵥ x = 1 then -1 else 1 := by
  unfold chi
  generalize u ⬝ᵥ x = z
  fin_cases z
  · change (-1 : ℝ) ^ (0 : ZMod 2).val = if (0 : ZMod 2) = 1 then -1 else 1
    simp
  · change (-1 : ℝ) ^ (1 : ZMod 2).val = if (1 : ZMod 2) = 1 then -1 else 1
    simp [show (1 : ZMod 2).val = 1 from rfl]

/-- The `2ⁿ × 2ⁿ` Walsh–Hadamard matrix `H_{u, x} = (-1)^(u ⬝ᵥ x)`. -/
@[expose] public def hadamardMatrix (n : ℕ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  Matrix.of fun u x ↦ chi u x

/-- **Claim (`cl:hadamard`, Lindsey's Lemma in `ℓ₂` form)**:
For any real vectors `P, Q` on `𝔽₂ⁿ`,
`|Pᵀ H Q| ≤ ‖P‖₂ · ‖Q‖₂ · 2^{n/2}`. -/
public theorem lindsey_hadamard_l2 {n : ℕ} (P Q : (Fin n → ZMod 2) → ℝ) :
    |∑ u, ∑ x, P u * chi u x * Q x| ≤
      Real.sqrt (∑ u, P u ^ 2) * Real.sqrt (∑ x, Q x ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  set f : (Fin n → ZMod 2) → ℝ := fun u ↦ ∑ x, chi u x * Q x
  have hrewrite : ∑ u, ∑ x, P u * chi u x * Q x = ∑ u, P u * f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [f, Finset.mul_sum, mul_assoc]
  -- Expand `∑ u, (f u)^2 = 2^n * ∑ x, (Q x)^2` by character orthogonality.
  have hnorm_f : ∑ u, f u ^ 2 = (2 : ℝ) ^ n * ∑ x, Q x ^ 2 := by
    calc ∑ u, f u ^ 2
        = ∑ u, ∑ x, ∑ y, Q x * Q y * (-1 : ℝ) ^ (u ⬝ᵥ (x + y)).val := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [f, sq, Finset.sum_mul_sum, chi, dotProduct_add, ZMod.neg_one_pow_val_add]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x, ∑ y, Q x * Q y * ∑ u, (-1 : ℝ) ^ (u ⬝ᵥ (x + y)).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ x, ∑ y, Q x * Q y * (if x + y = 0 then (2 : ℝ) ^ n else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Matrix.sum_neg_one_pow_val_dotProduct, Fintype.card_fin]
      _ = ∑ x, Q x ^ 2 * (2 : ℝ) ^ n := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hneg (z : Fin n → ZMod 2) : -z = z := by
            funext i
            simp only [Pi.neg_apply]
            generalize z i = v
            fin_cases v <;> rfl
          rw [Finset.sum_eq_single x]
          · have hxx : x + x = 0 := by
              conv_lhs => rhs; rw [← hneg x]
              exact add_neg_cancel x
            simp [hxx, sq]
          · intro y _ hyx
            have hne : x + y ≠ 0 := by
              intro h0
              exact hyx ((eq_neg_of_add_eq_zero_right h0).trans (hneg x))
            simp [hne]
          · intro hx; exact absurd (Finset.mem_univ x) hx
      _ = (2 : ℝ) ^ n * ∑ x, Q x ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hcs : (∑ u, P u * f u) ^ 2 ≤ (∑ u, P u ^ 2) * ∑ u, f u ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P f
  rw [hrewrite, ← Real.sqrt_sq_eq_abs]
  have hrhs_nonneg :
      0 ≤ Real.sqrt (∑ u, P u ^ 2) * Real.sqrt (∑ x, Q x ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hP0 : 0 ≤ ∑ u, P u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ ∑ x, Q x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2sq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  calc (∑ u, P u * f u) ^ 2
      ≤ (∑ u, P u ^ 2) * ((2 : ℝ) ^ n * ∑ x, Q x ^ 2) := by rw [← hnorm_f]; exact hcs
    _ = (Real.sqrt (∑ u, P u ^ 2) * Real.sqrt (∑ x, Q x ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt hQ0, h2sq]
        ring

/-- **Claim (`cl:hadamard`)**, PMF specialization: for distributions `P, Q` on `𝔽₂ⁿ`,
`|Pᵀ H Q| ≤ √(collisionProbability P) · √(collisionProbability Q) · 2^{n/2}`. -/
public theorem lindsey_hadamard_pmf {n : ℕ} (P Q : PMF (Fin n → ZMod 2)) :
    |∑ u, ∑ x, (P u).toReal * chi u x * (Q x).toReal| ≤
      Real.sqrt (collisionProbability P) * Real.sqrt (collisionProbability Q) *
        (2 : ℝ) ^ ((n : ℝ) / 2) := by
  simpa only [collisionProbability_eq_sum] using
    lindsey_hadamard_l2 (fun u ↦ (P u).toReal) (fun x ↦ (Q x).toReal)

end Papers.arxiv_2509_02730
