module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Theory Preliminaries for `arxiv-2510.17717`

Formalizes Section 2.1 of Young Kun Ko, *Unifying the Landscape of Super-Logarithmic Dynamic
Cell-Probe Lower Bounds* (`arXiv:2510.17717`, `main.tex:416-507`), building directly on
`Cslib.Probability.PMF`'s entropy, conditional entropy, mutual information, KL-divergence, and
statistical-distance APIs.

## Main definitions

* `Papers.arxiv_2510_17717.klDivBits`: finite-support Kullback–Leibler divergence in bits.
* `Papers.arxiv_2510_17717.l1Dist`: `ℓ₁` distance `∑ a, |p a - q a|` between finite PMFs.

## Main results

* `Papers.arxiv_2510_17717.fact_conditioning_decreases_entropy` (`fact:conditioningentropy`).
* `Papers.arxiv_2510_17717.fact_kl_mutual` (`fact:KL_Mutual`): conditional mutual information as
  expected conditional KL-divergence in bits.
* `Papers.arxiv_2510_17717.fact_pinsker` (`fact:pinsker`): Pinsker's inequality in bits.
* `Papers.arxiv_2510_17717.fact_chain_rule` (`fact:chainrule`): chain rule for conditional mutual
  information.
* `Papers.arxiv_2510_17717.fact_chain_rule_mono` (`fact:chainrule1`) and
  `Papers.arxiv_2510_17717.fact_chain_rule_anti` (`fact:chainrule2`).
* Direct-sum, conditional-Pinsker, and event-conditioning `ℓ₁` bounds used in Section 3.2.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {α β γ δ Ω : Type*}

/-! ### Core definitions (Section 2.1, `main.tex:421-455`) -/

/-- Kullback–Leibler divergence between finite distributions `p` and `q`, measured in bits
(`main.tex:450-455`). -/
@[expose] noncomputable def klDivBits [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal)

theorem klDivBits_eq_sum [Fintype α] (p q : PMF α) :
    klDivBits p q = ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) := rfl

/-- The `ℓ₁` distance `‖p - q‖₁ = ∑ a, |p(a) - q(a)|` between finite distributions. -/
@[expose] noncomputable def l1Dist [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a, |(p a).toReal - (q a).toReal|

theorem l1Dist_eq_sum [Fintype α] (p q : PMF α) :
    l1Dist p q = ∑ a, |(p a).toReal - (q a).toReal| := rfl

theorem l1Dist_eq_two_mul_dist [Fintype α] (p q : PMF α) :
    l1Dist p q = 2 * dist p q := by
  rw [l1Dist, dist_eq]
  ring

theorem l1Dist_nonneg [Fintype α] (p q : PMF α) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_le_two [Fintype α] (p q : PMF α) : l1Dist p q ≤ 2 := by
  rw [l1Dist_eq_two_mul_dist]
  linarith [dist_le_one p q]

theorem l1Dist_comm [Fintype α] (p q : PMF α) : l1Dist p q = l1Dist q p := by
  simp only [l1Dist, abs_sub_comm]

theorem l1Dist_triangle [Fintype α] (p q r : PMF α) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  simp only [l1Dist_eq_two_mul_dist]
  linarith [dist_triangle p q r]

theorem klDivBits_eq_sum_div_log_two [Fintype α] (p q : PMF α) :
    klDivBits p q = (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 := by
  simp only [klDivBits, Real.logb, mul_div_assoc, Finset.sum_div]

theorem klDivBits_nonneg [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ klDivBits p q := by
  rw [klDivBits_eq_sum_div_log_two]
  exact div_nonneg (sum_mul_log_div_nonneg h) (Real.log_nonneg (by norm_num))

/-! ### Section 2.1 Facts (`main.tex:432-507`) -/

/-- **Fact (`fact:conditioningentropy`, `main.tex:432-437`)**: conditioning decreases Shannon
entropy, `H(X | Y) ≤ H(X)`. -/
theorem fact_conditioning_decreases_entropy [Finite α] [Finite β] (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) :=
  conditionalEntropy_le_entropy_map_snd joint

/-- **Fact (`fact:pinsker`, `main.tex:468-473`)**: Pinsker's inequality in bits,
`‖P - Q‖_TV = (1 / 2) ‖P - Q‖₁ ≤ √(D_KL(P ‖ Q) / (2 log₂ e))`. -/
theorem fact_pinsker [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q = (1 / 2) * l1Dist p q ∧
      dist p q ≤ Real.sqrt ((1 / (2 * Real.logb 2 (Real.exp 1))) * klDivBits p q) := by
  refine ⟨by rw [l1Dist_eq_two_mul_dist]; ring, ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hrhs : (1 / (2 * Real.logb 2 (Real.exp 1))) * klDivBits p q =
      (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 := by
    rw [hlogb, klDivBits_eq_sum_div_log_two]
    field_simp
  rw [hrhs]
  exact Real.le_sqrt_of_sq_le (by linarith [two_mul_dist_sq_le_sum_mul_log_div h])

/-- `ℓ₁` form of Pinsker's inequality in bits: `‖p - q‖₁ ≤ √(2 ln 2 · D_KL(p ‖ q))`. -/
theorem l1Dist_le_sqrt_two_mul_log_two_klDivBits [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    l1Dist p q ≤ Real.sqrt (2 * Real.log 2 * klDivBits p q) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp := two_mul_dist_sq_le_sum_mul_log_div h
  rw [l1Dist_eq_two_mul_dist]
  refine Real.le_sqrt_of_sq_le ?_
  rw [klDivBits_eq_sum_div_log_two]
  have hmul : 2 * Real.log 2 *
      ((∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2) =
      2 * ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
    field_simp
  rw [hmul]
  nlinarith

/-- Convenient `ℓ₁` Pinsker bound in bits: `‖p - q‖₁ ≤ 2 √(D_KL(p ‖ q))`. -/
theorem l1Dist_le_two_sqrt_klDivBits [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    l1Dist p q ≤ 2 * Real.sqrt (klDivBits p q) := by
  have hkl : 0 ≤ klDivBits p q := klDivBits_nonneg h
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
  calc l1Dist p q
      ≤ Real.sqrt (2 * Real.log 2 * klDivBits p q) :=
        l1Dist_le_sqrt_two_mul_log_two_klDivBits h
    _ ≤ Real.sqrt (4 * klDivBits p q) := by
        apply Real.sqrt_le_sqrt
        nlinarith
    _ = 2 * Real.sqrt (klDivBits p q) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Mutual information is symmetric: `I(A; B) = I(B; A)`. -/
theorem mutualInfo_symm [Finite α] [Finite β] (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (ν.map fun ω => (A ω, B ω)) = mutualInfo (ν.map fun ω => (B ω, A ω)) := by
  rw [mutualInfo_map, mutualInfo_map,
    entropy_map_eq_of_comp ν (F := fun ω => (B ω, A ω)) (G := fun ω => (A ω, B ω))
      (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)]
  ring

/-- Conditional mutual information is symmetric: `I(A; B | C) = I(B; A | C)`. -/
theorem condMutualInfo_symm [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, B ω, A ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := fun ω => (C ω, B ω, A ω)) (G := fun ω => (C ω, A ω, B ω))
      (e := Prod.map id Prod.swap) (Function.injective_id.prodMap Prod.swap_injective)
      (fun _ _ => rfl)]
  ring

/-- **Fact (`fact:chainrule`, `main.tex:477-482`)**: chain rule for conditional mutual information,
`I(A, D; B | C) = I(D; B | C) + I(A; B | C, D)`. -/
theorem fact_chain_rule [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, (A ω, D ω), B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, D ω, B ω)) +
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) := by
  simp only [condMutualInfo_map]
  have e1 : entropy (ν.map fun ω => (C ω, (A ω, D ω))) =
      entropy (ν.map fun ω => ((C ω, D ω), A ω)) :=
    (entropy_map_eq_of_comp ν (F := fun ω => (C ω, (A ω, D ω))) (G := fun ω => ((C ω, D ω), A ω))
      (e := fun t : γ × α × δ => ((t.1, t.2.2), t.2.1))
      (fun ⟨c1, a1, d1⟩ ⟨c2, a2, d2⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
      (fun _ _ => rfl)).symm
  have e2 : entropy (ν.map fun ω => (C ω, (A ω, D ω), B ω)) =
      entropy (ν.map fun ω => ((C ω, D ω), A ω, B ω)) :=
    (entropy_map_eq_of_comp ν (F := fun ω => (C ω, (A ω, D ω), B ω))
      (G := fun ω => ((C ω, D ω), A ω, B ω))
      (e := fun t : γ × (α × δ) × β => ((t.1, t.2.1.2), t.2.1.1, t.2.2))
      (fun ⟨c1, ⟨a1, d1⟩, b1⟩ ⟨c2, ⟨a2, d2⟩, b2⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext (Prod.ext h.2.1 h.1.2) h.2.2))
      (fun _ _ => rfl)).symm
  have e3 : entropy (ν.map fun ω => (C ω, D ω, B ω)) =
      entropy (ν.map fun ω => ((C ω, D ω), B ω)) :=
    (entropy_map_eq_of_comp ν (F := fun ω => (C ω, D ω, B ω))
      (G := fun ω => ((C ω, D ω), B ω))
      (e := fun t : γ × δ × β => ((t.1, t.2.1), t.2.2))
      (Equiv.prodAssoc γ δ β).symm.injective (fun _ _ => rfl)).symm
  linarith

/-- Monotonicity of conditional mutual information under adjoining a variable:
`I(A; B | C) ≤ I(A, D; B | C)`. -/
theorem condMutualInfo_le_pair [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => (C ω, (A ω, D ω), B ω)) := by
  have hswap : condMutualInfo (ν.map fun ω => (C ω, (A ω, D ω), B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, (D ω, A ω), B ω)) := by
    rw [condMutualInfo_symm, condMutualInfo_symm ν C (fun ω => (D ω, A ω)) B]
    exact condMutualInfo_map_congr ν C B (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  rw [hswap, fact_chain_rule]
  linarith [condMutualInfo_nonneg (ν.map fun ω => ((C ω, A ω), D ω, B ω))]

/-- **Fact (`fact:chainrule1`, `main.tex:484-494`)**: if `I(B; D | C) = 0`, then
`I(A; B | C) ≤ I(A; B | C, D)`. -/
theorem fact_chain_rule_mono [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (h0 : condMutualInfo (ν.map fun ω => (C ω, B ω, D ω)) = 0) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) := by
  have h1 := condMutualInfo_le_pair ν A B C D
  have h2 := fact_chain_rule ν A B C D
  rw [condMutualInfo_symm ν C D B, h0, zero_add] at h2
  linarith

/-- **Fact (`fact:chainrule2`, `main.tex:497-507`)**: if `I(B; D | A, C) = 0`, then
`I(A; B | C, D) ≤ I(A; B | C)`. -/
theorem fact_chain_rule_anti [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (h0 : condMutualInfo (ν.map fun ω => ((C ω, A ω), B ω, D ω)) = 0) :
    condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) := by
  have h1 := fact_chain_rule ν A B C D
  have h2 := fact_chain_rule ν D B C A
  have hswap : condMutualInfo (ν.map fun ω => (C ω, (A ω, D ω), B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, (D ω, A ω), B ω)) := by
    rw [condMutualInfo_symm, condMutualInfo_symm ν C (fun ω => (D ω, A ω)) B]
    exact condMutualInfo_map_congr ν C B (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  rw [condMutualInfo_symm ν (fun ω => (C ω, A ω)) D B, h0, add_zero] at h2
  have hnn := condMutualInfo_nonneg (ν.map fun ω => (C ω, D ω, B ω))
  linarith

/-! ### KL-Divergence Representation of Mutual Information (`fact:KL_Mutual`) -/

/-- Support inclusion of conditional distribution `A | B = b` in marginal `A`. -/
theorem support_conditionalSnd_subset_map_snd (joint : PMF (β × α)) {b : β}
    (hb : b ∈ (joint.map Prod.fst).support) :
    (conditionalSnd joint b).support ⊆ (joint.map Prod.snd).support := by
  intro a ha
  rw [mem_support_conditionalSnd_iff joint b hb] at ha
  rw [PMF.support_map]
  exact ⟨(b, a), ha, rfl⟩

/-- Unconditioned `fact:KL_Mutual`: `I(A; B) = E_b [D_KL(A|_{B=b} ‖ A)]`. -/
theorem mutualInfo_eq_expect_klDivBits [Fintype α] [Fintype β] (joint : PMF (β × α)) :
    mutualInfo joint =
      ∑ b, ((joint.map Prod.fst) b).toReal *
        klDivBits (conditionalSnd joint b) (joint.map Prod.snd) := by
  classical
  have hmi : mutualInfo joint =
      entropy (joint.map Prod.snd) - conditionalEntropy joint :=
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy joint
  rw [hmi, entropy_eq_sum_surprisal, conditionalEntropy_eq_sum]
  have hsum_snd : ∑ a, ((joint.map Prod.snd) a).toReal * surprisal (joint.map Prod.snd) a =
      ∑ b, ((joint.map Prod.fst) b).toReal *
        ∑ a, (conditionalSnd joint b a).toReal * surprisal (joint.map Prod.snd) a := by
    have h1 := sum_map_mul joint Prod.snd (fun a => surprisal (joint.map Prod.snd) a)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  rw [hsum_snd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : (joint.map Prod.fst) b = 0
  · simp [hb]
  have hb' : b ∈ (joint.map Prod.fst).support := hb
  rw [← mul_sub, entropy_eq_sum_surprisal, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : conditionalSnd joint b a = 0
  · simp [ha]
  have ha' : a ∈ (conditionalSnd joint b).support := ha
  have hqa : (joint.map Prod.snd) a ≠ 0 := support_conditionalSnd_subset_map_snd joint hb' ha'
  have hp_pos : (conditionalSnd joint b a).toReal ≠ 0 := by ennreal_to_real using ha
  have hq_pos : ((joint.map Prod.snd) a).toReal ≠ 0 := by ennreal_to_real using hqa
  rw [surprisal, surprisal, Real.logb_div hp_pos hq_pos]
  ring

/-- Conditional mutual information expressed as expected mutual information given `C = c`. -/
theorem condMutualInfo_eq_expect_mutualInfo [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ c, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (A ω, B ω)) := by
  have h1 := entropy_map_prodMk_eq_add_sum ν C A
  have h2 := entropy_map_prodMk_eq_add_sum ν C B
  have h3 := entropy_map_prodMk_eq_add_sum ν C (fun ω => (A ω, B ω))
  simp only [condMutualInfo_map, mutualInfo_map, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  linarith

/-- Conditioning first on `C = c` and then on `B = b` agrees with conditioning on `(C, B) = (c, b)`
whenever `(c, b)` has positive probability. -/
theorem conditionalSnd_conditionalSnd_eq
    (ν : PMF Ω) (C : Ω → γ) (B : Ω → β) {c : γ} {b : β}
    (hcb : (ν.map fun ω => (C ω, B ω)) (c, b) ≠ 0) :
    conditionalSnd ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (B ω, ω)) b =
      conditionalSnd (ν.map fun ω => ((C ω, B ω), ω)) (c, b) := by
  classical
  have hc : (ν.map C) c ≠ 0 := by
    intro h0
    have hle : (ν.map fun ω => (C ω, B ω)) (c, b) ≤ (ν.map C) c := by
      have hm : ν.map C = (ν.map fun ω => (C ω, B ω)).map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [hm]
      exact le_map_apply _ Prod.fst (c, b)
    exact hcb (le_antisymm (h0 ▸ hle) bot_le)
  have hbc : ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map B) b =
      (ν.map fun ω => (C ω, B ω)) (c, b) / (ν.map C) c := by
    rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    rw [conditionalSnd_map_prodMk_apply ν C hc ω, div_eq_mul_inv]
    by_cases h1 : c = C ω <;> by_cases h2 : b = B ω
    · simp [← h1, ← h2]
    · simp [← h1, h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  have hbc_ne : ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map B) b ≠ 0 := by
    rw [hbc]
    exact ENNReal.div_ne_zero.mpr ⟨hcb, PMF.apply_ne_top _ _⟩
  ext ω
  rw [conditionalSnd_map_prodMk_apply _ B hbc_ne ω,
    conditionalSnd_map_prodMk_apply ν C hc ω,
    conditionalSnd_map_prodMk_apply ν (fun ω => (C ω, B ω)) hcb ω, hbc]
  by_cases h1 : C ω = c <;> by_cases h2 : B ω = b
  · simp only [h1, h2, ↓reduceIte]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hcb) (Or.inl (PMF.apply_ne_top _ _)), inv_inv,
      mul_comm ((ν.map fun ω => (C ω, B ω)) (c, b))⁻¹, ← mul_assoc, mul_assoc (ν ω),
      ENNReal.inv_mul_cancel hc (PMF.apply_ne_top _ _), mul_one, ← div_eq_mul_inv]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Pushing forward a conditioned distribution by `A` matches `conditionalSnd` of the pair
`(F, A)`. -/
theorem conditionalSnd_map_prodMk_map
    (ν : PMF Ω) (F : Ω → β) (A : Ω → α) {b : β} (hb : (ν.map F) b ≠ 0) :
    (conditionalSnd (ν.map fun ω => (F ω, ω)) b).map A =
      conditionalSnd (ν.map fun ω => (F ω, A ω)) b := by
  classical
  ext a
  have hb1 : b ∈ ((ν.map fun ω => (F ω, A ω)).map Prod.fst).support := by
    have : (ν.map fun ω => (F ω, A ω)).map Prod.fst = ν.map F := by rw [PMF.map_comp]; rfl
    rwa [this]
  rw [PMF.map_apply, conditionalSnd_apply _ _ hb1]
  have hfst : (ν.map fun ω => (F ω, A ω)).map Prod.fst = ν.map F := by rw [PMF.map_comp]; rfl
  rw [hfst, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω => ?_
  rw [conditionalSnd_map_prodMk_apply ν F hb ω, div_eq_mul_inv]
  by_cases h1 : b = F ω <;> by_cases h2 : a = A ω
  · simp [← h1, ← h2]
  · simp [← h1, h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

/-- **Fact (`fact:KL_Mutual`, `main.tex:459-464`)**: conditional mutual information equals the
expected KL-divergence (in bits) between the conditional distributions `A|_{B=b, C=c}` and
`A|_{C=c}`. -/
theorem fact_kl_mutual [Fintype α] [Fintype β] [Fintype γ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ bc : β × γ, ((ν.map fun ω => (B ω, C ω)) bc).toReal *
        klDivBits
          (conditionalSnd (ν.map fun ω => ((B ω, C ω), A ω)) bc)
          (conditionalSnd (ν.map fun ω => (C ω, A ω)) bc.2) := by
  classical
  rw [condMutualInfo_symm ν C A B, condMutualInfo_eq_expect_mutualInfo ν C B A]
  have hstep (c : γ) :
      ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (B ω, A ω)) =
      ∑ b : β, ((ν.map fun ω => (B ω, C ω)) (b, c)).toReal *
        klDivBits
          (conditionalSnd (ν.map fun ω => ((B ω, C ω), A ω)) (b, c))
          (conditionalSnd (ν.map fun ω => (C ω, A ω)) c) := by
    by_cases hc : (ν.map C) c = 0
    · simp only [hc, ENNReal.toReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have hcb : (ν.map fun ω => (B ω, C ω)) (b, c) = 0 := by
        have hle : (ν.map fun ω => (B ω, C ω)) (b, c) ≤ (ν.map C) c := by
          have hm : ν.map C = (ν.map fun ω => (B ω, C ω)).map Prod.snd := by
            rw [PMF.map_comp]; rfl
          rw [hm]
          exact le_map_apply _ Prod.snd (b, c)
        exact le_antisymm (hc ▸ hle) bot_le
      simp [hcb]
    · set μc := conditionalSnd (ν.map fun ω => (C ω, ω)) c
      rw [mutualInfo_eq_expect_klDivBits (μc.map fun ω => (B ω, A ω)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfst_map : (μc.map fun ω => (B ω, A ω)).map Prod.fst = μc.map B := by
        rw [PMF.map_comp]; rfl
      have hsnd_map : (μc.map fun ω => (B ω, A ω)).map Prod.snd = μc.map A := by
        rw [PMF.map_comp]; rfl
      rw [hfst_map, hsnd_map]
      have hprob : (ν.map C) c * (μc.map B) b = (ν.map fun ω => (B ω, C ω)) (b, c) := by
        conv_lhs => rw [PMF.map_apply B μc b]
        conv_rhs => rw [PMF.map_apply]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun ω => ?_
        dsimp only [μc]
        rw [conditionalSnd_map_prodMk_apply ν C hc ω]
        by_cases h1 : c = C ω <;> by_cases h2 : b = B ω
        · simp only [← h1, ← h2, ↓reduceIte]
          exact ENNReal.mul_div_cancel hc (PMF.apply_ne_top _ _)
        · simp [← h1, h2]
        · simp [h1, Ne.symm h1]
        · simp [h1, Ne.symm h1]
      rw [← mul_assoc, ← ENNReal.toReal_mul, hprob]
      by_cases hbc : (ν.map fun ω => (B ω, C ω)) (b, c) = 0
      · simp [hbc]
      have hcb_ne : (ν.map fun ω => (C ω, B ω)) (c, b) ≠ 0 := by
        have hswap : (ν.map fun ω => (C ω, B ω)) (c, b) = (ν.map fun ω => (B ω, C ω)) (b, c) := by
          simp only [PMF.map_apply, Prod.mk.injEq, and_comm]
        rwa [hswap]
      have hμcB : (μc.map B) b ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprob
        exact hbc hprob.symm
      have hcond1 : conditionalSnd (μc.map fun ω => (B ω, A ω)) b =
          conditionalSnd (ν.map fun ω => ((B ω, C ω), A ω)) (b, c) := by
        have h1 := (conditionalSnd_map_prodMk_map μc B A hμcB).symm
        have h2 := conditionalSnd_conditionalSnd_eq ν C B hcb_ne
        have h3 := conditionalSnd_map_prodMk_map ν (fun ω => (C ω, B ω)) A hcb_ne
        have hswap_cond : conditionalSnd (ν.map fun ω => ((C ω, B ω), A ω)) (c, b) =
            conditionalSnd (ν.map fun ω => ((B ω, C ω), A ω)) (b, c) := by
          have heq : (ν.map fun ω => ((B ω, C ω), A ω)) =
              (ν.map fun ω => ((C ω, B ω), A ω)).map (Prod.map Prod.swap id) := by
            rw [PMF.map_comp]; rfl
          ext a
          have h1s : (c, b) ∈ ((ν.map fun ω => ((C ω, B ω), A ω)).map Prod.fst).support := by
            have : (ν.map fun ω => ((C ω, B ω), A ω)).map Prod.fst =
                ν.map fun ω => (C ω, B ω) := by rw [PMF.map_comp]; rfl
            rwa [this]
          have h2s : (b, c) ∈ ((ν.map fun ω => ((B ω, C ω), A ω)).map Prod.fst).support := by
            have : (ν.map fun ω => ((B ω, C ω), A ω)).map Prod.fst =
                ν.map fun ω => (B ω, C ω) := by rw [PMF.map_comp]; rfl
            rwa [this]
          rw [conditionalSnd_apply _ _ h1s, conditionalSnd_apply _ _ h2s]
          have hf1 : (ν.map fun ω => ((C ω, B ω), A ω)).map Prod.fst =
              ν.map fun ω => (C ω, B ω) := by rw [PMF.map_comp]; rfl
          have hf2 : (ν.map fun ω => ((B ω, C ω), A ω)).map Prod.fst =
              ν.map fun ω => (B ω, C ω) := by rw [PMF.map_comp]; rfl
          rw [hf1, hf2]
          congr 1 <;> simp only [PMF.map_apply, Prod.mk.injEq, and_comm]
        rw [h1, h2, h3, hswap_cond]
      have hcond2 : μc.map A = conditionalSnd (ν.map fun ω => (C ω, A ω)) c :=
        conditionalSnd_map_prodMk_map ν C A hc
      rw [hcond1, hcond2]
  simp_rw [hstep]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-! ### Concavity of `√`, Conditional Pinsker, Conditioning & Direct-Sum Helpers -/

/-- Finite-PMF Jensen inequality for `Real.sqrt`: `∑ w_i √(x_i) ≤ √(∑ w_i x_i)`. -/
theorem sum_mul_sqrt_le_sqrt_sum [Fintype α] (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a, (p a).toReal * Real.sqrt (f a) ≤ Real.sqrt (∑ a, (p a).toReal * f a) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (p a).toReal)
    (fun a => Real.sqrt (p a).toReal * Real.sqrt (f a))
  have h1 : ∑ a, Real.sqrt (p a).toReal * (Real.sqrt (p a).toReal * Real.sqrt (f a)) =
      ∑ a, (p a).toReal * Real.sqrt (f a) :=
    Finset.sum_congr rfl fun a _ => by
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h2 : ∑ a, Real.sqrt (p a).toReal ^ 2 = 1 := by
    simp only [Real.sq_sqrt ENNReal.toReal_nonneg, sum_toReal]
  have h3 : ∑ a, (Real.sqrt (p a).toReal * Real.sqrt (f a)) ^ 2 =
      ∑ a, (p a).toReal * f a :=
    Finset.sum_congr rfl fun a _ => by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf a)]
  rw [h1, h2, h3, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Expected `ℓ₁` distance between conditional `A|_{Z=z}` and marginal `A` is bounded by
`2 √(I(A; Z))`. -/
theorem expect_l1Dist_conditionalSnd_le_two_sqrt_mutualInfo [Fintype α] [Fintype β]
    (joint : PMF (β × α)) :
    ∑ b, ((joint.map Prod.fst) b).toReal *
        l1Dist (conditionalSnd joint b) (joint.map Prod.snd) ≤
      2 * Real.sqrt (mutualInfo joint) := by
  have hpt (b : β) : ((joint.map Prod.fst) b).toReal *
        l1Dist (conditionalSnd joint b) (joint.map Prod.snd) ≤
      ((joint.map Prod.fst) b).toReal *
        (2 * Real.sqrt (klDivBits (conditionalSnd joint b) (joint.map Prod.snd))) := by
    by_cases hb : (joint.map Prod.fst) b = 0
    · simp [hb]
    · exact mul_le_mul_of_nonneg_left
        (l1Dist_le_two_sqrt_klDivBits (support_conditionalSnd_subset_map_snd joint hb))
        ENNReal.toReal_nonneg
  have hkl_nn (b : β) : 0 ≤ (if (joint.map Prod.fst) b = 0 then 0 else
      klDivBits (conditionalSnd joint b) (joint.map Prod.snd)) := by
    split_ifs with hb
    · exact le_rfl
    · exact klDivBits_nonneg (support_conditionalSnd_subset_map_snd joint hb)
  calc ∑ b, ((joint.map Prod.fst) b).toReal *
          l1Dist (conditionalSnd joint b) (joint.map Prod.snd)
      ≤ ∑ b, ((joint.map Prod.fst) b).toReal *
          (2 * Real.sqrt (if (joint.map Prod.fst) b = 0 then 0
            else klDivBits (conditionalSnd joint b) (joint.map Prod.snd))) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : (joint.map Prod.fst) b = 0
        · simp [hb]
        · rw [ite_eq_right hb]
          exact hpt b
    _ = 2 * ∑ b, ((joint.map Prod.fst) b).toReal *
          Real.sqrt (if (joint.map Prod.fst) b = 0 then 0
            else klDivBits (conditionalSnd joint b) (joint.map Prod.snd)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ 2 * Real.sqrt (∑ b, ((joint.map Prod.fst) b).toReal *
          (if (joint.map Prod.fst) b = 0 then 0
            else klDivBits (conditionalSnd joint b) (joint.map Prod.snd))) :=
        mul_le_mul_of_nonneg_left (sum_mul_sqrt_le_sqrt_sum _ _ hkl_nn) (by norm_num)
    _ = 2 * Real.sqrt (mutualInfo joint) := by
        rw [mutualInfo_eq_expect_klDivBits]
        congr 2
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : (joint.map Prod.fst) b = 0
        · simp [hb]
        · rw [ite_eq_right hb]

/-- For a joint distribution on `α × β`, the `ℓ₁` distance from the product of marginals is bounded
by `√(2 · I(A; B))` (using `2 ln 2 ≤ 2`). -/
theorem l1Dist_prod_le_sqrt_two_mul_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    l1Dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) ≤
      Real.sqrt (2 * mutualInfo joint) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
  have hsupp := support_subset_bind_map_prodMk joint
  have hmi : mutualInfo joint =
      klDivBits joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) := by
    let : MeasurableSpace α := ⊤
    let : MeasurableSpace β := ⊤
    have hdef : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hm := mutualInfo_map joint Prod.fst Prod.snd
      have hid : (joint.map fun ω : α × β => (ω.1, ω.2)) = joint := PMF.map_id joint
      rwa [hid] at hm
    rw [hdef, entropy_map_fst_add_entropy_map_snd_sub_entropy,
      ← toMeasure_bind_pair, toReal_klDiv_toMeasure hsupp, klDivBits_eq_sum_div_log_two]
  have hkl_nn : 0 ≤ mutualInfo joint := mutualInfo_nonneg joint
  calc l1Dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·))
      ≤ Real.sqrt (2 * Real.log 2 *
          klDivBits joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·))) :=
        l1Dist_le_sqrt_two_mul_log_two_klDivBits hsupp
    _ = Real.sqrt (2 * Real.log 2 * mutualInfo joint) := by rw [← hmi]
    _ ≤ Real.sqrt (2 * mutualInfo joint) := by
        apply Real.sqrt_le_sqrt
        nlinarith

/-- Expected `ℓ₁` distance between conditional `(A, B)|_{Z=z}` and `A|_{Z=z} × B|_{Z=z}` is bounded
by `√(2 · I(A; B | Z))`, matching `eq:l_1-difference` (`main.tex:985`). -/
theorem expect_l1Dist_cond_prod_le_sqrt_two_mul_condMutualInfo
    [Fintype γ] [Fintype α] [Fintype β]
    (ν : PMF Ω) (Z : Ω → γ) (A : Ω → α) (B : Ω → β) :
    ∑ z, ((ν.map Z) z).toReal *
        (let μz := (conditionalSnd (ν.map fun ω => (Z ω, ω)) z).map fun ω => (A ω, B ω)
         l1Dist μz ((μz.map Prod.fst).bind fun a => (μz.map Prod.snd).map (a, ·))) ≤
      Real.sqrt (2 * condMutualInfo (ν.map fun ω => (Z ω, A ω, B ω))) := by
  calc ∑ z, ((ν.map Z) z).toReal *
          (let μz := (conditionalSnd (ν.map fun ω => (Z ω, ω)) z).map fun ω => (A ω, B ω)
           l1Dist μz ((μz.map Prod.fst).bind fun a => (μz.map Prod.snd).map (a, ·)))
      ≤ ∑ z, ((ν.map Z) z).toReal *
          Real.sqrt (2 * mutualInfo ((conditionalSnd (ν.map fun ω => (Z ω, ω)) z).map
            fun ω => (A ω, B ω))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (l1Dist_prod_le_sqrt_two_mul_mutualInfo _) ENNReal.toReal_nonneg
    _ ≤ Real.sqrt (∑ z, ((ν.map Z) z).toReal *
          (2 * mutualInfo ((conditionalSnd (ν.map fun ω => (Z ω, ω)) z).map
            fun ω => (A ω, B ω)))) :=
        sum_mul_sqrt_le_sqrt_sum _ _ fun z => mul_nonneg (by norm_num) (mutualInfo_nonneg _)
    _ = Real.sqrt (2 * condMutualInfo (ν.map fun ω => (Z ω, A ω, B ω))) := by
        rw [condMutualInfo_eq_expect_mutualInfo]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring

/-- Conditioning a finite distribution on a positive-probability event `E` shifts its `ℓ₁`
distribution by at most `2 · Pr[Eᶜ]` (`main.tex:799`). -/
theorem l1Dist_filter_le [Fintype α] (p : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) :
    l1Dist (p.filter E hE) p ≤ 2 * (p.toOuterMeasure Eᶜ).toReal := by
  rw [l1Dist_comm, l1Dist_eq_two_mul_dist, dist_filter p E hE]

/-- Conditioning the expectation of a `[0, M]`-valued score on an event `E` increases it by at most
`2 M · Pr[Eᶜ]` (`main.tex:804, 809`). -/
theorem expect_filter_le_expect_add [Fintype α] (p : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) (score : α → ℝ) {M : ℝ} (hscore : ∀ a, |score a| ≤ M) :
    ∑ a, ((p.filter E hE) a).toReal * score a ≤
      (∑ a, (p a).toReal * score a) + 2 * M * (p.toOuterMeasure Eᶜ).toReal := by
  have h := abs_sum_mul_sub_le (p.filter E hE) p score hscore
  rw [dist_comm, dist_filter p E hE] at h
  linarith [(abs_le.mp h).2]

private theorem entropy_pi_fin [Finite α] :
    ∀ {k : ℕ} (p : Fin k → PMF α), entropy (pi p) = ∑ j : Fin k, entropy (p j)
  | 0, p => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton
  | k + 1, p => by
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) := (Fin.consEquiv (fun _ => α)).symm
    have hmap : (pi p).map e =
        (p 0).bind fun a => (pi (fun j : Fin k => p j.succ)).map (a, ·) := by
      ext ⟨a, rest⟩
      rw [map_equiv_apply, bind_map_prodMk_apply]
      simp only [pi_apply, Fin.prod_univ_succ, e, Equiv.symm_symm,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have he := entropy_map_of_injective (pi p) e.injective
    rw [hmap, entropy_prod, entropy_pi_fin (fun j : Fin k => p j.succ)] at he
    rw [Fin.sum_univ_succ, ← he]

private theorem entropy_le_sum_fin [Finite α] :
    ∀ {k : ℕ} (q : PMF (Fin k → α)), entropy q ≤ ∑ j : Fin k, entropy (q.map (· j))
  | 0, q => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact le_of_eq (entropy_eq_zero_of_subsingleton_support _ Set.subsingleton_of_subsingleton)
  | k + 1, q => by
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) := (Fin.consEquiv (fun _ => α)).symm
    have he : entropy q = entropy (q.map e) := (entropy_map_of_injective q e.injective).symm
    have h2 := entropy_le_entropy_map_fst_add_entropy_map_snd (q.map e)
    have hf1 : (q.map e).map Prod.fst = q.map (· 0) := by rw [PMF.map_comp]; rfl
    have hf2 : (q.map e).map Prod.snd = q.map (fun s (j : Fin k) => s j.succ) := by
      rw [PMF.map_comp]; rfl
    rw [hf1, hf2] at h2
    have ihq := entropy_le_sum_fin (q.map (fun s (j : Fin k) => s j.succ))
    have hcomp (j : Fin k) :
        (q.map (fun s (j : Fin k) => s j.succ)).map (· j) = q.map (· j.succ) := by
      rw [PMF.map_comp]; rfl
    simp_rw [hcomp] at ihq
    rw [Fin.sum_univ_succ]
    linarith

private theorem mutualInfo_swap [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo (joint.map Prod.swap) = mutualInfo joint := by
  have h1 : mutualInfo (joint.map Prod.swap) =
      entropy ((joint.map Prod.swap).map Prod.fst) +
        entropy ((joint.map Prod.swap).map Prod.snd) - entropy (joint.map Prod.swap) := by
    have hm := mutualInfo_map (joint.map Prod.swap) Prod.fst Prod.snd
    have hid : ((joint.map Prod.swap).map fun ω : β × α => (ω.1, ω.2)) = joint.map Prod.swap :=
      PMF.map_id _
    rwa [hid] at hm
  have h0 : mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
    have hm := mutualInfo_map joint Prod.fst Prod.snd
    have hid : (joint.map fun ω : α × β => (ω.1, ω.2)) = joint := PMF.map_id _
    rwa [hid] at hm
  rw [h1, h0, entropy_map_of_injective joint Prod.swap_injective]
  have hf : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by rw [PMF.map_comp]; rfl
  have hs : (joint.map Prod.swap).map Prod.snd = joint.map Prod.fst := by rw [PMF.map_comp]; rfl
  rw [hf, hs]; ring

/-- **Direct-sum subadditivity for independent coordinates**: if `S : Fin k → α` has a product
distribution `pi p` and `W` is any random variable jointly distributed with `S`, then
`∑ j : Fin k, I(S_j; W) ≤ I(S; W)`. -/
theorem sum_mutualInfo_le_of_indep [Finite α] [Finite β] {k : ℕ}
    (p : Fin k → PMF α) (K : (Fin k → α) → PMF β) :
    let joint := (pi p).bind fun s => (K s).map (s, ·)
    ∑ j : Fin k, mutualInfo (joint.map fun sw => (sw.1 j, sw.2)) ≤ mutualInfo joint := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  intro joint
  have hfst : joint.map Prod.fst = pi p := map_fst_bind_pair (pi p) K
  have hmarg (j : Fin k) : (joint.map fun sw => (sw.1 j, sw.2)).map Prod.fst = p j := by
    have h1 : (joint.map fun sw => (sw.1 j, sw.2)).map Prod.fst =
        (joint.map Prod.fst).map (fun s : Fin k → α => s j) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, hfst]
    exact pi_map_eval p j
  have hcond_sub :
      conditionalEntropy (joint.map Prod.swap) ≤
        ∑ j : Fin k, conditionalEntropy ((joint.map fun sw => (sw.1 j, sw.2)).map Prod.swap) := by
    rw [conditionalEntropy_eq_sum]
    have hsw : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hsw]
    have hterm (j : Fin k) :
        conditionalEntropy ((joint.map fun sw => (sw.1 j, sw.2)).map Prod.swap) =
          ∑ b, ((joint.map Prod.snd) b).toReal *
            entropy ((conditionalSnd (joint.map Prod.swap) b).map (· j)) := by
      rw [conditionalEntropy_eq_sum]
      have hf : ((joint.map fun sw => (sw.1 j, sw.2)).map Prod.swap).map Prod.fst =
          joint.map Prod.snd := by rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hf]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (joint.map Prod.snd) b = 0
      · simp [hb]
      congr 2
      have h1 := conditionalSnd_map_prodMk_map joint Prod.snd (fun sw => sw.1 j) hb
      have h2 := conditionalSnd_map_prodMk_map joint Prod.snd Prod.fst hb
      have hmap1 : (joint.map fun sw => (sw.1 j, sw.2)).map Prod.swap =
          joint.map fun sw => (sw.2, sw.1 j) := by rw [PMF.map_comp]; rfl
      have hmap2 : joint.map Prod.swap = joint.map fun sw => (sw.2, sw.1) := rfl
      rw [hmap1, hmap2, ← h1, ← h2, PMF.map_comp]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (entropy_le_sum_fin _) ENNReal.toReal_nonneg
  have hmi_eq : mutualInfo joint =
      entropy (joint.map Prod.fst) - conditionalEntropy (joint.map Prod.swap) := by
    have h1 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (joint.map Prod.swap)
    have hs : (joint.map Prod.swap).map Prod.snd = joint.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [← mutualInfo_swap joint, h1, hs]
  have hmi_j (j : Fin k) :
      mutualInfo (joint.map fun sw => (sw.1 j, sw.2)) =
        entropy (p j) -
          conditionalEntropy ((joint.map fun sw => (sw.1 j, sw.2)).map Prod.swap) := by
    set J := joint.map fun sw => (sw.1 j, sw.2)
    have h1 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (J.map Prod.swap)
    have hs : (J.map Prod.swap).map Prod.snd = p j := by
      have : (J.map Prod.swap).map Prod.snd = J.map Prod.fst := by rw [PMF.map_comp]; rfl
      rw [this, hmarg j]
    rw [← mutualInfo_swap J, h1, hs]
  simp_rw [hmi_j]
  rw [Finset.sum_sub_distrib, hmi_eq, hfst, entropy_pi_fin p]
  linarith

end Papers.arxiv_2510_17717
