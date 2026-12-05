module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20997.HistoryPolicies

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Marginal vs. Per-Belief Power Constraints (`arXiv:2508.20997`, Section II & Section III-A)

Formalization of open-loop state–input independence (`blockJointPMF_indep_of_openLoop`) and the
strict separation between Definition 2's marginal expected-cost constraint
(`admissibleMarginalPolicies`, line 262) and Algorithm 1's per-belief conditional power constraint
(`admissibleHistoryPolicies`, lines 613, 624, 637, 651) for multi-slot horizons $\mathsf{Q} \ge 2$,
from Siyao Li, Shuangyang Li, and Giuseppe Caire, *On the Sensing Capacity of Gaussian
"Beam-Pointing" Channels with Block Memory and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.blockJointPMF_indep_of_openLoop`,
  `Papers.arxiv_2508_20997.exists_marginalPolicy_strictly_beats_dpBellmanValue`,
  `Papers.arxiv_2508_20997.exists_physical_marginalPolicy_strictly_beats_dpBellmanValue`.

## Source correspondence

- Definition 2 (`\label{def:sensing-rate}`, line 262) vs. Algorithm 1
  (`\label{alg:dynamic-programming}`, lines 613, 624):
  `blockJointPMF_indep_of_openLoop`, `exists_marginalPolicy_strictly_beats_dpBellmanValue`,
  `exists_physical_marginalPolicy_strictly_beats_dpBellmanValue`.

## Formalization Notes

1. **Marginal vs. per-belief power constraint (lines 262 vs. 613, 624, 637, 651)**:
   Definition 2 defines the admissible policy set $\mathcal{B}$ by the marginal expectation bound
   $\mathbb{E}[b(\underline{X}_j)] \le B$ (`admissibleMarginalPolicies`), whereas the Bellman
   recursion in Algorithm 1 enforces the conditional per-belief bound
   $\mathbb{E}_{\pi_t(\cdot \mid k)}[b(X)] \le B$ at every reachable belief $k$
   (`admissibleHistoryPolicies Q (admissibleStagePolicies b B)`). For $\mathsf{Q} \ge 2$, a
   marginally admissible open-loop causal policy strictly exceeds the per-belief Bellman value both
   on noiseless channels (`exists_marginalPolicy_strictly_beats_dpBellmanValue`) and on the
   physical GBP AWGN channel (`exists_physical_marginalPolicy_strictly_beats_dpBellmanValue`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2508_20997

section MarginalVsPerBeliefSeparation

private lemma sum_kernel_prod_toReal_eq_one {M Q : ℕ} {X : Type*}
    (K : X → Fin M → PMF Bool) (s : Fin M) (x : Fin Q → X) :
    (∑ z : Fin Q → Bool, (∏ t : Fin Q, K (x t) s (z t)).toReal) = 1 := by
  induction Q with
  | zero =>
    rw [Fintype.sum_unique]; simp
  | succ Q ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (Q + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
    have hsum_zb : ∀ zb : Bool,
        (∑ zi : Fin Q → Bool,
          (∏ t : Fin (Q + 1),
            K (x t) s ((Fin.snocEquiv fun _ : Fin (Q + 1) ↦ Bool) (zb, zi) t)).toReal) =
          (K (x (Fin.last Q)) s zb).toReal *
            ∑ zi : Fin Q → Bool, (∏ t : Fin Q, K (Fin.init x t) s (zi t)).toReal := fun zb ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zi _ ↦ ?_
      change (∏ t : Fin (Q + 1), K (x t) s (Fin.snoc (α := fun _ ↦ Bool) zi zb t)).toReal = _
      rw [Fin.prod_univ_castSucc, ENNReal.toReal_mul, Fin.snoc_last, mul_comm]
      congr 1
      exact congrArg ENNReal.toReal (Finset.prod_congr rfl fun t _ ↦ by
        rw [Fin.snoc_castSucc]; rfl)
    have hsum_K :
        (K (x (Fin.last Q)) s true).toReal + (K (x (Fin.last Q)) s false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (K (x (Fin.last Q)) s).sum_toReal_eq_one
    rw [Fintype.sum_bool, hsum_zb true, hsum_zb false, ih (Fin.init x), mul_one, mul_one, hsum_K]

/-- **Open-loop independence (`S ⟂ X^Q`)**: whenever a causal policy does not depend on past
feedback `z_prev`, the channel state `S` and channel input sequence `X^Q` are independent under
`blockJointPMF M K π`. -/
theorem blockJointPMF_indep_of_openLoop {M Q : ℕ} [NeZero M] {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X)
    (hopen : ∀ (t : Fin Q) (x_prev : Fin t.1 → X) (z₁ z₂ : Fin t.1 → Bool),
      π t x_prev z₁ = π t x_prev z₂) :
    (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      ⟂ᵢ[(blockJointPMF M K π).toMeasure] (fun p ↦ p.2.1) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let P := (blockJointPMF M K π).toMeasure
  let z₀ : Fin Q → Bool := fun _ ↦ false
  have hD : ∀ (x : Fin Q → X) (z : Fin Q → Bool),
      directedPolicyProb π x z = directedPolicyProb π x z₀ := fun x z ↦ by
    rw [directedPolicyProb_def, directedPolicyProb_def]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hopen t _ _ (fun k ↦ z₀ ⟨k.1, k.2.trans t.2⟩)]
  have hSX : ∀ (s : Fin M) (x : Fin Q → X),
      P.real ((fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {x}) =
        (M : ℝ)⁻¹ * (directedPolicyProb π x z₀).toReal := fun s x ↦ by
    have hdisj : Pairwise fun z₁ z₂ : Fin Q → Bool ↦
        Disjoint ((fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {x} ∩ (fun p ↦ p.2.2) ⁻¹' {z₁})
          ((fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {x} ∩
            (fun p ↦ p.2.2) ⁻¹' {z₂}) :=
      fun _ _ hz ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hz (hp₁.2.symm.trans hp₂.2)
    have hunion : (⋃ z : Fin Q → Bool,
        (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
           (fun p ↦ p.2.1) ⁻¹' {x} ∩ (fun p ↦ p.2.2) ⁻¹' {z}) =
        (fun p ↦ p.1) ⁻¹' {s} ∩ (fun p ↦ p.2.1) ⁻¹' {x} := by
      ext p; simp
    conv_lhs => rw [← hunion]
    rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    have hsing : ∀ z : Fin Q → Bool,
        P.real ((fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
            (fun p ↦ p.2.1) ⁻¹' {x} ∩ (fun p ↦ p.2.2) ⁻¹' {z}) =
          (M : ℝ)⁻¹ * (directedPolicyProb π x z₀).toReal *
            (∏ t : Fin Q, K (x t) s (z t)).toReal := fun z ↦ by
      have hpre : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s} ∩
          (fun p ↦ p.2.1) ⁻¹' {x} ∩ (fun p ↦ p.2.2) ⁻¹' {z} = {(s, x, z)} := by
        ext ⟨s', x', z'⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        tauto
      rw [hpre, Measure.real,
        (blockJointPMF M K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
        blockJointPMF_apply, hD, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    simp_rw [hsing, ← Finset.mul_sum, sum_kernel_prod_toReal_eq_one K s x, mul_one]
  have hI0 : condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.1)
      (fun _ : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ ()) P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    rintro s x ⟨⟩
    have hU : (fun _ : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ ()) ⁻¹' {()} = Set.univ := by
      ext p; simp
    have hS : P.real ((fun p ↦ p.1) ⁻¹' {s} ∩ Set.univ) = (M : ℝ)⁻¹ := by
      rw [Set.inter_univ, Measure.real_def,
        ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton s),
        PMF.toMeasure_map (hf := Measurable.of_discrete), map_fst_blockJointPMF,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hX : P.real ((fun p ↦ p.2.1) ⁻¹' {x} ∩ Set.univ) =
        (directedPolicyProb π x z₀).toReal := by
      rw [Set.inter_univ]
      have hdisj : Pairwise fun s₁ s₂ : Fin M ↦
          Disjoint ((fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s₁} ∩
              (fun p ↦ p.2.1) ⁻¹' {x})
            ((fun p ↦ p.1) ⁻¹' {s₂} ∩ (fun p ↦ p.2.1) ⁻¹' {x}) :=
        fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
      have hunion : (⋃ s' : Fin M,
          (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) ⁻¹' {s'} ∩
            (fun p ↦ p.2.1) ⁻¹' {x}) = (fun p ↦ p.2.1) ⁻¹' {x} := by ext p; simp
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      simp_rw [hSX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
    rw [← Set.inter_assoc, hU, Set.inter_univ, hSX s x, hS, hX, probReal_univ, mul_one]
  have hsub := condMutualInfoRVReal_eq_cond_sub
    (U := fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
    (V := fun p ↦ p.2.1) (W := fun _ ↦ ()) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hc0 : condEntropyRVReal (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      (fun _ ↦ ()) P = shannonEntropyRVReal (fun p ↦ p.1) P :=
    condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable
  have hcomp : condEntropyRVReal (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      (fun p ↦ (p.2.1, ())) P =
      condEntropyRVReal (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
        (fun p ↦ p.2.1) P := by
    let e : (Fin Q → X) × Unit ≃ᵐ (Fin Q → X) :=
      ⟨Equiv.prodPUnit _, Measurable.of_discrete, Measurable.of_discrete⟩
    change condEntropyRVReal _ _ P = condEntropyRVReal _ (e ∘ fun p ↦ (p.2.1, ())) P
    exact (condEntropyRVReal_comp_equiv_right e Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).symm
  rw [hI0, hc0, hcomp] at hsub
  exact (condEntropyRVReal_eq_shannonEntropyRVReal_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).1 (by linarith)

/-- **Strict separation between Definition 2 and Algorithm 1 (`lines 262 vs. 613, 624` erratum)**:
for $M = 3$ beams, $\mathsf{Q} = 2$ slots, alphabet $X = \mathrm{Fin}\,2$, cost $b = [0, 2]$, and
budget $B = 1$, there exists a deterministic channel $K$ and an open-loop causal policy $\pi$
satisfying Definition 2's marginal constraint (`admissibleMarginalPolicies`) that violates
Algorithm 1's per-belief constraint (`admissibleHistoryPolicies`) and achieves a `blockSensingRate`
(and hence `sensingCapacity`) strictly larger than Algorithm 1's per-belief `dpBellmanValue`:
`dpBellmanValue ≤ log 3 - (1 / 6) * log 2 < log 3 = blockSensingRate ≤ sensingCapacity`. -/
theorem exists_marginalPolicy_strictly_beats_dpBellmanValue :
    ∃ (K : Fin 2 → Fin 3 → PMF Bool) (b : Fin 2 → ℝ) (B : ℝ) (π : CausalInputPolicy 2 (Fin 2)),
      let W : Bool → Fin 2 → Fin 3 → ℝ := fun z x m ↦ (K x m z).toReal
      π ∈ admissibleMarginalPolicies 3 2 K b B ∧
      π ∉ admissibleHistoryPolicies 2 (admissibleStagePolicies b B) ∧
      dpBellmanValue W (admissibleStagePolicies b B) 2 (uniformInitialBelief 3) ≤
        Real.log 3 - (1 / 6 : ℝ) * Real.log 2 ∧
      blockSensingRate 3 K π = Real.log 3 ∧
      dpBellmanValue W (admissibleStagePolicies b B) 2 (uniformInitialBelief 3) <
        blockSensingRate 3 K π ∧
      dpBellmanValue W (admissibleStagePolicies b B) 2 (uniformInitialBelief 3) <
        sensingCapacity 3 2 K b B := by
  let K : Fin 2 → Fin 3 → PMF Bool := fun x s ↦
    PMF.pure (if x = 0 then decide (s = 0) else decide (s = 1))
  let b : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 2
  let B : ℝ := 1
  let W : Bool → Fin 2 → Fin 3 → ℝ := fun z x m ↦ (K x m z).toReal
  let π : CausalInputPolicy 2 (Fin 2) := fun t x_prev _ ↦
    match t with
    | ⟨0, _⟩ => PMF.uniformFintype (Fin 2)
    | ⟨1, _⟩ => PMF.pure (if x_prev 0 = 0 then 1 else 0)
  have hpi_mem : π ∈ admissibleMarginalPolicies 3 2 K b B := by
    rw [mem_admissibleMarginalPolicies_iff]
    intro j
    have hKsum : ∀ (x₀ x₁ : Fin 2) (s : Fin 3),
        (∑ z : Fin 2 → Bool,
          (K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) = 1 := fun x₀ x₁ s ↦ by
      have hprod := sum_kernel_prod_toReal_eq_one K s ![x₀, x₁]
      simpa [Fin.prod_univ_two] using hprod
    have hprob : ∀ s x₀ x₁ z₀ z₁,
        (blockJointPMF 3 K π (s, ![x₀, x₁], ![z₀, z₁])).toReal =
          (1 / 3 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            ((K x₀ s z₀).toReal * (K x₁ s z₁).toReal) := fun s x₀ x₁ z₀ z₁ ↦ by
      rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_two, Fin.prod_univ_two]
      have h0 : π 0 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩) x₀ =
          PMF.uniformFintype (Fin 2) x₀ := rfl
      have h1 : π 1 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩) x₁ =
          PMF.pure (if x₀ = 0 then (1 : Fin 2) else 0) x₁ := rfl
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_ofNat] at *
      have heq0 : (π 0 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩) x₀).toReal = (1 / 2 : ℝ) := by
        rw [h0, PMF.uniformFintype_apply, Fintype.card_fin]
        norm_num
      have heq1 : (π 1 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩) x₁).toReal =
          if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0 := by
        rw [h1, PMF.pure_apply]; split_ifs <;> simp
      have hcast : ((3 : ℝ≥0∞)).toReal⁻¹ = 1 / 3 := by norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 ⊢
      rw [heq0, heq1, hcast]; ring
    have hsplit : ∀ (g : Fin 3 → (Fin 2 → Fin 2) → (Fin 2 → Bool) → ℝ),
        (∑ p : Fin 3 × (Fin 2 → Fin 2) × (Fin 2 → Bool), g p.1 p.2.1 p.2.2) =
        ∑ s : Fin 3, ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ z : Fin 2 → Bool, g s ![x₀, x₁] z := by
      intro g
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, ← (Fin.snocEquiv fun _ : Fin 2 ↦ Fin 2).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      have hx : Fin.snoc (α := fun _ ↦ Fin 2) (fun _ : Fin 1 ↦ x₀) x₁ = ![x₀, x₁] := by
        ext i; fin_cases i <;> rfl
      change (∑ b_1 : Fin 2 → Bool,
          g s ((Fin.snocEquiv fun _ ↦ Fin 2) (x₁, fun _ ↦ x₀)) b_1) = _
      have he : (Fin.snocEquiv fun _ ↦ Fin 2) (x₁, fun _ ↦ x₀) = ![x₀, x₁] := by
        simpa [Fin.snocEquiv] using hx
      rw [he]
    rw [hsplit fun s x z ↦ (blockJointPMF 3 K π (s, x, z)).toReal * b (x j)]
    have hsum_z : ∀ (s : Fin 3) (x₀ x₁ : Fin 2),
        (∑ z : Fin 2 → Bool, (blockJointPMF 3 K π (s, ![x₀, x₁], z)).toReal *
          b (![x₀, x₁] j)) =
          (1 / 3 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            b (![x₀, x₁] j) := fun s x₀ x₁ ↦ by
      have hz : ∀ z : Fin 2 → Bool,
          (blockJointPMF 3 K π (s, ![x₀, x₁], z)).toReal =
            (1 / 3 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
              ((K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) := fun z ↦ by
        have hzz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
        simpa [hzz] using hprob s x₀ x₁ (z 0) (z 1)
      simp_rw [hz]
      have hz1 : (∑ z : Fin 2 → Bool, (1 / 3 : ℝ) * (1 / 2 : ℝ) *
          (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
          ((K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) * b (![x₀, x₁] j)) =
          ((1 / 3 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            b (![x₀, x₁] j)) *
            ∑ z : Fin 2 → Bool, (K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hz1, hKsum, mul_one]
    simp_rw [hsum_z]
    fin_cases j <;> simp [Fin.sum_univ_two, b] <;> norm_num
  have hpi_not_hist : π ∉ admissibleHistoryPolicies 2 (admissibleStagePolicies b B) := by
    intro hmem
    have h1 := hmem 1 (fun _ ↦ 0) (fun _ ↦ false)
    rw [mem_admissibleStagePolicies_iff] at h1
    simp [π, b, B, PMF.pure_apply] at h1
  have hbellman_le : dpBellmanValue W (admissibleStagePolicies b B) 2 (uniformInitialBelief 3) ≤
      Real.log 3 - (1 / 6 : ℝ) * Real.log 2 := by
    rw [dpBellmanValue_succ, dpBellmanStep_def]
    have hne : (dpActionValue W (dpBellmanValue W (admissibleStagePolicies b B) 1)
        (uniformInitialBelief 3) '' admissibleStagePolicies b B).Nonempty := by
      refine ⟨_, PMF.pure 0, ?_, rfl⟩
      rw [mem_admissibleStagePolicies_iff]
      simp [b, B, PMF.pure_apply]
    refine csSup_le hne ?_
    rintro _ ⟨π₀, hπ₀, rfl⟩
    rw [mem_admissibleStagePolicies_iff] at hπ₀
    have hp_sum : (π₀ 0).toReal + (π₀ 1).toReal = 1 := by
      have h := π₀.sum_toReal_eq_one
      rwa [Fin.sum_univ_two] at h
    have hp0_ge : (1 / 2 : ℝ) ≤ (π₀ 0).toReal := by
      have hcost : (π₀ 0).toReal * 0 + (π₀ 1).toReal * 2 ≤ 1 := by
        simpa [Fin.sum_univ_two, b, B] using hπ₀
      linarith
    have hp_nn0 : 0 ≤ (π₀ 0).toReal := ENNReal.toReal_nonneg
    have hp_nn1 : 0 ≤ (π₀ 1).toReal := ENNReal.toReal_nonneg
    have hV1_0T : dpBellmanValue W (admissibleStagePolicies b B) 1
        (bayesStepFunc W (uniformInitialBelief 3) 0 true) = 0 := by
      rw [dpBellmanValue_succ, dpBellmanStep_def]
      have hb0 : bayesStepFunc W (uniformInitialBelief 3) 0 true = ![1, 0, 0] := by
        ext m; fin_cases m <;> simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
      have hstep0 : ∀ x' : Fin 2, ∀ z' : Bool,
          stageFeedbackProb W ![1, 0, 0] x' z' *
            beliefEntropy (bayesStepFunc W ![1, 0, 0] x' z') = 0 := fun x' z' ↦ by
        fin_cases x' <;> cases z' <;>
          simp [stageFeedbackProb_apply, bayesStepFunc_apply, beliefEntropy_def, W, K,
            PMF.pure_apply, Fin.sum_univ_three]
      refine le_antisymm (csSup_le ?_ ?_) (le_csSup (bddAbove_dpActionValue_image _ _ _ _) ?_)
      · refine ⟨_, PMF.pure 0, by rw [mem_admissibleStagePolicies_iff]; simp [b, B, PMF.pure_apply],
          rfl⟩
      · rintro _ ⟨π₁, _, rfl⟩
        rw [dpActionValue_def, stageMutualInfoReward_def, hb0]
        simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero, hstep0, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
        simp [beliefEntropy_def, Fin.sum_univ_three]
      · refine ⟨PMF.pure 0, by rw [mem_admissibleStagePolicies_iff]; simp [b, B, PMF.pure_apply],
          ?_⟩
        rw [dpActionValue_def, stageMutualInfoReward_def, hb0]
        simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero, hstep0, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
        simp [beliefEntropy_def, Fin.sum_univ_three]
    have hV1_1T : dpBellmanValue W (admissibleStagePolicies b B) 1
        (bayesStepFunc W (uniformInitialBelief 3) 1 true) = 0 := by
      rw [dpBellmanValue_succ, dpBellmanStep_def]
      have hb1 : bayesStepFunc W (uniformInitialBelief 3) 1 true = ![0, 1, 0] := by
        ext m; fin_cases m <;> simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
      have hstep0 : ∀ x' : Fin 2, ∀ z' : Bool,
          stageFeedbackProb W ![0, 1, 0] x' z' *
            beliefEntropy (bayesStepFunc W ![0, 1, 0] x' z') = 0 := fun x' z' ↦ by
        fin_cases x' <;> cases z' <;>
          simp [stageFeedbackProb_apply, bayesStepFunc_apply, beliefEntropy_def, W, K,
            PMF.pure_apply, Fin.sum_univ_three]
      refine le_antisymm (csSup_le ?_ ?_) (le_csSup (bddAbove_dpActionValue_image _ _ _ _) ?_)
      · refine ⟨_, PMF.pure 0, by rw [mem_admissibleStagePolicies_iff]; simp [b, B, PMF.pure_apply],
          rfl⟩
      · rintro _ ⟨π₁, _, rfl⟩
        rw [dpActionValue_def, stageMutualInfoReward_def, hb1]
        simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero, hstep0, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
        simp [beliefEntropy_def, Fin.sum_univ_three]
      · refine ⟨PMF.pure 0, by rw [mem_admissibleStagePolicies_iff]; simp [b, B, PMF.pure_apply],
          ?_⟩
        rw [dpActionValue_def, stageMutualInfoReward_def, hb1]
        simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero, hstep0, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
        simp [beliefEntropy_def, Fin.sum_univ_three]
    have hV1_0F : dpBellmanValue W (admissibleStagePolicies b B) 1
        (bayesStepFunc W (uniformInitialBelief 3) 0 false) ≤ (1 / 2 : ℝ) * Real.log 2 := by
      rw [dpBellmanValue_succ, dpBellmanStep_def]
      refine csSup_le ⟨_, PMF.pure 0, by
        rw [mem_admissibleStagePolicies_iff]
        simp [b, B, PMF.pure_apply], rfl⟩ ?_
      rintro _ ⟨π₁, hπ₁, rfl⟩
      rw [mem_admissibleStagePolicies_iff] at hπ₁
      have hq1 : (π₁ 1).toReal ≤ 1 / 2 := by
        have hcost : (π₁ 0).toReal * 0 + (π₁ 1).toReal * 2 ≤ 1 := by
          simpa [Fin.sum_univ_two, b, B] using hπ₁
        linarith
      have hq_sum : (π₁ 0).toReal + (π₁ 1).toReal = 1 := by
        have h' := π₁.sum_toReal_eq_one
        rwa [Fin.sum_univ_two] at h'
      have hb0F : bayesStepFunc W (uniformInitialBelief 3) 0 false = ![0, 1 / 2, 1 / 2] := by
        ext m; fin_cases m <;>
          simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three] <;> norm_num
      rw [dpActionValue_def]
      simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [stageMutualInfoReward_def, hb0F, Fin.sum_univ_two]
      simp_rw [Fintype.sum_bool]
      have hH : beliefEntropy ![0, (1 / 2 : ℝ), 1 / 2] = Real.log 2 := by
        simp [beliefEntropy_def, Fin.sum_univ_three, Real.negMulLog, Real.log_inv]; ring
      have h0T : stageFeedbackProb W ![0, (1 / 2 : ℝ), 1 / 2] 0 true *
          beliefEntropy (bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 0 true) = 0 := by
        simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
      have h0F : stageFeedbackProb W ![0, (1 / 2 : ℝ), 1 / 2] 0 false *
          beliefEntropy (bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 0 false) = Real.log 2 := by
        have hsf : stageFeedbackProb W ![0, (1 / 2 : ℝ), 1 / 2] 0 false = 1 := by
          simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]; norm_num
        have hbs : bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 0 false = ![0, 1 / 2, 1 / 2] := by
          ext m; fin_cases m <;>
            simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three] <;> norm_num
        rw [hsf, hbs, hH, one_mul]
      have h1T : stageFeedbackProb W ![0, (1 / 2 : ℝ), 1 / 2] 1 true *
          beliefEntropy (bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 1 true) = 0 := by
        have hbs : bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 1 true = ![0, 1, 0] := by
          ext m; fin_cases m <;>
            simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
        rw [hbs, beliefEntropy_def, Fin.sum_univ_three]
        simp
      have h1F : stageFeedbackProb W ![0, (1 / 2 : ℝ), 1 / 2] 1 false *
          beliefEntropy (bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 1 false) = 0 := by
        have hbs : bayesStepFunc W ![0, (1 / 2 : ℝ), 1 / 2] 1 false = ![0, 0, 1] := by
          ext m; fin_cases m <;>
            simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
        rw [hbs, beliefEntropy_def, Fin.sum_univ_three]
        simp
      rw [hH, h0T, h0F, h1T, h1F]
      have hrew : Real.log 2 - ((π₁ 0).toReal * (0 + Real.log 2) + (π₁ 1).toReal * (0 + 0)) =
          (π₁ 1).toReal * Real.log 2 := by
        linarith [show (π₁ 0).toReal * Real.log 2 + (π₁ 1).toReal * Real.log 2 = Real.log 2 by
          rw [← add_mul, hq_sum, one_mul]]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hq1 (Real.log_pos one_lt_two).le
    have hV1_1F : dpBellmanValue W (admissibleStagePolicies b B) 1
        (bayesStepFunc W (uniformInitialBelief 3) 1 false) ≤ Real.log 2 := by
      rw [dpBellmanValue_succ, dpBellmanStep_def]
      refine csSup_le ⟨_, PMF.pure 0, by
        rw [mem_admissibleStagePolicies_iff]
        simp [b, B, PMF.pure_apply], rfl⟩ ?_
      rintro _ ⟨π₁, _, rfl⟩
      have hb1F : bayesStepFunc W (uniformInitialBelief 3) 1 false = ![1 / 2, 0, 1 / 2] := by
        ext m; fin_cases m <;>
          simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three] <;> norm_num
      rw [dpActionValue_def]
      simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [stageMutualInfoReward_def, hb1F]
      have hH : beliefEntropy ![(1 / 2 : ℝ), 0, 1 / 2] = Real.log 2 := by
        simp [beliefEntropy_def, Fin.sum_univ_three, Real.negMulLog, Real.log_inv]; ring
      have h_nn : 0 ≤ ∑ x' : Fin 2, (π₁ x').toReal * ∑ z' : Bool,
          stageFeedbackProb W ![(1 / 2 : ℝ), 0, 1 / 2] x' z' *
            beliefEntropy (bayesStepFunc W ![(1 / 2 : ℝ), 0, 1 / 2] x' z') := by
        refine Finset.sum_nonneg fun x' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun z' _ ↦ ?_)
        by_cases hsf : stageFeedbackProb W ![(1 / 2 : ℝ), 0, 1 / 2] x' z' = 0
        · rw [hsf, zero_mul]
        · exact mul_nonneg
            (stageFeedbackProb_nonneg W ![(1 / 2 : ℝ), 0, 1 / 2] x' z'
              (fun m ↦ by fin_cases m <;> norm_num) (fun m ↦ ENNReal.toReal_nonneg))
            (beliefEntropy_nonneg_of_isProbDist (isProbDist_bayesStepFunc
              ⟨fun m ↦ by fin_cases m <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
              W x' z' (fun m ↦ ENNReal.toReal_nonneg) hsf))
      linarith [hH]
    rw [dpActionValue_def, stageMutualInfoReward_def]
    have hH0 : beliefEntropy (uniformInitialBelief 3) = Real.log 3 := by simp
    have hsf0T : stageFeedbackProb W (uniformInitialBelief 3) 0 true = 1 / 3 := by
      simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
    have hsf0F : stageFeedbackProb W (uniformInitialBelief 3) 0 false = 2 / 3 := by
      simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]; norm_num
    have hsf1T : stageFeedbackProb W (uniformInitialBelief 3) 1 true = 1 / 3 := by
      simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
    have hsf1F : stageFeedbackProb W (uniformInitialBelief 3) 1 false = 2 / 3 := by
      simp [stageFeedbackProb_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]; norm_num
    have hH0T : beliefEntropy (bayesStepFunc W (uniformInitialBelief 3) 0 true) = 0 := by
      have hb : bayesStepFunc W (uniformInitialBelief 3) 0 true = ![1, 0, 0] := by
        ext m; fin_cases m <;> simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
      rw [hb, beliefEntropy_def, Fin.sum_univ_three]; simp
    have hH1T : beliefEntropy (bayesStepFunc W (uniformInitialBelief 3) 1 true) = 0 := by
      have hb : bayesStepFunc W (uniformInitialBelief 3) 1 true = ![0, 1, 0] := by
        ext m; fin_cases m <;> simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three]
      rw [hb, beliefEntropy_def, Fin.sum_univ_three]; simp
    have hH0F : beliefEntropy (bayesStepFunc W (uniformInitialBelief 3) 0 false) = Real.log 2 := by
      have hb : bayesStepFunc W (uniformInitialBelief 3) 0 false = ![0, 1 / 2, 1 / 2] := by
        ext m; fin_cases m <;>
          simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three] <;> norm_num
      rw [hb, beliefEntropy_def, Fin.sum_univ_three]; simp [Real.negMulLog, Real.log_inv]; ring
    have hH1F : beliefEntropy (bayesStepFunc W (uniformInitialBelief 3) 1 false) = Real.log 2 := by
      have hb : bayesStepFunc W (uniformInitialBelief 3) 1 false = ![1 / 2, 0, 1 / 2] := by
        ext m; fin_cases m <;>
          simp [bayesStepFunc_apply, W, K, PMF.pure_apply, Fin.sum_univ_three] <;> norm_num
      rw [hb, beliefEntropy_def, Fin.sum_univ_three]; simp [Real.negMulLog, Real.log_inv]; ring
    rw [hH0, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [Fintype.sum_bool]
    simp only [hsf0T, hsf0F, hsf1T, hsf1F, hH0T, hH0F, hH1T, hH1F, hV1_0T, hV1_1T, mul_zero,
      zero_add]
    have hV_ub : (π₀ 0).toReal * ((2 / 3 : ℝ) *
          dpBellmanValue W (admissibleStagePolicies b B) 1
            (bayesStepFunc W (uniformInitialBelief 3) 0 false)) +
        (π₀ 1).toReal * ((2 / 3 : ℝ) *
          dpBellmanValue W (admissibleStagePolicies b B) 1
            (bayesStepFunc W (uniformInitialBelief 3) 1 false)) ≤
        (π₀ 0).toReal * ((2 / 3 : ℝ) * ((1 / 2 : ℝ) * Real.log 2)) +
          (π₀ 1).toReal * ((2 / 3 : ℝ) * Real.log 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV1_0F (by norm_num)) hp_nn0)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV1_1F (by norm_num)) hp_nn1)
    have hmid : Real.log 3 - ((π₀ 0).toReal * (2 / 3 * Real.log 2) +
        (π₀ 1).toReal * (2 / 3 * Real.log 2)) +
        ((π₀ 0).toReal * (2 / 3 * (1 / 2 * Real.log 2)) + (π₀ 1).toReal * (2 / 3 * Real.log 2)) =
        Real.log 3 - (1 / 3 : ℝ) * (π₀ 0).toReal * Real.log 2 := by
      ring
    have hfinal : (1 / 6 : ℝ) * Real.log 2 ≤ (1 / 3 : ℝ) * (π₀ 0).toReal * Real.log 2 := by
      nlinarith [Real.log_pos one_lt_two]
    linarith
  have hindep : (fun p : Fin 3 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
      ⟂ᵢ[(blockJointPMF 3 K π).toMeasure] (fun p ↦ p.2.1) := by
    refine blockJointPMF_indep_of_openLoop K π fun t x_prev z₁ z₂ ↦ ?_
    fin_cases t <;> rfl
  have hcond_zero : condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
      (blockJointPMF 3 K π).toMeasure = 0 := by
    let P := (blockJointPMF 3 K π).toMeasure
    rw [condEntropyRVReal_eq_zero_iff_measureReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    rintro ⟨x, z⟩ hxz
    let s₀ : Fin 3 :=
      if x 0 = 0 then (if z 0 then 0 else if z 1 then 1 else 2)
      else (if z 0 then 1 else if z 1 then 0 else 2)
    refine ⟨s₀, ?_⟩
    have hother : ∀ s' : Fin 3, s' ≠ s₀ →
        P.real ((fun p ↦ p.1) ⁻¹' {s'} ∩ (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) = 0 := by
      intro s' hs'
      have hpre : (fun p : Fin 3 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s'} ∩
          (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} = {(s', x, z)} := by
        ext ⟨s'', x'', z''⟩; simp [eq_comm]
      rw [hpre, Measure.real,
        (blockJointPMF 3 K π).toMeasure_apply_singleton _ (measurableSet_singleton _),
        blockJointPMF_apply]
      by_cases hx1 : x 1 = if x 0 = 0 then 1 else 0
      · have hK0 : (∏ t : Fin 2, K (x t) s' (z t)) = 0 := by
          rw [Fin.prod_univ_two, hx1]
          fin_cases s' <;>
            by_cases hx0 : x 0 = 0 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;>
            simp_all [s₀, K, PMF.pure_apply]
        simp [hK0]
      · have hd0 : directedPolicyProb π x z = 0 := by
          rw [directedPolicyProb_def, Fin.prod_univ_two]
          have hd1 : π 1 (fun k : Fin (1 : Fin 2).1 ↦ x ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
              (fun k : Fin (1 : Fin 2).1 ↦ z ⟨k.1, k.2.trans (1 : Fin 2).2⟩) (x 1) = 0 := by
            change PMF.pure (if x 0 = 0 then 1 else 0) (x 1) = 0
            rw [PMF.pure_apply, ite_eq_right hx1]
          rw [hd1, mul_zero]
        simp [hd0]
    have hsum : P.real ((fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
        ∑ s' : Fin 3, P.real ((fun p ↦ p.1) ⁻¹' {s'} ∩
          (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) := by
      have hdisj : Pairwise fun s₁ s₂ : Fin 3 ↦
          Disjoint ((fun p : Fin 3 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s₁} ∩
              (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)})
            ((fun p ↦ p.1) ⁻¹' {s₂} ∩ (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) :=
        fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
      have hunion : (⋃ s' : Fin 3,
          (fun p : Fin 3 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1) ⁻¹' {s'} ∩
            (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)}) =
          (fun p ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} := by ext p; simp
      conv_lhs => rw [← hunion]
      rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    rw [hsum]
    exact (Finset.sum_eq_single s₀ (fun s' _ hs' ↦ hother s' hs')
      (fun hs0 ↦ absurd (Finset.mem_univ s₀) hs0)).symm
  have hrate : blockSensingRate 3 K π = Real.log 3 := by
    rw [blockSensingRate_eq_log_sub_condEntropy_of_indep K π hindep, hcond_zero, sub_zero]
    norm_num
  have hlt_rate : dpBellmanValue W (admissibleStagePolicies b B) 2 (uniformInitialBelief 3) <
      blockSensingRate 3 K π := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hcap_le : blockSensingRate 3 K π ≤ sensingCapacity 3 2 K b B := by
    rw [sensingCapacity_def]
    refine le_csSup ⟨Real.log 3, ?_⟩ ⟨π, hpi_mem, rfl⟩
    rintro _ ⟨π', _, rfl⟩
    have h1 := blockSensingRate_le_log_sub_condEntropy K π'
    have hnn := condEntropyRVReal_nonneg (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
      (blockJointPMF 3 K π').toMeasure
    norm_num at h1 ⊢
    linarith
  exact ⟨K, b, B, π, hpi_mem, hpi_not_hist, hbellman_le, hrate, hlt_rate,
    hlt_rate.trans_le hcap_le⟩

private lemma negMulLog_pair_le {q : ℝ} (hq0 : 0 ≤ q) (hq19 : q ≤ 1 / 19) :
    Real.negMulLog q + Real.negMulLog (1 - q) ≤ 4 / 19 := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp; norm_num
  · have h1q_pos : 0 < 1 - q := by linarith
    have hb1 : Real.negMulLog (1 - q) ≤ q := by
      rw [Real.negMulLog]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h1q_pos)
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1q_pos.le
      have hrhs : (1 - q) * ((1 - q)⁻¹ - 1) = q := by
        rw [mul_sub, mul_inv_cancel₀ h1q_pos.ne']; ring
      linarith
    have hexp3 : (19 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (2.71 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      linarith [show (19 : ℝ) ≤ (2.71 : ℝ) ^ 3 by norm_num]
    have hlog19 : Real.log 19 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).2 hexp3
    have hlog19_nn : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
    have hb2 : Real.negMulLog q ≤ q * Real.log 19 + (1 / 19 - q) := by
      rw [Real.negMulLog]
      have h19q_pos : 0 < 19 * q := by positivity
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h19q_pos)
      rw [Real.log_inv, Real.log_mul (by norm_num) hq_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hrhs : q * ((19 * q)⁻¹ - 1) = 1 / 19 - q := by field_simp [hq_pos.ne']
      linarith
    have hq_log : q * Real.log 19 ≤ (1 / 19 : ℝ) * 3 :=
      mul_le_mul hq19 hlog19 hlog19_nn (by norm_num)
    linarith

/-- **Physical GBP AWGN separation between Definition 2 and Algorithm 1 (`lines 262 vs. 613, 624`
erratum)**: for $M = 2$ beams, $\mathsf{Q} = 2$ slots, $q = 1$, threshold $\nu = 3$ ($2\nu = 6$,
$0 < P_{\mathrm{FA}}, P_{\mathrm{MD}} < 1/2$), and per-slot power budget $B = 8$, there exist a
two-matrix codebook `mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ` and an open-loop causal policy $\pi$
such that under `K x s := gbpMatrixFeedbackPMF 3 (mat x) s` and `cost x := gbpMatrixPower (mat x)`,
$\pi$ is marginally admissible (`admissibleMarginalPolicies 2 2 K cost 8`), violates per-belief
admissibility (`admissibleHistoryPolicies 2 (admissibleStagePolicies cost 8)`), and strictly beats
Algorithm 1's `dpBellmanValue`: `dpBellmanValue < blockSensingRate ≤ sensingCapacity`. -/
theorem exists_physical_marginalPolicy_strictly_beats_dpBellmanValue :
    ∃ (mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ) (π : CausalInputPolicy 2 (Fin 2)),
      let K : Fin 2 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (mat x) s
      let cost : Fin 2 → ℝ := fun x ↦ gbpMatrixPower (mat x)
      let W : Bool → Fin 2 → Fin 2 → ℝ := fun z x m ↦ (K x m z).toReal
      mat 0 = 0 ∧
      0 < (K 0 0 true).toReal ∧ (K 0 0 true).toReal < 1 / 2 ∧
      0 < (K 1 0 false).toReal ∧ (K 1 0 false).toReal < 1 / 2 ∧
      π ∈ admissibleMarginalPolicies 2 2 K cost 8 ∧
      π ∉ admissibleHistoryPolicies 2 (admissibleStagePolicies cost 8) ∧
      dpBellmanValue W (admissibleStagePolicies cost 8) 2 (uniformInitialBelief 2) <
        blockSensingRate 2 K π ∧
      dpBellmanValue W (admissibleStagePolicies cost 8) 2 (uniformInitialBelief 2) <
        sensingCapacity 2 2 K cost 8 := by
  let X₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun s _ ↦ if s = 0 then 4 else 0
  let mat : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun x ↦ if x = 0 then 0 else X₁
  let K : Fin 2 → Fin 2 → PMF Bool := fun x s ↦ gbpMatrixFeedbackPMF 3 (mat x) s
  let cost : Fin 2 → ℝ := fun x ↦ gbpMatrixPower (mat x)
  let W : Bool → Fin 2 → Fin 2 → ℝ := fun z x m ↦ (K x m z).toReal
  let A : Set (PMF (Fin 2)) := admissibleStagePolicies cost 8
  let π : CausalInputPolicy 2 (Fin 2) := fun t x_prev _ ↦
    match t with
    | ⟨0, _⟩ => PMF.uniformFintype (Fin 2)
    | ⟨1, _⟩ => PMF.pure (if x_prev 0 = 0 then 1 else 0)
  have hcost0 : cost 0 = 0 := by simp [cost, mat]
  have hcost1 : cost 1 = 16 := by
    simp [cost, mat, X₁, gbpMatrixPower_def, Fin.sum_univ_two, Complex.normSq_ofNat]; norm_num
  have hW_nn : ∀ z x m, 0 ≤ W z x m := fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hW_sum : ∀ x m, W true x m + W false x m = 1 := fun x m ↦ by
    simpa [W, Fintype.sum_bool] using (K x m).sum_toReal_eq_one
  have hfa_bds := one_sub_cdf_chiSquaredMeasure_two_six_bounds
  have hmd_bds := cdf_noncentralChiSquaredMeasure_two_thirty_two_six_bounds
  have hW0_true : ∀ m : Fin 2, W true 0 m = 1 - cdf (chiSquaredMeasure 2) 6 := fun m ↦ by
    have hr0 : mat 0 m = 0 := by ext k; simp [mat]
    have h := gbpMatrixFeedbackPMF_zero_row_toReal_true 3 (mat 0) m hr0
    rwa [show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
  have hW0_false : ∀ m : Fin 2, W false 0 m = cdf (chiSquaredMeasure 2) 6 := fun m ↦ by
    linarith [hW_sum 0 m, hW0_true m]
  have hW0_eq : ∀ z m, W z 0 m = W z 0 0 := fun z m ↦ by
    cases z <;> simp [hW0_true, hW0_false]
  have hW0_pos : ∀ z : Bool, 0 < W z 0 0 := fun z ↦ by
    cases z
    · linarith [hW0_false 0, hfa_bds.2]
    · linarith [hW0_true 0, hfa_bds.1]
  have hW1_0_false : W false 1 0 = cdf (noncentralChiSquaredMeasure 2 32) 6 := by
    have h := gbpMatrixFeedbackPMF_toReal_false 3 (mat 1) 0
    have hnorm : (2 : ℝ) * ∑ k : Fin 1, Complex.normSq (mat 1 0 k) = 32 := by
      simp [mat, X₁, Complex.normSq_ofNat]; norm_num
    have hnn : (⟨2 * ∑ k : Fin 1, Complex.normSq (mat 1 0 k),
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ : ℝ≥0) =
        32 := NNReal.eq hnorm
    rw [hnn, show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
    exact h
  have hW1_0_true : W true 1 0 = 1 - cdf (noncentralChiSquaredMeasure 2 32) 6 := by
    linarith [hW_sum 1 0, hW1_0_false]
  have hW1_1_true : W true 1 1 = 1 - cdf (chiSquaredMeasure 2) 6 := by
    have hr0 : mat 1 1 = 0 := by ext k; fin_cases k; simp [mat, X₁]
    have h := gbpMatrixFeedbackPMF_zero_row_toReal_true 3 (mat 1) 1 hr0
    rwa [show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at h
  have hW1_1_false : W false 1 1 = cdf (chiSquaredMeasure 2) 6 := by
    linarith [hW_sum 1 1, hW1_1_true]
  have hsf0 : ∀ {k : Fin 2 → ℝ}, IsProbDist k → ∀ z : Bool,
      stageFeedbackProb W k 0 z = W z 0 0 := fun {k} hk z ↦ by
    have hk_sum : k 0 + k 1 = 1 := by simpa [Fin.sum_univ_two] using hk.2
    rw [stageFeedbackProb_apply, Fin.sum_univ_two, hW0_eq z 1, ← add_mul, hk_sum, one_mul]
  have hbs0 : ∀ {k : Fin 2 → ℝ}, IsProbDist k → ∀ z : Bool,
      bayesStepFunc W k 0 z = k := fun {k} hk z ↦ by
    ext m
    rw [bayesStepFunc_apply, hW0_eq z m, ← stageFeedbackProb_apply, hsf0 hk z,
      mul_div_cancel_right₀ _ (hW0_pos z).ne']
  have hrew_stage : ∀ {k : Fin 2 → ℝ}, IsProbDist k → ∀ π_s : PMF (Fin 2),
      stageMutualInfoReward W k π_s =
        (π_s 1).toReal * stageMutualInfoReward W k (PMF.pure 1) := fun {k} hk π_s ↦ by
    have hp_sum : (π_s 0).toReal + (π_s 1).toReal = 1 := by
      have h := π_s.sum_toReal_eq_one; rwa [Fin.sum_univ_two] at h
    have hz0 : (∑ z : Bool, stageFeedbackProb W k 0 z * beliefEntropy (bayesStepFunc W k 0 z)) =
        beliefEntropy k := by
      simp_rw [hbs0 hk, ← Finset.sum_mul, sum_bool_stageFeedbackProb W k 0 (hW_sum 0), hk.2,
        one_mul]
    rw [stageMutualInfoReward_def, stageMutualInfoReward_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hz0]
    simp only [PMF.pure_apply, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero, zero_mul,
      ENNReal.toReal_one, one_mul, zero_add]
    linarith [show (π_s 0).toReal * beliefEntropy k + (π_s 1).toReal * beliefEntropy k =
      beliefEntropy k by rw [← add_mul, hp_sum, one_mul]]
  have hA_ne : A.Nonempty := ⟨PMF.pure 0, by
    rw [mem_admissibleStagePolicies_iff, Fin.sum_univ_two]
    simp [hcost0, hcost1]⟩
  have hV1_le : ∀ {k : Fin 2 → ℝ}, IsProbDist k →
      dpBellmanValue W A 1 k ≤ (1 / 2 : ℝ) * stageMutualInfoReward W k (PMF.pure 1) :=
    fun {k} hk ↦ by
      rw [dpBellmanValue_succ, dpBellmanStep_def]
      refine csSup_le (hA_ne.image _) ?_
      rintro _ ⟨π₁, hπ₁, rfl⟩
      rw [mem_admissibleStagePolicies_iff, Fin.sum_univ_two, hcost0, hcost1] at hπ₁
      have hq1 : (π₁ 1).toReal ≤ 1 / 2 := by linarith
      have hr_nn := stageMutualInfoReward_nonneg W hW_nn hW_sum hk (PMF.pure 1)
      rw [dpActionValue_def]
      simp_rw [dpBellmanValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [hrew_stage hk π₁]
      exact mul_le_mul_of_nonneg_right hq1 hr_nn
  have hV1_le_ent : ∀ {k : Fin 2 → ℝ}, IsProbDist k →
      dpBellmanValue W A 1 k ≤ (1 / 2 : ℝ) * beliefEntropy k := fun {k} hk ↦ by
    refine (hV1_le hk).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [stageMutualInfoReward_def, Fin.sum_univ_two]
    simp only [PMF.pure_apply, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero, zero_mul,
      ENNReal.toReal_one, one_mul, zero_add]
    have h_nn : 0 ≤ ∑ z : Bool, stageFeedbackProb W k 1 z *
        beliefEntropy (bayesStepFunc W k 1 z) :=
      Finset.sum_nonneg fun z _ ↦ by
        by_cases hsf : stageFeedbackProb W k 1 z = 0
        · rw [hsf, zero_mul]
        · exact mul_nonneg (stageFeedbackProb_nonneg W k 1 z hk.1 (hW_nn z 1))
            (beliefEntropy_nonneg_of_isProbDist
              (isProbDist_bayesStepFunc hk W 1 z (hW_nn z 1) hsf))
    linarith
  let k₀ : Fin 2 → ℝ := uniformInitialBelief 2
  have hk₀ : IsProbDist k₀ := isProbDist_uniformInitialBelief 2
  set R₁ : ℝ := stageMutualInfoReward W k₀ (PMF.pure 1)
  set E₁ : ℝ := ∑ z : Bool, stageFeedbackProb W k₀ 1 z * beliefEntropy (bayesStepFunc W k₀ 1 z)
  have hR₁_eq : R₁ = Real.log 2 - E₁ := by
    simp only [R₁, E₁, stageMutualInfoReward_def, Fin.sum_univ_two, PMF.pure_apply, zero_ne_one,
      ↓reduceIte, ENNReal.toReal_zero, zero_mul, ENNReal.toReal_one, one_mul, zero_add, k₀,
      beliefEntropy_uniformInitialBelief, Nat.cast_ofNat]
  have hV2_le : dpBellmanValue W A 2 k₀ ≤ (1 / 2 : ℝ) * R₁ + (1 / 4 : ℝ) * Real.log 2 := by
    rw [dpBellmanValue_succ, dpBellmanStep_def]
    refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨π₀, hπ₀, rfl⟩
    rw [mem_admissibleStagePolicies_iff, Fin.sum_univ_two, hcost0, hcost1] at hπ₀
    have hq0_le : (π₀ 1).toReal ≤ 1 / 2 := by linarith
    have hp0_sum : (π₀ 0).toReal + (π₀ 1).toReal = 1 := by
      have h := π₀.sum_toReal_eq_one; rwa [Fin.sum_univ_two] at h
    rw [dpActionValue_def, hrew_stage hk₀ π₀, Fin.sum_univ_two]
    have hcont0 : (∑ z : Bool, stageFeedbackProb W k₀ 0 z *
        dpBellmanValue W A 1 (bayesStepFunc W k₀ 0 z)) ≤ (1 / 2 : ℝ) * R₁ := by
      simp_rw [hbs0 hk₀]
      calc (∑ z : Bool, stageFeedbackProb W k₀ 0 z * dpBellmanValue W A 1 k₀)
          = (∑ z : Bool, stageFeedbackProb W k₀ 0 z) * dpBellmanValue W A 1 k₀ :=
            (Finset.sum_mul _ _ _).symm
        _ = dpBellmanValue W A 1 k₀ := by
            rw [sum_bool_stageFeedbackProb W k₀ 0 (hW_sum 0), hk₀.2, one_mul]
        _ ≤ (1 / 2 : ℝ) * R₁ := hV1_le hk₀
    have hcont1 : (∑ z : Bool, stageFeedbackProb W k₀ 1 z *
        dpBellmanValue W A 1 (bayesStepFunc W k₀ 1 z)) ≤ (1 / 2 : ℝ) * E₁ := by
      rw [show (1 / 2 : ℝ) * E₁ = ∑ z : Bool,
          stageFeedbackProb W k₀ 1 z * ((1 / 2 : ℝ) * beliefEntropy (bayesStepFunc W k₀ 1 z)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hsf : stageFeedbackProb W k₀ 1 z = 0
      · rw [hsf, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (hV1_le_ent (isProbDist_bayesStepFunc hk₀ W 1 z (hW_nn z 1) hsf))
          (stageFeedbackProb_nonneg W k₀ 1 z hk₀.1 (hW_nn z 1))
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hcont0 (ENNReal.toReal_nonneg (a := π₀ 0)))
      (mul_le_mul_of_nonneg_left hcont1 (ENNReal.toReal_nonneg (a := π₀ 1)))
    have halg : (π₀ 1).toReal * R₁ +
        ((π₀ 0).toReal * ((1 / 2 : ℝ) * R₁) + (π₀ 1).toReal * ((1 / 2 : ℝ) * (Real.log 2 - R₁))) =
        (1 / 2 : ℝ) * R₁ + (1 / 2 : ℝ) * (π₀ 1).toReal * Real.log 2 := by
      linarith [show (π₀ 0).toReal * R₁ + (π₀ 1).toReal * R₁ = R₁ by
        rw [← add_mul, hp0_sum, one_mul]]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith [hR₁_eq]
  have hE₁_le : E₁ ≤ 4 / 19 := by
    have hterm : ∀ z : Bool, beliefEntropy (bayesStepFunc W k₀ 1 z) ≤ 4 / 19 := fun z ↦ by
      cases z
      · have hsf_pos : (19 / 40 : ℝ) ≤ stageFeedbackProb W k₀ 1 false := by
          rw [stageFeedbackProb_apply, Fin.sum_univ_two]
          simp only [k₀, uniformInitialBelief_apply, Nat.cast_ofNat]
          linarith [hW1_0_false, hW1_1_false, hmd_bds.1, hfa_bds.2]
        have hk_dist := isProbDist_bayesStepFunc hk₀ W 1 false (hW_nn false 1)
          (show stageFeedbackProb W k₀ 1 false ≠ 0 by linarith)
        have hq0_nn : 0 ≤ bayesStepFunc W k₀ 1 false 0 := hk_dist.1 0
        have hq0_le : bayesStepFunc W k₀ 1 false 0 ≤ 1 / 19 := by
          rw [bayesStepFunc_apply, ← stageFeedbackProb_apply, div_le_iff₀ (by linarith)]
          simp only [k₀, uniformInitialBelief_apply, Nat.cast_ofNat]
          linarith [hW1_0_false, hmd_bds.2, hsf_pos]
        have hq1_eq : bayesStepFunc W k₀ 1 false 1 = 1 - bayesStepFunc W k₀ 1 false 0 := by
          have hs : bayesStepFunc W k₀ 1 false 0 + bayesStepFunc W k₀ 1 false 1 = 1 := by
            simpa [Fin.sum_univ_two] using hk_dist.2
          linarith
        rw [beliefEntropy_def, Fin.sum_univ_two, hq1_eq]
        exact negMulLog_pair_le hq0_nn hq0_le
      · have hsf_pos : (19 / 40 : ℝ) ≤ stageFeedbackProb W k₀ 1 true := by
          rw [stageFeedbackProb_apply, Fin.sum_univ_two]
          simp only [k₀, uniformInitialBelief_apply, Nat.cast_ofNat]
          linarith [hW1_0_true, hW1_1_true, hmd_bds.2, hfa_bds.1]
        have hk_dist := isProbDist_bayesStepFunc hk₀ W 1 true (hW_nn true 1)
          (show stageFeedbackProb W k₀ 1 true ≠ 0 by linarith)
        have hq1_nn : 0 ≤ bayesStepFunc W k₀ 1 true 1 := hk_dist.1 1
        have hq1_le : bayesStepFunc W k₀ 1 true 1 ≤ 1 / 19 := by
          rw [bayesStepFunc_apply, ← stageFeedbackProb_apply, div_le_iff₀ (by linarith)]
          simp only [k₀, uniformInitialBelief_apply, Nat.cast_ofNat]
          linarith [hW1_1_true, hfa_bds.2, hsf_pos]
        have hq0_eq : bayesStepFunc W k₀ 1 true 0 = 1 - bayesStepFunc W k₀ 1 true 1 := by
          have hs : bayesStepFunc W k₀ 1 true 0 + bayesStepFunc W k₀ 1 true 1 = 1 := by
            simpa [Fin.sum_univ_two] using hk_dist.2
          linarith
        rw [beliefEntropy_def, Fin.sum_univ_two, hq0_eq, add_comm]
        exact negMulLog_pair_le hq1_nn hq1_le
    calc E₁ ≤ ∑ z : Bool, stageFeedbackProb W k₀ 1 z * (4 / 19 : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z)
            (stageFeedbackProb_nonneg W k₀ 1 z hk₀.1 (hW_nn z 1))
      _ = (∑ z : Bool, stageFeedbackProb W k₀ 1 z) * (4 / 19 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 4 / 19 := by rw [sum_bool_stageFeedbackProb W k₀ 1 (hW_sum 1), hk₀.2, one_mul]
  have hpi_mem : π ∈ admissibleMarginalPolicies 2 2 K cost 8 := by
    rw [mem_admissibleMarginalPolicies_iff]
    intro j
    have hKsum : ∀ (x₀ x₁ : Fin 2) (s : Fin 2),
        (∑ z : Fin 2 → Bool, (K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) = 1 :=
      fun x₀ x₁ s ↦ by simpa [Fin.prod_univ_two] using sum_kernel_prod_toReal_eq_one K s ![x₀, x₁]
    have hprob : ∀ s x₀ x₁ z₀ z₁,
        (blockJointPMF 2 K π (s, ![x₀, x₁], ![z₀, z₁])).toReal =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            ((K x₀ s z₀).toReal * (K x₁ s z₁).toReal) := fun s x₀ x₁ z₀ z₁ ↦ by
      rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_two, Fin.prod_univ_two]
      have h0 : π 0 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩) x₀ =
          PMF.uniformFintype (Fin 2) x₀ := rfl
      have h1 : π 1 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩) x₁ =
          PMF.pure (if x₀ = 0 then (1 : Fin 2) else 0) x₁ := rfl
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_ofNat] at *
      have heq0 : (π 0 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (0 : Fin 2).2⟩) x₀).toReal = (1 / 2 : ℝ) := by
        rw [h0, PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
      have heq1 : (π 1 (fun k ↦ ![x₀, x₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
          (fun k ↦ ![z₀, z₁] ⟨k.1, k.2.trans (1 : Fin 2).2⟩) x₁).toReal =
          if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0 := by
        rw [h1, PMF.pure_apply]; split_ifs <;> simp
      have hcast : ((2 : ℝ≥0∞)).toReal⁻¹ = 1 / 2 := by norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 ⊢
      rw [heq0, heq1, hcast]; ring
    have hsplit : ∀ (g : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Bool) → ℝ),
        (∑ p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool), g p.1 p.2.1 p.2.2) =
        ∑ s : Fin 2, ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ z : Fin 2 → Bool, g s ![x₀, x₁] z := by
      intro g
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, ← (Fin.snocEquiv fun _ : Fin 2 ↦ Fin 2).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      have he : (Fin.snocEquiv fun _ ↦ Fin 2) (x₁, fun _ ↦ x₀) = ![x₀, x₁] := by
        ext i; fin_cases i <;> rfl
      change (∑ b_1 : Fin 2 → Bool,
          g s ((Fin.snocEquiv fun _ ↦ Fin 2) (x₁, fun _ ↦ x₀)) b_1) = _
      rw [he]
    rw [hsplit fun s x z ↦ (blockJointPMF 2 K π (s, x, z)).toReal * cost (x j)]
    have hsum_z : ∀ (s : Fin 2) (x₀ x₁ : Fin 2),
        (∑ z : Fin 2 → Bool, (blockJointPMF 2 K π (s, ![x₀, x₁], z)).toReal *
          cost (![x₀, x₁] j)) =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            cost (![x₀, x₁] j) := fun s x₀ x₁ ↦ by
      have hz : ∀ z : Fin 2 → Bool,
          (blockJointPMF 2 K π (s, ![x₀, x₁], z)).toReal =
            (1 / 2 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
              ((K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) := fun z ↦ by
        have hzz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
        simpa [hzz] using hprob s x₀ x₁ (z 0) (z 1)
      simp_rw [hz]
      have hz1 : (∑ z : Fin 2 → Bool, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
          ((K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal) * cost (![x₀, x₁] j)) =
          ((1 / 2 : ℝ) * (1 / 2 : ℝ) * (if x₁ = (if x₀ = 0 then 1 else 0) then 1 else 0) *
            cost (![x₀, x₁] j)) *
            ∑ z : Fin 2 → Bool, (K x₀ s (z 0)).toReal * (K x₁ s (z 1)).toReal := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hz1, hKsum, mul_one]
    simp_rw [hsum_z]
    fin_cases j <;> simp [Fin.sum_univ_two, hcost0, hcost1] <;> norm_num
  have hpi_not_hist : π ∉ admissibleHistoryPolicies 2 A := by
    intro hmem
    have h1 := hmem 1 (fun _ ↦ 0) (fun _ ↦ false)
    rw [mem_admissibleStagePolicies_iff, Fin.sum_univ_two] at h1
    simp [π, hcost0, hcost1, PMF.pure_apply] at h1
    norm_num at h1
  have hindep : (fun p : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Bool) ↦ p.1)
      ⟂ᵢ[(blockJointPMF 2 K π).toMeasure] (fun p ↦ p.2.1) := by
    refine blockJointPMF_indep_of_openLoop K π fun t _ _ _ ↦ ?_
    fin_cases t <;> rfl
  have hrate_eq : blockSensingRate 2 K π = R₁ := by
    rw [blockSensingRate_eq_dpHistoryPolicyValue_of_indep K π hindep]
    change dpHistoryPolicyValue W π k₀ = R₁
    rw [dpHistoryPolicyValue_succ, hrew_stage hk₀, Fin.sum_univ_two]
    have hu0 : (π ⟨0, Nat.succ_pos 1⟩ Fin.elim0 Fin.elim0 0).toReal = 1 / 2 := by
      change (PMF.uniformFintype (Fin 2) 0).toReal = 1 / 2
      rw [PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
    have hu1 : (π ⟨0, Nat.succ_pos 1⟩ Fin.elim0 Fin.elim0 1).toReal = 1 / 2 := by
      change (PMF.uniformFintype (Fin 2) 1).toReal = 1 / 2
      rw [PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
    have hsh0 : ∀ z : Bool,
        dpHistoryPolicyValue W (shiftHistoryPolicy π 0 z) (bayesStepFunc W k₀ 0 z) = R₁ :=
      fun z ↦ by
        rw [hbs0 hk₀ z, dpHistoryPolicyValue_succ]
        simp_rw [dpHistoryPolicyValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero]
        have hp : shiftHistoryPolicy π 0 z ⟨0, Nat.succ_pos 0⟩ Fin.elim0 Fin.elim0 =
            PMF.pure 1 := rfl
        rw [hp]
    have hsh1 : ∀ z : Bool,
        dpHistoryPolicyValue W (shiftHistoryPolicy π 1 z) (bayesStepFunc W k₀ 1 z) = 0 :=
      fun z ↦ by
        rw [dpHistoryPolicyValue_succ]
        simp_rw [dpHistoryPolicyValue_zero, mul_zero, Finset.sum_const_zero, mul_zero,
          Finset.sum_const_zero, add_zero]
        have hp : shiftHistoryPolicy π 1 z ⟨0, Nat.succ_pos 0⟩ Fin.elim0 Fin.elim0 =
            PMF.pure 0 := rfl
        have hsf_ne : stageFeedbackProb W k₀ 1 z ≠ 0 := by
          rw [stageFeedbackProb_apply, Fin.sum_univ_two]
          simp only [k₀, uniformInitialBelief_apply, Nat.cast_ofNat]
          cases z <;>
            linarith [hW1_0_false, hW1_1_false, hW1_0_true, hW1_1_true, hmd_bds.1, hmd_bds.2,
              hfa_bds.1, hfa_bds.2]
        have hk1 := isProbDist_bayesStepFunc hk₀ W 1 z (hW_nn z 1) hsf_ne
        rw [hp, hrew_stage hk1 (PMF.pure 0)]
        simp
    rw [hu0, hu1]
    simp_rw [hsh0, hsh1, mul_zero, Finset.sum_const_zero, mul_zero, add_zero, ← Finset.sum_mul,
      sum_bool_stageFeedbackProb W k₀ 0 (hW_sum 0), hk₀.2, one_mul]
    ring
  have hlt_rate : dpBellmanValue W A 2 k₀ < blockSensingRate 2 K π := by
    rw [hrate_eq]
    have hlog2 := Real.log_two_gt_d9
    linarith [hV2_le, hR₁_eq, hE₁_le]
  have hcap_le : blockSensingRate 2 K π ≤ sensingCapacity 2 2 K cost 8 := by
    rw [sensingCapacity_def]
    refine le_csSup ⟨Real.log 2, ?_⟩ ⟨π, hpi_mem, rfl⟩
    rintro _ ⟨π', _, rfl⟩
    have h1 := blockSensingRate_le_log_sub_condEntropy K π'
    have hnn := condEntropyRVReal_nonneg (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
      (blockJointPMF 2 K π').toMeasure
    norm_num at h1 ⊢
    linarith
  exact ⟨mat, π, rfl,
    by change 0 < W true 0 0; linarith [hW0_true 0, hfa_bds.1],
    by change W true 0 0 < 1 / 2; linarith [hW0_true 0, hfa_bds.2],
    by change 0 < W false 1 0; linarith [hW1_0_false, hmd_bds.1],
    by change W false 1 0 < 1 / 2; linarith [hW1_0_false, hmd_bds.2],
    hpi_mem, hpi_not_hist, hlt_rate, hlt_rate.trans_le hcap_le⟩

end MarginalVsPerBeliefSeparation

end Papers.arxiv_2508_20997

end
