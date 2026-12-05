module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising",
   arXiv:2510.09084v1, https://arxiv.org/abs/2510.09084v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09084.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Influence and Regret Properties (`arXiv:2510.09084`, Section 2)

This module formalizes the influence-model and regret-model results from Sections 2.3–2.6 of
`main.tex`:

## Main results

* `theorem_billboard_influence_properties` (Theorem `Th:I`, `main.tex:213-215`):
  billboard influence `I(S)` is non-negative, monotone, and submodular.
* `theorem_social_influence_properties` (Theorem `Th:I^G`, `main.tex:226-228`):
  Independent Cascade social-network influence `I^G(P)` is non-negative, monotone, and
  submodular (directly via `Cslib.GameTheory.Network.IndependentCascadeModel`).
* `prop_orthantWiseBisubmodular`, `prop_sum_isApproxBisubmodular_zero`
  (Proposition `Prop:OrthantWiseBisubmodular`, `main.tex:253-261`):
  `H(S, P) = I(S) + I^G(P)` is orthant-wise bisubmodular and `0`-approximately bisubmodular.
* `prop_approxPsi_literal_eps_false`, `prop_approxPsi_literal_eps_seed_false`,
  `interaction_marginal_slot_ge`, `interaction_marginal_seed_ge`,
  `interaction_isApproxBisubmodular`, `interaction_marginal_slot_ge_alpha_beta`
  (Proposition `Prop:ApproxPsi`, `main.tex:263-309`):
  counterexamples to the literal `max_u` additive error formula and sharp repaired bounds
  summing over users `u ∈ U`.
* `theorem_combined_influence_properties`
  (Theorem `Th:Non-bisubmodular_Proof`, `main.tex:311-316`):
  combined influence `Φ(S, P)` is non-negative, monotone, and `ε`-approximately bisubmodular.
* `advertiserRegret_nonneg`, `advertiserRegret_antitone_of_delta_zero`,
  `advertiserRegret_not_antitone_of_delta_pos`,
  `prop3_refuted_unbounded_violation_at_eps_zero`,
  `prop3_refuted_no_linear_bound`, `neg_advertiserRegret_isApproxBisubmodular_of_delta_zero`,
  `log_card_isApproxBisubmodular_zero` (Proposition `Prop:3`, `main.tex:334-343`):
  proofs of the valid parts (non-negativity, antitonicity at `δ = 0`, exact submodularity of
  `log(1 + |S| + |P|)`, approximate bisupermodularity of regret at `δ = 0`), counterexample to
  antitonicity for any `δ > 0`, and disproof of the claimed `O(ε)`-approximate bisubmodularity.
* `combined_model_nonvacuous`: unconditional non-degenerate joint witness on `Fin 2`.
-/

public section

namespace Papers.arxiv_2510_09084

open Cslib.Algorithms.Lean.Submodular Cslib.GameTheory.Network

/-! ## Section 2.3: Billboard Influence (Theorem `Th:I`) -/

section BillboardTheorems

variable {U BS : Type*} [Fintype U] [DecidableEq BS]

private theorem prod_one_sub_prob_bounds (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    0 ≤ ∏ b ∈ S, (1 - M.prob u b) ∧ ∏ b ∈ S, (1 - M.prob u b) ≤ 1 := by
  refine Finset.prod_induction (fun b ↦ 1 - M.prob u b) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun b _ ↦ ?_
  exact ⟨sub_nonneg.mpr (M.prob_le_one u b), sub_le_self 1 (M.prob_nonneg u b)⟩

private theorem prod_one_sub_prob_nonneg (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    0 ≤ ∏ b ∈ S, (1 - M.prob u b) :=
  (prod_one_sub_prob_bounds M u S).1

private theorem prod_one_sub_prob_le_one (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    ∏ b ∈ S, (1 - M.prob u b) ≤ 1 :=
  (prod_one_sub_prob_bounds M u S).2

private theorem prod_one_sub_prob_antitone (M : BillboardModel U BS) (u : U)
    {A B : Finset BS} (hAB : A ⊆ B) :
    ∏ b ∈ B, (1 - M.prob u b) ≤ ∏ b ∈ A, (1 - M.prob u b) := by
  have hsplit : ∏ b ∈ B, (1 - M.prob u b) =
      (∏ b ∈ A, (1 - M.prob u b)) * (∏ b ∈ B \ A, (1 - M.prob u b)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  exact mul_le_of_le_one_right (prod_one_sub_prob_nonneg M u A)
    (prod_one_sub_prob_le_one M u (B \ A))

/-- Single-user billboard influence `φ_u(S)` is non-negative. -/
theorem BillboardModel.userInfluence_nonneg (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    0 ≤ M.userInfluence u S := by
  rw [BillboardModel.userInfluence_eq]
  linarith [prod_one_sub_prob_le_one M u S]

/-- Single-user billboard influence `φ_u(S)` is at most `1`. -/
theorem BillboardModel.userInfluence_le_one (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    M.userInfluence u S ≤ 1 := by
  rw [BillboardModel.userInfluence_eq]
  linarith [prod_one_sub_prob_nonneg M u S]

/-- Single-user billboard influence `φ_u(S)` is monotone non-decreasing in `S`. -/
@[gcongr]
theorem BillboardModel.userInfluence_monotone (M : BillboardModel U BS) (u : U) :
    Monotone (M.userInfluence u) := by
  intro A B hAB
  rw [BillboardModel.userInfluence_eq, BillboardModel.userInfluence_eq]
  linarith [prod_one_sub_prob_antitone M u hAB]

/-- Single-user billboard influence `φ_u(S)` is submodular. -/
theorem BillboardModel.userInfluence_submodular (M : BillboardModel U BS) (u : U) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (M.userInfluence u) := by
  rw [isSubmodular_iff_isDiminishingReturns]
  intro A B b hAB hb
  have hbA : b ∉ A := fun h ↦ hb (hAB h)
  rw [M.userInfluence_insert_sub u hbA, M.userInfluence_insert_sub u hb]
  exact mul_le_mul_of_nonneg_left (prod_one_sub_prob_antitone M u hAB) (M.prob_nonneg u b)

/-- Billboard influence `I(S)` is non-negative (`main.tex:213-215`). -/
theorem BillboardModel.influence_nonneg (M : BillboardModel U BS) (S : Finset BS) :
    0 ≤ M.influence S := by
  rw [BillboardModel.influence_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦ M.userInfluence_nonneg u S

/-- Billboard influence `I(S)` is monotone non-decreasing (`main.tex:213-215`). -/
@[gcongr]
theorem BillboardModel.influence_monotone (M : BillboardModel U BS) : Monotone M.influence := by
  intro A B hAB
  rw [BillboardModel.influence_eq_sum, BillboardModel.influence_eq_sum]
  exact Finset.sum_le_sum fun u _ ↦ M.userInfluence_monotone u hAB

/-- Billboard influence `I(S)` is submodular (`main.tex:213-215`). -/
theorem BillboardModel.influence_submodular (M : BillboardModel U BS) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence := by
  have heq : M.influence = fun S ↦ ∑ u : U, M.userInfluence u S :=
    funext M.influence_eq_sum
  rw [heq]
  exact isSubmodular_sum Finset.univ fun u _ ↦ M.userInfluence_submodular u

/-- **Theorem `Th:I`** (`main.tex:213-215`, citing Zhang et al. 2020):
the billboard influence function `I(S)` is non-negative, monotone, and submodular. -/
theorem theorem_billboard_influence_properties (M : BillboardModel U BS) :
    (∀ S, 0 ≤ M.influence S) ∧ Monotone M.influence ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence :=
  ⟨M.influence_nonneg, M.influence_monotone, M.influence_submodular⟩

end BillboardTheorems

/-! ## Section 2.4: Social Network Influence (Theorem `Th:I^G`) -/

section SocialNetworkTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem `Th:I^G`** (`main.tex:226-228`, citing Kempe–Kleinberg–Tardos 2003):
the social-network influence function `I^G(P)` under the Independent Cascade Model is
non-negative, monotone, and submodular, derived directly from
`Cslib.GameTheory.Network.IndependentCascadeModel`. -/
theorem theorem_social_influence_properties (M : UndirectedICModel V) :
    (∀ P, 0 ≤ M.influence P) ∧ Monotone M.influence ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence :=
  ⟨M.influence_nonneg, M.monotone_influence, M.isSubmodular_influence⟩

end SocialNetworkTheorems

/-! ## Section 2.5: Combined Influence and Interaction Effect -/

section OrthantWiseTheorems

variable {BS V : Type*} [DecidableEq BS] [DecidableEq V]

/-- **Proposition `Prop:OrthantWiseBisubmodular` (stronger `0`-approximate bisubmodular form)**
(`main.tex:253-261`): if `I : Finset BS → ℝ` and `IG : Finset V → ℝ` are submodular, then
`H(S, P) = I(S) + IG(P)` is `0`-approximately bisubmodular. -/
theorem prop_sum_isApproxBisubmodular_zero {I : Finset BS → ℝ} {IG : Finset V → ℝ}
    (hI : Cslib.Algorithms.Lean.Submodular.IsSubmodular I)
    (hIG : Cslib.Algorithms.Lean.Submodular.IsSubmodular IG) :
    IsApproxBisubmodular (fun S P ↦ I S + IG P) 0 := by
  have hI' := (isSubmodular_iff_isDiminishingReturns I).mp hI
  have hIG' := (isSubmodular_iff_isDiminishingReturns IG).mp hIG
  refine isApproxBisubmodular_mk le_rfl (fun S₁ S₂ P₁ P₂ b hS _ hb ↦ ?_)
    (fun S₁ S₂ P₁ P₂ v _ hP hv ↦ ?_)
  · have h := hI' b hS hb
    linarith
  · have h := hIG' v hP hv
    linarith

/-- **Proposition `Prop:OrthantWiseBisubmodular`** (`main.tex:253-261`):
if `I` and `IG` are submodular, then `H(S, P) = I(S) + IG(P)` is orthant-wise bisubmodular. -/
theorem prop_orthantWiseBisubmodular {I : Finset BS → ℝ} {IG : Finset V → ℝ}
    (hI : Cslib.Algorithms.Lean.Submodular.IsSubmodular I)
    (hIG : Cslib.Algorithms.Lean.Submodular.IsSubmodular IG) :
    IsOrthantWiseBisubmodular (fun S P ↦ I S + IG P) :=
  (prop_sum_isApproxBisubmodular_zero hI hIG).isOrthantWise

end OrthantWiseTheorems

section CombinedInfluenceTheorems

variable {U BS V : Type*} [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]

/-- `userSeedSum u P` is non-negative. -/
theorem CombinedInfluenceModel.userSeedSum_nonneg (M : CombinedInfluenceModel U BS V)
    (u : U) (P : Finset V) : 0 ≤ M.userSeedSum u P := by
  rw [CombinedInfluenceModel.userSeedSum_eq]
  exact Finset.sum_nonneg fun v _ ↦ M.actProb_nonneg u v

/-- `userSeedSum u P` is monotone non-decreasing in `P`. -/
@[gcongr]
theorem CombinedInfluenceModel.userSeedSum_monotone (M : CombinedInfluenceModel U BS V) (u : U) :
    Monotone (M.userSeedSum u) := by
  intro P₁ P₂ hP
  rw [CombinedInfluenceModel.userSeedSum_eq, CombinedInfluenceModel.userSeedSum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hP fun v _ _ ↦ M.actProb_nonneg u v

/-- Interaction effect `Ψ(S, P)` is non-negative (`main.tex:315`). -/
theorem CombinedInfluenceModel.interaction_nonneg (M : CombinedInfluenceModel U BS V) :
    IsNonnegBiset M.interaction := by
  intro S P
  rw [CombinedInfluenceModel.interaction_eq]
  exact mul_nonneg M.rho_nonneg <|
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (M.billboard.userInfluence_nonneg u S)
      (M.userSeedSum_nonneg u P)

/-- Interaction effect `Ψ(S, P)` is monotone non-decreasing in `(S, P)` (`main.tex:315`). -/
theorem CombinedInfluenceModel.interaction_monotone (M : CombinedInfluenceModel U BS V) :
    IsMonotoneBiset M.interaction := by
  intro S₁ S₂ P₁ P₂ hS hP
  rw [CombinedInfluenceModel.interaction_eq, CombinedInfluenceModel.interaction_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) M.rho_nonneg
  exact mul_le_mul (M.billboard.userInfluence_monotone u hS) (M.userSeedSum_monotone u hP)
    (M.userSeedSum_nonneg u P₁) (M.billboard.userInfluence_nonneg u S₂)

private theorem interaction_slot_diff (M : CombinedInfluenceModel U BS V)
    (S : Finset BS) (P : Finset V) (b : BS) :
    M.interaction (insert b S) P - M.interaction S P =
      M.rho * ∑ u : U,
        (M.billboard.userInfluence u (insert b S) - M.billboard.userInfluence u S) *
          M.userSeedSum u P := by
  rw [M.interaction_eq, M.interaction_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ by ring

private theorem interaction_slot_user_shortfall (M : CombinedInfluenceModel U BS V)
    ⦃S₁ S₂ : Finset BS⦄ ⦃P₁ P₂ : Finset V⦄ (b : BS) (u : U)
    (hS : S₁ ⊆ S₂) (hb : b ∉ S₂) :
    (M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂) *
        M.userSeedSum u P₂ -
      (M.billboard.userInfluence u (insert b S₁) - M.billboard.userInfluence u S₁) *
        M.userSeedSum u P₁ ≤
      (M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂) *
        (M.userSeedSum u P₂ - M.userSeedSum u P₁) := by
  have hsub : M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂ ≤
      M.billboard.userInfluence u (insert b S₁) - M.billboard.userInfluence u S₁ :=
    (isSubmodular_iff_isDiminishingReturns _).mp (M.billboard.userInfluence_submodular u) b hS hb
  have hmul := mul_le_mul_of_nonneg_right hsub (M.userSeedSum_nonneg u P₁)
  linarith

/-- Sharp per-slot additive error bound for `Ψ` (repaired first inequality of
Proposition `Prop:ApproxPsi`, `main.tex:274-284`, summing over `u ∈ U` instead of `max_u`). -/
theorem interaction_marginal_slot_ge (M : CombinedInfluenceModel U BS V)
    ⦃S₁ S₂ : Finset BS⦄ ⦃P₁ P₂ : Finset V⦄ (b : BS)
    (hS : S₁ ⊆ S₂) (hP : P₁ ⊆ P₂) (hb : b ∉ S₂) :
    M.interaction (insert b S₁) P₁ - M.interaction S₁ P₁ ≥
      M.interaction (insert b S₂) P₂ - M.interaction S₂ P₂ -
        M.rho * ∑ u : U, M.billboard.prob u b * ∑ v : V, M.actProb u v := by
  rw [interaction_slot_diff, interaction_slot_diff]
  have hterm : ∀ u : U,
      (M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂) *
          M.userSeedSum u P₂ -
        (M.billboard.userInfluence u (insert b S₁) - M.billboard.userInfluence u S₁) *
          M.userSeedSum u P₁ ≤
      M.billboard.prob u b * ∑ v : V, M.actProb u v := by
    intro u
    have hφ₂_le : M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂ ≤
        M.billboard.prob u b := by
      rw [M.billboard.userInfluence_insert_sub u hb]
      exact mul_le_of_le_one_right (M.billboard.prob_nonneg u b)
        (prod_one_sub_prob_le_one M.billboard u S₂)
    have hθ_sub : M.userSeedSum u P₂ - M.userSeedSum u P₁ ≤ ∑ v : V, M.actProb u v := by
      have hle : M.userSeedSum u P₂ ≤ ∑ v : V, M.actProb u v := by
        rw [CombinedInfluenceModel.userSeedSum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P₂)
          fun v _ _ ↦ M.actProb_nonneg u v
      linarith [M.userSeedSum_nonneg u P₁]
    have hθ_diff_nonneg : 0 ≤ M.userSeedSum u P₂ - M.userSeedSum u P₁ :=
      sub_nonneg.mpr (M.userSeedSum_monotone u hP)
    exact (interaction_slot_user_shortfall M b u hS hb).trans
      (mul_le_mul hφ₂_le hθ_sub hθ_diff_nonneg (M.billboard.prob_nonneg u b))
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hterm u
  rw [Finset.sum_sub_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum M.rho_nonneg
  rw [mul_sub] at hmul
  linarith

/-- Sharp per-seed additive error bound for `Ψ` (repaired second inequality of
Proposition `Prop:ApproxPsi`, `main.tex:280`). -/
theorem interaction_marginal_seed_ge (M : CombinedInfluenceModel U BS V)
    (S₁ S₂ : Finset BS) ⦃P₁ P₂ : Finset V⦄ (v : V)
    (hP : P₁ ⊆ P₂) (hv : v ∉ P₂) :
    M.interaction S₁ (insert v P₁) - M.interaction S₁ P₁ ≥
      M.interaction S₂ (insert v P₂) - M.interaction S₂ P₂ -
        M.rho * ∑ u : U, M.actProb u v := by
  have hv₁ : v ∉ P₁ := fun h ↦ hv (hP h)
  rw [M.interaction_eq, M.interaction_eq, M.interaction_eq, M.interaction_eq]
  have hdiff : ∀ (S : Finset BS) (P : Finset V), v ∉ P →
      M.rho * ∑ u : U, M.billboard.userInfluence u S * M.userSeedSum u (insert v P) -
        M.rho * ∑ u : U, M.billboard.userInfluence u S * M.userSeedSum u P =
      M.rho * ∑ u : U, M.billboard.userInfluence u S * M.actProb u v := by
    intro S P hvP
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [CombinedInfluenceModel.userSeedSum_eq, CombinedInfluenceModel.userSeedSum_eq,
      Finset.sum_insert hvP]
    ring
  rw [hdiff S₁ P₁ hv₁, hdiff S₂ P₂ hv]
  have hterm : ∀ u : U,
      M.billboard.userInfluence u S₂ * M.actProb u v -
        M.billboard.userInfluence u S₁ * M.actProb u v ≤ M.actProb u v := by
    intro u
    have hle : M.billboard.userInfluence u S₂ - M.billboard.userInfluence u S₁ ≤ 1 := by
      linarith [M.billboard.userInfluence_le_one u S₂, M.billboard.userInfluence_nonneg u S₁]
    calc
      M.billboard.userInfluence u S₂ * M.actProb u v -
          M.billboard.userInfluence u S₁ * M.actProb u v
        = (M.billboard.userInfluence u S₂ - M.billboard.userInfluence u S₁) * M.actProb u v := by
          ring
      _ ≤ 1 * M.actProb u v := mul_le_mul_of_nonneg_right hle (M.actProb_nonneg u v)
      _ = M.actProb u v := one_mul _
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hterm u
  rw [Finset.sum_sub_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum M.rho_nonneg
  rw [mul_sub] at hmul
  linarith

/-- **Repaired Proposition `Prop:ApproxPsi`** (`main.tex:263-309`):
the interaction effect `Ψ(S, P)` is uniformly `ε`-approximately bisubmodular with
`ε = ρ · ∑_{u ∈ U} ∑_{v ∈ V} Pr'(u, v)`. -/
theorem interaction_isApproxBisubmodular (M : CombinedInfluenceModel U BS V) :
    IsApproxBisubmodular M.interaction (M.rho * ∑ u : U, ∑ v : V, M.actProb u v) := by
  have hε : 0 ≤ M.rho * ∑ u : U, ∑ v : V, M.actProb u v :=
    mul_nonneg M.rho_nonneg <|
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ M.actProb_nonneg u v
  refine isApproxBisubmodular_mk hε (fun S₁ S₂ P₁ P₂ b hS hP hb ↦ ?_)
    (fun S₁ S₂ P₁ P₂ v hS hP hv ↦ ?_)
  · have h1 := interaction_marginal_slot_ge M b hS hP hb
    have hbound : M.rho * ∑ u : U, M.billboard.prob u b * ∑ v : V, M.actProb u v ≤
        M.rho * ∑ u : U, ∑ v : V, M.actProb u v := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) M.rho_nonneg
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg fun v _ ↦ M.actProb_nonneg u v) (M.billboard.prob_le_one u b)
    linarith
  · have h2 := interaction_marginal_seed_ge M S₁ S₂ v hP hv
    have hbound : M.rho * ∑ u : U, M.actProb u v ≤
        M.rho * ∑ u : U, ∑ w : V, M.actProb u w := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) M.rho_nonneg
      exact Finset.single_le_sum (fun w _ ↦ M.actProb_nonneg u w) (Finset.mem_univ v)
    linarith

/-- Explicit `(α, β, k)` bound from the proof of Proposition `Prop:ApproxPsi`
(`main.tex:303-306`): if `Pr(u, b) ≤ α`, `Pr'(u, v) ≤ β` (`0 ≤ α, β`), and `|P₂| ≤ k`, then
the slot marginal shortfall is at most `ρ · |U| · α · k · β`. -/
theorem interaction_marginal_slot_ge_alpha_beta (M : CombinedInfluenceModel U BS V)
    ⦃S₁ S₂ : Finset BS⦄ ⦃P₁ P₂ : Finset V⦄ (b : BS)
    {α β : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hS : S₁ ⊆ S₂) (hP : P₁ ⊆ P₂) (hb : b ∉ S₂)
    (hα : ∀ u, M.billboard.prob u b ≤ α) (hβ : ∀ u v, M.actProb u v ≤ β)
    (hk : P₂.card ≤ k) :
    M.interaction (insert b S₁) P₁ - M.interaction S₁ P₁ ≥
      M.interaction (insert b S₂) P₂ - M.interaction S₂ P₂ -
        M.rho * (Fintype.card U : ℝ) * α * (k : ℝ) * β := by
  rw [interaction_slot_diff, interaction_slot_diff]
  have hterm : ∀ u : U,
      (M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂) *
          M.userSeedSum u P₂ -
        (M.billboard.userInfluence u (insert b S₁) - M.billboard.userInfluence u S₁) *
          M.userSeedSum u P₁ ≤ α * ((k : ℝ) * β) := by
    intro u
    have hφ₂_le :
        M.billboard.userInfluence u (insert b S₂) - M.billboard.userInfluence u S₂ ≤ α := by
      rw [M.billboard.userInfluence_insert_sub u hb]
      exact (mul_le_of_le_one_right (M.billboard.prob_nonneg u b)
        (prod_one_sub_prob_le_one M.billboard u S₂)).trans (hα u)
    have hθ_le : M.userSeedSum u P₂ - M.userSeedSum u P₁ ≤ (k : ℝ) * β := by
      have hP2_le : M.userSeedSum u P₂ ≤ (P₂.card : ℝ) * β := by
        rw [CombinedInfluenceModel.userSeedSum_eq]
        calc
          ∑ v ∈ P₂, M.actProb u v ≤ ∑ _v ∈ P₂, β := Finset.sum_le_sum fun v _ ↦ hβ u v
          _ = (P₂.card : ℝ) * β := by simp
      have hkb : (P₂.card : ℝ) * β ≤ (k : ℝ) * β :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hβ0
      linarith [M.userSeedSum_nonneg u P₁]
    have hθ_diff_nonneg : 0 ≤ M.userSeedSum u P₂ - M.userSeedSum u P₁ :=
      sub_nonneg.mpr (M.userSeedSum_monotone u hP)
    exact (interaction_slot_user_shortfall M b u hS hb).trans
      (mul_le_mul hφ₂_le hθ_le hθ_diff_nonneg hα0)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hterm u
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum M.rho_nonneg
  rw [mul_sub] at hmul
  have hrhs : M.rho * ((Fintype.card U : ℝ) * (α * ((k : ℝ) * β))) =
      M.rho * (Fintype.card U : ℝ) * α * (k : ℝ) * β := by ring
  linarith

/-- **Counterexample to the literal `max_u` additive error in Proposition `Prop:ApproxPsi`**
(`main.tex:283`): for `|U| = 2`, `ρ = 1`, `Pr(u, b) = 1`, `Pr'(u, v) = 1`, the literal formula
`ε_lit = ρ · max_{u ∈ U} (Pr(u, b) · ∑_v Pr'(u, v))` evaluates to `1`, whereas the slot
marginal shortfall is `2`. -/
theorem prop_approxPsi_literal_eps_false :
    ∃ (M : CombinedInfluenceModel (Fin 2) (Fin 1) (Fin 1))
      (S₁ S₂ : Finset (Fin 1)) (P₁ P₂ : Finset (Fin 1)) (b : Fin 1),
      0 < M.rho ∧ S₁ ⊆ S₂ ∧ P₁ ⊆ P₂ ∧ b ∉ S₂ ∧
      let epsLit : ℝ :=
        M.rho * Finset.univ.sup' Finset.univ_nonempty
          (fun u : Fin 2 ↦ M.billboard.prob u b * ∑ v : Fin 1, M.actProb u v)
      M.interaction (insert b S₁) P₁ - M.interaction S₁ P₁ <
        M.interaction (insert b S₂) P₂ - M.interaction S₂ P₂ - epsLit := by
  let M : CombinedInfluenceModel (Fin 2) (Fin 1) (Fin 1) := {
    billboard := ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩
    social := UndirectedICModel.empty (Fin 1)
    rho := 1
    rho_nonneg := zero_le_one
    rho_le_one := le_rfl
    actProb := fun _ _ ↦ 1
    actProb_nonneg := fun _ _ ↦ zero_le_one
    actProb_le_one := fun _ _ ↦ le_rfl
  }
  refine ⟨M, ∅, ∅, ∅, {0}, 0, zero_lt_one, Finset.Subset.rfl, Finset.empty_subset _,
    Finset.notMem_empty 0, ?_⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin 2 ↦ M.billboard.prob u 0 * ∑ v : Fin 1, M.actProb u v) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun u _ ↦ ?_
      simp [M]
    · exact le_trans (by simp [M]) (Finset.le_sup'
        (f := fun u : Fin 2 ↦ M.billboard.prob u 0 * ∑ v : Fin 1, M.actProb u v)
        (Finset.mem_univ (0 : Fin 2)))
  dsimp only
  rw [hsup]
  have h01 : M.interaction ∅ ∅ = 0 := M.interaction_empty_left ∅
  have h10 : M.interaction {0} ∅ = 0 := M.interaction_empty_right {0}
  have h02 : M.interaction ∅ {0} = 0 := M.interaction_empty_left {0}
  have h12 : M.interaction {0} {0} = 2 := by
    rw [M.interaction_eq]
    simp only [M, BillboardModel.userInfluence_eq, CombinedInfluenceModel.userSeedSum_eq,
      Finset.prod_singleton, Finset.sum_singleton, sub_self, sub_zero, one_mul, Fin.sum_univ_two]
    norm_num
  have hins : insert (0 : Fin 1) (∅ : Finset (Fin 1)) = {0} := rfl
  rw [hins, h01, h10, h02, h12]
  norm_num

/-- **Counterexample to the `P`-coordinate inequality under the literal `b`-dependent `ε` in
Proposition `Prop:ApproxPsi`** (`main.tex:280-284`): when `Pr(u, b) = 0` for the chosen `b`
while another slot `b' ∈ S₂ \ S₁` has `Pr(u, b') = 1`, the literal `ε_lit` equals `0` yet the
seed-coordinate shortfall is `1`. -/
theorem prop_approxPsi_literal_eps_seed_false :
    ∃ (M : CombinedInfluenceModel (Fin 1) (Fin 2) (Fin 1))
      (S₁ S₂ : Finset (Fin 2)) (P₁ P₂ : Finset (Fin 1)) (b : Fin 2) (v : Fin 1),
      0 < M.rho ∧ S₁ ⊆ S₂ ∧ P₁ ⊆ P₂ ∧ b ∉ S₂ ∧ v ∉ P₂ ∧
      let epsLit : ℝ :=
        M.rho * Finset.univ.sup' Finset.univ_nonempty
          (fun u : Fin 1 ↦ M.billboard.prob u b * ∑ w : Fin 1, M.actProb u w)
      M.interaction S₁ (insert v P₁) - M.interaction S₁ P₁ <
        M.interaction S₂ (insert v P₂) - M.interaction S₂ P₂ - epsLit := by
  let M : CombinedInfluenceModel (Fin 1) (Fin 2) (Fin 1) := {
    billboard := {
      prob := fun _ j ↦ if j = 0 then 0 else 1
      prob_nonneg := fun _ j ↦ by split_ifs <;> norm_num
      prob_le_one := fun _ j ↦ by split_ifs <;> norm_num
    }
    social := UndirectedICModel.empty (Fin 1)
    rho := 1
    rho_nonneg := zero_le_one
    rho_le_one := le_rfl
    actProb := fun _ _ ↦ 1
    actProb_nonneg := fun _ _ ↦ zero_le_one
    actProb_le_one := fun _ _ ↦ le_rfl
  }
  refine ⟨M, ∅, {1}, ∅, ∅, 0, 0, zero_lt_one, Finset.empty_subset _, Finset.Subset.rfl,
    by decide, Finset.notMem_empty 0, ?_⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin 1 ↦ M.billboard.prob u 0 * ∑ w : Fin 1, M.actProb u w) = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun u _ ↦ ?_
      simp [M]
    · exact le_trans (by simp [M]) (Finset.le_sup'
        (f := fun u : Fin 1 ↦ M.billboard.prob u 0 * ∑ w : Fin 1, M.actProb u w)
        (Finset.mem_univ (0 : Fin 1)))
  dsimp only
  rw [hsup]
  have h00 : M.interaction ∅ ∅ = 0 := M.interaction_empty_left ∅
  have h01 : M.interaction ∅ {0} = 0 := M.interaction_empty_left {0}
  have h10 : M.interaction {1} ∅ = 0 := M.interaction_empty_right {1}
  have h11 : M.interaction {1} {0} = 1 := by
    rw [M.interaction_eq]
    simp only [M, BillboardModel.userInfluence_eq, CombinedInfluenceModel.userSeedSum_eq,
      Finset.prod_singleton, Finset.sum_singleton, Fin.sum_univ_one]
    norm_num
  have hins : insert (0 : Fin 1) (∅ : Finset (Fin 1)) = {0} := rfl
  rw [hins, h00, h01, h10, h11]
  norm_num

/-- **Theorem `Th:Non-bisubmodular_Proof`** (`main.tex:311-316`):
the combined influence function `Φ(S, P) = I(S) + I^G(P) + Ψ(S, P)` is non-negative,
monotone, and `ε`-approximately bisubmodular with `ε = ρ · ∑_{u ∈ U} ∑_{v ∈ V} Pr'(u, v)`. -/
theorem theorem_combined_influence_properties (M : CombinedInfluenceModel U BS V) :
    IsNonnegBiset M.influence ∧ IsMonotoneBiset M.influence ∧
      IsApproxBisubmodular M.influence (M.rho * ∑ u : U, ∑ v : V, M.actProb u v) := by
  refine ⟨fun S P ↦ ?_, fun S₁ S₂ P₁ P₂ hS hP ↦ ?_, ?_⟩
  · rw [M.influence_eq]
    exact add_nonneg (add_nonneg (M.billboard.influence_nonneg S) (M.social.influence_nonneg P))
      (M.interaction_nonneg S P)
  · rw [M.influence_eq, M.influence_eq]
    exact add_le_add (add_le_add (M.billboard.influence_monotone hS)
      (M.social.monotone_influence hP)) (M.interaction_monotone hS hP)
  · have hH := prop_sum_isApproxBisubmodular_zero M.billboard.influence_submodular
      M.social.isSubmodular_influence
    have hsum := hH.add (interaction_isApproxBisubmodular M)
    have hfun : (fun S P ↦ (M.billboard.influence S + M.social.influence P) + M.interaction S P) =
        M.influence := funext fun S ↦ funext fun P ↦ (M.influence_eq S P).symm
    rw [hfun, zero_add] at hsum
    exact hsum

end CombinedInfluenceTheorems

/-! ## Section 2.6: Regret Model Properties and Refutation of Proposition `Prop:3` -/

section RegretBasicTheorems

variable {BS V : Type*}

/-- **Proposition `Prop:3` (Part 1 — valid)** (`main.tex:334-338`):
for any non-negative influence function `Φ`, valid regret parameters `p`, and advertiser `a`,
the regret `R(S, P)` is non-negative. -/
theorem advertiserRegret_nonneg (Φ : Finset BS → Finset V → ℝ)
    (p : RegretParams) (a : Advertiser) (S : Finset BS) (P : Finset V) :
    0 ≤ advertiserRegret Φ p a S P := by
  rw [advertiserRegret_eq]
  have hfrac : min (Φ S P) a.demand / a.demand ≤ 1 :=
    (div_le_one a.demand_pos).mpr (min_le_right _ _)
  have hgamma : p.gamma * (min (Φ S P) a.demand / a.demand) ≤ 1 := by
    by_cases hnonneg : 0 ≤ min (Φ S P) a.demand / a.demand
    · calc
        p.gamma * (min (Φ S P) a.demand / a.demand) ≤ 1 * 1 :=
          mul_le_mul p.gamma_le_one hfrac hnonneg zero_le_one
        _ = 1 := one_mul 1
    · push Not at hnonneg
      have hle0 : p.gamma * (min (Φ S P) a.demand / a.demand) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos p.gamma_nonneg hnonneg.le
      linarith
  have hterm1 : 0 ≤ a.payment * (1 - p.gamma * (min (Φ S P) a.demand / a.demand)) :=
    mul_nonneg a.payment_nonneg (sub_nonneg.mpr hgamma)
  have hlog : 0 ≤ Real.log (1 + (S.card : ℝ) + (P.card : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) S.card, Nat.cast_nonneg (α := ℝ) P.card])
  exact add_nonneg hterm1 (mul_nonneg p.delta_nonneg hlog)

/-- **Proposition `Prop:3` (Part 2 — valid at `δ = 0`, matching proof line `main.tex:340`)**:
when `Φ` is monotone non-decreasing and `δ = 0`, `R(S, P)` is monotonically non-increasing. -/
theorem advertiserRegret_antitone_of_delta_zero {Φ : Finset BS → Finset V → ℝ}
    (hΦ : IsMonotoneBiset Φ) (p : RegretParams) (hδ : p.delta = 0) (a : Advertiser) :
    IsAntitoneBiset (advertiserRegret Φ p a) := by
  intro S₁ S₂ P₁ P₂ hS hP
  rw [advertiserRegret_eq, advertiserRegret_eq, hδ, zero_mul, zero_mul, add_zero, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ a.payment_nonneg
  have hmin : min (Φ S₁ P₁) a.demand ≤ min (Φ S₂ P₂) a.demand :=
    min_le_min (hΦ hS hP) le_rfl
  have hdiv : min (Φ S₁ P₁) a.demand / a.demand ≤ min (Φ S₂ P₂) a.demand / a.demand :=
    div_le_div_of_nonneg_right hmin a.demand_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv p.gamma_nonneg
  linarith

end RegretBasicTheorems

section RegretTheorems

variable {BS V : Type*} [DecidableEq BS] [DecidableEq V]

/-- **Counterexample to Proposition `Prop:3` (Part 2) whenever `δ > 0`** (`main.tex:335`,
cf. `main.tex:340`): for every `δ ∈ (0, 1]`, there exists a valid `CombinedInfluenceModel`,
`p : RegretParams` with `p.delta = δ`, and `a : Advertiser` whose regret strictly increases
when adding a billboard slot. -/
theorem advertiserRegret_not_antitone_of_delta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2)) (p : RegretParams) (a : Advertiser),
      p.delta = δ ∧ ¬ IsAntitoneBiset (advertiserRegret M.influence p a) := by
  let M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2) := {
    billboard := ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one⟩
    social := UndirectedICModel.empty (Fin 2)
    rho := 0
    rho_nonneg := le_rfl
    rho_le_one := zero_le_one
    actProb := fun _ _ ↦ 0
    actProb_nonneg := fun _ _ ↦ le_rfl
    actProb_le_one := fun _ _ ↦ zero_le_one
  }
  let p : RegretParams := ⟨1, zero_le_one, le_rfl, δ, hδ0.le, hδ1⟩
  let a : Advertiser := ⟨1, zero_lt_one, 1, zero_le_one⟩
  refine ⟨M, p, a, rfl, fun hanti ↦ ?_⟩
  have hle := hanti (S₁ := ∅) (S₂ := {0}) (P₁ := ∅) (P₂ := ∅)
    (Finset.empty_subset _) Finset.Subset.rfl
  have hΦ0 : M.influence ∅ ∅ = 0 := M.influence_empty
  have hΦ1 : M.influence {0} ∅ = 0 := by
    rw [M.influence_eq, M.billboard.influence_eq_sum, M.social.influence_empty,
      M.interaction_empty_right]
    simp only [M, BillboardModel.userInfluence_eq, Finset.prod_singleton, sub_zero, sub_self,
      Finset.sum_const_zero, add_zero]
  rw [advertiserRegret_eq, advertiserRegret_eq, hΦ0, hΦ1] at hle
  simp only [p, a, Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one,
    add_zero, Real.log_one, mul_zero] at hle
  rw [min_eq_left zero_le_one] at hle
  norm_num at hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < δ * Real.log 2 := mul_pos hδ0 hlog2
  linarith

/-- Sound step from `main.tex:342`: the logarithmic cardinality penalty
`f₂(S, P) = log(1 + |S| + |P|)` is exact (`0`-approximately) bisubmodular. -/
theorem log_card_isApproxBisubmodular_zero :
    IsApproxBisubmodular (fun (S : Finset BS) (P : Finset V) ↦
      Real.log (1 + (S.card : ℝ) + (P.card : ℝ))) 0 := by
  have hstep : ∀ (a b : ℝ), 0 < a → a ≤ b →
      Real.log (a + 1) - Real.log a ≥ Real.log (b + 1) - Real.log b := by
    intro a b ha hab
    have ha1 : 0 < a + 1 := by linarith
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hb1 : 0 < b + 1 := by linarith
    rw [← Real.log_div ha1.ne' ha.ne', ← Real.log_div hb1.ne' hb.ne']
    apply Real.log_le_log (div_pos hb1 hb)
    rw [div_le_div_iff₀ hb ha]
    nlinarith
  refine isApproxBisubmodular_mk le_rfl (fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_)
    (fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_)
  · have hx₁ : x ∉ X₁ := fun h ↦ hx (h₁ h)
    have hcard : (1 + (X₁.card : ℝ) + (X₂.card : ℝ)) ≤ (1 + (X₁'.card : ℝ) + (X₂'.card : ℝ)) := by
      gcongr
    have hpos : 0 < 1 + (X₁.card : ℝ) + (X₂.card : ℝ) := by positivity
    have h := hstep _ _ hpos hcard
    rw [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hx]
    push_cast
    have heq1 : 1 + ((X₁.card : ℝ) + 1) + (X₂.card : ℝ) =
        (1 + (X₁.card : ℝ) + (X₂.card : ℝ)) + 1 := by ring
    have heq2 : 1 + ((X₁'.card : ℝ) + 1) + (X₂'.card : ℝ) =
        (1 + (X₁'.card : ℝ) + (X₂'.card : ℝ)) + 1 := by ring
    rw [heq1, heq2]
    linarith
  · have hy₁ : y ∉ X₂ := fun h ↦ hy (h₂ h)
    have hcard : (1 + (X₁.card : ℝ) + (X₂.card : ℝ)) ≤ (1 + (X₁'.card : ℝ) + (X₂'.card : ℝ)) := by
      gcongr
    have hpos : 0 < 1 + (X₁.card : ℝ) + (X₂.card : ℝ) := by positivity
    have h := hstep _ _ hpos hcard
    rw [Finset.card_insert_of_notMem hy₁, Finset.card_insert_of_notMem hy]
    push_cast
    have heq1 : 1 + (X₁.card : ℝ) + ((X₂.card : ℝ) + 1) =
        (1 + (X₁.card : ℝ) + (X₂.card : ℝ)) + 1 := by ring
    have heq2 : 1 + (X₁'.card : ℝ) + ((X₂'.card : ℝ) + 1) =
        (1 + (X₁'.card : ℝ) + (X₂'.card : ℝ)) + 1 := by ring
    rw [heq1, heq2]
    linarith

/-- Truncation `min(Φ(S, P), σ)` preserves `ε`-approximate bisubmodularity for any monotone
`ε`-approximately bisubmodular `Φ` (verifying the first step of `main.tex:342`). -/
theorem min_const_isApproxBisubmodular {Φ : Finset BS → Finset V → ℝ} {ε : ℝ}
    (hmono : IsMonotoneBiset Φ) (hΦ : IsApproxBisubmodular Φ ε) (σ : ℝ) :
    IsApproxBisubmodular (fun S P ↦ min (Φ S P) σ) ε := by
  have htrunc : ∀ (a₁ a₂ b₁ b₂ : ℝ),
      a₁ ≤ a₂ → a₁ ≤ b₁ → b₁ ≤ b₂ → a₂ - a₁ ≥ b₂ - b₁ - ε →
      min a₂ σ - min a₁ σ ≥ min b₂ σ - min b₁ σ - ε := by
    intro a₁ a₂ b₁ b₂ ha hab hb hdim
    have hε : 0 ≤ ε := hΦ.nonneg
    rcases le_or_gt a₂ σ with h₂ | h₂
    · have h₁ : a₁ ≤ σ := ha.trans h₂
      rw [min_eq_left h₂, min_eq_left h₁]
      have hlip : min b₂ σ - min b₁ σ ≤ b₂ - b₁ := by
        rcases le_or_gt b₂ σ with hb₂ | hb₂
        · rw [min_eq_left hb₂, min_eq_left (hb.trans hb₂)]
        · rw [min_eq_right hb₂.le]
          rcases le_or_gt b₁ σ with hb₁ | hb₁
          · rw [min_eq_left hb₁]; linarith
          · rw [min_eq_right hb₁.le]; linarith
      linarith
    · rw [min_eq_right h₂.le]
      rcases le_or_gt a₁ σ with h₁ | h₁
      · rw [min_eq_left h₁]
        have hb1 : min b₁ σ ≥ a₁ := le_min hab h₁
        have hb2 : min b₂ σ ≤ σ := min_le_right _ _
        linarith
      · rw [min_eq_right h₁.le, min_eq_right (h₁.le.trans hab),
          min_eq_right (h₁.le.trans (hab.trans hb))]
        linarith
  refine isApproxBisubmodular_mk hΦ.nonneg (fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_)
    (fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_)
  · exact htrunc _ _ _ _ (hmono (Finset.subset_insert x X₁) Finset.Subset.rfl)
      (hmono h₁ h₂) (hmono (Finset.subset_insert x X₁') Finset.Subset.rfl)
      (hΦ.marginal_left x h₁ h₂ hx)
  · exact htrunc _ _ _ _ (hmono Finset.Subset.rfl (Finset.subset_insert y X₂))
      (hmono h₁ h₂) (hmono Finset.Subset.rfl (Finset.subset_insert y X₂'))
      (hΦ.marginal_right y h₁ h₂ hy)

/-- **Positive diagnosis of Proposition `Prop:3`**: when `δ = 0`, the *negated* regret
`-R(S, P)` (not `R(S, P)`) is `(K · γ · ε / σ)`-approximately bisubmodular; equivalently,
`R(S, P)` is approximately *bisupermodular*. Negation in `main.tex:342` reverses the
submodularity inequality. -/
theorem neg_advertiserRegret_isApproxBisubmodular_of_delta_zero
    {Φ : Finset BS → Finset V → ℝ} {ε : ℝ}
    (hmono : IsMonotoneBiset Φ) (hΦ : IsApproxBisubmodular Φ ε)
    (p : RegretParams) (hδ : p.delta = 0) (a : Advertiser) :
    IsApproxBisubmodular (fun S P ↦ -advertiserRegret Φ p a S P)
      (a.payment * p.gamma * ε / a.demand) := by
  have hmin := min_const_isApproxBisubmodular hmono hΦ a.demand
  have hc_nonneg : 0 ≤ a.payment * p.gamma / a.demand :=
    div_nonneg (mul_nonneg a.payment_nonneg p.gamma_nonneg) a.demand_pos.le
  have hε' : 0 ≤ a.payment * p.gamma * ε / a.demand :=
    div_nonneg (mul_nonneg (mul_nonneg a.payment_nonneg p.gamma_nonneg) hΦ.nonneg)
      a.demand_pos.le
  have hrew : ∀ S P, -advertiserRegret Φ p a S P =
      -a.payment + (a.payment * p.gamma / a.demand) * min (Φ S P) a.demand := by
    intro S P
    rw [advertiserRegret_eq, hδ, zero_mul, add_zero]
    ring
  refine isApproxBisubmodular_mk hε' (fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_)
    (fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_)
  · simp only [hrew]
    have h := hmin.marginal_left x h₁ h₂ hx
    have hmul := mul_le_mul_of_nonneg_left h hc_nonneg
    have heq : a.payment * p.gamma / a.demand * ε = a.payment * p.gamma * ε / a.demand := by ring
    linarith
  · simp only [hrew]
    have h := hmin.marginal_right y h₁ h₂ hy
    have hmul := mul_le_mul_of_nonneg_left h hc_nonneg
    have heq : a.payment * p.gamma / a.demand * ε = a.payment * p.gamma * ε / a.demand := by ring
    linarith

/-- **Refutation of Proposition `Prop:3` (Part 1: unbounded submodularity violation at `ε = 0`)**
(`main.tex:334-336`): even with `ρ = 0` (so `Φ` is *exactly* `0`-approximately bisubmodular)
and `δ = 0` (so `R` is monotonically non-increasing), for every threshold `B : ℝ` there exists
a valid `CombinedInfluenceModel`, `RegretParams` (`δ = 0`), and `Advertiser` whose regret
function fails `B`-approximate bisubmodularity. -/
theorem prop3_refuted_unbounded_violation_at_eps_zero (B : ℝ) :
    ∃ (M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2)) (p : RegretParams) (a : Advertiser),
      p.delta = 0 ∧
      IsApproxBisubmodular M.influence 0 ∧
      ¬ IsApproxBisubmodular (advertiserRegret M.influence p a) B := by
  let K : ℝ := max B 0 + 1
  have hK : 0 ≤ K := by positivity
  let M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2) := {
    billboard := {
      prob := fun u _ ↦ if u = 0 then 1 else 0
      prob_nonneg := fun u _ ↦ by split_ifs <;> norm_num
      prob_le_one := fun u _ ↦ by split_ifs <;> norm_num
    }
    social := UndirectedICModel.empty (Fin 2)
    rho := 0
    rho_nonneg := le_rfl
    rho_le_one := zero_le_one
    actProb := fun _ _ ↦ 0
    actProb_nonneg := fun _ _ ↦ le_rfl
    actProb_le_one := fun _ _ ↦ zero_le_one
  }
  let p : RegretParams := ⟨1, zero_le_one, le_rfl, 0, le_rfl, zero_le_one⟩
  let a : Advertiser := ⟨1, zero_lt_one, K, hK⟩
  have hΦ0 : IsApproxBisubmodular M.influence 0 := by
    have h := (theorem_combined_influence_properties M).2.2
    simpa [M] using h
  refine ⟨M, p, a, rfl, hΦ0, fun hR ↦ ?_⟩
  have hineq := hR.marginal_left (X₁ := ∅) (X₁' := {0}) (X₂ := ∅) (X₂' := ∅) (1 : Fin 2)
    (Finset.empty_subset _) Finset.Subset.rfl (by decide)
  have hI_empty : M.influence ∅ ∅ = 0 := M.influence_empty
  have hI_0 : M.influence {0} ∅ = 1 := by
    rw [M.influence_eq, M.billboard.influence_eq_sum, M.social.influence_empty,
      M.interaction_empty_right]
    simp only [M, BillboardModel.userInfluence_eq, Finset.prod_singleton, Fin.sum_univ_two,
      add_zero]
    norm_num
  have hI_1 : M.influence {1} ∅ = 1 := by
    rw [M.influence_eq, M.billboard.influence_eq_sum, M.social.influence_empty,
      M.interaction_empty_right]
    simp only [M, BillboardModel.userInfluence_eq, Finset.prod_singleton, Fin.sum_univ_two,
      add_zero]
    norm_num
  have hI_01 : M.influence (insert 1 {0}) ∅ = 1 := by
    have hne : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    rw [M.influence_eq, M.billboard.influence_eq_sum, M.social.influence_empty,
      M.interaction_empty_right]
    simp only [M, BillboardModel.userInfluence_eq, Finset.prod_insert hne, Finset.prod_singleton,
      Fin.sum_univ_two, add_zero]
    norm_num
  have hinsert_empty : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = {1} := rfl
  rw [hinsert_empty] at hineq
  rw [advertiserRegret_eq, advertiserRegret_eq, advertiserRegret_eq, advertiserRegret_eq,
    hI_empty, hI_0, hI_1, hI_01] at hineq
  simp only [p, a, zero_mul, add_zero, one_mul, div_one, min_self] at hineq
  have hmin01 : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  rw [hmin01] at hineq
  have hBK : B < K := lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)
  linarith

/-- **Refutation of Proposition `Prop:3` (Part 2: no `ε' = O(ε)` bound)** (`main.tex:334-336`):
there exists no constant `C : ℝ` such that whenever `Φ` is `ε`-approximately bisubmodular
(even restricted to `δ = 0`), the regret function `R` is `(C · ε)`-approximately
bisubmodular. -/
theorem prop3_refuted_no_linear_bound :
    ¬ ∃ C : ℝ, ∀ (M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2))
        (p : RegretParams) (a : Advertiser) (ε : ℝ),
        p.delta = 0 → IsApproxBisubmodular M.influence ε →
        IsApproxBisubmodular (advertiserRegret M.influence p a) (C * ε) := by
  rintro ⟨C, hC⟩
  obtain ⟨M, p, a, hδ, hΦ0, hnotR⟩ := prop3_refuted_unbounded_violation_at_eps_zero 0
  have h := hC M p a 0 hδ hΦ0
  rw [mul_zero] at h
  exact hnotR h

/-- Unconditional non-degenerate joint-hypothesis witness for `CombinedInfluenceModel`,
`RegretParams`, and `Advertiser` on `Fin 2`: nontrivial undirected graph with edge `0 ~ 1`
of weight `1/2`, positive billboard exposure probabilities, positive interaction `ρ = 1/2`,
positive activation probabilities, and positive demand/payment. -/
theorem combined_model_nonvacuous :
    ∃ (M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2)) (p : RegretParams) (a : Advertiser),
      M.social.graph.Adj 0 1 ∧ 0 < M.rho ∧ 0 < M.influence {0} {0} ∧
      0 < p.gamma ∧ 0 < a.payment := by
  let G : SimpleGraph (Fin 2) := ⊤
  let soc : UndirectedICModel (Fin 2) := {
    graph := G
    decAdj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
    weight := fun u v ↦ if u ≠ v then (1 / 2 : ℝ) else 0
    weight_symm := fun u v ↦ by
      by_cases h : u = v
      · simp [h]
      · simp [h, Ne.symm h]
    weight_pos_of_adj := fun u v huv ↦ by
      have h : u ≠ v := huv
      simp [h]
    weight_le_one := fun u v ↦ by split_ifs <;> norm_num
    weight_eq_zero_of_not_adj := fun u v h ↦ by
      have heq : u = v := not_ne_iff.mp h
      simp [heq]
  }
  let bb : BillboardModel (Fin 2) (Fin 2) := {
    prob := fun _ _ ↦ 1 / 2
    prob_nonneg := fun _ _ ↦ by norm_num
    prob_le_one := fun _ _ ↦ by norm_num
  }
  let M : CombinedInfluenceModel (Fin 2) (Fin 2) (Fin 2) := {
    billboard := bb
    social := soc
    rho := 1 / 2
    rho_nonneg := by norm_num
    rho_le_one := by norm_num
    actProb := fun _ _ ↦ 1 / 2
    actProb_nonneg := fun _ _ ↦ by norm_num
    actProb_le_one := fun _ _ ↦ by norm_num
  }
  let p : RegretParams := ⟨1 / 2, by norm_num, by norm_num, 0, le_rfl, zero_le_one⟩
  let a : Advertiser := ⟨2, by norm_num, 5, by norm_num⟩
  refine ⟨M, p, a, by decide, by norm_num [M], ?_, by norm_num [p], by norm_num [a]⟩
  rw [M.influence_eq]
  have hbb : M.billboard.influence {0} = 1 := by
    rw [M.billboard.influence_eq_sum]
    simp only [M, bb, BillboardModel.userInfluence_eq, Finset.prod_singleton, Fin.sum_univ_two]
    norm_num
  have hsoc : 0 ≤ M.social.influence {0} := M.social.influence_nonneg {0}
  have hinter : 0 ≤ M.interaction {0} {0} := M.interaction_nonneg {0} {0}
  linarith

end RegretTheorems

end Papers.arxiv_2510_09084
