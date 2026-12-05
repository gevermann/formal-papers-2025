module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01969.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Perpetual Voting: Lower Bounds, Failure of Simple Rules, and Boundary Witnesses

Formalizes the lower bounds and voting-rule impossibility results from
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`):

## Main definitions

* `Papers.arxiv_2501_01969.approvalCount`: number of agents approving an option.
* `Papers.arxiv_2501_01969.IsApprovalVote`: simple majority approval voting rule (`main.tex:331`).
* `Papers.arxiv_2501_01969.IsPerpetualEquality`: majority vote over maximally dissatisfied
  agents (`main.tex:331`).
* `Papers.arxiv_2501_01969.IsCompassionate`: strategies that satisfy a unique maximally
  dissatisfied agent approving at least one option (`main.tex:331`).

## Main results

* `Papers.arxiv_2501_01969.observation_lower_bound`: no strategy guarantees dissatisfaction
  strictly below `C / k` when `N ≥ k` and `T ≥ C` (`main.tex:279-282`).
* `Papers.arxiv_2501_01969.prop_lower`: **Proposition 1** (`main.tex:296-310`,
  ), matching `T ^ ((k - 1) / k) / k` lower bound at `C = 1`.
* `Papers.arxiv_2501_01969.isCompassionate_of_isPerpetualEquality`: Perpetual Equality is
  compassionate (`main.tex:331`).
* `Papers.arxiv_2501_01969.thm_lower_approval`,
  `Papers.arxiv_2501_01969.thm_lower_compassionate`,
  `Papers.arxiv_2501_01969.thm_lower`: **Theorem 3** (`main.tex:334-339`, Section 5,
  ).
* `Papers.arxiv_2501_01969.thm_kolmogorov_small_counterexample` and
  `Papers.arxiv_2501_01969.thm_combi_one_agent_counterexample`: sharp boundary witnesses
  justifying the domain conditions `1 < Real.log N * Real.log C` in Theorem 1 and `2 ≤ N` in
  Theorem 2.
-/

public section

namespace Papers.arxiv_2501_01969

/-! ### Opening Observation (`main.tex:279-282`) -/

/-- The `C`-conflict profile sequence where, for the first `C` rounds, agent `j < k` disapproves
only option `j` and all other approvals hold, and after round `C` all agents approve everything. -/
private def obsProfiles (k N T C : ℕ) : Fin T → Profile k N := fun r i ↦
  if r.val < C then
    if hi : i.val < k then Finset.univ.erase ⟨i.val, hi⟩ else Finset.univ
  else Finset.univ

/-- **Opening observation** (`main.tex:279-282`):
Whenever `k ≥ 1`, `N ≥ k`, and `T ≥ C`, no strategy of the Decision Maker in `C`-conflict
perpetual voting guarantees dissatisfaction strictly less than `C / k`. -/
theorem observation_lower_bound {k N T C : ℕ} (hk : 0 < k) (hNk : k ≤ N) (hTC : C ≤ T) :
    ¬ ∃ σ : DMStrategy k N, GuaranteesStrictDissatisfaction σ T C ((C : ℝ) / k) := by
  rintro ⟨σ, hσ⟩
  rw [guaranteesStrictDissatisfaction_iff] at hσ
  let S := obsProfiles k N T C
  have hconf : conflictNumber S ≤ C := by
    rw [conflictNumber_le_iff]
    intro A _
    rw [conflictCount_eq_card]
    have hsub :
        (Finset.univ.filter fun r : Fin T ↦ InConflict (S r) A) ⊆
          Finset.univ.filter fun r : Fin T ↦ r.val < C := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hall : S r = allApprove k N := by
        funext i
        rw [allApprove_apply]
        simp [S, obsProfiles, hge]
      rw [hall] at hr
      exact not_inConflict_allApprove hk A hr.2
    have hcard : (Finset.univ.filter fun r : Fin T ↦ r.val < C).card ≤ C := by
      have himg :
          ((Finset.univ.filter fun r : Fin T ↦ r.val < C).image Fin.val) ⊆ Finset.range C := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      calc
        (Finset.univ.filter fun r : Fin T ↦ r.val < C).card
            = ((Finset.univ.filter fun r : Fin T ↦ r.val < C).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range C).card := Finset.card_le_card himg
        _ = C := Finset.card_range C
    exact (Finset.card_le_card hsub).trans hcard
  let play := playOfProfiles σ S
  have hsum :
      ∑ j : Fin k, dissatisfaction play ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ = C := by
    have hdis : ∀ j : Fin k,
        dissatisfaction play ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ =
          (Finset.univ.filter fun r : Fin T ↦ r.val < C ∧ play.choices r = j).card := by
      intro j
      rw [dissatisfaction_eq_card]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, play, playOfProfiles_profiles,
        S, obsProfiles]
      by_cases hrc : r.val < C
      · simp [hrc, j.isLt]
      · simp [hrc]
    simp_rw [hdis]
    rw [← Finset.card_biUnion]
    · have hunion :
          (Finset.univ.biUnion fun j : Fin k ↦
            Finset.univ.filter fun r : Fin T ↦ r.val < C ∧ play.choices r = j) =
            Finset.univ.filter fun r : Fin T ↦ r.val < C := by
        ext r
        simp
      rw [hunion]
      have hbij :
          (Finset.univ.filter fun r : Fin T ↦ r.val < C).image Fin.val = Finset.range C := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨r, hr, hrm⟩ ↦ hrm ▸ hr, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hTC⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_filter] at hr₁ hr₂
      exact hne (hr₁.2.2.symm.trans hr₂.2.2)
  have hlt :
      ∑ j : Fin k, (dissatisfaction play ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ : ℝ) <
        ∑ _ : Fin k, ((C : ℝ) / k) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) ?_
    intro j _
    exact hσ S hconf ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩
  have hsumR :
      (∑ j : Fin k, (dissatisfaction play ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ : ℝ)) = C := by
    exact_mod_cast hsum
  have hrhs : (∑ _ : Fin k, ((C : ℝ) / k)) = C := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    field_simp [hkR]
  linarith

/-! ### Proposition 1 (`main.tex:296-310`, ) -/

/-- Bijection between `Fin (M ^ k)` and `Fin k → Fin M`. -/
private noncomputable def roundEquiv (k M : ℕ) : Fin (M ^ k) ≃ (Fin k → Fin M) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm

/-- Bijection between `Fin (k * M)` and `Fin k × Fin M`. -/
private def agentEquiv (k M : ℕ) : Fin (k * M) ≃ Fin k × Fin M :=
  finProdFinEquiv.symm

/-- Adversary profile sequence for Proposition 1 (`main.tex:301-303`):
in round `r` (corresponding to `f : Fin k → Fin M`), agent `(j, f j)` disapproves only
option `j`, and all other agents approve all options. -/
private noncomputable def propLowerProfiles (k M : ℕ) : Fin (M ^ k) → Profile k (k * M) :=
  fun r i ↦
    let f := roundEquiv k M r
    let gm := agentEquiv k M i
    if gm.2 = f gm.1 then Finset.univ.erase gm.1 else Finset.univ

private theorem conflictNumber_propLowerProfiles_le_one {k M : ℕ} :
    conflictNumber (propLowerProfiles k M) ≤ 1 := by
  rw [conflictNumber_le_iff]
  intro A hA
  rw [conflictCount_eq_card, Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  rw [Finset.mem_filter] at hr₁ hr₂
  have hmem : ∀ r, InConflict (propLowerProfiles k M r) A →
      ∀ j : Fin k, (agentEquiv k M).symm (j, roundEquiv k M r j) ∈ A := by
    intro r hr j
    obtain ⟨i, hiA, hni⟩ := hr j
    simp only [propLowerProfiles] at hni
    split_ifs at hni with h
    · rw [Finset.mem_erase] at hni
      have hj : (agentEquiv k M i).1 = j := by
        by_contra hne
        exact hni ⟨Ne.symm hne, Finset.mem_univ j⟩
      have heq : agentEquiv k M i = (j, roundEquiv k M r j) := Prod.ext hj (hj ▸ h)
      have hi : i = (agentEquiv k M).symm (j, roundEquiv k M r j) := by
        rw [← heq, Equiv.symm_apply_apply]
      exact hi ▸ hiA
    · exact absurd (Finset.mem_univ j) hni
  have himg_eq : ∀ r, InConflict (propLowerProfiles k M r) A →
      Finset.univ.image (fun j : Fin k ↦ (agentEquiv k M).symm (j, roundEquiv k M r j)) = A := by
    intro r hr
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact hmem r hr j
    · have hinj :
          Function.Injective (fun j : Fin k ↦ (agentEquiv k M).symm (j, roundEquiv k M r j)) := by
        intro j₁ j₂ h
        have h' := (agentEquiv k M).symm.injective h
        exact (Prod.mk.inj h').1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact hA
  have hsub1 := himg_eq r₁ hr₁.2
  have hsub2 := himg_eq r₂ hr₂.2
  apply (roundEquiv k M).injective
  funext j
  have hm : (agentEquiv k M).symm (j, roundEquiv k M r₁ j) ∈
      Finset.univ.image (fun j' : Fin k ↦ (agentEquiv k M).symm (j', roundEquiv k M r₂ j')) := by
    rw [hsub2, ← hsub1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases Finset.mem_image.mp hm with ⟨j', _, hj'⟩
  have hp := (agentEquiv k M).symm.injective hj'
  have hj_eq : j' = j := (Prod.mk.inj hp).1
  subst hj_eq
  exact (Prod.mk.inj hp).2.symm

/-- Algebraic identity `(M ^ k) ^ ((k - 1) / k) / k = M ^ (k - 1) / k` from Proposition 1. -/
theorem prop_lower_bound_eq {k M : ℕ} (hk : 0 < k) (hM : 0 < M) :
    (((M ^ k : ℕ) : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ))) / (k : ℝ) =
      ((M ^ (k - 1) : ℕ) : ℝ) / (k : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  congr 1
  rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_mul hMpos.le]
  have hexp : (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) = ((k - 1 : ℕ) : ℝ) := by
    rw [mul_div_cancel₀ _ hk0, Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
  rw [hexp, Real.rpow_natCast, Nat.cast_pow]

/-- **Proposition 1** (`main.tex:296-310`, ):
For every `k ≥ 1` and `M ≥ 1`, with `N = k * M` agents and `T = M ^ k` rounds, there exists no
Decision Maker strategy in `1`-conflict perpetual voting that guarantees dissatisfaction strictly
less than `M ^ (k - 1) / k` (equivalently `T ^ ((k - 1) / k) / k`). -/
theorem prop_lower {k M : ℕ} (hk : 0 < k) (hM : 0 < M) :
    ¬ ∃ σ : DMStrategy k (k * M),
      GuaranteesStrictDissatisfaction σ (M ^ k) 1 (((M ^ (k - 1) : ℕ) : ℝ) / (k : ℝ)) := by
  rintro ⟨σ, hσ⟩
  rw [guaranteesStrictDissatisfaction_iff] at hσ
  let S := propLowerProfiles k M
  let play := playOfProfiles σ S
  have hconf : conflictNumber S ≤ 1 := conflictNumber_propLowerProfiles_le_one
  have hsum : ∑ i : Fin (k * M), dissatisfaction play i = M ^ k := by
    simp_rw [dissatisfaction_eq_card, play, playOfProfiles_profiles]
    calc
      ∑ i : Fin (k * M),
          (Finset.univ.filter fun r : Fin (M ^ k) ↦ (playOfProfiles σ S).choices r ∉ S r i).card
          = ∑ i : Fin (k * M),
              ∑ r : Fin (M ^ k), if (playOfProfiles σ S).choices r ∉ S r i then 1 else 0 := by
            simp [Finset.card_filter]
      _ = ∑ r : Fin (M ^ k),
              ∑ i : Fin (k * M), if (playOfProfiles σ S).choices r ∉ S r i then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ r : Fin (M ^ k), 1 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have huniq :
                ∀ i : Fin (k * M),
                  ((playOfProfiles σ S).choices r ∉ S r i) ↔
                    i = (agentEquiv k M).symm
                      ((playOfProfiles σ S).choices r,
                        roundEquiv k M r ((playOfProfiles σ S).choices r)) := by
              intro i
              simp only [S, propLowerProfiles]
              constructor
              · intro hni
                split_ifs at hni with h
                · rw [Finset.mem_erase] at hni
                  have hj : (agentEquiv k M i).1 = (playOfProfiles σ S).choices r := by
                    by_contra hne
                    exact hni ⟨Ne.symm hne, Finset.mem_univ _⟩
                  have hp : agentEquiv k M i =
                      ((playOfProfiles σ S).choices r,
                        roundEquiv k M r ((playOfProfiles σ S).choices r)) :=
                    Prod.ext hj (hj ▸ h)
                  rw [← hp, Equiv.symm_apply_apply]
                · exact absurd (Finset.mem_univ _) hni
              · intro hi
                subst hi
                simp
            simp_rw [huniq]
            simp
      _ = M ^ k := by simp
  have hlt :
      ∑ i : Fin (k * M), (dissatisfaction play i : ℝ) <
        ∑ _ : Fin (k * M), (((M ^ (k - 1) : ℕ) : ℝ) / (k : ℝ)) := by
    have hpos : 0 < k * M := Nat.mul_pos hk hM
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) ?_
    intro i _
    exact hσ S hconf i
  have hsumR : (∑ i : Fin (k * M), (dissatisfaction play i : ℝ)) = ((M ^ k : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hrhs :
      (∑ _ : Fin (k * M), (((M ^ (k - 1) : ℕ) : ℝ) / (k : ℝ))) = ((M ^ k : ℕ) : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hpow : (M : ℝ) * ((M ^ (k - 1) : ℕ) : ℝ) = ((M ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
    calc
      (k : ℝ) * (M : ℝ) * (((M ^ (k - 1) : ℕ) : ℝ) / (k : ℝ))
          = (M : ℝ) * ((M ^ (k - 1) : ℕ) : ℝ) := by field_simp [hkR]
      _ = ((M ^ k : ℕ) : ℝ) := hpow
  linarith

/-- **Proposition 1** (`main.tex:296-310`, ) stated directly with
`T ^ ((k - 1) / k) / k` where `T = M ^ k`. -/
theorem prop_lower_rpow {k M : ℕ} (hk : 0 < k) (hM : 0 < M) :
    ¬ ∃ σ : DMStrategy k (k * M),
      GuaranteesStrictDissatisfaction σ (M ^ k) 1
        ((((M ^ k : ℕ) : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ))) / (k : ℝ)) := by
  rw [prop_lower_bound_eq hk hM]
  exact prop_lower hk hM

/-! ### Voting Rules and Theorem 3 (`main.tex:331-339`, Section 5) -/

/-- Number of agents approving option `θ` in profile `p`. -/
def approvalCount {k N : ℕ} (p : Profile k N) (θ : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ θ ∈ p i).card

/-- A Decision Maker strategy is *Approval Vote* (simple majority vote) if in every round it
selects an option maximizing the number of approving agents (`main.tex:331`). -/
def IsApprovalVote {k N : ℕ} (σ : DMStrategy k N) : Prop :=
  ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (θ' : Fin k),
    approvalCount p θ' ≤ approvalCount p (σ hist p)

theorem isApprovalVote_iff {k N : ℕ} {σ : DMStrategy k N} :
    IsApprovalVote σ ↔
      ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (θ' : Fin k),
        approvalCount p θ' ≤ approvalCount p (σ hist p) :=
  Iff.rfl

/-- Maximum dissatisfaction among all agents in a history `hist`. -/
def maxHistDissatisfaction {k N : ℕ} (hist : List (Profile k N × Fin k)) : ℕ :=
  (Finset.univ : Finset (Fin N)).sup (histDissatisfaction hist)

/-- Set of agents attaining the maximum dissatisfaction in a history `hist`. -/
def maxDissatAgents {k N : ℕ} (hist : List (Profile k N × Fin k)) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ histDissatisfaction hist i = maxHistDissatisfaction hist

/-- A Decision Maker strategy is *Perpetual Equality* if in every round it selects an option
maximizing the number of approvals among the agents with maximal current dissatisfaction
(`main.tex:331`). -/
def IsPerpetualEquality {k N : ℕ} (σ : DMStrategy k N) : Prop :=
  ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (θ' : Fin k),
    ((maxDissatAgents hist).filter fun i ↦ θ' ∈ p i).card ≤
      ((maxDissatAgents hist).filter fun i ↦ σ hist p ∈ p i).card

theorem isPerpetualEquality_iff {k N : ℕ} {σ : DMStrategy k N} :
    IsPerpetualEquality σ ↔
      ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (θ' : Fin k),
        ((maxDissatAgents hist).filter fun i ↦ θ' ∈ p i).card ≤
          ((maxDissatAgents hist).filter fun i ↦ σ hist p ∈ p i).card :=
  Iff.rfl

/-- A Decision Maker strategy is *compassionate* if whenever there is a single agent with
maximal dissatisfaction who approves at least one option, the strategy chooses an option
approved by that agent (`main.tex:331`). -/
def IsCompassionate {k N : ℕ} (σ : DMStrategy k N) : Prop :=
  ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (i : Fin N),
    (∀ j : Fin N, j ≠ i → histDissatisfaction hist j < histDissatisfaction hist i) →
    (p i).Nonempty → σ hist p ∈ p i

theorem isCompassionate_iff {k N : ℕ} {σ : DMStrategy k N} :
    IsCompassionate σ ↔
      ∀ (hist : List (Profile k N × Fin k)) (p : Profile k N) (i : Fin N),
        (∀ j : Fin N, j ≠ i → histDissatisfaction hist j < histDissatisfaction hist i) →
        (p i).Nonempty → σ hist p ∈ p i :=
  Iff.rfl

/-- Every Perpetual Equality strategy is compassionate (`main.tex:331`, `main.tex:338`). -/
theorem isCompassionate_of_isPerpetualEquality {k N : ℕ} {σ : DMStrategy k N}
    (hPE : IsPerpetualEquality σ) : IsCompassionate σ := by
  intro hist p i huniq ⟨θ₀, hθ₀⟩
  have hmax : maxHistDissatisfaction hist = histDissatisfaction hist i := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · exact Nat.le_of_lt (huniq j hji)
    · exact Finset.le_sup (f := histDissatisfaction hist) (Finset.mem_univ i)
  have hagents : maxDissatAgents hist = {i} := by
    ext j
    simp only [maxDissatAgents, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, hmax]
    constructor
    · intro hjeq
      by_contra hne
      exact Nat.ne_of_lt (huniq j hne) hjeq
    · rintro rfl
      rfl
  have hle := hPE hist p θ₀
  rw [hagents] at hle
  have h1 : (({i} : Finset (Fin N)).filter fun j ↦ θ₀ ∈ p j).card = 1 := by
    have hfilt : (({i} : Finset (Fin N)).filter fun j ↦ θ₀ ∈ p j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hθ₀⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hpos : 0 < (({i} : Finset (Fin N)).filter fun j ↦ σ hist p ∈ p j).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
  rw [Finset.mem_filter, Finset.mem_singleton] at hj
  exact hj.1 ▸ hj.2

/-- Adversary profile sequence against Approval Vote (`main.tex:593`):
with 2 options (`0` = pizza, `1` = curry) and `2 * T + 1` agents, in round `r`, agent `2 * T`
approves only `{0}`, agents `2 * r` and `2 * r + 1` approve only `{1}`, and all other agents
approve `{0, 1}`. -/
private def approvalAdvProfiles (T : ℕ) : Fin T → Profile 2 (2 * T + 1) :=
  fun r i ↦
    if i.val = 2 * T then {0}
    else if i.val = 2 * r.val ∨ i.val = 2 * r.val + 1 then {1}
    else Finset.univ

private theorem conflictNumber_approvalAdvProfiles_le_one (T : ℕ) :
    conflictNumber (approvalAdvProfiles T) ≤ 1 := by
  rw [conflictNumber_le_iff]
  intro A hA
  rw [conflictCount_eq_card, Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  rw [Finset.mem_filter] at hr₁ hr₂
  have hhas : ∀ r, InConflict (approvalAdvProfiles T r) A →
      ⟨2 * T, by omega⟩ ∈ A ∧
        ∃ a ∈ A, a.val = 2 * r.val ∨ a.val = 2 * r.val + 1 := by
    intro r hr
    constructor
    · obtain ⟨i, hiA, hni⟩ := hr 1
      simp only [approvalAdvProfiles] at hni
      split_ifs at hni with h1 h2
      · have hi : i = ⟨2 * T, by omega⟩ := Fin.ext h1
        exact hi ▸ hiA
      · exact absurd (Finset.mem_singleton_self 1) hni
      · exact absurd (Finset.mem_univ 1) hni
    · obtain ⟨i, hiA, hni⟩ := hr 0
      simp only [approvalAdvProfiles] at hni
      split_ifs at hni with h1 h2
      · exact absurd (Finset.mem_singleton_self 0) hni
      · exact ⟨i, hiA, h2⟩
      · exact absurd (Finset.mem_univ 0) hni
  obtain ⟨hlast₁, a₁, ha₁A, ha₁⟩ := hhas r₁ hr₁.2
  obtain ⟨_, a₂, ha₂A, ha₂⟩ := hhas r₂ hr₂.2
  have ha₁_ne : a₁ ≠ ⟨2 * T, by omega⟩ := by
    intro heq
    have hv : a₁.val = 2 * T := congrArg Fin.val heq
    omega
  have ha₂_ne : a₂ ≠ ⟨2 * T, by omega⟩ := by
    intro heq
    have hv : a₂.val = 2 * T := congrArg Fin.val heq
    omega
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hsub : ({⟨2 * T, by omega⟩, a₁, a₂} : Finset (Fin (2 * T + 1))) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hlast₁
      · exact ha₁A
      · exact ha₂A
    have hcard3 : ({⟨2 * T, by omega⟩, a₁, a₂} : Finset (Fin (2 * T + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [ha₁_ne.symm, ha₂_ne.symm]
    have := Finset.card_le_card hsub
    omega
  apply Fin.ext
  have := congrArg Fin.val ha_eq
  omega

/-- **Theorem 3, Part 1** (`main.tex:334-336`, `main.tex:593`, ):
For any `T`, Approval Vote cannot guarantee dissatisfaction strictly less than `T` in
`1`-conflict perpetual voting with `2` options, `N = 2 * T + 1` agents, and `T` rounds. -/
theorem thm_lower_approval (T : ℕ) :
    ∀ σ : DMStrategy 2 (2 * T + 1), IsApprovalVote σ →
      ¬ GuaranteesStrictDissatisfaction σ T 1 (T : ℝ) := by
  intro σ hAV hG
  rw [guaranteesStrictDissatisfaction_iff] at hG
  let S := approvalAdvProfiles T
  have hconf : conflictNumber S ≤ 1 := conflictNumber_approvalAdvProfiles_le_one T
  have hchoice : ∀ r : Fin T, (playOfProfiles σ S).choices r = 1 := by
    intro r
    let a0 : Fin (2 * T + 1) := ⟨2 * r.val, by omega⟩
    let a1 : Fin (2 * T + 1) := ⟨2 * r.val + 1, by omega⟩
    let alast : Fin (2 * T + 1) := ⟨2 * T, by omega⟩
    have ha01 : a1 ≠ a0 := by
      intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h0 : approvalCount (S r) 0 = 2 * T - 1 := by
      unfold approvalCount
      have hfilt :
          (Finset.univ.filter fun i : Fin (2 * T + 1) ↦ (0 : Fin 2) ∈ S r i) =
            (Finset.univ.erase a0).erase a1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, S,
          approvalAdvProfiles]
        split_ifs with h1 h2
        · constructor
          · intro _
            refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [a1] at this; omega,
              fun h ↦ by have := congrArg Fin.val h; dsimp [a0] at this; omega⟩
          · intro _; exact Finset.mem_singleton_self 0
        · constructor
          · intro h01; exact absurd (Finset.mem_singleton.mp h01) (by decide)
          · rintro ⟨hneq1, hneq0⟩
            rcases h2 with h2 | h2
            · exact absurd (Fin.ext h2 : i = a0) hneq0
            · exact absurd (Fin.ext h2 : i = a1) hneq1
        · constructor
          · intro _
            refine ⟨fun h ↦ h2 (Or.inr (congrArg Fin.val h)),
              fun h ↦ h2 (Or.inl (congrArg Fin.val h))⟩
          · intro _; exact Finset.mem_univ 0
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have h1 : approvalCount (S r) 1 = 2 * T := by
      unfold approvalCount
      have hfilt :
          (Finset.univ.filter fun i : Fin (2 * T + 1) ↦ (1 : Fin 2) ∈ S r i) =
            Finset.univ.erase alast := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, S,
          approvalAdvProfiles]
        split_ifs with h1 h2
        · constructor
          · intro h10; exact absurd (Finset.mem_singleton.mp h10) (by decide)
          · intro hne; exact absurd (Fin.ext h1 : i = alast) hne
        · exact ⟨fun _ h ↦ h1 (congrArg Fin.val h), fun _ ↦ Finset.mem_singleton_self 1⟩
        · exact ⟨fun _ h ↦ h1 (congrArg Fin.val h), fun _ ↦ Finset.mem_univ 1⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hle := hAV (historyOfProfiles σ S r.val (Nat.le_of_lt r.isLt)) (S r) 1
    rw [← playOfProfiles_choices σ S r] at hle
    rcases Fin.exists_fin_two.mp ⟨(playOfProfiles σ S).choices r, rfl⟩ with h0ch | h1ch
    · rw [h0ch, h0, h1] at hle
      have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) r.isLt
      omega
    · exact h1ch
  have hdis : dissatisfaction (playOfProfiles σ S) ⟨2 * T, by omega⟩ = T := by
    rw [dissatisfaction_eq_card]
    simp only [playOfProfiles_profiles]
    have hfilt :
        (Finset.univ.filter fun r : Fin T ↦
          (playOfProfiles σ S).choices r ∉ S r ⟨2 * T, by omega⟩) = Finset.univ := by
      ext r
      simp [hchoice r, S, approvalAdvProfiles]
    rw [hfilt]
    simp
  have hlt := hG S hconf ⟨2 * T, by omega⟩
  rw [hdis] at hlt
  exact lt_irrefl (T : ℝ) hlt

/-- Adaptive Adversary strategy against any compassionate strategy (`main.tex:595`).
In even round `2 * s` (with `2 * s + 1 < T`), agent `2 * s` approves `{0}` and agent `2 * s + 1`
approves `{1}`; in odd round `2 * s + 1`, the agent among `{2 * s, 2 * s + 1}` dissatisfied in
round `2 * s` approves `{0}` while all agents `i ≥ 2 * s + 2` approve `{1}`. -/
private def compassionateAdv (T : ℕ) : AdvStrategy 2 T :=
  fun hist i ↦
    let r := hist.length
    let s := r / 2
    if 2 * s + 1 < T then
      if r % 2 = 0 then
        if i.val = 2 * s then {0}
        else if i.val = 2 * s + 1 then {1}
        else Finset.univ
      else
        let prevChoice : Fin 2 := hist.getD (2 * s) 0
        let loser : ℕ := if prevChoice = 0 then 2 * s + 1 else 2 * s
        if i.val = loser then {0}
        else if 2 * s + 2 ≤ i.val then {1}
        else Finset.univ
    else Finset.univ

private theorem isValidAdvStrategy_compassionateAdv (T : ℕ) :
    IsValidAdvStrategy 1 T (compassionateAdv T) := by
  rw [isValidAdvStrategy_iff]
  intro θ
  rw [conflictNumber_le_iff]
  intro A hA
  rw [conflictCount_eq_card, Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  rw [Finset.mem_filter] at hr₁ hr₂
  have hchar : ∀ r : Fin T, InConflict (profilesOfAdv (compassionateAdv T) θ r) A →
      (r.val % 2 = 0 ∧
        ∃ a b : Fin T, a ∈ A ∧ b ∈ A ∧ a.val = 2 * (r.val / 2) ∧ b.val = 2 * (r.val / 2) + 1) ∨
      (r.val % 2 = 1 ∧
        ∃ a b : Fin T, a ∈ A ∧ b ∈ A ∧
          (a.val = 2 * (r.val / 2) ∨ a.val = 2 * (r.val / 2) + 1) ∧
          2 * (r.val / 2) + 2 ≤ b.val) := by
    intro r hr
    have hlen : (List.ofFn fun j : Fin r.val ↦ θ ⟨j.val, lt_trans j.isLt r.isLt⟩).length = r.val :=
      List.length_ofFn
    obtain ⟨i₀, hi₀A, hni₀⟩ := hr 0
    obtain ⟨i₁, hi₁A, hni₁⟩ := hr 1
    rw [profilesOfAdv_apply] at hni₀ hni₁
    simp only [compassionateAdv, hlen] at hni₀ hni₁
    by_cases hlt : 2 * (r.val / 2) + 1 < T
    · simp only [hlt, ↓reduceIte] at hni₀ hni₁
      by_cases hmod : r.val % 2 = 0
      · simp only [hmod, ↓reduceIte] at hni₀ hni₁
        have hi₀v : i₀.val = 2 * (r.val / 2) + 1 := by
          split_ifs at hni₀ with h0a h0b
          · exact absurd (Finset.mem_singleton_self (0 : Fin 2)) hni₀
          · exact h0b
          · exact absurd (Finset.mem_univ (0 : Fin 2)) hni₀
        have hi₁v : i₁.val = 2 * (r.val / 2) := by
          split_ifs at hni₁ with h1a h1b
          · exact h1a
          · exact absurd (Finset.mem_singleton_self (1 : Fin 2)) hni₁
          · exact absurd (Finset.mem_univ (1 : Fin 2)) hni₁
        exact Or.inl ⟨hmod, i₁, i₀, hi₁A, hi₀A, hi₁v, hi₀v⟩
      · simp only [hmod, ↓reduceIte] at hni₀ hni₁
        set pc : Fin 2 := (List.ofFn fun j : Fin r.val ↦
          θ ⟨j.val, lt_trans j.isLt r.isLt⟩).getD (2 * (r.val / 2)) 0
        set los : ℕ := if pc = 0 then 2 * (r.val / 2) + 1 else 2 * (r.val / 2)
        have hi₀v : 2 * (r.val / 2) + 2 ≤ i₀.val := by
          split_ifs at hni₀ with h0a h0b
          · exact absurd (Finset.mem_singleton_self (0 : Fin 2)) hni₀
          · exact h0b
          · exact absurd (Finset.mem_univ (0 : Fin 2)) hni₀
        have hi₁v : i₁.val = los := by
          split_ifs at hni₁ with h1a h1b
          · exact h1a
          · exact absurd (Finset.mem_singleton_self (1 : Fin 2)) hni₁
          · exact absurd (Finset.mem_univ (1 : Fin 2)) hni₁
        have hlos : i₁.val = 2 * (r.val / 2) ∨ i₁.val = 2 * (r.val / 2) + 1 := by
          rw [hi₁v]
          by_cases hpc : pc = 0
          · right; simp [los, hpc]
          · left; simp [los, hpc]
        exact Or.inr ⟨by omega, i₁, i₀, hi₁A, hi₀A, hlos, hi₀v⟩
    · simp only [hlt, ↓reduceIte] at hni₀
      exact absurd (Finset.mem_univ (0 : Fin 2)) hni₀
  have hpair : ∀ {a b c d : Fin T}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a.val < b.val → c.val < d.val → a = c ∧ b = d := by
    intro a b c d ha hb hc hd hab hcd
    have hsub : ({a, b} : Finset (Fin T)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hab_ne : a ≠ b := fun h ↦ by subst h; omega
    have hcard2 : ({a, b} : Finset (Fin T)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
    have hAeq : {a, b} = A := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hAeq] at hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · omega
    · exact ⟨rfl, rfl⟩
    · omega
    · omega
  rcases hchar r₁ hr₁.2 with
      ⟨hm₁, a₁, b₁, ha₁, hb₁, ha₁v, hb₁v⟩ | ⟨hm₁, a₁, b₁, ha₁, hb₁, ha₁v, hb₁v⟩ <;>
  rcases hchar r₂ hr₂.2 with
      ⟨hm₂, a₂, b₂, ha₂, hb₂, ha₂v, hb₂v⟩ | ⟨hm₂, a₂, b₂, ha₂, hb₂, ha₂v, hb₂v⟩
  · obtain ⟨ha, _⟩ := hpair ha₁ hb₁ ha₂ hb₂ (by omega) (by omega)
    have := congrArg Fin.val ha
    exact Fin.ext (by omega)
  · obtain ⟨ha, hb⟩ := hpair ha₁ hb₁ ha₂ hb₂ (by omega) (by omega)
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    omega
  · obtain ⟨ha, hb⟩ := hpair ha₁ hb₁ ha₂ hb₂ (by omega) (by omega)
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    omega
  · obtain ⟨ha, _⟩ := hpair ha₁ hb₁ ha₂ hb₂ (by omega) (by omega)
    have h1 := congrArg Fin.val ha
    exact Fin.ext (by omega)

/-- **Theorem 3, Part 2** (`main.tex:338`, `main.tex:595`, ):
For any `T ≥ 1`, no compassionate strategy (including Perpetual Equality) can guarantee
dissatisfaction strictly less than `⌊T / 2⌋` in `1`-conflict perpetual voting with `2` options,
`N = T` agents, and `T` rounds. -/
theorem thm_lower_compassionate {T : ℕ} (hT : 0 < T) :
    ∀ σ : DMStrategy 2 T, IsCompassionate σ →
      ¬ GuaranteesStrictDissatisfaction σ T 1 ((T / 2 : ℕ) : ℝ) := by
  intro σ hComp hG
  rw [guaranteesStrictDissatisfaction_iff_adv] at hG
  let τ := compassionateAdv T
  have hvalid : IsValidAdvStrategy 1 T τ := isValidAdvStrategy_compassionateAdv T
  by_cases hT2 : T < 2
  · have hdiv : T / 2 = 0 := by omega
    have hlt := hG τ hvalid ⟨0, hT⟩
    rw [hdiv, Nat.cast_zero] at hlt
    have hge : (0 : ℝ) ≤ (dissatisfaction (playOfStrategies σ τ T) ⟨0, hT⟩ : ℝ) :=
      Nat.cast_nonneg _
    linarith
  · have hinv : ∀ s : ℕ, s ≤ T / 2 →
        (∀ i : Fin T, i.val < 2 * s →
          histDissatisfaction (historyOfStrategies σ τ (2 * s)) i ≤ s) ∧
        (∀ i : Fin T, 2 * s ≤ i.val →
          histDissatisfaction (historyOfStrategies σ τ (2 * s)) i = s) ∧
        (0 < s → ∃ i : Fin T, histDissatisfaction (historyOfStrategies σ τ (2 * s)) i = s) := by
      intro s
      induction s with
      | zero =>
          intro _
          refine ⟨fun i hi ↦ by omega, fun i _ ↦ by simp, fun h0 ↦ by omega⟩
      | succ s ih =>
          intro hs
          obtain ⟨hle_prev, heq_prev, _⟩ := ih (Nat.le_of_succ_le hs)
          have h2s1 : 2 * s + 1 < T := by omega
          let h₀ := historyOfStrategies σ τ (2 * s)
          have h₀len : h₀.length = 2 * s := length_historyOfStrategies σ τ (2 * s)
          let p₀ := τ (h₀.map Prod.snd)
          let θ₀ := σ h₀ p₀
          let h₁ := historyOfStrategies σ τ (2 * s + 1)
          have hh₁ : h₁ = h₀ ++ [(p₀, θ₀)] := historyOfStrategies_succ σ τ (2 * s)
          have hp₀ : ∀ i : Fin T, p₀ i =
              if i.val = 2 * s then {0}
              else if i.val = 2 * s + 1 then {1}
              else Finset.univ := by
            intro i
            simp only [p₀, τ, compassionateAdv, List.length_map, h₀len]
            have hmod : 2 * s % 2 = 0 := by omega
            have hdiv : 2 * s / 2 = s := by omega
            simp [hdiv, h2s1, hmod]
          let loserNat : ℕ := if θ₀ = 0 then 2 * s + 1 else 2 * s
          have hloserLt : loserNat < T := by
            dsimp only [loserNat]; split_ifs <;> omega
          let loser : Fin T := ⟨loserNat, hloserLt⟩
          have hdis₁_loser : histDissatisfaction h₁ loser = s + 1 := by
            rw [hh₁, histDissatisfaction_append, histDissatisfaction_singleton,
              heq_prev loser (by dsimp [loser, loserNat]; split_ifs <;> omega)]
            have hnot : θ₀ ∉ p₀ loser := by
              rw [hp₀ loser]
              by_cases hθ : θ₀ = 0
              · simp [loser, loserNat, hθ]
              · have hθ1 : θ₀ = 1 := by
                  rcases Fin.exists_fin_two.mp ⟨θ₀, rfl⟩ with h0 | h1
                  · exact absurd h0 hθ
                  · exact h1
                simp [loser, loserNat, hθ1]
            simp [hnot]
          have hdis₁_other : ∀ j : Fin T, j ≠ loser → histDissatisfaction h₁ j ≤ s := by
            intro j hj
            rw [hh₁, histDissatisfaction_append, histDissatisfaction_singleton]
            have hmem : θ₀ ∈ p₀ j := by
              rw [hp₀ j]
              by_cases hθ : θ₀ = 0
              · have hj1 : j.val ≠ 2 * s + 1 := by
                  intro h; exact hj (Fin.ext (by simp [loser, loserNat, hθ, h]))
                rw [hθ]
                by_cases h0 : j.val = 2 * s
                · simp [h0]
                · simp [h0, hj1]
              · have hθ1 : θ₀ = 1 := by
                  rcases Fin.exists_fin_two.mp ⟨θ₀, rfl⟩ with h0 | h1
                  · exact absurd h0 hθ
                  · exact h1
                have hj0 : j.val ≠ 2 * s := by
                  intro h; exact hj (Fin.ext (by simp [loser, loserNat, hθ1, h]))
                rw [hθ1]
                by_cases h1 : j.val = 2 * s + 1
                · simp [h1]
                · simp [hj0, h1]
            simp only [hmem, not_true_eq_false, ↓reduceIte, Nat.add_zero]
            by_cases hltj : j.val < 2 * s
            · exact hle_prev j hltj
            · exact (heq_prev j (by omega)).le
          have hdis₁_tail : ∀ j : Fin T, 2 * s + 2 ≤ j.val → histDissatisfaction h₁ j = s := by
            intro j hj
            rw [hh₁, histDissatisfaction_append, histDissatisfaction_singleton,
              heq_prev j (by omega), hp₀ j]
            have hne0 : j.val ≠ 2 * s := by omega
            have hne1 : j.val ≠ 2 * s + 1 := by omega
            simp [hne0, hne1]
          have h₁len : h₁.length = 2 * s + 1 := length_historyOfStrategies σ τ (2 * s + 1)
          let p₁ := τ (h₁.map Prod.snd)
          let θ₁ := σ h₁ p₁
          have h2s2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
          have hh₂ : historyOfStrategies σ τ (2 * (s + 1)) = h₁ ++ [(p₁, θ₁)] := by
            rw [h2s2]
            exact historyOfStrategies_succ σ τ (2 * s + 1)
          have hgetD : (h₁.map Prod.snd).getD (2 * s) 0 = θ₀ := by
            rw [hh₁, List.map_append, List.map_cons, List.map_nil]
            have hl : (h₀.map Prod.snd).length = 2 * s := by simp [h₀len]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
              Nat.sub_self]
            rfl
          have hp₁ : ∀ i : Fin T, p₁ i =
              if i.val = loserNat then {0}
              else if 2 * s + 2 ≤ i.val then {1}
              else Finset.univ := by
            intro i
            simp only [p₁, τ, compassionateAdv, List.length_map, h₁len]
            have hdiv : (2 * s + 1) / 2 = s := by omega
            have hmod : (2 * s + 1) % 2 ≠ 0 := by omega
            simp only [hdiv, h2s1, ↓reduceIte, hmod, hgetD, loserNat]
          have hθ₁ : θ₁ = 0 := by
            have hsat : θ₁ ∈ p₁ loser := by
              refine hComp h₁ p₁ loser ?_ ?_
              · intro j hne
                exact Nat.lt_succ_of_le (hdis₁_other j hne) |>.trans_eq hdis₁_loser.symm
              · rw [hp₁ loser]
                simp [loser]
            rw [hp₁ loser] at hsat
            simp only [loser, ↓reduceIte, Finset.mem_singleton] at hsat
            exact hsat
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            rw [hh₂, histDissatisfaction_append, histDissatisfaction_singleton, hp₁ i, hθ₁]
            by_cases hil : i = loser
            · subst hil
              simp [loser, hdis₁_loser]
            · have hle1 := hdis₁_other i hil
              have hne1 : i.val ≠ loserNat := fun h ↦ hil (Fin.ext h)
              have hnotge : ¬ 2 * s + 2 ≤ i.val := by omega
              simp [hne1, hnotge]
              omega
          · intro i hi
            rw [hh₂, histDissatisfaction_append, histDissatisfaction_singleton, hp₁ i, hθ₁,
              hdis₁_tail i hi]
            have hne : i.val ≠ loserNat := by
              dsimp only [loserNat]; split_ifs <;> omega
            have hge2 : 2 * s + 2 ≤ i.val := by omega
            simp [hne, hge2]
          · intro _
            refine ⟨loser, ?_⟩
            rw [hh₂, histDissatisfaction_append, histDissatisfaction_singleton, hp₁ loser, hθ₁,
              hdis₁_loser]
            simp [loser]
    have hhalf_pos : 0 < T / 2 := by omega
    obtain ⟨_, _, hex⟩ := hinv (T / 2) le_rfl
    obtain ⟨i, hi⟩ := hex hhalf_pos
    have hpref : historyOfStrategies σ τ (2 * (T / 2)) <+: historyOfStrategies σ τ T :=
      historyOfStrategies_prefix σ τ (by omega)
    rcases hpref with ⟨suf, hsuf⟩
    have hdis_ge : T / 2 ≤ dissatisfaction (playOfStrategies σ τ T) i := by
      rw [playOfStrategies_eq_playOfProfiles, ← histDissatisfaction_historyOfProfiles,
        ← historyOfStrategies_eq_historyOfProfiles σ τ T le_rfl, ← hsuf,
        histDissatisfaction_append, hi]
      exact Nat.le_add_right _ _
    have hlt := hG τ hvalid i
    have hgeR : ((T / 2 : ℕ) : ℝ) ≤ (dissatisfaction (playOfStrategies σ τ T) i : ℝ) :=
      Nat.cast_le.mpr hdis_ge
    linarith

/-- **Theorem 3** (`main.tex:334-339`, ), combining the lower bounds for
Approval Vote and compassionate strategies (including Perpetual Equality). -/
theorem thm_lower {T : ℕ} (hT : 0 < T) :
    (∀ σ : DMStrategy 2 (2 * T + 1), IsApprovalVote σ →
      ¬ GuaranteesStrictDissatisfaction σ T 1 (T : ℝ)) ∧
    (∀ σ : DMStrategy 2 T, IsCompassionate σ →
      ¬ GuaranteesStrictDissatisfaction σ T 1 ((T / 2 : ℕ) : ℝ)) :=
  ⟨thm_lower_approval T, thm_lower_compassionate hT⟩

/-! ### Boundary Counterexamples for Small `N, C` (`## Formalization Notes`) -/

/-- A `C`-round profile sequence in which agent `0` disapproves all options in every round while
all other agents approve all options. -/
private def emptyAgentProfiles (k N C : ℕ) : Fin C → Profile k N :=
  fun _ i ↦ if i.val = 0 then ∅ else Finset.univ

private theorem conflictNumber_emptyAgentProfiles_le (k N C : ℕ) :
    conflictNumber (emptyAgentProfiles k N C) ≤ C := by
  rw [conflictNumber_le_iff]
  intro A _
  rw [conflictCount_eq_card]
  calc
    (Finset.univ.filter fun r : Fin C ↦ InConflict (emptyAgentProfiles k N C r) A).card
        ≤ (Finset.univ : Finset (Fin C)).card := Finset.card_filter_le _ _
    _ = C := by simp

/-- **Boundary counterexample for Theorem 1 (`main.tex:284-287`)**:
Whenever `k ≥ 1`, `N ≥ 1`, `C ≥ 1`, and `Real.log N * Real.log C < 1` (for instance `C = 1`,
`N = 1`, or `N = C = 2`), for every `W > 0` there is no strategy in `C`-conflict perpetual
voting with `T = C` rounds guaranteeing dissatisfaction at most
`T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W`. -/
theorem thm_kolmogorov_small_counterexample {k N C : ℕ} (_hk : 0 < k) (hN : 0 < N) (hC : 0 < C)
    (hlog : Real.log (N : ℝ) * Real.log (C : ℝ) < 1) {W : ℝ} (hW : 0 < W) :
    ¬ ∃ σ : DMStrategy k N, GuaranteesDissatisfaction σ C C
      ((C : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
        (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W) := by
  rintro ⟨σ, hσ⟩
  rw [guaranteesDissatisfaction_iff] at hσ
  let S := emptyAgentProfiles k N C
  have hconf : conflictNumber S ≤ C := conflictNumber_emptyAgentProfiles_le k N C
  have hdis : dissatisfaction (playOfProfiles σ S) ⟨0, hN⟩ = C := by
    rw [dissatisfaction_eq_card]
    simp only [playOfProfiles_profiles]
    have hfilt :
        (Finset.univ.filter fun r : Fin C ↦
          (playOfProfiles σ S).choices r ∉ S r ⟨0, hN⟩) = Finset.univ := by
      ext r
      simp [S, emptyAgentProfiles]
    rw [hfilt]
    simp
  have hbound := hσ S hconf ⟨0, hN⟩
  rw [hdis] at hbound
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hpowC : (C : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) = (C : ℝ) := by
    rw [← Real.rpow_add hCpos]
    simp
  rw [hpowC] at hbound
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogC_nn : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC)
  have hprod_nn : 0 ≤ Real.log (N : ℝ) * Real.log (C : ℝ) := mul_nonneg hlogN_nn hlogC_nn
  have hpowW_lt : (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W < 1 := by
    by_cases h0 : Real.log (N : ℝ) * Real.log (C : ℝ) = 0
    · rw [h0, Real.zero_rpow hW.ne']; norm_num
    · have hpos : 0 < Real.log (N : ℝ) * Real.log (C : ℝ) := lt_of_le_of_ne hprod_nn (Ne.symm h0)
      exact Real.rpow_lt_one hpos.le hlog hW
  have hstrict : (C : ℝ) * (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W < (C : ℝ) := by
    nlinarith
  linarith

/-- Concrete witness for `thm_kolmogorov_small_counterexample` at `N = 2, C = 2, T = 2` (where
both `N ≥ 2` and `C ≥ 2`, yet `Real.log 2 * Real.log 2 < 1`). -/
theorem thm_kolmogorov_two_counterexample {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 0 < W) :
    ¬ ∃ σ : DMStrategy k 2, GuaranteesDissatisfaction σ 2 2
      ((2 : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ)) *
        (Real.log 2 * Real.log 2) ^ W) := by
  have hlog2 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hprod : Real.log 2 * Real.log 2 < 1 := by nlinarith
  simpa using thm_kolmogorov_small_counterexample hk (by omega : 0 < 2) (by omega : 0 < 2)
    (by simpa using hprod) hW

/-- **Boundary counterexample for Theorem 2 (`main.tex:315-319`)**:
When `N = 1`, `Real.log 1 = 0`, so for every `k ≥ 1` and every constant `A : ℝ`, no strategy
guarantees dissatisfaction at most
`A * T ^ (1 - 1 / (k + 1)) * (C * k * Real.log 1) ^ (1 / (k + 1))` at `T = 1, C = 1`. -/
theorem thm_combi_one_agent_counterexample {k : ℕ} (_hk : 0 < k) (A : ℝ) :
    ¬ ∃ σ : DMStrategy k 1, GuaranteesDissatisfaction σ 1 1
      (A * (1 : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
        ((1 : ℝ) * (k : ℝ) * Real.log 1) ^ (1 / ((k : ℝ) + 1))) := by
  rintro ⟨σ, hσ⟩
  rw [guaranteesDissatisfaction_iff] at hσ
  let S := emptyAgentProfiles k 1 1
  have hconf : conflictNumber S ≤ 1 := conflictNumber_emptyAgentProfiles_le k 1 1
  have hdis : dissatisfaction (playOfProfiles σ S) ⟨0, by omega⟩ = 1 := by
    rw [dissatisfaction_eq_card]
    simp only [playOfProfiles_profiles]
    have hfilt :
        (Finset.univ.filter fun r : Fin 1 ↦
          (playOfProfiles σ S).choices r ∉ S r ⟨0, by omega⟩) = Finset.univ := by
      ext r
      simp [S, emptyAgentProfiles]
    rw [hfilt]
    simp
  have hbound := hσ S hconf ⟨0, by omega⟩
  rw [hdis, Nat.cast_one, Real.log_one, mul_zero] at hbound
  have hexp : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.zero_rpow hexp, mul_zero] at hbound
  linarith

end Papers.arxiv_2501_01969
