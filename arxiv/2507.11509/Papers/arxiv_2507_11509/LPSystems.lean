module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.BestDevDP
public import Papers.arxiv_2507_11509.LPSystemsBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper LP Characterizations and Eliminated Support-List LP Forms

Proves Theorems `th:EFCE`, `th:EFCCE`, `th:NFCCE`, `th:AFCE`, and `th:AFCCE`, together with
their eliminated-variable support-list LP equivalences used by `CorrelatedUpperBound`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset BigOperators

/-! ### 6. The Five Main Paper LP Theorems -/

/-- **Theorem (`th:EFCE`)**: `inst` admits an EFCE with objective value `≥ threshold` iff there
exists a support `S` of cardinality at most `|H_EFCE| + 1` for which the EFCE LP is feasible. -/
theorem th_EFCE {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsEFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : Finset inst.game.PureProfile,
        S.card ≤ inst.game.relevantEFCE.card + 1 ∧ inst.HasEFCELP S := by
  classical
  let G := inst.game
  have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantEFCE := fun _ hv =>
    G.mem_relevantEFCE_honest hv
  have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      ∀ v ∈ G.leaves, G.efceDevHistTuple I a v.1 ∈ G.relevantEFCE := fun _ I a _ hv =>
    G.mem_relevantEFCE_dev I a hv
  constructor
  · rintro ⟨μ, hEFCE, hobj⟩
    obtain ⟨hμ, hdev⟩ := (G.isEFCE_iff_unnormalized hG μ).mp hEFCE
    obtain ⟨S, μ', hμ', hsupp_iff, hcard, hZeq⟩ := prop_cara G hμ G.relevantEFCE
    have hsupp : ∀ σ, σ ∉ S → μ' σ = 0 := fun σ hσ =>
      not_not.mp fun hne => hσ ((hsupp_iff σ).mp hne)
    let Z : G.HistoryTuple → ℝ := fun h => ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h
    have hZ_S : ∀ h ∈ G.relevantEFCE, Z h = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantEFCE Z).mpr (fun _ _ => rfl)
    have hdp_all : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
        ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
          (∀ h ∈ G.optHistSet (some I),
            θ_h h =
              (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
                (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                  Z (G.efceDevHistTuple I a v.1)) +
              ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
          (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
            θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
          θ_I I ≤
            ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
              (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1) := by
      intro i I a
      obtain ⟨θ_h, θ_I, h1, h2, h3⟩ := (G.efce_dp_iff hG μ i I a).mp (hdev i I a)
      refine ⟨θ_h, θ_I, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvl : v ∈ G.leaves := (mem_filter.mp hv).1
        rw [show Z (G.efceDevHistTuple I a v.1) =
            ∑ σ, μ σ * G.indHistoryTuple σ (G.efceDevHistTuple I a v.1) from
          (hZeq _ (hmem_dev i I a v hvl)).symm]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        have hvl : v ∈ G.leaves := (mem_filter.mp hv).1
        rw [hZeq _ (hmem_hon v hvl)]
    choose θ_h θ_I hdp using hdp_all
    refine ⟨S, hcard, μ', Z, θ_h, θ_I, hμ', hsupp, hZ_S, ?_, hdp⟩
    rw [inst.objValue_eq_sum_honest μ] at hobj
    refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hZeq _ (hmem_hon v hv)]
  · rintro ⟨S, _, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩
    have hZ_all : ∀ h ∈ G.relevantEFCE, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantEFCE Z).mp hZ_S
    refine ⟨μ, (G.isEFCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a => ?_⟩, ?_⟩
    · rw [G.efce_dp_iff hG μ i I a]
      obtain ⟨h1, h2, h3⟩ := hdp i I a
      refine ⟨θ_h i I a, θ_I i I a, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hZ_all _ (hmem_dev i I a v (mem_filter.mp hv).1)]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        rw [hZ_all _ (hmem_hon v (mem_filter.mp hv).1)]
    · rw [inst.objValue_eq_sum_honest μ]
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hZ_all _ (hmem_hon v hv)]

/-- **Theorem (`th:EFCCE`)**: `inst` admits an EFCCE with objective value `≥ threshold` iff there
exists a support `S` of cardinality at most `|H_EFCCE| + 1` for which the EFCCE LP is feasible. -/
theorem th_EFCCE {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsEFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : Finset inst.game.PureProfile,
        S.card ≤ inst.game.relevantEFCCE.card + 1 ∧ inst.HasEFCCELP S := by
  classical
  let G := inst.game
  have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantEFCCE := fun _ hv =>
    G.mem_relevantEFCCE_honest hv
  have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      ∀ v ∈ G.leaves, G.efcceDevHistTuple I v.1 ∈ G.relevantEFCCE := fun _ I _ hv =>
    G.mem_relevantEFCCE_dev I hv
  constructor
  · rintro ⟨μ, hEFCCE, hobj⟩
    obtain ⟨hμ, hdev⟩ := (G.isEFCCE_iff_unnormalized hG μ).mp hEFCCE
    obtain ⟨S, μ', hμ', hsupp_iff, hcard, hZeq⟩ := prop_cara G hμ G.relevantEFCCE
    have hsupp : ∀ σ, σ ∉ S → μ' σ = 0 := fun σ hσ =>
      not_not.mp fun hne => hσ ((hsupp_iff σ).mp hne)
    let Z : G.HistoryTuple → ℝ := fun h => ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h
    have hZ_S : ∀ h ∈ G.relevantEFCCE, Z h = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantEFCCE Z).mpr (fun _ _ => rfl)
    have hdp_all : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
        ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
          (∀ h ∈ G.optHistSet (some I),
            θ_h h =
              (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
                (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                  Z (G.efcceDevHistTuple I v.1)) +
              ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
          (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
            θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
          θ_I I ≤
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
              (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1) := by
      intro i I
      obtain ⟨θ_h, θ_I, h1, h2, h3⟩ := (G.efcce_dp_iff hG μ i I).mp (hdev i I)
      refine ⟨θ_h, θ_I, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [show Z (G.efcceDevHistTuple I v.1) =
            ∑ σ, μ σ * G.indHistoryTuple σ (G.efcceDevHistTuple I v.1) from
          (hZeq _ (hmem_dev i I v (mem_filter.mp hv).1)).symm]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        rw [hZeq _ (hmem_hon v (mem_filter.mp hv).1)]
    choose θ_h θ_I hdp using hdp_all
    refine ⟨S, hcard, μ', Z, θ_h, θ_I, hμ', hsupp, hZ_S, ?_, hdp⟩
    rw [inst.objValue_eq_sum_honest μ] at hobj
    refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZeq _ (hmem_hon v hv)]
  · rintro ⟨S, _, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩
    have hZ_all : ∀ h ∈ G.relevantEFCCE, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantEFCCE Z).mp hZ_S
    refine ⟨μ, (G.isEFCCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I => ?_⟩, ?_⟩
    · rw [G.efcce_dp_iff hG μ i I]
      obtain ⟨h1, h2, h3⟩ := hdp i I
      refine ⟨θ_h i I, θ_I i I, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hZ_all _ (hmem_dev i I v (mem_filter.mp hv).1)]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        rw [hZ_all _ (hmem_hon v (mem_filter.mp hv).1)]
    · rw [inst.objValue_eq_sum_honest μ]
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZ_all _ (hmem_hon v hv)]

/-- **Theorem (`th:NFCCE`)**: `inst` admits an NFCCE with objective value `≥ threshold` iff there
exists a support `S` of cardinality at most `|H_NFCCE| + 1` for which the NFCCE LP is feasible. -/
theorem th_NFCCE {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsNFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : Finset inst.game.PureProfile,
        S.card ≤ inst.game.relevantNFCCE.card + 1 ∧ inst.HasNFCCELP S := by
  classical
  let G := inst.game
  have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantNFCCE := fun _ hv =>
    G.mem_relevantNFCCE_honest hv
  have hmem_dev : ∀ (i : Fin G.numPlayers),
      ∀ v ∈ G.leaves, G.nfcceDevHistTuple i v.1 ∈ G.relevantNFCCE := fun i _ hv =>
    G.mem_relevantNFCCE_dev i hv
  constructor
  · rintro ⟨μ, ⟨hμ, hdev⟩, hobj⟩
    obtain ⟨S, μ', hμ', hsupp_iff, hcard, hZeq⟩ := prop_cara G hμ G.relevantNFCCE
    have hsupp : ∀ σ, σ ∉ S → μ' σ = 0 := fun σ hσ =>
      not_not.mp fun hne => hσ ((hsupp_iff σ).mp hne)
    let Z : G.HistoryTuple → ℝ := fun h => ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h
    have hZ_S : ∀ h ∈ G.relevantNFCCE, Z h = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantNFCCE Z).mpr (fun _ _ => rfl)
    have hdp_all : ∀ i : Fin G.numPlayers,
        ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
          (∀ h ∈ G.optHistSet (i := i) none,
            θ_h h =
              (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
                (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                  Z (G.nfcceDevHistTuple i v.1)) +
              ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
          (∀ (I' : G.InfoSet i) (a' : G.Actions i I'),
            θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
          θ_h [] ≤
            ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              Z (G.honestHistTuple v.1) := by
      intro i
      obtain ⟨θ_h, θ_I, h1, h2, h3⟩ := (G.nfcce_dp_iff hG μ i).mp (hdev i)
      refine ⟨θ_h, θ_I, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [show Z (G.nfcceDevHistTuple i v.1) =
            ∑ σ, μ σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1) from
          (hZeq _ (hmem_dev i v (mem_filter.mp hv).1)).symm]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        rw [hZeq _ (hmem_hon v hv)]
    choose θ_h θ_I hdp using hdp_all
    refine ⟨S, hcard, μ', Z, θ_h, θ_I, hμ', hsupp, hZ_S, ?_, hdp⟩
    rw [inst.objValue_eq_sum_honest μ] at hobj
    refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZeq _ (hmem_hon v hv)]
  · rintro ⟨S, _, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩
    have hZ_all : ∀ h ∈ G.relevantNFCCE, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantNFCCE Z).mp hZ_S
    refine ⟨μ, ⟨hμ, fun i => ?_⟩, ?_⟩
    · rw [G.nfcce_dp_iff hG μ i]
      obtain ⟨h1, h2, h3⟩ := hdp i
      refine ⟨θ_h i, θ_I i, ?_, h2, ?_⟩
      · intro h hh
        rw [h1 h hh]; congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hZ_all _ (hmem_dev i v (mem_filter.mp hv).1)]
      · refine h3.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
        rw [hZ_all _ (hmem_hon v hv)]
    · rw [inst.objValue_eq_sum_honest μ]
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZ_all _ (hmem_hon v hv)]

private theorem EFG.afce_ineq_eq {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a a' : G.Actions i I) :
    ((∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≤
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ))) ↔
    ((∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.afceDevHistTuple I a v.1))) ≤
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)))) := by
  classical
  have hL : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.afceDevHistTuple I a v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    have hpt : ∀ σ : G.PureProfile,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
        (if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (μ σ * G.indHistoryTuple σ (G.afceDevHistTuple I a v.1))) := by
      intro σ
      have h := prop_AFCE_best_deviation_payoff_last hG I a a' σ hleaf
      calc _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
              G.indAction σ I a * G.indInfoSet I v.1) := by ring
        _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            ((if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
              G.indHistoryTuple σ (G.afceDevHistTuple I a v.1)) := by rw [h]
        _ = _ := by ring
    simp_rw [hpt, ← Finset.mul_sum]; split_ifs <;> simp
  have hR : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    have hpt : ∀ σ : G.PureProfile,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
        (if (I.1, a.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1))) := by
      intro σ
      have h := G.indNode_mul_indAction_mul_indInfoSet hG I a σ hleaf
      calc _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (G.indNode σ v.1 * G.indAction σ I a * G.indInfoSet I v.1) := by ring
        _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            ((if (I.1, a.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
              G.indHistoryTuple σ (G.honestHistTuple v.1)) := by rw [h]
        _ = _ := by ring
    simp_rw [hpt, ← Finset.mul_sum]; split_ifs <;> simp
  rw [hL, hR]

private theorem EFG.afcce_ineq_eq {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a' : G.Actions i I) :
    ((∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≤
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ))) ↔
    ((∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.afcceDevHistTuple I v.1))) ≤
      (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)))) := by
  classical
  have hL : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.afcceDevHistTuple I v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    have hpt : ∀ σ : G.PureProfile,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
        (if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (μ σ * G.indHistoryTuple σ (G.afcceDevHistTuple I v.1))) := by
      intro σ
      have h := prop_AFCCE_best_deviation_payoff_last hG I a' σ hleaf
      calc _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 * G.indInfoSet I v.1) := by ring
        _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            ((if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
              G.indHistoryTuple σ (G.afcceDevHistTuple I v.1)) := by rw [h]
        _ = _ := by ring
    simp_rw [hpt, ← Finset.mul_sum]; split_ifs <;> simp
  have hR : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [hdesc, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [G.indHistoryTuple_honestHistTuple]; simp [EFG.indInfoSet_eq, hdesc]; ring
    · simp only [hdesc]
      apply Finset.sum_eq_zero; intro σ _; simp [EFG.indInfoSet_eq, hdesc]
  rw [hL, hR]

/-- **Theorem (`th:AFCE`)**: `inst` admits an AFCE with objective value `≥ threshold` iff there
exists a support `S` of cardinality at most `|H_AFCE| + 1` for which the AFCE LP is feasible. -/
theorem th_AFCE {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsAFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : Finset inst.game.PureProfile,
        S.card ≤ inst.game.relevantAFCE.card + 1 ∧ inst.HasAFCELP S := by
  classical
  let G := inst.game
  have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantAFCE := fun v hv =>
    G.mem_relevantAFCE_honest hv
  have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      ∀ v ∈ G.leaves, G.afceDevHistTuple I a v.1 ∈ G.relevantAFCE := fun _ I a _ hv =>
    G.mem_relevantAFCE_dev I a hv
  constructor
  · rintro ⟨μ, hAFCE, hobj⟩
    obtain ⟨hμ, hdev⟩ := (G.isAFCE_iff_unnormalized hG μ).mp hAFCE
    obtain ⟨S, μ', hμ', hsupp_iff, hcard, hZeq⟩ := prop_cara G hμ G.relevantAFCE
    have hsupp : ∀ σ, σ ∉ S → μ' σ = 0 := fun σ hσ =>
      not_not.mp fun hne => hσ ((hsupp_iff σ).mp hne)
    let Z : G.HistoryTuple → ℝ := fun h => ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h
    have hZ_S : ∀ h ∈ G.relevantAFCE, Z h = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantAFCE Z).mpr (fun _ _ => rfl)
    refine ⟨S, hcard, μ', Z, hμ', hsupp, hZ_S, ?_, ?_⟩
    · rw [inst.objValue_eq_sum_honest μ] at hobj
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZeq _ (hmem_hon v hv)]
    · intro i I a a'
      have h := (G.afce_ineq_eq hG μ I a a').mp (hdev i I a a')
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afceDevHistTuple I a v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.afceDevHistTuple I a v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [show Z (G.afceDevHistTuple I a v.1) = _ from
            (hZeq _ (hmem_dev i I a v (mem_filter.mp hv).1)).symm]
      have hR : (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [show Z (G.honestHistTuple v.1) = _ from
            (hZeq _ (hmem_hon v (mem_filter.mp hv).1)).symm]
      rw [hL, hR]; exact h
  · rintro ⟨S, _, μ, Z, hμ, hsupp, hZ_S, hobj, hdev⟩
    have hZ_all : ∀ h ∈ G.relevantAFCE, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantAFCE Z).mp hZ_S
    refine ⟨μ, (G.isAFCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a a' => ?_⟩, ?_⟩
    · rw [ge_iff_le, G.afce_ineq_eq hG μ I a a']
      have h := hdev i I a a'
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afceDevHistTuple I a v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.afceDevHistTuple I a v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hZ_all _ (hmem_dev i I a v (mem_filter.mp hv).1)]
      have hR : (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hZ_all _ (hmem_hon v (mem_filter.mp hv).1)]
      rw [← hL, ← hR]; exact h
    · rw [inst.objValue_eq_sum_honest μ]
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZ_all _ (hmem_hon v hv)]

/-- **Theorem (`th:AFCCE`)**: `inst` admits an AFCCE with objective value `≥ threshold` iff there
exists a support `S` of cardinality at most `|H_AFCCE| + 1` for which the AFCCE LP is feasible. -/
theorem th_AFCCE {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsAFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : Finset inst.game.PureProfile,
        S.card ≤ inst.game.relevantAFCCE.card + 1 ∧ inst.HasAFCCELP S := by
  classical
  let G := inst.game
  have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantAFCCE := fun v hv =>
    G.mem_relevantAFCCE_honest hv
  have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      ∀ v ∈ G.leaves, G.afcceDevHistTuple I v.1 ∈ G.relevantAFCCE := fun _ I _ hv =>
    G.mem_relevantAFCCE_dev I hv
  constructor
  · rintro ⟨μ, hAFCCE, hobj⟩
    obtain ⟨hμ, hdev⟩ := (G.isAFCCE_iff_unnormalized hG μ).mp hAFCCE
    obtain ⟨S, μ', hμ', hsupp_iff, hcard, hZeq⟩ := prop_cara G hμ G.relevantAFCCE
    have hsupp : ∀ σ, σ ∉ S → μ' σ = 0 := fun σ hσ =>
      not_not.mp fun hne => hσ ((hsupp_iff σ).mp hne)
    let Z : G.HistoryTuple → ℝ := fun h => ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h
    have hZ_S : ∀ h ∈ G.relevantAFCCE, Z h = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantAFCCE Z).mpr (fun _ _ => rfl)
    refine ⟨S, hcard, μ', Z, hμ', hsupp, hZ_S, ?_, ?_⟩
    · rw [inst.objValue_eq_sum_honest μ] at hobj
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZeq _ (hmem_hon v hv)]
    · intro i I a'
      have h := (G.afcce_ineq_eq hG μ I a').mp (hdev i I a')
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afcceDevHistTuple I v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.afcceDevHistTuple I v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [show Z (G.afcceDevHistTuple I v.1) = _ from
            (hZeq _ (hmem_dev i I v (mem_filter.mp hv).1)).symm]
      have hR : (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [show Z (G.honestHistTuple v.1) = _ from
            (hZeq _ (hmem_hon v (mem_filter.mp hv).1)).symm]
      rw [hL, hR]; exact h
  · rintro ⟨S, _, μ, Z, hμ, hsupp, hZ_S, hobj, hdev⟩
    have hZ_all : ∀ h ∈ G.relevantAFCCE, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h :=
      (prop_Zvar_best_payoff G hsupp G.relevantAFCCE Z).mp hZ_S
    refine ⟨μ, (G.isAFCCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a' => ?_⟩, ?_⟩
    · rw [ge_iff_le, G.afcce_ineq_eq hG μ I a']
      have h := hdev i I a'
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afcceDevHistTuple I v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.afcceDevHistTuple I v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hZ_all _ (hmem_dev i I v (mem_filter.mp hv).1)]
      have hR : (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)) =
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ σ, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hZ_all _ (hmem_hon v (mem_filter.mp hv).1)]
      rw [← hL, ← hR]; exact h
    · rw [inst.objValue_eq_sum_honest μ]
      refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_; rw [hZ_all _ (hmem_hon v hv)]

/-! ### 7. Eliminated-Variable Support-List LP Forms for Polytime LP Emission -/

/-- Correlated plan induced by a weight vector `x : Fin S.length → ℝ` on a list `S` of pure
profiles. -/
noncomputable def EFG.listPlan {G : EFG} (S : List G.PureProfile)
    (x : Fin S.length → ℝ) : G.PureProfile → ℝ := by
  classical exact fun σ => ∑ r : Fin S.length, if S[r] = σ then x r else 0

private theorem EFG.isMixedStrategy_listPlan {G : EFG} (S : List G.PureProfile)
    {x : Fin S.length → ℝ} (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∑ r, x r = 1) :
    IsMixedStrategy (G.listPlan S x) := by
  classical
  refine isMixedStrategy_iff.mpr ⟨fun σ => Finset.sum_nonneg fun r _ => ?_, ?_⟩
  · split_ifs
    · exact hx0 r
    · exact le_rfl
  · simp only [EFG.listPlan]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin S.length,
        (∑ σ : G.PureProfile, if S[r] = σ then x r else 0) = x r := fun r => by
      simp
    simp_rw [hinner]
    exact hx1

private theorem EFG.sum_listPlan_mul {G : EFG} (S : List G.PureProfile)
    (x : Fin S.length → ℝ) (F : G.PureProfile → ℝ) :
    ∑ σ : G.PureProfile, G.listPlan S x σ * F σ = ∑ r : Fin S.length, x r * F S[r] := by
  classical
  simp only [EFG.listPlan, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

private theorem EFG.exists_list_weights_of_finset {G : EFG}
    {S : Finset G.PureProfile} {μ : G.PureProfile → ℝ}
    (hμ : IsMixedStrategy μ) (hsupp : ∀ σ, σ ∉ S → μ σ = 0) :
    ∃ (L : List G.PureProfile) (x : Fin L.length → ℝ),
      L.length = S.card ∧ (∀ r, 0 ≤ x r) ∧ (∑ r, x r = 1) ∧ G.listPlan L x = μ := by
  classical
  let L := S.toList
  have hnodup : L.Nodup := Finset.nodup_toList S
  have hlen : L.length = S.card := Finset.length_toList S
  let x : Fin L.length → ℝ := fun r => μ L[r]
  have hplan : G.listPlan L x = μ := by
    funext σ
    simp only [EFG.listPlan]
    by_cases hσ : σ ∈ S
    · have hmemL : σ ∈ L := Finset.mem_toList.mpr hσ
      obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hmemL
      let r₀ : Fin L.length := ⟨k, hk⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, x, hLk]
      · intro r _ hr
        have hne : L[r.1] ≠ σ := by
          intro heq
          apply hr
          exact Fin.ext ((hnodup.getElem_inj_iff (i := r.1) (j := r₀.1)).mp (heq.trans hLk.symm))
        simp [hne]
      · intro h; exact absurd (mem_univ r₀) h
    · rw [hsupp σ hσ]
      apply Finset.sum_eq_zero
      intro r _
      have hne : L[r.1] ≠ σ := fun heq => hσ (Finset.mem_toList.mp (heq ▸ List.getElem_mem r.2))
      simp [hne]
  have hsum1 : ∑ r : Fin L.length, x r = 1 := by
    have h1 := G.sum_listPlan_mul L x (fun _ => (1 : ℝ))
    simp only [mul_one, hplan, hμ.sum_eq_one] at h1
    exact h1.symm
  exact ⟨L, x, hlen, fun r => hμ.nonneg L[r], hsum1, hplan⟩

/-- Eliminated-variable support-list LP for **EFCE**: only `x : Fin S.length → ℝ` and
`θ : ∀ i I a, G.InfoSet i → ℝ` (no `Z_h`, `U_i`, or `θ_h` variables). -/
@[expose] def EFGInstance.HasEFCELPList (inst : EFGInstance)
    (S : List inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (x : Fin S.length → ℝ)
    (θ : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i), G.Actions i I → G.InfoSet i → ℝ),
    (∀ r, 0 ≤ x r) ∧
    (∑ r : Fin S.length, x r = 1) ∧
    (inst.threshold : ℝ) ≤ ∑ r : Fin S.length, x r * inst.pureObjValue S[r] ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      (∀ (I' : G.InfoSet i), G.infoSetLe i I I' → ∀ (a' : G.Actions i I'),
        (∑ v ∈ G.leaves.filter (fun v =>
            G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.efceDevHistTuple I a v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i =>
            G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          θ i I a J) ≤ θ i I a I') ∧
      θ i I a I ≤
        ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r * G.indNode S[r] v.1))

/-- Eliminated-variable support-list LP for **EFCCE**. -/
@[expose] def EFGInstance.HasEFCCELPList (inst : EFGInstance)
    (S : List inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (x : Fin S.length → ℝ)
    (θ : ∀ (i : Fin G.numPlayers), G.InfoSet i → G.InfoSet i → ℝ),
    (∀ r, 0 ≤ x r) ∧
    (∑ r : Fin S.length, x r = 1) ∧
    (inst.threshold : ℝ) ≤ ∑ r : Fin S.length, x r * inst.pureObjValue S[r] ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      (∀ (I' : G.InfoSet i), G.infoSetLe i I I' → ∀ (a' : G.Actions i I'),
        (∑ v ∈ G.leaves.filter (fun v =>
            G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.efcceDevHistTuple I v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i =>
            G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          θ i I J) ≤ θ i I I') ∧
      θ i I I ≤
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r * G.indNode S[r] v.1))

/-- Eliminated-variable support-list LP for **NFCCE**. -/
@[expose] def EFGInstance.HasNFCCELPList (inst : EFGInstance)
    (S : List inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (x : Fin S.length → ℝ)
    (θ : ∀ (i : Fin G.numPlayers), G.InfoSet i → ℝ),
    (∀ r, 0 ≤ x r) ∧
    (∑ r : Fin S.length, x r = 1) ∧
    (inst.threshold : ℝ) ≤ ∑ r : Fin S.length, x r * inst.pureObjValue S[r] ∧
    (∀ i : Fin G.numPlayers,
      (∀ (I' : G.InfoSet i) (a' : G.Actions i I'),
        (∑ v ∈ G.leaves.filter (fun v =>
            G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.nfcceDevHistTuple i v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i =>
            G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          θ i J) ≤ θ i I') ∧
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
        (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.nfcceDevHistTuple i v.1))) +
      (∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = []), θ i J) ≤
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indNode S[r] v.1))

/-- Eliminated-variable support-list LP for **AFCE** (zero DP variables!). -/
@[expose] def EFGInstance.HasAFCELPList (inst : EFGInstance)
    (S : List inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ x : Fin S.length → ℝ,
    (∀ r, 0 ≤ x r) ∧
    (∑ r : Fin S.length, x r = 1) ∧
    (inst.threshold : ℝ) ≤ ∑ r : Fin S.length, x r * inst.pureObjValue S[r] ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a a' : G.Actions i I),
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.afceDevHistTuple I a v.1))) ≤
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indNode S[r] v.1)))

/-- Eliminated-variable support-list LP for **AFCCE** (zero DP variables!). -/
@[expose] def EFGInstance.HasAFCCELPList (inst : EFGInstance)
    (S : List inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ x : Fin S.length → ℝ,
    (∀ r, 0 ≤ x r) ∧
    (∑ r : Fin S.length, x r = 1) ∧
    (inst.threshold : ℝ) ≤ ∑ r : Fin S.length, x r * inst.pureObjValue S[r] ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a' : G.Actions i I),
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indHistoryTuple S[r] (G.afcceDevHistTuple I v.1))) ≤
      (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r * G.indNode S[r] v.1)))

private theorem objValue_ge_of_honest_Z {inst : EFGInstance}
    {L : List inst.game.PureProfile} {x : Fin L.length → ℝ}
    {μ : inst.game.PureProfile → ℝ} {Z : inst.game.HistoryTuple → ℝ}
    (hplan : inst.game.listPlan L x = μ)
    (hZ_hon : ∀ v ∈ inst.game.leaves,
      Z (inst.game.honestHistTuple v.1) =
        ∑ r : Fin L.length, x r * inst.game.indHistoryTuple L[r] (inst.game.honestHistTuple v.1))
    (hobj : (inst.threshold : ℝ) ≤
      ∑ i : Fin inst.game.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ inst.game.leaves, (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
          Z (inst.game.honestHistTuple v.1)) :
    (inst.threshold : ℝ) ≤ ∑ r : Fin L.length, x r * inst.pureObjValue L[r] := by
  rw [← inst.game.sum_listPlan_mul L x inst.pureObjValue, hplan,
    ← inst.objValue_eq_sum_pureObjValue, inst.objValue_eq_sum_honest]
  refine hobj.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1; refine Finset.sum_congr rfl fun v hv => ?_
  rw [hZ_hon v hv,
    ← inst.game.sum_listPlan_mul (F := fun σ =>
      inst.game.indHistoryTuple σ (inst.game.honestHistTuple v.1)), hplan]

private theorem le_sum_indNode_of_honest_Z {G : EFG} {L : List G.PureProfile}
    {x : Fin L.length → ℝ} {Z : G.HistoryTuple → ℝ} {i : Fin G.numPlayers}
    {S : Finset (Fin G.nodes.length)} {lhs : ℝ}
    (hS : ∀ v ∈ S, v ∈ G.leaves)
    (hZ_hon : ∀ v ∈ G.leaves,
      Z (G.honestHistTuple v.1) =
        ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] (G.honestHistTuple v.1))
    (hle : lhs ≤ ∑ v ∈ S, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      Z (G.honestHistTuple v.1)) :
    lhs ≤ ∑ v ∈ S, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      (∑ r : Fin L.length, x r * G.indNode L[r] v.1) := by
  refine hle.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
  rw [hZ_hon v (hS v hv)]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [G.indHistoryTuple_honestHistTuple]

/-- Support-list LP equivalence for **EFCE**. -/
theorem EFGInstance.hasEFCELPList_iff {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsEFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : List inst.game.PureProfile,
        S.length ≤ inst.game.nodes.length * (inst.game.nodes.length + 1) + 1 ∧
        inst.HasEFCELPList S := by
  classical
  let G := inst.game
  constructor
  · intro h
    obtain ⟨S, hScard, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩ := (th_EFCE hG).mp h
    obtain ⟨L, x, hLlen, hx0, hx1, hplan⟩ := G.exists_list_weights_of_finset hμ hsupp
    have hZ_all : ∀ h ∈ G.relevantEFCE,
        Z h = ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] h := by
      intro h hh
      rw [(prop_Zvar_best_payoff G hsupp G.relevantEFCE Z).mp hZ_S h hh, ← hplan,
        G.sum_listPlan_mul]
    have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantEFCE := fun v hv =>
      G.mem_relevantEFCE_honest hv
    have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
        ∀ v ∈ G.leaves, G.efceDevHistTuple I a v.1 ∈ G.relevantEFCE := fun _ I a _ hv =>
      G.mem_relevantEFCE_dev I a hv
    refine ⟨L, hLlen.trans_le (hScard.trans (Nat.add_le_add_right (G.relevantEFCE_card_le hG) 1)),
      x, θ_I, hx0, hx1, objValue_ge_of_honest_Z hplan (fun v hv => hZ_all _ (hmem_hon v hv)) hobj,
      fun i I a => ⟨fun I' hle a' => ?_, ?_⟩⟩
    · obtain ⟨h1, h2, _⟩ := hdp i I a
      have hmem_h := G.infoSetHistory_append_mem_optHistSet hG (I₀ := some I) hle a'
      have hle' := h2 I' hle a'
      rw [h1 _ hmem_h] at hle'
      refine (le_of_eq ?_).trans hle'
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_
      rw [hZ_all _ (hmem_dev i I a v (mem_filter.mp hv).1)]
    · obtain ⟨_, _, h3⟩ := hdp i I a
      exact le_sum_indNode_of_honest_Z (fun _ hv => (mem_filter.mp hv).1)
        (fun v hv => hZ_all _ (hmem_hon v hv)) h3
  · rintro ⟨L, _, x, θ_I, hx0, hx1, hobj, hdp⟩
    let μ := G.listPlan L x
    have hμ : IsMixedStrategy μ := G.isMixedStrategy_listPlan L hx0 hx1
    refine ⟨μ, (G.isEFCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a => ?_⟩, ?_⟩
    · rw [G.efce_dp_iff hG μ i I a]
      let θ_h : List (ℕ × ℕ) → ℝ := fun h =>
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ σ, μ σ * G.indHistoryTuple σ (G.efceDevHistTuple I a v.1))) +
        ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I i I a J
      refine ⟨θ_h, θ_I i I a, fun _ _ => rfl, fun I' hle a' => ?_, ?_⟩
      · have h := (hdp i I a).1 I' hle a'
        simp only [θ_h, μ, G.sum_listPlan_mul]; exact h
      · have h := (hdp i I a).2
        simp only [μ, G.sum_listPlan_mul, G.indHistoryTuple_honestHistTuple]; exact h
    · rw [inst.objValue_eq_sum_pureObjValue, G.sum_listPlan_mul]
      exact hobj

/-- Support-list LP equivalence for **EFCCE**. -/
theorem EFGInstance.hasEFCCELPList_iff {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsEFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : List inst.game.PureProfile,
        S.length ≤ inst.game.nodes.length * (inst.game.nodes.length + 1) + 1 ∧
        inst.HasEFCCELPList S := by
  classical
  let G := inst.game
  constructor
  · intro h
    obtain ⟨S, hScard, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩ := (th_EFCCE hG).mp h
    obtain ⟨L, x, hLlen, hx0, hx1, hplan⟩ := G.exists_list_weights_of_finset hμ hsupp
    have hZ_all : ∀ h ∈ G.relevantEFCCE,
        Z h = ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] h := fun h hh => by
      rw [(prop_Zvar_best_payoff G hsupp G.relevantEFCCE Z).mp hZ_S h hh, ← hplan,
        G.sum_listPlan_mul]
    have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantEFCCE := fun v hv =>
      G.mem_relevantEFCCE_honest hv
    have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
        ∀ v ∈ G.leaves, G.efcceDevHistTuple I v.1 ∈ G.relevantEFCCE := fun _ I _ hv =>
      G.mem_relevantEFCCE_dev I hv
    refine ⟨L, hLlen.trans_le (hScard.trans (Nat.add_le_add_right (G.relevantEFCCE_card_le hG) 1)),
      x, θ_I, hx0, hx1, objValue_ge_of_honest_Z hplan (fun v hv => hZ_all _ (hmem_hon v hv)) hobj,
      fun i I => ⟨fun I' hle a' => ?_, ?_⟩⟩
    · obtain ⟨h1, h2, _⟩ := hdp i I
      have hmem_h := G.infoSetHistory_append_mem_optHistSet hG (I₀ := some I) hle a'
      have hle' := h2 I' hle a'
      rw [h1 _ hmem_h] at hle'
      refine (le_of_eq ?_).trans hle'
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_
      rw [hZ_all _ (hmem_dev i I v (mem_filter.mp hv).1)]
    · obtain ⟨_, _, h3⟩ := hdp i I
      exact le_sum_indNode_of_honest_Z (fun _ hv => (mem_filter.mp hv).1)
        (fun v hv => hZ_all _ (hmem_hon v hv)) h3
  · rintro ⟨L, _, x, θ_I, hx0, hx1, hobj, hdp⟩
    let μ := G.listPlan L x
    have hμ : IsMixedStrategy μ := G.isMixedStrategy_listPlan L hx0 hx1
    refine ⟨μ, (G.isEFCCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I => ?_⟩, ?_⟩
    · rw [G.efcce_dp_iff hG μ i I]
      let θ_h : List (ℕ × ℕ) → ℝ := fun h =>
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ σ, μ σ * G.indHistoryTuple σ (G.efcceDevHistTuple I v.1))) +
        ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I i I J
      refine ⟨θ_h, θ_I i I, fun _ _ => rfl, fun I' hle a' => ?_, ?_⟩
      · have h := (hdp i I).1 I' hle a'
        simp only [θ_h, μ, G.sum_listPlan_mul]; exact h
      · have h := (hdp i I).2
        simp only [μ, G.sum_listPlan_mul, G.indHistoryTuple_honestHistTuple]; exact h
    · rw [inst.objValue_eq_sum_pureObjValue, G.sum_listPlan_mul]
      exact hobj

/-- Support-list LP equivalence for **NFCCE**. -/
theorem EFGInstance.hasNFCCELPList_iff {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsNFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : List inst.game.PureProfile,
        S.length ≤ inst.game.nodes.length * (inst.game.numPlayers + 1) + 1 ∧
        inst.HasNFCCELPList S := by
  classical
  let G := inst.game
  constructor
  · intro h
    obtain ⟨S, hScard, μ, Z, θ_h, θ_I, hμ, hsupp, hZ_S, hobj, hdp⟩ := (th_NFCCE hG).mp h
    obtain ⟨L, x, hLlen, hx0, hx1, hplan⟩ := G.exists_list_weights_of_finset hμ hsupp
    have hZ_all : ∀ h ∈ G.relevantNFCCE,
        Z h = ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] h := fun h hh => by
      rw [(prop_Zvar_best_payoff G hsupp G.relevantNFCCE Z).mp hZ_S h hh, ← hplan,
        G.sum_listPlan_mul]
    have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantNFCCE := fun v hv =>
      G.mem_relevantNFCCE_honest hv
    have hmem_dev : ∀ (i : Fin G.numPlayers),
        ∀ v ∈ G.leaves, G.nfcceDevHistTuple i v.1 ∈ G.relevantNFCCE := fun i _ hv =>
      G.mem_relevantNFCCE_dev i hv
    refine ⟨L, hLlen.trans_le (hScard.trans (Nat.add_le_add_right G.relevantNFCCE_card_le 1)),
      x, θ_I, hx0, hx1, objValue_ge_of_honest_Z hplan (fun v hv => hZ_all _ (hmem_hon v hv)) hobj,
      fun i => ⟨fun I' a' => ?_, ?_⟩⟩
    · obtain ⟨h1, h2, _⟩ := hdp i
      have hmem_h := G.infoSetHistory_append_mem_optHistSet hG (I₀ := none) trivial a'
      have hle' := h2 I' a'
      rw [h1 _ hmem_h] at hle'
      refine (le_of_eq ?_).trans hle'
      congr 1; refine Finset.sum_congr rfl fun v hv => ?_
      rw [hZ_all _ (hmem_dev i v (mem_filter.mp hv).1)]
    · obtain ⟨h1, _, h3⟩ := hdp i
      have hnil : ([] : List (ℕ × ℕ)) ∈ G.optHistSet (i := i) none :=
        G.mem_optHistSet_none_iff.mpr
          ⟨⟨0, List.length_pos_of_ne_nil hG.1.1⟩, by simp [EFG.playerHistory_eq, G.rootPath_zero]⟩
      rw [h1 [] hnil] at h3
      have hL_eq : (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin L.length, x r * G.indHistoryTuple L[r] (G.nfcceDevHistTuple i v.1))) =
          ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              Z (G.nfcceDevHistTuple i v.1) :=
        Finset.sum_congr rfl fun v hv => by rw [hZ_all _ (hmem_dev i v (mem_filter.mp hv).1)]
      rw [hL_eq]
      exact le_sum_indNode_of_honest_Z (fun _ hv => hv) (fun v hv => hZ_all _ (hmem_hon v hv)) h3
  · rintro ⟨L, _, x, θ_I, hx0, hx1, hobj, hdp⟩
    let μ := G.listPlan L x
    have hμ : IsMixedStrategy μ := G.isMixedStrategy_listPlan L hx0 hx1
    refine ⟨μ, ⟨hμ, fun i => ?_⟩, ?_⟩
    · rw [G.nfcce_dp_iff hG μ i]
      let θ_h : List (ℕ × ℕ) → ℝ := fun h =>
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ σ, μ σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1))) +
        ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I i J
      refine ⟨θ_h, θ_I i, fun _ _ => rfl, fun I' a' => ?_, ?_⟩
      · have h := (hdp i).1 I' a'
        simp only [θ_h, μ, G.sum_listPlan_mul]; exact h
      · have h := (hdp i).2
        simp only [θ_h, μ, G.sum_listPlan_mul, G.indHistoryTuple_honestHistTuple]; exact h
    · rw [inst.objValue_eq_sum_pureObjValue, G.sum_listPlan_mul]
      exact hobj

/-- Support-list LP equivalence for **AFCE**. -/
theorem EFGInstance.hasAFCELPList_iff {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsAFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : List inst.game.PureProfile,
        S.length ≤ inst.game.nodes.length * (inst.game.nodes.length + 1) + 1 ∧
        inst.HasAFCELPList S := by
  classical
  let G := inst.game
  constructor
  · intro h
    obtain ⟨S, hScard, μ, Z, hμ, hsupp, hZ_S, hobj, hdev⟩ := (th_AFCE hG).mp h
    obtain ⟨L, x, hLlen, hx0, hx1, hplan⟩ := G.exists_list_weights_of_finset hμ hsupp
    have hZ_all : ∀ h ∈ G.relevantAFCE,
        Z h = ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] h := fun h hh => by
      rw [(prop_Zvar_best_payoff G hsupp G.relevantAFCE Z).mp hZ_S h hh, ← hplan,
        G.sum_listPlan_mul]
    have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantAFCE := fun v hv =>
      G.mem_relevantAFCE_honest hv
    have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
        ∀ v ∈ G.leaves, G.afceDevHistTuple I a v.1 ∈ G.relevantAFCE := fun _ I a _ hv =>
      G.mem_relevantAFCE_dev I a hv
    refine ⟨L, hLlen.trans_le (hScard.trans (Nat.add_le_add_right (G.relevantAFCE_card_le hG) 1)),
      x, hx0, hx1, objValue_ge_of_honest_Z hplan (fun v hv => hZ_all _ (hmem_hon v hv)) hobj,
      fun i I a a' => ?_⟩
    · have h1 := hdev i I a a'
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin L.length, x r * G.indHistoryTuple L[r] (G.afceDevHistTuple I a v.1))) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              Z (G.afceDevHistTuple I a v.1) :=
        Finset.sum_congr rfl fun v hv => by rw [hZ_all _ (hmem_dev i I a v (mem_filter.mp hv).1)]
      rw [hL]
      exact le_sum_indNode_of_honest_Z (fun _ hv => (mem_filter.mp hv).1)
        (fun v hv => hZ_all _ (hmem_hon v hv)) h1
  · rintro ⟨L, _, x, hx0, hx1, hobj, hdev⟩
    let μ := G.listPlan L x
    have hμ : IsMixedStrategy μ := G.isMixedStrategy_listPlan L hx0 hx1
    refine ⟨μ, (G.isAFCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a a' => ?_⟩, ?_⟩
    · rw [ge_iff_le, G.afce_ineq_eq hG μ I a a']
      have h := hdev i I a a'
      simp only [μ, G.sum_listPlan_mul, G.indHistoryTuple_honestHistTuple]; exact h
    · rw [inst.objValue_eq_sum_pureObjValue, G.sum_listPlan_mul]
      exact hobj

/-- Support-list LP equivalence for **AFCCE**. -/
theorem EFGInstance.hasAFCCELPList_iff {inst : EFGInstance} (hG : inst.game.Valid) :
    (∃ μ, inst.game.IsAFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ) ↔
      ∃ S : List inst.game.PureProfile,
        S.length ≤ inst.game.nodes.length * (inst.game.nodes.length + 1) + 1 ∧
        inst.HasAFCCELPList S := by
  classical
  let G := inst.game
  constructor
  · intro h
    obtain ⟨S, hScard, μ, Z, hμ, hsupp, hZ_S, hobj, hdev⟩ := (th_AFCCE hG).mp h
    obtain ⟨L, x, hLlen, hx0, hx1, hplan⟩ := G.exists_list_weights_of_finset hμ hsupp
    have hZ_all : ∀ h ∈ G.relevantAFCCE,
        Z h = ∑ r : Fin L.length, x r * G.indHistoryTuple L[r] h := fun h hh => by
      rw [(prop_Zvar_best_payoff G hsupp G.relevantAFCCE Z).mp hZ_S h hh, ← hplan,
        G.sum_listPlan_mul]
    have hmem_hon : ∀ v ∈ G.leaves, G.honestHistTuple v.1 ∈ G.relevantAFCCE := fun v hv =>
      G.mem_relevantAFCCE_honest hv
    have hmem_dev : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
        ∀ v ∈ G.leaves, G.afcceDevHistTuple I v.1 ∈ G.relevantAFCCE := fun _ I _ hv =>
      G.mem_relevantAFCCE_dev I hv
    refine ⟨L, hLlen.trans_le (hScard.trans (Nat.add_le_add_right (G.relevantAFCCE_card_le hG) 1)),
      x, hx0, hx1, objValue_ge_of_honest_Z hplan (fun v hv => hZ_all _ (hmem_hon v hv)) hobj,
      fun i I a' => ?_⟩
    · have h1 := hdev i I a'
      have hL : (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin L.length, x r * G.indHistoryTuple L[r] (G.afcceDevHistTuple I v.1))) =
          ∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              Z (G.afcceDevHistTuple I v.1) :=
        Finset.sum_congr rfl fun v hv => by rw [hZ_all _ (hmem_dev i I v (mem_filter.mp hv).1)]
      rw [hL]
      exact le_sum_indNode_of_honest_Z (fun _ hv => (mem_filter.mp hv).1)
        (fun v hv => hZ_all _ (hmem_hon v hv)) h1
  · rintro ⟨L, _, x, hx0, hx1, hobj, hdev⟩
    let μ := G.listPlan L x
    have hμ : IsMixedStrategy μ := G.isMixedStrategy_listPlan L hx0 hx1
    refine ⟨μ, (G.isAFCCE_iff_unnormalized hG μ).mpr ⟨hμ, fun i I a' => ?_⟩, ?_⟩
    · rw [ge_iff_le, G.afcce_ineq_eq hG μ I a']
      have h := hdev i I a'
      simp only [μ, G.sum_listPlan_mul, G.indHistoryTuple_honestHistTuple]; exact h
    · rw [inst.objValue_eq_sum_pureObjValue, G.sum_listPlan_mul]
      exact hobj

end Papers.arxiv_2507_11509
