module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01536.Protocol
public import Papers.arxiv_2510_01536.PartialSyncSafety
public import Papers.arxiv_2510_01536.SyncSafety
public import Papers.arxiv_2510_01536.Liveness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QScale Combined Guarantees & Non-Degenerate Joint-Hypothesis Witnesses

This module combines the four main guarantees of QScale (`arXiv:2510.01536`, Section 1,
`main.tex:164-178`) into a single headline theorem (`qscale_main_guarantees`) and constructs
explicit, unconditional, non-degenerate joint-hypothesis witnesses on intended-domain systems
(`Fin 10`, `Fin 100`, and `n = 500` moderate-scale parameters) verifying that every headline
theorem in this package is non-vacuously satisfiable.

## Main definitions

* `Papers.arxiv_2510_01536.pairingBlockHash`: explicit collision-resistant (injective) block hash
  on `Block ℕ ℕ` constructed via `Nat.pair`.

## Main results

* `Papers.arxiv_2510_01536.qscale_main_guarantees`: Section 1 combined theorem assembling
  expected message complexity (`O(n)` per epoch, `O(κn)` per block, `O(√n)` leader load, `O(κ)`
  amortized per process), partial-synchrony safety (`thm_psync_safety_of_conflicting_chains`),
  synchrony safety (`thm_sync_safety_stages`), and asymptotic probability-`1` liveness
  (`thm_asymptotic_liveness_prob_one`).
* `Papers.arxiv_2510_01536.witness_qscale_main_guarantees`: concrete `Fin 100` (`f = 20`, `κ = 3`)
  joint-hypothesis instantiation of `qscale_main_guarantees`.
* `Papers.arxiv_2510_01536.witness_committed_and_conflicting_chains_psync`: concrete
  non-degenerate `Fin 10` witness (`f = 2`, `κ = 3`) simultaneously instantiating
  `IsCommittedLedger`, `ConflictingCertifiedChains`, `HonestVotingDiscipline`, and
  `thm_psync_safety_of_conflicting_chains`.
* `Papers.arxiv_2510_01536.witness_cor_psync_safety_moderate_scale`: concrete moderate-scale
  `n = 500, f = 75, κ = 5` witness for `cor_psync_safety`.
* `Papers.arxiv_2510_01536.witness_sync_safety`: concrete mixed-mode `Fin 10` witness (`f = 3`,
  `κ = 4`) exercising both `byzantineOnly` and `correctPropagates` stages in
  `thm_sync_safety_stages`.
* `Papers.arxiv_2510_01536.witness_liveness_asymptotic` and
  `Papers.arxiv_2510_01536.witness_liveness_general_chi_rounds`: concrete `Fin 100` witnesses
  (`|C| = 80 > 50`, `pSample = 1/2 ≥ 2/√100`, `κ = 3`) instantiating `cor_percentage`,
  `cor_liveness_5`, `thm_liveness_exact_prop`, `thm_asymptotic_liveness_prob_one`, and
  `thm_liveness_general_chi_rounds`.
-/

public section

namespace Papers.arxiv_2510_01536

open unitInterval

/-! ### Section 1 Combined Headline Theorem (`main.tex:164-178`) -/

/-- **Combined QScale Main Guarantees (Section 1, `main.tex:164-178`)**:
on a finite process set `P` (`n = |P| > 0`) with Byzantine fault bound `f`, honest set `C`
(`|C| > n / 2`), initial propagation holder set `H₀` (`1 ≤ |H₀|`), protocol probabilities
`pSample, pVote, pProp : I`, and security parameter `κ`:

1. **Message Complexity (Section 3.3)**: when `pSample ≤ cS / √n`, `pVote ≤ cV`, `pProp ≤ cP / n`,
   per-epoch messages are `≤ (cS + cS^2 + cV + 3 * cP) * n`, per-block messages are
   `≤ (cS + cS^2 + cV + 3 * cP) * (κ * n)`, leader messages are
   `≤ (cS + 1 + 3 * cP) * √n`, and amortized per-block per-process messages are
   `≤ (cS + 1 + 3 * cP) * κ`.
2. **Partial-Synchrony Safety (Theorem 3)**: for any conflicting `κ`-block chains under
   collision-resistant `H` and `HonestVotingDiscipline`, there exist `κ - 1` aligned pairs whose
   joint dual-QC probability is bounded by `2^(κ - 1) * (psyncSafetyBound n f pVote δ)^(κ - 1)`.
3. **Synchrony Safety (Appendix F)**: for any `κ - 1` independent valid stage modes, the joint
   failure probability is bounded by
   `∏ m : Fin (κ - 1), max (syncByzBound f pVote q) ((n - 1) / (3 * (m.1 + 1) * pProp))`.
4. **Asymptotic Probability-`1` Liveness (Theorem 5)**: when `2 / √n ≤ pSample` and both
   quorum-certificate factors are strictly positive, the single-window commitment probability
   `windowProb` is strictly positive and the probability of committing within `M` independent
   disjoint honest-leader windows converges to `1` as `M → ∞`. -/
theorem qscale_main_guarantees {P Tx Hash : Type*} [Fintype P] [DecidableEq P]
    {f κ : ℕ} {C H₀ : Finset P}
    (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ)) (hH₀ : 1 ≤ H₀.card)
    {pSample pVote pProp : I}
    (hpSampleLow : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) (hpPropPos : 0 < (pProp : ℝ))
    {cS cV cP : ℝ} (hcS0 : 0 ≤ cS) (hcP0 : 0 ≤ cP)
    (hpSUp : (pSample : ℝ) ≤ cS / Real.sqrt (Fintype.card P : ℝ))
    (hpVUp : (pVote : ℝ) ≤ cV) (hpPUp : (pProp : ℝ) ≤ cP / (Fintype.card P : ℝ))
    {qPsync δ qSync : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * qPsync / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1)
    (hSyncPos : 0 < (f : ℝ) * (pVote : ℝ)) (hqSync : (f : ℝ) * (pVote : ℝ) ≤ qSync)
    (hs₁ : 0 < 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)))
    (hs₂ : 0 < 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) :
    (epochExpectedMessages (Fintype.card P) pSample pVote pProp ≤
        (cS + cS ^ 2 + cV + 3 * cP) * (Fintype.card P : ℝ) ∧
      perBlockExpectedMessages κ (Fintype.card P) pSample pVote pProp ≤
        (cS + cS ^ 2 + cV + 3 * cP) * ((κ : ℝ) * (Fintype.card P : ℝ)) ∧
      leaderExpectedMessages (Fintype.card P) pSample pVote pProp ≤
        (cS + 1 + 3 * cP) * Real.sqrt (Fintype.card P : ℝ) ∧
      amortizedPerProcessMessages κ (Fintype.card P) pSample pVote pProp ≤
        (cS + 1 + 3 * cP) * (κ : ℝ)) ∧
    (∀ {H : Block Tx Hash → Hash}, Function.Injective H →
      ∀ {F : Finset P}, F.card ≤ f →
      ∀ {chain₁ chain₂ : List (Block Tx Hash)},
        ConflictingCertifiedChains H κ chain₁ chain₂ →
      ∀ {voters : Block Tx Hash → Finset P},
        HonestVotingDiscipline H F voters →
      ∃ (idx₁ idx₂ : Fin (κ - 1) → ℕ)
        (h₁ : ∀ m, idx₁ m < chain₁.length) (h₂ : ∀ m, idx₂ m < chain₂.length),
        StrictMono idx₁ ∧ StrictMono idx₂ ∧
        let candDists : Fin (κ - 1) → PMF (Finset P × Finset P) :=
          fun m => PMF.pure (voters (chain₁[idx₁ m]'(h₁ m)), voters (chain₂[idx₂ m]'(h₂ m)))
        ((multiPairDualVoteDist κ candDists pVote).toOuterMeasure
          {ω | ∀ m : Fin (κ - 1),
            qPsync ≤ ((ω m).2.2.1.1 : ℝ) ∧ qPsync ≤ ((ω m).2.2.2.1 : ℝ)}).toReal ≤
        (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) ^ (κ - 1)) ∧
    (∀ (modes : Fin (κ - 1) → SyncStageMode P), (∀ m, (modes m).Valid f) →
      ((Cslib.Probability.PMF.pi fun m : Fin (κ - 1) =>
          syncStageOutcome pVote pProp qSync (m.1 + 2) (modes m)).toOuterMeasure
          {ω | ∀ m : Fin (κ - 1), ω m = true}).toReal ≤
        ∏ m : Fin (κ - 1),
          max (syncByzBound f (pVote : ℝ) qSync)
            (((Fintype.card P - 1 : ℕ) : ℝ) /
              (3 * ((m.1 + 1 : ℕ) : ℝ) * (pProp : ℝ)))) ∧
    (let windowProb : ℝ :=
        ((livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
          {ω | ∀ m : Fin κ, ω m = true}).toReal;
      0 < windowProb ∧
      (∀ M : ℕ,
        1 - (1 - windowProb) ^ M ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin M =>
              livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
            {W | ∃ w : Fin M, ∀ m : Fin κ, W w m = true}).toReal) ∧
      Filter.Tendsto
        (fun M : ℕ =>
          ((Cslib.Probability.PMF.pi fun _ : Fin M =>
              livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
            {W | ∃ w : Fin M, ∀ m : Fin κ, W w m = true}).toReal)
        Filter.atTop (nhds 1)) := by
  have hn1 : 1 ≤ Fintype.card P := hn
  have hμPsync : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ) := by
    have hnf : (0 : ℝ) < ((Fintype.card P + f : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card P + f)
    exact mul_pos hnf hpVotePos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact epochExpectedMessages_le hn1 pSample.2.1 hcS0 hpSUp hpVUp hpPUp
  · exact perBlockExpectedMessages_le hn1 pSample.2.1 hcS0 hpSUp hpVUp hpPUp
  · exact leaderExpectedMessages_le hn1 hcP0 hpSUp pVote.2.2 hpPUp
  · exact amortizedPerProcessMessages_le hn1 hcS0 hpSUp pVote.2.2 hpPUp
  · intro H hH F hF chain₁ chain₂ hconf voters hdisc
    exact thm_psync_safety_of_conflicting_chains hH hF hconf hdisc pVote hμPsync hδ0 hδLe
  · intro modes hvalid
    exact thm_sync_safety_stages modes hvalid hpPropPos hSyncPos hqSync
  · exact thm_asymptotic_liveness_prob_one hn hC hH₀ hpSampleLow hpVotePos hpPropPos hs₁ hs₂ κ

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Collision-resistant pairing hash on `Block ℕ ℕ` used for concrete chain witnesses. -/
def pairingBlockHash (b : Block ℕ ℕ) : ℕ :=
  Nat.pair (Nat.pair b.epoch b.txs) (Nat.pair b.parentHash b.height)

/-- `pairingBlockHash` is injective (collision-resistant). -/
theorem pairingBlockHash_injective : Function.Injective pairingBlockHash := by
  intro b₁ b₂ h
  unfold pairingBlockHash at h
  have h1 := (Nat.pair_eq_pair.mp h).1
  have h2 := (Nat.pair_eq_pair.mp h).2
  ext
  · exact (Nat.pair_eq_pair.mp h1).1
  · exact (Nat.pair_eq_pair.mp h1).2
  · exact (Nat.pair_eq_pair.mp h2).1
  · exact (Nat.pair_eq_pair.mp h2).2

/-- Concrete non-degenerate `Fin 100` (`f = 20`, `κ = 3`, `|C| = 80`) joint-hypothesis witness
instantiating `qscale_main_guarantees` with all four guarantees active simultaneously. -/
theorem witness_qscale_main_guarantees :
    let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
    let H₀ : Finset (Fin 100) := {0}
    let pSample : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let pProp : I := ⟨1 / 5, by norm_num, by norm_num⟩
    (epochExpectedMessages (Fintype.card (Fin 100)) pSample pVote pProp ≤
        (5 + 5 ^ 2 + 1 + 3 * 20) * (Fintype.card (Fin 100) : ℝ)) ∧
    (0 < ((livenessMultiEpochDist 3 C H₀ 3 pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin 3, ω m = true}).toReal) := by
  dsimp only
  let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
  let H₀ : Finset (Fin 100) := {0}
  let pSample : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let pProp : I := ⟨1 / 5, by norm_num, by norm_num⟩
  have hCcard : C.card = 80 := by decide
  have hC : (Fintype.card (Fin 100) : ℝ) / 2 < (C.card : ℝ) := by rw [hCcard]; norm_num
  have hH₀ : 1 ≤ H₀.card := by decide
  have hsqrt : Real.sqrt (Fintype.card (Fin 100) : ℝ) = 10 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hpLow : 2 / Real.sqrt (Fintype.card (Fin 100) : ℝ) ≤ (pSample : ℝ) := by
    rw [hsqrt]; norm_num [pSample]
  have hpSUp : (pSample : ℝ) ≤ 5 / Real.sqrt (Fintype.card (Fin 100) : ℝ) := by
    rw [hsqrt]; norm_num [pSample]
  have hpVUp : (pVote : ℝ) ≤ 1 := by norm_num [pVote]
  have hpPUp : (pProp : ℝ) ≤ 20 / (Fintype.card (Fin 100) : ℝ) := by norm_num [pProp]
  have hδLe : (1 / 2 : ℝ) ≤
      2 * (45 : ℝ) / (((Fintype.card (Fin 100) + 20 : ℕ) : ℝ) * (pVote : ℝ)) - 1 := by
    norm_num [pVote]
  have hs₁ : 0 < 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)) := by rw [hCcard]; norm_num [pVote]
  have hs₂ : 0 < 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)) := by
    rw [hCcard]; norm_num [pSample]
  have hmain := qscale_main_guarantees (P := Fin 100) (Tx := ℕ) (Hash := ℕ) (f := 20) (κ := 3)
    (C := C) (H₀ := H₀) (by decide) hC hH₀ hpLow (by norm_num [pVote]) (by norm_num [pProp])
    (cS := 5) (cV := 1) (cP := 20) (by norm_num) (by norm_num) hpSUp hpVUp hpPUp
    (qPsync := 45) (δ := 1 / 2) (qSync := 15) (by norm_num) hδLe
    (by norm_num [pVote]) (by norm_num [pVote]) hs₁ hs₂
  exact ⟨hmain.1.1, hmain.2.2.2.1⟩

/-- Concrete non-degenerate `Fin 10` witness (`f = 2`, `κ = 3`, `F = {0, 1}`) simultaneously
inhabiting `IsCommittedLedger`, `ConflictingCertifiedChains`, `HonestVotingDiscipline`, and the
end-to-end conclusion of `thm_psync_safety_of_conflicting_chains` with slack `δ = 2 / 3`. -/
theorem witness_committed_and_conflicting_chains_psync :
    let genesis : Block ℕ ℕ := ⟨0, 0, 0, 0⟩
    let b10 : Block ℕ ℕ := ⟨1, 1, pairingBlockHash genesis, 1⟩
    let b11 : Block ℕ ℕ := ⟨2, 1, pairingBlockHash b10, 2⟩
    let b12 : Block ℕ ℕ := ⟨3, 1, pairingBlockHash b11, 3⟩
    let b20 : Block ℕ ℕ := ⟨1, 2, pairingBlockHash genesis, 1⟩
    let b21 : Block ℕ ℕ := ⟨2, 2, pairingBlockHash b20, 2⟩
    let b22 : Block ℕ ℕ := ⟨3, 2, pairingBlockHash b21, 3⟩
    let chain₁ : List (Block ℕ ℕ) := [b10, b11, b12]
    let chain₂ : List (Block ℕ ℕ) := [b20, b21, b22]
    let F : Finset (Fin 10) := {0, 1}
    let V₁ : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}
    let V₂ : Finset (Fin 10) := {0, 1, 6, 7, 8, 9}
    let voters : Block ℕ ℕ → Finset (Fin 10) := fun b =>
      if b ∈ chain₁ then V₁ else if b ∈ chain₂ then V₂ else ∅
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    IsCommittedLedger pairingBlockHash genesis {b | b ∈ chain₁} 3 [] chain₁ ∧
    ConflictingCertifiedChains pairingBlockHash 3 chain₁ chain₂ ∧
    HonestVotingDiscipline pairingBlockHash F voters ∧
    ∃ (idx₁ idx₂ : Fin (3 - 1) → ℕ)
      (h₁ : ∀ m, idx₁ m < chain₁.length) (h₂ : ∀ m, idx₂ m < chain₂.length),
      StrictMono idx₁ ∧ StrictMono idx₂ ∧
      let candDists : Fin (3 - 1) → PMF (Finset (Fin 10) × Finset (Fin 10)) :=
        fun m => PMF.pure (voters (chain₁[idx₁ m]'(h₁ m)), voters (chain₂[idx₂ m]'(h₂ m)))
      ((multiPairDualVoteDist 3 candDists pVote).toOuterMeasure
        {ω | ∀ m : Fin (3 - 1), (5 : ℝ) ≤ ((ω m).2.2.1.1 : ℝ) ∧
          (5 : ℝ) ≤ ((ω m).2.2.2.1 : ℝ)}).toReal ≤
      (2 : ℝ) ^ (3 - 1) *
        (psyncSafetyBound (Fintype.card (Fin 10)) 2 (pVote : ℝ) (2 / 3)) ^ (3 - 1) := by
  dsimp only
  let genesis : Block ℕ ℕ := ⟨0, 0, 0, 0⟩
  let b10 : Block ℕ ℕ := ⟨1, 1, pairingBlockHash genesis, 1⟩
  let b11 : Block ℕ ℕ := ⟨2, 1, pairingBlockHash b10, 2⟩
  let b12 : Block ℕ ℕ := ⟨3, 1, pairingBlockHash b11, 3⟩
  let b20 : Block ℕ ℕ := ⟨1, 2, pairingBlockHash genesis, 1⟩
  let b21 : Block ℕ ℕ := ⟨2, 2, pairingBlockHash b20, 2⟩
  let b22 : Block ℕ ℕ := ⟨3, 2, pairingBlockHash b21, 3⟩
  let chain₁ : List (Block ℕ ℕ) := [b10, b11, b12]
  let chain₂ : List (Block ℕ ℕ) := [b20, b21, b22]
  let F : Finset (Fin 10) := {0, 1}
  let V₁ : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}
  let V₂ : Finset (Fin 10) := {0, 1, 6, 7, 8, 9}
  let voters : Block ℕ ℕ → Finset (Fin 10) := fun b =>
    if b ∈ chain₁ then V₁ else if b ∈ chain₂ then V₂ else ∅
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hchain₁ : IsChain pairingBlockHash chain₁ := by
    rw [isChain_iff]
    intro i hi
    have hi' : i < 2 := by simp [chain₁] at hi; omega
    interval_cases i <;> simp [chain₁, b10, b11, b12]
  have hchain₂ : IsChain pairingBlockHash chain₂ := by
    rw [isChain_iff]
    intro i hi
    have hi' : i < 2 := by simp [chain₂] at hi; omega
    interval_cases i <;> simp [chain₂, b20, b21, b22]
  have hconsec₁ : ConsecutiveEpochs chain₁ := by
    rw [consecutiveEpochs_iff]
    intro i hi
    have hi' : i < 2 := by simp [chain₁] at hi; omega
    interval_cases i <;> simp [chain₁, b10, b11, b12]
  have hconsec₂ : ConsecutiveEpochs chain₂ := by
    rw [consecutiveEpochs_iff]
    intro i hi
    have hi' : i < 2 := by simp [chain₂] at hi; omega
    interval_cases i <;> simp [chain₂, b20, b21, b22]
  have hcomm : IsCommittedLedger pairingBlockHash genesis {b | b ∈ chain₁} 3 [] chain₁ := by
    refine ⟨by omega, rfl, ?_, hconsec₁, fun b hb => hb, ?_⟩
    · rw [isChain_iff]
      intro i hi
      have hi' : i < 3 := by simp [chain₁] at hi; omega
      interval_cases i <;> simp [chain₁, genesis, b10, b11, b12]
    · intro b hb hht
      simp only [Set.mem_ofPred_eq, chain₁, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [chain₁, b10, b11, b12] at hht ⊢
  have hconf : ConflictingCertifiedChains pairingBlockHash 3 chain₁ chain₂ := by
    refine ⟨by omega, rfl, rfl, hchain₁, hchain₂, hconsec₁, hconsec₂, rfl, ?_⟩
    simp [chain₁, chain₂, b10, b20]
  have hV12 : ∀ p : Fin 10, p ∈ V₁ → p ∈ V₂ → p ∈ F := by decide
  have hdisc : HonestVotingDiscipline pairingBlockHash F voters := by
    constructor
    · intro b₁ b₂ heq hne p hp₁ hp₂
      by_cases h11 : b₁ ∈ chain₁
      · by_cases h21 : b₂ ∈ chain₁
        · exfalso
          simp only [chain₁, List.mem_cons, List.not_mem_nil, or_false] at h11 h21
          rcases h11 with rfl | rfl | rfl <;> rcases h21 with rfl | rfl | rfl <;>
            simp [b10, b11, b12] at heq hne
        · by_cases h22 : b₂ ∈ chain₂
          · simp only [voters, h11, h21, h22, ↓reduceIte] at hp₁ hp₂
            exact hV12 p hp₁ hp₂
          · simp only [voters, h21, h22, ↓reduceIte, Finset.notMem_empty] at hp₂
      · by_cases h12 : b₁ ∈ chain₂
        · by_cases h21 : b₂ ∈ chain₁
          · simp only [voters, h11, h12, h21, ↓reduceIte] at hp₁ hp₂
            exact hV12 p hp₂ hp₁
          · by_cases h22 : b₂ ∈ chain₂
            · exfalso
              simp only [chain₂, List.mem_cons, List.not_mem_nil, or_false] at h12 h22
              rcases h12 with rfl | rfl | rfl <;> rcases h22 with rfl | rfl | rfl <;>
                simp [b20, b21, b22] at heq hne
            · simp only [voters, h21, h22, ↓reduceIte, Finset.notMem_empty] at hp₂
        · simp only [voters, h11, h12, ↓reduceIte, Finset.notMem_empty] at hp₁
    · intro bPrev bNext bOther hht _ hep hle p hp₁ hp₂
      by_cases h11 : bNext ∈ chain₁
      · by_cases h21 : bOther ∈ chain₁
        · exfalso
          simp only [chain₁, List.mem_cons, List.not_mem_nil, or_false] at h11 h21
          rcases h11 with rfl | rfl | rfl <;> rcases h21 with rfl | rfl | rfl <;>
            simp [b10, b11, b12] at hht hep hle <;> omega
        · by_cases h22 : bOther ∈ chain₂
          · simp only [voters, h11, h21, h22, ↓reduceIte] at hp₁ hp₂
            exact hV12 p hp₁ hp₂
          · simp only [voters, h21, h22, ↓reduceIte, Finset.notMem_empty] at hp₂
      · by_cases h12 : bNext ∈ chain₂
        · by_cases h21 : bOther ∈ chain₁
          · simp only [voters, h11, h12, h21, ↓reduceIte] at hp₁ hp₂
            exact hV12 p hp₂ hp₁
          · by_cases h22 : bOther ∈ chain₂
            · exfalso
              simp only [chain₂, List.mem_cons, List.not_mem_nil, or_false] at h12 h22
              rcases h12 with rfl | rfl | rfl <;> rcases h22 with rfl | rfl | rfl <;>
                simp [b20, b21, b22] at hht hep hle <;> omega
            · simp only [voters, h21, h22, ↓reduceIte, Finset.notMem_empty] at hp₂
        · simp only [voters, h11, h12, ↓reduceIte, Finset.notMem_empty] at hp₁
  have hF : F.card ≤ 2 := by decide
  have hμPos : 0 < ((Fintype.card (Fin 10) + 2 : ℕ) : ℝ) * (pVote : ℝ) := by
    norm_num [pVote]
  have hδLe : (2 / 3 : ℝ) ≤
      2 * (5 : ℝ) / (((Fintype.card (Fin 10) + 2 : ℕ) : ℝ) * (pVote : ℝ)) - 1 := by
    norm_num [pVote]
  exact ⟨hcomm, hconf, hdisc,
    thm_psync_safety_of_conflicting_chains pairingBlockHash_injective hF hconf hdisc pVote
      hμPos (by norm_num) hδLe⟩

/-- Moderate-scale witness (`n = 500`, `f = 75`, `κ = 5`, `d = 1`, `pVote = 1/4`, `δ₀ = 1/2`,
`c₀ = 15`) showing that all hypotheses of `cor_psync_safety` hold simultaneously and yield a
strictly `< 1` exponential safety failure bound. -/
theorem witness_cor_psync_safety_moderate_scale :
    (2 : ℝ) ^ (5 - 1) * (psyncSafetyBound 500 75 (1 / 4) (1 / 2)) ^ (5 - 1) ≤
      Real.exp (-((1 / 2 : ℝ) ^ 2 * 15 / (4 * (2 + 1 / 2)) *
        ((5 - 1 : ℕ) : ℝ) * (Real.log (500 : ℝ)) ^ 1)) ∧
    Real.exp (-((1 / 2 : ℝ) ^ 2 * 15 / (4 * (2 + 1 / 2)) *
        ((5 - 1 : ℕ) : ℝ) * (Real.log (500 : ℝ)) ^ 1)) < 1 := by
  have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  have hlog500_gt : (6 : ℝ) < Real.log (500 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp6]
    have hpow : (Real.exp 1) ^ 6 < (272 / 100 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (272 / 100 : ℝ) ^ 6 < 500 by norm_num]
  have hlog500_lt : Real.log (500 : ℝ) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp7 : Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp7]
    have hpow : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    linarith [show (500 : ℝ) < (271 / 100 : ℝ) ^ 7 by norm_num]
  have hpV : (15 : ℝ) * (Real.log (500 : ℝ)) ^ 1 / (500 : ℝ) ≤ 1 / 4 := by
    rw [pow_one]
    linarith
  have hlarge : Real.log (2 : ℝ) ≤
      (1 / 2 : ℝ) ^ 2 * 15 * (Real.log (500 : ℝ)) ^ 1 / (4 * (2 + 1 / 2)) := by
    rw [pow_one]
    linarith
  refine ⟨cor_psync_safety (n := 500) (f := 75) (κ := 5) (d := 1) (by omega)
    (by norm_num) (by norm_num) hpV hlarge, ?_⟩
  rw [Real.exp_lt_one_iff]
  norm_num
  linarith

/-- Concrete mixed-mode `Fin 10` witness (`f = 3`, `κ = 4`, `pVote = 1/2`, `pProp = 1/2`, `q = 3`)
exercising both `SyncStageMode.byzantineOnly` and `SyncStageMode.correctPropagates` in
`thm_sync_safety_stages`. -/
theorem witness_sync_safety :
    let modes : Fin (4 - 1) → SyncStageMode (Fin 10) :=
      ![.byzantineOnly {0, 1, 2}, .correctPropagates {3, 4}, .byzantineOnly {0, 1}]
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let pProp : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((Cslib.Probability.PMF.pi fun m : Fin (4 - 1) =>
        syncStageOutcome pVote pProp 3 (m.1 + 2) (modes m)).toOuterMeasure
        {ω | ∀ m : Fin (4 - 1), ω m = true}).toReal ≤
      ∏ m : Fin (4 - 1),
        max (syncByzBound 3 (pVote : ℝ) 3)
          (((Fintype.card (Fin 10) - 1 : ℕ) : ℝ) /
            (3 * ((m.1 + 1 : ℕ) : ℝ) * (pProp : ℝ))) := by
  dsimp only
  let modes : Fin (4 - 1) → SyncStageMode (Fin 10) :=
    ![.byzantineOnly {0, 1, 2}, .correctPropagates {3, 4}, .byzantineOnly {0, 1}]
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let pProp : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hvalid : ∀ m : Fin (4 - 1), (modes m).Valid 3 := by
    intro m
    fin_cases m <;> simp [modes]
  exact thm_sync_safety_stages modes hvalid (by norm_num [pProp])
    (by norm_num [pVote]) (by norm_num [pVote])

/-- Concrete `Fin 100` witness (`|C| = 80 > 50`, `|H₀| = 1`, `pSample = pVote = 1/2`,
`pProp = 1/5`, `κ = 3`) simultaneously instantiating `cor_percentage`, `cor_liveness_5`,
`thm_liveness_exact_prop`, and `thm_asymptotic_liveness_prob_one`. -/
theorem witness_liveness_asymptotic :
    let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
    let H₀ : Finset (Fin 100) := {0}
    let pSample : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let pProp : I := ⟨1 / 5, by norm_num, by norm_num⟩
    let windowProb : ℝ :=
      ((livenessMultiEpochDist 3 C H₀ 3 pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin 3, ω m = true}).toReal
    0 < windowProb ∧
    (∀ M : ℕ,
      1 - (1 - windowProb) ^ M ≤
        ((Cslib.Probability.PMF.pi fun _ : Fin M =>
            livenessMultiEpochDist 3 C H₀ 3 pSample pVote pProp).toOuterMeasure
          {W | ∃ w : Fin M, ∀ m : Fin 3, W w m = true}).toReal) ∧
    Filter.Tendsto
      (fun M : ℕ =>
        ((Cslib.Probability.PMF.pi fun _ : Fin M =>
            livenessMultiEpochDist 3 C H₀ 3 pSample pVote pProp).toOuterMeasure
          {W | ∃ w : Fin M, ∀ m : Fin 3, W w m = true}).toReal)
      Filter.atTop (nhds 1) := by
  dsimp only
  let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
  let H₀ : Finset (Fin 100) := {0}
  let pSample : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let pProp : I := ⟨1 / 5, by norm_num, by norm_num⟩
  have hCcard : C.card = 80 := by decide
  have hC : (Fintype.card (Fin 100) : ℝ) / 2 < (C.card : ℝ) := by
    rw [hCcard]; norm_num
  have hH₀ : 1 ≤ H₀.card := by decide
  have hp : 2 / Real.sqrt (Fintype.card (Fin 100) : ℝ) ≤ (pSample : ℝ) := by
    have hsqrt : Real.sqrt (Fintype.card (Fin 100) : ℝ) = 10 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [pSample]
  have hs₁ : 0 < 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)) := by
    rw [hCcard]; norm_num [pVote]
  have hs₂ : 0 < 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)) := by
    rw [hCcard]; norm_num [pSample]
  exact thm_asymptotic_liveness_prob_one (by decide) hC hH₀ hp
    (by norm_num [pVote]) (by norm_num [pProp]) hs₁ hs₂ 3

/-- Concrete `Fin 100` witness (`|C| = 80`, `|H₀| = 20`, `r = 10`, `pSample = pVote = pProp = 1/2`,
`κ = 3`) showing `thm_liveness_general_chi_rounds` delivers a strictly positive closed-form
lower bound `(27/40 * 51/80 * 1/5)^3 > 0`. -/
theorem witness_liveness_general_chi_rounds :
    let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
    let H₀ : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 20
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    (0 : ℝ) < ((27 / 40 : ℝ) * (51 / 80) * (1 / 5)) ^ 3 ∧
    ((27 / 40 : ℝ) * (51 / 80) * (1 / 5)) ^ 3 ≤
      ((livenessMultiEpochDist 3 C H₀ 10 p p p).toOuterMeasure
        {ω | ∀ m : Fin 3, ω m = true}).toReal := by
  dsimp only
  let C : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 80
  let H₀ : Finset (Fin 100) := Finset.univ.filter fun i : Fin 100 => i.1 < 20
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hCcard : C.card = 80 := by decide
  have hHcard : H₀.card = 20 := by decide
  have hC : (Fintype.card (Fin 100) : ℝ) / 2 < (C.card : ℝ) := by
    rw [hCcard]; norm_num
  have hH₀ : 1 ≤ H₀.card := by omega
  have hp : 2 / Real.sqrt (Fintype.card (Fin 100) : ℝ) ≤ (p : ℝ) := by
    have hsqrt : Real.sqrt (Fintype.card (Fin 100) : ℝ) = 10 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [p]
  have hs₁ : 0 ≤ 1 - 13 / ((C.card : ℝ) * (p : ℝ)) := by rw [hCcard]; norm_num [p]
  have hs₂ : 0 ≤ 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (p : ℝ)) := by
    rw [hCcard]; norm_num [p]
  have hs₃ : 0 ≤ 1 - ((Fintype.card (Fin 100) - H₀.card : ℕ) : ℝ) /
      (((10 : ℕ) : ℝ) * (H₀.card : ℝ) * (p : ℝ)) := by
    rw [Fintype.card_fin, hHcard]; norm_num [p]
  have hthm := thm_liveness_general_chi_rounds (by decide) hC hH₀ (r := 10) (by omega)
    hp (by norm_num [p]) (by norm_num [p]) hs₁ hs₂ hs₃ 3
  have hval :
      ((1 - 13 / ((C.card : ℝ) * (p : ℝ))) *
        (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (p : ℝ))) *
        (1 - ((Fintype.card (Fin 100) - H₀.card : ℕ) : ℝ) /
          (((10 : ℕ) : ℝ) * (H₀.card : ℝ) * (p : ℝ)))) ^ 3 =
      ((27 / 40 : ℝ) * (51 / 80) * (1 / 5)) ^ 3 := by
    rw [Fintype.card_fin, hCcard, hHcard]
    norm_num [p]
  rw [hval] at hthm
  exact ⟨by positivity, hthm⟩

end Papers.arxiv_2510_01536
