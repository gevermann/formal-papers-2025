module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.ConfidenceIntervals
public import Papers.arxiv_2507_00451.PACGuarantee
public import Papers.arxiv_2507_00451.RCP

/-!
# Concrete Confidence Estimators and Wilson Score RCP Execution

Integrates the six `[0, 1]` confidence-interval estimators (`wilsonCI`, `jeffreysCI`,
`clopperPearsonCI`, `agrestiCoullCI`, `klUCBCI`, and `pacCI`) into the Regret Change Potential
(`RCP`) framework, establishes `O(1)` round-independent invariance for the four fixed-level
estimators, proves `α`-antitonicity of `rcpPotentialAt` (Section 4.1.2), and specializes `RCP`
execution to the primary Wilson score configuration from `arXiv:2507.00451v1` (*Best Agent
Identification for General Game Playing*).

## Main declarations

* `Papers.«arxiv-2507.00451».wilsonCI`, `Papers.«arxiv-2507.00451».jeffreysCI`,
  `Papers.«arxiv-2507.00451».clopperPearsonCI`, `Papers.«arxiv-2507.00451».agrestiCoullCI`,
  `Papers.«arxiv-2507.00451».klUCBCI`, `Papers.«arxiv-2507.00451».pacCI`: Concrete confidence
  interval estimators `(muHat, pullCount, roundIdx) ↦ (b⁻, b⁺)`.
* `Papers.«arxiv-2507.00451».rcpPotentialAt_wilsonCI_anti_alpha`,
  `Papers.«arxiv-2507.00451».rcpPotentialAt_jeffreysCI_anti_alpha`,
  `Papers.«arxiv-2507.00451».rcpPotentialAt_clopperPearsonCI_anti_alpha`: Lowering `α` increases
  regret change potential across all arms (Section 4.1.2).
* `Papers.«arxiv-2507.00451».rcpWilsonPullSeq`, `Papers.«arxiv-2507.00451».rcpWilsonRecommend`:
  Concrete Wilson-score `RCP` execution, incremental-to-batch equivalence, stop-anytime horizon
  invariance, and `[0, 1]` potential bounds.

## Source correspondence

* Sections 3.3.1–3.3.6 & Table 1 (`\label{table:1}`): `wilsonCI`, `jeffreysCI`,
  `clopperPearsonCI`, `agrestiCoullCI`, `klUCBCI`, `pacCI`, and zero-pull `(0, 1)` lemmas.
* Section 4.1.2 (`alpha value`): `rcpPotentialAt_wilsonCI_anti_alpha`,
  `rcpPotentialAt_jeffreysCI_anti_alpha`, `rcpPotentialAt_clopperPearsonCI_anti_alpha`.
* Section 4 (`\label{sec:RCP}`, `\label{alg:ows}`) & Section 5.1 (`\label{sec:Experiments}`):
  `rcpPotentialAt_wilsonCI_succ_of_bandit_ne`, `rcpPotentialAt_jeffreysCI_succ_of_bandit_ne`,
  `rcpPotentialAt_clopperPearsonCI_succ_of_bandit_ne`,
  `rcpPotentialAt_agrestiCoullCI_succ_of_bandit_ne`, `rcpWilsonPullSeq`, `rcpWilsonRecommend`,
  `rcpWilson_incremental_eq_batch`, `rcpWilson_pull_eq_of_le`, `rcpWilson_continue_eq_single_run`,
  `rcpPotentialAt_wilsonCI_le_one`, `rcpPotentialAt_rcpWilsonPullSeq_mem_Icc`.
-/

public section

open Finset

namespace Papers.arxiv_2507_00451

/-! ### 1. Concrete Confidence-Interval Estimators and O(1) Round-Independence -/

/-- Wilson score confidence-interval estimator `(pHat, n, t) ↦ wilsonInterval pHat n α`. -/
noncomputable def wilsonCI (α : ℝ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n _t ↦ wilsonInterval pHat n α

theorem wilsonCI_def (α pHat : ℝ) (n t : ℕ) :
    wilsonCI α pHat n t = wilsonInterval pHat n α := by rfl

@[simp] theorem wilsonCI_zero (α pHat : ℝ) (t : ℕ) : wilsonCI α pHat 0 t = (0, 1) := by
  rw [wilsonCI_def, wilsonInterval_zero]

/-- Jeffreys credible-interval estimator `(pHat, n, t) ↦ jeffreysInterval (n * pHat) n α`. -/
noncomputable def jeffreysCI (α : ℝ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n _t ↦ jeffreysInterval ((n : ℝ) * pHat) n α

theorem jeffreysCI_def (α pHat : ℝ) (n t : ℕ) :
    jeffreysCI α pHat n t = jeffreysInterval ((n : ℝ) * pHat) n α := by rfl

@[simp] theorem jeffreysCI_zero (α pHat : ℝ) (t : ℕ) : jeffreysCI α pHat 0 t = (0, 1) := by
  rw [jeffreysCI_def, jeffreysInterval_zero]

/-- Clopper-Pearson exact confidence-interval estimator
`(pHat, n, t) ↦ clopperPearsonInterval (n * pHat) n α`. -/
noncomputable def clopperPearsonCI (α : ℝ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n _t ↦ clopperPearsonInterval ((n : ℝ) * pHat) n α

theorem clopperPearsonCI_def (α pHat : ℝ) (n t : ℕ) :
    clopperPearsonCI α pHat n t = clopperPearsonInterval ((n : ℝ) * pHat) n α := by rfl

@[simp] theorem clopperPearsonCI_zero (α pHat : ℝ) (t : ℕ) :
    clopperPearsonCI α pHat 0 t = (0, 1) := by
  rw [clopperPearsonCI_def, clopperPearsonInterval_zero]

/-- Agresti-Coull confidence-interval estimator `(pHat, n, t) ↦ agrestiCoullInterval pHat n α`. -/
noncomputable def agrestiCoullCI (α : ℝ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n _t ↦ agrestiCoullInterval pHat n α

theorem agrestiCoullCI_def (α pHat : ℝ) (n t : ℕ) :
    agrestiCoullCI α pHat n t = agrestiCoullInterval pHat n α := by rfl

@[simp] theorem agrestiCoullCI_zero (α pHat : ℝ) (t : ℕ) :
    agrestiCoullCI α pHat 0 t = (0, 1) := by
  rw [agrestiCoullCI_def, agrestiCoullInterval_zero]

/-- Bernoulli KL-UCB confidence-interval estimator projecting `pHat` onto `[0, 1]`. -/
noncomputable def klUCBCI (c : ℝ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n t ↦ klUCBInterval (Set.projIcc 0 1 zero_le_one pHat) n t c

theorem klUCBCI_def (c pHat : ℝ) (n t : ℕ) :
    klUCBCI c pHat n t = klUCBInterval (Set.projIcc 0 1 zero_le_one pHat) n t c := by rfl

@[simp] theorem klUCBCI_zero (c pHat : ℝ) (t : ℕ) : klUCBCI c pHat 0 t = (0, 1) := by
  rw [klUCBCI_def, klUCBInterval_zero]

/-- Adaptive PAC confidence-interval estimator `(pHat, n, t) ↦ pacInterval pHat δ Ktotal t n`. -/
noncomputable def pacCI (δ : ℝ) (Ktotal : ℕ) : ℝ → ℕ → ℕ → ℝ × ℝ :=
  fun pHat n t ↦ pacInterval pHat δ Ktotal t n

theorem pacCI_def (δ : ℝ) (Ktotal : ℕ) (pHat : ℝ) (n t : ℕ) :
    pacCI δ Ktotal pHat n t = pacInterval pHat δ Ktotal t n := by rfl

@[simp] theorem pacCI_zero (δ : ℝ) (Ktotal : ℕ) (pHat : ℝ) (t : ℕ) :
    pacCI δ Ktotal pHat 0 t = (0, 1) := by
  rw [pacCI_def, pacInterval_zero]

section RoundIndependentInvariance

variable {M : ℕ} {K : Fin M → ℕ} [∀ m, NeZero (K m)]

/-- Unselected bandits retain identical `wilsonCI` regret change potentials across a round. -/
theorem rcpPotentialAt_wilsonCI_succ_of_bandit_ne (α : ℝ) (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) (k : Fin (K m)) :
    rcpPotentialAt (wilsonCI α) I X (t + 1) ⟨m, k⟩ = rcpPotentialAt (wilsonCI α) I X t ⟨m, k⟩ :=
  rcpPotentialAt_succ_of_bandit_ne (fun _ _ _ _ ↦ rfl) I X hm k

/-- Unselected bandits retain identical `jeffreysCI` regret change potentials across a round. -/
theorem rcpPotentialAt_jeffreysCI_succ_of_bandit_ne (α : ℝ) (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) (k : Fin (K m)) :
    rcpPotentialAt (jeffreysCI α) I X (t + 1) ⟨m, k⟩ = rcpPotentialAt (jeffreysCI α) I X t ⟨m, k⟩ :=
  rcpPotentialAt_succ_of_bandit_ne (fun _ _ _ _ ↦ rfl) I X hm k

/-- Unselected bandits retain identical `clopperPearsonCI` regret change potentials across a
round. -/
theorem rcpPotentialAt_clopperPearsonCI_succ_of_bandit_ne (α : ℝ) (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) (k : Fin (K m)) :
    rcpPotentialAt (clopperPearsonCI α) I X (t + 1) ⟨m, k⟩ =
      rcpPotentialAt (clopperPearsonCI α) I X t ⟨m, k⟩ :=
  rcpPotentialAt_succ_of_bandit_ne (fun _ _ _ _ ↦ rfl) I X hm k

/-- Unselected bandits retain identical `agrestiCoullCI` regret change potentials across a round. -/
theorem rcpPotentialAt_agrestiCoullCI_succ_of_bandit_ne (α : ℝ) (I : ℕ → ArmIndex K)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ} {m : Fin M} (hm : (I t).1 ≠ m) (k : Fin (K m)) :
    rcpPotentialAt (agrestiCoullCI α) I X (t + 1) ⟨m, k⟩ =
      rcpPotentialAt (agrestiCoullCI α) I X t ⟨m, k⟩ :=
  rcpPotentialAt_succ_of_bandit_ne (fun _ _ _ _ ↦ rfl) I X hm k

end RoundIndependentInvariance

/-! ### 2. Alpha-Value Monotonicity of Regret Change Potential (Section 4.1.2) -/

section AlphaMonotonicity

variable {M : ℕ} {K : Fin M → ℕ} [∀ m, NeZero (K m)]

/-- Decreasing the confidence parameter `0 < α₁ ≤ α₂ ≤ 1` increases Wilson `rcpPotentialAt`. -/
theorem rcpPotentialAt_wilsonCI_anti_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (I : ℕ → ArmIndex K) {X : (m : Fin M) → Fin (K m) → ℕ → ℝ}
    (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (p : ArmIndex K) :
    rcpPotentialAt (wilsonCI α₂) I X t p ≤ rcpPotentialAt (wilsonCI α₁) I X t p := by
  rw [rcpPotentialAt_def, rcpPotentialAt_def]; dsimp only
  rw [wilsonCI_def, wilsonCI_def]
  have hw := wilsonInterval_widen_of_alpha_le
    (empiricalMean_mem_Icc I X zero_le_one hX t p.1 p.2) (pullCount I t p.1 p.2) hα₁ hle hα₂
  exact regretChangePotential_mono_bounds _ _ hw.1 hw.2

/-- Decreasing the confidence parameter `0 < α₁ ≤ α₂ < 1` increases Jeffreys `rcpPotentialAt`. -/
theorem rcpPotentialAt_jeffreysCI_anti_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (hα₂ : α₂ < 1) (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ)
    (p : ArmIndex K) :
    rcpPotentialAt (jeffreysCI α₂) I X t p ≤ rcpPotentialAt (jeffreysCI α₁) I X t p := by
  rw [rcpPotentialAt_def, rcpPotentialAt_def]; dsimp only
  rw [jeffreysCI_def, jeffreysCI_def]
  have hw := jeffreysInterval_widen_of_alpha_le
    ((pullCount I t p.1 p.2 : ℝ) * empiricalMean I X t p.1 p.2) (pullCount I t p.1 p.2)
    hα₁ hle hα₂
  exact regretChangePotential_mono_bounds _ _ hw.1 hw.2

/-- Decreasing `0 < α₁ ≤ α₂ < 1` increases Clopper-Pearson `rcpPotentialAt`. -/
theorem rcpPotentialAt_clopperPearsonCI_anti_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (hα₂ : α₂ < 1) (I : ℕ → ArmIndex K) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ)
    (p : ArmIndex K) :
    rcpPotentialAt (clopperPearsonCI α₂) I X t p ≤
      rcpPotentialAt (clopperPearsonCI α₁) I X t p := by
  rw [rcpPotentialAt_def, rcpPotentialAt_def]; dsimp only
  rw [clopperPearsonCI_def, clopperPearsonCI_def]
  have hw := clopperPearsonInterval_widen_of_alpha_le
    ((pullCount I t p.1 p.2 : ℝ) * empiricalMean I X t p.1 p.2) (pullCount I t p.1 p.2)
    hα₁ hle hα₂
  exact regretChangePotential_mono_bounds _ _ hw.1 hw.2

end AlphaMonotonicity

/-! ### 3. Concrete Wilson Score RCP Execution -/

section WilsonRCP

variable {M : ℕ} {K : Fin M → ℕ}

private lemma empiricalBestMean_mem_Icc {K_m : ℕ} [NeZero K_m] {muHat : Fin K_m → ℝ}
    (h : ∀ k, muHat k ∈ Set.Icc (0 : ℝ) 1) : empiricalBestMean muHat ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(h 0).1.trans (le_empiricalBestMean muHat 0), ?_⟩
  rw [empiricalBestMean_def]
  exact Finset.sup'_le Finset.univ_nonempty muHat fun k _ ↦ (h k).2

/-- For `[0, 1]`-bounded reward streams, every arm's Wilson regret change potential is at most
`1`. -/
theorem rcpPotentialAt_wilsonCI_le_one [∀ m, NeZero (K m)] (α : ℝ)
    (I : ℕ → ArmIndex K) {X : (m : Fin M) → Fin (K m) → ℕ → ℝ}
    (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (p : ArmIndex K) :
    rcpPotentialAt (wilsonCI α) I X t p ≤ 1 := by
  rw [rcpPotentialAt_def]; dsimp only; rw [wilsonCI_def]
  have hmu : ∀ k, empiricalMean I X t p.1 k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ empiricalMean_mem_Icc I X zero_le_one hX t p.1 k
  have hStar := empiricalBestMean_mem_Icc hmu
  have hb := wilsonInterval_mem_Icc (hmu p.2) (pullCount I t p.1 p.2) α
  exact regretChangePotential_le_one hb.1.1 hb.2.2 hStar.1 hStar.2

variable [NeZero M] [∀ m, NeZero (K m)]

/-- Arm-pull trajectory of `RCP` instantiated with `wilsonCI α` and `defaultChooseArm`. -/
noncomputable def rcpWilsonPullSeq (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) :
    ℕ → ArmIndex K :=
  rcpPullSeq (wilsonCI α) defaultChooseArm X

theorem rcpWilsonPullSeq_def (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) :
    rcpWilsonPullSeq α X = rcpPullSeq (wilsonCI α) defaultChooseArm X := by rfl

/-- Empirical best-arm recommendations of `RCP` with `wilsonCI α` after `n` rounds. -/
noncomputable def rcpWilsonRecommend (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (n : ℕ) :
    (m : Fin M) → Fin (K m) :=
  rcpRecommend (wilsonCI α) defaultChooseArm X n

theorem rcpWilsonRecommend_def (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (n : ℕ) :
    rcpWilsonRecommend α X n = rcpRecommend (wilsonCI α) defaultChooseArm X n := by rfl

/-- Incremental counts and empirical means of Wilson `RCP` agree identically with batch `pullCount`
and `empiricalMean` along `rcpWilsonPullSeq α X`. -/
theorem rcpWilson_incremental_eq_batch (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    rcpIncrementalCounts (wilsonCI α) defaultChooseArm X t = pullCount (rcpWilsonPullSeq α X) t ∧
      rcpIncrementalMean (wilsonCI α) defaultChooseArm X t =
        empiricalMean (rcpWilsonPullSeq α X) X t :=
  ⟨funext fun m ↦ funext fun k ↦ rcpIncrementalCounts_eq_pullCount (wilsonCI α) defaultChooseArm
      X t m k,
    funext fun m ↦ funext fun k ↦ rcpIncrementalMean_eq_empiricalMean (wilsonCI α)
      defaultChooseArm X t m k⟩

/-- Horizon invariance of Wilson `RCP` arm selections across any horizon extension `n₁ ≤ n₂`. -/
theorem rcpWilson_pull_eq_of_le (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (s : Fin n₁) :
    (rcpRun (wilsonCI α) defaultChooseArm X n₂).1 (Fin.castLE hn s) =
      (rcpRun (wilsonCI α) defaultChooseArm X n₁).1 s :=
  rcpRun_fst_eq_of_le (wilsonCI α) defaultChooseArm X hn s

/-- Stop-and-resume invariance of Wilson `RCP`: pausing after `n₁` rounds and continuing for `n₂`
rounds agrees with a single `(n₁ + n₂)`-round run. -/
theorem rcpWilson_continue_eq_single_run (α : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    (n₁ n₂ : ℕ) :
    let I := rcpWilsonPullSeq α X
    let c₁ := pullCount I n₁
    let μ₁ := empiricalMean I X n₁
    (∀ s, rcpContinuePullSeq (wilsonCI α) defaultChooseArm X n₁ c₁ μ₁ s = I (n₁ + s)) ∧
      rcpContinueCounts (wilsonCI α) defaultChooseArm X n₁ c₁ μ₁ n₂ = pullCount I (n₁ + n₂) ∧
      rcpContinueMean (wilsonCI α) defaultChooseArm X n₁ c₁ μ₁ n₂ = empiricalMean I X (n₁ + n₂) ∧
      (fun m ↦ defaultChooseInBandit
          (rcpContinueMean (wilsonCI α) defaultChooseArm X n₁ c₁ μ₁ n₂ m)) =
        rcpWilsonRecommend α X (n₁ + n₂) := by
  simpa only [rcpWilsonPullSeq_def, rcpWilsonRecommend_def] using
    rcpContinue_eq_single_run (wilsonCI α) defaultChooseArm X n₁ n₂

/-- For `[0, 1]`-bounded rewards and `α ∈ (0, 1)`, the arm selected by `rcpWilsonPullSeq α X` at
every step `t` has Wilson regret change potential in `[0, 1]`. -/
theorem rcpPotentialAt_rcpWilsonPullSeq_mem_Icc {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {X : (m : Fin M) → Fin (K m) → ℕ → ℝ} (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    rcpPotentialAt (wilsonCI α) (rcpWilsonPullSeq α X) X t (rcpWilsonPullSeq α X t) ∈
      Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, rcpPotentialAt_wilsonCI_le_one α (rcpWilsonPullSeq α X) hX t _⟩
  let I := rcpWilsonPullSeq α X
  let kStar := defaultChooseInBandit (empiricalMean I X t 0)
  have hmu0 := empiricalMean_mem_Icc I X zero_le_one hX t 0 kStar
  have hEq : empiricalMean I X t 0 kStar = empiricalBestMean (empiricalMean I X t 0) :=
    muHat_defaultChooseInBandit _
  have hb0 := (wilsonInterval_mem_Icc hmu0 (pullCount I t 0 kStar) α).1.1
  have hbL := wilsonInterval_lower_le_pHat hmu0 (pullCount I t 0 kStar) (normalCrit_nonneg hα)
  have hnonneg : 0 ≤ rcpPotentialAt (wilsonCI α) I X t ⟨0, kStar⟩ := by
    rw [rcpPotentialAt_def]; dsimp only; rw [wilsonCI_def]
    exact (regretChangePotential_mem_Icc_of_eq _ hEq hb0 hbL).1
  exact hnonneg.trans (by
    rw [rcpWilsonPullSeq_def]
    exact rcpPotentialAt_le_rcpPullSeq (wilsonCI α) le_defaultChooseArm X t ⟨0, kStar⟩)

end WilsonRCP

end Papers.arxiv_2507_00451
