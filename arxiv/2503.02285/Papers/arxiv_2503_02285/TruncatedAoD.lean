module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Garde, Jaya Prakash Champati, Arpan
   Chattopadhyay, "Minimizing Age of Detection for a Markov Source over a Lossy Channel",
   arXiv:2503.02285 (v1), https://arxiv.org/abs/2503.02285. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02285.Defs
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ConstrainedUnichain

/-!
# Finite Truncated AoD MDP, Unichain Structure, and Beutler–Ross (`arXiv:2503.02285v1`)

Finite-state threshold-truncated Age of Detection MDP (Section III, `main.tex:297`, `τ₁ ∈ {0..M₁}`,
`τ₂ ∈ {1..M₂+1}`), unichain kernel analysis, strong Lagrangian duality, and Beutler–Ross
randomization (`main.tex:222`) via `ConstrainedUnichain`:

1. **Finite truncated AoD carrier and stage costs**: `TruncAoDState X M₁ M₂`, embedding
   `toAoDState`, literal cost `truncAoDCost`, diagonal-restored `truncRepairedAoDCost`, and action
   usage cost `truncActionCost`.
2. **Literal threshold-reset kernel (`truncAoDKernel`) vs. overflow-sampling unichain kernel
   (`truncResetSampleKernel`)**:
   - Under literal `truncAoDKernel` (where `u = false` hitting `τ₂ = M₂ + 1` resets `(τ₁, τ₂)` while
     keeping `(j, j)`), every stationary policy `π` that assigns positive probability to sampling
     `true` at least once on each `(0, ·, j, j)` cycle induces a unichain transition matrix
     (`isUnichain_mdpPolicyTransitionMatrix_truncAoDKernel`), whereas the all-wait rule `d ≡ false`
     is multichain when `Nontrivial X` (`not_isUnichainMDP_truncAoDKernel`).
   - Under `truncResetSampleKernel` (where assumed successful reception on threshold overflow draws
     a fresh `j' ~ P^(τ₁+τ₂)(i, ·)`), `IsUnichainMDP` holds unconditionally for **all**
     deterministic policies whenever `P` is entrywise positive and `0 < q`
     (`isUnichainMDP_truncResetSampleKernel`).
3. **Strong Lagrangian duality and Beutler–Ross single-state randomization**:
   `truncAoD_unichain_cmdp_strong_duality` and `truncAoD_beutler_ross_single_state_randomization`,
   specialized for `0 ≤ ν` using `d ≡ false`.
4. **Section III 2-state numerical witness (`main.tex:297`)**: `numTwoStateP` (`p01 = 1/50`,
   `p10 = 1/100`), `isErgodicDTMC_numTwoStateP`, and `numTwoState_truncAoD_witness` (`q = 4/5`,
   `ν = 1/10`, `M₁ = M₂ = 19`).

## Main declarations

- `Papers.arxiv_2503_02285.TruncAoDState`, `Papers.arxiv_2503_02285.toAoDState`,
  `Papers.arxiv_2503_02285.truncAoDCost`, `Papers.arxiv_2503_02285.truncRepairedAoDCost`,
  `Papers.arxiv_2503_02285.truncActionCost`.
- `Papers.arxiv_2503_02285.truncAoDStepPMF`, `Papers.arxiv_2503_02285.truncAoDKernel`,
  `Papers.arxiv_2503_02285.isMDPTransitionKernel_truncAoDKernel`,
  `Papers.arxiv_2503_02285.isUnichain_mdpPolicyTransitionMatrix_truncAoDKernel`,
  `Papers.arxiv_2503_02285.not_isUnichainMDP_truncAoDKernel`.
- `Papers.arxiv_2503_02285.truncResetSampleStepPMF`,
  `Papers.arxiv_2503_02285.truncResetSampleKernel`,
  `Papers.arxiv_2503_02285.isUnichainMDP_truncResetSampleKernel`,
  `Papers.arxiv_2503_02285.truncAoD_unichain_cmdp_strong_duality`,
  `Papers.arxiv_2503_02285.truncAoD_beutler_ross_single_state_randomization`.
- `Papers.arxiv_2503_02285.numTwoStateP`, `Papers.arxiv_2503_02285.isErgodicDTMC_numTwoStateP`,
  `Papers.arxiv_2503_02285.numTwoState_truncAoD_witness`.

## Source correspondence

Formalizes Section II-C (`\label{eqn: lambda}` and Beutler–Ross randomization at `main.tex:222`)
and the Section III finite-horizon threshold truncation (`main.tex:297`) of
`main.tex` (`arXiv:2503.02285v1`).
-/

public section

noncomputable section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_02285

/-! ### 1. Finite Truncated AoD State Space and Costs (`main.tex:297`) -/

section TruncatedStateAndCosts

/-- Finite truncated AoD MDP state `(τ₁, τ₂', i, j)` (`main.tex:297`), representing
`τ₁ = s.1.val ∈ {0, ..., M₁}` and `τ₂ = s.2.1.val + 1 ∈ {1, ..., M₂ + 1}`. -/
abbrev TruncAoDState (X : Type*) (M₁ M₂ : ℕ) : Type _ :=
  Fin (M₁ + 1) × Fin (M₂ + 1) × X × X

/-- Embed `TruncAoDState X M₁ M₂` into `AoDState X`. -/
def toAoDState {X : Type*} {M₁ M₂ : ℕ} (s : TruncAoDState X M₁ M₂) : AoDState X :=
  (s.1.val, ⟨s.2.1.val + 1, Nat.succ_pos _⟩, s.2.2.1, s.2.2.2)

lemma toAoDState_def {X : Type*} {M₁ M₂ : ℕ} (s : TruncAoDState X M₁ M₂) :
    toAoDState s = (s.1.val, ⟨s.2.1.val + 1, Nat.succ_pos _⟩, s.2.2.1, s.2.2.2) :=
  (rfl)

@[simp, grind =]
lemma toAoDState_apply {X : Type*} {M₁ M₂ : ℕ} (s : TruncAoDState X M₁ M₂) :
    toAoDState s = (s.1.val, ⟨s.2.1.val + 1, Nat.succ_pos _⟩, s.2.2.1, s.2.2.2) :=
  (rfl)

/-- Literal Eq. (5) stage cost on `TruncAoDState X M₁ M₂`. -/
def truncAoDCost {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ} (P : Matrix X X ℝ)
    (q : ℝ) (s : TruncAoDState X M₁ M₂) (u : Bool) : ℝ :=
  aodCost P q (toAoDState s) u

lemma truncAoDCost_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ} (P : Matrix X X ℝ)
    (q : ℝ) (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncAoDCost P q s u = aodCost P q (toAoDState s) u :=
  (rfl)

lemma truncAoDCost_nonneg {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {q : ℝ} (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : 0 ≤ truncAoDCost P q s u :=
  aodCost_nonneg hP hq₁ (toAoDState s) u

lemma truncAoDCost_le_one {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {q : ℝ} (hq₀ : 0 ≤ q)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : truncAoDCost P q s u ≤ 1 :=
  aodCost_le_one hP hq₀ (toAoDState s) u

/-- Diagonal-restored stage cost on `TruncAoDState X M₁ M₂`. -/
def truncRepairedAoDCost {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ} (P : Matrix X X ℝ)
    (q : ℝ) (s : TruncAoDState X M₁ M₂) (u : Bool) : ℝ :=
  repairedAoDCost P q (toAoDState s) u

lemma truncRepairedAoDCost_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (q : ℝ) (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncRepairedAoDCost P q s u = repairedAoDCost P q (toAoDState s) u :=
  (rfl)

lemma truncRepairedAoDCost_nonneg {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {q : ℝ} (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : 0 ≤ truncRepairedAoDCost P q s u :=
  repairedAoDCost_nonneg hP hq₁ (toAoDState s) u

lemma truncRepairedAoDCost_le_one {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {q : ℝ} (hq₀ : 0 ≤ q)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : truncRepairedAoDCost P q s u ≤ 1 :=
  repairedAoDCost_le_one hP hq₀ (toAoDState s) u

/-- Sampling usage indicator `u ∈ {0, 1}` on `TruncAoDState X M₁ M₂`. -/
def truncActionCost {X : Type*} {M₁ M₂ : ℕ} (_ : TruncAoDState X M₁ M₂) (u : Bool) : ℝ :=
  actionCost u

lemma truncActionCost_def {X : Type*} {M₁ M₂ : ℕ} (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncActionCost s u = actionCost u :=
  (rfl)

@[simp, grind =]
lemma truncActionCost_apply {X : Type*} {M₁ M₂ : ℕ} (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncActionCost s u = actionCost u :=
  (rfl)

end TruncatedStateAndCosts

/-! ### 2. Truncated AoD Transition Kernels and Unichain Analysis -/

section TruncatedKernels

/-- Literal threshold-reset transition PMF on `TruncAoDState X M₁ M₂` (`main.tex:131-141, 297`):
- `u = true`: samples `j' ~ P ^ (τ₁ + τ₂)(i, ·)`, moving to `(0, 0, j', j')` on success or if
  `τ₁ + τ₂ > M₁`, and `(τ₁ + τ₂, 0, i, j')` on failure when `τ₁ + τ₂ ≤ M₁`.
- `u = false`: when `s.2.1.val < M₂`, moves to `(0, s.2.1 + 1, j, j)` w.p. `q` and
  `(s.1, s.2.1 + 1, i, j)` w.p. `1 - q`; when `s.2.1.val = M₂`, resets to `(0, 0, j, j)`. -/
def truncAoDStepPMF {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : PMF (TruncAoDState X M₁ M₂) :=
  if u then
    (rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1).bind fun j' ↦
      (channelPMF q hq₀ hq₁).map fun succ ↦
        if succ then (0, 0, j', j')
        else if hΔ : s.1.val + s.2.1.val + 1 ≤ M₁ then
          (⟨s.1.val + s.2.1.val + 1, Nat.lt_succ_of_le hΔ⟩, 0, s.2.2.1, j')
        else (0, 0, j', j')
  else
    if hs₂ : s.2.1.val < M₂ then
      (channelPMF q hq₀ hq₁).map fun succ ↦
        let next₂ : Fin (M₂ + 1) := ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
        if succ then (0, next₂, s.2.2.2, s.2.2.2) else (s.1, next₂, s.2.2.1, s.2.2.2)
    else
      PMF.pure (0, 0, s.2.2.2, s.2.2.2)

lemma truncAoDStepPMF_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncAoDStepPMF P hP q hq₀ hq₁ s u =
      if u then
        (rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1).bind
          fun j' ↦
            (channelPMF q hq₀ hq₁).map fun succ ↦
              if succ then (0, 0, j', j')
              else if hΔ : s.1.val + s.2.1.val + 1 ≤ M₁ then
                (⟨s.1.val + s.2.1.val + 1, Nat.lt_succ_of_le hΔ⟩, 0, s.2.2.1, j')
              else (0, 0, j', j')
      else
        if hs₂ : s.2.1.val < M₂ then
          (channelPMF q hq₀ hq₁).map fun succ ↦
            let next₂ : Fin (M₂ + 1) := ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
            if succ then (0, next₂, s.2.2.2, s.2.2.2) else (s.1, next₂, s.2.2.1, s.2.2.2)
        else
          PMF.pure (0, 0, s.2.2.2, s.2.2.2) :=
  (rfl)

/-- Real-valued MDP transition kernel associated with `truncAoDStepPMF`. -/
def truncAoDKernel {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) (s' : TruncAoDState X M₁ M₂) : ℝ :=
  (truncAoDStepPMF P hP q hq₀ hq₁ s u s').toReal

lemma truncAoDKernel_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) (s' : TruncAoDState X M₁ M₂) :
    truncAoDKernel P hP q hq₀ hq₁ s u s' = (truncAoDStepPMF P hP q hq₀ hq₁ s u s').toReal :=
  (rfl)

/-- Overflow-sampling truncated transition PMF: identical to `truncAoDStepPMF`, except when
`τ₂ = M₂ + 1` and `u = false`, the assumed successful reception resets using a fresh source
sample `j' ~ P ^ (τ₁ + τ₂)(i, ·)`, guaranteeing unichain ergodicity for every deterministic rule. -/
def truncResetSampleStepPMF {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) : PMF (TruncAoDState X M₁ M₂) :=
  if u then
    truncAoDStepPMF P hP q hq₀ hq₁ s true
  else
    if hs₂ : s.2.1.val < M₂ then
      (channelPMF q hq₀ hq₁).map fun succ ↦
        let next₂ : Fin (M₂ + 1) := ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
        if succ then (0, next₂, s.2.2.2, s.2.2.2) else (s.1, next₂, s.2.2.1, s.2.2.2)
    else
      (rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1).map
        fun j' ↦ (0, 0, j', j')

lemma truncResetSampleStepPMF_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) :
    truncResetSampleStepPMF P hP q hq₀ hq₁ s u =
      if u then
        truncAoDStepPMF P hP q hq₀ hq₁ s true
      else
        if hs₂ : s.2.1.val < M₂ then
          (channelPMF q hq₀ hq₁).map fun succ ↦
            let next₂ : Fin (M₂ + 1) := ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
            if succ then (0, next₂, s.2.2.2, s.2.2.2) else (s.1, next₂, s.2.2.1, s.2.2.2)
        else
          (rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1).map
            fun j' ↦ (0, 0, j', j') :=
  (rfl)

/-- Real-valued MDP transition kernel associated with `truncResetSampleStepPMF`. -/
def truncResetSampleKernel {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) (s' : TruncAoDState X M₁ M₂) : ℝ :=
  (truncResetSampleStepPMF P hP q hq₀ hq₁ s u s').toReal

lemma truncResetSampleKernel_def {X : Type*} [Fintype X] [DecidableEq X] {M₁ M₂ : ℕ}
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : TruncAoDState X M₁ M₂) (u : Bool) (s' : TruncAoDState X M₁ M₂) :
    truncResetSampleKernel P hP q hq₀ hq₁ s u s' =
      (truncResetSampleStepPMF P hP q hq₀ hq₁ s u s').toReal :=
  (rfl)

private lemma isMDPTransitionKernel_of_pmf {S A : Type*} [Fintype S]
    (K : S → A → PMF S) :
    IsMDPTransitionKernel (fun s a s' ↦ (K s a s').toReal) := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  have hsum1 : ∑ s' : S, K s a s' = 1 := by
    simpa only [tsum_fintype] using (K s a).tsum_coe
  rw [← ENNReal.toReal_sum fun s' _ ↦ (K s a).apply_ne_top s', hsum1, ENNReal.toReal_one]

theorem isMDPTransitionKernel_truncAoDKernel {X : Type*} [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) :
    IsMDPTransitionKernel (truncAoDKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁) :=
  isMDPTransitionKernel_of_pmf (truncAoDStepPMF P hP q hq₀ hq₁)

theorem isMDPTransitionKernel_truncResetSampleKernel {X : Type*} [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) :
    IsMDPTransitionKernel (truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁) :=
  isMDPTransitionKernel_of_pmf (truncResetSampleStepPMF P hP q hq₀ hq₁)

private lemma pow_succ_pos_of_forall_pos {X : Type*} [Nonempty X] [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : ∀ i j, 0 < P i j) :
    ∀ (k : ℕ) (i j : X), 0 < (P ^ (k + 1)) i j
  | 0, i, j => by simpa using hP i j
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
    exact Finset.sum_pos (fun m _ ↦ mul_pos (pow_succ_pos_of_forall_pos hP k i m) (hP m j)) hne

private lemma exists_pow_pos_of_rank {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (y₀ : S) (rank : S → ℕ)
    (hstep : ∀ s : S, 0 < M s y₀ ∨ ∃ s' : S, 0 < M s s' ∧ rank s' < rank s) :
    ∀ s : S, ∃ n : ℕ, 0 < (M ^ n) s y₀ := by
  intro s
  have hind : ∀ (r : ℕ) (s : S), rank s = r → ∃ n : ℕ, 0 < (M ^ n) s y₀ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro s hr
      rcases hstep s with hdir | ⟨s', hss', hlt⟩
      · exact ⟨1, by simpa using hdir⟩
      · obtain ⟨n, hn⟩ := ih (rank s') (hr ▸ hlt) s' rfl
        refine ⟨1 + n, ?_⟩
        rw [pow_add, pow_one, Matrix.mul_apply]
        have hnn : ∀ w ∈ Finset.univ, 0 ≤ M s w * (M ^ n) w y₀ := fun w _ ↦
          mul_nonneg (hM.nonneg s w) (isStochasticMatrix_pow hM n |>.nonneg w y₀)
        have hle : M s s' * (M ^ n) s' y₀ ≤ ∑ w : S, M s w * (M ^ n) w y₀ :=
          Finset.single_le_sum hnn (Finset.mem_univ s')
        exact lt_of_lt_of_le (mul_pos hss' hn) hle
  exact hind (rank s) s rfl

private lemma truncAoDStepPMF_true_zero_pos {X : Type*} [Nonempty X] [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hPpos : ∀ i j, 0 < P i j) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    (s : TruncAoDState X M₁ M₂) (j' : X) :
    0 < (truncAoDStepPMF P hP q hq₀ hq₁ s true (0, 0, j', j')).toReal := by
  classical
  have h1 : (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' * q ≤
      (truncAoDStepPMF P hP q hq₀ hq₁ s true (0, 0, j', j')).toReal := by
    have hPnn : 0 ≤ (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' :=
      (isStochasticMatrix_pow hP _).nonneg _ _
    let g : X → Bool → TruncAoDState X M₁ M₂ := fun a succ ↦
      if succ then (0, 0, a, a)
      else if hΔ : s.1.val + s.2.1.val + 1 ≤ M₁ then
        (⟨s.1.val + s.2.1.val + 1, Nat.lt_succ_of_le hΔ⟩, 0, s.2.2.1, a)
      else (0, 0, a, a)
    have hchan :
        channelPMF q hq₀ hq₁ true ≤ ((channelPMF q hq₀ hq₁).map (g j')) (0, 0, j', j') := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ true)
      dsimp only [g]
      simp only [↓reduceIte, le_rfl]
    have hterm :
        ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' * q) ≤
          truncAoDStepPMF P hP q hq₀ hq₁ s true (0, 0, j', j') := by
      rw [truncAoDStepPMF_def]
      simp only [↓reduceIte, PMF.bind_apply]
      calc ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' * q)
          = ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j') *
              channelPMF q hq₀ hq₁ true := by
            rw [channelPMF_true, ENNReal.ofReal_mul hPnn]
        _ ≤ rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1 j' *
              ((channelPMF q hq₀ hq₁).map (g j')) (0, 0, j', j') := by
            rw [rowPMF_apply]
            exact mul_le_mul_of_nonneg_left hchan zero_le
        _ ≤ _ := le_tsum (fun a : X ↦
            rowPMF (P ^ (s.1.val + s.2.1.val + 1)) (isStochasticMatrix_pow hP _) s.2.2.1 a *
              ((channelPMF q hq₀ hq₁).map (g a)) (0, 0, j', j')) j'
    calc (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' * q
        = (ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 j' * q)).toReal :=
          (ENNReal.toReal_ofReal (mul_nonneg hPnn hq₀)).symm
      _ ≤ (truncAoDStepPMF P hP q hq₀ hq₁ s true (0, 0, j', j')).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _) hterm
  exact lt_of_lt_of_le (mul_pos (pow_succ_pos_of_forall_pos hPpos _ _ _) hq) h1

private lemma truncAoDStepPMF_false_succ_pos {X : Type*} [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    (s : TruncAoDState X M₁ M₂) (hs₂ : s.2.1.val < M₂) :
    0 < (truncAoDStepPMF P hP q hq₀ hq₁ s false
      (0, ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩, s.2.2.2, s.2.2.2)).toReal := by
  classical
  let s' : TruncAoDState X M₁ M₂ :=
    (0, ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩, s.2.2.2, s.2.2.2)
  have hterm : ENNReal.ofReal q ≤ truncAoDStepPMF P hP q hq₀ hq₁ s false s' := by
    rw [truncAoDStepPMF_def]
    simp only [Bool.false_eq_true, ↓reduceIte, hs₂, ↓reduceDIte, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ true)
    dsimp only [s']
    simp only [↓reduceIte, channelPMF_true, le_rfl]
  have hreal : q ≤ (truncAoDStepPMF P hP q hq₀ hq₁ s false s').toReal := calc
    q = (ENNReal.ofReal q).toReal := (ENNReal.toReal_ofReal hq₀).symm
    _ ≤ (truncAoDStepPMF P hP q hq₀ hq₁ s false s').toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hterm
  exact hq.trans_le hreal

/-- **Global unichain MDP theorem (`IsUnichainMDP`) for the overflow-sampling truncated AoD MDP**:
whenever `P` is entrywise positive (`0 < P i j`), `0 < q`, and `Nonempty X`, every deterministic
policy induces a unichain transition matrix (`isUnichainMDP_iff`). -/
theorem isUnichainMDP_truncResetSampleKernel {X : Type*} [Nonempty X] [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hPpos : ∀ i j, 0 < P i j)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q) :
    IsUnichainMDP (truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁) := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  refine ⟨isMDPTransitionKernel_truncResetSampleKernel P hP q hq₀ hq₁, fun d ↦ ?_⟩
  let M : Matrix (TruncAoDState X M₁ M₂) (TruncAoDState X M₁ M₂) ℝ :=
    Matrix.of fun s s' ↦ truncResetSampleKernel P hP q hq₀ hq₁ s (d s) s'
  have hM : IsStochasticMatrix M := by
    dsimp only [M]
    simpa only [← mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq] using
      isStochasticMatrix_mdpPolicyTransitionMatrix
        (isMDPTransitionKernel_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁)
        (isStochasticMatrix_deterministicPolicyMatrix d)
  let x₀ : X := Classical.arbitrary X
  let y₀ : TruncAoDState X M₁ M₂ := (0, 0, x₀, x₀)
  refine (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨y₀, ?_⟩
  refine exists_pow_pos_of_rank hM y₀ (fun s ↦ M₂ - s.2.1.val) fun s ↦ ?_
  cases hd : d s with
  | true =>
    left
    change 0 < (truncResetSampleStepPMF P hP q hq₀ hq₁ s (d s) y₀).toReal
    rw [hd, truncResetSampleStepPMF_def]
    simp only [↓reduceIte]
    exact truncAoDStepPMF_true_zero_pos hP hPpos hq₀ hq₁ hq s x₀
  | false =>
    by_cases hs₂ : s.2.1.val < M₂
    · right
      let s' : TruncAoDState X M₁ M₂ :=
        (0, ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩, s.2.2.2, s.2.2.2)
      refine ⟨s', ?_, by dsimp [s']; omega⟩
      change 0 < (truncResetSampleStepPMF P hP q hq₀ hq₁ s (d s) s').toReal
      rw [hd, truncResetSampleStepPMF_def]
      simp only [Bool.false_eq_true, hs₂, ↓reduceIte, ↓reduceDIte]
      have hsame :
          (truncAoDStepPMF P hP q hq₀ hq₁ s false s').toReal =
            (((channelPMF q hq₀ hq₁).map fun succ ↦
              let next₂ : Fin (M₂ + 1) := ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
              if succ then (0, next₂, s.2.2.2, s.2.2.2)
              else (s.1, next₂, s.2.2.1, s.2.2.2)) s').toReal := by
        rw [truncAoDStepPMF_def]
        simp only [Bool.false_eq_true, hs₂, ↓reduceIte, ↓reduceDIte]
      rw [← hsame]
      exact truncAoDStepPMF_false_succ_pos hP hq₀ hq₁ hq s hs₂
    · left
      have hterm :
          ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 x₀) ≤
            truncResetSampleStepPMF P hP q hq₀ hq₁ s (d s) y₀ := by
        rw [hd, truncResetSampleStepPMF_def]
        simp only [Bool.false_eq_true, hs₂, ↓reduceIte, ↓reduceDIte, PMF.map_apply]
        refine le_trans ?_ (le_tsum _ x₀)
        dsimp only [y₀]
        simp only [↓reduceIte, rowPMF_apply, le_rfl]
      have hnn : 0 ≤ (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 x₀ :=
        (isStochasticMatrix_pow hP _).nonneg _ _
      have hreal : (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 x₀ ≤
          (truncResetSampleStepPMF P hP q hq₀ hq₁ s (d s) y₀).toReal := calc
        (P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 x₀
            = (ENNReal.ofReal ((P ^ (s.1.val + s.2.1.val + 1)) s.2.2.1 x₀)).toReal :=
              (ENNReal.toReal_ofReal hnn).symm
        _ ≤ (truncResetSampleStepPMF P hP q hq₀ hq₁ s (d s) y₀).toReal :=
              ENNReal.toReal_mono (PMF.apply_ne_top _ _) hterm
      exact lt_of_lt_of_le (pow_succ_pos_of_forall_pos hPpos _ _ _) hreal

/-- For literal `truncAoDKernel`, any stationary policy `π` that assigns positive sampling
probability on each `(0, ·, j, j)` cycle induces a unichain transition matrix whenever `0 < P`
and `0 < q`. -/
theorem isUnichain_mdpPolicyTransitionMatrix_truncAoDKernel {X : Type*} [Nonempty X] [Fintype X]
    [DecidableEq X] {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hPpos : ∀ i j, 0 < P i j) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    {π : Matrix (TruncAoDState X M₁ M₂) Bool ℝ} (hπ : IsStochasticMatrix π)
    (hsample : ∀ j : X, ∃ k : Fin (M₂ + 1), 0 < π (0, k, j, j) true) :
    (mdpPolicyTransitionMatrix (truncAoDKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁)
      π).IsUnichain := by
  classical
  let K := truncAoDKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁
  let M : Matrix (TruncAoDState X M₁ M₂) (TruncAoDState X M₁ M₂) ℝ :=
    mdpPolicyTransitionMatrix K π
  have hK := isMDPTransitionKernel_truncAoDKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hK hπ
  let x₀ : X := Classical.arbitrary X
  let y₀ : TruncAoDState X M₁ M₂ := (0, 0, x₀, x₀)
  choose kStar hkStar using hsample
  let distCycle (k kTarget : Fin (M₂ + 1)) : ℕ :=
    (kTarget.val + (M₂ + 1) - k.val) % (M₂ + 1)
  let rank (s : TruncAoDState X M₁ M₂) : ℕ :=
    if s.1 = 0 ∧ s.2.2.1 = s.2.2.2 then distCycle s.2.1 (kStar s.2.2.2)
    else (M₂ + 2) + (M₂ - s.2.1.val)
  have hEntry_ge (s s' : TruncAoDState X M₁ M₂) (b : Bool) : K s b s' * π s b ≤ M s s' := by
    dsimp only [M]
    rw [mdpPolicyTransitionMatrix_apply, Fintype.sum_bool]
    cases b with
    | false => linarith [mul_nonneg (hK.nonneg s true s') (hπ.nonneg s true)]
    | true => linarith [mul_nonneg (hK.nonneg s false s') (hπ.nonneg s false)]
  refine (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨y₀, ?_⟩
  refine exists_pow_pos_of_rank hM y₀ rank fun s ↦ ?_
  by_cases htrue : 0 < π s true
  · left
    exact lt_of_lt_of_le (mul_pos (truncAoDStepPMF_true_zero_pos hP hPpos hq₀ hq₁ hq s x₀) htrue)
      (hEntry_ge s y₀ true)
  · have hpi_t : π s true = 0 := le_antisymm (not_lt.mp htrue) (hπ.nonneg s true)
    have hpi_f : π s false = 1 := by
      have hsum : π s true + π s false = 1 := by simpa [Fintype.sum_bool] using hπ.row_sum s
      linarith
    by_cases hcyc : s.1 = 0 ∧ s.2.2.1 = s.2.2.2
    · right
      have hne_k : s.2.1 ≠ kStar s.2.2.2 := by
        intro heq
        have hpos := hkStar s.2.2.2
        have hseq : s = (0, kStar s.2.2.2, s.2.2.2, s.2.2.2) := by
          rcases s with ⟨s1, s2, si, sj⟩
          dsimp at hcyc heq
          rcases hcyc with ⟨h1, h2⟩
          subst h1 h2 heq
          rfl
        rw [← hseq] at hpos
        linarith
      have hdist_pos : 0 < distCycle s.2.1 (kStar s.2.2.2) := by
        dsimp only [distCycle]
        have hlt1 : s.2.1.val < M₂ + 1 := s.2.1.isLt
        have hlt2 : (kStar s.2.2.2).val < M₂ + 1 := (kStar s.2.2.2).isLt
        have hne_val : s.2.1.val ≠ (kStar s.2.2.2).val := fun h ↦ hne_k (Fin.ext h)
        by_cases hk_le : (kStar s.2.2.2).val < s.2.1.val
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hadd : (kStar s.2.2.2).val + (M₂ + 1) - s.2.1.val =
              (M₂ + 1) + ((kStar s.2.2.2).val - s.2.1.val) := by omega
          rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      by_cases hs₂ : s.2.1.val < M₂
      · let s' : TruncAoDState X M₁ M₂ :=
          (0, ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩, s.2.2.2, s.2.2.2)
        have hs'_pos : 0 < M s s' := by
          have hk := truncAoDStepPMF_false_succ_pos hP hq₀ hq₁ hq s hs₂
          have hk' : 0 < K s false s' * π s false := by rw [hpi_f, mul_one]; exact hk
          exact lt_of_lt_of_le hk' (hEntry_ge s s' false)
        have hrank_s : rank s = distCycle s.2.1 (kStar s.2.2.2) := by
          dsimp [rank]; simp only [hcyc, and_self, ↓reduceIte]
        have hrank_s' : rank s' = distCycle ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
            (kStar s.2.2.2) := by
          dsimp [rank, s']; simp only [and_self, ↓reduceIte]
        have hlt_rank : rank s' < rank s := by
          rw [hrank_s, hrank_s']
          dsimp only [distCycle]
          have h1 : (kStar s.2.2.2).val + (M₂ + 1) - (s.2.1.val + 1) =
              ((kStar s.2.2.2).val + (M₂ + 1) - s.2.1.val) - 1 := by omega
          rw [h1]
          have hlt2 : (kStar s.2.2.2).val < M₂ + 1 := (kStar s.2.2.2).isLt
          have hlt1 : s.2.1.val < M₂ + 1 := s.2.1.isLt
          have heq_ne : s.2.1.val ≠ (kStar s.2.2.2).val := fun h ↦ hne_k (Fin.ext h)
          by_cases hk_le : (kStar s.2.2.2).val < s.2.1.val
          · have hsub1 : (kStar s.2.2.2).val + (M₂ + 1) - s.2.1.val < M₂ + 1 := by omega
            rw [Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hk_gt : s.2.1.val + 1 ≤ (kStar s.2.2.2).val := by omega
            have hadd1 : (kStar s.2.2.2).val + (M₂ + 1) - s.2.1.val =
                (M₂ + 1) + ((kStar s.2.2.2).val - s.2.1.val) := by omega
            have hadd2 : (kStar s.2.2.2).val + (M₂ + 1) - s.2.1.val - 1 =
                (M₂ + 1) + ((kStar s.2.2.2).val - s.2.1.val - 1) := by omega
            rw [hadd2, hadd1, Nat.add_mod_left, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        exact ⟨s', hs'_pos, hrank_s.symm ▸ hlt_rank⟩
      · let s' : TruncAoDState X M₁ M₂ := (0, 0, s.2.2.2, s.2.2.2)
        have hK1 : K s false s' = 1 := by
          dsimp only [K, truncAoDKernel]
          rw [truncAoDStepPMF_def]
          simp only [Bool.false_eq_true, hs₂, ↓reduceIte, ↓reduceDIte]
          simp [s']
        have hs'_pos : 0 < M s s' := by
          have hk' : 0 < K s false s' * π s false := by rw [hK1, hpi_f, mul_one]; exact one_pos
          exact lt_of_lt_of_le hk' (hEntry_ge s s' false)
        have hrank_s : rank s = distCycle s.2.1 (kStar s.2.2.2) := by
          dsimp [rank]; simp only [hcyc, and_self, ↓reduceIte]
        have hrank_s' : rank s' = distCycle 0 (kStar s.2.2.2) := by
          dsimp [rank, s']; simp only [and_self, ↓reduceIte]
        have hs2_eq : s.2.1.val = M₂ := by have := s.2.1.isLt; omega
        have hlt_rank : rank s' < rank s := by
          rw [hrank_s, hrank_s']
          dsimp only [distCycle]
          have hk_lt : (kStar s.2.2.2).val < M₂ + 1 := (kStar s.2.2.2).isLt
          have hne_M2 : (kStar s.2.2.2).val ≠ M₂ := fun h ↦ hne_k (Fin.ext (hs2_eq.trans h.symm))
          rw [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt, hs2_eq]
          have hsub : (kStar s.2.2.2).val + (M₂ + 1) - M₂ = (kStar s.2.2.2).val + 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
          omega
        exact ⟨s', hs'_pos, hlt_rank⟩
    · right
      have hrank_s : rank s = (M₂ + 2) + (M₂ - s.2.1.val) := by
        dsimp [rank]; simp only [hcyc, ↓reduceIte]
      by_cases hs₂ : s.2.1.val < M₂
      · let s' : TruncAoDState X M₁ M₂ :=
          (0, ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩, s.2.2.2, s.2.2.2)
        have hs'_pos : 0 < M s s' := by
          have hk := truncAoDStepPMF_false_succ_pos hP hq₀ hq₁ hq s hs₂
          have hk' : 0 < K s false s' * π s false := by rw [hpi_f, mul_one]; exact hk
          exact lt_of_lt_of_le hk' (hEntry_ge s s' false)
        have hrank_s' : rank s' = distCycle ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩
            (kStar s.2.2.2) := by
          dsimp [rank, s']; simp only [and_self, ↓reduceIte]
        have hmod_lt : distCycle ⟨s.2.1.val + 1, Nat.succ_lt_succ hs₂⟩ (kStar s.2.2.2) < M₂ + 1 :=
          Nat.mod_lt _ (Nat.succ_pos M₂)
        exact ⟨s', hs'_pos, by rw [hrank_s, hrank_s']; omega⟩
      · let s' : TruncAoDState X M₁ M₂ := (0, 0, s.2.2.2, s.2.2.2)
        have hK1 : K s false s' = 1 := by
          dsimp only [K, truncAoDKernel]
          rw [truncAoDStepPMF_def]
          simp only [Bool.false_eq_true, hs₂, ↓reduceIte, ↓reduceDIte]
          simp [s']
        have hs'_pos : 0 < M s s' := by
          have hk' : 0 < K s false s' * π s false := by rw [hK1, hpi_f, mul_one]; exact one_pos
          exact lt_of_lt_of_le hk' (hEntry_ge s s' false)
        have hrank_s' : rank s' = distCycle 0 (kStar s.2.2.2) := by
          dsimp [rank, s']; simp only [and_self, ↓reduceIte]
        have hmod_lt : distCycle 0 (kStar s.2.2.2) < M₂ + 1 := Nat.mod_lt _ (Nat.succ_pos M₂)
        exact ⟨s', hs'_pos, by rw [hrank_s, hrank_s']; omega⟩

/-- Separation witness: because the all-wait rule `d ≡ false` preserves the sampled state `s.2.2.2`
under `truncAoDKernel`, literal `truncAoDKernel` is **not** `IsUnichainMDP` when `Nontrivial X`.
-/
theorem not_isUnichainMDP_truncAoDKernel {X : Type*} [Nontrivial X] [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) :
    ¬ IsUnichainMDP (truncAoDKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁) := by
  intro hU
  let d : TruncAoDState X M₁ M₂ → Bool := fun _ ↦ false
  let M : Matrix (TruncAoDState X M₁ M₂) (TruncAoDState X M₁ M₂) ℝ :=
    mdpPolicyTransitionMatrix (truncAoDKernel P hP q hq₀ hq₁) (deterministicPolicyMatrix d)
  have hMd : M.IsUnichain := hU.isUnichain_deterministic d
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hMd.isStochasticMatrix).mp hMd
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let s₀ : TruncAoDState X M₁ M₂ :=
    (0, 0, if y.2.2.2 = x₀ then x₁ else x₀, if y.2.2.2 = x₀ then x₁ else x₀)
  have hs₀_ne : s₀.2.2.2 ≠ y.2.2.2 := by
    dsimp [s₀]
    split_ifs with h
    · exact fun h' ↦ hne (h' ▸ h).symm
    · exact Ne.symm h
  have hstep : ∀ (a b : TruncAoDState X M₁ M₂), a.2.2.2 ≠ b.2.2.2 → M a b = 0 := by
    intro a b hab
    dsimp only [M]
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    dsimp only [d, truncAoDKernel]
    rw [truncAoDStepPMF_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with ha₂
    · rw [PMF.map_apply, ENNReal.toReal_eq_zero_iff]
      left
      rw [tsum_eq_zero_iff]
      intro succ
      have hneq : b ≠
          (if succ then (0, ⟨a.2.1.val + 1, Nat.succ_lt_succ ha₂⟩, a.2.2.2, a.2.2.2)
           else (a.1, ⟨a.2.1.val + 1, Nat.succ_lt_succ ha₂⟩, a.2.2.1, a.2.2.2)) := fun h ↦ by
        cases succ
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hab (by rw [h])
        · simp only [↓reduceIte] at h; exact hab (by rw [h])
      simp only [hneq, ↓reduceIte]
    · have hneq : b ≠ (0, 0, a.2.2.2, a.2.2.2) := fun h ↦ hab (by rw [h])
      rw [PMF.pure_apply]
      simp [hneq]
  have hpow : ∀ (n : ℕ) (a b : TruncAoDState X M₁ M₂), a.2.2.2 ≠ b.2.2.2 → (M ^ n) a b = 0 := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have hne_st : a ≠ b := fun h ↦ hab (by rw [h])
      simp [hne_st]
    | succ n ih =>
      intro a b hab
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwa : a.2.2.2 = w.2.2.2
      · rw [ih w b (hwa ▸ hab), mul_zero]
      · rw [hstep a w hwa, zero_mul]
  obtain ⟨n, hn⟩ := hy s₀
  linarith [hpow n s₀ y hs₀_ne]

end TruncatedKernels

/-! ### 3. CMDP Strong Duality and Beutler–Ross Randomization on Truncated AoD MDPs -/

section TruncatedCMDP

private lemma truncResetSample_feasible_of_nonneg {X : Type*} [Nonempty X] [Fintype X]
    [DecidableEq X] {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hPpos : ∀ i j, 0 < P i j) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    {ν : ℝ} (hν : 0 ≤ ν) :
    let hU := isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq
    ∃ (π : Matrix (TruncAoDState X M₁ M₂) Bool ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost truncActionCost (hU.isUnichain_stochastic hπ) ≤ ν := by
  let hU := isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq
  let d₀ : TruncAoDState X M₁ M₂ → Bool := fun _ ↦ false
  let π₀ := deterministicPolicyMatrix d₀
  have hπ₀ : IsStochasticMatrix π₀ := isStochasticMatrix_deterministicPolicyMatrix d₀
  have hu₀ : policyAverageCost truncActionCost (hU.isUnichain_stochastic hπ₀) = 0 := by
    rw [policyAverageCost_def]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hcost : mdpPolicyCost truncActionCost π₀ s = 0 := by
      simp [mdpPolicyCost_apply, π₀, deterministicPolicyMatrix_apply, d₀]
    rw [hcost, mul_zero]
  exact ⟨π₀, hπ₀, hu₀.le.trans hν⟩

/-- **Strong Lagrangian duality on the finite truncated AoD MDP**: under `truncResetSampleKernel`
with `0 < P`, `0 < q`, and any nonnegative sampling budget `0 ≤ ν`, `d ≡ false` is feasible
(`g_u = 0 ≤ ν`) and there exist `λ* ≥ 0` and an optimal stationary policy `π*` achieving zero
duality gap and optimality over all stationary policies and nonstationary Markov strategies. -/
theorem truncAoD_unichain_cmdp_strong_duality {X : Type*} [Nonempty X] [Fintype X] [DecidableEq X]
    {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hPpos : ∀ i j, 0 < P i j)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    (c : TruncAoDState X M₁ M₂ → Bool → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    let hU := isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq
    let u : TruncAoDState X M₁ M₂ → Bool → ℝ := truncActionCost
    ∃ (lamStar : ℝ) (πStar : Matrix (TruncAoDState X M₁ M₂) Bool ℝ)
        (hπStar : IsStochasticMatrix πStar),
      let hPπStar := hU.isUnichain_stochastic hπStar
      0 ≤ lamStar ∧
      policyAverageCost u hPπStar ≤ ν ∧
      lamStar * (policyAverageCost u hPπStar - ν) = 0 ∧
      policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * ν ∧
      (∀ (π : Matrix (TruncAoDState X M₁ M₂) Bool ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix (TruncAoDState X M₁ M₂) Bool ℝ), IsMarkovStrategy σ →
        ∀ s : TruncAoDState X M₁ M₂,
          Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
            mdpStrategyTransitionOp (truncResetSampleKernel P hP q hq₀ hq₁) σ t
              (mdpPolicyCost u (σ t)) s) Filter.atTop ≤ ν →
          policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N,
              mdpStrategyTransitionOp (truncResetSampleKernel P hP q hq₀ hq₁) σ t
                (mdpPolicyCost c (σ t)) s) Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c hPπStar) := by
  dsimp only
  exact unichain_cmdp_strong_duality
    (isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq)
    c truncActionCost ν (truncResetSample_feasible_of_nonneg hP hPpos hq₀ hq₁ hq hν)

/-- **Beutler–Ross two-policy / single-state randomization on the finite truncated AoD MDP
(`main.tex:222`)**: either the unconstrained optimal rule `λ* = 0` is already feasible, or there
exist `λ* > 0`, `q* ∈ [0, 1]`, and two `λ*`-optimal deterministic rules `dMinus, dPlus`
differing at **at most one state** `s₀ : TruncAoDState X M₁ M₂` whose mixture attains `g_u = ν`
and CMDP optimality. -/
theorem truncAoD_beutler_ross_single_state_randomization {X : Type*} [Nonempty X] [Fintype X]
    [DecidableEq X] {M₁ M₂ : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hPpos : ∀ i j, 0 < P i j) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : 0 < q)
    (c : TruncAoDState X M₁ M₂ → Bool → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    let P_K := truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) P hP q hq₀ hq₁
    let hU := isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq
    let u : TruncAoDState X M₁ M₂ → Bool → ℝ := truncActionCost
    (∃ d : TruncAoDState X M₁ M₂ → Bool,
      policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c ∧
      policyAverageCost u (hU.isUnichain_deterministic d) ≤ ν ∧
      (∀ (π : Matrix (TruncAoDState X M₁ M₂) Bool ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c (hU.isUnichain_deterministic d) ≤
            policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix (TruncAoDState X M₁ M₂) Bool ℝ), IsMarkovStrategy σ →
        ∀ s : TruncAoDState X M₁ M₂,
          Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P_K σ t (mdpPolicyCost u (σ t)) s)
            Filter.atTop ≤ ν →
          policyAverageCost c (hU.isUnichain_deterministic d) ≤
            Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
              ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P_K σ t (mdpPolicyCost c (σ t)) s)
              Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c (hU.isUnichain_deterministic d))) ∨
    (∃ (lamStar qStar : ℝ) (dMinus dPlus : TruncAoDState X M₁ M₂ → Bool),
      0 < lamStar ∧ qStar ∈ Set.Icc (0 : ℝ) 1 ∧
      (∃ s₀ : TruncAoDState X M₁ M₂, ∀ s ≠ s₀, dMinus s = dPlus s) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      ∃ (hπStar : IsStochasticMatrix
          (stochasticPolicyMix (deterministicPolicyMatrix dMinus)
            (deterministicPolicyMatrix dPlus) qStar)),
        let hPπStar := hU.isUnichain_stochastic hπStar
        policyAverageCost (c + lamStar • u) hPπStar = optimalAverageCost hU (c + lamStar • u) ∧
        policyAverageCost u hPπStar = ν ∧
        policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * ν ∧
        (∀ (π : Matrix (TruncAoDState X M₁ M₂) Bool ℝ) (hπ : IsStochasticMatrix π),
          policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
            policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
        (∀ (σ : ℕ → Matrix (TruncAoDState X M₁ M₂) Bool ℝ), IsMarkovStrategy σ →
          ∀ s : TruncAoDState X M₁ M₂,
            Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
              ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P_K σ t (mdpPolicyCost u (σ t)) s)
              Filter.atTop ≤ ν →
            policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
              ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P_K σ t (mdpPolicyCost c (σ t)) s)
              Filter.atTop) ∧
        IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
          (policyAverageCost c hPπStar)) := by
  dsimp only
  exact beutler_ross_single_state_randomization
    (isUnichainMDP_truncResetSampleKernel (M₁ := M₁) (M₂ := M₂) hP hPpos hq₀ hq₁ hq)
    c truncActionCost ν (truncResetSample_feasible_of_nonneg hP hPpos hq₀ hq₁ hq hν)

end TruncatedCMDP

/-! ### 4. Section III 2-State Numerical Witness (`main.tex:297`) -/

section SectionIIIWitness

/-- Section III asymmetric 2-state DTMC transition matrix (`main.tex:297`:
`p_{01} = 0.02 = 1/50`, `p_{10} = 0.01 = 1/100`). -/
def numTwoStateP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![49 / 50, 1 / 50; 1 / 100, 99 / 100]

lemma numTwoStateP_def : numTwoStateP = !![49 / 50, 1 / 50; 1 / 100, 99 / 100] := (rfl)

theorem numTwoStateP_pos (i j : Fin 2) : 0 < numTwoStateP i j := by
  fin_cases i <;> fin_cases j <;> norm_num [numTwoStateP]

theorem isStochasticMatrix_numTwoStateP : IsStochasticMatrix numTwoStateP := by
  refine ⟨fun i j ↦ (numTwoStateP_pos i j).le, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [numTwoStateP, Fin.sum_univ_two]

theorem isErgodicDTMC_numTwoStateP : IsErgodicDTMC numTwoStateP := by
  have hprim : numTwoStateP.IsPrimitive :=
    ⟨fun i j ↦ (numTwoStateP_pos i j).le, 1, Nat.one_pos, fun i j ↦ by
      simpa using numTwoStateP_pos i j⟩
  have hia := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic numTwoStateP).mp hprim
  rw [isErgodicDTMC_iff]
  exact ⟨isStochasticMatrix_numTwoStateP, hia.1, hia.2⟩

/-- Concrete Section III truncated AoD CMDP witness (`main.tex:297`: `p01 = 1/50`, `p10 = 1/100`,
`q = 4/5`, `ν = 1/10`, `M₁ = M₂ = 19` corresponding to `τ₂ ∈ {1, ..., 20}`): establishes
`IsErgodicDTMC`, `IsUnichainMDP`, strong Lagrangian duality, and Beutler–Ross single-state
randomization for `truncRepairedAoDCost` (as well as `truncAoDCost`). -/
theorem numTwoState_truncAoD_witness :
    IsErgodicDTMC numTwoStateP ∧
      IsUnichainMDP (truncResetSampleKernel (M₁ := 19) (M₂ := 19) numTwoStateP
        isStochasticMatrix_numTwoStateP (4 / 5) (by norm_num) (by norm_num)) ∧
      (∃ (lamStar : ℝ) (πStar : Matrix (TruncAoDState (Fin 2) 19 19) Bool ℝ)
          (hπStar : IsStochasticMatrix πStar),
        let hU := isUnichainMDP_truncResetSampleKernel (M₁ := 19) (M₂ := 19)
          isStochasticMatrix_numTwoStateP numTwoStateP_pos (by norm_num) (by norm_num)
          (by norm_num : (0 : ℝ) < 4 / 5)
        let u : TruncAoDState (Fin 2) 19 19 → Bool → ℝ := truncActionCost
        let c := truncRepairedAoDCost (M₁ := 19) (M₂ := 19) numTwoStateP (4 / 5)
        let hPπStar := hU.isUnichain_stochastic hπStar
        0 ≤ lamStar ∧
        policyAverageCost u hPπStar ≤ 1 / 10 ∧
        lamStar * (policyAverageCost u hPπStar - 1 / 10) = 0 ∧
        policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * (1 / 10) ∧
        (∀ (π : Matrix (TruncAoDState (Fin 2) 19 19) Bool ℝ) (hπ : IsStochasticMatrix π),
          policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ 1 / 10 →
            policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ))) := by
  refine ⟨isErgodicDTMC_numTwoStateP,
    isUnichainMDP_truncResetSampleKernel (M₁ := 19) (M₂ := 19)
      isStochasticMatrix_numTwoStateP numTwoStateP_pos (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5), ?_⟩
  obtain ⟨lamStar, πStar, hπStar, h0, h1, h2, h3, h4, _, _⟩ :=
    truncAoD_unichain_cmdp_strong_duality (M₁ := 19) (M₂ := 19)
      isStochasticMatrix_numTwoStateP numTwoStateP_pos (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5)
      (truncRepairedAoDCost (M₁ := 19) (M₂ := 19) numTwoStateP (4 / 5))
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
  exact ⟨lamStar, πStar, hπStar, h0, h1, h2, h3, h4⟩

end SectionIIIWitness

end Papers.arxiv_2503_02285

end
end
