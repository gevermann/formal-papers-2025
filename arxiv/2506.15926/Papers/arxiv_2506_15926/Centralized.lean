module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.Concentration
public import Papers.arxiv_2506_15926.ExtendedGS

import Mathlib.Tactic

/-!
# Centralized Two-Sided Matching Bandit (`arxiv-2506.15926`, §3 and Appendix B)

This module formalizes Section 3 (*Centralized Two-Sided Matching Bandit*) and Appendix B
(`appendix_upper.tex:27–112`) of Soumya Basu, *"Competing Bandits in Matching Markets via Super
Stability"* (`arXiv:2506.15926v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.15926».exploreMatching`, `Papers.«arxiv-2506.15926».exploreCount`,
  `Papers.«arxiv-2506.15926».IsCentralizedMatch`, `Papers.«arxiv-2506.15926».centralizedExec`.
- `Papers.«arxiv-2506.15926».pullCount_ge_div_of_isCentralizedMatch`.
- `Papers.«arxiv-2506.15926».lemm_contains_true`, `Papers.«arxiv-2506.15926».lemm_admissible`,
  `Papers.«arxiv-2506.15926».lemm_explore`,
  `Papers.«arxiv-2506.15926».mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some`.
- `Papers.«arxiv-2506.15926».measurableSet_goodExploreRound`,
  `Papers.«arxiv-2506.15926».thm_centralized_main`.
- `Papers.«arxiv-2506.15926».exists_centralized_two_three_subGaussianBandit`.
-/

public section

open scoped BigOperators NNReal
open MeasureTheory Relation GameTheory ProbabilityTheory

namespace Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

section RoundRobinAndAlgorithm1

/-- Round-robin exploration matching `(i + τ) mod K` for `N ≤ K` users (`centralized.tex:14`).
-/
def exploreMatching (N K : ℕ) [NeZero K] (hNK : N ≤ K) (τ : ℕ) : Fin N ≃. Fin K where
  toFun i := some ⟨(i.1 + τ) % K, Nat.mod_lt _ (NeZero.pos K)⟩
  invFun j :=
    let off := (j.1 + K - τ % K) % K
    if h : off < N then some ⟨off, h⟩ else none
  inv i j := by
    have hK : 0 < K := NeZero.pos K
    have hi : i.1 < K := lt_of_lt_of_le i.2 hNK
    have hmod : τ % K < K := Nat.mod_lt _ hK
    dsimp only; constructor
    · intro h; split_ifs at h with hlt
      · have hj : (j.1 + K - τ % K) % K = i.1 := congrArg Fin.val (Option.some.inj h)
        rw [Option.some.injEq, Fin.ext_iff]; dsimp only
        rw [← Nat.add_mod_mod, ← hj, Nat.mod_add_mod,
          show j.1 + K - τ % K + τ % K = j.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · intro h
      have hval : (i.1 + τ) % K = j.1 := congrArg Fin.val (Option.some.inj h)
      have hij : (i.1 + τ % K) % K = j.1 := (Nat.add_mod_mod i.1 τ K).trans hval
      have hoff : (j.1 + K - τ % K) % K = i.1 := by
        rw [← hij, show (i.1 + τ % K) % K + K - τ % K = (i.1 + τ % K) % K + (K - τ % K) by omega,
          Nat.mod_add_mod, show i.1 + τ % K + (K - τ % K) = i.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [dite_eq_left (hoff ▸ i.2)]; exact congrArg some (Fin.ext hoff)

@[simp]
theorem exploreMatching_apply (N K : ℕ) [NeZero K] (hNK : N ≤ K) (τ : ℕ) (i : Fin N) :
    exploreMatching N K hNK τ i = some ⟨(i.1 + τ) % K, Nat.mod_lt _ (NeZero.pos K)⟩ := by rfl

/-- Cumulative number of exploration rounds `τ_ex = N_explore` among completed rounds `k < r`
(`centralized.tex:13–15`, `appendix_upper.tex:118`). -/
noncomputable def exploreCount {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range r,
    if extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none then 1 else 0

theorem exploreCount_def {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    exploreCount m Y Ya = fun r ω ↦ ∑ k ∈ Finset.range r,
      if extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none then 1 else 0 := by
  rfl

theorem exploreCount_apply {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    exploreCount m Y Ya r ω = ∑ k ∈ Finset.range r,
      if extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none then 1 else 0 := by
  rfl

theorem exploreCount_zero {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    exploreCount m Y Ya 0 ω = 0 := by rw [exploreCount_apply, Finset.sum_range_zero]

theorem exploreCount_succ {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    exploreCount m Y Ya (r + 1) ω = exploreCount m Y Ya r ω +
      if extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none then 1 else 0 := by
  rw [exploreCount_apply, exploreCount_apply, Finset.sum_range_succ]

theorem exploreCount_mono {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ω : Ω) :
    exploreCount m Y Ya r₁ ω ≤ exploreCount m Y Ya r₂ ω := by
  rw [exploreCount_apply, exploreCount_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

/-- Predicate asserting that matching process `m` executes centralized Algorithm 1
(`\label{alg:centralized}`, `centralized.tex:4–25`). -/
def IsCentralizedMatch {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) : Prop :=
  ∀ (r : ℕ) (ω : Ω), m r ω =
    match extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) with
    | none => exploreMatching N K hNK (exploreCount m Y Ya r ω)
    | some M => M

theorem isCentralizedMatch_def {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    IsCentralizedMatch hNK m Y Ya = ∀ (r : ℕ) (ω : Ω), m r ω =
      match extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) with
      | none => exploreMatching N K hNK (exploreCount m Y Ya r ω)
      | some M => M := by rfl

theorem isCentralizedMatch_iff {Ω : Type*} {N K : ℕ} [NeZero K] {hNK : N ≤ K}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} :
    IsCentralizedMatch hNK m Y Ya ↔ ∀ (r : ℕ) (ω : Ω), m r ω =
      match extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) with
      | none => exploreMatching N K hNK (exploreCount m Y Ya r ω)
      | some M => M := by rfl

private theorem ucbLcb_congr_of_lt {Ω : Type*} {N K : ℕ}
    {m₁ m₂ : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y₁ Y₂ : ℕ → Fin N → Ω → ℝ} {Ya₁ Ya₂ : ℕ → Fin K → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hm : ∀ k < r, m₁ k ω = m₂ k ω) (hY : ∀ k < r, ∀ i, Y₁ k i ω = Y₂ k i ω)
    (hYa : ∀ k < r, ∀ j, Ya₁ k j ω = Ya₂ k j ω) :
    ucbLcbUserDag m₁ Y₁ r ω = ucbLcbUserDag m₂ Y₂ r ω ∧
      ucbLcbArmDag m₁ Ya₁ r ω = ucbLcbArmDag m₂ Ya₂ r ω ∧
      exploreCount m₁ Y₁ Ya₁ r ω = exploreCount m₂ Y₂ Ya₂ r ω := by
  have hc : ∀ k ≤ r, ∀ i j, pullCount m₁ k i j ω = pullCount m₂ k i j ω := fun k hk i j ↦ by
    simp only [pullCount_apply]; exact Finset.sum_congr rfl fun t ht ↦
      by rw [hm t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk)]
  have hu : ∀ k ≤ r, ∀ i j, empUserSum m₁ Y₁ k i j ω = empUserSum m₂ Y₂ k i j ω := fun k hk i j ↦ by
    simp only [empUserSum_apply]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := lt_of_lt_of_le (Finset.mem_range.mp ht) hk; rw [hm t ht', hY t ht' i]
  have ha : ∀ k ≤ r, ∀ j i, empArmSum m₁ Ya₁ k j i ω = empArmSum m₂ Ya₂ k j i ω := fun k hk j i ↦ by
    simp only [empArmSum_apply]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := lt_of_lt_of_le (Finset.mem_range.mp ht) hk; rw [hm t ht', hYa t ht' j]
  have hud : ∀ k ≤ r, ucbLcbUserDag m₁ Y₁ k ω = ucbLcbUserDag m₂ Y₂ k ω := fun k hk ↦ by
    funext i; ext j' j
    simp only [ucbLcbUserDag_adj, userUCB_apply, userLCB_apply, empUserMean_apply, hc k hk, hu k hk]
  have had : ∀ k ≤ r, ucbLcbArmDag m₁ Ya₁ k ω = ucbLcbArmDag m₂ Ya₂ k ω := fun k hk ↦ by
    funext j; ext i' i
    simp only [ucbLcbArmDag_adj, armUCB_apply, armLCB_apply, empArmMean_apply, hc k hk, ha k hk]
  refine ⟨hud r le_rfl, had r le_rfl, ?_⟩
  simp only [exploreCount_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hk' := (Finset.mem_range.mp hk).le; rw [hud k hk', had k hk']

/-- Canonical recursive execution `centralizedExec hNK Y Ya` of centralized Algorithm 1
driven by observation processes `(Y, Ya)`. -/
noncomputable def centralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) : Fin N ≃. Fin K :=
  let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then centralizedExec hNK Y Ya k ω' else exploreMatching N K hNK 0
  match extendedGS (ucbLcbUserDag prev Y r ω) (ucbLcbArmDag prev Ya r ω) with
  | none => exploreMatching N K hNK (exploreCount prev Y Ya r ω)
  | some M => M
termination_by r

/-- `centralizedExec` satisfies `IsCentralizedMatch` for all `(Y, Ya)`. -/
theorem isCentralizedMatch_centralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    IsCentralizedMatch hNK (centralizedExec hNK Y Ya) Y Ya := fun r ω ↦ by
  let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then centralizedExec hNK Y Ya k ω' else exploreMatching N K hNK 0
  have hcon := ucbLcb_congr_of_lt (m₁ := prev) (m₂ := centralizedExec hNK Y Ya)
    (Y₁ := Y) (Y₂ := Y) (Ya₁ := Ya) (Ya₂ := Ya) (r := r) (ω := ω)
    (fun k hk ↦ dite_eq_left hk) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  conv_lhs => rw [centralizedExec]
  rw [hcon.1, hcon.2.1, hcon.2.2]

theorem centralizedExec_eq {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    centralizedExec hNK Y Ya r ω =
      match extendedGS (ucbLcbUserDag (centralizedExec hNK Y Ya) Y r ω)
          (ucbLcbArmDag (centralizedExec hNK Y Ya) Ya r ω) with
      | none => exploreMatching N K hNK (exploreCount (centralizedExec hNK Y Ya) Y Ya r ω)
      | some M => M := isCentralizedMatch_centralizedExec hNK Y Ya r ω

private theorem exists_exploreCount_eq_of_lt {Ω : Type*} {N K : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {ω : Ω} : ∀ {r t : ℕ}, t < exploreCount m Y Ya r ω →
      ∃ k < r, extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none ∧
        exploreCount m Y Ya k ω = t
  | 0, _, ht => by rw [exploreCount_zero] at ht; omega
  | r + 1, t, ht => by
    rw [exploreCount_succ] at ht
    by_cases hnone : extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none
    · simp only [eq_true hnone, ite_true] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · obtain ⟨k, hkr, hk1, hk2⟩ := exists_exploreCount_eq_of_lt hlt
        exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩
      · exact ⟨r, Nat.lt_succ_self r, hnone, rfl⟩
    · simp only [eq_false hnone, ite_false, add_zero] at ht
      obtain ⟨k, hkr, hk1, hk2⟩ := exists_exploreCount_eq_of_lt ht
      exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩

/-- Under centralized Algorithm 1 (`N ≤ K`), after `r` completed rounds every `(i, j)` pair has
been pulled at least `⌊exploreCount / K⌋` times (`appendix_upper.tex:118`). -/
theorem pullCount_ge_div_of_isCentralizedMatch {Ω : Type*} {N K : ℕ} [NeZero K] {hNK : N ≤ K}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsCentralizedMatch hNK m Y Ya) (r : ℕ) (ω : Ω) (i : Fin N) (j : Fin K) :
    exploreCount m Y Ya r ω / K ≤ pullCount m r i j ω := by
  classical
  have hKpos : 0 < K := NeZero.pos K; have hiK : i.1 < K := lt_of_lt_of_le i.2 hNK
  let d : ℕ := (j.1 + K - i.1) % K
  have hd_mod : (i.1 + d) % K = j.1 := by
    dsimp only [d]; rw [Nat.add_mod_mod, show i.1 + (j.1 + K - i.1) = j.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hspec : ∀ q : Fin (exploreCount m Y Ya r ω / K),
      ∃ k < r, extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none ∧
        exploreCount m Y Ya k ω = q.1 * K + d := fun q ↦ by
    apply exists_exploreCount_eq_of_lt
    have h1 : q.1 * K + d < (q.1 + 1) * K := by
      have := Nat.mod_lt (j.1 + K - i.1) hKpos; rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le (h1.trans_le (Nat.mul_le_mul_right K q.2)) (Nat.div_mul_le_self _ K)
  let pick : Fin (exploreCount m Y Ya r ω / K) → ℕ := fun q ↦ (hspec q).choose
  let S : Finset ℕ := (Finset.range r).filter fun k ↦ m k ω i = some j
  have hpick_mem : ∀ q, pick q ∈ S := fun q ↦ by
    obtain ⟨hkr, hnone, hcnt⟩ := (hspec q).choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr, ?_⟩
    have hm_q := (isCentralizedMatch_iff.mp hm) (pick q) ω
    rw [hnone] at hm_q; rw [hm_q, exploreMatching_apply, hcnt, Option.some.injEq, Fin.ext_iff]
    dsimp only
    rw [show i.1 + (q.1 * K + d) = K * q.1 + (i.1 + d) by ring, Nat.mul_add_mod, hd_mod]
  have hpick_inj : Function.Injective pick := fun q₁ q₂ hq ↦ by
    have heq := (hspec q₁).choose_spec.2.2.symm.trans
      ((congrArg (fun k ↦ exploreCount m Y Ya k ω) hq).trans (hspec q₂).choose_spec.2.2)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hKpos (by omega))
  have hcard : exploreCount m Y Ya r ω / K ≤ S.card := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun q ↦ (⟨pick q, hpick_mem q⟩ : S)) fun q₁ q₂ h ↦ hpick_inj (congrArg Subtype.val h)
  exact (by rw [pullCount_apply, Finset.card_filter] : pullCount m r i j ω = S.card) ▸ hcard

private theorem lt_nat_div_of_add_mul_lt {m K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : (K : ℝ) + (K : ℝ) * x < (m : ℝ) + 1) : x < ((m / K : ℕ) : ℝ) := by
  have hm_eq : (m : ℝ) = (K : ℝ) * ((m / K : ℕ) : ℝ) + ((m % K : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m K).symm
  have hmod_le : ((m % K : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt m hK)
  exact (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hK)).mp (by linarith)

end RoundRobinAndAlgorithm1

section CentralizedUpperBoundLemmas

/-- **Lemma B.2 (`\label{lemm:contains-true}`, `appendix_upper.tex:99–112`)**: on `goodEvent`,
the true strict preference profile `(F*_u, F*_a)` is compatible with the empirical UCB–LCB
partial ranking `(P_u(r+1), P_a(r+1))`. -/
theorem lemm_contains_true {Ω : Type*} {N K : ℕ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hω : ω ∈ goodEvent m Y Ya μ γ r) :
    (trueUserRank μ hnt, trueArmRank γ hnt) ∈
      compatibleFullRanks (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) := by
  rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff (isPartialRank_ucbLcbDag m Y Ya r ω)]
  refine ⟨fun i j' j hp ↦ ?_, fun j i' i hp ↦ ?_⟩
  · rw [userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj] at hp
    exact (trueUserRank_lt_iff (hnt := hnt)).mpr ((le_userUCB_of_mem_goodEvent hω hp.1).trans_lt
      (hp.2.2.trans_le (userLCB_le_of_mem_goodEvent hω hp.2.1)))
  · rw [armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj] at hp
    exact (trueArmRank_lt_iff (hnt := hnt)).mpr ((le_armUCB_of_mem_goodEvent hω hp.1).trans_lt
      (hp.2.2.trans_le (armLCB_le_of_mem_goodEvent hω hp.2.1)))

private theorem abs_sub_lt_of_not_sep {m₁ m₂ e₁ e₂ r₁ r₂ Δ : ℝ}
    (hm1 : |m₁ - e₁| ≤ r₁) (hm2 : |m₂ - e₂| ≤ r₂) (hr1 : r₁ < Δ / 4) (hr2 : r₂ < Δ / 4)
    (h12 : e₂ - r₂ ≤ e₁ + r₁) (h21 : e₁ - r₁ ≤ e₂ + r₂) : |m₁ - m₂| < Δ := by
  have := abs_sub_le_iff.mp hm1; have := abs_sub_le_iff.mp hm2
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lemma B.3 (`\label{lemm:admissible}`, `appendix_upper.tex:114–133`)**: on `goodEvent` for
`r < T`, once `K + 96 * K * log T / Δ_A^2 < exploreCount + 1`, the UCB–LCB partial ranking
belongs to `admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt)`. -/
theorem lemm_admissible {Ω : Type*} {N K : ℕ} [NeZero K] (hN : 1 ≤ N) (hNK : N ≤ K)
    (hK : 2 ≤ K) {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsCentralizedMatch hNK m Y Ya) {T r : ℕ} (hr : r < T) {ω : Ω}
    (hω : ω ∈ goodEvent m Y Ya μ γ r)
    (hexp : (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
      (exploreCount m Y Ya r ω : ℝ) + 1) :
    (ucbLcbUserDag m Y r ω, ucbLcbArmDag m Ya r ω) ∈
      admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) := by
  have hΔ_pos := admissibleGap_pos hN hK hnt
  have hT_ge2 : 2 ≤ T := by
    by_contra hlt; have hT1 : T = 1 := by omega
    subst hT1; obtain rfl : r = 0 := by omega
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, add_zero, exploreCount_zero,
      Nat.cast_zero, zero_add] at hexp
    have : K < 1 := by exact_mod_cast hexp
    omega
  have hdiv_lt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
      ((exploreCount m Y Ya r ω / K : ℕ) : ℝ) := by
    rw [show (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 =
      (K : ℝ) + (K : ℝ) * (96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2) by ring] at hexp
    exact lt_nat_div_of_add_mul_lt (by omega) hexp
  have hpull_rad : ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω ∧
      confRadius r (pullCount m r i j ω) < admissibleGap μ γ hnt / 4 := fun i j ↦ by
    have hn_gt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
        (pullCount m r i j ω : ℝ) :=
      hdiv_lt.trans_le (Nat.cast_le.mpr (pullCount_ge_div_of_isCentralizedMatch hm r ω i j))
    have hn_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := lt_trans (div_pos
      (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT_ge2)))
      (sq_pos_of_pos hΔ_pos)) hn_gt
    refine ⟨Nat.cast_pos.mp hn_pos, ?_⟩
    rw [confRadius_apply, Real.sqrt_lt' (by positivity)]
    have hlog : Real.log ((r : ℝ) + 1) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hr)
    have h6 : 6 * Real.log ((r : ℝ) + 1) / (pullCount m r i j ω : ℝ) ≤
        6 * Real.log (T : ℝ) / (pullCount m r i j ω : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hn_pos.le
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hΔ_pos)).mp hn_gt
    exact h6.trans_lt ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  let Pu := ucbLcbUserDag m Y r ω; let Pa := ucbLcbArmDag m Ya r ω
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω
  have hcompat := lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r) hnt hω
  have hcomp_u : ∀ (i : Fin N) (j j' : Fin K), admissibleGap μ γ hnt ≤ |μ i j - μ i j'| →
      userStrictPref Pu i j j' ∨ userStrictPref Pu i j' j := fun i j j' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pu, userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj, userUCB_apply,
      userLCB_apply, not_and, not_lt] at hn
    obtain ⟨hj, hjr⟩ := hpull_rad i j; obtain ⟨hj', hj'r⟩ := hpull_rad i j'
    have hlt := abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hj).1
      (mem_goodEvent_iff.mp hω i j' hj').1 hjr hj'r (hn.2 hj hj') (hn.1 hj' hj)
    linarith
  have hcomp_a : ∀ (j : Fin K) (i i' : Fin N), admissibleGap μ γ hnt ≤ |γ j i - γ j i'| →
      armStrictPref Pa j i i' ∨ armStrictPref Pa j i' i := fun j i i' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pa, armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj, armUCB_apply, armLCB_apply,
      not_and, not_lt] at hn
    obtain ⟨hi, hir⟩ := hpull_rad i j; obtain ⟨hi', hi'r⟩ := hpull_rad i' j
    have hlt := abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hi).2
      (mem_goodEvent_iff.mp hω i' j hi').2 hir hi'r (hn.2 hi hi') (hn.1 hi' hi)
    linarith
  obtain ⟨P', hP'_adm, hP'_gap⟩ := exists_mem_admissible_minGap_eq_admissibleGap μ γ hnt
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP'_adm) with
    ⟨hP'_acyc, hP'_compat, hP'_ss⟩
  have hc := (isCompatibleFullRank_iff hP).mp (mem_compatibleFullRanks_iff.mp hcompat)
  have hc' := (isCompatibleFullRank_iff hP'_acyc).mp (mem_compatibleFullRanks_iff.mp hP'_compat)
  have hfull_sub : compatibleFullRanks Pu Pa ⊆ compatibleFullRanks P'.1 P'.2 := fun F hF ↦ by
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP] at hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP'_acyc]
    refine ⟨fun i j j' hp' ↦ hF.1 i j j' ?_, fun j i i' hp' ↦ hF.2 j i i' ?_⟩
    · rcases hcomp_u i j j' (hP'_gap ▸ minGap_le_user_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc'.1 i j j' hp')
        have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc.1 i j' j h2); linarith
    · rcases hcomp_a j i i' (hP'_gap ▸ minGap_le_arm_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc'.2 j i i' hp')
        have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc.2 j i' i h2); linarith
  have hss_sub : superStableMatchings P'.1 P'.2 ⊆ superStableMatchings Pu Pa := by
    rw [superStableMatchings_eq_iInter_compatibleFullRanks hP'_acyc,
      superStableMatchings_eq_iInter_compatibleFullRanks hP]
    exact Set.biInter_subset_biInter_left hfull_sub
  exact mem_admissiblePartialRanks_iff.mpr
    (isAdmissiblePartialRank_iff.mpr ⟨hP, hcompat, hP'_ss.mono hss_sub⟩)

/-- **Lemma B.4 (`\label{lemm:explore}`, `appendix_upper.tex:135–140`)**: on `goodEvent`,
`extendedGS` triggers exploration (`= none`) if and only if the UCB–LCB partial ranking is not
admissible for `(F*_u, F*_a)`. -/
theorem lemm_explore {Ω : Type*} {N K : ℕ} (hNK : N ≤ K) {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hω : ω ∈ goodEvent m Y Ya μ γ r) :
    extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none ↔
      (ucbLcbUserDag m Y r ω, ucbLcbArmDag m Ya r ω) ∉
        admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) := by
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω
  have hcompat := lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r) hnt hω
  rw [extendedGS_eq_none_iff hP hNK, mem_admissiblePartialRanks_iff, isAdmissiblePartialRank_iff,
    Set.not_nonempty_iff_eq_empty.symm]
  simp only [hP, hcompat, true_and]

/-- On `goodEvent`, whenever `extendedGS` returns `some M`, that matching is truly stable under
`(F*_u, F*_a)`. -/
theorem mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some {Ω : Type*} {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r) {M : Fin N ≃. Fin K}
    (hM : extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = some M) :
    M ∈ trueStableMatchings μ γ hnt := by
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω
  have hcompat := lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r) hnt hω
  have hss := extendedGS_sound hP hM
  have hadm : (ucbLcbUserDag m Y r ω, ucbLcbArmDag m Ya r ω) ∈
      admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) :=
    mem_admissiblePartialRanks_iff.mpr (isAdmissiblePartialRank_iff.mpr ⟨hP, hcompat, ⟨M, hss⟩⟩)
  exact mem_trueStableMatchings_iff.mpr
    (mem_stableMatchings_iff.mp (corr_super_stable hadm hss))

end CentralizedUpperBoundLemmas

section MeasurabilityAndRegretBound

private theorem measurableSet_userPull_of {Ω : Type*} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {m0 : MeasurableSpace Ω} {k : ℕ}
    (hm : ∀ M : Fin N ≃. Fin K, MeasurableSet[m0] {ω | m k ω = M})
    (i : Fin N) (j : Fin K) : MeasurableSet[m0] {ω | m k ω i = some j} := by
  classical
  have _ : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  cases nonempty_fintype (Fin N ≃. Fin K)
  have heq : {ω | m k ω i = some j} =
      ⋃ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M i = some j), {ω | m k ω = M} := by
    ext ω; simp
  rw [heq]; exact Finset.measurableSet_biUnion _ fun M _ ↦ hm M

private theorem measurable_pullCount_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)} {r : ℕ}
    (hm : ∀ k < r, ∀ M : Fin N ≃. Fin K, MeasurableSet[ℱ k] {ω | m k ω = M})
    (i : Fin N) (j : Fin K) : Measurable[ℱ r] (pullCount m r i j) := by
  classical
  rw [show pullCount m r i j = fun ω ↦ ∑ k ∈ Finset.range r, if m k ω i = some j then 1 else 0
    from funext fun ω ↦ pullCount_apply m r i j ω]
  exact Finset.measurable_sum _ fun k hk ↦ Measurable.ite
    (ℱ.mono (Finset.mem_range.mp hk).le _
      (measurableSet_userPull_of (hm k (Finset.mem_range.mp hk)) i j))
    measurable_const measurable_const

private theorem measurable_empMean_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)} {r : ℕ}
    (hm : ∀ k < r, ∀ M : Fin N ≃. Fin K, MeasurableSet[ℱ k] {ω | m k ω = M})
    (i : Fin N) (j : Fin K) {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
    (hA : ∀ k < r, MeasurableSet[ℱ k] (A k))
    (hX : ∀ k < r, StronglyMeasurable[ℱ (k + 1)] (X k)) :
    Measurable[ℱ r] (fun ω ↦ if 0 < pullCount m r i j ω then
      (∑ k ∈ Finset.range r, (A k).indicator (X k) ω) / (pullCount m r i j ω : ℝ) else 0) := by
  have hsum : Measurable[ℱ r] (fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (X k) ω) :=
    Finset.measurable_sum _ fun k hk ↦
      have hk' := Finset.mem_range.mp hk
      ((hX k hk').mono (ℱ.mono hk')).measurable.indicator (ℱ.mono hk'.le _ (hA k hk'))
  have hcnt := measurable_pullCount_of_lt hm i j
  exact Measurable.ite (measurableSet_lt measurable_const hcnt)
    (hsum.div ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hcnt)) measurable_const

private theorem measurableSet_ucbLcbUserDag_adj_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {r : ℕ}
    (hm : ∀ k < r, ∀ M : Fin N ≃. Fin K, MeasurableSet[ℱ k] {ω | m k ω = M})
    (hY : ∀ k < r, ∀ i : Fin N, StronglyMeasurable[ℱ (k + 1)] (Y k i))
    (i : Fin N) (j' j : Fin K) :
    MeasurableSet[ℱ r] {ω | (ucbLcbUserDag m Y r ω i).Adj j' j} := by
  have heq : {ω | (ucbLcbUserDag m Y r ω i).Adj j' j} =
      {ω | 0 < pullCount m r i j ω} ∩ {ω | 0 < pullCount m r i j' ω} ∩
        {ω | userUCB m Y r i j ω < userLCB m Y r i j' ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ucbLcbUserDag_adj]; tauto
  have hmean : ∀ j₀ : Fin K, Measurable[ℱ r] (empUserMean m Y r i j₀) := fun j₀ ↦ by
    have h : empUserMean m Y r i j₀ = fun ω ↦ if 0 < pullCount m r i j₀ ω then
        (∑ k ∈ Finset.range r, ({ω' | m k ω' i = some j₀}).indicator (Y k i) ω) /
          (pullCount m r i j₀ ω : ℝ) else 0 := by
      ext ω; simp only [empUserMean_apply, empUserSum_apply]; congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : m k ω i = some j₀ <;> simp [hk]
    exact h ▸ measurable_empMean_of_lt hm i j₀
      (fun k hk ↦ measurableSet_userPull_of (hm k hk) i j₀) (fun k hk ↦ hY k hk i)
  have hcj := measurable_pullCount_of_lt hm i j; have hcj' := measurable_pullCount_of_lt hm i j'
  have hucb : Measurable[ℱ r] (userUCB m Y r i j) :=
    (show userUCB m Y r i j = fun ω ↦ empUserMean m Y r i j ω +
        confRadius r (pullCount m r i j ω) from funext fun ω ↦ userUCB_apply m Y r i j ω) ▸
      (hmean j).add ((measurable_of_countable (confRadius r)).comp hcj)
  have hlcb : Measurable[ℱ r] (userLCB m Y r i j') :=
    (show userLCB m Y r i j' = fun ω ↦ empUserMean m Y r i j' ω -
        confRadius r (pullCount m r i j' ω) from funext fun ω ↦ userLCB_apply m Y r i j' ω) ▸
      (hmean j').sub ((measurable_of_countable (confRadius r)).comp hcj')
  exact heq ▸ ((measurableSet_lt measurable_const hcj).inter
    (measurableSet_lt measurable_const hcj')).inter (measurableSet_lt hucb hlcb)

private theorem measurableSet_ucbLcbArmDag_adj_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Ya : ℕ → Fin K → Ω → ℝ} {r : ℕ}
    (hm : ∀ k < r, ∀ M : Fin N ≃. Fin K, MeasurableSet[ℱ k] {ω | m k ω = M})
    (hYa : ∀ k < r, ∀ j : Fin K, StronglyMeasurable[ℱ (k + 1)] (Ya k j))
    (j : Fin K) (i' i : Fin N) :
    MeasurableSet[ℱ r] {ω | (ucbLcbArmDag m Ya r ω j).Adj i' i} := by
  have heq : {ω | (ucbLcbArmDag m Ya r ω j).Adj i' i} =
      {ω | 0 < pullCount m r i j ω} ∩ {ω | 0 < pullCount m r i' j ω} ∩
        {ω | armUCB m Ya r j i ω < armLCB m Ya r j i' ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ucbLcbArmDag_adj]; tauto
  have hmean : ∀ i₀ : Fin N, Measurable[ℱ r] (empArmMean m Ya r j i₀) := fun i₀ ↦ by
    have h : empArmMean m Ya r j i₀ = fun ω ↦ if 0 < pullCount m r i₀ j ω then
        (∑ k ∈ Finset.range r, ({ω' | (m k ω').symm j = some i₀}).indicator (Ya k j) ω) /
          (pullCount m r i₀ j ω : ℝ) else 0 := by
      ext ω; simp only [empArmMean_apply, empArmSum_apply]; congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : (m k ω).symm j = some i₀ <;> simp [hk]
    refine h ▸ measurable_empMean_of_lt hm i₀ j (fun k hk ↦ ?_) (fun k hk ↦ hYa k hk j)
    have hpull : {ω | (m k ω).symm j = some i₀} = {ω | m k ω i₀ = some j} := by
      ext ω; exact (m k ω).mem_iff_mem
    exact hpull ▸ measurableSet_userPull_of (hm k hk) i₀ j
  have hci := measurable_pullCount_of_lt hm i j; have hci' := measurable_pullCount_of_lt hm i' j
  have hucb : Measurable[ℱ r] (armUCB m Ya r j i) :=
    (show armUCB m Ya r j i = fun ω ↦ empArmMean m Ya r j i ω +
        confRadius r (pullCount m r i j ω) from funext fun ω ↦ armUCB_apply m Ya r j i ω) ▸
      (hmean i).add ((measurable_of_countable (confRadius r)).comp hci)
  have hlcb : Measurable[ℱ r] (armLCB m Ya r j i') :=
    (show armLCB m Ya r j i' = fun ω ↦ empArmMean m Ya r j i' ω -
        confRadius r (pullCount m r i' j ω) from funext fun ω ↦ armLCB_apply m Ya r j i' ω) ▸
      (hmean i').sub ((measurable_of_countable (confRadius r)).comp hci')
  exact heq ▸ ((measurableSet_lt measurable_const hci).inter
    (measurableSet_lt measurable_const hci')).inter (measurableSet_lt hucb hlcb)

private theorem measurableSet_extendedGS_pred_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {r : ℕ}
    (hm : ∀ k < r, ∀ M : Fin N ≃. Fin K, MeasurableSet[ℱ k] {ω | m k ω = M})
    (hY : ∀ k < r, ∀ i : Fin N, StronglyMeasurable[ℱ (k + 1)] (Y k i))
    (hYa : ∀ k < r, ∀ j : Fin K, StronglyMeasurable[ℱ (k + 1)] (Ya k j))
    (p : Option (Fin N ≃. Fin K) → Prop) :
    MeasurableSet[ℱ r] {ω | p (extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω))} := by
  classical
  let B := (Fin N → Fin K → Fin K → Bool) × (Fin K → Fin N → Fin N → Bool)
  let matchSet : B → Set Ω := fun b ↦
    (⋂ (i : Fin N) (j' : Fin K) (j : Fin K),
      if b.1 i j' j then {ω | (ucbLcbUserDag m Y r ω i).Adj j' j}
      else {ω | ¬ (ucbLcbUserDag m Y r ω i).Adj j' j}) ∩
    (⋂ (j : Fin K) (i' : Fin N) (i : Fin N),
      if b.2 j i' i then {ω | (ucbLcbArmDag m Ya r ω j).Adj i' i}
      else {ω | ¬ (ucbLcbArmDag m Ya r ω j).Adj i' i})
  have hmatch_meas : ∀ b : B, MeasurableSet[ℱ r] (matchSet b) := fun b ↦
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j' ↦ MeasurableSet.iInter fun j ↦ by
      cases b.1 i j' j
      · exact (measurableSet_ucbLcbUserDag_adj_of_lt hm hY i j' j).compl
      · exact measurableSet_ucbLcbUserDag_adj_of_lt hm hY i j' j).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun i' ↦ MeasurableSet.iInter fun i ↦ by
      cases b.2 j i' i
      · exact (measurableSet_ucbLcbArmDag_adj_of_lt hm hYa j i' i).compl
      · exact measurableSet_ucbLcbArmDag_adj_of_lt hm hYa j i' i)
  let boolOf (ω : Ω) : B :=
    (fun i j' j ↦ decide ((ucbLcbUserDag m Y r ω i).Adj j' j),
     fun j i' i ↦ decide ((ucbLcbArmDag m Ya r ω j).Adj i' i))
  have hbit : ∀ {q : Ω → Prop} [DecidablePred q] {ω : Ω} {b : Bool},
      (ω ∈ if b = true then {x | q x} else {x | ¬ q x}) → b = decide (q ω) := by
    intro q _ ω b h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h
    · exact (decide_eq_false h).symm
    · exact (decide_eq_true h).symm
  have hmatch_iff : ∀ (b : B) (ω : Ω), ω ∈ matchSet b ↔ b = boolOf ω := fun b ω ↦ by
    simp only [matchSet, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨hu, ha⟩ ↦ Prod.ext
      (funext fun i ↦ funext fun j' ↦ funext fun j ↦ hbit (hu i j' j))
      (funext fun j ↦ funext fun i' ↦ funext fun i ↦ hbit (ha j i' i)), fun h ↦ ?_⟩
    subst h; refine ⟨fun i j' j ↦ ?_, fun j i' i ↦ ?_⟩
    · by_cases hadj : (ucbLcbUserDag m Y r ω i).Adj j' j
      · change ω ∈ if decide ((ucbLcbUserDag m Y r ω i).Adj j' j) = true then _ else _
        rw [decide_eq_true hadj, ite_eq_left rfl]; exact hadj
      · change ω ∈ if decide ((ucbLcbUserDag m Y r ω i).Adj j' j) = true then _ else _
        rw [decide_eq_false hadj, ite_eq_right Bool.false_ne_true]; exact hadj
    · by_cases hadj : (ucbLcbArmDag m Ya r ω j).Adj i' i
      · change ω ∈ if decide ((ucbLcbArmDag m Ya r ω j).Adj i' i) = true then _ else _
        rw [decide_eq_true hadj, ite_eq_left rfl]; exact hadj
      · change ω ∈ if decide ((ucbLcbArmDag m Ya r ω j).Adj i' i) = true then _ else _
        rw [decide_eq_false hadj, ite_eq_right Bool.false_ne_true]; exact hadj
  have hegs : ∀ ω : Ω, extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) =
      extendedGSBool (boolOf ω).1 (boolOf ω).2 := fun ω ↦ extendedGS_eq_extendedGSBool _ _
  have hunion : {ω | p (extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω))} =
      ⋃ b ∈ Finset.univ.filter (fun b : B ↦ p (extendedGSBool b.1 b.2)), matchSet b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, hmatch_iff]
    exact ⟨fun hp ↦ ⟨boolOf ω, (hegs ω) ▸ hp, rfl⟩,
      fun ⟨b, hp, hb⟩ ↦ by simpa [hegs ω, hb] using hp⟩
  rw [hunion]; exact Finset.measurableSet_biUnion _ fun b _ ↦ hmatch_meas b

/-- On every two-sided conditional `1`-sub-Gaussian bandit model, the joint event that `goodEvent`
holds and `extendedGS` triggers exploration at round `r` is measurable. -/
theorem measurableSet_goodExploreRound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N K : ℕ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya) (r : ℕ) :
    MeasurableSet {ω | ω ∈ goodEvent m Y Ya μ γ r ∧
      extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none} := by
  have hb := isTwoSidedSubGaussianBandit_iff.mp hbandit
  have hegs := ℱ.le r _ (measurableSet_extendedGS_pred_of_lt
    (fun k _ M ↦ hb.1 k M) (fun k _ i ↦ hb.2.1 k i) (fun k _ j ↦ hb.2.2.1 k j) (· = none))
  exact (measurableSet_goodEvent hbandit r).inter hegs

private theorem integrable_finset_sum_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ P
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, ih hf'] using
      integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_local s f hf')

private theorem binaryStableRegretSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya)
    (hm : IsCentralizedMatch hNK m Y Ya) (T : ℕ) :
    ∑ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} ≤
      (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  let B₀ : ℝ := (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2
  let goodExplore : Fin T → Set Ω := fun t ↦ {ω | ω ∈ goodEvent m Y Ya μ γ t.1 ∧
    extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) = none}
  have hlogT_nonneg : 0 ≤ Real.log (T : ℝ) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0))
  have hB₀_nonneg : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hround_prob : ∀ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} ≤
      P.real (goodExplore t) + P.real (goodEvent m Y Ya μ γ t.1)ᶜ := fun t ↦ by
    refine (measureReal_mono (fun ω hnot ↦ ?_) (measure_ne_top P _)).trans
      (measureReal_union_le _ _)
    by_cases hg : ω ∈ goodEvent m Y Ya μ γ t.1
    · refine Or.inl ⟨hg, ?_⟩
      cases hegs : extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) with
      | none => rfl
      | some M =>
        have hM_eq : m t.1 ω = M := by
          have := (isCentralizedMatch_iff.mp hm) t.1 ω; simpa [hegs] using this
        have hst := mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some hnt hg hegs
        exact absurd (hM_eq ▸ hst) hnot
    · exact Or.inr hg
  let c : Ω → ℝ := fun ω ↦ ∑ t : Fin T, (goodExplore t).indicator (fun _ ↦ (1 : ℝ)) ω
  have hint_ind : ∀ t : Fin T, Integrable ((goodExplore t).indicator (fun _ ↦ (1 : ℝ))) P :=
    fun t ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_goodExploreRound hbandit t.1)
  have hc_int_eq : ∫ ω, c ω ∂P = ∑ t : Fin T, P.real (goodExplore t) := by
    rw [show ∫ ω, c ω ∂P = ∑ t : Fin T, ∫ ω, (goodExplore t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      from integral_finset_sum_local Finset.univ _ fun t _ ↦ hint_ind t]
    exact Finset.sum_congr rfl fun t _ ↦
      integral_indicator_one (measurableSet_goodExploreRound hbandit t.1)
  have hc_le : ∀ ω : Ω, c ω ≤ B₀ := fun ω ↦ by
    classical
    let F : Finset (Fin T) := Finset.univ.filter fun t ↦ ω ∈ goodExplore t
    have hc_eq : c ω = (F.card : ℝ) := by
      dsimp only [c, F]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : ω ∈ goodExplore t <;> simp [ht]
    rw [hc_eq]
    by_cases hF : F.Nonempty
    · let t₀ := F.max' hF; have ht₀_mem : t₀ ∈ F := Finset.max'_mem F hF
      have ht₀_good := (Finset.mem_filter.mp ht₀_mem).2.1
      have ht₀_none := (Finset.mem_filter.mp ht₀_mem).2.2
      have hsub_img : (F.erase t₀).image Fin.val ⊆ (Finset.range t₀.1).filter fun k ↦
          extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none := fun k hk ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
        have ht_mem := (Finset.mem_erase.mp ht).2
        have ht_lt : t.1 < t₀.1 := Fin.lt_def.mp
          (lt_of_le_of_ne (Finset.le_max' F t ht_mem) (Finset.mem_erase.mp ht).1)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ht_lt, (Finset.mem_filter.mp ht_mem).2.2⟩
      have hcard_f : ((Finset.range t₀.1).filter fun k ↦
          extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none).card =
          exploreCount m Y Ya t₀.1 ω := by rw [exploreCount_apply, Finset.card_filter]
      have hcard_le : F.card ≤ exploreCount m Y Ya t₀.1 ω + 1 := by
        have h1 : F.card = (F.erase t₀).card + 1 := (Finset.card_erase_add_one ht₀_mem).symm
        have h2 : (F.erase t₀).card = ((F.erase t₀).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        have h3 : ((F.erase t₀).image Fin.val).card ≤ exploreCount m Y Ya t₀.1 ω :=
          (Finset.card_le_card hsub_img).trans_eq hcard_f
        omega
      by_contra hgt; push Not at hgt
      exact absurd (lemm_admissible hN hNK hK hnt hm t₀.2 ht₀_good
        (hgt.trans_le (by exact_mod_cast hcard_le))) ((lemm_explore hNK hnt ht₀_good).mp ht₀_none)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
      exact hB₀_nonneg
  have hexplore_sum_le : ∑ t : Fin T, P.real (goodExplore t) ≤ B₀ := by
    rw [← hc_int_eq]
    have hle := integral_mono (integrable_finset_sum_local Finset.univ _ fun t _ ↦ hint_ind t)
      (integrable_const B₀) hc_le
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      at hle; exact hle
  have hbad_sum_le : ∑ t : Fin T, P.real (goodEvent m Y Ya μ γ t.1)ᶜ ≤
      (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ P.real (goodEvent m Y Ya μ γ r)ᶜ) T]
    exact sum_lemm_bad_event_prob_le hbandit T
  calc ∑ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt}
      ≤ ∑ t : Fin T, (P.real (goodExplore t) + P.real (goodEvent m Y Ya μ γ t.1)ᶜ) :=
        Finset.sum_le_sum fun t _ ↦ hround_prob t
    _ = (∑ t : Fin T, P.real (goodExplore t)) +
          ∑ t : Fin T, P.real (goodEvent m Y Ya μ γ t.1)ᶜ := Finset.sum_add_distrib
    _ ≤ B₀ + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := add_le_add hexplore_sum_le hbad_sum_le
    _ = _ := by dsimp only [B₀]; ring

/-- **Theorem 3.2 (`\label{thm:centralized_main}`, `centralized.tex:79–87`,
`appendix_upper.tex:111`)**: under any two-sided conditional `1`-sub-Gaussian matching bandit
model `(ℱ, P, μ, γ)` with no ties and centralized Algorithm 1 (`IsCentralizedMatch`), for every
horizon `T : ℕ`:
1. every user `i` with `μ_{i, min} < μ_{i, pess}` satisfies
   `E[R_{u, i}(T)] / (μ_{i, pess} - μ_{i, min}) ≤ E[R_{0/1}(T)]`;
2. every arm `j` with `γ_{j, min} < γ_{j, pess}` satisfies
   `E[R_{a, j}(T)] / (γ_{j, pess} - γ_{j, min}) ≤ E[R_{0/1}(T)]`;
3. direct `[0, 1]` user pessimal regret `E[R_{u, i}(T)] ≤ E[R_{0/1}(T)]`;
4. direct `[0, 1]` arm pessimal regret `E[R_{a, j}(T)] ≤ E[R_{0/1}(T)]`;
5. `E[R_{0/1}(T)] ≤ K + N * K * π^2 / 3 + 96 * K * log T / Δ_A(μ, γ)^2`. -/
theorem thm_centralized_main {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya)
    (hm : IsCentralizedMatch hNK m Y Ya) (T : ℕ) :
    (∀ i : Fin N, userMinReward μ i < userPessimalReward μ γ hnt i →
      expectedUserRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) i /
          (userPessimalReward μ γ hnt i - userMinReward μ i) ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ j : Fin K, armMinReward γ j < armPessimalReward μ γ hnt j →
      expectedArmRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) j /
          (armPessimalReward μ γ hnt j - armMinReward γ j) ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ i : Fin N, (∀ j : Fin K, μ i j ∈ Set.Icc (0 : ℝ) 1) →
      expectedUserRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) i ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    (∀ j : Fin K, (∀ i : Fin N, γ j i ∈ Set.Icc (0 : ℝ) 1) →
      expectedArmRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) j ≤
        expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1)) ∧
    expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ m t.1) ≤
      (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  have hb := isTwoSidedSubGaussianBandit_iff.mp hbandit
  have hm_meas : ∀ (t : Fin T) (M : Fin N ≃. Fin K), MeasurableSet {ω | m t.1 ω = M} :=
    fun t M ↦ ℱ.le t.1 _ (hb.1 t.1 M)
  refine ⟨fun i hi ↦ expectedUserRegret_div_le_binaryRegret P μ γ hnt T _ hm_meas hi,
    fun j hj ↦ expectedArmRegret_div_le_binaryRegret P μ γ hnt T _ hm_meas hj,
    fun i hi ↦ expectedUserRegret_le_binaryRegret_of_Icc P μ γ hnt T _ hm_meas hi,
    fun j hj ↦ expectedArmRegret_le_binaryRegret_of_Icc P μ γ hnt T _ hm_meas hj, ?_⟩
  rw [expectedBinaryStableRegret_def]
  exact binaryStableRegretSum_le hN hNK hK hnt hbandit hm T

end MeasurabilityAndRegretBound

section CentralizedWitness

private theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hunit : ∀ y : ℝ, |y| ≤ 1 → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := fun y hy ↦ by
    have hb1 := (abs_sub_le_iff.mp (Real.exp_bound hy (n := 6) (by decide))).1
    have hb2 := (abs_sub_le_iff.mp
      (Real.exp_bound (x := -y) (by simpa [abs_neg] using hy) (n := 6) (by decide))).1
    have hs1 : ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hs2 : ∑ m ∈ Finset.range 6, (-y) ^ m / (m.factorial : ℝ) =
        1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hs1] at hb1; rw [hs2, abs_neg] at hb2; norm_num at hb1 hb2
    have hsq : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
    have hy6 : |y| ^ 6 ≤ y ^ 4 := by
      calc |y| ^ 6 = (|y| ^ 2) ^ 2 * |y| ^ 2 := by ring
        _ ≤ (|y| ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = y ^ 4 := by rw [mul_one, sq_abs]; ring
    have hpoly : 1 + y ^ 2 / 2 + y ^ 4 / 24 + |y| ^ 6 * ((7 : ℝ) / 4320) ≤
        ∑ i ∈ Finset.range 3, (y ^ 2 / 2) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
      nlinarith [hy6]
    have hexp := Real.sum_le_exp_of_nonneg (x := y ^ 2 / 2) (by positivity) 3
    rw [Real.cosh_eq]; linarith
  by_cases hx2 : |x| ≤ 2
  · have hhalf := hunit (x / 2) (by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
    have hdouble : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
      have hc := Real.cosh_add (x / 2) (x / 2); have hs := Real.cosh_sq (x / 2)
      rw [show x / 2 + x / 2 = x by ring] at hc; linarith
    have hsq : Real.cosh (x / 2) ^ 2 ≤ Real.exp (x ^ 2 / 4) :=
      (pow_le_pow_left₀ (by rw [Real.cosh_eq]; positivity) hhalf 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexp2 : Real.exp (x ^ 2 / 2) = Real.exp (x ^ 2 / 4) * Real.exp (x ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (x ^ 2 / 4) - 1)]
  · push Not at hx2
    have habs : |x| ≤ x ^ 2 / 2 := by
      nlinarith [mul_nonneg (abs_nonneg x) (by linarith : 0 ≤ |x| - 2), sq_abs x]
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr ((le_abs_self x).trans habs),
      Real.exp_le_exp.mpr ((neg_le_abs x).trans habs)]

private noncomputable def centWitnessCoinPair : Measure (Bool × Bool) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private instance : IsProbabilityMeasure centWitnessCoinPair := by
  refine ⟨?_⟩; dsimp only [centWitnessCoinPair]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def centWitnessUserMean (i : Fin 2) (j : Fin 3) : ℝ :=
  if i = 0 then (j.1 : ℝ) else 2 - (j.1 : ℝ)

private def centWitnessArmMean (j : Fin 3) (i : Fin 2) : ℝ :=
  if j = 1 then 1 - (i.1 : ℝ) else (i.1 : ℝ)

private theorem two_le_three : 2 ≤ 3 := by decide

private noncomputable def centWitnessTuple (r : ℕ) (ω : Bool × Bool) :
    (Fin 2 ≃. Fin 3) × (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  let mPrev : ℕ → (Bool × Bool) → (Fin 2 ≃. Fin 3) := fun k ω' ↦
    if _ : k < r then (centWitnessTuple k ω').1 else exploreMatching 2 3 two_le_three 0
  let YPrev : ℕ → Fin 2 → (Bool × Bool) → ℝ := fun k i ω' ↦
    if _ : k < r then (centWitnessTuple k ω').2.1 i else 0
  let YaPrev : ℕ → Fin 3 → (Bool × Bool) → ℝ := fun k j ω' ↦
    if _ : k < r then (centWitnessTuple k ω').2.2 j else 0
  let mr : Fin 2 ≃. Fin 3 :=
    match extendedGS (ucbLcbUserDag mPrev YPrev r ω) (ucbLcbArmDag mPrev YaPrev r ω) with
    | none => exploreMatching 2 3 two_le_three (exploreCount mPrev YPrev YaPrev r ω)
    | some M => M
  (mr,
   fun i ↦ match mr i with
     | none => 0
     | some j => centWitnessUserMean i j + if r = 0 then (if ω.1 then 1 else -1) else 0,
   fun j ↦ match mr.symm j with
     | none => 0
     | some i => centWitnessArmMean j i + if r = 0 then (if ω.2 then 1 else -1) else 0)
termination_by r

private theorem centWitnessTuple_congr (r : ℕ) (ω : Bool × Bool) :
    ucbLcbUserDag (fun k ω' ↦ if _ : k < r then (centWitnessTuple k ω').1
        else exploreMatching 2 3 two_le_three 0)
      (fun k i ω' ↦ if _ : k < r then (centWitnessTuple k ω').2.1 i else 0) r ω =
      ucbLcbUserDag (fun k ω' ↦ (centWitnessTuple k ω').1)
        (fun k i ω' ↦ (centWitnessTuple k ω').2.1 i) r ω ∧
    ucbLcbArmDag (fun k ω' ↦ if _ : k < r then (centWitnessTuple k ω').1
        else exploreMatching 2 3 two_le_three 0)
      (fun k j ω' ↦ if _ : k < r then (centWitnessTuple k ω').2.2 j else 0) r ω =
      ucbLcbArmDag (fun k ω' ↦ (centWitnessTuple k ω').1)
        (fun k j ω' ↦ (centWitnessTuple k ω').2.2 j) r ω ∧
    exploreCount (fun k ω' ↦ if _ : k < r then (centWitnessTuple k ω').1
        else exploreMatching 2 3 two_le_three 0)
      (fun k i ω' ↦ if _ : k < r then (centWitnessTuple k ω').2.1 i else 0)
      (fun k j ω' ↦ if _ : k < r then (centWitnessTuple k ω').2.2 j else 0) r ω =
      exploreCount (fun k ω' ↦ (centWitnessTuple k ω').1)
        (fun k i ω' ↦ (centWitnessTuple k ω').2.1 i)
        (fun k j ω' ↦ (centWitnessTuple k ω').2.2 j) r ω :=
  ucbLcb_congr_of_lt (fun _ hk ↦ dite_eq_left hk) (fun _ hk _ ↦ dite_eq_left hk)
    (fun _ hk _ ↦ dite_eq_left hk)

private theorem centWitness_integral (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂centWitnessCoinPair =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  have hadd : ∀ (μ ν : Measure (Bool × Bool)), [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      ∫ ω, f ω ∂(μ + ν) = ∫ ω, f ω ∂μ + ∫ ω, f ω ∂ν :=
    fun μ ν _ _ ↦ integral_add_measure Integrable.of_finite Integrable.of_finite
  dsimp only [centWitnessCoinPair]
  rw [integral_smul_measure, hadd, hadd, hadd, integral_dirac, integral_dirac,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- Genuine non-degenerate `N = 2, K = 3` recursive stochastic two-sided `1`-sub-Gaussian matching
bandit witness with strict no-tie mean tables `(μ, γ)` and adaptive centralized execution
`IsCentralizedMatch (by decide : 2 ≤ 3) m Y Ya`. -/
theorem exists_centralized_two_three_subGaussianBandit :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (μ : Fin 2 → Fin 3 → ℝ) (γ : Fin 3 → Fin 2 → ℝ)
      (m : ℕ → Ω → (Fin 2 ≃. Fin 3)) (Y : ℕ → Fin 2 → Ω → ℝ) (Ya : ℕ → Fin 3 → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasNoTies μ γ ∧
        IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya ∧
        IsCentralizedMatch (by decide : 2 ≤ 3) m Y Ya := by
  classical
  let Ω := Bool × Bool; let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := centWitnessCoinPair
  let ℱseq : ℕ → MeasurableSpace Ω := fun r ↦ if r = 0 then ⊥ else mΩ
  let ℱ : Filtration ℕ mΩ := ⟨ℱseq, fun r₁ r₂ hr ↦ by
      dsimp only [ℱseq]; split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact bot_le | omega,
    fun r ↦ by dsimp only [ℱseq]; split_ifs <;> [exact bot_le; exact le_rfl]⟩
  let m : ℕ → Ω → (Fin 2 ≃. Fin 3) := fun r ω ↦ (centWitnessTuple r ω).1
  let Y : ℕ → Fin 2 → Ω → ℝ := fun r i ω ↦ (centWitnessTuple r ω).2.1 i
  let Ya : ℕ → Fin 3 → Ω → ℝ := fun r j ω ↦ (centWitnessTuple r ω).2.2 j
  have hcm : IsCentralizedMatch two_le_three m Y Ya := fun r ω ↦ by
    have hcon := centWitnessTuple_congr r ω
    conv_lhs => dsimp only [m]; rw [centWitnessTuple]
    dsimp only; rw [hcon.1, hcon.2.1, hcon.2.2]
    cases extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) <;> rfl
  have hm_zero : ∀ ω₁ ω₂ : Ω, m 0 ω₁ = m 0 ω₂ := fun ω₁ ω₂ ↦ by
    have hu : ucbLcbUserDag m Y 0 ω₁ = ucbLcbUserDag m Y 0 ω₂ := by
      funext i; ext j' j
      simp only [ucbLcbUserDag_adj, pullCount_zero, lt_self_iff_false, false_and]
    have ha : ucbLcbArmDag m Ya 0 ω₁ = ucbLcbArmDag m Ya 0 ω₂ := by
      funext j; ext i' i
      simp only [ucbLcbArmDag_adj, pullCount_zero, lt_self_iff_false, false_and]
    rw [hcm 0 ω₁, hcm 0 ω₂, hu, ha, exploreCount_zero, exploreCount_zero]
  have hY_eq : ∀ r i ω, Y r i ω = match m r ω i with
      | none => 0
      | some j => centWitnessUserMean i j + if r = 0 then (if ω.1 then 1 else -1) else 0 :=
    fun r i ω ↦ by
      have hcon := centWitnessTuple_congr r ω; dsimp only [Y]; conv_lhs => rw [centWitnessTuple]
      dsimp only; rw [hcon.1, hcon.2.1, hcon.2.2]
      cases hegs : extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) <;>
        · have hm_r := hcm r ω; rw [hegs] at hm_r; dsimp only at hm_r; rw [← hm_r]
  have hYa_eq : ∀ r j ω, Ya r j ω = match (m r ω).symm j with
      | none => 0
      | some i => centWitnessArmMean j i + if r = 0 then (if ω.2 then 1 else -1) else 0 :=
    fun r j ω ↦ by
      have hcon := centWitnessTuple_congr r ω; dsimp only [Ya]; conv_lhs => rw [centWitnessTuple]
      dsimp only; rw [hcon.1, hcon.2.1, hcon.2.2]
      cases hegs : extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) <;>
        · have hm_r := hcm r ω; rw [hegs] at hm_r; dsimp only at hm_r; rw [← hm_r]
  have hnt : HasNoTies centWitnessUserMean centWitnessArmMean := by
    rw [hasNoTies_iff]; refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | (dsimp only [centWitnessUserMean] at h; norm_num at h)
    · fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
        first | rfl | (dsimp only [centWitnessArmMean] at h; norm_num at h)
  have hm_meas : ∀ (r : ℕ) (M : Fin 2 ≃. Fin 3), MeasurableSet[ℱ r] {ω | m r ω = M} := by
    intro r M; rcases eq_or_ne r 0 with rfl | hr0
    · by_cases hM : m 0 (true, true) = M
      · have heq : {ω | m 0 ω = M} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun ω ↦ (hm_zero ω (true, true)).trans hM
        rw [heq]; exact @MeasurableSet.univ Ω (ℱ 0)
      · have heq : {ω | m 0 ω = M} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ hM ((hm_zero ω (true, true)).symm.trans h)
        rw [heq]; exact @MeasurableSet.empty Ω (ℱ 0)
    · exact (by dsimp only [ℱ, ℱseq]; rw [ite_eq_right hr0] : mΩ ≤ ℱ r) _ MeasurableSet.of_discrete
  have hFr_succ : ∀ r, mΩ ≤ ℱ (r + 1) := fun r ↦ by
    dsimp only [ℱ, ℱseq]; rw [ite_eq_right (Nat.succ_ne_zero r)]
  have hcond_proj : ∀ (proj : Ω → Bool),
      (Real.exp (1 * if proj (true, true) then 1 else -1) + 0 = Real.exp 1 ∨ True) →
      (proj = Prod.fst ∨ proj = Prod.snd) →
      ∀ lam : ℝ, P[fun ω ↦ Real.exp (lam * if proj ω then 1 else -1) | ℱ 0] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam ^ 2 / 2) := fun proj _ hp lam ↦ by
    have hbot : ℱ 0 = ⊥ := rfl; rw [hbot, condExp_bot (μ := P)]
    have hc := cosh_le_exp_half_sq lam; rw [Real.cosh_eq] at hc
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [show P = centWitnessCoinPair from rfl, centWitness_integral]
    rcases hp with rfl | rfl <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg]; linarith
  refine ⟨Ω, mΩ, ℱ, P, centWitnessUserMean, centWitnessArmMean, m, Y, Ya, inferInstance, hnt,
    ?_, hcm⟩
  rw [isTwoSidedSubGaussianBandit_iff]
  refine ⟨hm_meas,
    fun r i ↦ (measurable_of_countable (Y r i)).stronglyMeasurable.mono (hFr_succ r),
    fun r j ↦ (measurable_of_countable (Ya r j)).stronglyMeasurable.mono (hFr_succ r),
    fun _ _ _ _ ↦ Integrable.of_finite, fun r i j lam ↦ ?_,
    fun _ _ _ _ ↦ Integrable.of_finite, fun r j i lam ↦ ?_⟩
  · rcases eq_or_ne r 0 with rfl | hr0
    · by_cases hij : m 0 (true, true) i = some j
      · have heq : (fun ω : Ω ↦ Real.exp (lam * if m 0 ω i = some j then
            Y 0 i ω - centWitnessUserMean i j else 0)) =
            fun ω ↦ Real.exp (lam * if ω.1 then 1 else -1) := by
          ext ω; rw [← hm_zero ω (true, true)] at hij; simp [hY_eq 0 i ω, hij]
        exact heq ▸ hcond_proj Prod.fst (Or.inr trivial) (Or.inl rfl) lam
      · have heq : (fun ω : Ω ↦ Real.exp (lam * if m 0 ω i = some j then
            Y 0 i ω - centWitnessUserMean i j else 0)) = fun _ ↦ 1 := by
          ext ω; rw [← hm_zero ω (true, true)] at hij; simp [hij]
        rw [heq, condExp_const (ℱ.le 0) 1]
        exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
    · have heq : (fun ω : Ω ↦ Real.exp (lam * if m r ω i = some j then
          Y r i ω - centWitnessUserMean i j else 0)) = fun _ ↦ 1 := by
        ext ω; by_cases hm_i : m r ω i = some j <;> simp [hY_eq r i ω, hm_i, hr0]
      rw [heq, condExp_const (ℱ.le r) 1]
      exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
  · rcases eq_or_ne r 0 with rfl | hr0
    · by_cases hij : (m 0 (true, true)).symm j = some i
      · have heq : (fun ω : Ω ↦ Real.exp (lam * if (m 0 ω).symm j = some i then
            Ya 0 j ω - centWitnessArmMean j i else 0)) =
            fun ω ↦ Real.exp (lam * if ω.2 then 1 else -1) := by
          ext ω; have h := (hm_zero ω (true, true)).symm ▸ hij; simp [hYa_eq 0 j ω, h]
        exact heq ▸ hcond_proj Prod.snd (Or.inr trivial) (Or.inr rfl) lam
      · have heq : (fun ω : Ω ↦ Real.exp (lam * if (m 0 ω).symm j = some i then
            Ya 0 j ω - centWitnessArmMean j i else 0)) = fun _ ↦ 1 := by
          ext ω; have h : (m 0 ω).symm j ≠ some i := fun hs ↦ hij (hm_zero ω (true, true) ▸ hs)
          simp [h]
        rw [heq, condExp_const (ℱ.le 0) 1]
        exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
    · have heq : (fun ω : Ω ↦ Real.exp (lam * if (m r ω).symm j = some i then
          Ya r j ω - centWitnessArmMean j i else 0)) = fun _ ↦ 1 := by
        ext ω; by_cases hm_j : (m r ω).symm j = some i <;> simp [hYa_eq r j ω, hm_j, hr0]
      rw [heq, condExp_const (ℱ.le r) 1]
      exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)

end CentralizedWitness

end Papers.arxiv_2506_15926
