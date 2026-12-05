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

public import Papers.arxiv_2506_15926.Defs
public import PaperLib.Statistics.Sequential.InformationBound
public import PaperLib.Optimization.CrossEntropy.Bernoulli

import Mathlib.Tactic

/-!
# Lower-Bound Parameter Space, KL Divergences, and Eq. (5) Equivalence (`arxiv-2506.15926v2`, §5)

This module formalizes Section 5 (*Regret Lower Bound*, `lower.tex:4–30`) and Appendix
Lemma 13.1 (`\label{lemm:alternative_domination}`, `proof_app_lower.tex:2–25`) of Soumya Basu,
*"Competing Bandits in Matching Markets via Super Stability"* (`arXiv:2506.15926v2`):

1. **Bernoulli parameter space and KL divergences**: `BanditParams`, `pairKL`, `pairKLReal`,
   `matchKL`, `matchKLReal`, `lockedPairs` (`\label{def:locked_edges}`), `badParams` (`Λ(θ)`),
   `badParamsEq5` (`\label{eq:bad_set}`), `badParamsAC`, `badParamsEq5AC`, and the interior /
   finite-KL equivalences `isInterior_of_forall_pairKL_ne_top` and
   `forall_pairKL_ne_top_of_isInterior`.
2. **Inclusions and strict-inclusion witnesses (`lower.tex:15–20`, Eq. (5) vs `Λ(θ)`)**:
   `iUnion_admissible_compatibleFullRanks_subset`, `badParams_subset_badParamsEq5`,
   `badParamsAC_subset_badParamsEq5AC`, `exists_compatible_inter_stable_not_mem_iUnion_admissible`,
   and `exists_mem_badParamsEq5_not_mem_badParams` (exhibiting the possible strict inclusion noted
   at `lower.tex:15–20`).
3. **Domination of admissible-rank alternatives and LP equivalence**:
   `maxCoordsUser`, `maxCoordsArm`, `maxMatchKLReal`, `lemm_alternative_domination`
   (Lemma 13.1, `\label{lemm:alternative_domination}`), `isFeasibleLower_iff_isFeasibleLowerEq5`,
   and `primalLowerVal_eq_primalLowerValEq5`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open GameTheory InformationTheory Optimization.CrossEntropy

namespace Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

@[instance_reducible]
private noncomputable def fintypePEquiv (N K : ℕ) : Fintype (Fin N ≃. Fin K) :=
  let _ := finite_pequiv (Fin N) (Fin K); Fintype.ofFinite _

section BanditInstance

/-- Two-sided Bernoulli matching bandit parameters `(μ, γ) ∈ [0, 1]^{2NK}` without preference
ties (`lower.tex:4`, `arXiv:2506.15926v2`). -/
@[ext]
structure BanditParams (N K : ℕ) where
  /-- User-side Bernoulli mean matrix `μ_{i,j} ∈ [0, 1]`. -/
  μ : Fin N → Fin K → unitInterval
  /-- Arm-side Bernoulli mean matrix `γ_{j,i} ∈ [0, 1]`. -/
  γ : Fin K → Fin N → unitInterval
  /-- Every agent assigns distinct mean rewards across the opposite side. -/
  noTies : HasNoTies (fun i j ↦ (μ i j : ℝ)) (fun j i ↦ (γ j i : ℝ))

/-- Underlying real-valued user mean matrix `μ(θ)`. -/
def BanditParams.userMeans {N K : ℕ} (θ : BanditParams N K) : Fin N → Fin K → ℝ :=
  fun i j ↦ (θ.μ i j : ℝ)

theorem BanditParams.userMeans_def {N K : ℕ} (θ : BanditParams N K) :
    θ.userMeans = fun i j ↦ (θ.μ i j : ℝ) := by rfl

@[simp, grind =]
theorem BanditParams.userMeans_apply {N K : ℕ} (θ : BanditParams N K) (i : Fin N) (j : Fin K) :
    θ.userMeans i j = (θ.μ i j : ℝ) := by rfl

/-- Underlying real-valued arm mean matrix `γ(θ)`. -/
def BanditParams.armMeans {N K : ℕ} (θ : BanditParams N K) : Fin K → Fin N → ℝ :=
  fun j i ↦ (θ.γ j i : ℝ)

theorem BanditParams.armMeans_def {N K : ℕ} (θ : BanditParams N K) :
    θ.armMeans = fun j i ↦ (θ.γ j i : ℝ) := by rfl

@[simp, grind =]
theorem BanditParams.armMeans_apply {N K : ℕ} (θ : BanditParams N K) (j : Fin K) (i : Fin N) :
    θ.armMeans j i = (θ.γ j i : ℝ) := by rfl

theorem BanditParams.noTies_means {N K : ℕ} (θ : BanditParams N K) :
    HasNoTies θ.userMeans θ.armMeans := by
  rw [θ.userMeans_def, θ.armMeans_def]; exact θ.noTies

/-- True strict user preference order `F*_u(θ)`. -/
@[instance_reducible]
noncomputable def BanditParams.userRank {N K : ℕ} (θ : BanditParams N K) :
    Fin N → LinearOrder (Fin K) := trueUserRank θ.userMeans θ.noTies_means

/-- True strict arm preference order `F*_a(θ)`. -/
@[instance_reducible]
noncomputable def BanditParams.armRank {N K : ℕ} (θ : BanditParams N K) :
    Fin K → LinearOrder (Fin N) := trueArmRank θ.armMeans θ.noTies_means

theorem BanditParams.userRank_lt_iff {N K : ℕ} (θ : BanditParams N K) {i : Fin N}
    {j₁ j₂ : Fin K} :
    @LT.lt (Fin K) (θ.userRank i).toLT j₁ j₂ ↔ (θ.μ i j₁ : ℝ) < (θ.μ i j₂ : ℝ) :=
  trueUserRank_lt_iff

theorem BanditParams.armRank_lt_iff {N K : ℕ} (θ : BanditParams N K) {j : Fin K}
    {i₁ i₂ : Fin N} :
    @LT.lt (Fin N) (θ.armRank j).toLT i₁ i₂ ↔ (θ.γ j i₁ : ℝ) < (θ.γ j i₂ : ℝ) :=
  trueArmRank_lt_iff

/-- Set of stable matchings `Stable(θ)` induced by `(μ(θ), γ(θ))`. -/
noncomputable def BanditParams.stableMatchings {N K : ℕ} (θ : BanditParams N K) :
    Set (Fin N ≃. Fin K) := trueStableMatchings θ.userMeans θ.armMeans θ.noTies_means

theorem BanditParams.stableMatchings_def {N K : ℕ} (θ : BanditParams N K) :
    θ.stableMatchings = trueStableMatchings θ.userMeans θ.armMeans θ.noTies_means := by rfl

theorem BanditParams.stableMatchings_eq {N K : ℕ} (θ : BanditParams N K) :
    θ.stableMatchings = GameTheory.stableMatchings θ.userRank θ.armRank := by
  rw [BanditParams.stableMatchings_def, trueStableMatchings_def]; rfl

@[simp]
theorem BanditParams.mem_stableMatchings_iff {N K : ℕ} (θ : BanditParams N K)
    {M : Fin N ≃. Fin K} : M ∈ θ.stableMatchings ↔ IsStableMatching θ.userRank θ.armRank M := by
  rw [BanditParams.stableMatchings_eq, GameTheory.mem_stableMatchings_iff]

theorem BanditParams.nonempty_stableMatchings {N K : ℕ} (θ : BanditParams N K) :
    θ.stableMatchings.Nonempty := by
  rw [θ.stableMatchings_eq]; exact GameTheory.nonempty_stableMatchings θ.userRank θ.armRank

/-- Interior parameter predicate `(μ, γ) ∈ (0, 1)^{2NK}`. -/
def BanditParams.isInterior {N K : ℕ} (θ : BanditParams N K) : Prop :=
  ∀ (i : Fin N) (j : Fin K), (θ.μ i j : ℝ) ∈ Set.Ioo 0 1 ∧ (θ.γ j i : ℝ) ∈ Set.Ioo 0 1


theorem BanditParams.isInterior_iff {N K : ℕ} (θ : BanditParams N K) :
    θ.isInterior ↔ ∀ (i : Fin N) (j : Fin K),
      (θ.μ i j : ℝ) ∈ Set.Ioo 0 1 ∧ (θ.γ j i : ℝ) ∈ Set.Ioo 0 1 := by rfl

end BanditInstance

section DivergenceAndBadParams

private lemma eq_zero_of_isSupportedProb {p q : unitInterval} (hq : (q : ℝ) = 0)
    (hs : IsSupportedProb (p : ℝ) (q : ℝ)) : p = 0 :=
  Subtype.ext (le_antisymm (not_lt.mp fun h ↦ lt_irrefl 0 (hq ▸ hs.1 h)) (unitInterval.nonneg p))

private lemma eq_one_of_isSupportedProb {p q : unitInterval} (hq : (q : ℝ) = 1)
    (hs : IsSupportedProb (p : ℝ) (q : ℝ)) : p = 1 :=
  Subtype.ext (le_antisymm (unitInterval.le_one p) (not_lt.mp fun h ↦ lt_irrefl 1 (hq ▸ hs.2 h)))

/-- Binary KL equivalence: `binaryKL p q ≠ ⊤` iff `IsSupportedProb p q`. -/
theorem binaryKL_ne_top_iff_isSupportedProb (p q : unitInterval) :
    binaryKL p q ≠ ⊤ ↔ IsSupportedProb (p : ℝ) (q : ℝ) := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · obtain rfl : q = 0 := Subtype.ext hq0.symm; rw [binaryKL_zero_right]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [eq_zero_of_isSupportedProb rfl h]⟩
    obtain rfl : p = 0 := by by_contra hne; simp [hne] at h
    exact isSupportedProb_self 0
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · obtain rfl : q = 1 := Subtype.ext hq1; rw [binaryKL_one_right]
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [eq_one_of_isSupportedProb rfl h]⟩
      obtain rfl : p = 1 := by by_contra hne; simp [hne] at h
      exact isSupportedProb_self 1
    · exact ⟨fun _ ↦ isSupportedProb_of_mem_Ioo (p : ℝ) ⟨hq0, hq1⟩,
        fun _ ↦ binaryKL_ne_top_of_pos_of_lt_one p hq0 hq1⟩

/-- Exact real-valued binary KL identity under finite KL (`IsSupportedProb`). -/
theorem toReal_binaryKL_eq_binaryKLDiv {p q : unitInterval} (hfin : binaryKL p q ≠ ⊤) :
    (binaryKL p q).toReal = binaryKLDiv (p : ℝ) (q : ℝ) := by
  have hs := (binaryKL_ne_top_iff_isSupportedProb p q).mp hfin
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · obtain rfl : q = 0 := Subtype.ext hq0.symm; simp [eq_zero_of_isSupportedProb rfl hs]
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · obtain rfl : q = 1 := Subtype.ext hq1; simp [eq_one_of_isSupportedProb rfl hs]
    · rw [binaryKL_of_pos_of_lt_one p hq0 hq1, ← binaryKLDiv_def,
        ENNReal.toReal_ofReal (binaryKLDiv_nonneg p.2 ⟨hq0, hq1⟩)]

/-- Pairwise KL divergence `kl(θ, lam; (i, j))` in `ℝ≥0∞` (`lower.tex:6`). -/
noncomputable def pairKL {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) :
    ℝ≥0∞ := binaryKL (θ.μ i j) (lam.μ i j) + binaryKL (θ.γ j i) (lam.γ j i)

theorem pairKL_def {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) :
    pairKL θ lam i j = binaryKL (θ.μ i j) (lam.μ i j) + binaryKL (θ.γ j i) (lam.γ j i) := by
  rfl

/-- Real-valued pairwise KL divergence `kl(θ, lam; (i, j))`. -/
noncomputable def pairKLReal {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) : ℝ :=
  binaryKLDiv (θ.μ i j : ℝ) (lam.μ i j : ℝ) + binaryKLDiv (θ.γ j i : ℝ) (lam.γ j i : ℝ)

theorem pairKLReal_def {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) :
    pairKLReal θ lam i j =
      binaryKLDiv (θ.μ i j : ℝ) (lam.μ i j : ℝ) +
        binaryKLDiv (θ.γ j i : ℝ) (lam.γ j i : ℝ) := by rfl

theorem toReal_pairKL_eq {N K : ℕ} {θ lam : BanditParams N K} {i : Fin N} {j : Fin K}
    (hfin : pairKL θ lam i j ≠ ⊤) : (pairKL θ lam i j).toReal = pairKLReal θ lam i j := by
  rw [pairKL_def, ENNReal.add_ne_top] at hfin
  rw [pairKL_def, ENNReal.toReal_add hfin.1 hfin.2, toReal_binaryKL_eq_binaryKLDiv hfin.1,
    toReal_binaryKL_eq_binaryKLDiv hfin.2, pairKLReal_def]

theorem pairKLReal_nonneg {N K : ℕ} {θ lam : BanditParams N K} {i : Fin N} {j : Fin K}
    (hfin : pairKL θ lam i j ≠ ⊤) : 0 ≤ pairKLReal θ lam i j :=
  toReal_pairKL_eq hfin ▸ ENNReal.toReal_nonneg

/-- Matching KL divergence `kl(θ, lam; M)` in `ℝ≥0∞` (`lower.tex:9`). -/
noncomputable def matchKL {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) : ℝ≥0∞ :=
  ∑ i : Fin N, match M i with | none => 0 | some j => pairKL θ lam i j

theorem matchKL_def {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) :
    matchKL θ lam M =
      ∑ i : Fin N, match M i with | none => 0 | some j => pairKL θ lam i j := by rfl

/-- Real-valued matching KL divergence `kl(θ, lam; M)`. -/
noncomputable def matchKLReal {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) : ℝ :=
  ∑ i : Fin N, match M i with | none => 0 | some j => pairKLReal θ lam i j

theorem matchKLReal_def {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) :
    matchKLReal θ lam M =
      ∑ i : Fin N, match M i with | none => 0 | some j => pairKLReal θ lam i j := by rfl

theorem matchKL_ne_top_of_forall {N K : ℕ} {θ lam : BanditParams N K}
    (hfin : ∀ i j, pairKL θ lam i j ≠ ⊤) (M : Fin N ≃. Fin K) : matchKL θ lam M ≠ ⊤ := by
  rw [matchKL_def, ENNReal.sum_ne_top]; intro i _; cases M i <;> [simp; exact hfin i _]

theorem toReal_matchKL_eq {N K : ℕ} {θ lam : BanditParams N K} {M : Fin N ≃. Fin K}
    (hfin : matchKL θ lam M ≠ ⊤) : (matchKL θ lam M).toReal = matchKLReal θ lam M := by
  rw [matchKL_def, ENNReal.sum_ne_top] at hfin
  rw [matchKL_def, ENNReal.toReal_sum hfin, matchKLReal_def]
  exact Finset.sum_congr rfl fun i hi ↦ by
    cases hm : M i <;> [simp; exact toReal_pairKL_eq (by simpa [hm] using hfin i hi)]

theorem matchKLReal_nonneg {N K : ℕ} {θ lam : BanditParams N K} {M : Fin N ≃. Fin K}
    (hfin : matchKL θ lam M ≠ ⊤) : 0 ≤ matchKLReal θ lam M :=
  toReal_matchKL_eq hfin ▸ ENNReal.toReal_nonneg

theorem sum_pair_tsum_matching_eq {N K : ℕ} (f : (Fin N ≃. Fin K) → ℝ)
    (w : Fin N → Fin K → ℝ) :
    ∑ i : Fin N, ∑ j : Fin K,
      (∑' M : Fin N ≃. Fin K, if M i = some j then f M * w i j else 0) =
      ∑' M : Fin N ≃. Fin K, f M * ∑ i : Fin N, match M i with | none => 0 | some j => w i j := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  simp_rw [(hasSum_fintype _).tsum_eq]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl fun M _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by cases M i <;> simp

/-- Locked pairs `Locked(θ)` (`\label{def:locked_edges}`, `lower.tex:21–23`): user-arm pairs
appearing in at least one stable matching of `θ`. -/
def lockedPairs {N K : ℕ} (θ : BanditParams N K) : Set (Fin N × Fin K) :=
  {p | ∃ M ∈ θ.stableMatchings, M p.1 = some p.2}

theorem lockedPairs_def {N K : ℕ} (θ : BanditParams N K) :
    lockedPairs θ = {p | ∃ M ∈ θ.stableMatchings, M p.1 = some p.2} := by rfl

theorem mem_lockedPairs_iff {N K : ℕ} {θ : BanditParams N K} {p : Fin N × Fin K} :
    p ∈ lockedPairs θ ↔ ∃ M ∈ θ.stableMatchings, M p.1 = some p.2 := by rfl

theorem forall_stable_matchKL_eq_zero_iff_lockedPairs {N K : ℕ} {θ lam : BanditParams N K} :
    (∀ M ∈ θ.stableMatchings, matchKL θ lam M = 0) ↔
      ∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1 := by
  refine ⟨fun h ⟨i, j⟩ ⟨M, hM, hMij⟩ ↦ ?_, fun h M hM ↦ ?_⟩
  · have hterm := (Finset.sum_eq_zero_iff.mp (h M hM)) i (Finset.mem_univ i)
    simp only [hMij, pairKL_def, add_eq_zero, binaryKL_eq_zero_iff] at hterm
    exact ⟨hterm.1.symm, hterm.2.symm⟩
  · rw [matchKL_def, Finset.sum_eq_zero_iff]; intro i _
    cases hMi : M i with
    | none => simp
    | some j => have hp := h (i, j) ⟨M, hM, hMi⟩; simp [pairKL_def, hp.1, hp.2]

/-- True Graves–Lai bad parameter set `Λ(θ)` (`lower.tex:13`). -/
def badParams {N K : ℕ} (θ : BanditParams N K) : Set (BanditParams N K) :=
  {lam | (∀ M ∈ θ.stableMatchings, matchKL θ lam M = 0) ∧
    Disjoint lam.stableMatchings θ.stableMatchings}

theorem badParams_def {N K : ℕ} (θ : BanditParams N K) :
    badParams θ = {lam | (∀ M ∈ θ.stableMatchings, matchKL θ lam M = 0) ∧
      Disjoint lam.stableMatchings θ.stableMatchings} := by rfl

theorem mem_badParams_iff {N K : ℕ} {θ lam : BanditParams N K} :
    lam ∈ badParams θ ↔ (∀ M ∈ θ.stableMatchings, matchKL θ lam M = 0) ∧
      Disjoint lam.stableMatchings θ.stableMatchings := by rfl

/-- Bad parameter set from Eq. (5) (`\label{eq:bad_set}`, `lower.tex:25–27`). Strictly larger than
`badParams θ` on general `Fin 2 × Fin 2` instances (`exists_mem_badParamsEq5_not_mem_badParams`),
consistent with `lower.tex:15–20` ("with possible strict inclusion"). -/
def badParamsEq5 {N K : ℕ} (θ : BanditParams N K) : Set (BanditParams N K) :=
  {lam | (lam.userRank, lam.armRank) ∉
      (⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2) ∧
    ∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1}

theorem badParamsEq5_def {N K : ℕ} (θ : BanditParams N K) :
    badParamsEq5 θ =
      {lam | (lam.userRank, lam.armRank) ∉
          (⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2) ∧
        ∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1} := by
  rfl

theorem mem_badParamsEq5_iff {N K : ℕ} {θ lam : BanditParams N K} :
    lam ∈ badParamsEq5 θ ↔
      (lam.userRank, lam.armRank) ∉
          (⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2) ∧
        ∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1 := by
  rfl

/-- Meet user partial preference digraph keeping shared pairwise strict preferences. -/
def meetUserRank {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K)) : Fin N → Digraph (Fin K) :=
  fun i ↦ ⟨fun j j' ↦ @LT.lt (Fin K) (Fu i).toLT j' j ∧ @LT.lt (Fin K) (Fu' i).toLT j' j⟩

/-- Meet arm partial preference digraph keeping shared pairwise strict preferences. -/
def meetArmRank {N K : ℕ} (Fa Fa' : Fin K → LinearOrder (Fin N)) : Fin K → Digraph (Fin N) :=
  fun j ↦ ⟨fun i i' ↦ @LT.lt (Fin N) (Fa j).toLT i' i ∧ @LT.lt (Fin N) (Fa' j).toLT i' i⟩

theorem meetUserRank_adj {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K)) (i : Fin N)
    (j j' : Fin K) :
    (meetUserRank Fu Fu' i).Adj j j' ↔
      @LT.lt (Fin K) (Fu i).toLT j' j ∧ @LT.lt (Fin K) (Fu' i).toLT j' j := by rfl

theorem meetArmRank_adj {N K : ℕ} (Fa Fa' : Fin K → LinearOrder (Fin N)) (j : Fin K)
    (i i' : Fin N) :
    (meetArmRank Fa Fa' j).Adj i i' ↔
      @LT.lt (Fin N) (Fa j).toLT i' i ∧ @LT.lt (Fin N) (Fa' j).toLT i' i := by rfl

theorem meetUserRank_le_left {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K)) :
    meetUserRank Fu Fu' ≤ strictToDigraph Fu := fun i j j' h ↦
  (strictToDigraph_adj Fu i j j').mpr ((meetUserRank_adj Fu Fu' i j j').mp h).1

theorem meetUserRank_le_right {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K)) :
    meetUserRank Fu Fu' ≤ strictToDigraph Fu' := fun i j j' h ↦
  (strictToDigraph_adj Fu' i j j').mpr ((meetUserRank_adj Fu Fu' i j j').mp h).2

theorem meetArmRank_le_left {N K : ℕ} (Fa Fa' : Fin K → LinearOrder (Fin N)) :
    meetArmRank Fa Fa' ≤ strictToDigraph Fa := fun j i i' h ↦
  (strictToDigraph_adj Fa j i i').mpr ((meetArmRank_adj Fa Fa' j i i').mp h).1

theorem meetArmRank_le_right {N K : ℕ} (Fa Fa' : Fin K → LinearOrder (Fin N)) :
    meetArmRank Fa Fa' ≤ strictToDigraph Fa' := fun j i i' h ↦
  (strictToDigraph_adj Fa' j i i').mpr ((meetArmRank_adj Fa Fa' j i i').mp h).2

theorem isPartialRank_meet {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K))
    (Fa Fa' : Fin K → LinearOrder (Fin N)) :
    IsPartialRank (meetUserRank Fu Fu') (meetArmRank Fa Fa') :=
  (isPartialRank_iff).mpr
    ⟨fun i j h ↦ isAcyclic_strictToDigraph Fu i j
      (Relation.TransGen.mono (meetUserRank_le_left Fu Fu' i) j j h),
     fun j i h ↦ isAcyclic_strictToDigraph Fa j i
      (Relation.TransGen.mono (meetArmRank_le_left Fa Fa' j) i i h)⟩

theorem left_mem_compatibleFullRanks_meet {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K))
    (Fa Fa' : Fin K → LinearOrder (Fin N)) :
    (Fu, Fa) ∈ compatibleFullRanks (meetUserRank Fu Fu') (meetArmRank Fa Fa') :=
  compatibleFullRanks_anti (meetUserRank_le_left Fu Fu') (meetArmRank_le_left Fa Fa') (by simp)

theorem right_mem_compatibleFullRanks_meet {N K : ℕ} (Fu Fu' : Fin N → LinearOrder (Fin K))
    (Fa Fa' : Fin K → LinearOrder (Fin N)) :
    (Fu', Fa') ∈ compatibleFullRanks (meetUserRank Fu Fu') (meetArmRank Fa Fa') :=
  compatibleFullRanks_anti (meetUserRank_le_right Fu Fu') (meetArmRank_le_right Fa Fa') (by simp)

/-- Sharp characterization: `F` belongs to `⋃ P ∈ A(θ), FullRank(P)` if and only if the meet
partial ranking `(meetUserRank θ.userRank F.1, meetArmRank θ.armRank F.2)` has a nonempty
super-stable matching set. -/
theorem mem_iUnion_admissible_iff_nonempty_superStable_meet {N K : ℕ} (θ : BanditParams N K)
    (F : (Fin N → LinearOrder (Fin K)) × (Fin K → LinearOrder (Fin N))) :
    F ∈ (⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2) ↔
      (superStableMatchings (meetUserRank θ.userRank F.1)
        (meetArmRank θ.armRank F.2)).Nonempty := by
  simp only [Set.mem_iUnion, exists_prop, mem_admissiblePartialRanks_iff,
    isAdmissiblePartialRank_iff]
  refine ⟨?_, fun hss ↦ ⟨(meetUserRank θ.userRank F.1, meetArmRank θ.armRank F.2),
    ⟨isPartialRank_meet _ _ _ _, left_mem_compatibleFullRanks_meet _ _ _ _, hss⟩,
    right_mem_compatibleFullRanks_meet _ _ _ _⟩⟩
  rintro ⟨P, ⟨hP_acyc, hθP, hss⟩, hFP⟩
  have hθ := (isCompatibleFullRank_iff hP_acyc).mp (mem_compatibleFullRanks_iff.mp hθP)
  have hF := (isCompatibleFullRank_iff hP_acyc).mp (mem_compatibleFullRanks_iff.mp hFP)
  exact hss.mono (superStableMatchings_mono
    (fun i j j' hadj ↦ (meetUserRank_adj _ _ i j j').mpr
      ⟨hθ.1 i j j' ((userStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj)),
       hF.1 i j j' ((userStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj))⟩)
    (fun j i i' hadj ↦ (meetArmRank_adj _ _ j i i').mpr
      ⟨hθ.2 j i i' ((armStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj)),
       hF.2 j i i' ((armStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj))⟩))

/-- True inclusion direction (`⊆`) of the admissible-set display in `lower.tex:17`: any full
ranking compatible with an admissible partial ranking of `θ` shares a stable matching with `θ`. -/
theorem iUnion_admissible_compatibleFullRanks_subset {N K : ℕ} (θ : BanditParams N K) :
    (⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2) ⊆
      {F | (stableMatchings F.1 F.2 ∩ θ.stableMatchings).Nonempty} := by
  intro F hF
  obtain ⟨P, hP_adm, hFP⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hF
  obtain ⟨hP_acyc, _, ⟨M, hM⟩⟩ :=
    isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP_adm)
  refine ⟨M, ?_, θ.stableMatchings_eq ▸
      superStableMatchings_subset_stableMatchings_of_mem_admissible hP_adm hM⟩
  rw [superStableMatchings_eq_iInter_compatibleFullRanks hP_acyc] at hM
  exact Set.mem_iInter₂.mp hM F hFP

/-- True inclusion `badParams θ ⊆ badParamsEq5 θ` (`lower.tex:25–27`). -/
theorem badParams_subset_badParamsEq5 {N K : ℕ} (θ : BanditParams N K) :
    badParams θ ⊆ badParamsEq5 θ := fun lam hlam ↦
  ⟨fun hmem ↦ Set.not_disjoint_iff.mpr (by
      have h := iUnion_admissible_compatibleFullRanks_subset θ hmem
      rwa [Set.mem_ofPred_eq, ← lam.stableMatchings_eq] at h) hlam.2,
    forall_stable_matchKL_eq_zero_iff_lockedPairs.mp hlam.1⟩

section Eq5Counterexample

private def ceMat (a b c d : unitInterval) (i j : Fin 2) : unitInterval :=
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
private noncomputable def p15 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
private noncomputable def p45 : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
private noncomputable def p110 : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
private noncomputable def p910 : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩

private lemma ceMat_inj {a b c d : unitInterval} (h0 : (a : ℝ) ≠ b) (h1 : (c : ℝ) ≠ d)
    (k : Fin 2) : Function.Injective (fun x ↦ (ceMat a b c d k x : ℝ)) := fun x y hxy ↦ by
  by_contra hne; fin_cases k <;> fin_cases x <;> fin_cases y <;> simp only [ceMat] at hxy <;>
    first | exact absurd rfl hne | exact absurd hxy h0 | exact absurd hxy.symm h0 |
      exact absurd hxy h1 | exact absurd hxy.symm h1

private noncomputable def ceTheta : BanditParams 2 2 :=
  ⟨ceMat p15 p45 p15 p45, ceMat p45 p15 p15 p45, (hasNoTies_iff).mpr
    ⟨ceMat_inj (by norm_num [p15, p45]) (by norm_num [p15, p45]),
     ceMat_inj (by norm_num [p15, p45]) (by norm_num [p15, p45])⟩⟩

private noncomputable def ceLambda : BanditParams 2 2 :=
  ⟨ceMat p15 p110 p15 p45, ceMat p45 p15 p910 p45, (hasNoTies_iff).mpr
    ⟨ceMat_inj (by norm_num [p15, p110]) (by norm_num [p15, p45]),
     ceMat_inj (by norm_num [p15, p45]) (by norm_num [p910, p45])⟩⟩

private theorem ce_refl_mem_theta : (Equiv.refl (Fin 2)).toPEquiv ∈ ceTheta.stableMatchings := by
  simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
    userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.userRank_lt_iff,
    BanditParams.armRank_lt_iff]
  intro i j ⟨hu, ha⟩; fin_cases i <;> fin_cases j
  · exact lt_irrefl _ (hu 0 (by simp))
  · have := ha 1 (by simp); norm_num [ceTheta, ceMat, p15, p45] at this
  · have := hu 1 (by simp); norm_num [ceTheta, ceMat, p15, p45] at this
  · exact lt_irrefl _ (hu 1 (by simp))

private theorem ce_refl_mem_lambda :
    (Equiv.refl (Fin 2)).toPEquiv ∈ ceLambda.stableMatchings := by
  simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
    userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.userRank_lt_iff]
  intro i j ⟨hu, _⟩; fin_cases i <;> fin_cases j
  · exact lt_irrefl _ (hu 0 (by simp))
  · have := hu 0 (by simp); norm_num [ceLambda, ceMat, p15, p110] at this
  · have := hu 1 (by simp); norm_num [ceLambda, ceMat, p15, p45] at this
  · exact lt_irrefl _ (hu 1 (by simp))

private theorem ce_stableMatchings_theta_eq :
    ceTheta.stableMatchings = {(Equiv.refl (Fin 2)).toPEquiv} := by
  ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ (Set.mem_singleton_iff.mp hM) ▸ ce_refl_mem_theta⟩
  have hM' := ceTheta.mem_stableMatchings_iff.mp hM
  have href := ceTheta.mem_stableMatchings_iff.mp ce_refl_mem_theta
  rcases Option.isSome_iff_exists.mp
    (by rw [isSome_eq_of_isStableMatching hM' href 0]; simp) with ⟨j0, hj0⟩
  rcases Option.isSome_iff_exists.mp
    (by rw [isSome_eq_of_isStableMatching hM' href 1]; simp) with ⟨j1, hj1⟩
  rw [Set.mem_singleton_iff]; fin_cases j0 <;> fin_cases j1
  · exact absurd ((M.eq_some_iff.mpr hj0).symm.trans (M.eq_some_iff.mpr hj1)) (by decide)
  · ext i; fin_cases i <;> simp [hj0, hj1]
  · exfalso; refine isStableMatching_iff.mp hM' 1 1 (isBlockingPair_iff.mpr
      ⟨userStrictlyPrefers_iff.mpr fun a ha ↦ by
        obtain rfl : a = 0 := Option.some.inj (ha.symm.trans hj1)
        rw [BanditParams.userRank_lt_iff]; norm_num [ceTheta, ceMat, p15, p45],
       armStrictlyPrefers_iff.mpr fun a ha ↦ by
        obtain rfl : a = 0 := Option.some.inj (ha.symm.trans (M.eq_some_iff.mpr hj0))
        rw [BanditParams.armRank_lt_iff]; norm_num [ceTheta, ceMat, p15, p45]⟩)
  · exact absurd ((M.eq_some_iff.mpr hj0).symm.trans (M.eq_some_iff.mpr hj1)) (by decide)

private theorem ce_not_mem_iUnion :
    (ceLambda.userRank, ceLambda.armRank) ∉
      (⋃ P ∈ admissiblePartialRanks ceTheta.userRank ceTheta.armRank,
        compatibleFullRanks P.1 P.2) := by
  rw [mem_iUnion_admissible_iff_nonempty_superStable_meet]; rintro ⟨M, hM⟩
  have hacyc :=
    isPartialRank_meet ceTheta.userRank ceLambda.userRank ceTheta.armRank ceLambda.armRank
  rw [superStableMatchings_eq_iInter_compatibleFullRanks hacyc] at hM
  have hM_theta : M ∈ ceTheta.stableMatchings := by
    rw [ceTheta.stableMatchings_eq]
    exact Set.mem_iInter₂.mp hM _ (left_mem_compatibleFullRanks_meet _ _ _ _)
  rw [ce_stableMatchings_theta_eq, Set.mem_singleton_iff] at hM_theta; subst hM_theta
  have hhyb : (ceTheta.userRank, ceLambda.armRank) ∈
      compatibleFullRanks (meetUserRank ceTheta.userRank ceLambda.userRank)
        (meetArmRank ceTheta.armRank ceLambda.armRank) := by
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hacyc]
    refine ⟨fun i j j' hp ↦ (userStrictPref_strictToDigraph ceTheta.userRank i j j').mp
        ((userStrictPref_def _ _ _ _).mpr (Relation.TransGen.mono (meetUserRank_le_left _ _ i)
          _ _ ((userStrictPref_def _ _ _ _).mp hp))),
      fun j i i' hp ↦ (armStrictPref_strictToDigraph ceLambda.armRank j i i').mp
        ((armStrictPref_def _ _ _ _).mpr (Relation.TransGen.mono (meetArmRank_le_right _ _ j)
          _ _ ((armStrictPref_def _ _ _ _).mp hp)))⟩
  have hM_hyb := Set.mem_iInter₂.mp hM _ hhyb
  rw [mem_stableMatchings_iff, isStableMatching_iff] at hM_hyb
  refine hM_hyb 0 1 (isBlockingPair_iff.mpr
    ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ by
      obtain rfl : j₀ = 0 := (Option.some.inj (by simpa using hj₀)).symm
      rw [BanditParams.userRank_lt_iff]; norm_num [ceTheta, ceMat, p15, p45],
     armStrictlyPrefers_iff.mpr fun i₀ hi₀ ↦ by
      obtain rfl : i₀ = 1 := (Option.some.inj (by simpa using hi₀)).symm
      rw [BanditParams.armRank_lt_iff]; norm_num [ceLambda, ceMat, p910, p45]⟩)

/-- Strict-inclusion witness for `lower.tex:15–20` ("with possible strict inclusion"): on
`Fin 2 × Fin 2`, there exist a bandit instance `θ` and a strict full ranking `F` sharing a
stable matching with `θ`, yet `F` is not compatible with any admissible partial ranking of `θ`. -/
theorem exists_compatible_inter_stable_not_mem_iUnion_admissible :
    ∃ (θ : BanditParams 2 2) (F : (Fin 2 → LinearOrder (Fin 2)) × (Fin 2 → LinearOrder (Fin 2))),
      (stableMatchings F.1 F.2 ∩ θ.stableMatchings).Nonempty ∧
        F ∉ ⋃ P ∈ admissiblePartialRanks θ.userRank θ.armRank, compatibleFullRanks P.1 P.2 :=
  ⟨ceTheta, (ceLambda.userRank, ceLambda.armRank),
    ⟨(Equiv.refl (Fin 2)).toPEquiv, ceLambda.stableMatchings_eq ▸ ce_refl_mem_lambda,
      ce_refl_mem_theta⟩, ce_not_mem_iUnion⟩

/-- Strict-inclusion witness comparing Eq. (5) (`\label{eq:bad_set}`, `lower.tex:25–27`) with
`Λ(θ)` (`lower.tex:13`): on `Fin 2 × Fin 2`, there exist `θ, lam : BanditParams 2 2` (with finite
KL everywhere) such that `lam ∈ badParamsEq5 θ` while `lam ∉ badParams θ`, illustrating why
Eq. (5) and `Λ(θ)` differ as sets while giving identical information constraints. -/
theorem exists_mem_badParamsEq5_not_mem_badParams :
    ∃ (θ lam : BanditParams 2 2),
      (∀ i j, pairKL θ lam i j ≠ ⊤) ∧ lam ∈ badParamsEq5 θ ∧ lam ∉ badParams θ := by
  refine ⟨ceTheta, ceLambda, fun i j ↦ ?_, ⟨ce_not_mem_iUnion, ?_⟩, fun hbad ↦ ?_⟩
  · rw [pairKL_def, ENNReal.add_ne_top]
    constructor <;> refine binaryKL_ne_top_of_pos_of_lt_one _ ?_ ?_ <;>
      fin_cases i <;> fin_cases j <;> norm_num [ceLambda, ceMat, p15, p45, p110, p910]
  · intro ⟨i, j⟩ ⟨M, hM, hMij⟩
    rw [ce_stableMatchings_theta_eq, Set.mem_singleton_iff] at hM; subst hM
    fin_cases i <;> fin_cases j <;> simp only [Equiv.toPEquiv_apply, Equiv.refl_apply,
      Option.some.injEq] at hMij <;> first | exact absurd hMij (by decide) |
      exact ⟨by simp [ceLambda, ceTheta, ceMat], by simp [ceLambda, ceTheta, ceMat]⟩
  · exact Set.not_disjoint_iff.mpr
      ⟨(Equiv.refl (Fin 2)).toPEquiv, ce_refl_mem_lambda, ce_refl_mem_theta⟩ hbad.2

end Eq5Counterexample

/-- Bad parameters `lam ∈ badParams θ` that have finite KL divergence from `θ` on every pair. -/
def badParamsAC {N K : ℕ} (θ : BanditParams N K) : Set (BanditParams N K) :=
  {lam ∈ badParams θ | ∀ (i : Fin N) (j : Fin K), pairKL θ lam i j ≠ ⊤}

/-- Eq. (5) bad parameters `lam ∈ badParamsEq5 θ` with finite KL divergence everywhere. -/
def badParamsEq5AC {N K : ℕ} (θ : BanditParams N K) : Set (BanditParams N K) :=
  {lam ∈ badParamsEq5 θ | ∀ (i : Fin N) (j : Fin K), pairKL θ lam i j ≠ ⊤}

/-- If `θ` is interior and `lam` has finite KL divergence from `θ` on every pair, then `lam` is
also interior (`(0, 1)^{2NK}`). -/
theorem isInterior_of_forall_pairKL_ne_top {N K : ℕ} {θ lam : BanditParams N K}
    (hθ : θ.isInterior) (hfin : ∀ i j, pairKL θ lam i j ≠ ⊤) : lam.isInterior := by
  intro i j
  have hne := ENNReal.add_ne_top.mp (pairKL_def θ lam i j ▸ hfin i j)
  have hμ := (isSupportedProb_iff _ _).mp
    ((binaryKL_ne_top_iff_isSupportedProb (θ.μ i j) (lam.μ i j)).mp hne.1)
  have hγ := (isSupportedProb_iff _ _).mp
    ((binaryKL_ne_top_iff_isSupportedProb (θ.γ j i) (lam.γ j i)).mp hne.2)
  exact ⟨⟨hμ.1 (hθ i j).1.1, hμ.2 (hθ i j).1.2⟩, ⟨hγ.1 (hθ i j).2.1, hγ.2 (hθ i j).2.2⟩⟩

/-- Every interior instance `lam ∈ (0, 1)^{2NK}` has finite KL divergence from any `θ` on every
pair. -/
theorem forall_pairKL_ne_top_of_isInterior {N K : ℕ} {θ lam : BanditParams N K}
    (hlam : lam.isInterior) : ∀ i j, pairKL θ lam i j ≠ ⊤ := fun i j ↦ by
  rw [pairKL_def, ENNReal.add_ne_top]
  exact ⟨binaryKL_ne_top_of_pos_of_lt_one _ (hlam i j).1.1 (hlam i j).1.2,
    binaryKL_ne_top_of_pos_of_lt_one _ (hlam i j).2.1 (hlam i j).2.2⟩

/-- Inclusion between finite-KL alternative families: `badParamsAC θ ⊆ badParamsEq5AC θ`
(`lower.tex:25–27`, `proof_app_lower.tex:4`). -/
theorem badParamsAC_subset_badParamsEq5AC {N K : ℕ} (θ : BanditParams N K) :
    badParamsAC θ ⊆ badParamsEq5AC θ := fun _ h ↦
  ⟨badParams_subset_badParamsEq5 θ h.1, h.2⟩

/-- Coordinatewise maximum user mean `max {μ_{i,j}(θ), μ_{i,j}(lam)}` (`proof_app_lower.tex:6`). -/
def maxCoordsUser {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) : ℝ :=
  max (θ.μ i j : ℝ) (lam.μ i j : ℝ)

theorem maxCoordsUser_def {N K : ℕ} (θ lam : BanditParams N K) (i : Fin N) (j : Fin K) :
    maxCoordsUser θ lam i j = max (θ.μ i j : ℝ) (lam.μ i j : ℝ) := by rfl

/-- Coordinatewise maximum arm mean `max {γ_{j,i}(θ), γ_{j,i}(lam)}` (`proof_app_lower.tex:6`). -/
def maxCoordsArm {N K : ℕ} (θ lam : BanditParams N K) (j : Fin K) (i : Fin N) : ℝ :=
  max (θ.γ j i : ℝ) (lam.γ j i : ℝ)

theorem maxCoordsArm_def {N K : ℕ} (θ lam : BanditParams N K) (j : Fin K) (i : Fin N) :
    maxCoordsArm θ lam j i = max (θ.γ j i : ℝ) (lam.γ j i : ℝ) := by rfl

/-- Real-valued matching KL divergence `kl(θ, max(θ, lam); M)` at the coordinatewise maximum
(`proof_app_lower.tex:6–11`). -/
noncomputable def maxMatchKLReal {N K : ℕ} (θ lam : BanditParams N K)
    (M : Fin N ≃. Fin K) : ℝ :=
  ∑ i : Fin N, match M i with
    | none => 0
    | some j =>
        binaryKLDiv (θ.μ i j : ℝ) (maxCoordsUser θ lam i j) +
          binaryKLDiv (θ.γ j i : ℝ) (maxCoordsArm θ lam j i)

theorem maxMatchKLReal_def {N K : ℕ} (θ lam : BanditParams N K) (M : Fin N ≃. Fin K) :
    maxMatchKLReal θ lam M =
      ∑ i : Fin N, match M i with
        | none => 0
        | some j =>
            binaryKLDiv (θ.μ i j : ℝ) (maxCoordsUser θ lam i j) +
              binaryKLDiv (θ.γ j i : ℝ) (maxCoordsArm θ lam j i) := by rfl

private lemma perturb_unitInterval_vec {m : ℕ} (u t : Fin m → unitInterval)
    (hu : Function.Injective (fun k ↦ (u k : ℝ))) :
    ∃ v : Fin m → unitInterval,
      (∀ k₁ k₂, (v k₁ : ℝ) < (v k₂ : ℝ) ↔ (u k₁ : ℝ) < (u k₂ : ℝ)) ∧
      (∀ k, u k = t k → v k = t k) ∧ (∀ k, (u k : ℝ) ∈ Set.Ioo 0 1 → v k = u k) ∧
      (∀ k, u k ≠ t k → (v k : ℝ) ∈ Set.Ioo 0 1) := by
  classical
  let f (r : Fin m) : ℝ :=
    min (if 0 < (u r : ℝ) then (u r : ℝ) else 1) (if (u r : ℝ) < 1 then 1 - (u r : ℝ) else 1)
  let G : Finset ℝ := Finset.univ.image f ∪ {1 / 2}
  let d : ℝ := G.min' (by simp [G])
  have hd_pos : 0 < d := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hm | hs
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
      exact lt_min (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    · simp only [Finset.mem_singleton] at hs; linarith
  let ε : ℝ := d / 2
  have hε_pos : 0 < ε := half_pos hd_pos
  have hε_half : ε < 1 / 2 := by
    have : d ≤ 1 / 2 := Finset.min'_le _ _ (by simp [G]); dsimp [ε]; linarith
  have hε0 (r : Fin m) (hr : 0 < (u r : ℝ)) : ε < (u r : ℝ) := by
    have h1 : d ≤ f r := Finset.min'_le _ _ (by simp [G])
    have h2 : f r ≤ (u r : ℝ) := (min_le_left _ _).trans (by simp [hr]); dsimp [ε]; linarith
  have hε1 (r : Fin m) (hr : (u r : ℝ) < 1) : (u r : ℝ) < 1 - ε := by
    have h1 : d ≤ f r := Finset.min'_le _ _ (by simp [G])
    have h2 : f r ≤ 1 - (u r : ℝ) := (min_le_right _ _).trans (by simp [hr]); dsimp [ε]; linarith
  let v : Fin m → unitInterval := fun k ↦
    if u k = t k then u k else if (u k : ℝ) = 0 then ⟨ε, hε_pos.le, by linarith⟩
    else if (u k : ℝ) = 1 then ⟨1 - ε, by linarith, by linarith⟩ else u k
  have hv_lt (k₁ k₂ : Fin m) (hlt : (u k₁ : ℝ) < (u k₂ : ℝ)) : (v k₁ : ℝ) < (v k₂ : ℝ) := by
    have h1 : (u k₁ : ℝ) < 1 := hlt.trans_le (unitInterval.le_one _)
    have h0 : 0 < (u k₂ : ℝ) := (unitInterval.nonneg _).trans_lt hlt
    dsimp [v]; split_ifs
    all_goals
      (first
      | exact hlt
      | exact absurd (by assumption : (u k₂ : ℝ) = 0) h0.ne'
      | exact absurd (by assumption : (u k₁ : ℝ) = 1) h1.ne
      | (change _ < (u k₂ : ℝ); exact hε0 k₂ h0)
      | (change (u k₁ : ℝ) < _; exact hε1 k₁ h1)
      | (change (ε : ℝ) < 1 - ε; linarith))
  refine ⟨v, fun k₁ k₂ ↦ ⟨fun h ↦ ?_, hv_lt k₁ k₂⟩, fun k hk ↦ by simp [v, hk], ?_, ?_⟩
  · by_contra hnot; rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
    · exact lt_asymm h (hv_lt k₂ k₁ hgt)
    · exact lt_irrefl _ (hu heq ▸ h)
  · intro k hk; dsimp [v]; split_ifs with _ hz ho <;>
      first | rfl | exact absurd hz hk.1.ne' | exact absurd ho hk.2.ne
  · intro k hne; dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; split_ifs with hz ho
    · exact ⟨hε_pos, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hz),
        lt_of_le_of_ne (unitInterval.le_one _) ho⟩

private lemma exists_ac_preserving {N K : ℕ} (θ lam : BanditParams N K) :
    ∃ lam' : BanditParams N K,
      lam'.userRank = lam.userRank ∧ lam'.armRank = lam.armRank ∧
      (∀ i j, pairKL θ lam' i j ≠ ⊤) ∧
      (∀ i j, lam.μ i j = θ.μ i j → lam'.μ i j = θ.μ i j) ∧
      (∀ j i, lam.γ j i = θ.γ j i → lam'.γ j i = θ.γ j i) ∧
      (∀ i j, pairKL θ lam i j ≠ ⊤ → pairKL θ lam' i j = pairKL θ lam i j) := by
  choose μ' hμ_lt hμ_eq hμ_Ioo hμ_open using
    fun i : Fin N ↦ perturb_unitInterval_vec (lam.μ i) (θ.μ i) (lam.noTies_means.user_inj i)
  choose γ' hγ_lt hγ_eq hγ_Ioo hγ_open using
    fun j : Fin K ↦ perturb_unitInterval_vec (lam.γ j) (θ.γ j) (lam.noTies_means.arm_inj j)
  have inj_of_lt {m : ℕ} {u v : Fin m → unitInterval}
      (h : ∀ a b, (v a : ℝ) < (v b : ℝ) ↔ (u a : ℝ) < (u b : ℝ))
      (hu : Function.Injective (fun k ↦ (u k : ℝ))) :
      Function.Injective (fun k ↦ (v k : ℝ)) := fun a b hab ↦
    hu (le_antisymm (not_lt.mp <| by rw [← h]; simp [hab]) (not_lt.mp <| by rw [← h]; simp [hab]))
  let lam' : BanditParams N K := ⟨μ', γ', (hasNoTies_iff).mpr
    ⟨fun i ↦ inj_of_lt (hμ_lt i) (lam.noTies_means.user_inj i),
     fun j ↦ inj_of_lt (hγ_lt j) (lam.noTies_means.arm_inj j)⟩⟩
  have hu : lam'.userRank = lam.userRank := funext fun i ↦ LinearOrder.ext fun a b ↦ by
    rw [← @not_lt _ (lam'.userRank i) b a, ← @not_lt _ (lam.userRank i) b a]
    simpa [BanditParams.userRank_lt_iff] using (hμ_lt i b a).not
  have ha : lam'.armRank = lam.armRank := funext fun j ↦ LinearOrder.ext fun a b ↦ by
    rw [← @not_lt _ (lam'.armRank j) b a, ← @not_lt _ (lam.armRank j) b a]
    simpa [BanditParams.armRank_lt_iff] using (hγ_lt j b a).not
  have mem_Ioo {p q : unitInterval} (hfin : binaryKL p q ≠ ⊤) (hne : q ≠ p) :
      (q : ℝ) ∈ Set.Ioo 0 1 := by
    have hs := (binaryKL_ne_top_iff_isSupportedProb p q).mp hfin
    exact ⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm fun hz ↦ hne
      (eq_zero_of_isSupportedProb hz hs ▸ Subtype.ext hz)),
      lt_of_le_of_ne (unitInterval.le_one _) fun ho ↦ hne
        (eq_one_of_isSupportedProb ho hs ▸ Subtype.ext ho)⟩
  refine ⟨lam', hu, ha, fun i j ↦ ?_, hμ_eq, hγ_eq, fun i j hfin ↦ ?_⟩
  · rw [pairKL_def, ENNReal.add_ne_top]
    constructor <;> rw [binaryKL_ne_top_iff_isSupportedProb]
    · by_cases heq : lam.μ i j = θ.μ i j
      · exact (hμ_eq i j heq).symm ▸ isSupportedProb_self _
      · exact isSupportedProb_of_mem_Ioo _ (hμ_open i j heq)
    · by_cases heq : lam.γ j i = θ.γ j i
      · exact (hγ_eq j i heq).symm ▸ isSupportedProb_self _
      · exact isSupportedProb_of_mem_Ioo _ (hγ_open j i heq)
  · rw [pairKL_def, ENNReal.add_ne_top] at hfin
    have hmμ : lam'.μ i j = lam.μ i j := by
      by_cases heq : lam.μ i j = θ.μ i j
      · exact (hμ_eq i j heq).trans heq.symm
      · exact hμ_Ioo i j (mem_Ioo hfin.1 heq)
    have hmγ : lam'.γ j i = lam.γ j i := by
      by_cases heq : lam.γ j i = θ.γ j i
      · exact (hγ_eq j i heq).trans heq.symm
      · exact hγ_Ioo j i (mem_Ioo hfin.2 heq)
    rw [pairKL_def, pairKL_def, hmμ, hmγ]

theorem exists_badParamsAC_of_badParams {N K : ℕ} {θ lam : BanditParams N K}
    (hlam : lam ∈ badParams θ) :
    ∃ lam' ∈ badParamsAC θ,
      lam'.userRank = lam.userRank ∧ lam'.armRank = lam.armRank ∧
      (∀ i j, pairKL θ lam i j ≠ ⊤ → pairKL θ lam' i j = pairKL θ lam i j) := by
  obtain ⟨lam', hu, ha, hac, hμ, hγ, hkl⟩ := exists_ac_preserving θ lam
  have hlock := forall_stable_matchKL_eq_zero_iff_lockedPairs.mp (mem_badParams_iff.mp hlam).1
  refine ⟨lam', ⟨(mem_badParams_iff).mpr ⟨forall_stable_matchKL_eq_zero_iff_lockedPairs.mpr
    fun p hp ↦ ⟨hμ p.1 p.2 (hlock p hp).1, hγ p.2 p.1 (hlock p hp).2⟩, ?_⟩, hac⟩, hu, ha, hkl⟩
  rw [lam'.stableMatchings_eq, hu, ha, ← lam.stableMatchings_eq]; exact hlam.2

/-- Lower-bound LP feasibility over `badParamsAC θ` (`lower.tex:35–37`,
`arXiv:2506.15926v2`). -/
def IsFeasibleLower {N K : ℕ} (θ : BanditParams N K) (η : (Fin N ≃. Fin K) → ℝ) : Prop :=
  (∀ M, 0 ≤ η M) ∧ ∀ lam ∈ badParamsAC θ, 1 ≤ ∑ i : Fin N, ∑ j : Fin K,
    ∑' M : Fin N ≃. Fin K,
      if M i = some j then (θ.stableMatchingsᶜ).indicator η M * pairKLReal θ lam i j else 0

/-- Lower-bound LP feasibility over `badParamsEq5AC θ` (Eq. (5)). -/
def IsFeasibleLowerEq5 {N K : ℕ} (θ : BanditParams N K) (η : (Fin N ≃. Fin K) → ℝ) : Prop :=
  (∀ M, 0 ≤ η M) ∧ ∀ lam ∈ badParamsEq5AC θ, 1 ≤ ∑ i : Fin N, ∑ j : Fin K,
    ∑' M : Fin N ≃. Fin K,
      if M i = some j then (θ.stableMatchingsᶜ).indicator η M * pairKLReal θ lam i j else 0

/-- `ℝ≥0∞`-valued lower-bound feasibility over all `lam ∈ badParams θ`. -/
def IsFeasibleLowerENN {N K : ℕ} (θ : BanditParams N K) (η : (Fin N ≃. Fin K) → ℝ) : Prop :=
  (∀ M, 0 ≤ η M) ∧ ∀ lam ∈ badParams θ, 1 ≤ ∑' M : Fin N ≃. Fin K,
    ENNReal.ofReal ((θ.stableMatchingsᶜ).indicator η M) * matchKL θ lam M

theorem isFeasibleLower_iff_matchKL {N K : ℕ} {θ : BanditParams N K}
    {η : (Fin N ≃. Fin K) → ℝ} :
    IsFeasibleLower θ η ↔ (∀ M, 0 ≤ η M) ∧ ∀ lam ∈ badParamsAC θ,
      1 ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M := by
  unfold IsFeasibleLower; refine and_congr_right fun _ ↦ forall₂_congr fun lam _ ↦ ?_
  rw [sum_pair_tsum_matching_eq _ (pairKLReal θ lam)]; rfl

theorem isFeasibleLowerENN_iff_isFeasibleLower {N K : ℕ} {θ : BanditParams N K}
    {η : (Fin N ≃. Fin K) → ℝ} : IsFeasibleLowerENN θ η ↔ IsFeasibleLower θ η := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  have to_ofReal {lam : BanditParams N K} {M : Fin N ≃. Fin K} (hf : matchKL θ lam M ≠ ⊤) :
      matchKL θ lam M = ENNReal.ofReal (matchKLReal θ lam M) := by
    rw [← toReal_matchKL_eq hf, ENNReal.ofReal_toReal hf]
  rw [isFeasibleLower_iff_matchKL]
  refine and_congr_right fun hη ↦ ⟨fun h lam hlam ↦ ?_, fun h lam hlam ↦ ?_⟩
  · have hnn (M : Fin N ≃. Fin K) :
        0 ≤ (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M :=
      mul_nonneg (Set.indicator_nonneg (fun M _ ↦ hη M) M)
        (matchKLReal_nonneg (matchKL_ne_top_of_forall hlam.2 M))
    have hE := h lam hlam.1; rw [(hasSum_fintype _).tsum_eq] at hE
    have hsum : ∑ M : Fin N ≃. Fin K,
          ENNReal.ofReal ((θ.stableMatchingsᶜ).indicator η M) * matchKL θ lam M =
        ENNReal.ofReal (∑' M : Fin N ≃. Fin K,
          (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M) := by
      rw [(hasSum_fintype _).tsum_eq, ENNReal.ofReal_sum_of_nonneg fun M _ ↦ hnn M]
      exact Finset.sum_congr rfl fun M _ ↦ by
        rw [to_ofReal (matchKL_ne_top_of_forall hlam.2 M),
          ENNReal.ofReal_mul (Set.indicator_nonneg (fun M _ ↦ hη M) M)]
    rw [hsum, ← ENNReal.ofReal_one] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (by rw [(hasSum_fintype _).tsum_eq]
                                            exact Finset.sum_nonneg fun M _ ↦ hnn M)).mp hE
  · by_cases htop : ∃ M : Fin N ≃. Fin K,
        0 < (θ.stableMatchingsᶜ).indicator η M ∧ matchKL θ lam M = ⊤
    · obtain ⟨M₀, hM₀_pos, hM₀_top⟩ := htop; rw [(hasSum_fintype _).tsum_eq]
      have hle := Finset.single_le_sum (f := fun M : Fin N ≃. Fin K ↦
        ENNReal.ofReal ((θ.stableMatchingsᶜ).indicator η M) * matchKL θ lam M)
        (fun _ _ ↦ bot_le) (Finset.mem_univ M₀)
      rw [hM₀_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM₀_pos).ne'] at hle
      exact le_top.trans hle
    · push Not at htop; obtain ⟨lam', hlam', _, _, hkl⟩ := exists_badParamsAC_of_badParams hlam
      have h1_le : (1 : ℝ) ≤ ∑ M : Fin N ≃. Fin K,
          (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam' M := by
        rw [← (hasSum_fintype _).tsum_eq]; exact h lam' hlam'
      rw [(hasSum_fintype _).tsum_eq, ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_le_ofReal h1_le).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun M _ ↦ mul_nonneg (Set.indicator_nonneg
        (fun M _ ↦ hη M) M) (matchKLReal_nonneg (matchKL_ne_top_of_forall hlam'.2 M)))]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hM : (θ.stableMatchingsᶜ).indicator η M = 0
      · simp [hM]
      · have hpos : 0 < (θ.stableMatchingsᶜ).indicator η M :=
          lt_of_le_of_ne (Set.indicator_nonneg (fun M _ ↦ hη M) M) (Ne.symm hM)
        have hmfin : matchKL θ lam M ≠ ⊤ := htop M hpos
        have hm_eq : matchKL θ lam' M = matchKL θ lam M := by
          rw [matchKL_def, ENNReal.sum_ne_top] at hmfin; rw [matchKL_def]
          exact Finset.sum_congr rfl fun i hi ↦ by
            cases hMi : M i <;> [rfl; exact hkl i _ (by simpa [hMi] using hmfin i hi)]
        rw [ENNReal.ofReal_mul hpos.le, ← to_ofReal (hm_eq ▸ hmfin), hm_eq]

/-- Lower-bound constant `c(θ)` (`lower.tex:33–38`, `arXiv:2506.15926v2`). -/
noncomputable def primalLowerVal {N K : ℕ} (θ : BanditParams N K) : ℝ :=
  sInf {c : ℝ | ∃ η : (Fin N ≃. Fin K) → ℝ,
    IsFeasibleLower θ η ∧ c = ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M}

/-- Lower-bound constant defined over Eq. (5) bad parameters `badParamsEq5AC θ`. -/
noncomputable def primalLowerValEq5 {N K : ℕ} (θ : BanditParams N K) : ℝ :=
  sInf {c : ℝ | ∃ η : (Fin N ≃. Fin K) → ℝ,
    IsFeasibleLowerEq5 θ η ∧ c = ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M}

theorem primalLowerVal_nonneg {N K : ℕ} (θ : BanditParams N K) : 0 ≤ primalLowerVal θ := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  refine Real.sInf_nonneg ?_; rintro _ ⟨η, hη, rfl⟩
  rw [(hasSum_fintype _).tsum_eq]
  exact Finset.sum_nonneg fun M _ ↦ Set.indicator_nonneg (fun M _ ↦ hη.1 M) M

private lemma flip_kl_bound {m : ℕ} {u v : Fin m → unitInterval} {a b : Fin m}
    (hu : (u a : ℝ) < (u b : ℝ)) (hv : (v b : ℝ) < (v a : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ_le : δ ≤ |(u a : ℝ) - (u b : ℝ)|) (ha : binaryKL (u a) (v a) ≠ ⊤)
    (hb : binaryKL (u b) (v b) ≠ ⊤) :
    δ * δ ≤ binaryKLDiv (u a : ℝ) (v a : ℝ) + binaryKLDiv (u b : ℝ) (v b : ℝ) := by
  have hpk (p q : unitInterval) (hf : binaryKL p q ≠ ⊤) :
      2 * ((p : ℝ) - (q : ℝ)) ^ 2 ≤ binaryKLDiv (p : ℝ) (q : ℝ) := by
    have h1 := ofReal_two_mul_sq_sub_le_binaryKL p q
    have h2 : binaryKL p q = ENNReal.ofReal (binaryKLDiv (p : ℝ) (q : ℝ)) := by
      rw [← toReal_binaryKL_eq_binaryKLDiv hf, ENNReal.ofReal_toReal hf]
    rwa [h2, ENNReal.ofReal_le_ofReal_iff (toReal_binaryKL_eq_binaryKLDiv hf ▸
      ENNReal.toReal_nonneg)] at h1
  rw [abs_of_neg (sub_neg.mpr hu), neg_sub] at hδ_le
  have hsq1 : δ * δ ≤ (((v a : ℝ) - (u a : ℝ)) + ((u b : ℝ) - (v b : ℝ))) ^ 2 := by
    nlinarith [show δ ≤ ((v a : ℝ) - (u a : ℝ)) + ((u b : ℝ) - (v b : ℝ)) by linarith]
  have hsq2 : (δ * δ) / 2 ≤ ((u a : ℝ) - (v a : ℝ)) ^ 2 + ((u b : ℝ) - (v b : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (((v a : ℝ) - (u a : ℝ)) - ((u b : ℝ) - (v b : ℝ)))]
  linarith [hpk _ _ ha, hpk _ _ hb]

private lemma exists_reversed_pair {m : ℕ} {u v : Fin m → unitInterval}
    {L₁ L₂ : LinearOrder (Fin m)}
    (h₁ : ∀ a b, @LT.lt (Fin m) L₁.toLT a b ↔ (u a : ℝ) < (u b : ℝ))
    (h₂ : ∀ a b, @LT.lt (Fin m) L₂.toLT a b ↔ (v a : ℝ) < (v b : ℝ))
    (hu : Function.Injective (fun k ↦ (u k : ℝ))) (hv : Function.Injective (fun k ↦ (v k : ℝ)))
    (hne : L₂ ≠ L₁) : ∃ a b : Fin m, (u a : ℝ) < (u b : ℝ) ∧ (v b : ℝ) < (v a : ℝ) := by
  have hex : ∃ a b, (u a : ℝ) < (u b : ℝ) ∧ ¬ (v a : ℝ) < (v b : ℝ) := by
    by_contra hno; push Not at hno; apply hne; refine LinearOrder.ext fun a b ↦ ?_
    rw [← @not_lt _ L₂ b a, ← @not_lt _ L₁ b a, h₂, h₁]
    refine not_congr ⟨fun hlt ↦ ?_, fun hlt ↦ hno b a hlt⟩
    by_contra hnot; rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
    · exact lt_asymm hlt (hno a b hgt)
    · exact lt_irrefl _ (hu heq ▸ hlt)
  obtain ⟨a, b, h1, h2⟩ := hex
  rcases (not_lt.mp h2).eq_or_lt with heq | hlt
  · exact absurd (hv heq) fun h ↦ by subst h; exact lt_irrefl _ h1
  · exact ⟨a, b, h1, hlt⟩

private lemma reversed_pair_nonlocked_kl {m : ℕ} {u v : Fin m → unitInterval} {w : Fin m → ℝ}
    {L₁ L₂ : LinearOrder (Fin m)} {locked : Set (Fin m)} {δ : ℝ} (hδ_pos : 0 < δ)
    (h₁ : ∀ a b, @LT.lt (Fin m) L₁.toLT a b ↔ (u a : ℝ) < (u b : ℝ))
    (h₂ : ∀ a b, @LT.lt (Fin m) L₂.toLT a b ↔ (v a : ℝ) < (v b : ℝ))
    (hu : Function.Injective (fun k ↦ (u k : ℝ))) (hv : Function.Injective (fun k ↦ (v k : ℝ)))
    (hne : L₂ ≠ L₁) (hδ_le : ∀ a b, a ≠ b → δ ≤ |(u a : ℝ) - (u b : ℝ)|)
    (hfin : ∀ k, binaryKL (u k) (v k) ≠ ⊤) (hw_nn : ∀ k, 0 ≤ w k)
    (hlock : ∀ k ∈ locked, v k = u k ∧ w k = 0) :
    ∃ k₀ ∉ locked, (δ * δ) / 2 ≤ binaryKLDiv (u k₀ : ℝ) (v k₀ : ℝ) + w k₀ := by
  obtain ⟨a, b, hθlt, hlamlt⟩ := exists_reversed_pair h₁ h₂ hu hv hne
  have hbd := flip_kl_bound hθlt hlamlt hδ_pos.le
    (hδ_le a b fun h ↦ by subst h; exact lt_irrefl _ hθlt) (hfin a) (hfin b)
  have hsum : δ * δ ≤ (binaryKLDiv (u a : ℝ) (v a : ℝ) + w a) +
      (binaryKLDiv (u b : ℝ) (v b : ℝ) + w b) := by linarith [hw_nn a, hw_nn b]
  have hδ2 : 0 ≤ δ * δ := mul_nonneg hδ_pos.le hδ_pos.le
  by_cases haL : a ∈ locked <;> by_cases hbL : b ∈ locked
  · exfalso; rw [(hlock a haL).1, (hlock b hbL).1] at hlamlt; exact lt_asymm hθlt hlamlt
  · exact ⟨b, hbL, by simp [(hlock a haL).1, (hlock a haL).2] at hsum; linarith⟩
  · exact ⟨a, haL, by simp [(hlock b hbL).1, (hlock b hbL).2] at hsum; linarith⟩
  · rcases le_total (binaryKLDiv (u a : ℝ) (v a : ℝ) + w a)
        (binaryKLDiv (u b : ℝ) (v b : ℝ) + w b) with _ | _
    · exact ⟨b, hbL, by linarith⟩
    · exact ⟨a, haL, by linarith⟩

theorem feasibleLowerEq5_nonempty {N K : ℕ} (θ : BanditParams N K) :
    ∃ η : (Fin N ≃. Fin K) → ℝ, IsFeasibleLowerEq5 θ η := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  by_cases hemp : (badParamsEq5AC θ).Nonempty
  swap; · exact ⟨0, fun _ ↦ le_rfl, fun lam hlam ↦ absurd ⟨lam, hlam⟩ hemp⟩
  let G : Finset ℝ :=
    (Finset.univ.image fun p : Fin N × Fin K × Fin K ↦
      if p.2.1 ≠ p.2.2 then |(θ.μ p.1 p.2.1 : ℝ) - (θ.μ p.1 p.2.2 : ℝ)| else 1) ∪
    (Finset.univ.image fun q : Fin K × Fin N × Fin N ↦
      if q.2.1 ≠ q.2.2 then |(θ.γ q.1 q.2.1 : ℝ) - (θ.γ q.1 q.2.2 : ℝ)| else 1) ∪ {1}
  have hG_pos : ∀ x ∈ G, (0 : ℝ) < x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h1 | hx1
    · rcases Finset.mem_union.mp h1 with hμ | hγ
      · obtain ⟨⟨i, _, _⟩, _, rfl⟩ := Finset.mem_image.mp hμ
        split_ifs with hne <;> [exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
          hne (θ.noTies_means.user_inj i h)); exact zero_lt_one]
      · obtain ⟨⟨j, _, _⟩, _, rfl⟩ := Finset.mem_image.mp hγ
        split_ifs with hne <;> [exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
          hne (θ.noTies_means.arm_inj j h)); exact zero_lt_one]
    · simp only [Finset.mem_singleton] at hx1; linarith
  let δ : ℝ := G.min' ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  have hδ_pos : 0 < δ := hG_pos _ (Finset.min'_mem G _)
  let C : ℝ := 2 / (δ * δ)
  have hC_pos : 0 < C := div_pos two_pos (mul_pos hδ_pos hδ_pos)
  refine ⟨fun _ ↦ C, fun _ ↦ hC_pos.le, fun lam hlam ↦ ?_⟩
  rw [sum_pair_tsum_matching_eq _ (pairKLReal θ lam)]
  change 1 ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator (fun _ ↦ C) M *
    matchKLReal θ lam M
  have hne_rank : lam.userRank ≠ θ.userRank ∨ lam.armRank ≠ θ.armRank := by
    by_contra heq; push Not at heq; refine hlam.1.1 ?_; rw [heq.1, heq.2, Set.mem_iUnion₂]
    exact ⟨(strictToDigraph θ.userRank, strictToDigraph θ.armRank),
      strictToDigraph_mem_admissible _ _, by simp⟩
  have hpair_ge : ∃ (i : Fin N) (j : Fin K),
      (i, j) ∉ lockedPairs θ ∧ (δ * δ) / 2 ≤ pairKLReal θ lam i j := by
    rcases hne_rank with hu | ha
    · obtain ⟨i, hi⟩ : ∃ i, lam.userRank i ≠ θ.userRank i := by
        by_contra hno; push Not at hno; exact hu (funext hno)
      obtain ⟨j₀, hj₀, hkl⟩ := reversed_pair_nonlocked_kl (locked := {k | (i, k) ∈ lockedPairs θ})
        hδ_pos (fun _ _ ↦ θ.userRank_lt_iff) (fun _ _ ↦ lam.userRank_lt_iff)
        (θ.noTies_means.user_inj i) (lam.noTies_means.user_inj i) hi
        (fun a b hne ↦ by simpa [hne] using Finset.min'_le G _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a, b))))))
        (fun k ↦ (ENNReal.add_ne_top.mp (hlam.2 i k)).1)
        (fun k ↦ toReal_binaryKL_eq_binaryKLDiv (ENNReal.add_ne_top.mp (hlam.2 i k)).2 ▸
          ENNReal.toReal_nonneg)
        (fun k hk ↦ ⟨(hlam.1.2 (i, k) hk).1, by simp [(hlam.1.2 (i, k) hk).2]⟩)
      exact ⟨i, j₀, hj₀, by simpa [pairKLReal_def] using hkl⟩
    · obtain ⟨j, hj⟩ : ∃ j, lam.armRank j ≠ θ.armRank j := by
        by_contra hno; push Not at hno; exact ha (funext hno)
      obtain ⟨i₀, hi₀, hkl⟩ := reversed_pair_nonlocked_kl (locked := {k | (k, j) ∈ lockedPairs θ})
        hδ_pos (fun _ _ ↦ θ.armRank_lt_iff) (fun _ _ ↦ lam.armRank_lt_iff)
        (θ.noTies_means.arm_inj j) (lam.noTies_means.arm_inj j) hj
        (fun a b hne ↦ by simpa [hne] using Finset.min'_le G _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, a, b))))))
        (fun k ↦ (ENNReal.add_ne_top.mp (hlam.2 k j)).2)
        (fun k ↦ toReal_binaryKL_eq_binaryKLDiv (ENNReal.add_ne_top.mp (hlam.2 k j)).1 ▸
          ENNReal.toReal_nonneg)
        (fun k hk ↦ ⟨(hlam.1.2 (k, j) hk).2, by simp [(hlam.1.2 (k, j) hk).1]⟩)
      exact ⟨i₀, j, hi₀, by simpa [pairKLReal_def, add_comm] using hkl⟩
  obtain ⟨i₀, j₀, hnl, hkl_ge⟩ := hpair_ge
  let M₀ : Fin N ≃. Fin K := PEquiv.single i₀ j₀
  have hM₀_not : M₀ ∉ θ.stableMatchings := fun hM₀ ↦ hnl ⟨M₀, hM₀, by simp [M₀]⟩
  have hm_ge : (δ * δ) / 2 ≤ matchKLReal θ lam M₀ := hkl_ge.trans (by
    rw [matchKLReal_def, show pairKLReal θ lam i₀ j₀ =
      match M₀ i₀ with | none => 0 | some j => pairKLReal θ lam i₀ j by simp [M₀]]
    exact Finset.single_le_sum
      (f := fun i ↦ match M₀ i with | none => 0 | some j => pairKLReal θ lam i j)
      (fun i _ ↦ by cases M₀ i <;> [exact le_rfl; exact pairKLReal_nonneg (hlam.2 i _)])
      (Finset.mem_univ i₀))
  rw [(hasSum_fintype _).tsum_eq]
  refine le_trans ?_ (Finset.single_le_sum (fun M _ ↦ mul_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ hC_pos.le) M)
    (matchKLReal_nonneg (matchKL_ne_top_of_forall hlam.2 M))) (Finset.mem_univ M₀))
  rw [Set.indicator_of_mem hM₀_not]
  calc (1 : ℝ) = C * ((δ * δ) / 2) := by dsimp [C]; field_simp [hδ_pos.ne']
    _ ≤ C * matchKLReal θ lam M₀ := mul_le_mul_of_nonneg_left hm_ge hC_pos.le

theorem feasibleLower_nonempty {N K : ℕ} (θ : BanditParams N K) :
    ∃ η : (Fin N ≃. Fin K) → ℝ, IsFeasibleLower θ η := by
  obtain ⟨η, hη⟩ := feasibleLowerEq5_nonempty θ
  exact ⟨η, hη.1, fun lam hlam ↦ hη.2 lam ⟨badParams_subset_badParamsEq5 θ hlam.1, hlam.2⟩⟩

private noncomputable def uMax (a b : unitInterval) : unitInterval :=
  if (a : ℝ) ≤ (b : ℝ) then b else a

private lemma uMax_coe_eq_max (a b : unitInterval) :
    (uMax a b : ℝ) = max (a : ℝ) (b : ℝ) := by
  dsimp [uMax]; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.mp h).le).symm

private lemma uMax_props {a b : unitInterval} (hfin : binaryKL a b ≠ ⊤) :
    ((uMax a b : ℝ) = 0 → (a : ℝ) = 0) ∧ ((uMax a b : ℝ) = 1 → (a : ℝ) = 1) ∧
    IsSupportedProb (a : ℝ) (uMax a b : ℝ) ∧
    binaryKLDiv (a : ℝ) (uMax a b : ℝ) ≤ binaryKLDiv (a : ℝ) (b : ℝ) := by
  have hs := (binaryKL_ne_top_iff_isSupportedProb a b).mp hfin
  dsimp [uMax]; split_ifs with h
  · refine ⟨fun hb0 ↦ le_antisymm (h.trans hb0.le) (unitInterval.nonneg a), fun hb1 ↦ ?_, hs,
      le_rfl⟩
    by_contra hlt; exact lt_irrefl 1 (hb1 ▸ hs.2 (lt_of_le_of_ne (unitInterval.le_one a) hlt))
  · refine ⟨id, id, isSupportedProb_self _, ?_⟩
    rw [binaryKLDiv_self, ← toReal_binaryKL_eq_binaryKLDiv hfin]; exact ENNReal.toReal_nonneg

private lemma exists_distinct_row {K : ℕ} (base θrow : Fin K → unitInterval)
    (locked : Finset (Fin K)) (hθ_inj : Function.Injective (fun j ↦ (θrow j : ℝ)))
    (hlocked : ∀ j ∈ locked, base j = θrow j)
    (h0 : ∀ j, (base j : ℝ) = 0 → (θrow j : ℝ) = 0)
    (h1 : ∀ j, (base j : ℝ) = 1 → (θrow j : ℝ) = 1) {ε δ_bd : ℝ} (hε : 0 < ε)
    (hδ_bd : 0 < δ_bd) :
    ∃ r : Fin K → unitInterval, Function.Injective (fun j ↦ (r j : ℝ)) ∧
      (∀ j ∈ locked, r j = θrow j) ∧ (∀ j, IsSupportedProb (θrow j : ℝ) (r j : ℝ)) ∧
      (∀ j₀ j, (θrow j₀ : ℝ) < (base j : ℝ) → (θrow j₀ : ℝ) < (r j : ℝ)) ∧
      (∀ j, binaryKLDiv (θrow j : ℝ) (r j : ℝ) ≤ binaryKLDiv (θrow j : ℝ) (base j : ℝ) + ε) ∧
      (∀ j, |(r j : ℝ) - (base j : ℝ)| ≤ δ_bd) := by
  classical
  let L : Finset (Fin K) :=
    Finset.univ.filter fun j ↦ j ∈ locked ∨ (base j : ℝ) = 0 ∨ (base j : ℝ) = 1
  have hL_eq : ∀ j ∈ L, base j = θrow j := fun j hj ↦ by
    rcases (Finset.mem_filter.mp hj).2 with h | h | h
    · exact hlocked j h
    · exact Subtype.ext (h.trans (h0 j h).symm)
    · exact Subtype.ext (h.trans (h1 j h).symm)
  let Inv (S : Finset (Fin K)) (r : Fin K → unitInterval) : Prop :=
    (∀ j ∈ L, r j = θrow j) ∧
    (∀ j₁ ∈ S ∪ L, ∀ j₂ ∈ S ∪ L, (r j₁ : ℝ) = (r j₂ : ℝ) → j₁ = j₂) ∧
    (∀ j ∈ S, j ∉ L → (r j : ℝ) ∈ Set.Ioo 0 1 ∧
      (∀ j₀ : Fin K, (θrow j₀ : ℝ) < (base j : ℝ) → (θrow j₀ : ℝ) < (r j : ℝ)) ∧
      binaryKLDiv (θrow j : ℝ) (r j : ℝ) ≤ binaryKLDiv (θrow j : ℝ) (base j : ℝ) + ε ∧
      |(r j : ℝ) - (base j : ℝ)| ≤ δ_bd)
  have hS : ∀ S : Finset (Fin K), ∃ r : Fin K → unitInterval, Inv S r := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨θrow, fun _ _ ↦ rfl, fun _ _ _ _ h ↦ hθ_inj h, fun _ h ↦ absurd h (by simp)⟩
    | @insert j S hjS ih =>
      obtain ⟨r, hrL, hr_inj, hr_S⟩ := ih
      by_cases hjL : j ∈ L
      · have hsub : insert j S ∪ L = S ∪ L := by
          ext a; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun h1 ↦ Or.inr (h1 ▸ hjL)) Or.inl) Or.inr,
            fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr⟩
        exact ⟨r, hrL, hsub ▸ hr_inj, fun k hk hkL ↦
          hr_S k ((Finset.mem_insert.mp hk).resolve_left fun h ↦ hkL (h ▸ hjL)) hkL⟩
      · have hmemL : ¬ (j ∈ locked ∨ (base j : ℝ) = 0 ∨ (base j : ℝ) = 1) := by
          simpa [L] using hjL
        have hb0 : 0 < (base j : ℝ) :=
          lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm fun h ↦ hmemL (Or.inr (Or.inl h)))
        have hb1 : (base j : ℝ) < 1 :=
          lt_of_le_of_ne (unitInterval.le_one _) fun h ↦ hmemL (Or.inr (Or.inr h))
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
          ((continuousOn_binaryKLDiv_right (θrow j : ℝ)).continuousAt (Ioo_mem_nhds hb0 hb1)) ε hε
        let G0 : Finset ℝ := (Finset.univ.image fun j₀ : Fin K ↦
          if (θrow j₀ : ℝ) < (base j : ℝ) then (base j : ℝ) - (θrow j₀ : ℝ) else 1) ∪ {1}
        let δ₂ : ℝ := G0.min' (by simp [G0])
        have hδ₂_pos : 0 < δ₂ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
          rcases Finset.mem_union.mp hx with hm | hs
          · obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hm; split_ifs with h <;> linarith
          · simp only [Finset.mem_singleton] at hs; linarith
        let δ := min δ_bd (min δ₁ (min δ₂ (min (base j : ℝ) (1 - (base j : ℝ)))))
        have hδ_pos : 0 < δ :=
          lt_min hδ_bd (lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hb0 (sub_pos.mpr hb1))))
        obtain ⟨x, hxIoo, hx_not⟩ := (Set.Ioo_infinite (by linarith : (base j : ℝ) - δ <
          (base j : ℝ) + δ)).exists_notMem_finset ((S ∪ L).image fun y ↦ (r y : ℝ))
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := by
          have : δ ≤ (base j : ℝ) := (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have : δ ≤ 1 - (base j : ℝ) := (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          exact ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
        let r' := Function.update r j ⟨x, hx01.1.le, hx01.2.le⟩
        have hrest {a} (ha : a ∈ insert j S ∪ L) (hne : a ≠ j) : a ∈ S ∪ L := by
          rcases Finset.mem_union.mp ha with h | h
          · exact Finset.mem_union_left _ ((Finset.mem_insert.mp h).resolve_left hne)
          · exact Finset.mem_union_right _ h
        refine ⟨r', fun k hk ↦ ?_, fun a ha b hb hab ↦ ?_, fun k hk hkL ↦ ?_⟩
        · dsimp [r']
          rw [Function.update_of_ne (show k ≠ j from fun h ↦ hjL (h ▸ hk))]; exact hrL k hk
        · by_cases haj : a = j <;> by_cases hbj : b = j
          · exact haj.trans hbj.symm
          · subst haj; dsimp [r'] at hab
            rw [Function.update_self, Function.update_of_ne hbj] at hab
            exact absurd (hab.symm : (r b : ℝ) = x) fun h ↦
              hx_not (Finset.mem_image.mpr ⟨b, hrest hb hbj, h⟩)
          · subst hbj; dsimp [r'] at hab
            rw [Function.update_self, Function.update_of_ne haj] at hab
            exact absurd (hab : (r a : ℝ) = x) fun h ↦
              hx_not (Finset.mem_image.mpr ⟨a, hrest ha haj, h⟩)
          · dsimp [r'] at hab; rw [Function.update_of_ne haj, Function.update_of_ne hbj] at hab
            exact hr_inj a (hrest ha haj) b (hrest hb hbj) hab
        · rcases Finset.mem_insert.mp hk with hkj | hkS
          · rw [hkj]; refine ⟨by simpa [r'] using hx01, fun j₀ hj₀ ↦ ?_, ?_, ?_⟩
            · have hle : δ₂ ≤ (base j : ℝ) - (θrow j₀ : ℝ) := by
                simpa [hj₀] using Finset.min'_le G0 _
                  (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
              have : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
              change (θrow j₀ : ℝ) < (r' j : ℝ); simp only [r', Function.update_self]
              linarith [hxIoo.1]
            · have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
              have hres := hδ₁ (x := x) (by
                rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩)
              rw [Real.dist_eq, abs_lt] at hres
              change binaryKLDiv (θrow j : ℝ) (r' j : ℝ) ≤ _
              simp only [r', Function.update_self]; linarith [hres.2]
            · have : δ ≤ δ_bd := min_le_left _ _
              change |(r' j : ℝ) - (base j : ℝ)| ≤ δ_bd
              simp only [r', Function.update_self]
              exact (abs_lt.mpr ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩).le.trans this
          · simpa [r', show k ≠ j from fun h ↦ hjS (h ▸ hkS)] using hr_S k hkS hkL
  obtain ⟨r, hrL, hr_inj, hr_S⟩ := hS Finset.univ
  refine ⟨r, fun j₁ j₂ h ↦ hr_inj j₁ (Finset.mem_union_left _ (Finset.mem_univ _))
    j₂ (Finset.mem_union_left _ (Finset.mem_univ _)) h, fun j hj ↦
    hrL j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hj⟩), fun j ↦ ?_,
    fun j₀ j hlt ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hjL : j ∈ L
    · rw [hrL j hjL]; exact isSupportedProb_self _
    · exact isSupportedProb_of_mem_Ioo _ (hr_S j (Finset.mem_univ _) hjL).1
  · by_cases hjL : j ∈ L
    · rw [hrL j hjL, ← hL_eq j hjL]; exact hlt
    · exact (hr_S j (Finset.mem_univ _) hjL).2.1 j₀ hlt
  · by_cases hjL : j ∈ L
    · rw [hrL j hjL, hL_eq j hjL, binaryKLDiv_self]; linarith
    · exact (hr_S j (Finset.mem_univ _) hjL).2.2.1
  · by_cases hjL : j ∈ L
    · rw [hrL j hjL, hL_eq j hjL, sub_self, abs_zero]; exact hδ_bd.le
    · exact (hr_S j (Finset.mem_univ _) hjL).2.2.2

private lemma uMax_lt_of_not_both {a₀ a p b : unitInterval} {b₀_val : ℝ}
    (hinj_a : (a : ℝ) ≠ (a₀ : ℝ)) (hinj_b : (b : ℝ) ≠ (a₀ : ℝ)) (hb_eq : b₀_val = (a₀ : ℝ))
    (hp : p = b) (hnot : ¬ ((a : ℝ) < (a₀ : ℝ) ∧ (p : ℝ) < b₀_val)) :
    (a₀ : ℝ) < (uMax a p : ℝ) := by
  rw [not_and_or] at hnot; dsimp [uMax]; rcases hnot with h1 | h2
  · have hlt : (a₀ : ℝ) < (a : ℝ) := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hinj_a)
    split_ifs with hcmp <;> [exact hlt.trans_le hcmp; exact hlt]
  · have hlt : (a₀ : ℝ) < (p : ℝ) :=
      lt_of_le_of_ne (not_lt.mp (hb_eq ▸ h2)) (Ne.symm (hp ▸ hinj_b))
    split_ifs with hcmp <;> [exact hlt; exact hlt.trans (not_le.mp hcmp)]

private lemma exists_badParamsAC_near_badParamsEq5AC {N K : ℕ} {θ lam : BanditParams N K}
    (hlam : lam ∈ badParamsEq5AC θ) {ε δ_bd : ℝ} (hε : 0 < ε) (hδ_bd : 0 < δ_bd) :
    ∃ lam' ∈ badParamsAC θ,
      (∀ (i : Fin N) (j : Fin K), pairKLReal θ lam' i j ≤ pairKLReal θ lam i j + ε) ∧
      (∀ (i : Fin N) (j : Fin K), |(lam'.μ i j : ℝ) - maxCoordsUser θ lam i j| ≤ δ_bd) ∧
      (∀ (j : Fin K) (i : Fin N), |(lam'.γ j i : ℝ) - maxCoordsArm θ lam j i| ≤ δ_bd) := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  choose μ' hμ_inj hμ_lock hμ_supp hμ_lt hμ_kl hμ_bd using fun i : Fin N ↦
    exists_distinct_row (fun j ↦ uMax (θ.μ i j) (lam.μ i j)) (θ.μ i)
      (Finset.univ.filter fun j ↦ (i, j) ∈ lockedPairs θ) (θ.noTies_means.user_inj i)
      (fun j hj ↦ by simp [uMax, (hlam.1.2 (i, j) (Finset.mem_filter.mp hj).2).1])
      (fun j ↦ (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).1).1)
      (fun j ↦ (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).1).2.1) hε2 hδ_bd
  choose γ' hγ_inj hγ_lock hγ_supp hγ_lt hγ_kl hγ_bd using fun j : Fin K ↦
    exists_distinct_row (fun i ↦ uMax (θ.γ j i) (lam.γ j i)) (θ.γ j)
      (Finset.univ.filter fun i ↦ (i, j) ∈ lockedPairs θ) (θ.noTies_means.arm_inj j)
      (fun i hi ↦ by simp [uMax, (hlam.1.2 (i, j) (Finset.mem_filter.mp hi).2).2])
      (fun i ↦ (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).2).1)
      (fun i ↦ (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).2).2.1) hε2 hδ_bd
  let lam' : BanditParams N K := ⟨μ', γ', (hasNoTies_iff).mpr ⟨hμ_inj, hγ_inj⟩⟩
  have hlock' (p : Fin N × Fin K) (hp : p ∈ lockedPairs θ) :
      lam'.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam'.γ p.2 p.1 = θ.γ p.2 p.1 :=
    ⟨hμ_lock p.1 p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
     hγ_lock p.2 p.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩
  have hdisj : Disjoint lam'.stableMatchings θ.stableMatchings := by
    rw [Set.disjoint_left]; intro M hM_lam hM_θ
    have hnot := hlam.1.1; rw [mem_iUnion_admissible_iff_nonempty_superStable_meet] at hnot
    have hM_not_ss : M ∉ superStableMatchings (meetUserRank θ.userRank lam.userRank)
        (meetArmRank θ.armRank lam.armRank) := fun hss ↦ hnot ⟨M, hss⟩
    rw [mem_superStableMatchings_iff, isSuperStableMatching_iff] at hM_not_ss
    push Not at hM_not_ss; obtain ⟨i, j, hwb⟩ := hM_not_ss
    rcases isWeakBlockingPair_iff.mp hwb with ⟨huw, haw⟩
    rw [userWeaklyPrefers_iff] at huw; rw [armWeaklyPrefers_iff] at haw
    refine isStableMatching_iff.mp (lam'.mem_stableMatchings_iff.mp hM_lam) i j
      (isBlockingPair_iff.mpr ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ ?_,
        armStrictlyPrefers_iff.mpr fun i₀ hi₀ ↦ ?_⟩)
    · rw [BanditParams.userRank_lt_iff, (hlock' (i, j₀) ⟨M, hM_θ, hj₀⟩).1]
      have hnot_adj :
          ¬ ((θ.μ i j : ℝ) < (θ.μ i j₀ : ℝ) ∧ (lam.μ i j : ℝ) < (lam.μ i j₀ : ℝ)) := by
        simpa [meetUserRank_adj] using fun hadj :
            (meetUserRank θ.userRank lam.userRank i).Adj j₀ j ↦
          huw.2 j₀ hj₀ ((userStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj))
      have hj_ne : j ≠ j₀ := fun h ↦ huw.1 (h ▸ hj₀)
      have hlock_eq := congrArg Subtype.val (hlam.1.2 (i, j₀) ⟨M, hM_θ, hj₀⟩).1
      exact hμ_lt i j₀ j (uMax_lt_of_not_both (fun h ↦ hj_ne (θ.noTies_means.user_inj i h))
        (fun h ↦ hj_ne (lam.noTies_means.user_inj i (h.trans hlock_eq.symm)))
        hlock_eq rfl hnot_adj)
    · rw [BanditParams.armRank_lt_iff]
      have hi₀_m : M i₀ = some j := M.eq_some_iff.mp hi₀
      rw [(hlock' (i₀, j) ⟨M, hM_θ, hi₀_m⟩).2]
      have hnot_adj :
          ¬ ((θ.γ j i : ℝ) < (θ.γ j i₀ : ℝ) ∧ (lam.γ j i : ℝ) < (lam.γ j i₀ : ℝ)) := by
        simpa [meetArmRank_adj] using fun hadj :
            (meetArmRank θ.armRank lam.armRank j).Adj i₀ i ↦
          haw.2 i₀ hi₀ ((armStrictPref_def _ _ _ _).mpr (Relation.TransGen.single hadj))
      have hi_ne : i ≠ i₀ := fun h ↦ haw.1 (h ▸ hi₀)
      have hlock_eq := congrArg Subtype.val (hlam.1.2 (i₀, j) ⟨M, hM_θ, hi₀_m⟩).2
      exact hγ_lt j i₀ i (uMax_lt_of_not_both (fun h ↦ hi_ne (θ.noTies_means.arm_inj j h))
        (fun h ↦ hi_ne (lam.noTies_means.arm_inj j (h.trans hlock_eq.symm)))
        hlock_eq rfl hnot_adj)
  refine ⟨lam', ⟨(mem_badParams_iff).mpr ⟨forall_stable_matchKL_eq_zero_iff_lockedPairs.mpr
    hlock', hdisj⟩, fun i j ↦ ?_⟩, fun i j ↦ ?_, fun i j ↦ ?_, fun j i ↦ ?_⟩
  · rw [pairKL_def, ENNReal.add_ne_top]
    exact ⟨(binaryKL_ne_top_iff_isSupportedProb _ _).mpr (hμ_supp i j),
      (binaryKL_ne_top_iff_isSupportedProb _ _).mpr (hγ_supp j i)⟩
  · rw [pairKLReal_def, pairKLReal_def]
    linarith [hμ_kl i j, (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).1).2.2.2,
      hγ_kl j i, (uMax_props (ENNReal.add_ne_top.mp (hlam.2 i j)).2).2.2.2]
  · rw [maxCoordsUser_def, ← uMax_coe_eq_max]; exact hμ_bd i j
  · rw [maxCoordsArm_def, ← uMax_coe_eq_max]; exact hγ_bd j i

/-- Domination of admissible-rank alternatives (Lemma 13.1, `\label{lemm:alternative_domination}`,
`proof_app_lower.tex:2–25`): `badParamsAC θ ⊆ badParamsEq5AC θ`, and every `lam ∈ badParamsEq5AC θ`
with interior `θ` is approximated in coordinates and matching KL divergence by an interior sequence
`ν n ∈ badParamsAC θ` whose limit `maxMatchKLReal θ lam M` is at most `matchKLReal θ lam M`. -/
theorem lemm_alternative_domination {N K : ℕ} {θ lam : BanditParams N K}
    (hθ : θ.isInterior) (hlam : lam ∈ badParamsEq5AC θ) :
    badParamsAC θ ⊆ badParamsEq5AC θ ∧
      ∃ ν : ℕ → BanditParams N K,
        (∀ n, ν n ∈ badParamsAC θ ∧ (ν n).isInterior) ∧
        (∀ i j, Filter.Tendsto (fun n ↦ ((ν n).μ i j : ℝ)) Filter.atTop
          (𝓝 (maxCoordsUser θ lam i j))) ∧
        (∀ j i, Filter.Tendsto (fun n ↦ ((ν n).γ j i : ℝ)) Filter.atTop
          (𝓝 (maxCoordsArm θ lam j i))) ∧
        (∀ M, Filter.Tendsto (fun n ↦ matchKLReal θ (ν n) M) Filter.atTop
          (𝓝 (maxMatchKLReal θ lam M))) ∧
        (∀ M, maxMatchKLReal θ lam M ≤ matchKLReal θ lam M) := by
  choose ν hν_bad _ hν_μ hν_γ using fun n : ℕ ↦
    exists_badParamsAC_near_badParamsEq5AC hlam (by positivity : (0 : ℝ) < 1)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have tendsto_of_bd {f : ℕ → ℝ} {a : ℝ} (hbd : ∀ n : ℕ, |f n - a| ≤ 1 / ((n : ℝ) + 1)) :
      Filter.Tendsto f Filter.atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hη
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact (hbd n).trans_lt (h1.trans_lt hN₀)
  have hTend_μ (i : Fin N) (j : Fin K) :
      Filter.Tendsto (fun n ↦ ((ν n).μ i j : ℝ)) Filter.atTop (𝓝 (maxCoordsUser θ lam i j)) :=
    tendsto_of_bd fun n ↦ hν_μ n i j
  have hTend_γ (j : Fin K) (i : Fin N) :
      Filter.Tendsto (fun n ↦ ((ν n).γ j i : ℝ)) Filter.atTop (𝓝 (maxCoordsArm θ lam j i)) :=
    tendsto_of_bd fun n ↦ hν_γ n j i
  have hlam_int : lam.isInterior := isInterior_of_forall_pairKL_ne_top hθ hlam.2
  refine ⟨badParamsAC_subset_badParamsEq5AC θ, ν,
    fun n ↦ ⟨hν_bad n, isInterior_of_forall_pairKL_ne_top hθ (hν_bad n).2⟩,
    hTend_μ, hTend_γ, fun M ↦ ?_, fun M ↦ ?_⟩
  · have hTend_pair (i : Fin N) (j : Fin K) :
        Filter.Tendsto (fun n ↦ pairKLReal θ (ν n) i j) Filter.atTop
          (𝓝 (binaryKLDiv (θ.μ i j : ℝ) (maxCoordsUser θ lam i j) +
            binaryKLDiv (θ.γ j i : ℝ) (maxCoordsArm θ lam j i))) := by
      have hIoo_μ : maxCoordsUser θ lam i j ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [maxCoordsUser_def]
        exact ⟨(hθ i j).1.1.trans_le (le_max_left _ _), max_lt (hθ i j).1.2 (hlam_int i j).1.2⟩
      have hIoo_γ : maxCoordsArm θ lam j i ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [maxCoordsArm_def]
        exact ⟨(hθ i j).2.1.trans_le (le_max_left _ _), max_lt (hθ i j).2.2 (hlam_int i j).2.2⟩
      simpa only [pairKLReal_def] using
        (tendsto_binaryKLDiv tendsto_const_nhds (hTend_μ i j) hIoo_μ).add
          (tendsto_binaryKLDiv tendsto_const_nhds (hTend_γ j i) hIoo_γ)
    have hTend_sum : ∀ (S : Finset (Fin N)) (f : Fin N → ℕ → ℝ) (g : Fin N → ℝ),
        (∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) →
        Filter.Tendsto (fun n ↦ ∑ i ∈ S, f i n) Filter.atTop (𝓝 (∑ i ∈ S, g i)) := by
      intro S f g hfg
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    simp_rw [matchKLReal_def]; rw [maxMatchKLReal_def]
    exact hTend_sum Finset.univ _ _ fun i _ ↦ by
      cases M i with
      | none => exact tendsto_const_nhds
      | some j => exact hTend_pair i j
  · rw [maxMatchKLReal_def, matchKLReal_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases M i with
    | none => exact le_rfl
    | some j =>
      dsimp only
      rw [maxCoordsUser_def, maxCoordsArm_def, ← uMax_coe_eq_max, ← uMax_coe_eq_max,
        pairKLReal_def]
      have hfin := ENNReal.add_ne_top.mp (pairKL_def θ lam i j ▸ hlam.2 i j)
      exact add_le_add (uMax_props hfin.1).2.2.2 (uMax_props hfin.2).2.2.2

theorem isFeasibleLower_iff_isFeasibleLowerEq5 {N K : ℕ} {θ : BanditParams N K}
    {η : (Fin N ≃. Fin K) → ℝ} : IsFeasibleLower θ η ↔ IsFeasibleLowerEq5 θ η := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [isFeasibleLower_iff_matchKL]; unfold IsFeasibleLowerEq5
  refine ⟨fun ⟨hη, h⟩ ↦ ⟨hη, fun lam hlam ↦ ?_⟩, fun ⟨hη, h⟩ ↦ ⟨hη, fun lam hlam ↦ ?_⟩⟩
  · rw [sum_pair_tsum_matching_eq _ (pairKLReal θ lam)]
    change 1 ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let Sη : ℝ := ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M
    have hSη : 0 ≤ Sη := Finset.sum_nonneg fun M _ ↦ Set.indicator_nonneg (fun M _ ↦ hη M) M
    let ε := δ / ((N : ℝ) * (Sη + 1) + 1)
    have hε_pos : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨lam', hlam', hpair, _, _⟩ :=
      exists_badParamsAC_near_badParamsEq5AC hlam hε_pos zero_lt_one
    have hm_le (M : Fin N ≃. Fin K) :
        matchKLReal θ lam' M ≤ matchKLReal θ lam M + (N : ℝ) * ε := by
      rw [matchKLReal_def, matchKLReal_def]
      calc ∑ i : Fin N, (match M i with | none => 0 | some j => pairKLReal θ lam' i j)
        _ ≤ ∑ i : Fin N, ((match M i with | none => 0 | some j => pairKLReal θ lam i j) + ε) :=
            Finset.sum_le_sum fun i _ ↦ by cases M i <;> [simp [hε_pos.le]; exact hpair i _]
        _ = matchKLReal θ lam M + (N : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl
    have h1 := h lam' hlam'; rw [(hasSum_fintype _).tsum_eq] at h1 ⊢
    calc (1 : ℝ)
        ≤ ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam' M := h1
      _ ≤ ∑ M : Fin N ≃. Fin K,
            (θ.stableMatchingsᶜ).indicator η M * (matchKLReal θ lam M + (N : ℝ) * ε) :=
          Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left (hm_le M)
            (Set.indicator_nonneg (fun M _ ↦ hη M) M)
      _ = (∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M) +
            Sη * ((N : ℝ) * ε) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Sη]
      _ ≤ (∑ M : Fin N ≃. Fin K,
            (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M) + δ := by
          refine add_le_add_right ?_ _
          rw [show Sη * ((N : ℝ) * ε) = δ * (Sη * (N : ℝ)) / ((N : ℝ) * (Sη + 1) + 1) by
            dsimp [ε]; ring, div_le_iff₀ (by positivity : 0 < (N : ℝ) * (Sη + 1) + 1)]
          nlinarith [mul_nonneg hSη (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have hl := h lam ⟨badParams_subset_badParamsEq5 θ hlam.1, hlam.2⟩
    rwa [sum_pair_tsum_matching_eq _ (pairKLReal θ lam)] at hl

theorem primalLowerVal_eq_primalLowerValEq5 {N K : ℕ} (θ : BanditParams N K) :
    primalLowerVal θ = primalLowerValEq5 θ := by
  unfold primalLowerVal primalLowerValEq5; congr 1; ext c
  exact exists_congr fun η ↦ and_congr_left fun _ ↦ isFeasibleLower_iff_isFeasibleLowerEq5

end DivergenceAndBadParams

section ExposedHelpers

theorem mem_badParamsAC_iff {N K : ℕ} {θ lam : BanditParams N K} :
    lam ∈ badParamsAC θ ↔ lam ∈ badParams θ ∧ ∀ (i : Fin N) (j : Fin K), pairKL θ lam i j ≠ ⊤ :=
  by rfl

theorem mem_badParamsEq5AC_iff {N K : ℕ} {θ lam : BanditParams N K} :
    lam ∈ badParamsEq5AC θ ↔
      lam ∈ badParamsEq5 θ ∧ ∀ (i : Fin N) (j : Fin K), pairKL θ lam i j ≠ ⊤ := by rfl

theorem isFeasibleLowerEq5_iff_matchKL {N K : ℕ} {θ : BanditParams N K}
    {η : (Fin N ≃. Fin K) → ℝ} :
    IsFeasibleLowerEq5 θ η ↔ (∀ M, 0 ≤ η M) ∧ ∀ lam ∈ badParamsEq5AC θ,
      1 ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M := by
  unfold IsFeasibleLowerEq5; refine and_congr_right fun _ ↦ forall₂_congr fun lam _ ↦ ?_
  rw [sum_pair_tsum_matching_eq _ (pairKLReal θ lam)]; rfl

theorem primalLowerVal_def {N K : ℕ} (θ : BanditParams N K) :
    primalLowerVal θ = sInf {c : ℝ | ∃ η : (Fin N ≃. Fin K) → ℝ,
      IsFeasibleLower θ η ∧ c = ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M} := by
  rfl

theorem primalLowerValEq5_def {N K : ℕ} (θ : BanditParams N K) :
    primalLowerValEq5 θ = sInf {c : ℝ | ∃ η : (Fin N ≃. Fin K) → ℝ,
      IsFeasibleLowerEq5 θ η ∧
        c = ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M} := by rfl

theorem primalLowerVal_le_of_isFeasibleLower {N K : ℕ} {θ : BanditParams N K}
    {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η) :
    primalLowerVal θ ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  rw [primalLowerVal_def]
  exact csInf_le ⟨0, fun c ⟨η', hη', hc⟩ ↦ hc ▸ by
    rw [(hasSum_fintype _).tsum_eq]
    exact Finset.sum_nonneg fun M _ ↦ Set.indicator_nonneg (fun M _ ↦ hη'.1 M) M⟩ ⟨η, hη, rfl⟩

theorem le_primalLowerVal_of_forall {N K : ℕ} {θ : BanditParams N K} {c : ℝ}
    (h : ∀ η : (Fin N ≃. Fin K) → ℝ, IsFeasibleLower θ η →
      c ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M) :
    c ≤ primalLowerVal θ := by
  rw [primalLowerVal_def]
  refine le_csInf (let ⟨η₀, hη₀⟩ := feasibleLower_nonempty θ; ⟨_, η₀, hη₀, rfl⟩) ?_
  rintro b ⟨η, hη, rfl⟩; exact h η hη

theorem le_primalLowerValEq5_of_forall {N K : ℕ} {θ : BanditParams N K} {c : ℝ}
    (h : ∀ η : (Fin N ≃. Fin K) → ℝ, IsFeasibleLowerEq5 θ η →
      c ≤ ∑' M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M) :
    c ≤ primalLowerValEq5 θ := by
  rw [primalLowerValEq5_def]
  refine le_csInf (let ⟨η₀, hη₀⟩ := feasibleLowerEq5_nonempty θ; ⟨_, η₀, hη₀, rfl⟩) ?_
  rintro b ⟨η, hη, rfl⟩; exact h η hη

end ExposedHelpers

end Papers.arxiv_2506_15926
