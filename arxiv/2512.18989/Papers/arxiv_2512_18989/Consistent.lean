module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Considering the Difference in
   Utility Functions of Team Players in Adversarial Team Games", arXiv:2512.18989v1,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Existence
public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Sum Games with Consistent Constraints (Theorems 4, 5, and 6)

Formalizes Section 6.1 of `arXiv:2512.18989v1` (`main.tex:826-950, 1387-1456`):

1. **Positive theory & sharp repairs (Theorems 4, 5, 6)**:
   - Under `IsZeroSum` and `HasConsistentConstraints` (Eq. (3)), every two-player zero-sum Nash
     equilibrium `(x_T, x_n)` of `G.toBimatrixGame` is a CoE (`isCoE_of_isTwoPlayerNash`) and in
     fact a **TMCoE** (`isTMCoE_of_isTwoPlayerNash` — the true direction of Theorem 5).
   - Every primal-dual optimal LP pair `(x_T, x_n)` yields a two-player NE, a **TMCoE**, and an
     optimal solution of Program (4) (`isTMCoE_of_primalDualLP`, `exists_lp_tmcoe`), every TMCoE
     is optimal for Program (4) (`isProgram5Optimal_of_isTMCoE`), and all TMCoEs share the unique
     two-player minimax value (`tmcoe_expectedTeamTotalUtility_eq`).
   - Sharp characterization of Theorem 5: `IsTwoPlayerNash x_T x_n ↔ IsTMCoE x_T x_n ∧
     IsMinimaxOptimal G.toBimatrixGame.A x_n (G.expectedTeamTotalUtility x_T x_n)`
     (`isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal`), with exact equivalence `IsCoE ↔
     IsTwoPlayerNash` for single-player teams (`isCoE_iff_isTwoPlayerNash_of_subsingleton_team`).
   - Repaired Theorem 6: two-player NE (saddle-point) TMCoEs are exchangeable
     (`isTwoPlayerNash_exchange`), and pairing any TMCoE's team strategy `x_T₁` with any
     saddle-point TMCoE's adversary strategy `x_n₂` yields a saddle-point TMCoE
     (`isTMCoE_exchange_with_twoPlayerNash`).
2. **Formal disproofs of literal Theorems 4, 5, and 6**:
   - `disproof_theorem4_program5_not_isCoE`: `2 × 2 × 2` zero-sum heterogeneous game satisfying
     Eq. (3) with an optimal solution of Program (4) that is not a CoE (and not a two-player NE).
   - `disproof_theorem5_tmcoe_not_twoPlayerNash`: `2 × 2 × 2` zero-sum heterogeneous game
     satisfying Eq. (3) with a TMCoE that is not a two-player NE.
   - `disproof_theorem6_tmcoe_not_exchangeable`: `3 × 3 × 2` zero-sum heterogeneous game
     satisfying Eq. (3) with two TMCoEs whose exchanged profile is not a CoE.
   - `consistentZeroSum_nonvacuous`: non-degenerate standing-hypothesis witness.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Finset Function Matrix

universe u v

/-! ### Core theory under `IsZeroSum` and `HasConsistentConstraints` -/

section CoreTheory

variable {T : Type u} {A : T → Type v} {B : Type v}
variable [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype B]

/-- Under consistent constraints Eq. (3), every two-player Nash equilibrium `(x_T, x_n)` of
`G.toBimatrixGame` is a CoE of `G` (`main.tex:900-904, 1419-1435`). -/
theorem isCoE_of_isTwoPlayerNash {G : AdversarialTeamGame T A B}
    (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} (hnash : G.IsTwoPlayerNash xT xn) :
    G.IsCoE xT xn := by
  rw [AdversarialTeamGame.isTwoPlayerNash_iff] at hnash
  obtain ⟨hbr1, hbr2⟩ := hnash
  have hxn : IsMixedStrategy xn := ((AdversarialTeamGame.isAdvBestResponse_iff_pure G).1 hbr2).1
  rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff]
  refine ⟨⟨hbr1.isMixedStrategy, fun i ai ai' ↦ ?_⟩, hbr2⟩
  obtain ⟨k, hk, heq⟩ := (AdversarialTeamGame.hasConsistentConstraints_iff G).1 hcons
    i ai ai' xT xn hbr1.isMixedStrategy hxn
  have htot_nonneg : 0 ≤ G.teamTotalDevGain i ai ai' xT xn := by
    rw [AdversarialTeamGame.teamTotalDevGain_eq]
    refine Finset.sum_nonneg fun aT _ ↦ ?_
    rcases eq_or_lt_of_le (hbr1.isMixedStrategy.nonneg aT) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hpure := (BimatrixGame.isBestResponse₁_iff.1 hbr1).2 aT hpos
      have hle := BimatrixGame.isPureBestResponse₁_iff.1 hpure (Function.update aT i ai')
      rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
        ← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec] at hle
      exact mul_nonneg hpos.le (sub_nonneg.2 hle)
  exact nonneg_of_mul_nonneg_right (heq ▸ htot_nonneg) hk

omit [∀ i, DecidableEq (A i)] in
/-- In any zero-sum adversarial team game, every pair `(x_T, x_n)` where `x_T` is mixed and `x_n`
is an adversary best response earns team total utility at most any minimax-feasible bound `v`. -/
theorem expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible
    {G : AdversarialTeamGame T A B} (hzero : G.IsZeroSum)
    {xT : (∀ i, A i) → ℝ} {xn y : B → ℝ} {v : ℝ}
    (hxT : IsMixedStrategy xT) (hbr : G.IsAdvBestResponse xT xn)
    (hy : BimatrixGame.IsMinimaxFeasible G.toBimatrixGame.A y v) :
    G.expectedTeamTotalUtility xT xn ≤ v := by
  have hpure := ((AdversarialTeamGame.isAdvBestResponse_iff_pure G).1 hbr).2
  have hadv : G.expectedAdvUtility xT y ≤ G.expectedAdvUtility xT xn := by
    rw [AdversarialTeamGame.expectedAdvUtility_eq_sum_pure]
    exact hy.isMixedStrategy.dotProduct_le_of_forall_le hpure
  rw [hzero.expectedAdvUtility_eq_neg, hzero.expectedAdvUtility_eq_neg] at hadv
  have hle1 : G.expectedTeamTotalUtility xT xn ≤ G.expectedTeamTotalUtility xT y := by linarith
  have hle2 : G.expectedTeamTotalUtility xT y ≤ v := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁]
    have hzs : G.toBimatrixGame.IsZeroSum :=
      (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
    rw [hzs.eq_zeroSum]
    exact hy.payoff₁_le hxT
  exact hle1.trans hle2

/-- **True direction of Theorem 5 (`main.tex:900-904`)**: in a
zero-sum adversarial team game with consistent constraints Eq. (3), every two-player Nash
equilibrium `(x_T, x_n)` of `G.toBimatrixGame` is a **TMCoE**. -/
theorem isTMCoE_of_isTwoPlayerNash {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} (hnash : G.IsTwoPlayerNash xT xn) :
    G.IsTMCoE xT xn := by
  rw [AdversarialTeamGame.isTMCoE_iff]
  refine ⟨isCoE_of_isTwoPlayerNash hcons hnash, fun xT' xn' hcoe' ↦ ?_⟩
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hy_opt := (hzs.isNash_iff_payoff₁.1 ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1
    hnash)).2
  conv_rhs => rw [AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁]
  exact expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
    hcoe'.isMixedStrategy_team hcoe'.isAdvBestResponse hy_opt.isMinimaxFeasible

omit [∀ i, DecidableEq (A i)] in
/-- Every two-player Nash equilibrium of a zero-sum adversarial team game is also optimal for
Program (4). -/
theorem isProgram5Optimal_of_isTwoPlayerNash {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) {xT : (∀ i, A i) → ℝ} {xn : B → ℝ}
    (hnash : G.IsTwoPlayerNash xT xn) :
    G.IsProgram5Optimal xT xn := by
  rw [AdversarialTeamGame.isProgram5Optimal_iff]
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hy_opt := (hzs.isNash_iff_payoff₁.1 ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1
    hnash)).2
  rw [AdversarialTeamGame.isTwoPlayerNash_iff] at hnash
  refine ⟨(hzero.isProgram5Feasible_iff_advBestResponse).2 ⟨hnash.1.isMixedStrategy, hnash.2⟩,
    fun xT' xn' hfeas' ↦ ?_⟩
  obtain ⟨hxT', hbr'⟩ := (hzero.isProgram5Feasible_iff_advBestResponse).1 hfeas'
  conv_rhs => rw [AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁]
  exact expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
    hxT' hbr' hy_opt.isMinimaxFeasible

/-- **Repaired Theorem 4 (`main.tex:861-865`)**: any
primal-dual optimal pair `(x_T, v₁)`, `(x_n, v₂)` of the two-player zero-sum linear programs
forms a two-player NE, a **TMCoE**, and an optimal solution of Program (4), with `v₁ = v₂ =
u_T(x_T, x_n)`. -/
theorem isTMCoE_of_primalDualLP {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} {v₁ v₂ : ℝ}
    (hx : BimatrixGame.IsMaximinOptimal G.toBimatrixGame.A xT v₁)
    (hy : BimatrixGame.IsMinimaxOptimal G.toBimatrixGame.A xn v₂) :
    G.IsTwoPlayerNash xT xn ∧ G.IsTMCoE xT xn ∧ G.IsProgram5Optimal xT xn ∧
      G.expectedTeamTotalUtility xT xn = v₁ ∧ v₁ = v₂ := by
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hv : v₁ = v₂ := BimatrixGame.eq_of_isMaximinOptimal_of_isMinimaxOptimal hx hy
  have hnash : G.IsTwoPlayerNash xT xn := by
    rw [AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix, hzs.eq_zeroSum]
    exact BimatrixGame.isNash_zeroSum_of_lpOptimal hx hy
  have hval : G.expectedTeamTotalUtility xT xn = v₁ := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁, hzs.eq_zeroSum]
    exact BimatrixGame.payoff₁_zeroSum_eq_of_lpOptimal hx hy
  exact ⟨hnash, isTMCoE_of_isTwoPlayerNash hzero hcons hnash,
    isProgram5Optimal_of_isTwoPlayerNash hzero hnash, hval, hv⟩

/-- **Existence of LP-computable TMCoE**: every finite nonempty zero-sum adversarial team game with
consistent constraints admits a primal-dual optimal LP pair forming a TMCoE. -/
theorem exists_lp_tmcoe [Nonempty (∀ i, A i)] [Nonempty B]
    {G : AdversarialTeamGame T A B} (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints) :
    ∃ (xT : (∀ i, A i) → ℝ) (xn : B → ℝ) (v : ℝ),
      BimatrixGame.IsMaximinOptimal G.toBimatrixGame.A xT v ∧
      BimatrixGame.IsMinimaxOptimal G.toBimatrixGame.A xn v ∧
      G.IsTwoPlayerNash xT xn ∧ G.IsTMCoE xT xn ∧ G.expectedTeamTotalUtility xT xn = v := by
  obtain ⟨xT, xn, v, hx, hy⟩ :=
    BimatrixGame.exists_isMaximinOptimal_and_isMinimaxOptimal G.toBimatrixGame.A
  obtain ⟨hnash, htm, -, hval, -⟩ := isTMCoE_of_primalDualLP hzero hcons hx hy
  exact ⟨xT, xn, v, hx, hy, hnash, htm, hval⟩

/-- **Value uniqueness & Program (4) optimality**: in a zero-sum adversarial team game with
consistent constraints, every TMCoE is optimal for Program (4) and achieves the exact two-player
minimax value. -/
theorem isProgram5Optimal_of_isTMCoE {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} (htm : G.IsTMCoE xT xn) :
    G.IsProgram5Optimal xT xn := by
  obtain ⟨hcoe, hmax⟩ := (AdversarialTeamGame.isTMCoE_iff G).1 htm
  have : Nonempty (∀ i, A i) := ⟨hcoe.isMixedStrategy_team.exists_pos.choose⟩
  have : Nonempty B := ⟨hcoe.isMixedStrategy_adv.exists_pos.choose⟩
  obtain ⟨xT0, xn0, v0, -, hy0, -, htm0, hval0⟩ := exists_lp_tmcoe hzero hcons
  have hcoe0 := ((AdversarialTeamGame.isTMCoE_iff G).1 htm0).1
  have hge : v0 ≤ G.expectedTeamTotalUtility xT xn := hval0 ▸ hmax xT0 xn0 hcoe0
  rw [AdversarialTeamGame.isProgram5Optimal_iff]
  refine ⟨(hzero.isProgram5Feasible_iff_advBestResponse).2
      ⟨hcoe.isMixedStrategy_team, hcoe.isAdvBestResponse⟩, fun xT' xn' hfeas' ↦ ?_⟩
  obtain ⟨hxT', hbr'⟩ := (hzero.isProgram5Feasible_iff_advBestResponse).1 hfeas'
  exact (expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
    hxT' hbr' hy0.isMinimaxFeasible).trans hge

omit [∀ i, DecidableEq (A i)] in
/-- Every Program (4)-optimal pair `(x_T, x_n)` in a zero-sum game has a maximin-optimal team
strategy `x_T` for `G.toBimatrixGame.A`. -/
theorem isMaximinOptimal_of_isProgram5Optimal {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) {xT : (∀ i, A i) → ℝ} {xn : B → ℝ}
    (hopt : G.IsProgram5Optimal xT xn) :
    BimatrixGame.IsMaximinOptimal G.toBimatrixGame.A xT (G.expectedTeamTotalUtility xT xn) := by
  obtain ⟨hfeas, hmax⟩ := (AdversarialTeamGame.isProgram5Optimal_iff G).1 hopt
  obtain ⟨hxT, hxn, hmin⟩ := (AdversarialTeamGame.isProgram5Feasible_iff G).1 hfeas
  have : Nonempty (∀ i, A i) := ⟨hxT.exists_pos.choose⟩
  have : Nonempty B := ⟨hxn.exists_pos.choose⟩
  obtain ⟨xT0, xn0, v0, hx0, hy0⟩ :=
    BimatrixGame.exists_isMaximinOptimal_and_isMinimaxOptimal G.toBimatrixGame.A
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hnash0 : G.IsTwoPlayerNash xT0 xn0 := by
    rw [AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix, hzs.eq_zeroSum]
    exact BimatrixGame.isNash_zeroSum_of_lpOptimal hx0 hy0
  have hval0 : G.expectedTeamTotalUtility xT0 xn0 = v0 := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁, hzs.eq_zeroSum]
    exact BimatrixGame.payoff₁_zeroSum_eq_of_lpOptimal hx0 hy0
  obtain ⟨hfeas0, hmax0⟩ :=
    (AdversarialTeamGame.isProgram5Optimal_iff G).1 (isProgram5Optimal_of_isTwoPlayerNash hzero
      hnash0)
  have hveq : G.expectedTeamTotalUtility xT xn = v0 :=
    le_antisymm (hval0 ▸ hmax0 xT xn hfeas) (hval0 ▸ hmax xT0 xn0 hfeas0)
  refine ⟨⟨hxT, fun b ↦ ?_⟩, fun xT' v' hfeas' ↦ ?_⟩
  · rw [← AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq_vecMul]
    exact hmin b
  · rw [hveq]
    exact hx0.2 xT' v' hfeas'

/-- Every TMCoE in a zero-sum game with consistent constraints has a maximin-optimal team
strategy `x_T` for `G.toBimatrixGame.A`. -/
theorem isMaximinOptimal_of_isTMCoE {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} (htm : G.IsTMCoE xT xn) :
    BimatrixGame.IsMaximinOptimal G.toBimatrixGame.A xT (G.expectedTeamTotalUtility xT xn) :=
  isMaximinOptimal_of_isProgram5Optimal hzero (isProgram5Optimal_of_isTMCoE hzero hcons htm)

/-- All TMCoEs of a zero-sum adversarial team game with consistent constraints yield the same
team total utility (equal to the two-player minimax value). -/
theorem tmcoe_expectedTeamTotalUtility_eq {G : AdversarialTeamGame T A B}
    {xT₁ xT₂ : (∀ i, A i) → ℝ} {xn₁ xn₂ : B → ℝ}
    (h1 : G.IsTMCoE xT₁ xn₁) (h2 : G.IsTMCoE xT₂ xn₂) :
    G.expectedTeamTotalUtility xT₁ xn₁ = G.expectedTeamTotalUtility xT₂ xn₂ := by
  obtain ⟨hc1, hm1⟩ := (AdversarialTeamGame.isTMCoE_iff G).1 h1
  obtain ⟨hc2, hm2⟩ := (AdversarialTeamGame.isTMCoE_iff G).1 h2
  exact le_antisymm (hm2 xT₁ xn₁ hc1) (hm1 xT₂ xn₂ hc2)

/-- **Sharp characterization of Theorem 5**: in a zero-sum adversarial team game with consistent
constraints, `(x_T, x_n)` is a two-player Nash equilibrium if and only if it is a TMCoE and `x_n`
is minimax-optimal for the team-total payoff matrix `G.toBimatrixGame.A`. -/
theorem isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} :
    G.IsTwoPlayerNash xT xn ↔
      G.IsTMCoE xT xn ∧
        BimatrixGame.IsMinimaxOptimal G.toBimatrixGame.A xn
          (G.expectedTeamTotalUtility xT xn) := by
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  constructor
  · intro hnash
    have hy := (hzs.isNash_iff_payoff₁.1
      ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1 hnash)).2
    rw [← AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁] at hy
    exact ⟨isTMCoE_of_isTwoPlayerNash hzero hcons hnash, hy⟩
  · rintro ⟨htm, hy⟩
    have hx := isMaximinOptimal_of_isTMCoE hzero hcons htm
    rw [AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix, hzs.eq_zeroSum]
    exact BimatrixGame.isNash_zeroSum_of_lpOptimal hx hy

/-- For a single-player team (`[Subsingleton T] [Nonempty T]`), unilateral team deviations coincide
with joint deviations, so `IsCoE` and `IsTwoPlayerNash` coincide identically (and under `IsZeroSum`,
so do `IsTMCoE` and `IsTwoPlayerNash`). -/
theorem isCoE_iff_isTwoPlayerNash_of_subsingleton_team [Subsingleton T] [Nonempty T]
    (G : AdversarialTeamGame T A B) {xT : (∀ i, A i) → ℝ} {xn : B → ℝ} :
    G.IsCoE xT xn ↔ G.IsTwoPlayerNash xT xn := by
  obtain ⟨t⟩ := ‹Nonempty T›
  let _ : Unique T := uniqueOfSubsingleton t
  have htot : ∀ aT b, G.teamTotalUtility aT b = G.teamUtility t aT b := fun aT b ↦ by
    rw [AdversarialTeamGame.teamTotalUtility_apply, Fintype.sum_unique]
    exact congrArg (fun i ↦ G.teamUtility i aT b) (Subsingleton.elim _ _)
  have hexp : ∀ aT, G.expectedTeamTotalUtilityMixedAdv aT xn =
      G.expectedTeamUtilityMixedAdv t aT xn := fun aT ↦ by
    rw [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [htot]
  have hgain : ∀ (aT aT' : ∀ j, A j),
      G.teamDevGain t (aT t) (aT' t) xT xn =
        xT aT * ((G.toBimatrixGame.A *ᵥ xn) aT - (G.toBimatrixGame.A *ᵥ xn) aT') := fun aT aT' ↦ by
    rw [AdversarialTeamGame.teamDevGain_eq, Finset.sum_filter]
    have hfilt : ∀ a : ∀ j, A j, (a t = aT t) ↔ a = aT := fun a ↦
      ⟨fun h ↦ funext fun j ↦ by
        obtain rfl : j = t := Subsingleton.elim j t
        exact h, fun h ↦ by rw [h]⟩
    have hupd : Function.update aT t (aT' t) = aT' := by
      funext j
      obtain rfl : j = t := Subsingleton.elim j t
      simp [Function.update]
    calc ∑ a : ∀ j, A j, (if a t = aT t then
            xT a * (G.expectedTeamUtilityMixedAdv t a xn -
              G.expectedTeamUtilityMixedAdv t (Function.update a t (aT' t)) xn) else 0)
        = ∑ a : ∀ j, A j, (if a = aT then
            xT a * (G.expectedTeamUtilityMixedAdv t a xn -
              G.expectedTeamUtilityMixedAdv t (Function.update a t (aT' t)) xn) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : a = aT
          · rw [ite_eq_left ((hfilt a).2 h), ite_eq_left h]
          · rw [ite_eq_right (fun hc ↦ h ((hfilt a).1 hc)), ite_eq_right h]
      _ = xT aT * (G.expectedTeamUtilityMixedAdv t aT xn -
            G.expectedTeamUtilityMixedAdv t aT' xn) := by
          rw [Finset.sum_ite_eq' Finset.univ aT]
          simp [hupd]
      _ = xT aT * ((G.toBimatrixGame.A *ᵥ xn) aT - (G.toBimatrixGame.A *ᵥ xn) aT') := by
          rw [← hexp aT, ← hexp aT',
            AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
            AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec]
  rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
    AdversarialTeamGame.isTwoPlayerNash_iff, BimatrixGame.isBestResponse₁_iff]
  refine and_congr_left fun _ ↦ and_congr_right fun hxT ↦ ?_
  constructor
  · intro hce aT haT
    rw [BimatrixGame.isPureBestResponse₁_iff]
    intro aT'
    have h := hce t (aT t) (aT' t)
    rw [hgain aT aT'] at h
    have hsub := nonneg_of_mul_nonneg_right h haT
    linarith
  · intro hbr i ai ai'
    have hit : i = t := Subsingleton.elim i t
    subst hit
    let aT : ∀ j, A j := fun j ↦ (Subsingleton.elim i j) ▸ ai
    let aT' : ∀ j, A j := fun j ↦ (Subsingleton.elim i j) ▸ ai'
    have ha : aT i = ai := by simp [aT]
    have ha' : aT' i = ai' := by simp [aT']
    rw [← ha, ← ha', hgain aT aT']
    rcases eq_or_lt_of_le (hxT.nonneg aT) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hp := BimatrixGame.isPureBestResponse₁_iff.1 (hbr aT hpos) aT'
      exact mul_nonneg hpos.le (sub_nonneg.2 hp)

/-- **Repaired Theorem 6 (exchangeability of saddle-point TMCoEs)**: in a zero-sum adversarial
team game with consistent constraints, two-player NE (saddle-point) TMCoEs are exchangeable. -/
theorem isTwoPlayerNash_exchange {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT₁ xT₂ : (∀ i, A i) → ℝ} {xn₁ xn₂ : B → ℝ}
    (h1 : G.IsTwoPlayerNash xT₁ xn₁) (h2 : G.IsTwoPlayerNash xT₂ xn₂) :
    G.IsTwoPlayerNash xT₁ xn₂ ∧ G.IsTMCoE xT₁ xn₂ := by
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hex : G.IsTwoPlayerNash xT₁ xn₂ :=
    (AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).2
      (hzs.isNash_exchange ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1 h1)
        ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1 h2))
  exact ⟨hex, isTMCoE_of_isTwoPlayerNash hzero hcons hex⟩

/-- **Stronger exchangeability repair for Theorem 6**: pairing the team strategy `x_T₁` of *any*
TMCoE (even non-saddle-point) with the adversary strategy `x_n₂` of any two-player NE TMCoE yields
a two-player NE and TMCoE. -/
theorem isTMCoE_exchange_with_twoPlayerNash {G : AdversarialTeamGame T A B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    {xT₁ xT₂ : (∀ i, A i) → ℝ} {xn₁ xn₂ : B → ℝ}
    (h1 : G.IsTMCoE xT₁ xn₁) (h2 : G.IsTwoPlayerNash xT₂ xn₂) :
    G.IsTwoPlayerNash xT₁ xn₂ ∧ G.IsTMCoE xT₁ xn₂ := by
  have hzs : G.toBimatrixGame.IsZeroSum :=
    (AdversarialTeamGame.isZeroSum_toBimatrixGame_iff G).2 hzero
  have hx1 := isMaximinOptimal_of_isTMCoE hzero hcons h1
  have hy2 := (hzs.isNash_iff_payoff₁.1
    ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix G).1 h2)).2
  have hex : G.IsTwoPlayerNash xT₁ xn₂ := by
    rw [AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix, hzs.eq_zeroSum]
    exact BimatrixGame.isNash_zeroSum_of_lpOptimal hx1 hy2
  exact ⟨hex, isTMCoE_of_isTwoPlayerNash hzero hcons hex⟩

end CoreTheory

/-! ### Formal disproofs of literal Theorems 4, 5, and 6 (Case 1 / Case 2) -/

section Counterexamples

/-- Helper constructor for a genuinely heterogeneous two-player team zero-sum game with positive
ratios `u₁ = (1/3) u_T`, `u₂ = (2/3) u_T`, `u₃ = -u_T` satisfying Eq. (3) (`main.tex:842`). -/
noncomputable def scaledTeamGame {α : Type} (uT : (Fin 2 → α) → Fin 2 → ℝ) :
    AdversarialTeamGame (Fin 2) (fun _ ↦ α) (Fin 2) where
  teamUtility i aT b := (if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)) * uT aT b
  advUtility aT b := -uT aT b

private theorem scaledTeamGame_teamTotalUtility {α : Type} (uT : (Fin 2 → α) → Fin 2 → ℝ)
    (aT : Fin 2 → α) (b : Fin 2) :
    (scaledTeamGame uT).teamTotalUtility aT b = uT aT b := by
  rw [AdversarialTeamGame.teamTotalUtility_apply, Fin.sum_univ_two]
  simp [scaledTeamGame]
  ring

/-- Every `scaledTeamGame` is zero-sum. -/
theorem scaledTeamGame_isZeroSum {α : Type} (uT : (Fin 2 → α) → Fin 2 → ℝ) :
    (scaledTeamGame uT).IsZeroSum := by
  rw [AdversarialTeamGame.isZeroSum_iff]
  intro aT b
  rw [scaledTeamGame_teamTotalUtility]
  rfl

/-- Every `scaledTeamGame` satisfies consistent constraints Eq. (3) with positive ratios `1/3` and
`2/3`. -/
theorem scaledTeamGame_hasConsistentConstraints {α : Type} [Fintype α] [DecidableEq α]
    (uT : (Fin 2 → α) → Fin 2 → ℝ) :
    (scaledTeamGame uT).HasConsistentConstraints := by
  refine AdversarialTeamGame.hasConsistentConstraints_of_pos_ratio fun i ↦ ?_
  fin_cases i
  · exact ⟨1 / 3, by norm_num, fun aT b ↦ by
      rw [scaledTeamGame_teamTotalUtility]; simp [scaledTeamGame]⟩
  · exact ⟨2 / 3, by norm_num, fun aT b ↦ by
      rw [scaledTeamGame_teamTotalUtility]; simp [scaledTeamGame]⟩

/-- Whenever `uT` is nonzero somewhere, `scaledTeamGame uT` has genuinely heterogeneous team
utilities (`teamUtility 0 ≠ teamUtility 1`). -/
theorem scaledTeamGame_heterogeneous {α : Type} {uT : (Fin 2 → α) → Fin 2 → ℝ}
    {aT : Fin 2 → α} {b : Fin 2} (hne : uT aT b ≠ 0) :
    (scaledTeamGame uT).teamUtility 0 ≠ (scaledTeamGame uT).teamUtility 1 := by
  intro h
  have hval := congrFun (congrFun h aT) b
  simp only [scaledTeamGame, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hval
  have : uT aT b = 0 := by linarith
  exact hne this

/-- Pure point-mass mixed strategy `δ_a` on a finite type `α`. -/
def pureDist {α : Type*} [DecidableEq α] (a : α) : α → ℝ := Pi.single a 1

/-- Construct a two-player team pure action profile `(a, b) : Fin 2 → α`. -/
def mkPair {α : Type} (a b : α) : Fin 2 → α := fun i ↦ if i = 0 then a else b

private theorem isMixedStrategy_pureDist {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    IsMixedStrategy (pureDist a) :=
  isMixedStrategy_single a

private theorem teamDevGain_pureDist {α : Type} [Fintype α] [DecidableEq α]
    (G : AdversarialTeamGame (Fin 2) (fun _ ↦ α) (Fin 2))
    (i : Fin 2) (ai ai' : α) (aT₀ : Fin 2 → α) (b₀ : Fin 2) :
    G.teamDevGain i ai ai' (pureDist aT₀) (pureDist b₀) =
      if aT₀ i = ai then
        G.teamUtility i aT₀ b₀ - G.teamUtility i (Function.update aT₀ i ai') b₀
      else 0 := by
  rw [AdversarialTeamGame.teamDevGain_eq, Finset.sum_filter]
  have hmix : ∀ aT, G.expectedTeamUtilityMixedAdv i aT (pureDist b₀) = G.teamUtility i aT b₀ :=
    fun aT ↦ by
      rw [AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq]
      simp [pureDist, Pi.single_apply]
  simp_rw [hmix]
  have hsingle : ∀ aT : Fin 2 → α,
      (if aT i = ai then pureDist aT₀ aT *
          (G.teamUtility i aT b₀ - G.teamUtility i (Function.update aT i ai') b₀) else 0) =
      if aT = aT₀ then
        (if aT₀ i = ai then
          G.teamUtility i aT₀ b₀ - G.teamUtility i (Function.update aT₀ i ai') b₀ else 0)
      else 0 := fun aT ↦ by
    by_cases h : aT = aT₀
    · subst h; simp [pureDist]
    · simp [pureDist, h]
  simp_rw [hsingle]
  rw [Finset.sum_ite_eq' Finset.univ aT₀]
  simp

private theorem expectedTeamTotalUtility_pureDist {α : Type} [Fintype α] [DecidableEq α]
    (G : AdversarialTeamGame (Fin 2) (fun _ ↦ α) (Fin 2)) (aT₀ : Fin 2 → α) (b₀ : Fin 2) :
    G.expectedTeamTotalUtility (pureDist aT₀) (pureDist b₀) = G.teamTotalUtility aT₀ b₀ := by
  rw [AdversarialTeamGame.expectedTeamTotalUtility_eq]
  simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq, pureDist, Pi.single_apply]

private theorem expectedAdvUtility_pureDist {α : Type} [Fintype α] [DecidableEq α]
    (G : AdversarialTeamGame (Fin 2) (fun _ ↦ α) (Fin 2)) (aT₀ : Fin 2 → α) (b₀ : Fin 2) :
    G.expectedAdvUtility (pureDist aT₀) (pureDist b₀) = G.advUtility aT₀ b₀ := by
  rw [AdversarialTeamGame.expectedAdvUtility_eq]
  simp [pureDist, Pi.single_apply]

private theorem expectedAdvUtilityPure_pureDist {α : Type} [Fintype α] [DecidableEq α]
    (G : AdversarialTeamGame (Fin 2) (fun _ ↦ α) (Fin 2)) (aT₀ : Fin 2 → α) (b : Fin 2) :
    G.expectedAdvUtilityPure (pureDist aT₀) b = G.advUtility aT₀ b := by
  rw [AdversarialTeamGame.expectedAdvUtilityPure_eq]
  simp [pureDist, Pi.single_apply]

private theorem update_mkPair_zero {α : Type} (a b a' : α) :
    Function.update (mkPair a b) 0 a' = mkPair a' b := by
  funext i; fin_cases i <;> simp [Function.update, mkPair]

private theorem update_mkPair_one {α : Type} (a b b' : α) :
    Function.update (mkPair a b) 1 b' = mkPair a b' := by
  funext i; fin_cases i <;> simp [Function.update, mkPair]

private theorem isMinimaxFeasible_scaledTeamGame_pureZero {α : Type}
    {uT : (Fin 2 → α) → Fin 2 → ℝ} {v : ℝ} (h : ∀ aT, uT aT 0 ≤ v) :
    BimatrixGame.IsMinimaxFeasible (scaledTeamGame uT).toBimatrixGame.A (pureDist 0) v := by
  refine ⟨isMixedStrategy_pureDist 0, fun aT ↦ ?_⟩
  rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
    AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq]
  simp only [pureDist, Pi.single_apply, Fin.sum_univ_two, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, one_mul, zero_mul, add_zero, scaledTeamGame_teamTotalUtility]
  exact h aT

/-- **Counterexample game to literal Theorem 4 (`main.tex:861-865`)**: `2 × 2 × 2` zero-sum game
with heterogeneous utilities `u₁ = (1/3) u_T`, `u₂ = (2/3) u_T`, `u₃ = -u_T` satisfying consistent
constraints Eq. (3), where `u_T((0,0), 0) = 1`, `u_T((0,0), 1) = 1`, `u_T((1,0), 1) = 2`, and `0`
elsewhere. -/
noncomputable def prog5CounterexampleGame :
    AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) :=
  scaledTeamGame fun aT b ↦
    if aT 0 = 0 ∧ aT 1 = 0 then 1
    else if aT 0 = 1 ∧ aT 1 = 0 ∧ b = 1 then 2
    else 0

/-- **Formal disproof of literal Theorem 4 (`main.tex:861-865`)**: `prog5CounterexampleGame` is
zero-sum, heterogeneous, and satisfies consistent constraints Eq. (3), yet `(δ_{(0,0)}, δ_1)` is an
optimal solution of Program (4) that is neither a CoE nor a two-player Nash equilibrium. -/
theorem disproof_theorem4_program5_not_isCoE :
    prog5CounterexampleGame.IsZeroSum ∧
    prog5CounterexampleGame.HasConsistentConstraints ∧
    prog5CounterexampleGame.teamUtility 0 ≠ prog5CounterexampleGame.teamUtility 1 ∧
    prog5CounterexampleGame.IsProgram5Optimal (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) ∧
    ¬prog5CounterexampleGame.IsCoE (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) ∧
    ¬prog5CounterexampleGame.IsTwoPlayerNash (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
  have hzero : prog5CounterexampleGame.IsZeroSum := scaledTeamGame_isZeroSum _
  have hcons : prog5CounterexampleGame.HasConsistentConstraints :=
    scaledTeamGame_hasConsistentConstraints _
  have hhet : prog5CounterexampleGame.teamUtility 0 ≠ prog5CounterexampleGame.teamUtility 1 :=
    scaledTeamGame_heterogeneous (aT := mkPair 0 0) (b := 0) (by simp [mkPair])
  have hminimax : BimatrixGame.IsMinimaxFeasible prog5CounterexampleGame.toBimatrixGame.A
      (pureDist 0) 1 :=
    isMinimaxFeasible_scaledTeamGame_pureZero fun aT ↦ by
      split_ifs with h1 h2
      · norm_num
      · exact absurd h2.2.2 (by decide)
      · norm_num
  have hbr : prog5CounterexampleGame.IsAdvBestResponse
      (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    rw [AdversarialTeamGame.isAdvBestResponse_iff_pure]
    refine ⟨isMixedStrategy_pureDist 1, fun b ↦ ?_⟩
    rw [expectedAdvUtilityPure_pureDist, expectedAdvUtility_pureDist]
    fin_cases b <;> simp [prog5CounterexampleGame, scaledTeamGame, mkPair]
  have hopt : prog5CounterexampleGame.IsProgram5Optimal
      (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    rw [AdversarialTeamGame.isProgram5Optimal_iff]
    refine ⟨(hzero.isProgram5Feasible_iff_advBestResponse).2 ⟨isMixedStrategy_pureDist _, hbr⟩,
      fun xT' xn' hfeas' ↦ ?_⟩
    obtain ⟨hxT', hbr'⟩ := (hzero.isProgram5Feasible_iff_advBestResponse).1 hfeas'
    have hval : prog5CounterexampleGame.expectedTeamTotalUtility
        (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) = 1 := by
      rw [expectedTeamTotalUtility_pureDist, prog5CounterexampleGame,
        scaledTeamGame_teamTotalUtility]
      simp [mkPair]
    rw [hval]
    exact expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
      hxT' hbr' hminimax
  have hnot_coe :
      ¬prog5CounterexampleGame.IsCoE (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    intro hcoe
    have hdev := hcoe.teamDevGain_nonneg 0 0 1
    rw [teamDevGain_pureDist, update_mkPair_zero] at hdev
    simp [prog5CounterexampleGame, scaledTeamGame, mkPair] at hdev
  have hnot_nash :
      ¬prog5CounterexampleGame.IsTwoPlayerNash (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) :=
    fun hn ↦ hnot_coe (isCoE_of_isTwoPlayerNash hcons hn)
  exact ⟨hzero, hcons, hhet, hopt, hnot_coe, hnot_nash⟩

/-- **Counterexample game to literal Theorem 5 (`main.tex:900-904`)**: `2 × 2 × 2` zero-sum game
with heterogeneous utilities `u₁ = (1/3) u_T`, `u₂ = (2/3) u_T`, `u₃ = -u_T` satisfying consistent
constraints Eq. (3), where `u_T((0,0), 0) = 1`, `u_T((0,0), 1) = 1`, `u_T((1,1), 1) = 2`, and `0`
elsewhere. -/
noncomputable def thm5CounterexampleGame :
    AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) :=
  scaledTeamGame fun aT b ↦
    if aT 0 = 0 ∧ aT 1 = 0 then 1
    else if aT 0 = 1 ∧ aT 1 = 1 ∧ b = 1 then 2
    else 0

/-- **Formal disproof of literal Theorem 5 (`main.tex:900-904`)**:
`thm5CounterexampleGame` is zero-sum, heterogeneous, and satisfies consistent constraints Eq. (3),
yet `(δ_{(0,0)}, δ_1)` is a TMCoE (value `1`) that is **not** a two-player Nash equilibrium
(joint team deviation to `(1, 1)` yields `2 > 1`). -/
theorem disproof_theorem5_tmcoe_not_twoPlayerNash :
    thm5CounterexampleGame.IsZeroSum ∧
    thm5CounterexampleGame.HasConsistentConstraints ∧
    thm5CounterexampleGame.teamUtility 0 ≠ thm5CounterexampleGame.teamUtility 1 ∧
    thm5CounterexampleGame.IsTMCoE (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) ∧
    ¬thm5CounterexampleGame.IsTwoPlayerNash (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
  have hzero : thm5CounterexampleGame.IsZeroSum := scaledTeamGame_isZeroSum _
  have hcons : thm5CounterexampleGame.HasConsistentConstraints :=
    scaledTeamGame_hasConsistentConstraints _
  have hhet : thm5CounterexampleGame.teamUtility 0 ≠ thm5CounterexampleGame.teamUtility 1 :=
    scaledTeamGame_heterogeneous (aT := mkPair 0 0) (b := 0) (by simp [mkPair])
  have hminimax : BimatrixGame.IsMinimaxFeasible thm5CounterexampleGame.toBimatrixGame.A
      (pureDist 0) 1 :=
    isMinimaxFeasible_scaledTeamGame_pureZero fun aT ↦ by
      split_ifs with h1 h2
      · norm_num
      · exact absurd h2.2.2 (by decide)
      · norm_num
  have hcoe : thm5CounterexampleGame.IsCoE (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
      AdversarialTeamGame.isAdvBestResponse_iff_pure]
    refine ⟨⟨isMixedStrategy_pureDist _, ?_⟩, isMixedStrategy_pureDist 1, fun b ↦ ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
      · rw [teamDevGain_pureDist]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_mkPair_zero, thm5CounterexampleGame, scaledTeamGame, mkPair]
      · rw [teamDevGain_pureDist]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_mkPair_one, thm5CounterexampleGame, scaledTeamGame, mkPair]
        norm_num
    · rw [expectedAdvUtilityPure_pureDist, expectedAdvUtility_pureDist]
      fin_cases b <;> simp [thm5CounterexampleGame, scaledTeamGame, mkPair]
  have htm : thm5CounterexampleGame.IsTMCoE (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    rw [AdversarialTeamGame.isTMCoE_iff]
    refine ⟨hcoe, fun xT' xn' hcoe' ↦ ?_⟩
    have hval : thm5CounterexampleGame.expectedTeamTotalUtility
        (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) = 1 := by
      rw [expectedTeamTotalUtility_pureDist, thm5CounterexampleGame,
        scaledTeamGame_teamTotalUtility]
      simp [mkPair]
    rw [hval]
    exact expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
      hcoe'.isMixedStrategy_team hcoe'.isAdvBestResponse hminimax
  have hnot_nash :
      ¬thm5CounterexampleGame.IsTwoPlayerNash (pureDist (mkPair (0 : Fin 2) 0)) (pureDist 1) := by
    intro hnash
    have hle := (BimatrixGame.isNash_iff.1
      ((AdversarialTeamGame.isTwoPlayerNash_iff_bimatrix _).1 hnash)).1.le_payoff₁ (mkPair 1 1)
    rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
      ← AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁,
      expectedTeamTotalUtility_pureDist, AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq]
      at hle
    simp only [pureDist, Pi.single_apply, Fin.sum_univ_two, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, zero_mul, one_mul, zero_add] at hle
    rw [thm5CounterexampleGame, scaledTeamGame_teamTotalUtility,
      scaledTeamGame_teamTotalUtility] at hle
    simp [mkPair] at hle
  exact ⟨hzero, hcons, hhet, htm, hnot_nash⟩

/-- **Counterexample game to literal Theorem 6 (`main.tex:922-925`)**: `3 × 3 × 2` zero-sum game
with heterogeneous utilities `u₁ = (1/3) u_T`, `u₂ = (2/3) u_T`, `u₃ = -u_T` satisfying consistent
constraints Eq. (3), where `u_T((0,0), b) = 1`, `u_T((1,1), b) = 1`, `u_T((0,2), 1) = 2`, and `0`
elsewhere. -/
noncomputable def thm6CounterexampleGame :
    AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 3) (Fin 2) :=
  scaledTeamGame fun aT b ↦
    if (aT 0 = 0 ∧ aT 1 = 0) ∨ (aT 0 = 1 ∧ aT 1 = 1) then 1
    else if aT 0 = 0 ∧ aT 1 = 2 ∧ b = 1 then 2
    else 0

/-- **Formal disproof of literal Theorem 6 (`main.tex:922-925, 1446-1456`)**:
`thm6CounterexampleGame` is zero-sum, heterogeneous, and satisfies consistent constraints Eq. (3);
both `(δ_{(0,0)}, δ_0)` and `(δ_{(1,1)}, δ_1)` are TMCoEs (value `1`), yet the exchanged profile
`(δ_{(0,0)}, δ_1)` is **not** a CoE (player 2 deviates from `0` to `2`, gaining `2/3`). -/
theorem disproof_theorem6_tmcoe_not_exchangeable :
    thm6CounterexampleGame.IsZeroSum ∧
    thm6CounterexampleGame.HasConsistentConstraints ∧
    thm6CounterexampleGame.teamUtility 0 ≠ thm6CounterexampleGame.teamUtility 1 ∧
    thm6CounterexampleGame.IsTMCoE (pureDist (mkPair (0 : Fin 3) 0)) (pureDist 0) ∧
    thm6CounterexampleGame.IsTMCoE (pureDist (mkPair (1 : Fin 3) 1)) (pureDist 1) ∧
    ¬thm6CounterexampleGame.IsCoE (pureDist (mkPair (0 : Fin 3) 0)) (pureDist 1) := by
  have hzero : thm6CounterexampleGame.IsZeroSum := scaledTeamGame_isZeroSum _
  have hcons : thm6CounterexampleGame.HasConsistentConstraints :=
    scaledTeamGame_hasConsistentConstraints _
  have hhet : thm6CounterexampleGame.teamUtility 0 ≠ thm6CounterexampleGame.teamUtility 1 :=
    scaledTeamGame_heterogeneous (aT := mkPair 0 0) (b := 0) (by simp [mkPair])
  have hminimax : BimatrixGame.IsMinimaxFeasible thm6CounterexampleGame.toBimatrixGame.A
      (pureDist 0) 1 :=
    isMinimaxFeasible_scaledTeamGame_pureZero fun aT ↦ by
      split_ifs with h1 h2
      · norm_num
      · exact absurd h2.2.2 (by decide)
      · norm_num
  have hmaximin0 : BimatrixGame.IsMaximinFeasible thm6CounterexampleGame.toBimatrixGame.A
      (pureDist (mkPair (0 : Fin 3) 0)) 1 := by
    refine ⟨isMixedStrategy_pureDist _, fun b ↦ ?_⟩
    rw [← AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq_vecMul,
      AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq]
    simp only [pureDist, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [thm6CounterexampleGame, scaledTeamGame_teamTotalUtility]
    simp [mkPair]
  have htm1 : thm6CounterexampleGame.IsTMCoE (pureDist (mkPair (0 : Fin 3) 0)) (pureDist 0) := by
    obtain ⟨hx, hy⟩ :=
      BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmaximin0 hminimax
    exact (isTMCoE_of_primalDualLP hzero hcons hx hy).2.1
  have hcoe2 : thm6CounterexampleGame.IsCoE (pureDist (mkPair (1 : Fin 3) 1)) (pureDist 1) := by
    rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
      AdversarialTeamGame.isAdvBestResponse_iff_pure]
    refine ⟨⟨isMixedStrategy_pureDist _, ?_⟩, isMixedStrategy_pureDist 1, fun b ↦ ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
      · rw [teamDevGain_pureDist]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_mkPair_zero, thm6CounterexampleGame, scaledTeamGame, mkPair]
      · rw [teamDevGain_pureDist]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_mkPair_one, thm6CounterexampleGame, scaledTeamGame, mkPair] <;> norm_num
    · rw [expectedAdvUtilityPure_pureDist, expectedAdvUtility_pureDist]
      fin_cases b <;> simp [thm6CounterexampleGame, scaledTeamGame, mkPair]
  have htm2 : thm6CounterexampleGame.IsTMCoE (pureDist (mkPair (1 : Fin 3) 1)) (pureDist 1) := by
    rw [AdversarialTeamGame.isTMCoE_iff]
    refine ⟨hcoe2, fun xT' xn' hcoe' ↦ ?_⟩
    have hval : thm6CounterexampleGame.expectedTeamTotalUtility
        (pureDist (mkPair (1 : Fin 3) 1)) (pureDist 1) = 1 := by
      rw [expectedTeamTotalUtility_pureDist, thm6CounterexampleGame,
        scaledTeamGame_teamTotalUtility]
      simp [mkPair]
    rw [hval]
    exact expectedTeamTotalUtility_le_of_isAdvBestResponse_of_isMinimaxFeasible hzero
      hcoe'.isMixedStrategy_team hcoe'.isAdvBestResponse hminimax
  have hnot_coe : ¬thm6CounterexampleGame.IsCoE (pureDist (mkPair (0 : Fin 3) 0)) (pureDist 1) := by
    intro hcoe
    have hdev := hcoe.teamDevGain_nonneg 1 0 2
    rw [teamDevGain_pureDist, update_mkPair_one] at hdev
    simp [thm6CounterexampleGame, scaledTeamGame, mkPair] at hdev
  exact ⟨hzero, hcons, hhet, htm1, htm2, hnot_coe⟩

/-- Non-degenerate standing-hypothesis witness: the standing hypotheses `IsZeroSum ∧
HasConsistentConstraints` are inhabited by a genuinely heterogeneous multi-player team game
admitting a two-player NE TMCoE. -/
theorem consistentZeroSum_nonvacuous :
    ∃ (G : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2)) (xT : (Fin 2 → Fin 2) → ℝ)
      (xn : Fin 2 → ℝ),
      G.IsZeroSum ∧ G.HasConsistentConstraints ∧ G.teamUtility 0 ≠ G.teamUtility 1 ∧
      G.IsTwoPlayerNash xT xn ∧ G.IsTMCoE xT xn := by
  refine ⟨thm5CounterexampleGame, pureDist (mkPair (0 : Fin 2) 0), pureDist 0,
    scaledTeamGame_isZeroSum _, scaledTeamGame_hasConsistentConstraints _,
    scaledTeamGame_heterogeneous (aT := mkPair 0 0) (b := 0) (by simp [mkPair]), ?_⟩
  have hminimax : BimatrixGame.IsMinimaxFeasible thm5CounterexampleGame.toBimatrixGame.A
      (pureDist 0) 1 :=
    isMinimaxFeasible_scaledTeamGame_pureZero fun aT ↦ by
      split_ifs with h1 h2
      · norm_num
      · exact absurd h2.2.2 (by decide)
      · norm_num
  have hmaximin : BimatrixGame.IsMaximinFeasible thm5CounterexampleGame.toBimatrixGame.A
      (pureDist (mkPair (0 : Fin 2) 0)) 1 := by
    refine ⟨isMixedStrategy_pureDist _, fun b ↦ ?_⟩
    rw [← AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq_vecMul,
      AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq]
    simp only [pureDist, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [thm5CounterexampleGame, scaledTeamGame_teamTotalUtility]
    simp [mkPair]
  obtain ⟨hx, hy⟩ :=
    BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmaximin hminimax
  have h := isTMCoE_of_primalDualLP (scaledTeamGame_isZeroSum _)
    (scaledTeamGame_hasConsistentConstraints _) hx hy
  exact ⟨h.1, h.2.1⟩

end Counterexamples

end Papers.arxiv_2512_18989
