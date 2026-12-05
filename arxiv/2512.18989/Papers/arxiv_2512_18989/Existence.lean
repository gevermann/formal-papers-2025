module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.GameTheory.Strategic.Correlated
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Co-opetition Equilibria and Team-Maximizing CoEs

Formalizes Theorem 1 (`\label{theorem_nash_correlated_nash}`, `main.tex:584-610`), Corollary 1
(`main.tex:614-617`), and Theorem 3 (`\label{GCTMENLP}`, `main.tex:722-724`, `main.tex:1250-1263`),
together with compactness of the CoE set and existence of a TMCoE.

## Main results

* `Papers.arxiv_2512_18989.AdversarialTeamGame.isCoE_of_isMixedNash`: **Theorem 1**
  (`theorem_nash_correlated_nash`): every mixed Nash equilibrium `(x_T, x_n)` induces a CoE
  `(∏_{i ∈ T} x_i, x_n)`.
* `Papers.arxiv_2512_18989.AdversarialTeamGame.exists_isCoE`: **Corollary 1**: every finite
  adversarial team game with nonempty action sets admits a CoE (via Nash's theorem
  `Cslib.GameTheory.CostGame.exists_isMixedNash`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.isProgram3Feasible_iff_isCoE`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.isProgram3Optimal_iff_isTMCoE`: **Theorem 3**:
  Nonlinear Program (3) (`GCTMENLP`) characterizes CoEs and its optimal solutions are exactly
  the TMCoEs.
* `Papers.arxiv_2512_18989.AdversarialTeamGame.isCompact_coeSet`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.exists_isTMCoE`: the set of CoEs is compact and
  every finite adversarial team game with nonempty action sets admits a TMCoE.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Finset Function

universe u v

namespace AdversarialTeamGame

variable {T : Type u} {A : T → Type v} {B : Type v}
variable [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] [Fintype B]

/-! ### Bridging `toCostGame` expected and deviation costs to `AdversarialTeamGame` utilities -/

private theorem expectedCost_combineMixed_none (G : AdversarialTeamGame T A B)
    (xT : ∀ i, A i → ℝ) (xn : B → ℝ) :
    G.toCostGame.expectedCost (combineMixed xT xn) none =
      -G.expectedAdvUtility (productTeamStrategy xT) xn := by
  rw [CostGame.expectedCost_def, ← (profileEquiv A B).symm.sum_comp, Fintype.sum_prod_type,
    expectedAdvUtility_eq]
  simp only [profileEquiv_symm_apply, productWeight_combineMixed, toCostGame_cost_none,
    teamActionOf_combineActions, advActionOf_combineActions, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun aT _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private theorem deviationCost_combineMixed_none (G : AdversarialTeamGame T A B)
    (xT : ∀ i, A i → ℝ) {xn : B → ℝ} (hxn : ∑ b, xn b = 1) (b' : B) :
    G.toCostGame.deviationCost (combineMixed xT xn) none b' =
      -G.expectedAdvUtilityPure (productTeamStrategy xT) b' := by
  have hdev := CostGame.deviationCost_def G.toCostGame (combineMixed xT xn) none b'
  rw [hdev, ← (profileEquiv A B).symm.sum_comp, Fintype.sum_prod_type, expectedAdvUtilityPure_eq]
  simp only [profileEquiv_symm_apply, productWeight_combineMixed, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun aT _ ↦ ?_
  have hterm : ∀ b : B,
      productTeamStrategy xT aT * xn b *
          G.toCostGame.cost none
            (Function.update (combineActions aT b) none b') =
        xn b * -(productTeamStrategy xT aT * G.advUtility aT b') := fun b ↦ by
    have hupd : Function.update (combineActions aT b) none b' =
        combineActions aT b' := update_combineActions_none aT b b'
    rw [hupd, toCostGame_cost_none, teamActionOf_combineActions, advActionOf_combineActions]
    ring
  simp_rw [hterm, ← Finset.sum_mul, hxn, one_mul]

private theorem sum_filter_expectedTeamUtility_eq_neg_mul_deviationCost
    [∀ j, DecidableEq (A j)] (G : AdversarialTeamGame T A B)
    (xT : ∀ j, A j → ℝ) (xn : B → ℝ) {i : T} (hxi : ∑ a, xT i a = 1) (ai ai' : A i) :
    ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
        productTeamStrategy xT aT *
          G.expectedTeamUtilityMixedAdv i (Function.update aT i ai') xn =
      -(xT i ai * G.toCostGame.deviationCost (combineMixed xT xn) (some i) ai') := by
  classical
  have hsum := CostGame.sum_ite_productWeight G.toCostGame (combineMixed xT xn)
    (i := some i) (by simp only [combineMixed_some]; exact hxi) ai ai'
  rw [combineMixed_some] at hsum
  rw [← hsum, ← (profileEquiv A B).symm.sum_comp, Fintype.sum_prod_type]
  simp only [profileEquiv_symm_apply, productWeight_combineMixed, Finset.sum_filter,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun aT _ ↦ ?_
  by_cases h : aT i = ai
  · have hite : ∀ b : B,
        (if combineActions aT b (some i) = ai then
            G.toCostGame.cost (some i)
              (Function.update (combineActions aT b) (some i) ai')
          else 0) = -G.teamUtility i (Function.update aT i ai') b := fun b ↦ by
      have hupd : Function.update (combineActions aT b) (some i) ai' =
          combineActions (Function.update aT i ai') b := update_combineActions_some aT b i ai'
      have hcond : combineActions aT b (some i) = ai := by rw [combineActions_some]; exact h
      rw [ite_eq_left hcond, hupd, toCostGame_cost_some,
        teamActionOf_combineActions, advActionOf_combineActions]
    simp_rw [hite, ite_eq_left h, expectedTeamUtilityMixedAdv_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · have hite : ∀ b : B,
        (if combineActions aT b (some i) = ai then
            G.toCostGame.cost (some i)
              (Function.update (combineActions aT b) (some i) ai')
          else 0) = 0 := fun b ↦ by
      have hcond : combineActions aT b (some i) ≠ ai := by rw [combineActions_some]; exact h
      rw [ite_eq_right hcond]
    simp_rw [hite, ite_eq_right h, mul_zero, neg_zero, Finset.sum_const_zero]

/-! ### Theorem 1 (`\label{theorem_nash_correlated_nash}`, `main.tex:584-610`) -/

/-- **Theorem 1 (`\label{theorem_nash_correlated_nash}`, `main.tex:584-610`)**: If `(x_T, x_n)` is
a mixed Nash equilibrium of an adversarial team game `G`, then `(∏_{i ∈ T} x_i, x_n)` is a
Co-opetition Equilibrium of `G`. -/
theorem isCoE_of_isMixedNash [∀ j, DecidableEq (A j)] (G : AdversarialTeamGame T A B)
    {xT : ∀ i, A i → ℝ} {xn : B → ℝ}
    (hne : G.toCostGame.IsMixedNash (combineMixed xT xn)) :
    G.IsCoE (productTeamStrategy xT) xn := by
  classical
  have hxT_mixed : ∀ i, IsMixedStrategy (xT i) := fun i ↦ by
    have hm := hne.1 (some i)
    rw [isMixedStrategy_iff] at hm ⊢
    refine ⟨fun a ↦ by simpa only [combineMixed_some] using hm.1 a, ?_⟩
    have h2 : ∑ a : A i, xT i a = ∑ a : playerActions A B (some i), combineMixed xT xn (some i) a :=
      Finset.sum_congr rfl fun a _ ↦ (combineMixed_some xT xn i ▸ rfl)
    exact h2.trans hm.2
  have hxn_mixed : IsMixedStrategy xn := by
    have hm := hne.1 none
    rw [isMixedStrategy_iff] at hm ⊢
    refine ⟨fun b ↦ by simpa only [combineMixed_none] using hm.1 b, ?_⟩
    have h2 : ∑ b : B, xn b = ∑ b : playerActions A B none, combineMixed xT xn none b :=
      Finset.sum_congr rfl fun b _ ↦ by rw [combineMixed_none]
    exact h2.trans hm.2
  rw [isCoE_iff_and, isTeamCE_iff, isAdvBestResponse_iff_pure]
  refine ⟨⟨isMixedStrategy_productTeamStrategy hxT_mixed, fun i ai ai' ↦ ?_⟩, hxn_mixed, fun b ↦ ?_⟩
  · -- Team correlated-equilibrium constraints Eq. (1) (`main.tex:588-609`).
    have h1 := sum_filter_expectedTeamUtility_eq_neg_mul_deviationCost G xT xn
      (hxT_mixed i).sum_eq_one ai ai
    have h2 := sum_filter_expectedTeamUtility_eq_neg_mul_deviationCost G xT xn
      (hxT_mixed i).sum_eq_one ai ai'
    have h1' : ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
        productTeamStrategy xT aT * G.expectedTeamUtilityMixedAdv i aT xn =
        -(xT i ai * G.toCostGame.deviationCost (combineMixed xT xn) (some i) ai) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun aT haT ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haT
      rw [← haT, Function.update_eq_self]
    have hgain : G.teamDevGain i ai ai' (productTeamStrategy xT) xn =
        xT i ai * (G.toCostGame.deviationCost (combineMixed xT xn) (some i) ai' -
          G.toCostGame.deviationCost (combineMixed xT xn) (some i) ai) := by
      rw [teamDevGain_eq]
      simp only [mul_sub, Finset.sum_sub_distrib, h1', h2]
      ring
    rw [hgain]
    rcases eq_or_lt_of_le ((hxT_mixed i).nonneg ai) with hzero | hpos
    · rw [← hzero, zero_mul]
    · have heq := hne.deviationCost_eq_of_pos (some i) (a := ai)
        (by rw [combineMixed_some]; exact hpos)
      have hle := hne.2 (some i) ai'
      exact mul_nonneg hpos.le (by linarith)
  · -- Adversary best-response condition (`main.tex:588`).
    have hle := hne.2 none b
    rw [expectedCost_combineMixed_none, deviationCost_combineMixed_none G xT hxn_mixed.sum_eq_one]
      at hle
    linarith

/-! ### Corollary 1 (`main.tex:614-617`) -/

/-- **Corollary 1 (`main.tex:614-617`)**: Every finite adversarial team game with nonempty action
sets admits a Co-opetition Equilibrium. -/
theorem exists_isCoE [∀ j, DecidableEq (A j)] [∀ i, Nonempty (A i)] [Nonempty B]
    (G : AdversarialTeamGame T A B) :
    ∃ xT xn, G.IsCoE xT xn := by
  obtain ⟨p, hp⟩ := G.toCostGame.exists_isMixedNash
  have hp_eq : combineMixed (fun i ↦ p (some i)) (p none) = p := by
    funext q
    cases q with
    | none => rw [combineMixed_none]
    | some i => rw [combineMixed_some]
  rw [← hp_eq] at hp
  exact ⟨productTeamStrategy (fun i ↦ p (some i)), p none, G.isCoE_of_isMixedNash hp⟩

/-! ### Theorem 3 (`\label{GCTMENLP}`, `main.tex:722-724`, `main.tex:1250-1263`) -/

/-- **Theorem 3 (feasibility part, `main.tex:1254-1262`)**: Constraints Eqs. (3b)–(3e) of Nonlinear
Program (3) (`GCTMENLP`) characterize the exact set of Co-opetition Equilibria. -/
theorem isProgram3Feasible_iff_isCoE [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram3Feasible xT xn ↔ G.IsCoE xT xn := by
  rw [isProgram3Feasible_iff, isCoE_iff_and, isTeamCE_iff, isAdvBestResponse_iff_pure]
  tauto

/-- **Theorem 3 (`\label{GCTMENLP}`, `main.tex:722-724`, `1250-1263`)**: Solving Nonlinear
Program (3) obtains a Team-Maximizing Co-opetition Equilibrium (and vice versa). -/
theorem isProgram3Optimal_iff_isTMCoE [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram3Optimal xT xn ↔ G.IsTMCoE xT xn := by
  simp only [isProgram3Optimal_iff, isTMCoE_iff, isProgram3Feasible_iff_isCoE]

/-! ### Compactness of the CoE set and existence of a TMCoE -/

/-- The set of all Co-opetition Equilibria `(x_T, x_n)` of `G`. -/
def coeSet [∀ j, DecidableEq (A j)] (G : AdversarialTeamGame T A B) :
    Set (((∀ j, A j) → ℝ) × (B → ℝ)) :=
  {p | G.IsCoE p.1 p.2}

/-- Membership characterization for `coeSet`. -/
theorem mem_coeSet_iff [∀ j, DecidableEq (A j)] (G : AdversarialTeamGame T A B)
    {p : ((∀ j, A j) → ℝ) × (B → ℝ)} :
    p ∈ G.coeSet ↔ G.IsCoE p.1 p.2 := by rfl

private theorem continuous_expectedTeamTotalUtility (G : AdversarialTeamGame T A B) :
    Continuous fun p : ((∀ j, A j) → ℝ) × (B → ℝ) ↦ G.expectedTeamTotalUtility p.1 p.2 := by
  simp_rw [expectedTeamTotalUtility_eq, expectedTeamTotalUtilityMixedAdv_eq]
  refine continuous_finsetSum _ fun aT _ ↦ ?_
  refine ((continuous_apply aT).comp continuous_fst).mul ?_
  exact continuous_finsetSum _ fun b _ ↦
    ((continuous_apply b).comp continuous_snd).mul continuous_const

private theorem continuous_expectedAdvUtility (G : AdversarialTeamGame T A B) :
    Continuous fun p : ((∀ j, A j) → ℝ) × (B → ℝ) ↦ G.expectedAdvUtility p.1 p.2 := by
  simp_rw [expectedAdvUtility_eq]
  refine continuous_finsetSum _ fun aT _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  exact (((continuous_apply aT).comp continuous_fst).mul
    ((continuous_apply b).comp continuous_snd)).mul continuous_const

omit [Fintype B] in
private theorem continuous_expectedAdvUtilityPure (G : AdversarialTeamGame T A B) (b : B) :
    Continuous fun p : ((∀ j, A j) → ℝ) × (B → ℝ) ↦ G.expectedAdvUtilityPure p.1 b := by
  simp_rw [expectedAdvUtilityPure_eq]
  exact continuous_finsetSum _ fun aT _ ↦
    ((continuous_apply aT).comp continuous_fst).mul continuous_const

private theorem continuous_teamDevGain [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i) :
    Continuous fun p : ((∀ j, A j) → ℝ) × (B → ℝ) ↦ G.teamDevGain i ai ai' p.1 p.2 := by
  simp_rw [teamDevGain_eq, expectedTeamUtilityMixedAdv_eq]
  refine continuous_finsetSum _ fun aT _ ↦ ?_
  refine ((continuous_apply aT).comp continuous_fst).mul ?_
  refine (continuous_finsetSum _ fun b _ ↦
    ((continuous_apply b).comp continuous_snd).mul continuous_const).sub ?_
  exact continuous_finsetSum _ fun b _ ↦
    ((continuous_apply b).comp continuous_snd).mul continuous_const

/-- The set of Co-opetition Equilibria of a finite adversarial team game is compact. -/
theorem isCompact_coeSet [∀ j, DecidableEq (A j)] (G : AdversarialTeamGame T A B) :
    IsCompact G.coeSet := by
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : ∀ j, A j ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : B ↦ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · -- Closedness: intersection of closed sets defined by continuous polynomial inequalities.
    have heq : G.coeSet =
        (⋂ aT, {p : ((∀ j, A j) → ℝ) × (B → ℝ) | 0 ≤ p.1 aT}) ∩
        {p | ∑ aT, p.1 aT = 1} ∩
        (⋂ b, {p | 0 ≤ p.2 b}) ∩
        {p | ∑ b, p.2 b = 1} ∩
        (⋂ b, {p | G.expectedAdvUtilityPure p.1 b ≤ G.expectedAdvUtility p.1 p.2}) ∩
        (⋂ (i : T) (ai : A i) (ai' : A i), {p | 0 ≤ G.teamDevGain i ai ai' p.1 p.2}) := by
      ext ⟨xT, xn⟩
      simp only [mem_coeSet_iff, ← isProgram3Feasible_iff_isCoE, isProgram3Feasible_iff,
        isMixedStrategy_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    refine (((((isClosed_iInter fun aT ↦
        isClosed_le continuous_const ((continuous_apply aT).comp continuous_fst)).inter
      (isClosed_eq (continuous_finsetSum _ fun aT _ ↦
        (continuous_apply aT).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun b ↦
        isClosed_le continuous_const ((continuous_apply b).comp continuous_snd))).inter
      (isClosed_eq (continuous_finsetSum _ fun b _ ↦
        (continuous_apply b).comp continuous_snd) continuous_const)).inter
      (isClosed_iInter fun b ↦
        isClosed_le (G.continuous_expectedAdvUtilityPure b)
          G.continuous_expectedAdvUtility)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun ai ↦ isClosed_iInter fun ai' ↦
        isClosed_le continuous_const (G.continuous_teamDevGain i ai ai'))
  · -- Boundedness: probabilities lie in `[0, 1]`.
    rintro ⟨xT, xn⟩ hp
    rw [mem_coeSet_iff] at hp
    have hxT : IsMixedStrategy xT := hp.isMixedStrategy_team
    have hxn : IsMixedStrategy xn := hp.isMixedStrategy_adv
    refine ⟨fun aT _ ↦ ⟨hxT.nonneg aT, ?_⟩, fun b _ ↦ ⟨hxn.nonneg b, ?_⟩⟩
    · calc xT aT ≤ ∑ a', xT a' :=
            Finset.single_le_sum (fun a' _ ↦ hxT.nonneg a') (Finset.mem_univ aT)
        _ = 1 := hxT.sum_eq_one
    · calc xn b ≤ ∑ b', xn b' :=
            Finset.single_le_sum (fun b' _ ↦ hxn.nonneg b') (Finset.mem_univ b)
        _ = 1 := hxn.sum_eq_one

/-- Every finite adversarial team game with nonempty action sets admits a Team-Maximizing
Co-opetition Equilibrium (TMCoE), hence Nonlinear Program (3) always attains its maximum. -/
theorem exists_isTMCoE [∀ j, DecidableEq (A j)] [∀ i, Nonempty (A i)] [Nonempty B]
    (G : AdversarialTeamGame T A B) :
    ∃ xT xn, G.IsTMCoE xT xn := by
  obtain ⟨xT₀, xn₀, h₀⟩ := G.exists_isCoE
  have hne : G.coeSet.Nonempty := ⟨(xT₀, xn₀), h₀⟩
  obtain ⟨⟨xT, xn⟩, hmem, hmax⟩ :=
    G.isCompact_coeSet.exists_isMaxOn hne G.continuous_expectedTeamTotalUtility.continuousOn
  refine ⟨xT, xn, (isTMCoE_iff G).2 ⟨hmem, fun xT' xn' h' ↦ ?_⟩⟩
  exact hmax (a := (xT', xn')) ((mem_coeSet_iff G (p := (xT', xn'))).2 h')

end AdversarialTeamGame

end Papers.arxiv_2512_18989
