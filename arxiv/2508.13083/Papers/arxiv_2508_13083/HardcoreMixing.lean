module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.DistributedMH
public import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Mixing of Distributed Metropolis-Hastings for Hardcore and Potts Models

This module proves the two fast-mixing theorems for Algorithm 1 (Distributed Metropolis-Hastings)
from Section 3.1 and Appendix A of Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs
Distributions* (`arXiv:2508.13083`):

1. **Hardcore model** (`hardcoreMixing`, Section 3.1, line 213): For any constant `0 ≤ α < 1`,
   any finite graph `G` with maximum degree `Δ ≥ 2`, and any fugacity `0 ≤ λ ≤ α / (Δ - 1)`,
   the hardcore distributed MH chain with activation probability `p = (1 - α) / (2 * (1 + α))`
   started at any independent set mixes within statistical distance `δ` in
   `⌈(log |V| - log δ) / p²⌉` steps.
2. **Potts model** (`pottsMixing`, Section 3.1, line 226 & Appendix A, lines 296–323): For any
   constant `α > 2`, any finite graph `G` with `q > α * Δ` colors, and any edge parameter
   `0 ≤ λ ≤ 1` (covering every inverse temperature `β ≥ 0` via `λ = exp(-β)` as well as proper
   `q`-colorings `β = ∞` via `λ = 0`), the Potts distributed MH chain with activation probability
   `p = min(1/2, (α - 2) / 6)` satisfies `t_mix(δ) ≤ ⌈(log |V| - log δ) / c(α)⌉` for an explicit
   constant `c(α) > 0` depending only on `α`.

Both proofs use Bubley–Dyer path coupling on Hamming distance
(`Cslib.Probability.MarkovChain.IsStationary.dist_le_of_pathCoupling_on` and
`Cslib.Probability.MarkovChain.IsStationary.mixingTime_le_of_pathCoupling`), unconditionally under
standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Shared Product-Distribution and Hamming-Distance Helpers -/

section Helpers

private theorem hammingDist_eq_sum_ite {V 𝒜 : Type*} [Fintype V] [DecidableEq 𝒜] (X Y : V → 𝒜) :
    (hammingDist X Y : ℝ) = ∑ v : V, if X v ≠ Y v then (1 : ℝ) else 0 := by
  simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

private theorem exists_unique_diff_of_hammingDist_eq_one {V 𝒜 : Type*} [Fintype V] [DecidableEq 𝒜]
    {X Y : V → 𝒜} (h : hammingDist X Y = 1) :
    ∃ v₀ : V, X v₀ ≠ Y v₀ ∧ ∀ u : V, u ≠ v₀ → X u = Y u := by
  have hcard : (Finset.univ.filter fun v : V ↦ X v ≠ Y v).card = 1 := h
  rcases Finset.card_eq_one.mp hcard with ⟨v₀, hv₀⟩
  refine ⟨v₀, ?_, ?_⟩
  · have hmem : v₀ ∈ Finset.univ.filter (fun v : V ↦ X v ≠ Y v) := by
      rw [hv₀]; exact Finset.mem_singleton_self v₀
    exact (Finset.mem_filter.mp hmem).2
  · intro u hu
    by_contra hne
    have hmem : u ∈ Finset.univ.filter (fun v : V ↦ X v ≠ Y v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    rw [hv₀, Finset.mem_singleton] at hmem
    exact hu hmem

private theorem expect_pi_finset_indicator {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]
    (q : V → PMF 𝒜) (S : Finset V) (P : V → 𝒜 → Prop) [∀ v, DecidablePred (P v)] :
    (∑ σ : V → 𝒜, (pi q σ).toReal *
        (if ∀ v ∈ S, P v (σ v) then (1 : ℝ) else 0)) =
      ∏ v ∈ S, ∑ a : 𝒜, (q v a).toReal * (if P v a then (1 : ℝ) else 0) := by
  let f : V → 𝒜 → ℝ := fun v a ↦ if v ∈ S then (if P v a then 1 else 0) else 1
  have hprod : ∀ σ : V → 𝒜,
      (if ∀ v ∈ S, P v (σ v) then (1 : ℝ) else 0) = ∏ v : V, f v (σ v) := by
    intro σ
    by_cases hall : ∀ v ∈ S, P v (σ v)
    · rw [ite_eq_left hall]
      symm
      refine Finset.prod_eq_one fun v _ ↦ ?_
      dsimp only [f]
      by_cases hv : v ∈ S
      · simp [hv, hall v hv]
      · simp [hv]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨v, hvS, hnot⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [f, hvS, hnot]
  simp_rw [hprod]
  rw [sum_pi_mul_prod]
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp [f, hv]
  · intro v _ hvS
    have hfv : ∀ a : 𝒜, f v a = 1 := fun a ↦ by simp [f, hvS]
    simp [hfv, sum_toReal]

private theorem expect_pi_coord_indicator {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]
    (q : V → PMF 𝒜) (v : V) (P : 𝒜 → Prop) [DecidablePred P] :
    (∑ σ : V → 𝒜, (pi q σ).toReal * (if P (σ v) then (1 : ℝ) else 0)) =
      ∑ a : 𝒜, (q v a).toReal * (if P a then (1 : ℝ) else 0) := by
  simpa using expect_pi_finset_indicator q {v} (fun _ ↦ P)

private theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hdx : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    calc
      1 - ((d : ℝ) + 1) * x ≤ (1 - (d : ℝ) * x) * (1 - x) := by nlinarith
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1

end Helpers

section HardcoreMixing

/-- Constant activation probability `p(α) = (1 - α) / (2 * (1 + α)) ∈ (0, 1/2]` used for the
hardcore fast-mixing theorem when `λ ≤ α / (Δ - 1)` and `0 ≤ α < 1`. -/
noncomputable def hardcoreActivationProb (α : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 - α) / (2 * (1 + α)))

theorem hardcoreActivationProb_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < (hardcoreActivationProb α : ℝ) := by
  have hpos : 0 < (1 - α) / (2 * (1 + α)) := div_pos (by linarith) (by linarith)
  rw [hardcoreActivationProb, Real.coe_toNNReal _ hpos.le]
  exact hpos

theorem hardcoreActivationProb_le_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (hardcoreActivationProb α : ℝ) ≤ 1 / 2 := by
  have hpos : 0 < (1 - α) / (2 * (1 + α)) := div_pos (by linarith) (by linarith)
  rw [hardcoreActivationProb, Real.coe_toNNReal _ hpos.le,
    div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem hardcoreActivationProb_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    hardcoreActivationProb α ≤ 1 := by
  exact_mod_cast (hardcoreActivationProb_le_half hα0 hα1).trans (by norm_num)

theorem hardcoreActivationProb_coe {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (hardcoreActivationProb α : ℝ) = (1 - α) / (2 * (1 + α)) :=
  Real.coe_toNNReal _ (div_nonneg (by linarith) (by linarith))

/-- Hamming distance is a path metric on the set of independent-set labelings `indepLabelings G`:
to move from `X` toward `Y`, first remove any vertex in `X \ Y` (staying independent); once
`X ⊆ Y`, add any vertex in `Y \ X` (staying a subset of the independent set `Y`). -/
theorem isPathMetricOn_indepLabelings_hammingDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPathMetricOn (indepLabelings G : Set (V → Bool))
      (fun X Y : V → Bool ↦ hammingDist X Y = 1)
      (fun X Y : V → Bool ↦ (hammingDist X Y : ℝ)) where
  self X _ := by simp
  one_le X _ Y _ hXY := by exact_mod_cast hammingDist_pos.mpr hXY
  exists_step X hX Y hY hXY := by
    by_cases hex : ∃ u : V, X u = true ∧ Y u = false
    · rcases hex with ⟨u, hXu, hYu⟩
      let Z : V → Bool := Function.update X u false
      have hZ : Z ∈ indepLabelings G := by
        rw [mem_indepLabelings_iff_adj]
        intro a b hab ha hb
        have ha' : X a = true := by
          by_cases hau : a = u
          · subst hau; simp [Z] at ha
          · simpa [Z, hau] using ha
        have hb' : X b = true := by
          by_cases hbu : b = u
          · subst hbu; simp [Z] at hb
          · simpa [Z, hbu] using hb
        exact (mem_indepLabelings_iff_adj G X).mp hX a b hab ha' hb'
      have hne : X u ≠ false := by simp [hXu]
      have h1 : hammingDist X Z = 1 := hammingDist_update_of_ne hne
      have hu : hammingDist X Z + hammingDist Z Y ≤ hammingDist X Y := by
        have hupd := hammingDist_update_update X Y u (Y u) (Y u)
        rw [Function.update_eq_self, hYu, ite_eq_left (by simp [hXu]),
          ite_eq_right (not_not.mpr rfl)] at hupd
        change hammingDist X Z + hammingDist Z Y ≤ hammingDist X Y
        have : hammingDist Z Y + 1 = hammingDist X Y := by simpa [Z, hYu] using hupd
        omega
      refine ⟨Z, hZ, h1, fun h ↦ hne (by simpa [Z] using congrFun h u), by exact_mod_cast hu⟩
    · push Not at hex
      have hsub : ∀ u : V, X u = true → Y u = true := fun u hXu ↦
        Bool.eq_true_of_not_eq_false (hex u hXu)
      have hex2 : ∃ u : V, X u = false ∧ Y u = true := by
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hXY
        cases hXu : X u with
        | false =>
          cases hYu : Y u with
          | false => exact absurd (hXu.trans hYu.symm) hu
          | true => exact ⟨u, hXu, hYu⟩
        | true =>
          have hYu := hsub u hXu
          exact absurd (hXu.trans hYu.symm) hu
      rcases hex2 with ⟨u, hXu, hYu⟩
      let Z : V → Bool := Function.update X u true
      have hZ : Z ∈ indepLabelings G := by
        rw [mem_indepLabelings_iff_adj]
        intro a b hab ha hb
        have ha' : Y a = true := by
          by_cases hau : a = u
          · subst hau; exact hYu
          · exact hsub a (by simpa [Z, hau] using ha)
        have hb' : Y b = true := by
          by_cases hbu : b = u
          · subst hbu; exact hYu
          · exact hsub b (by simpa [Z, hbu] using hb)
        exact (mem_indepLabelings_iff_adj G Y).mp hY a b hab ha' hb'
      have hne : X u ≠ true := by simp [hXu]
      have h1 : hammingDist X Z = 1 := hammingDist_update_of_ne hne
      have hu : hammingDist X Z + hammingDist Z Y ≤ hammingDist X Y := by
        have hupd := hammingDist_update_update X Y u (Y u) (Y u)
        rw [Function.update_eq_self, hYu, ite_eq_left (by simp [hXu]),
          ite_eq_right (not_not.mpr rfl)] at hupd
        change hammingDist X Z + hammingDist Z Y ≤ hammingDist X Y
        have : hammingDist Z Y + 1 = hammingDist X Y := by simpa [Z, hYu] using hupd
        omega
      refine ⟨Z, hZ, h1, fun h ↦ hne (by simpa [Z] using congrFun h u), by exact_mod_cast hu⟩

theorem hardcoreMRF_partitionFunction_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0) :
    0 < (hardcoreMRF G lam).partitionFunction := by
  have hwt : (hardcoreMRF G lam).configWeight (fun _ ↦ false) = 1 := by
    rw [PairwiseMRF.configWeight_eq_prod]
    have hv : ∏ v : V, (hardcoreMRF G lam).vertexWeight v false = 1 := by
      simp [hardcoreMRF_vertexWeight]
    have he : ∏ e ∈ G.edgeFinset, (hardcoreMRF G lam).edgePotential (fun _ ↦ false) e = 1 := by
      refine Finset.prod_eq_one fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp [PairwiseMRF.edgePotential_mk, hardcoreMRF_edgeWeight]
    rw [hv, he, mul_one]
  rw [PairwiseMRF.partitionFunction_eq_sum]
  calc
    (0 : ℝ≥0) < 1 := zero_lt_one
    _ = (hardcoreMRF G lam).configWeight (fun _ ↦ false) := hwt.symm
    _ ≤ ∑ σ : V → Bool, (hardcoreMRF G lam).configWeight σ :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ _)

theorem hardcoreMRF_pmf_support_subset_indepLabelings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0) :
    ((hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)).support ⊆
      (indepLabelings G : Set (V → Bool)) := by
  intro X hX
  rw [PMF.mem_support_iff, PairwiseMRF.pmf_apply] at hX
  by_contra hnot
  rw [Finset.mem_coe, mem_indepLabelings_iff_adj] at hnot
  push Not at hnot
  rcases hnot with ⟨u, v, huv, hXu, hXv⟩
  have hemem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)
  have hzero : (hardcoreMRF G lam).configWeight X = 0 := by
    rw [PairwiseMRF.configWeight_eq_prod]
    have hp0 : ∏ e ∈ G.edgeFinset, (hardcoreMRF G lam).edgePotential X e = 0 :=
      Finset.prod_eq_zero hemem (by
        simp [PairwiseMRF.edgePotential_mk, hardcoreMRF_edgeWeight, hXu, hXv])
    rw [hp0, mul_zero]
  simp [hzero] at hX

private theorem hardcore_oneStep_expect_of_true_false {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam p : ℝ≥0} (hp : p ≤ 1)
    {X Y : V → Bool} (hX : X ∈ indepLabelings G)
    {v₀ : V} (hXv : X v₀ = true) (_hYv : Y v₀ = false) (heq : ∀ u, u ≠ v₀ → X u = Y u) :
    let q := optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p
    (∑ σ : V → Option Bool, (pi q σ).toReal *
        (hammingDist (hardcoreDetUpdate G X σ) (hardcoreDetUpdate G Y σ) : ℝ)) ≤
      1 - (p : ℝ) +
        (p : ℝ) * ((G.maxDegree : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) * (1 + (p : ℝ)) := by
  intro q
  have hNfalse : ∀ w : V, G.Adj v₀ w → X w = false ∧ Y w = false := by
    intro w hw
    have hXw : X w = false := by
      by_contra h
      exact (mem_indepLabelings_iff_adj G X).mp hX v₀ w hw hXv (Bool.eq_true_of_not_eq_false h)
    have hne : w ≠ v₀ := (G.ne_of_adj hw).symm
    exact ⟨hXw, (heq w hne).symm.trans hXw⟩
  have hprob_true : ∀ v : V,
      (q v (some true)).toReal = (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) := by
    intro v
    rw [optProposalPMF_hardcore_some_true G lam hp v, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one,
      add_comm]
  have hprob_none : ∀ v : V, (q v none).toReal = 1 - (p : ℝ) := by
    intro v
    rw [optProposalPMF_hardcore_none G lam hp v, ENNReal.coe_toReal, NNReal.coe_sub hp,
      NNReal.coe_one]
  -- Pointwise vertex analysis of `hardcoreDetUpdate G X σ` vs `hardcoreDetUpdate G Y σ`.
  have hcase_far : ∀ σ (u : V), u ≠ v₀ → ¬ G.Adj v₀ u →
      hardcoreDetUpdate G X σ u = hardcoreDetUpdate G Y σ u := by
    intro σ u hne hnadj
    cases hsu : σ u with
    | none =>
      rw [hardcoreDetUpdate_none G X σ hsu, hardcoreDetUpdate_none G Y σ hsu, heq u hne]
    | some c =>
      rw [hardcoreDetUpdate_some G X σ hsu, hardcoreDetUpdate_some G Y σ hsu, heq u hne]
      have hedge : ∀ w : V, G.Adj u w →
          hardcoreEdgeAccept X σ u w = hardcoreEdgeAccept Y σ u w := by
        intro w hw
        have hwn : w ≠ v₀ := fun h ↦ hnadj (h ▸ hw.symm)
        rw [hardcoreEdgeAccept_eq_flag, hardcoreEdgeAccept_eq_flag, heq u hne, heq w hwn]
      have hiff : (∀ w : V, G.Adj u w → hardcoreEdgeAccept X σ u w = true) ↔
          (∀ w : V, G.Adj u w → hardcoreEdgeAccept Y σ u w = true) :=
        forall_congr' fun w ↦ forall_congr' fun hw ↦ by rw [hedge w hw]
      simp only [hiff]
  have hcase_nbr : ∀ σ (u : V), G.Adj v₀ u →
      hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u → σ u = some true := by
    intro σ u hadj hdiff
    rcases hNfalse u hadj with ⟨hXu, hYu⟩
    cases hsu : σ u with
    | none =>
      exfalso; apply hdiff
      rw [hardcoreDetUpdate_none G X σ hsu, hardcoreDetUpdate_none G Y σ hsu, hXu, hYu]
    | some c =>
      cases c with
      | false =>
        exfalso; apply hdiff
        have haccX : ∀ w : V, G.Adj u w → hardcoreEdgeAccept X σ u w = true := by
          intro w _
          rw [hardcoreEdgeAccept_eq_flag, hsu, hXu]
          simp
        have haccY : ∀ w : V, G.Adj u w → hardcoreEdgeAccept Y σ u w = true := by
          intro w _
          rw [hardcoreEdgeAccept_eq_flag, hsu, hYu]
          simp
        rw [hardcoreDetUpdate_some G X σ hsu, hardcoreDetUpdate_some G Y σ hsu,
          ite_eq_left haccX, ite_eq_left haccY]
      | true => rfl
  have hcase_v0 : ∀ σ, σ v₀ ≠ none → (∀ w ∈ G.neighborFinset v₀, σ w ≠ some true) →
      hardcoreDetUpdate G X σ v₀ = hardcoreDetUpdate G Y σ v₀ := by
    intro σ hact hnbrs
    cases hsv : σ v₀ with
    | none => exact absurd hsv hact
    | some c =>
      have hacc : ∀ (Z : V → Bool), (∀ w, G.Adj v₀ w → Z w = false) →
          ∀ w : V, G.Adj v₀ w → hardcoreEdgeAccept Z σ v₀ w = true := by
        intro Z hZf w hw
        have hsw : σ w ≠ some true := hnbrs w ((G.mem_neighborFinset v₀ w).mpr hw)
        rw [hardcoreEdgeAccept_eq_flag, hZf w hw, decide_eq_false hsw]
        simp
      have hXacc := hacc X (fun w hw ↦ (hNfalse w hw).1)
      have hYacc := hacc Y (fun w hw ↦ (hNfalse w hw).2)
      rw [hardcoreDetUpdate_some G X σ hsv, hardcoreDetUpdate_some G Y σ hsv,
        ite_eq_left hXacc, ite_eq_left hYacc]
  -- Expand expected Hamming distance into vertex probabilities.
  have hsumExpand :
      (∑ σ : V → Option Bool, (pi q σ).toReal *
          (hammingDist (hardcoreDetUpdate G X σ) (hardcoreDetUpdate G Y σ) : ℝ)) =
        ∑ u : V, ∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0) := by
    simp_rw [hammingDist_eq_sum_ite, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsumExpand]
  -- Split vertex sum into `{v₀}`, `G.neighborFinset v₀`, and the rest (0).
  have hzero_rest : ∀ u : V, u ≠ v₀ → u ∉ G.neighborFinset v₀ →
      (∑ σ : V → Option Bool, (pi q σ).toReal *
        (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0)) = 0 := by
    intro u hne hnot
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnadj : ¬ G.Adj v₀ u := by simpa [SimpleGraph.mem_neighborFinset] using hnot
    simp [hcase_far σ u hne hnadj]
  have hv0_not_mem : v₀ ∉ G.neighborFinset v₀ := by simp
  have hsplitV :
      (∑ u : V, ∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0)) =
        (∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ v₀ ≠ hardcoreDetUpdate G Y σ v₀ then (1 : ℝ) else 0)) +
        ∑ u ∈ G.neighborFinset v₀, ∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))]
    · rw [Finset.sum_insert hv0_not_mem]
    · intro u _ hnot
      rw [Finset.mem_insert, not_or] at hnot
      exact hzero_rest u hnot.1 hnot.2
  rw [hsplitV]
  -- Bound neighbor contributions by `Δ * (p * lam / (1 + lam))`.
  have hnbr_bound :
      (∑ u ∈ G.neighborFinset v₀, ∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0)) ≤
        (G.maxDegree : ℝ) * ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) := by
    have hterm : ∀ u ∈ G.neighborFinset v₀,
        (∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ u ≠ hardcoreDetUpdate G Y σ u then (1 : ℝ) else 0)) ≤
          (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) := by
      intro u hu
      have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
      calc
        _ ≤ ∑ σ : V → Option Bool, (pi q σ).toReal *
              (if σ u = some true then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hcase_nbr σ u hadj h1) h2
            · norm_num
            · exact le_rfl
        _ = ∑ a : Option Bool, (q u a).toReal * (if a = some true then (1 : ℝ) else 0) :=
            expect_pi_coord_indicator q u (fun a ↦ a = some true)
        _ = (q u (some true)).toReal := by
            rw [Finset.sum_eq_single (some true)]
            · simp
            · intro a _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) := hprob_true u
    calc
      _ ≤ ∑ _u ∈ G.neighborFinset v₀, ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = ((G.neighborFinset v₀).card : ℝ) * ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.maxDegree : ℝ) * ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast G.degree_le_maxDegree v₀
  -- Bound `v₀` contribution via independence of `σ v₀ ≠ none` and `∀ w ∈ N(v₀), σ w ≠ some true`.
  have hv0_bound :
      (∑ σ : V → Option Bool, (pi q σ).toReal *
          (if hardcoreDetUpdate G X σ v₀ ≠ hardcoreDetUpdate G Y σ v₀ then (1 : ℝ) else 0)) ≤
        1 - (p : ℝ) * (1 - (G.maxDegree : ℝ) * ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))))) := by
    let P : V → Option Bool → Prop := fun v a ↦ if v = v₀ then a ≠ none else a ≠ some true
    have hgood_imp : ∀ σ, (∀ v ∈ insert v₀ (G.neighborFinset v₀), P v (σ v)) →
        hardcoreDetUpdate G X σ v₀ = hardcoreDetUpdate G Y σ v₀ := by
      intro σ hall
      have hact : σ v₀ ≠ none := by
        simpa [P] using hall v₀ (Finset.mem_insert_self v₀ _)
      have hnbrs : ∀ w ∈ G.neighborFinset v₀, σ w ≠ some true := by
        intro w hw
        have hwn : w ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm
        simpa [P, hwn] using hall w (Finset.mem_insert_of_mem hw)
      exact hcase_v0 σ hact hnbrs
    have hle1 :
        (∑ σ : V → Option Bool, (pi q σ).toReal *
            (if hardcoreDetUpdate G X σ v₀ ≠ hardcoreDetUpdate G Y σ v₀ then (1 : ℝ) else 0)) ≤
          1 - ∑ σ : V → Option Bool, (pi q σ).toReal *
            (if ∀ v ∈ insert v₀ (G.neighborFinset v₀), P v (σ v) then (1 : ℝ) else 0) := by
      have hsum1 : ∑ σ : V → Option Bool, (pi q σ).toReal * (1 : ℝ) = 1 := by
        simp only [mul_one]; exact sum_toReal (pi q)
      calc
        (∑ σ : V → Option Bool, (pi q σ).toReal *
            (if hardcoreDetUpdate G X σ v₀ ≠ hardcoreDetUpdate G Y σ v₀ then (1 : ℝ) else 0))
          ≤ ∑ σ : V → Option Bool, (pi q σ).toReal *
              ((1 : ℝ) -
                if ∀ v ∈ insert v₀ (G.neighborFinset v₀), P v (σ v) then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun σ _ ↦
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hdiff hall
            · exact absurd (hgood_imp σ hall) hdiff
            · norm_num
            · norm_num
            · norm_num
        _ = 1 - ∑ σ : V → Option Bool, (pi q σ).toReal *
              (if ∀ v ∈ insert v₀ (G.neighborFinset v₀), P v (σ v) then (1 : ℝ) else 0) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1]
    have hprod_eq := expect_pi_finset_indicator q (insert v₀ (G.neighborFinset v₀)) P
    rw [Finset.prod_insert hv0_not_mem] at hprod_eq
    have hv0_fac : (∑ a : Option Bool, (q v₀ a).toReal * (if P v₀ a then (1 : ℝ) else 0)) =
        (p : ℝ) := by
      have hcomp : ∀ a : Option Bool,
          (if P v₀ a then (1 : ℝ) else 0) = 1 - (if a = none then 1 else 0) := fun a ↦ by
        simp only [P, ite_true]
        split_ifs with h1 h2 <;> simp_all
      simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
      rw [Finset.sum_eq_single none]
      · simp [hprob_none v₀]
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw_fac : ∀ w ∈ G.neighborFinset v₀,
        (∑ a : Option Bool, (q w a).toReal * (if P w a then (1 : ℝ) else 0)) =
          1 - (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) := by
      intro w hw
      have hwn : w ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm
      have hcomp : ∀ a : Option Bool,
          (if P w a then (1 : ℝ) else 0) = 1 - (if a = some true then 1 else 0) := fun a ↦ by
        simp only [P, ite_eq_right hwn]
        split_ifs with h1 h2 <;> simp_all
      simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
      rw [Finset.sum_eq_single (some true)]
      · simp [hprob_true w]
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hv0_fac, Finset.prod_congr rfl hw_fac, Finset.prod_const] at hprod_eq
    have hx0 : 0 ≤ (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) := by positivity
    have hx1 : (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))) ≤ 1 := by
      have h1 : (lam : ℝ) / (1 + (lam : ℝ)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [NNReal.coe_nonneg lam]) (by positivity)
      have hp1R : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      exact (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg p)).trans (by linarith)
    have hbern := one_sub_mul_le_one_sub_pow hx1 (G.neighborFinset v₀).card
    have hdeg : ((G.neighborFinset v₀).card : ℝ) ≤ (G.maxDegree : ℝ) := by
      exact_mod_cast G.degree_le_maxDegree v₀
    have hprod_ge :
        (p : ℝ) * (1 - (G.maxDegree : ℝ) * ((p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ))))) ≤
          (p : ℝ) * (1 - (p : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) ^ (G.neighborFinset v₀).card :=
      mul_le_mul_of_nonneg_left (by nlinarith) (NNReal.coe_nonneg p)
    linarith
  linarith

/-- One-step path-coupling contraction for the hardcore distributed Metropolis-Hastings chain
on neighboring independent sets `X, Y ∈ indepLabelings G` with `hammingDist X Y = 1`. -/
theorem exists_coupling_hardcoreMH {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {lam : ℝ≥0} (hlam : (lam : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1))
    {X Y : V → Bool} (hX : X ∈ indepLabelings G) (hY : Y ∈ indepLabelings G)
    (hXY : hammingDist X Y = 1) :
    let p := hardcoreActivationProb α
    ∃ ω : PMF ((V → Bool) × (V → Bool)),
      ω.map Prod.fst = hardcoreMH G lam p X ∧
      ω.map Prod.snd = hardcoreMH G lam p Y ∧
      (∑ xy : (V → Bool) × (V → Bool), (ω xy).toReal * (hammingDist xy.1 xy.2 : ℝ)) ≤
        (1 - (p : ℝ) ^ 2) * (hammingDist X Y : ℝ) := by
  intro p
  have hp1 : p ≤ 1 := hardcoreActivationProb_le_one hα0 hα1
  let q := optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p
  let ω : PMF ((V → Bool) × (V → Bool)) :=
    (pi q).map fun σ ↦ (hardcoreDetUpdate G X σ, hardcoreDetUpdate G Y σ)
  refine ⟨ω, ?_, ?_, ?_⟩
  · rw [hardcoreMH_eq_map_detUpdate, PMF.map_comp]; rfl
  · rw [hardcoreMH_eq_map_detUpdate, PMF.map_comp]; rfl
  · rw [sum_map_mul, hXY, Nat.cast_one, mul_one]
    have hcontr :
        1 - (p : ℝ) +
          (p : ℝ) * ((G.maxDegree : ℝ) * ((lam : ℝ) / (1 + (lam : ℝ)))) * (1 + (p : ℝ)) ≤
        1 - (p : ℝ) ^ 2 := by
      have hΔ2 : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
      set ΔR : ℝ := (G.maxDegree : ℝ)
      set r : ℝ := ΔR * ((lam : ℝ) / (1 + (lam : ℝ)))
      set s : ℝ := (1 - α) / (1 + α)
      have hr_le : r ≤ 1 - s := by
        have h1s : 1 - s = 2 * α / (1 + α) := by
          dsimp only [s]; field_simp; ring
        rw [h1s]
        dsimp only [r]
        have hden1 : 0 < 1 + (lam : ℝ) := by positivity
        have hden2 : 0 < 1 + α := by linarith
        have hlamMul : (lam : ℝ) * (ΔR - 1) ≤ α := (le_div_iff₀ (by linarith)).mp hlam
        have hlam_le_α : (lam : ℝ) ≤ α := by nlinarith [NNReal.coe_nonneg lam]
        have hΔlam : ΔR * (lam : ℝ) ≤ α + (lam : ℝ) := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hlam_le_α) (sub_nonneg.mpr hα1.le)]
      have hp_eq : (p : ℝ) = s / 2 := by
        rw [hardcoreActivationProb_coe hα0 hα1]; dsimp only [s]; field_simp
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hs_le : s ≤ 1 := by
        dsimp only [s]; rw [div_le_one (by linarith)]; linarith
      have hr_le1 : r ≤ 1 := by linarith
      have hr_nonneg : 0 ≤ r := by positivity
      change 1 - (p : ℝ) + (p : ℝ) * r * (1 + (p : ℝ)) ≤ 1 - (p : ℝ) ^ 2
      rw [hp_eq]
      nlinarith
    rcases exists_unique_diff_of_hammingDist_eq_one hXY with ⟨v₀, hv₀ne, heq⟩
    cases hXv : X v₀ with
    | true =>
      have hYv : Y v₀ = false := by
        cases h : Y v₀ with
        | false => rfl
        | true => exact absurd (hXv.trans h.symm) hv₀ne
      exact (hardcore_oneStep_expect_of_true_false G hp1 hX hXv hYv heq).trans hcontr
    | false =>
      have hYv : Y v₀ = true := by
        cases h : Y v₀ with
        | true => rfl
        | false => exact absurd (hXv.trans h.symm) hv₀ne
      have hsym := hardcore_oneStep_expect_of_true_false G (lam := lam) hp1 hY hYv hXv
        (fun u hu ↦ (heq u hu).symm)
      have hswap :
          (∑ σ : V → Option Bool, (pi q σ).toReal *
            (hammingDist (hardcoreDetUpdate G X σ) (hardcoreDetUpdate G Y σ) : ℝ)) =
          ∑ σ : V → Option Bool, (pi q σ).toReal *
            (hammingDist (hardcoreDetUpdate G Y σ) (hardcoreDetUpdate G X σ) : ℝ) :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [hammingDist_comm]
      rw [hswap]
      exact hsym.trans hcontr

/-- **Hardcore Fast Mixing Theorem (Section 3.1, line 213)**:
Fix `0 ≤ α < 1`. On any finite graph `G` with maximum degree `Δ ≥ 2` and fugacity
`0 ≤ λ ≤ α / (Δ - 1)`, the Distributed Metropolis-Hastings Markov chain `hardcoreMH` with constant
activation probability `p = hardcoreActivationProb α = (1 - α) / (2 * (1 + α))` mixes from every
independent set `X ∈ indepLabelings G` to within statistical distance `δ` of the hardcore Gibbs
distribution in `t ≥ ⌈(log |V| - log δ) / p²⌉` steps. -/
theorem hardcoreMixing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {lam : ℝ≥0} (hlam : (lam : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1))
    {δ : ℝ} (hδ : 0 < δ) {X : V → Bool} (hX : X ∈ indepLabelings G)
    {t : ℕ}
    (ht : ⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) /
        (hardcoreActivationProb α : ℝ) ^ 2⌉₊ ≤ t) :
    dist ((hardcoreMH G lam (hardcoreActivationProb α) ^ t) X)
      ((hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)) ≤ δ := by
  let p := hardcoreActivationProb α
  have hp_pos : 0 < (p : ℝ) := hardcoreActivationProb_pos hα0 hα1
  have hp_half : (p : ℝ) ≤ 1 / 2 := hardcoreActivationProb_le_half hα0 hα1
  have hp1 : p ≤ 1 := hardcoreActivationProb_le_one hα0 hα1
  have hZ := hardcoreMRF_partitionFunction_pos G lam
  have hstat : (hardcoreMH G lam p).IsStationary ((hardcoreMRF G lam).pmf hZ) :=
    isStationary_hardcoreMH G lam hp1 hZ
  have hκ0 : 0 ≤ 1 - (p : ℝ) ^ 2 := by nlinarith
  have hdist :
      dist ((hardcoreMH G lam p ^ t) X) ((hardcoreMRF G lam).pmf hZ) ≤
        (1 - (p : ℝ) ^ 2) ^ t * (Fintype.card V : ℝ) :=
    hstat.dist_le_of_pathCoupling_on
      (hardcoreMRF_pmf_support_subset_indepLabelings G lam)
      (isPathMetricOn_indepLabelings_hammingDist G)
      (fun Z hZ' ↦ hardcoreMH_support_subset_indepLabelings G lam p hZ')
      hκ0
      (fun A hA B hB hAB ↦ exists_coupling_hardcoreMH G hΔ hα0 hα1 hlam hA hB hAB)
      (fun A _ B _ ↦ by exact_mod_cast hammingDist_le_card_fintype (x := A) (y := B))
      t hX
  have hcardPos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hp2pos : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  have htR : (Real.log (Fintype.card V : ℝ) - Real.log δ) / (p : ℝ) ^ 2 ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have htMul : Real.log (Fintype.card V : ℝ) - Real.log δ ≤ (p : ℝ) ^ 2 * (t : ℝ) := by
    have := (div_le_iff₀ hp2pos).mp htR
    linarith
  have h1exp : 1 - (p : ℝ) ^ 2 ≤ Real.exp (-((p : ℝ) ^ 2)) := by
    linarith [Real.add_one_le_exp (-((p : ℝ) ^ 2))]
  calc
    dist ((hardcoreMH G lam p ^ t) X) ((hardcoreMRF G lam).pmf hZ)
      ≤ (1 - (p : ℝ) ^ 2) ^ t * (Fintype.card V : ℝ) := hdist
    _ ≤ Real.exp (-((p : ℝ) ^ 2)) ^ t * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 h1exp t) hcardPos.le
    _ = Real.exp (-((p : ℝ) ^ 2 * (t : ℝ)) + Real.log (Fintype.card V : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_log hcardPos]; ring_nf
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-- Corollary of `hardcoreMixing` in terms of `(hardcoreModel G).gibbsPMF β` for inverse
temperature `β ≥ 0` with `exp(-β) ≤ α / (Δ - 1)`. -/
theorem hardcoreMixing_gibbs {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlam : Real.exp (-β) ≤ α / ((G.maxDegree : ℝ) - 1))
    {δ : ℝ} (hδ : 0 < δ) {X : V → Bool} (hX : X ∈ indepLabelings G)
    {t : ℕ}
    (ht : ⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) /
        (hardcoreActivationProb α : ℝ) ^ 2⌉₊ ≤ t) :
    dist ((hardcoreMH G (Real.toNNReal (Real.exp (-β))) (hardcoreActivationProb α) ^ t) X)
      ((hardcoreModel G).gibbsPMF β) ≤ δ := by
  have hpos : (0 : ℝ≥0) < Real.toNNReal (Real.exp (-β)) :=
    Real.toNNReal_pos.mpr (Real.exp_pos _)
  have hrep := hardcoreMRF_representsGibbs G hpos
  have hβeq : -Real.log ((Real.toNNReal (Real.exp (-β)) : ℝ≥0) : ℝ) = β := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]
  have hpmf : (hardcoreMRF G (Real.toNNReal (Real.exp (-β)))).pmf
      (hardcoreMRF_partitionFunction_pos G _) = (hardcoreModel G).gibbsPMF β := by
    rw [← hβeq]
    convert hrep.pmf_eq
  rw [← hpmf]
  refine hardcoreMixing G hΔ hα0 hα1 ?_ hδ hX ht
  rwa [Real.coe_toNNReal _ (Real.exp_pos _).le]

end HardcoreMixing

end Papers.arxiv_2508_13083
