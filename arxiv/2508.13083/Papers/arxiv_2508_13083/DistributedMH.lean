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

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2508_13083.GibbsDefs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Distributed Metropolis-Hastings Markov Chain

This module formalizes Algorithm 1 ("Distributed Metropolis-Hastings", Section 2.6) of Joshua Z.
Sobel, *Congested Clique Counting for Local Gibbs Distributions* (`arXiv:2508.13083`), proves
general detailed balance (reversibility) and stationarity with respect to any `PairwiseMRF`, and
establishes the exact deterministic-acceptance specialization for the hardcore model and the
three-coin representation for the Potts model (Appendix A).

## Main definitions

* `Papers.arxiv_2508_13083.coinPMF`: Bernoulli coin on `Bool` backed by
  `Cslib.Probability.MarkovChain.acceptCoin`.
* `Papers.arxiv_2508_13083.PairwiseMRF.edgeMax`,
  `Papers.arxiv_2508_13083.PairwiseMRF.edgeFactor`,
  `Papers.arxiv_2508_13083.PairwiseMRF.edgeAcceptProb`: normalized edge acceptance
  probabilities from Algorithm 1.
* `Papers.arxiv_2508_13083.optProposalPMF`: per-vertex activation (`coinPMF p`) and
  `b_v`-proportional proposal distribution on `Option 𝒜`.
* `Papers.arxiv_2508_13083.distributedMH`: the `Cslib.Probability.MarkovChain (V → 𝒜)`
  for Algorithm 1.
* `Papers.arxiv_2508_13083.hardcoreMH`, `Papers.arxiv_2508_13083.hardcoreDetUpdate`:
  specialization to the hardcore model.
* `Papers.arxiv_2508_13083.pottsMH`, `Papers.arxiv_2508_13083.pottsCoinStep`:
  specialization to the Potts model and its Appendix A three-coin representation.

## Main results

* `Papers.arxiv_2508_13083.isReversible_distributedMH`,
  `Papers.arxiv_2508_13083.isStationary_distributedMH`: exact detailed balance and stationarity
  of Algorithm 1 for every pairwise MRF.
* `Papers.arxiv_2508_13083.hardcoreMH_eq_map_detUpdate`,
  `Papers.arxiv_2508_13083.hardcoreMH_support_subset_indepLabelings`: deterministic acceptance
  and closedness on independent sets for the hardcore chain.
* `Papers.arxiv_2508_13083.pottsMH_eq_pottsCoinStep`: exact distributional equivalence between
  Algorithm 1 and the Appendix A three-coin transition for the Potts model.
-/

public section

open scoped NNReal ENNReal
open Cslib.Probability

namespace Papers.arxiv_2508_13083

/-! ### Bernoulli Coin Helper -/

/-- Bernoulli distribution on `Bool` with heads probability `p ∈ [0, 1]`, backed by
`Cslib.Probability.MarkovChain.acceptCoin`. -/
noncomputable def coinPMF (p : ℝ≥0) : PMF Bool :=
  MarkovChain.acceptCoin (p : ℝ≥0∞)

theorem coinPMF_true {p : ℝ≥0} (hp : p ≤ 1) : coinPMF p true = (p : ℝ≥0∞) := by
  rw [coinPMF, MarkovChain.acceptCoin_true]
  exact min_eq_left (by exact_mod_cast hp)

theorem coinPMF_false {p : ℝ≥0} (hp : p ≤ 1) :
    coinPMF p false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  rw [coinPMF, MarkovChain.acceptCoin_false, min_eq_left (show (p : ℝ≥0∞) ≤ 1 by exact_mod_cast hp)]
  norm_cast

theorem coinPMF_apply_toReal_true {p : ℝ≥0} (hp : p ≤ 1) : (coinPMF p true).toReal = (p : ℝ) := by
  simp [coinPMF_true hp]

theorem coinPMF_apply_toReal_false {p : ℝ≥0} (hp : p ≤ 1) :
    (coinPMF p false).toReal = 1 - (p : ℝ) := by
  rw [coinPMF_false hp, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

/-! ### Edge Acceptance Probabilities and Vertex Proposals -/

section EdgeAccept

variable {V 𝒜 : Type*} [Fintype 𝒜] {G : SimpleGraph V}

/-- Maximum value `max_{x, y ∈ 𝒜} A_{(u, v)}(x, y)` of the edge potential on `(u, v)`. -/
noncomputable def PairwiseMRF.edgeMax (F : PairwiseMRF V 𝒜 G) (u v : V) : ℝ≥0 :=
  Finset.univ.sup fun xy : 𝒜 × 𝒜 ↦ F.edgeWeight u v xy.1 xy.2

theorem PairwiseMRF.edgeMax_eq_sup (F : PairwiseMRF V 𝒜 G) (u v : V) :
    F.edgeMax u v = Finset.univ.sup fun xy : 𝒜 × 𝒜 ↦ F.edgeWeight u v xy.1 xy.2 := by
  rfl

theorem PairwiseMRF.edgeWeight_le_edgeMax (F : PairwiseMRF V 𝒜 G) (u v : V) (x y : 𝒜) :
    F.edgeWeight u v x y ≤ F.edgeMax u v :=
  Finset.le_sup (f := fun xy : 𝒜 × 𝒜 ↦ F.edgeWeight u v xy.1 xy.2) (Finset.mem_univ (x, y))

theorem PairwiseMRF.edgeMax_symm (F : PairwiseMRF V 𝒜 G) (u v : V) :
    F.edgeMax v u = F.edgeMax u v := by
  apply le_antisymm
  · refine Finset.sup_le fun xy _ ↦ ?_
    rw [F.edgeWeight_symm]
    exact F.edgeWeight_le_edgeMax u v xy.2 xy.1
  · refine Finset.sup_le fun xy _ ↦ ?_
    rw [← F.edgeWeight_symm]
    exact F.edgeWeight_le_edgeMax v u xy.2 xy.1

/-- Normalized edge factor `A_{(u,v)}(x, y) / max A_{(u,v)}` in `[0, 1]` (set to `0` if
`max A_{(u,v)} = 0`). -/
noncomputable def PairwiseMRF.edgeFactor (F : PairwiseMRF V 𝒜 G) (u v : V) (x y : 𝒜) : ℝ≥0 :=
  if F.edgeMax u v = 0 then 0 else F.edgeWeight u v x y / F.edgeMax u v

theorem PairwiseMRF.edgeFactor_eq_div (F : PairwiseMRF V 𝒜 G) (u v : V) (x y : 𝒜) :
    F.edgeFactor u v x y =
      if F.edgeMax u v = 0 then 0 else F.edgeWeight u v x y / F.edgeMax u v := by
  rfl

theorem PairwiseMRF.edgeFactor_eq_one_of_edgeWeight_eq_max (F : PairwiseMRF V 𝒜 G)
    (u v : V) (x y : 𝒜) (hpos : 0 < F.edgeWeight u v x y)
    (hmax : ∀ a b : 𝒜, F.edgeWeight u v a b ≤ F.edgeWeight u v x y) :
    F.edgeFactor u v x y = 1 := by
  have heq : F.edgeMax u v = F.edgeWeight u v x y :=
    le_antisymm (Finset.sup_le fun ab _ ↦ hmax ab.1 ab.2) (F.edgeWeight_le_edgeMax u v x y)
  rw [edgeFactor, heq, ite_eq_right hpos.ne', div_self hpos.ne']

theorem PairwiseMRF.edgeFactor_le_one (F : PairwiseMRF V 𝒜 G) (u v : V) (x y : 𝒜) :
    F.edgeFactor u v x y ≤ 1 := by
  unfold edgeFactor
  split_ifs with h0
  · exact zero_le_one
  · exact div_le_one_of_le₀ (F.edgeWeight_le_edgeMax u v x y) zero_le

theorem PairwiseMRF.edgeFactor_symm (F : PairwiseMRF V 𝒜 G) (u v : V) (x y : 𝒜) :
    F.edgeFactor v u y x = F.edgeFactor u v x y := by
  unfold edgeFactor
  rw [F.edgeMax_symm, F.edgeWeight_symm]

/-- Edge acceptance probability on edge `(u, v)` from Algorithm 1 (Section 2.6, line 201),
treating any factor involving an inactive (`none`) vertex as `1`. -/
noncomputable def PairwiseMRF.edgeAcceptProb (F : PairwiseMRF V 𝒜 G) (u v : V)
    (xu xv : 𝒜) (pu pv : Option 𝒜) : ℝ≥0 :=
  match pu, pv with
  | none, none => 1
  | some su, none => F.edgeFactor u v su xv
  | none, some sv => F.edgeFactor u v xu sv
  | some su, some sv =>
    F.edgeFactor u v xu sv * F.edgeFactor u v su xv * F.edgeFactor u v su sv

theorem PairwiseMRF.edgeAcceptProb_none_none (F : PairwiseMRF V 𝒜 G) (u v : V) (xu xv : 𝒜) :
    F.edgeAcceptProb u v xu xv none none = 1 := by
  rfl

theorem PairwiseMRF.edgeAcceptProb_some_none (F : PairwiseMRF V 𝒜 G) (u v : V) (xu xv su : 𝒜) :
    F.edgeAcceptProb u v xu xv (some su) none = F.edgeFactor u v su xv := by
  rfl

theorem PairwiseMRF.edgeAcceptProb_none_some (F : PairwiseMRF V 𝒜 G) (u v : V) (xu xv sv : 𝒜) :
    F.edgeAcceptProb u v xu xv none (some sv) = F.edgeFactor u v xu sv := by
  rfl

theorem PairwiseMRF.edgeAcceptProb_some_some (F : PairwiseMRF V 𝒜 G) (u v : V)
    (xu xv su sv : 𝒜) :
    F.edgeAcceptProb u v xu xv (some su) (some sv) =
      F.edgeFactor u v xu sv * F.edgeFactor u v su xv * F.edgeFactor u v su sv := by
  rfl

theorem PairwiseMRF.edgeAcceptProb_le_one (F : PairwiseMRF V 𝒜 G) (u v : V)
    (xu xv : 𝒜) (pu pv : Option 𝒜) :
    F.edgeAcceptProb u v xu xv pu pv ≤ 1 := by
  cases pu with
  | none =>
    cases pv with
    | none => exact le_rfl
    | some sv => exact F.edgeFactor_le_one u v xu sv
  | some su =>
    cases pv with
    | none => exact F.edgeFactor_le_one u v su xv
    | some sv =>
      have h1 := F.edgeFactor_le_one u v xu sv
      have h2 := F.edgeFactor_le_one u v su xv
      have h3 := F.edgeFactor_le_one u v su sv
      unfold edgeAcceptProb
      calc
        F.edgeFactor u v xu sv * F.edgeFactor u v su xv * F.edgeFactor u v su sv
          ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h1 h2) h3
        _ = 1 := by norm_num

theorem PairwiseMRF.edgeAcceptProb_symm (F : PairwiseMRF V 𝒜 G) (u v : V)
    (xu xv : 𝒜) (pu pv : Option 𝒜) :
    F.edgeAcceptProb v u xv xu pv pu = F.edgeAcceptProb u v xu xv pu pv := by
  cases pu with
  | none =>
    cases pv with
    | none => rfl
    | some sv => exact F.edgeFactor_symm u v xu sv
  | some su =>
    cases pv with
    | none => exact F.edgeFactor_symm u v su xv
    | some sv =>
      simp only [edgeAcceptProb, F.edgeFactor_symm u v xu sv, F.edgeFactor_symm u v su xv,
        F.edgeFactor_symm u v su sv]
      ring

/-- Orientation-independent edge acceptance probability lifted to `e : Sym2 V`. -/
noncomputable def PairwiseMRF.edgeAcceptProbSym2 (F : PairwiseMRF V 𝒜 G)
    (X : V → 𝒜) (σ : V → Option 𝒜) (e : Sym2 V) : ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ F.edgeAcceptProb u v (X u) (X v) (σ u) (σ v),
    fun u v ↦ (F.edgeAcceptProb_symm u v (X u) (X v) (σ u) (σ v)).symm⟩ e

@[simp]
theorem PairwiseMRF.edgeAcceptProbSym2_mk (F : PairwiseMRF V 𝒜 G)
    (X : V → 𝒜) (σ : V → Option 𝒜) (u v : V) :
    F.edgeAcceptProbSym2 X σ s(u, v) = F.edgeAcceptProb u v (X u) (X v) (σ u) (σ v) := by
  rfl

theorem PairwiseMRF.edgeAcceptProbSym2_le_one (F : PairwiseMRF V 𝒜 G)
    (X : V → 𝒜) (σ : V → Option 𝒜) (e : Sym2 V) :
    F.edgeAcceptProbSym2 X σ e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v => exact F.edgeAcceptProb_le_one u v (X u) (X v) (σ u) (σ v)

/-- Vertex proposal distribution proportional to `b_v : 𝒜 → ℝ≥0`. -/
noncomputable def vertexProposalPMF (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) (v : V) : PMF 𝒜 :=
  PMF.normalize (fun a ↦ (F.vertexWeight v a : ℝ≥0∞))
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast (hb v).ne')
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_ne_top)

theorem vertexProposalPMF_apply (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) (v : V) (a : 𝒜) :
    vertexProposalPMF F hb v a =
      (F.vertexWeight v a : ℝ≥0∞) / (∑ x : 𝒜, F.vertexWeight v x : ℝ≥0∞) := by
  simp only [vertexProposalPMF, PMF.normalize_apply, tsum_fintype, div_eq_mul_inv]

/-- Per-vertex activation + proposal distribution on `Option 𝒜`: `none` with probability `1 - p`,
and `some c` with probability `p * b_v(c) / ∑_a b_v(a)`. -/
noncomputable def optProposalPMF (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) (p : ℝ≥0) (v : V) :
    PMF (Option 𝒜) :=
  (coinPMF p).bind fun act ↦
    if act then (vertexProposalPMF F hb v).map some else PMF.pure none

theorem optProposalPMF_none (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) {p : ℝ≥0} (hp : p ≤ 1) (v : V) :
    optProposalPMF F hb p v none = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  have h0 : ((vertexProposalPMF F hb v).map some) none = 0 := by
    simp [PMF.map_apply]
  simp only [optProposalPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, coinPMF_true hp,
    coinPMF_false hp, ite_true, Bool.false_eq_true, ite_false, h0, PMF.pure_apply, mul_zero,
    mul_one, zero_add]

theorem optProposalPMF_some (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) {p : ℝ≥0} (hp : p ≤ 1) (v : V) (c : 𝒜) :
    optProposalPMF F hb p v (some c) =
      (p : ℝ≥0∞) * ((F.vertexWeight v c : ℝ≥0∞) / (∑ x : 𝒜, F.vertexWeight v x : ℝ≥0∞)) := by
  simp only [optProposalPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, coinPMF_true hp,
    coinPMF_false hp, ite_true, Bool.false_eq_true, ite_false]
  have hnone : (PMF.pure (none : Option 𝒜)) (some c) = 0 :=
    PMF.pure_apply_of_ne _ _ (Option.some_ne_none c)
  rw [hnone, mul_zero, add_zero,
    Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective 𝒜),
    vertexProposalPMF_apply]

end EdgeAccept

section GeneralMH

variable {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜] {G : SimpleGraph V}

/-- Indicator of whether vertex `v` is active and every incident edge of `G` is accepted. -/
def isAcceptedVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Option 𝒜) (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) (v : V) : Bool :=
  (σ v).isSome &&
    decide (∀ w : V, (hw : G.Adj v w) →
      acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true)

/-- Deterministic update rule of Algorithm 1 (Section 2.6, line 204): an active vertex `v`
adopts its proposal `σ v` iff every incident edge is accepted. -/
def applyMHUpdate (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → 𝒜) (σ : V → Option 𝒜) (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) : V → 𝒜 :=
  fun v ↦
    match σ v with
    | none => X v
    | some c =>
      if ∀ w : V, (hw : G.Adj v w) →
          acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true then
        c
      else
        X v

omit [DecidableEq V] [Fintype 𝒜] in
theorem applyMHUpdate_apply_none (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → 𝒜) (σ : V → Option 𝒜) (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool)
    {v : V} (hv : σ v = none) :
    applyMHUpdate G X σ acc v = X v := by
  simp [applyMHUpdate, hv]

omit [DecidableEq V] [Fintype 𝒜] in
theorem applyMHUpdate_apply_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → 𝒜) (σ : V → Option 𝒜) (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool)
    {v : V} {c : 𝒜} (hv : σ v = some c) :
    applyMHUpdate G X σ acc v =
      if ∀ w : V, (hw : G.Adj v w) →
          acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true then
        c
      else
        X v := by
  simp [applyMHUpdate, hv]

/-- **Algorithm 1: Distributed Metropolis-Hastings** (Section 2.6, lines 194–207) as a
`Cslib.Probability.MarkovChain (V → 𝒜)`. -/
noncomputable def distributedMH [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) (p : ℝ≥0) :
    MarkovChain (V → 𝒜) where
  step X :=
    (Cslib.Probability.PMF.pi (optProposalPMF F hb p)).bind fun σ ↦
      (Cslib.Probability.PMF.pi fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
        coinPMF (F.edgeAcceptProbSym2 X σ e.1)).map (applyMHUpdate G X σ)

omit [DecidableEq V] in
theorem distributedMH_step [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) (p : ℝ≥0) (X : V → 𝒜) :
    (distributedMH F hb p).step X =
      (Cslib.Probability.PMF.pi (optProposalPMF F hb p)).bind fun σ ↦
        (Cslib.Probability.PMF.pi fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
          coinPMF (F.edgeAcceptProbSym2 X σ e.1)).map (applyMHUpdate G X σ) := by
  rfl

end GeneralMH

/-! ### Detailed Balance (Reversibility) and Stationarity of Algorithm 1 -/

private def swapProposal {V 𝒜 : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (X : V → 𝒜) (σ : V → Option 𝒜)
    (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) : V → Option 𝒜 :=
  fun v ↦ if isAcceptedVertex G σ acc v then some (X v) else σ v

private theorem isAcceptedVertex_swapProposal {V 𝒜 : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (X : V → 𝒜) (σ : V → Option 𝒜)
    (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) (v : V) :
    isAcceptedVertex G (swapProposal (G := G) X σ acc) acc v = isAcceptedVertex G σ acc v := by
  unfold swapProposal isAcceptedVertex
  cases hσ : σ v with
  | none => simp [hσ]
  | some c =>
    by_cases hall : ∀ w : V, (hw : G.Adj v w) →
        acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true
    · simp [hσ, eq_true hall]
    · simp [hσ, eq_false hall]

private theorem applyMHUpdate_swapProposal {V 𝒜 : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (X : V → 𝒜) (σ : V → Option 𝒜)
    (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) :
    applyMHUpdate G (applyMHUpdate G X σ acc) (swapProposal (G := G) X σ acc) acc = X := by
  funext v
  unfold applyMHUpdate swapProposal isAcceptedVertex
  cases hσ : σ v with
  | none => simp
  | some c =>
    by_cases hall : ∀ w : V, (hw : G.Adj v w) →
        acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true
    · simp [eq_true hall]
    · simp [eq_false hall]

private theorem swapProposal_involutive {V 𝒜 : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (X : V → 𝒜) (σ : V → Option 𝒜)
    (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) :
    swapProposal (G := G) (applyMHUpdate G X σ acc) (swapProposal (G := G) X σ acc) acc = σ := by
  funext v
  have hacc := isAcceptedVertex_swapProposal (G := G) X σ acc v
  change (if isAcceptedVertex G (swapProposal (G := G) X σ acc) acc v then
      some (applyMHUpdate G X σ acc v) else swapProposal (G := G) X σ acc v) = σ v
  rw [hacc]
  unfold swapProposal isAcceptedVertex applyMHUpdate
  cases hσ : σ v with
  | none => simp
  | some c =>
    by_cases hall : ∀ w : V, (hw : G.Adj v w) →
        acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true
    · simp [eq_true hall]
    · simp [eq_false hall]

private theorem edgeFactor_mul_balance {V 𝒜 : Type*} [Fintype 𝒜] {G : SimpleGraph V}
    (F : PairwiseMRF V 𝒜 G) (u v : V)
    (xu xv : 𝒜) (pu pv : Option 𝒜) (accU accV : Bool) (b : Bool)
    (hb_false : b = false → accU = false ∧ accV = false) :
    let yu := if accU then pu.getD xu else xu
    let yv := if accV then pv.getD xv else xv
    let pu' := if accU then some xu else pu
    let pv' := if accV then some xv else pv
    (accU = true → pu.isSome = true) →
    (accV = true → pv.isSome = true) →
    (F.edgeWeight u v xu xv : ℝ≥0∞) * coinPMF (F.edgeAcceptProb u v xu xv pu pv) b =
      (F.edgeWeight u v yu yv : ℝ≥0∞) * coinPMF (F.edgeAcceptProb u v yu yv pu' pv') b := by
  intro yu yv pu' pv' hpu hpv
  cases b with
  | false =>
    rcases hb_false rfl with ⟨hu, hv⟩
    simp [yu, yv, pu', pv', hu, hv]
  | true =>
    rw [coinPMF_true (F.edgeAcceptProb_le_one u v xu xv pu pv),
      coinPMF_true (F.edgeAcceptProb_le_one u v yu yv pu' pv')]
    by_cases hM : F.edgeMax u v = 0
    · have h0 : ∀ x y, F.edgeWeight u v x y = 0 := fun x y ↦
        le_antisymm ((F.edgeWeight_le_edgeMax u v x y).trans hM.le) zero_le
      simp [h0]
    · cases accU with
      | false =>
        cases accV with
        | false => simp [yu, yv, pu', pv']
        | true =>
          rcases Option.isSome_iff_exists.mp (hpv rfl) with ⟨sv, hsv⟩
          cases pu with
          | none =>
            simp only [yu, yv, pu', pv', hsv, Option.getD_some, Bool.false_eq_true, ite_false,
              ite_true, PairwiseMRF.edgeAcceptProb, PairwiseMRF.edgeFactor, ite_eq_right hM]
            norm_cast
            ring
          | some su =>
            simp only [yu, yv, pu', pv', hsv, Option.getD_some, Bool.false_eq_true, ite_false,
              ite_true, PairwiseMRF.edgeAcceptProb, PairwiseMRF.edgeFactor, ite_eq_right hM]
            norm_cast
            ring
      | true =>
        rcases Option.isSome_iff_exists.mp (hpu rfl) with ⟨su, hsu⟩
        cases accV with
        | false =>
          cases pv with
          | none =>
            simp only [yu, yv, pu', pv', hsu, Option.getD_some, Bool.false_eq_true, ite_false,
              ite_true, PairwiseMRF.edgeAcceptProb, PairwiseMRF.edgeFactor, ite_eq_right hM]
            norm_cast
            ring
          | some sv =>
            simp only [yu, yv, pu', pv', hsu, Option.getD_some, Bool.false_eq_true, ite_false,
              ite_true, PairwiseMRF.edgeAcceptProb, PairwiseMRF.edgeFactor, ite_eq_right hM]
            norm_cast
            ring
        | true =>
          rcases Option.isSome_iff_exists.mp (hpv rfl) with ⟨sv, hsv⟩
          simp only [yu, yv, pu', pv', hsu, hsv, Option.getD_some, ite_true,
            PairwiseMRF.edgeAcceptProb, PairwiseMRF.edgeFactor, ite_eq_right hM]
          norm_cast
          ring

private theorem detailedBalance_weight {V 𝒜 : Type*} [Fintype V] [Fintype 𝒜] {G : SimpleGraph V}
    [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) {p : ℝ≥0} (hp : p ≤ 1)
    (X : V → 𝒜) (σ : V → Option 𝒜) (acc : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) :
    let Y := applyMHUpdate G X σ acc
    let σ' := swapProposal (G := G) X σ acc
    (F.configWeight X : ℝ≥0∞) *
        (Cslib.Probability.PMF.pi (optProposalPMF F hb p) σ *
         Cslib.Probability.PMF.pi (fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
           coinPMF (F.edgeAcceptProbSym2 X σ e.1)) acc) =
      (F.configWeight Y : ℝ≥0∞) *
        (Cslib.Probability.PMF.pi (optProposalPMF F hb p) σ' *
         Cslib.Probability.PMF.pi (fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
           coinPMF (F.edgeAcceptProbSym2 Y σ' e.1)) acc) := by
  intro Y σ'
  simp only [PairwiseMRF.configWeight_eq_prod, Cslib.Probability.PMF.pi_apply, ENNReal.coe_mul]
  have hcoeV : ∀ (f : V → ℝ≥0), ((∏ v : V, f v : ℝ≥0) : ℝ≥0∞) = ∏ v : V, (f v : ℝ≥0∞) :=
    fun f ↦ map_prod ENNReal.ofNNRealHom f Finset.univ
  have hcoeE : ∀ (f : Sym2 V → ℝ≥0),
      ((∏ e ∈ G.edgeFinset, f e : ℝ≥0) : ℝ≥0∞) = ∏ e ∈ G.edgeFinset, (f e : ℝ≥0∞) :=
    fun f ↦ map_prod ENNReal.ofNNRealHom f G.edgeFinset
  rw [hcoeV, hcoeV, hcoeE, hcoeE]
  have hv :
      (∏ v : V, (F.vertexWeight v (X v) : ℝ≥0∞)) *
          (∏ v : V, optProposalPMF F hb p v (σ v)) =
        (∏ v : V, (F.vertexWeight v (Y v) : ℝ≥0∞)) *
          (∏ v : V, optProposalPMF F hb p v (σ' v)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hacc : isAcceptedVertex G σ acc v = true
    · have hsome : (σ v).isSome = true := (Bool.and_eq_true_iff.mp hacc).1
      have hall : ∀ w : V, (hw : G.Adj v w) →
          acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hacc).2
      rcases Option.isSome_iff_exists.mp hsome with ⟨c, hc⟩
      have hYv : Y v = c := by
        unfold Y applyMHUpdate
        rw [hc]
        simp [eq_true hall]
      have hσ'v : σ' v = some (X v) := by simp [σ', swapProposal, hacc]
      rw [hc, hYv, hσ'v, optProposalPMF_some F hb hp, optProposalPMF_some F hb hp]
      rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc, ← mul_div_assoc]
      congr 1
      ring
    · have hf : isAcceptedVertex G σ acc v = false := Bool.eq_false_iff.mpr hacc
      have hσ'v : σ' v = σ v := by simp [σ', swapProposal, hf]
      have hYv : Y v = X v := by
        unfold Y applyMHUpdate
        cases hc : σ v with
        | none => rfl
        | some c =>
          have hnot : ¬∀ w : V, (hw : G.Adj v w) →
              acc ⟨s(v, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩ = true := by
            intro hall
            apply hacc
            simp only [isAcceptedVertex, hc, Option.isSome_some, Bool.true_and,
              decide_eq_true_eq]
            exact hall
          dsimp only
          exact ite_eq_right fun hall ↦ absurd hall hnot
      rw [hYv, hσ'v]
  have he :
      (∏ e ∈ G.edgeFinset, (F.edgePotential X e : ℝ≥0∞)) *
          (∏ e : {e : Sym2 V // e ∈ G.edgeFinset},
            coinPMF (F.edgeAcceptProbSym2 X σ e.1) (acc e)) =
        (∏ e ∈ G.edgeFinset, (F.edgePotential Y e : ℝ≥0∞)) *
          (∏ e : {e : Sym2 V // e ∈ G.edgeFinset},
            coinPMF (F.edgeAcceptProbSym2 Y σ' e.1) (acc e)) := by
    rw [← Finset.prod_coe_sort G.edgeFinset (fun e ↦ (F.edgePotential X e : ℝ≥0∞)),
      ← Finset.prod_coe_sort G.edgeFinset (fun e ↦ (F.edgePotential Y e : ℝ≥0∞)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e, hemem⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp hemem)
      have hvu : G.Adj v u := huv.symm
      have hb_false : acc ⟨s(u, v), hemem⟩ = false →
          isAcceptedVertex G σ acc u = false ∧ isAcceptedVertex G σ acc v = false := by
        intro hf
        constructor
        · by_contra hu
          have hut : isAcceptedVertex G σ acc u = true := Bool.eq_true_of_not_eq_false hu
          have haccu := (of_decide_eq_true (Bool.and_eq_true_iff.mp hut).2) v huv
          simp_all
        · by_contra hv'
          have hvt : isAcceptedVertex G σ acc v = true := Bool.eq_true_of_not_eq_false hv'
          have haccvu := (of_decide_eq_true (Bool.and_eq_true_iff.mp hvt).2) u hvu
          have hsym : (⟨s(v, u), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvu)⟩ :
              {e : Sym2 V // e ∈ G.edgeFinset}) = ⟨s(u, v), hemem⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hsym] at haccvu
          simp_all
      have hYu : Y u = if isAcceptedVertex G σ acc u then (σ u).getD (X u) else X u := by
        unfold Y applyMHUpdate isAcceptedVertex
        cases hc : σ u with
        | none => simp
        | some c =>
          dsimp only
          split_ifs with h1 h2 <;> simp_all
      have hYv : Y v = if isAcceptedVertex G σ acc v then (σ v).getD (X v) else X v := by
        unfold Y applyMHUpdate isAcceptedVertex
        cases hc : σ v with
        | none => simp
        | some c =>
          dsimp only
          split_ifs with h1 h2 <;> simp_all
      have hbal := edgeFactor_mul_balance F u v (X u) (X v) (σ u) (σ v)
        (isAcceptedVertex G σ acc u) (isAcceptedVertex G σ acc v)
        (acc ⟨s(u, v), hemem⟩) hb_false
        (fun h ↦ (Bool.and_eq_true_iff.mp h).1)
        (fun h ↦ (Bool.and_eq_true_iff.mp h).1)
      simpa only [PairwiseMRF.edgePotential_mk, PairwiseMRF.edgeAcceptProbSym2_mk, hYu, hYv,
        σ', swapProposal] using hbal
  calc
    (∏ v : V, (F.vertexWeight v (X v) : ℝ≥0∞)) *
        (∏ e ∈ G.edgeFinset, (F.edgePotential X e : ℝ≥0∞)) *
        ((∏ v : V, optProposalPMF F hb p v (σ v)) *
          ∏ e : {e : Sym2 V // e ∈ G.edgeFinset},
            coinPMF (F.edgeAcceptProbSym2 X σ e.1) (acc e))
      = ((∏ v : V, (F.vertexWeight v (X v) : ℝ≥0∞)) *
          (∏ v : V, optProposalPMF F hb p v (σ v))) *
        ((∏ e ∈ G.edgeFinset, (F.edgePotential X e : ℝ≥0∞)) *
          (∏ e : {e : Sym2 V // e ∈ G.edgeFinset},
            coinPMF (F.edgeAcceptProbSym2 X σ e.1) (acc e))) := by ring
    _ = ((∏ v : V, (F.vertexWeight v (Y v) : ℝ≥0∞)) *
          (∏ v : V, optProposalPMF F hb p v (σ' v))) *
        ((∏ e ∈ G.edgeFinset, (F.edgePotential Y e : ℝ≥0∞)) *
          (∏ e : {e : Sym2 V // e ∈ G.edgeFinset},
            coinPMF (F.edgeAcceptProbSym2 Y σ' e.1) (acc e))) := by rw [hv, he]
    _ = _ := by ring

section GeneralMHReversible

variable {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜] {G : SimpleGraph V}

/-- **Detailed balance (reversibility) of Distributed Metropolis-Hastings**: Algorithm 1 is
reversible with respect to `F.pmf hZ` for every pairwise Markov random field `F`. -/
theorem isReversible_distributedMH [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) {p : ℝ≥0} (hp : p ≤ 1)
    (hZ : 0 < F.partitionFunction) :
    (distributedMH F hb p).IsReversible (F.pmf hZ) := by
  classical
  intro X Y
  rw [F.pmf_apply, F.pmf_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [mul_right_comm, mul_right_comm (F.configWeight Y : ℝ≥0∞)]
  congr 1
  have hexpand : ∀ A B : V → 𝒜,
      (F.configWeight A : ℝ≥0∞) * distributedMH F hb p A B =
        ∑ pσ ∈ Finset.univ.filter (fun pσ : (V → Option 𝒜) ×
            ({e : Sym2 V // e ∈ G.edgeFinset} → Bool) ↦ B = applyMHUpdate G A pσ.1 pσ.2),
          (F.configWeight A : ℝ≥0∞) *
            (Cslib.Probability.PMF.pi (optProposalPMF F hb p) pσ.1 *
              Cslib.Probability.PMF.pi (fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
                coinPMF (F.edgeAcceptProbSym2 A pσ.1 e.1)) pσ.2) := by
    intro A B
    change (F.configWeight A : ℝ≥0∞) *
      (((Cslib.Probability.PMF.pi (optProposalPMF F hb p)).bind fun σ ↦
        (Cslib.Probability.PMF.pi fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
          coinPMF (F.edgeAcceptProbSym2 A σ e.1)).map (applyMHUpdate G A σ)) B) = _
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun acc _ ↦ ?_
    split_ifs <;> ring
  rw [hexpand X Y, hexpand Y X]
  refine Finset.sum_nbij'
    (fun pσ ↦ (swapProposal (G := G) X pσ.1 pσ.2, pσ.2))
    (fun pσ ↦ (swapProposal (G := G) Y pσ.1 pσ.2, pσ.2)) ?_ ?_ ?_ ?_ ?_
  · intro pσ hpσ
    have hY : Y = applyMHUpdate G X pσ.1 pσ.2 := (Finset.mem_filter.mp hpσ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hY]
    exact (applyMHUpdate_swapProposal X pσ.1 pσ.2).symm
  · intro pσ hpσ
    have hX : X = applyMHUpdate G Y pσ.1 pσ.2 := (Finset.mem_filter.mp hpσ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hX]
    exact (applyMHUpdate_swapProposal Y pσ.1 pσ.2).symm
  · intro pσ hpσ
    have hY : Y = applyMHUpdate G X pσ.1 pσ.2 := (Finset.mem_filter.mp hpσ).2
    exact Prod.ext (hY ▸ swapProposal_involutive X pσ.1 pσ.2) rfl
  · intro pσ hpσ
    have hX : X = applyMHUpdate G Y pσ.1 pσ.2 := (Finset.mem_filter.mp hpσ).2
    exact Prod.ext (hX ▸ swapProposal_involutive Y pσ.1 pσ.2) rfl
  · intro pσ hpσ
    have hY : Y = applyMHUpdate G X pσ.1 pσ.2 := (Finset.mem_filter.mp hpσ).2
    simpa only [← hY] using detailedBalance_weight F hb hp X pσ.1 pσ.2

/-- **Stationarity of Distributed Metropolis-Hastings**: `F.pmf hZ` is stationary for Algorithm 1
for every pairwise Markov random field `F`. -/
theorem isStationary_distributedMH [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (hb : ∀ v, 0 < ∑ a : 𝒜, F.vertexWeight v a) {p : ℝ≥0} (hp : p ≤ 1)
    (hZ : 0 < F.partitionFunction) :
    (distributedMH F hb p).IsStationary (F.pmf hZ) :=
  (isReversible_distributedMH F hb hp hZ).isStationary

end GeneralMHReversible

/-! ### Hardcore Model Specialization -/

section HardcoreMH

variable {V : Type*}

theorem hardcore_vertexWeight_pos (G : SimpleGraph V) (lam : ℝ≥0) (v : V) :
    0 < ∑ a : Bool, (hardcoreMRF G lam).vertexWeight v a := by
  simp only [Fintype.sum_bool, hardcoreMRF_vertexWeight, ite_true, Bool.false_eq_true, ite_false]
  positivity

/-- The Distributed Metropolis-Hastings Markov chain for the hardcore model at fugacity `lam`
and activation probability `p`. -/
noncomputable def hardcoreMH [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam p : ℝ≥0) : MarkovChain (V → Bool) :=
  distributedMH (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p

/-- Rewrite `hardcoreMH` as `distributedMH` applied to `hardcoreMRF`. -/
theorem hardcoreMH_eq_distributedMH [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam p : ℝ≥0) :
    hardcoreMH G lam p = distributedMH (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p := by
  rfl

/-- The hardcore pairwise MRF distribution is stationary for `hardcoreMH`. -/
theorem isStationary_hardcoreMH [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1)
    (hZ : 0 < (hardcoreMRF G lam).partitionFunction) :
    (hardcoreMH G lam p).IsStationary ((hardcoreMRF G lam).pmf hZ) :=
  isStationary_distributedMH (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) hp hZ

/-- Deterministic edge acceptance predicate for the hardcore model: edge `{u, v}` is accepted iff
none of the pairs `(X u, σ v)`, `(σ u, X v)`, `(σ u, σ v)` (restricted to active vertices) equals
`(true, true)`. -/
@[expose] def hardcoreEdgeAccept (X : V → Bool) (σ : V → Option Bool) (u v : V) : Bool :=
  match σ u, σ v with
  | none, none => true
  | some su, none => !(su && X v)
  | none, some sv => !(X u && sv)
  | some su, some sv => !(X u && sv) && !(su && X v) && !(su && sv)

/-- Flag characterization of `hardcoreEdgeAccept`: depends only on `(X u, X v)` and whether
`σ u = some true`, `σ v = some true`. -/
theorem hardcoreEdgeAccept_eq_flag (X : V → Bool) (σ : V → Option Bool) (u v : V) :
    hardcoreEdgeAccept X σ u v =
      (!(X u && decide (σ v = some true)) && !(decide (σ u = some true) && X v) &&
        !(decide (σ u = some true) && decide (σ v = some true))) := by
  unfold hardcoreEdgeAccept
  cases σ u with
  | none =>
    cases σ v with
    | none => simp
    | some sv => cases sv <;> cases X u <;> simp
  | some su =>
    cases σ v with
    | none => cases su <;> cases X v <;> simp
    | some sv => cases su <;> cases sv <;> cases X u <;> cases X v <;> simp

/-- Deterministic update rule for one step of the hardcore Distributed Metropolis-Hastings chain
given vertex activation/proposals `σ : V → Option Bool`. -/
@[expose] def hardcoreDetUpdate [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Bool) (σ : V → Option Bool) : V → Bool :=
  fun v ↦
    match σ v with
    | none => X v
    | some c =>
      if ∀ w : V, G.Adj v w → hardcoreEdgeAccept X σ v w = true then c else X v

/-- An inactive vertex retains its label under `hardcoreDetUpdate`. -/
theorem hardcoreDetUpdate_none [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Bool) (σ : V → Option Bool) {v : V} (hσ : σ v = none) :
    hardcoreDetUpdate G X σ v = X v := by
  simp [hardcoreDetUpdate, hσ]

/-- An active vertex proposing `c` updates to `c` under `hardcoreDetUpdate` iff all incident edges
are accepted. -/
theorem hardcoreDetUpdate_some [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Bool) (σ : V → Option Bool) {v : V} {c : Bool} (hσ : σ v = some c) :
    hardcoreDetUpdate G X σ v =
      if ∀ w : V, G.Adj v w → hardcoreEdgeAccept X σ v w = true then c else X v := by
  simp [hardcoreDetUpdate, hσ]

theorem hardcoreMRF_edgeMax (G : SimpleGraph V) (lam : ℝ≥0) (u v : V) :
    (hardcoreMRF G lam).edgeMax u v = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun xy _ ↦ ?_
    cases xy.1 <;> cases xy.2 <;> simp [hardcoreMRF_edgeWeight]
  · exact le_trans (by simp [hardcoreMRF_edgeWeight])
      ((hardcoreMRF G lam).edgeWeight_le_edgeMax u v false false)

theorem hardcoreMRF_edgeAcceptProb_eq (G : SimpleGraph V) (lam : ℝ≥0)
    (X : V → Bool) (σ : V → Option Bool) (u v : V) :
    (hardcoreMRF G lam).edgeAcceptProb u v (X u) (X v) (σ u) (σ v) =
      if hardcoreEdgeAccept X σ u v then 1 else 0 := by
  unfold PairwiseMRF.edgeAcceptProb PairwiseMRF.edgeFactor hardcoreEdgeAccept
  rw [hardcoreMRF_edgeMax]
  simp only [one_ne_zero, ite_false, div_one, hardcoreMRF_edgeWeight]
  cases X u <;> cases X v <;> cases σ u with
  | none => cases σ v with | none => simp | some sv => cases sv <;> simp
  | some su =>
    cases σ v with
    | none => cases su <;> simp
    | some sv => cases su <;> cases sv <;> simp

theorem hardcoreEdgeAccept_symm (X : V → Bool) (σ : V → Option Bool) (u v : V) :
    hardcoreEdgeAccept X σ v u = hardcoreEdgeAccept X σ u v := by
  unfold hardcoreEdgeAccept
  cases X u <;> cases X v <;> cases σ u with
  | none => cases σ v with | none => rfl | some sv => cases sv <;> rfl
  | some su =>
    cases σ v with
    | none => cases su <;> rfl
    | some sv => cases su <;> cases sv <;> rfl

/-- Orientation-independent deterministic hardcore edge acceptance on `e : Sym2 V`. -/
def hardcoreEdgeAcceptSym2 (X : V → Bool) (σ : V → Option Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨hardcoreEdgeAccept X σ, fun u v ↦ (hardcoreEdgeAccept_symm X σ u v).symm⟩ e

/-- Because every edge acceptance probability in the hardcore model is `0` or `1`, one step of
`hardcoreMH` is deterministically determined by the vertex proposals `σ`. -/
theorem hardcoreMH_eq_map_detUpdate [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam p : ℝ≥0) (X : V → Bool) :
    hardcoreMH G lam p X =
      (Cslib.Probability.PMF.pi (optProposalPMF (hardcoreMRF G lam)
        (hardcore_vertexWeight_pos G lam) p)).map (hardcoreDetUpdate G X) := by
  classical
  unfold hardcoreMH distributedMH
  dsimp only
  change (Cslib.Probability.PMF.pi _).bind _ =
    (Cslib.Probability.PMF.pi _).bind (fun σ ↦ PMF.pure (hardcoreDetUpdate G X σ))
  congr 1
  funext σ
  have hpi :
      Cslib.Probability.PMF.pi (fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
        coinPMF ((hardcoreMRF G lam).edgeAcceptProbSym2 X σ e.1)) =
        PMF.pure (fun e : {e : Sym2 V // e ∈ G.edgeFinset} ↦
          hardcoreEdgeAcceptSym2 X σ e.1) := by
    have heq : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
        coinPMF ((hardcoreMRF G lam).edgeAcceptProbSym2 X σ e.1) =
          PMF.pure (hardcoreEdgeAcceptSym2 X σ e.1) := by
      rintro ⟨e, _⟩
      induction e using Sym2.ind with
      | _ u v =>
        apply Cslib.Probability.PMF.ext_bool
        rw [PairwiseMRF.edgeAcceptProbSym2_mk, hardcoreMRF_edgeAcceptProb_eq]
        change coinPMF (if hardcoreEdgeAccept X σ u v then 1 else 0) true =
          PMF.pure (hardcoreEdgeAccept X σ u v) true
        cases hardcoreEdgeAccept X σ u v with
        | false => simp [coinPMF_true zero_le]
        | true => simp [coinPMF_true le_rfl]
    ext acc
    rw [Cslib.Probability.PMF.pi_apply]
    simp_rw [heq]
    by_cases hacc : acc = fun e ↦ hardcoreEdgeAcceptSym2 X σ e.1
    · subst hacc; simp
    · rw [PMF.pure_apply_of_ne _ _ hacc]
      have hex : ∃ e, acc e ≠ hardcoreEdgeAcceptSym2 X σ e.1 := by
        by_contra hall; push Not at hall; exact hacc (funext hall)
      rcases hex with ⟨e, he⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e) (PMF.pure_apply_of_ne _ _ he)
  rw [hpi, PMF.pure_map]
  congr 1
  funext v
  unfold applyMHUpdate hardcoreDetUpdate
  cases σ v with
  | none => rfl
  | some c => rfl

/-- `hardcoreDetUpdate` preserves the set of independent-set labelings `indepLabelings G`. -/
theorem hardcoreDetUpdate_mem_indepLabelings [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : V → Bool} (hX : X ∈ indepLabelings G) (σ : V → Option Bool) :
    hardcoreDetUpdate G X σ ∈ indepLabelings G := by
  rw [mem_indepLabelings_iff_adj]
  intro u v huv hu hv
  have hXind := (mem_indepLabelings_iff_adj G X).mp hX u v huv
  unfold hardcoreDetUpdate at hu hv
  cases hsu : σ u with
  | none =>
    simp only [hsu] at hu
    cases hsv : σ v with
    | none => simp only [hsv] at hv; exact hXind hu hv
    | some sv =>
      simp only [hsv] at hv
      split_ifs at hv with hall
      · have hacc := hall u huv.symm
        simp [hardcoreEdgeAccept, hsu, hsv, hu, hv] at hacc
      · exact hXind hu hv
  | some su =>
    simp only [hsu] at hu
    cases hsv : σ v with
    | none =>
      simp only [hsv] at hv
      split_ifs at hu with hall
      · have hacc := hall v huv
        simp [hardcoreEdgeAccept, hsu, hsv, hu, hv] at hacc
      · exact hXind hu hv
    | some sv =>
      simp only [hsv] at hv
      split_ifs at hu with hallu <;> split_ifs at hv with hallv
      · have hacc := hallu v huv
        simp [hardcoreEdgeAccept, hsu, hsv, hu, hv] at hacc
      · have hacc := hallu v huv
        simp [hardcoreEdgeAccept, hsu, hsv, hu, hv] at hacc
      · have hacc := hallv u huv.symm
        simp [hardcoreEdgeAccept, hsu, hsv, hu, hv] at hacc
      · exact hXind hu hv

theorem hardcoreMH_support_subset_indepLabelings [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam p : ℝ≥0) {X : V → Bool} (hX : X ∈ indepLabelings G) :
    (hardcoreMH G lam p X).support ⊆ (indepLabelings G : Set (V → Bool)) := by
  intro Y hY
  rw [hardcoreMH_eq_map_detUpdate, PMF.mem_support_map_iff] at hY
  rcases hY with ⟨σ, _, rfl⟩
  exact hardcoreDetUpdate_mem_indepLabelings G hX σ

theorem optProposalPMF_hardcore_some_true (G : SimpleGraph V) (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1)
    (v : V) :
    optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p v (some true) =
      (p : ℝ≥0∞) * ((lam : ℝ≥0∞) / ((lam + 1 : ℝ≥0) : ℝ≥0∞)) := by
  rw [optProposalPMF_some _ _ hp]
  simp [hardcoreMRF_vertexWeight]

theorem optProposalPMF_hardcore_none (G : SimpleGraph V) (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1)
    (v : V) :
    optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p v none =
      ((1 - p : ℝ≥0) : ℝ≥0∞) :=
  optProposalPMF_none _ _ hp v

end HardcoreMH

/-! ### Potts Model Specialization and Appendix A Three-Coin Representation -/

section PottsMH

variable {V : Type*}

theorem potts_vertexWeight_pos (G : SimpleGraph V) (q : ℕ) [NeZero q] (lam : ℝ≥0) (v : V) :
    0 < ∑ a : Fin q, (pottsMRF G q lam).vertexWeight v a := by
  simp only [pottsMRF_vertexWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact_mod_cast NeZero.pos q

/-- The Distributed Metropolis-Hastings Markov chain for the Potts model with `q ≥ 1` colors,
edge parameter `lam = exp(-β)`, and activation probability `p`. -/
noncomputable def pottsMH [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) [NeZero q] (lam p : ℝ≥0) : MarkovChain (V → Fin q) :=
  distributedMH (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p

/-- Rewrite `pottsMH` as `distributedMH` applied to `pottsMRF`. -/
theorem pottsMH_eq_distributedMH [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] (lam p : ℝ≥0) :
    pottsMH G q lam p = distributedMH (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p := by
  rfl

/-- The Potts pairwise MRF distribution is stationary for `pottsMH`. -/
theorem isStationary_pottsMH [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) [NeZero q] (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1)
    (hZ : 0 < (pottsMRF G q lam).partitionFunction) :
    (pottsMH G q lam p).IsStationary ((pottsMRF G q lam).pmf hZ) :=
  isStationary_distributedMH (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) hp hZ

theorem pottsMRF_edgeMax_of_le_one (G : SimpleGraph V) {q : ℕ} (hq : 2 ≤ q)
    {lam : ℝ≥0} (hlam : lam ≤ 1) (u v : V) :
    (pottsMRF G q lam).edgeMax u v = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun xy _ ↦ ?_
    simp only [pottsMRF_edgeWeight]
    split_ifs
    · exact hlam
    · exact le_rfl
  · let x₀ : Fin q := ⟨0, by omega⟩
    let x₁ : Fin q := ⟨1, by omega⟩
    have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
    have hle := (pottsMRF G q lam).edgeWeight_le_edgeMax u v x₀ x₁
    simpa [pottsMRF_edgeWeight, hne] using hle

/-- Appendix A three-coin edge acceptance predicate (lines 299–304):
`dirC (u, v)` is coin 1 for `(u, v)` (coin 2 for `(v, u)`), and `symC s(u, v)` is coin 3. -/
@[expose] def pottsCoinEdgeAccept {q : ℕ} (X : V → Fin q) (σ : V → Option (Fin q))
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) (u v : V) : Bool :=
  (match σ v with | none => true | some sv => decide (X u ≠ sv) || dirC (u, v)) &&
  (match σ u with | none => true | some su => decide (X v ≠ su) || dirC (v, u)) &&
  (match σ u, σ v with | some su, some sv => decide (su ≠ sv) || symC s(u, v) | _, _ => true)

theorem pottsCoinEdgeAccept_symm {q : ℕ} (X : V → Fin q) (σ : V → Option (Fin q))
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) (u v : V) :
    pottsCoinEdgeAccept X σ dirC symC v u = pottsCoinEdgeAccept X σ dirC symC u v := by
  unfold pottsCoinEdgeAccept
  rw [Sym2.eq_swap]
  cases σ u with
  | none =>
    cases σ v with
    | none => rfl
    | some sv => simp
  | some su =>
    cases σ v with
    | none => simp
    | some sv =>
      dsimp only
      have hne : decide (sv ≠ su) = decide (su ≠ sv) := by
        by_cases h : su = sv <;> simp [h, Ne.symm]
      rw [hne]
      cases decide (X u ≠ sv) || dirC (u, v) <;>
        cases decide (X v ≠ su) || dirC (v, u) <;>
        cases decide (su ≠ sv) || symC s(u, v) <;> rfl

/-- Congruence of `pottsCoinEdgeAccept` from equality of its three coin-guarded edge clauses. -/
theorem pottsCoinEdgeAccept_congr {q : ℕ} {X Y : V → Fin q} {σ₁ σ₂ : V → Option (Fin q)}
    {dirC : V × V → Bool} {symC : Sym2 V → Bool} {u v : V}
    (hc1 : (match σ₁ v with | none => true | some sv => decide (X u ≠ sv) || dirC (u, v)) =
      (match σ₂ v with | none => true | some sv => decide (Y u ≠ sv) || dirC (u, v)))
    (hc2 : (match σ₁ u with | none => true | some su => decide (X v ≠ su) || dirC (v, u)) =
      (match σ₂ u with | none => true | some su => decide (Y v ≠ su) || dirC (v, u)))
    (hc3 :
      (match σ₁ u, σ₁ v with
        | some su, some sv => decide (su ≠ sv) || symC s(u, v) | _, _ => true) =
      (match σ₂ u, σ₂ v with
        | some su, some sv => decide (su ≠ sv) || symC s(u, v) | _, _ => true)) :
    pottsCoinEdgeAccept X σ₁ dirC symC u v = pottsCoinEdgeAccept Y σ₂ dirC symC u v := by
  unfold pottsCoinEdgeAccept
  exact congrArg₂ (· && ·) (congrArg₂ (· && ·) hc1 hc2) hc3

/-- If vertex `u` proposes `X w` and directed coin `dirC (w, u)` is `false`, edge `(u, w)` is
rejected in the three-coin Potts view. -/
theorem pottsCoinEdgeAccept_eq_false_of_dir {q : ℕ} {X : V → Fin q} {σ : V → Option (Fin q)}
    {dirC : V × V → Bool} {symC : Sym2 V → Bool} {u w : V}
    (hσu : σ u = some (X w)) (hdir : dirC (w, u) = false) :
    pottsCoinEdgeAccept X σ dirC symC u w = false := by
  unfold pottsCoinEdgeAccept
  simp [hσu, hdir]

/-- If both endpoints propose the same color `c` and symmetric coin `symC s(u, w)` is `false`,
edge `(u, w)` is rejected in the three-coin Potts view. -/
theorem pottsCoinEdgeAccept_eq_false_of_sym {q : ℕ} {X : V → Fin q} {σ : V → Option (Fin q)}
    {dirC : V × V → Bool} {symC : Sym2 V → Bool} {u w : V} {c : Fin q}
    (hσu : σ u = some c) (hσw : σ w = some c) (hsym : symC s(u, w) = false) :
    pottsCoinEdgeAccept X σ dirC symC u w = false := by
  unfold pottsCoinEdgeAccept
  simp [hσu, hσw, hsym]

/-- If `u` proposes `c ≠ X w` and `σ w ∉ {some (X u), some c}`, then edge `(u, w)` is accepted
unconditionally in the three-coin Potts view. -/
theorem pottsCoinEdgeAccept_eq_true_of_ne {q : ℕ} {X : V → Fin q} {σ : V → Option (Fin q)}
    {dirC : V × V → Bool} {symC : Sym2 V → Bool} {u w : V} {c : Fin q}
    (hσu : σ u = some c) (hXc : X w ≠ c) (hn1 : σ w ≠ some (X u)) (hn3 : σ w ≠ some c) :
    pottsCoinEdgeAccept X σ dirC symC u w = true := by
  unfold pottsCoinEdgeAccept
  rw [hσu]
  cases hsw : σ w with
  | none => simp [hXc]
  | some sw =>
    have h1 : X u ≠ sw := fun h ↦ hn1 (hsw.trans (congrArg some h.symm))
    have h3 : c ≠ sw := fun h ↦ hn3 (hsw.trans (congrArg some h.symm))
    simp [h1, hXc, h3]

/-- Deterministic vertex update rule under the Appendix A three-coin view of the Potts chain. -/
@[expose] def pottsCoinUpdate [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (X : V → Fin q) (σ : V → Option (Fin q))
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) : V → Fin q :=
  fun v ↦
    match σ v with
    | none => X v
    | some c =>
      if ∀ w : V, G.Adj v w → pottsCoinEdgeAccept X σ dirC symC v w = true then c else X v

/-- An inactive vertex retains its label under `pottsCoinUpdate`. -/
theorem pottsCoinUpdate_none [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (X : V → Fin q) (σ : V → Option (Fin q)) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    {v : V} (hσ : σ v = none) :
    pottsCoinUpdate G X σ dirC symC v = X v := by
  simp [pottsCoinUpdate, hσ]

/-- An active vertex proposing `c` updates to `c` under `pottsCoinUpdate` iff all incident edges
are accepted. -/
theorem pottsCoinUpdate_some [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (X : V → Fin q) (σ : V → Option (Fin q)) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    {v : V} {c : Fin q} (hσ : σ v = some c) :
    pottsCoinUpdate G X σ dirC symC v =
      if ∀ w : V, G.Adj v w → pottsCoinEdgeAccept X σ dirC symC v w = true then c else X v := by
  simp [pottsCoinUpdate, hσ]

/-- The Appendix A three-coin Markov transition for the Potts model: independently draw
directed coins `dirC : V × V → Bool`, symmetric coins `symC : Sym2 V → Bool` (each `coinPMF lam`),
and proposals `σ : V → Option (Fin q)`, then apply `pottsCoinUpdate`. -/
noncomputable def pottsCoinStep [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] (lam p : ℝ≥0) (X : V → Fin q) : PMF (V → Fin q) :=
  (Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
    (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).bind fun symC ↦
      (Cslib.Probability.PMF.pi (optProposalPMF (pottsMRF G q lam)
        (potts_vertexWeight_pos G q lam) p)).map fun σ ↦
          pottsCoinUpdate G X σ dirC symC

theorem pottsCoinStep_eq_bind [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] (lam p : ℝ≥0) (X : V → Fin q) :
    pottsCoinStep G q lam p X =
      (Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
        (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).bind fun symC ↦
          (Cslib.Probability.PMF.pi (optProposalPMF (pottsMRF G q lam)
            (potts_vertexWeight_pos G q lam) p)).map fun σ ↦
              pottsCoinUpdate G X σ dirC symC := by
  rfl

private theorem coinPMF_map_or {lam : ℝ≥0} (hlam : lam ≤ 1) (b : Bool) :
    (coinPMF lam).map (fun c ↦ b || c) = coinPMF (if b then 1 else lam) := by
  apply Cslib.Probability.PMF.ext_bool
  cases b with
  | false =>
    simp only [Bool.false_or]
    change ((coinPMF lam).map id) true = coinPMF lam true
    rw [PMF.map_id]
  | true =>
    simp only [Bool.true_or, ite_true, coinPMF_true le_rfl, ENNReal.coe_one]
    rw [Cslib.Probability.PMF.map_apply_true, tsum_fintype, Fintype.sum_bool,
      coinPMF_true hlam, coinPMF_false hlam]
    simp only [ite_true, mul_one]
    norm_cast
    exact add_tsub_cancel_of_le hlam

private theorem coinPMF_bind_and {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1) :
    (coinPMF p).bind (fun a ↦ (coinPMF q).map (fun b ↦ a && b)) = coinPMF (p * q) := by
  have hpq : p * q ≤ 1 := by calc p * q ≤ 1 * 1 := mul_le_mul' hp hq
    _ = 1 := one_mul 1
  apply Cslib.Probability.PMF.ext_bool
  rw [coinPMF_true hpq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    coinPMF_true hp, coinPMF_false hp, Cslib.Probability.PMF.map_apply_true,
    Cslib.Probability.PMF.map_apply_true]
  simp [tsum_fintype, coinPMF_true hq]

private theorem coin_or_and_eq {lam : ℝ≥0} (hlam : lam ≤ 1) (b1 b2 b3 : Bool) :
    ((coinPMF lam).bind fun c1 ↦
      (coinPMF lam).bind fun c2 ↦
        (coinPMF lam).map fun c3 ↦
          (b1 || c1) && (b2 || c2) && (b3 || c3)) =
      coinPMF ((if b1 then 1 else lam) * (if b2 then 1 else lam) * (if b3 then 1 else lam)) := by
  have h1 : (if b1 then (1 : ℝ≥0) else lam) ≤ 1 := by split_ifs <;> [exact le_rfl; exact hlam]
  have h2 : (if b2 then (1 : ℝ≥0) else lam) ≤ 1 := by split_ifs <;> [exact le_rfl; exact hlam]
  have h3 : (if b3 then (1 : ℝ≥0) else lam) ≤ 1 := by split_ifs <;> [exact le_rfl; exact hlam]
  have h12 : (if b1 then (1 : ℝ≥0) else lam) * (if b2 then 1 else lam) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul' h1 h2
      _ = 1 := one_mul 1
  calc
    ((coinPMF lam).bind fun c1 ↦
      (coinPMF lam).bind fun c2 ↦
        (coinPMF lam).map fun c3 ↦
          (b1 || c1) && (b2 || c2) && (b3 || c3))
      = ((coinPMF lam).map (fun c1 ↦ b1 || c1)).bind fun a1 ↦
          ((coinPMF lam).map (fun c2 ↦ b2 || c2)).bind fun a2 ↦
            ((coinPMF lam).map (fun c3 ↦ b3 || c3)).map fun a3 ↦ (a1 && a2) && a3 := by
        simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
    _ = (coinPMF (if b1 then 1 else lam)).bind fun a1 ↦
          (coinPMF (if b2 then 1 else lam)).bind fun a2 ↦
            (coinPMF (if b3 then 1 else lam)).map fun a3 ↦ (a1 && a2) && a3 := by
        rw [coinPMF_map_or hlam b1, coinPMF_map_or hlam b2, coinPMF_map_or hlam b3]
    _ = ((coinPMF (if b1 then 1 else lam)).bind fun a1 ↦
          (coinPMF (if b2 then 1 else lam)).map fun a2 ↦ a1 && a2).bind fun a12 ↦
          (coinPMF (if b3 then 1 else lam)).map fun a3 ↦ a12 && a3 := by
        simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    _ = coinPMF ((if b1 then 1 else lam) * (if b2 then 1 else lam) *
          (if b3 then 1 else lam)) := by
        rw [coinPMF_bind_and h1 h2, coinPMF_bind_and h12 h3]

private theorem potts_threeCoin_accept_prob {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph V)
    {lam : ℝ≥0} (hlam : lam ≤ 1) (X : V → Fin q) (σ : V → Option (Fin q)) (u v : V) :
    ((coinPMF lam).bind fun c1 ↦
      (coinPMF lam).bind fun c2 ↦
        (coinPMF lam).map fun c3 ↦
          (match σ v with | none => true | some sv => decide (X u ≠ sv) || c1) &&
          (match σ u with | none => true | some su => decide (X v ≠ su) || c2) &&
          (match σ u, σ v with | some su, some sv => decide (su ≠ sv) || c3 | _, _ => true)) =
      coinPMF ((pottsMRF G q lam).edgeAcceptProb u v (X u) (X v) (σ u) (σ v)) := by
  have hfactor : ∀ x y : Fin q,
      (pottsMRF G q lam).edgeFactor u v x y = if decide (x ≠ y) then 1 else lam := by
    intro x y
    unfold PairwiseMRF.edgeFactor
    rw [pottsMRF_edgeMax_of_le_one G hq hlam]
    simp only [one_ne_zero, ite_false, div_one, pottsMRF_edgeWeight]
    by_cases hxy : x = y <;> simp [hxy]
  unfold PairwiseMRF.edgeAcceptProb
  cases σ u with
  | none =>
    cases σ v with
    | none =>
      simpa using coin_or_and_eq hlam true true true
    | some sv =>
      simpa [hfactor] using coin_or_and_eq hlam (decide (X u ≠ sv)) true true
  | some su =>
    cases σ v with
    | none =>
      have hcomm : decide (X v ≠ su) = decide (su ≠ X v) := by
        by_cases h : X v = su <;> simp [h, Ne.symm]
      simpa [hfactor, hcomm] using coin_or_and_eq hlam true (decide (X v ≠ su)) true
    | some sv =>
      have hcomm : decide (X v ≠ su) = decide (su ≠ X v) := by
        by_cases h : X v = su <;> simp [h, Ne.symm]
      simpa [hfactor, hcomm] using
        coin_or_and_eq hlam (decide (X u ≠ sv)) (decide (X v ≠ su)) (decide (su ≠ sv))

private theorem pmf_bind_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → PMF γ) :
    p.bind (fun a ↦ q.bind (f a)) = q.bind (fun b ↦ p.bind (fun a ↦ f a b)) := by
  ext c
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b ↦ tsum_congr fun a ↦ by ring

private theorem pi_sum_eq_bind_map {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    (p : α → PMF γ) (q : β → PMF γ) :
    Cslib.Probability.PMF.pi (Sum.elim p q) =
      (Cslib.Probability.PMF.pi p).bind fun a ↦
        (Cslib.Probability.PMF.pi q).map fun b ↦ Sum.elim a b := by
  classical
  let _ := Fintype.ofFinite γ
  ext coins
  rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (fun a ↦ coins (Sum.inl a))]
  · rw [Finset.sum_eq_single (fun b ↦ coins (Sum.inr b))]
    · have heq : coins = Sum.elim (fun a ↦ coins (Sum.inl a)) (fun b ↦ coins (Sum.inr b)) := by
        funext x; cases x <;> rfl
      rw [ite_eq_left heq, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
        Fintype.prod_sum_type]
      rfl
    · intro b _ hne
      rw [ite_eq_right]
      intro h; apply hne; funext y; exact (congrFun h (Sum.inr y)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne
    rw [Finset.sum_eq_zero fun b _ ↦ by
      rw [ite_eq_right]
      intro h; apply hne; funext x; exact (congrFun h (Sum.inl x)).symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pi_map_comp_injective {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    (p : α → PMF γ) {f : β → α} (hf : Function.Injective f) :
    (Cslib.Probability.PMF.pi p).map (fun x b ↦ x (f b)) =
      Cslib.Probability.PMF.pi (fun b ↦ p (f b)) := by
  classical
  let _ := Fintype.ofFinite γ
  let S : Finset α := Finset.univ.image f
  let eSplit : (α → γ) ≃ ((β → γ) × ({a // a ∈ Sᶜ} → γ)) :=
    { toFun := fun x ↦ (fun b ↦ x (f b), fun a ↦ x a.1)
      invFun := fun q a ↦
        if h : a ∈ S then q.1 (Finset.mem_image.mp h).choose else q.2 ⟨a, Finset.mem_compl.mpr h⟩
      left_inv := fun x ↦ by
        funext a
        dsimp only
        by_cases h : a ∈ S
        · rw [dite_eq_left h, (Finset.mem_image.mp h).choose_spec.2]
        · rw [dite_eq_right h]
      right_inv := fun ⟨t, rest⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext b
          dsimp only
          have hmem : f b ∈ S := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
          rw [dite_eq_left hmem]
          have heq : (Finset.mem_image.mp hmem).choose = b :=
            hf (Finset.mem_image.mp hmem).choose_spec.2
          rw [heq]
        · funext ⟨a, ha⟩
          dsimp only
          rw [dite_eq_right (Finset.mem_compl.mp ha)] }
  ext t
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hsum := (Fintype.sum_equiv eSplit.symm
    (fun q ↦ if t = q.1 then Cslib.Probability.PMF.pi p (eSplit.symm q) else 0)
    (fun x ↦ if t = (fun b ↦ x (f b)) then Cslib.Probability.PMF.pi p x else 0)
    (fun q ↦ by
      have hq : (fun b ↦ eSplit.symm q (f b)) = q.1 :=
        congrArg Prod.fst (eSplit.apply_symm_apply q)
      rw [hq])).symm
  refine (Finset.sum_congr rfl fun x _ ↦ by congr 1).trans (hsum.trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp only [ite_true]
    have hprod : ∀ rest : {a // a ∈ Sᶜ} → γ,
        Cslib.Probability.PMF.pi p (eSplit.symm (t, rest)) =
          (∏ b : β, p (f b) (t b)) * ∏ a : {a // a ∈ Sᶜ}, p a.1 (rest a) := by
      intro rest
      rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_prod_compl S]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        have hb := congrFun (congrArg Prod.fst (eSplit.apply_symm_apply (t, rest))) b
        exact congrArg (p (f b)) hb
      · rw [← Finset.prod_coe_sort Sᶜ]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have ha := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (t, rest))) a
        exact congrArg (p a.1) ha
    simp_rw [hprod, ← Finset.mul_sum]
    have hrest : (∑ rest : {a // a ∈ Sᶜ} → γ, ∏ a : {a // a ∈ Sᶜ}, p a.1 (rest a)) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      simpa [tsum_fintype] using (p a.1).tsum_coe
    rw [hrest, mul_one]
  · intro t' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pi_map_curry {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    (p : α × β → PMF γ) :
    (Cslib.Probability.PMF.pi p).map (fun x a b ↦ x (a, b)) =
      Cslib.Probability.PMF.pi (fun a ↦ Cslib.Probability.PMF.pi (fun b ↦ p (a, b))) := by
  classical
  let _ := Fintype.ofFinite γ
  ext tbl
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  simp_rw [Cslib.Probability.PMF.pi_apply]
  rw [Finset.sum_eq_single (fun ab : α × β ↦ tbl ab.1 ab.2)]
  · rw [ite_eq_left rfl, Fintype.prod_prod_type]
  · intro x _ hne
    rw [ite_eq_right]
    intro h; apply hne; funext ⟨a, b⟩; exact (congrFun (congrFun h a) b).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Equivalence with Appendix A three-coin Potts transition** (lines 299–305):
when `2 ≤ q` and `lam ≤ 1`, one step of `pottsMH` has the exact same distribution as
`pottsCoinStep`. -/
theorem pottsMH_eq_pottsCoinStep [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {lam : ℝ≥0} (hlam : lam ≤ 1)
    (p : ℝ≥0) (X : V → Fin q) :
    pottsMH G q lam p X = pottsCoinStep G q lam p X := by
  classical
  unfold pottsMH distributedMH pottsCoinStep
  dsimp only
  have hswap :
      ((Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
        (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).bind fun symC ↦
          (Cslib.Probability.PMF.pi (optProposalPMF (pottsMRF G q lam)
            (potts_vertexWeight_pos G q lam) p)).map fun σ ↦
              pottsCoinUpdate G X σ dirC symC) =
      (Cslib.Probability.PMF.pi (optProposalPMF (pottsMRF G q lam)
        (potts_vertexWeight_pos G q lam) p)).bind fun σ ↦
          (Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
            (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).map fun symC ↦
              pottsCoinUpdate G X σ dirC symC := by
    change (Cslib.Probability.PMF.pi _).bind (fun dirC ↦
      (Cslib.Probability.PMF.pi _).bind fun symC ↦
        (Cslib.Probability.PMF.pi _).bind fun σ ↦
          PMF.pure (pottsCoinUpdate G X σ dirC symC)) = _
    simp_rw [pmf_bind_comm (Cslib.Probability.PMF.pi fun _ : Sym2 V ↦ coinPMF lam)]
    rw [pmf_bind_comm]
    rfl
  rw [hswap]
  congr 1
  funext σ
  let edgeAcc (dirC : V × V → Bool) (symC : Sym2 V → Bool)
      (e : {e : Sym2 V // e ∈ G.edgeFinset}) : Bool :=
    Sym2.lift ⟨pottsCoinEdgeAccept X σ dirC symC,
      fun u v ↦ (pottsCoinEdgeAccept_symm X σ dirC symC u v).symm⟩ e.1
  have hupd : ∀ dirC symC,
      pottsCoinUpdate G X σ dirC symC = applyMHUpdate G X σ (edgeAcc dirC symC) := by
    intro dirC symC
    funext v
    unfold pottsCoinUpdate applyMHUpdate
    cases σ v with
    | none => rfl
    | some c => rfl
  simp_rw [hupd]
  have hfactorMap :
      ((Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
        (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).map fun symC ↦
          applyMHUpdate G X σ (edgeAcc dirC symC)) =
      ((Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
        (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).map fun symC ↦
          edgeAcc dirC symC).map (applyMHUpdate G X σ) := by
    rw [PMF.map_bind]
    congr 1; funext dirC
    rw [PMF.map_comp]; rfl
  rw [hfactorMap]
  congr 1
  let rep : {e : Sym2 V // e ∈ G.edgeFinset} → V × V := fun e ↦ (Quot.exists_rep e.1).choose
  have hrep_eq : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, s((rep e).1, (rep e).2) = e.1 :=
    fun e ↦ (Quot.exists_rep e.1).choose_spec
  have hrep_ne : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, (rep e).1 ≠ (rep e).2 := fun e ↦ by
    have hadj : G.Adj (rep e).1 (rep e).2 := by
      have hm := G.mem_edgeFinset.mp e.2
      rw [← hrep_eq e] at hm
      exact G.mem_edgeSet.mp hm
    exact G.ne_of_adj hadj
  let idx : {e : Sym2 V // e ∈ G.edgeFinset} × Fin 3 → (V × V) ⊕ Sym2 V := fun ⟨e, k⟩ ↦
    match k with
    | ⟨0, _⟩ => Sum.inl (rep e)
    | ⟨1, _⟩ => Sum.inl ((rep e).2, (rep e).1)
    | ⟨2, _⟩ => Sum.inr e.1
  have hidx_inj : Function.Injective idx := by
    rintro ⟨e₁, ⟨k₁, hk₁⟩⟩ ⟨e₂, ⟨k₂, hk₂⟩⟩ h
    have hcases : (k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2) ∧ (k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2) := by omega
    rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
    · simp only [idx, Sum.inl.injEq] at h
      have he : e₁ = e₂ := Subtype.ext (by rw [← hrep_eq e₁, ← hrep_eq e₂, h])
      subst he; rfl
    · simp only [idx, Sum.inl.injEq] at h
      have he : e₁ = e₂ := Subtype.ext (by rw [← hrep_eq e₁, ← hrep_eq e₂, h, Sym2.eq_swap])
      subst he
      exact absurd (congrArg Prod.fst h) (hrep_ne e₁)
    · simp [idx] at h
    · simp only [idx, Sum.inl.injEq] at h
      have he : e₁ = e₂ := Subtype.ext (by rw [← hrep_eq e₁, ← hrep_eq e₂, ← h, Sym2.eq_swap])
      subst he
      exact absurd (congrArg Prod.fst h).symm (hrep_ne e₁)
    · simp only [idx, Sum.inl.injEq] at h
      have hrep' : rep e₁ = rep e₂ := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      have he : e₁ = e₂ := Subtype.ext (by rw [← hrep_eq e₁, ← hrep_eq e₂, hrep'])
      subst he; rfl
    · simp [idx] at h
    · simp [idx] at h
    · simp [idx] at h
    · simp only [idx, Sum.inr.injEq] at h
      exact Prod.ext (Subtype.ext h) rfl
  let μAll : PMF ((V × V) ⊕ Sym2 V → Bool) :=
    Cslib.Probability.PMF.pi (fun _ : (V × V) ⊕ Sym2 V ↦ coinPMF lam)
  let evalEdge (e : {e : Sym2 V // e ∈ G.edgeFinset}) (tri : Fin 3 → Bool) : Bool :=
    let u := (rep e).1
    let v := (rep e).2
    (match σ v with | none => true | some sv => decide (X u ≠ sv) || tri 0) &&
    (match σ u with | none => true | some su => decide (X v ≠ su) || tri 1) &&
    (match σ u, σ v with | some su, some sv => decide (su ≠ sv) || tri 2 | _, _ => true)
  have hcombine :
      ((Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
        (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).map fun symC ↦
          edgeAcc dirC symC) =
      μAll.map fun coins e ↦ evalEdge e (fun k ↦ coins (idx (e, k))) := by
    have hsplit :
        μAll = (Cslib.Probability.PMF.pi (fun _ : V × V ↦ coinPMF lam)).bind
          fun dirC ↦ (Cslib.Probability.PMF.pi (fun _ : Sym2 V ↦ coinPMF lam)).map
            fun symC ↦ Sum.elim dirC symC := by
      have helim : (fun _ : (V × V) ⊕ Sym2 V ↦ coinPMF lam) =
          Sum.elim (fun _ : V × V ↦ coinPMF lam) (fun _ : Sym2 V ↦ coinPMF lam) := by
        funext x; cases x <;> rfl
      simpa only [μAll, helim] using
        pi_sum_eq_bind_map (fun _ : V × V ↦ coinPMF lam) (fun _ : Sym2 V ↦ coinPMF lam)
    rw [hsplit, PMF.map_bind]
    congr 1; funext dirC
    rw [PMF.map_comp]
    congr 1; funext symC
    funext e
    dsimp only [Function.comp_apply, edgeAcc, evalEdge, idx]
    rw [← hrep_eq e]
    rfl
  rw [hcombine]
  have hmarg :
      μAll.map (fun coins e k ↦ coins (idx (e, k))) =
        Cslib.Probability.PMF.pi (fun _ : {e : Sym2 V // e ∈ G.edgeFinset} ↦
          Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ coinPMF lam)) := by
    have hstep1 := pi_map_comp_injective (fun _ : (V × V) ⊕ Sym2 V ↦ coinPMF lam) hidx_inj
    have hstep2 := pi_map_curry
      (fun _ : {e : Sym2 V // e ∈ G.edgeFinset} × Fin 3 ↦ coinPMF lam)
    calc
      μAll.map (fun coins e k ↦ coins (idx (e, k)))
        = (μAll.map (fun coins ek ↦ coins (idx ek))).map (fun x e k ↦ x (e, k)) := by
            rw [PMF.map_comp]; rfl
      _ = (Cslib.Probability.PMF.pi
            (fun _ : {e : Sym2 V // e ∈ G.edgeFinset} × Fin 3 ↦ coinPMF lam)).map
              (fun x e k ↦ x (e, k)) := by rw [hstep1]
      _ = _ := hstep2
  have hcomp :
      μAll.map (fun coins e ↦ evalEdge e (fun k ↦ coins (idx (e, k)))) =
        (μAll.map (fun coins e k ↦ coins (idx (e, k)))).map (fun tbl e ↦ evalEdge e (tbl e)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, hmarg, ← Cslib.Probability.PMF.pi_map]
  congr 1
  funext e
  have heval :
      (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ coinPMF lam)).map (evalEdge e) =
        ((coinPMF lam).bind fun c1 ↦
          (coinPMF lam).bind fun c2 ↦
            (coinPMF lam).map fun c3 ↦
              evalEdge e ![c1, c2, c3]) := by
    rw [Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    congr 1; funext c1
    rw [PMF.map_comp, Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    congr 1; funext c2
    rw [PMF.map_comp, Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    congr 1; funext c3
    have h0 : Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ coinPMF lam) = PMF.pure Fin.elim0 := by
      ext f; rw [Cslib.Probability.PMF.pi_apply]
      have hf : f = Fin.elim0 := Subsingleton.elim _ _
      subst hf; simp
    rw [PMF.map_comp, h0, PMF.pure_map]
    dsimp only [Function.comp_apply]
    congr 2
  rw [heval]
  have h3 := (potts_threeCoin_accept_prob hq G hlam X σ (rep e).1 (rep e).2).symm
  simpa only [evalEdge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hrep_eq e,
    PairwiseMRF.edgeAcceptProbSym2_mk] using h3

end PottsMH

end Papers.arxiv_2508_13083
