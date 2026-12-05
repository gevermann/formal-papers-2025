module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.ClusterRounding
import Cslib.Probability.PMF
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Pivot-Based Rounding), Algorithm 3 (Mix), and 3-Approximation

This module formalizes Algorithms 2 and 3 (`alg:alg2`, `alg:mix`, `main.tex:306-359`) and the
pivot charging framework of Section 3 (`main.tex:481-508`) of Dahoon Lee, Chenglin Fan, and
Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
(`arXiv:2507.15417`):

- `RoundingFuncs` and `greedyRoundingFuncs` (`eq:round`, `main.tex:458`).
- `colorClass`: strict-majority color pre-categorization `V_c = {u | x_u^c < 1/2}` (`alg:alg2`).
- `pivotProb`, `eCost`, `pivotColorOn`, `pivotBasedRounding`: Pivot-Based Rounding (`alg:alg2`).
- `pivotColorOn_expect_violations_le`: strong-induction triangle charging theorem.
- `clusterPivotMix`: Algorithm 3 (`alg:mix`, `main.tex:347-355`).
- `exists_three_approx_clustering`: self-contained `3`-approximation via Algorithm 2 on an optimal
  standard LP solution (used as the `O(1)`-approximate input to preclustering in Section 4.1).
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal

/-! ### Rounding functions and color pre-categorization -/

/-- Rounding functions `(f⁺, f⁻, f∘) : [0, 1] → [0, 1]` used in Pivot-Based Rounding
(`alg:alg2`, `main.tex:325-329`). -/
structure RoundingFuncs where
  /-- Separation probability on edges matching color `c` (`E⁺`). -/
  fPos : ℝ → ℝ
  /-- Separation probability on negative edges (`E⁻`). -/
  fNeg : ℝ → ℝ
  /-- Separation probability on edges of another color `c' ≠ c` (`E∘`). -/
  fOther : ℝ → ℝ
  /-- Range `[0, 1]` for `f⁺`. -/
  fPos_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, fPos x ∈ Set.Icc (0 : ℝ) 1
  /-- Range `[0, 1]` for `f⁻`. -/
  fNeg_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, fNeg x ∈ Set.Icc (0 : ℝ) 1
  /-- Range `[0, 1]` for `f∘`. -/
  fOther_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, fOther x ∈ Set.Icc (0 : ℝ) 1

/-- Greedy rounding functions (`eq:round`, `main.tex:458`): `f⁺ = 0, f⁻ = f∘ = 1`. -/
@[expose]
def greedyRoundingFuncs : RoundingFuncs where
  fPos _ := 0
  fNeg _ := 1
  fOther _ := 1
  fPos_mem _ _ := ⟨le_rfl, zero_le_one⟩
  fNeg_mem _ _ := ⟨zero_le_one, le_rfl⟩
  fOther_mem _ _ := ⟨zero_le_one, le_rfl⟩

/-- Strict-majority color class `V_c := {u ∈ V | x_u^c < 1 / 2}` (`alg:alg2`,
`main.tex:314-318`). -/
noncomputable def colorClass {V L : Type*} [Fintype V]
    (x : StandardLPSol V L) (c : L) : Finset V := by
  classical
  exact Finset.univ.filter (fun u ↦ x.xv u c < 1 / 2)

/-- Membership characterization for `colorClass`. -/
theorem mem_colorClass {V L : Type*} [Fintype V] (x : StandardLPSol V L) (c : L) (u : V) :
    u ∈ colorClass x c ↔ x.xv u c < 1 / 2 := by
  classical
  simp [colorClass]

/-- Distinct color classes `V_{c₁}` and `V_{c₂}` are pairwise disjoint for any feasible standard LP
solution (`alg:alg2`, `main.tex:315`). -/
theorem pairwise_disjoint_colorClass {V L : Type*} [Fintype V] [Fintype L]
    {x : StandardLPSol V L} (hx : StandardLPFeasible x) :
    Pairwise fun c₁ c₂ ↦ Disjoint (colorClass x c₁) (colorClass x c₂) := by
  intro c₁ c₂ hne
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_colorClass] at h1 h2
  have hcross := hx.one_sub_xv_le_xv_of_ne u hne.symm
  linarith

/-! ### Pivot probabilities and conditional edge violation cost -/

/-- Pivot exclusion probability `p_{uv}` for color `c` (`alg:alg2`, `main.tex:325-329`), with
`p_{uu} = 0` so a pivot always includes itself. -/
@[expose]
def pivotProb {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (u v : V) : ℝ :=
  match φ.edge u v with
  | CCCLabel.diag => 0
  | CCCLabel.color d => if d = c then rf.fPos (x.xe u v c) else rf.fOther (x.xe u v c)
  | CCCLabel.neg => rf.fNeg (x.xe u v c)

/-- `pivotProb` vanishes on the diagonal (`p_{uu} = 0`). -/
@[simp]
theorem pivotProb_self {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (u : V) : pivotProb φ x rf c u u = 0 := by
  simp [pivotProb]

/-- Symmetry `p_{uv} = p_{vu}` for feasible `x`. -/
theorem pivotProb_symm {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L} (hx : StandardLPFeasible x)
    (rf : RoundingFuncs) (c : L) (u v : V) :
    pivotProb φ x rf c u v = pivotProb φ x rf c v u := by
  unfold pivotProb
  rw [φ.symm u v, hx.xe_symm u v c]

/-- `pivotProb φ x rf c u v ∈ [0, 1]` for feasible `x`. -/
theorem pivotProb_mem {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L} (hx : StandardLPFeasible x)
    (rf : RoundingFuncs) (c : L) (u v : V) :
    pivotProb φ x rf c u v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pivotProb
  have hb : x.xe u v c ∈ Set.Icc (0 : ℝ) 1 := hx.xe_bounds u v c
  cases φ.edge u v with
  | diag => exact ⟨le_rfl, zero_le_one⟩
  | color d =>
    dsimp only
    split_ifs
    · exact rf.fPos_mem _ hb
    · exact rf.fOther_mem _ hb
  | neg => exact rf.fNeg_mem _ hb

/-- Conditional edge violation probability `e.cost_w(u, v)` given pivot `w` (`main.tex:491-497`),
with `e.cost_w(u, u) = 0`. -/
@[expose]
def eCost {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (w u v : V) : ℝ :=
  let pu := pivotProb φ x rf c w u
  let pv := pivotProb φ x rf c w v
  match φ.edge u v with
  | CCCLabel.diag => 0
  | CCCLabel.color d =>
    if d = c then pu * (1 - pv) + (1 - pu) * pv else 1 - pu * pv
  | CCCLabel.neg => (1 - pu) * (1 - pv)

/-- Expansion of `eCost` in terms of `pivotProb` and `φ.edge u v`. -/
theorem eCost_eq {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (w u v : V) :
    eCost φ x rf c w u v =
      match φ.edge u v with
      | CCCLabel.diag => 0
      | CCCLabel.color d =>
        if d = c then pivotProb φ x rf c w u * (1 - pivotProb φ x rf c w v) +
            (1 - pivotProb φ x rf c w u) * pivotProb φ x rf c w v
        else 1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v
      | CCCLabel.neg => (1 - pivotProb φ x rf c w u) * (1 - pivotProb φ x rf c w v) := rfl

/-- `eCost` is symmetric in `u` and `v`. -/
theorem eCost_symm {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (w u v : V) : eCost φ x rf c w u v = eCost φ x rf c w v u := by
  unfold eCost
  rw [φ.symm u v]
  cases φ.edge v u with
  | diag => rfl
  | color d => dsimp only; split_ifs <;> ring
  | neg => dsimp only; ring

/-- `eCost` vanishes on the diagonal `u = v`. -/
@[simp]
theorem eCost_self {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (w u : V) : eCost φ x rf c w u u = 0 := by
  simp [eCost]

/-! ### Pivot cluster sampling and charging theorem -/

section PivotAlgorithm

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Bernoulli coin on `Bool` with `true` probability `1 - p` (for `p ∈ [0, 1]`). -/
noncomputable def inclusionCoin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  bernoulliPMF (1 - p) (by linarith [hp.2]) (by linarith [hp.1])

/-- `true` probability of `inclusionCoin p` is `1 - p`. -/
theorem inclusionCoin_true (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (inclusionCoin p hp true).toReal = 1 - p :=
  bernoulliPMF_true_toReal (1 - p) (by linarith [hp.2]) (by linarith [hp.1])

/-- `false` probability of `inclusionCoin p` is `p`. -/
theorem inclusionCoin_false (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (inclusionCoin p hp false).toReal = p := by
  rw [inclusionCoin, bernoulliPMF_false_toReal]
  ring

omit [DecidableEq V] in
/-- Product-Bernoulli joint pair probability for two distinct coordinates `u ≠ v`. -/
private theorem pi_pair_bool_prob (q : V → PMF Bool) {u v : V} (huv : u ≠ v) (a b : Bool) :
    pmfExpect (Cslib.Probability.PMF.pi q) (fun ω ↦ if ω u = a ∧ ω v = b then (1 : ℝ) else 0) =
      (q u a).toReal * (q v b).toReal := by
  classical
  rw [← Cslib.Probability.PMF.pi_bind_update q u, pmfExpect_bind]
  have hinner : ∀ x : Bool,
      pmfExpect (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure x)))
        (fun ω ↦ if ω u = a ∧ ω v = b then (1 : ℝ) else 0) =
      (if x = a then 1 else 0) * (q v b).toReal := by
    intro x
    rw [← Cslib.Probability.PMF.pi_bind_update (Function.update q u (PMF.pure x)) v,
      pmfExpect_bind]
    have hinner2 : ∀ y : Bool,
        pmfExpect (Cslib.Probability.PMF.pi
            (Function.update (Function.update q u (PMF.pure x)) v (PMF.pure y)))
          (fun ω ↦ if ω u = a ∧ ω v = b then (1 : ℝ) else 0) =
        if x = a ∧ y = b then (1 : ℝ) else 0 := by
      intro y
      have hsupp : ∀ ω ∈ (Cslib.Probability.PMF.pi
          (Function.update (Function.update q u (PMF.pure x)) v (PMF.pure y))).support,
          (if ω u = a ∧ ω v = b then (1 : ℝ) else 0) = if x = a ∧ y = b then (1 : ℝ) else 0 := by
        intro ω hω
        rw [PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply] at hω
        have h1 : Function.update (Function.update q u (PMF.pure x)) v (PMF.pure y) u (ω u) ≠
            0 := by
          intro hzero
          exact hω (Finset.prod_eq_zero (Finset.mem_univ u) hzero)
        have h2 : Function.update (Function.update q u (PMF.pure x)) v (PMF.pure y) v (ω v) ≠
            0 := by
          intro hzero
          exact hω (Finset.prod_eq_zero (Finset.mem_univ v) hzero)
        rw [Function.update_of_ne huv, Function.update_self, PMF.pure_apply] at h1
        rw [Function.update_self, PMF.pure_apply] at h2
        have hωu : ω u = x := by by_contra hne; exact h1 (ite_eq_right hne)
        have hωv : ω v = y := by by_contra hne; exact h2 (ite_eq_right hne)
        rw [hωu, hωv]
      rw [pmfExpect_congr_on_support _ hsupp, pmfExpect_const]
    simp_rw [hinner2]
    rw [pmfExpect_eq_sum, Function.update_of_ne huv.symm]
    cases a <;> cases b <;> cases x <;> simp
  simp_rw [hinner]
  rw [pmfExpect_eq_sum]
  cases a <;> simp

/-- Single-pivot cluster distribution given remaining set `S` and chosen pivot `w ∈ S`. -/
noncomputable def samplePivotCluster (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) (c : L) (S : Finset V) (w : V) :
    PMF (Finset V) :=
  (Cslib.Probability.PMF.pi fun v : V ↦
    if v ∈ S then inclusionCoin (pivotProb φ x rf c w v) (pivotProb_mem φ hx rf c w v)
    else PMF.pure false).map (fun ω ↦ S.filter fun v ↦ ω v = true)

/-- Every cluster `C` in the support of `samplePivotCluster` satisfies `w ∈ C ⊆ S`. -/
theorem mem_support_samplePivotCluster (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) (c : L) {S : Finset V} {w : V}
    (hw : w ∈ S) {C : Finset V} (hC : C ∈ (samplePivotCluster φ x hx rf c S w).support) :
    w ∈ C ∧ C ⊆ S := by
  unfold samplePivotCluster at hC
  rw [PMF.mem_support_map_iff] at hC
  rcases hC with ⟨ω, hω, rfl⟩
  refine ⟨Finset.mem_filter.2 ⟨hw, ?_⟩, Finset.filter_subset _ _⟩
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply] at hω
  have hne : (if w ∈ S then inclusionCoin (pivotProb φ x rf c w w) (pivotProb_mem φ hx rf c w w)
      else PMF.pure false) (ω w) ≠ 0 := fun h0 ↦
    hω (Finset.prod_eq_zero (Finset.mem_univ w) h0)
  rw [ite_eq_left hw] at hne
  cases hωw : ω w with
  | true => rfl
  | false =>
    exfalso
    have h0 : (inclusionCoin (pivotProb φ x rf c w w) (pivotProb_mem φ hx rf c w w) false).toReal =
        0 := by rw [inclusionCoin_false, pivotProb_self]
    have hpos : 0 < (inclusionCoin (pivotProb φ x rf c w w)
        (pivotProb_mem φ hx rf c w w) false).toReal :=
      ENNReal.toReal_pos (hωw ▸ hne) (PMF.apply_lt_top _ _).ne
    linarith

/-- One step of Pivot-Based Rounding on a single color class `S ⊆ V_c` (`alg:alg2`,
`main.tex:320-343`). -/
noncomputable def pivotColorOn (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) (c : L) (S : Finset V) :
    PMF (ChromaticClustering V L) :=
  if hS : S.Nonempty then
    (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun w ↦
      (samplePivotCluster φ x hx rf c S w).bind fun C ↦
        if hC : C.Nonempty ∧ C ⊆ S then
          have hlt : (S \ C).card < S.card := by
            rcases hC.1 with ⟨u, huC⟩
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨Finset.sdiff_subset, fun heq ↦
                (Finset.mem_sdiff.1 (heq ▸ hC.2 huC)).2 huC⟩)
          (pivotColorOn φ x hx rf c (S \ C)).map (ChromaticClustering.overrideCluster C c)
        else
          PMF.pure (ChromaticClustering.allSingletons V L)
  else
    PMF.pure (ChromaticClustering.allSingletons V L)
termination_by S.card

/-- Helper: under `samplePivotCluster` with pivot `w ∈ S`, for distinct `u, v ∈ S`:
1. `Pr[u ∉ C ∧ v ∉ C] = p_{wu} * p_{wv}`,
2. Expected violation on decided edge `(u, v)` equals `eCost φ x rf c w u v`. -/
private theorem samplePivotCluster_edge_stats (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) (c : L)
    {S : Finset V} {w u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    pmfExpect (samplePivotCluster φ x hx rf c S w)
      (fun C ↦ if u ∉ C ∧ v ∉ C then (1 : ℝ) else 0) =
      pivotProb φ x rf c w u * pivotProb φ x rf c w v ∧
    pmfExpect (samplePivotCluster φ x hx rf c S w)
      (fun C ↦
        if u ∈ C ∧ v ∈ C then (if φ.edge u v ≠ CCCLabel.color c then (1 : ℝ) else 0)
        else if (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) then
          (if φ.edge u v ≠ CCCLabel.neg then (1 : ℝ) else 0)
        else 0) =
      eCost φ x rf c w u v := by
  let q : V → PMF Bool := fun y ↦
    if y ∈ S then inclusionCoin (pivotProb φ x rf c w y) (pivotProb_mem φ hx rf c w y)
    else PMF.pure false
  have hqu_t : (q u true).toReal = 1 - pivotProb φ x rf c w u := by
    simp only [q, hu, ↓reduceIte, inclusionCoin_true]
  have hqu_f : (q u false).toReal = pivotProb φ x rf c w u := by
    simp only [q, hu, ↓reduceIte, inclusionCoin_false]
  have hqv_t : (q v true).toReal = 1 - pivotProb φ x rf c w v := by
    simp only [q, hv, ↓reduceIte, inclusionCoin_true]
  have hqv_f : (q v false).toReal = pivotProb φ x rf c w v := by
    simp only [q, hv, ↓reduceIte, inclusionCoin_false]
  have hff := pi_pair_bool_prob q huv false false
  have htt := pi_pair_bool_prob q huv true true
  have htf := pi_pair_bool_prob q huv true false
  have hft := pi_pair_bool_prob q huv false true
  rw [hqu_f, hqv_f] at hff
  rw [hqu_t, hqv_t] at htt
  rw [hqu_t, hqv_f] at htf
  rw [hqu_f, hqv_t] at hft
  constructor
  · unfold samplePivotCluster
    rw [pmfExpect_map]
    have hfun : (fun ω : V → Bool ↦
        if u ∉ S.filter (fun y ↦ ω y = true) ∧ v ∉ S.filter (fun y ↦ ω y = true) then (1 : ℝ)
        else 0) = fun ω ↦ if ω u = false ∧ ω v = false then (1 : ℝ) else 0 := by
      funext ω
      simp only [Finset.mem_filter, hu, hv, true_and]
      cases ω u <;> cases ω v <;> simp
    change pmfExpect (Cslib.Probability.PMF.pi q) _ = _
    rw [show (fun x : V → Bool ↦ if u ∉ S.filter (fun v ↦ x v = true) ∧
        v ∉ S.filter (fun v ↦ x v = true) then (1 : ℝ) else 0) =
      fun ω ↦ if ω u = false ∧ ω v = false then (1 : ℝ) else 0 from hfun]
    exact hff
  · unfold samplePivotCluster
    rw [pmfExpect_map]
    set a_tt : ℝ := if φ.edge u v ≠ CCCLabel.color c then 1 else 0
    set a_cr : ℝ := if φ.edge u v ≠ CCCLabel.neg then 1 else 0
    have hfun : (fun ω : V → Bool ↦
        if u ∈ S.filter (fun y ↦ ω y = true) ∧ v ∈ S.filter (fun y ↦ ω y = true) then a_tt
        else if (u ∈ S.filter (fun y ↦ ω y = true) ∧ v ∉ S.filter (fun y ↦ ω y = true)) ∨
          (u ∉ S.filter (fun y ↦ ω y = true) ∧ v ∈ S.filter (fun y ↦ ω y = true)) then a_cr
        else 0) =
      fun ω ↦
        a_tt * (if ω u = true ∧ ω v = true then (1 : ℝ) else 0) +
        (a_cr * (if ω u = true ∧ ω v = false then (1 : ℝ) else 0) +
         a_cr * (if ω u = false ∧ ω v = true then (1 : ℝ) else 0)) := by
      funext ω
      simp only [Finset.mem_filter, hu, hv, true_and]
      cases ω u <;> cases ω v <;> simp
    have hexp : pmfExpect (Cslib.Probability.PMF.pi q)
        (fun ω ↦
          a_tt * (if ω u = true ∧ ω v = true then (1 : ℝ) else 0) +
          (a_cr * (if ω u = true ∧ ω v = false then (1 : ℝ) else 0) +
           a_cr * (if ω u = false ∧ ω v = true then (1 : ℝ) else 0))) =
        a_tt * ((1 - pivotProb φ x rf c w u) * (1 - pivotProb φ x rf c w v)) +
        a_cr * ((1 - pivotProb φ x rf c w u) * pivotProb φ x rf c w v) +
        a_cr * (pivotProb φ x rf c w u * (1 - pivotProb φ x rf c w v)) := by
      rw [pmfExpect_add, pmfExpect_add, pmfExpect_const_mul, pmfExpect_const_mul,
        pmfExpect_const_mul, htt, htf, hft]
      ring
    change pmfExpect (Cslib.Probability.PMF.pi q) _ = _
    rw [show (fun ω : V → Bool ↦
        if u ∈ S.filter (fun y ↦ ω y = true) ∧ v ∈ S.filter (fun y ↦ ω y = true) then a_tt
        else if (u ∈ S.filter (fun y ↦ ω y = true) ∧ v ∉ S.filter (fun y ↦ ω y = true)) ∨
          (u ∉ S.filter (fun y ↦ ω y = true) ∧ v ∈ S.filter (fun y ↦ ω y = true)) then a_cr
        else 0) = _ from hfun, hexp]
    unfold eCost
    cases hφ : φ.edge u v with
    | diag => exact absurd hφ (φ.edge_ne_diag huv)
    | color d =>
      dsimp only
      by_cases hd : d = c
      · subst hd
        simp only [a_tt, a_cr, hφ, ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq,
          not_false_eq_true]
        ring
      · simp only [a_tt, a_cr, hφ, ne_eq, CCCLabel.color.injEq, hd, not_false_eq_true, ↓reduceIte,
          reduceCtorEq]
        ring
    | neg =>
      dsimp only
      simp only [a_tt, a_cr, hφ, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
        not_true_eq_false]
      ring

/-- Core Pivot-Based Rounding charging theorem (strong induction on `S.card`):
if a budget `B : V → V → ℝ` (with `B u u = 0`) satisfies the triangle inequality
`eCost_w(u,v) + eCost_u(v,w) + eCost_v(w,u) ≤ (1 - p_{wu} p_{wv}) B(u,v) + ...`
for all `u, v, w ∈ V_c`, then for every `S ⊆ V_c` the expected ordered-pair disagreements of
`pivotColorOn` inside `S × S` is at most `∑ u ∈ S, ∑ v ∈ S, B u v`. -/
theorem pivotColorOn_expect_violations_le (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) (c : L)
    (B : V → V → ℝ) (hB_self : ∀ u, B u u = 0)
    (htri : ∀ u ∈ colorClass x c, ∀ v ∈ colorClass x c, ∀ w ∈ colorClass x c,
      eCost φ x rf c w u v + eCost φ x rf c u v w + eCost φ x rf c v w u ≤
        (1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v) * B u v +
        (1 - pivotProb φ x rf c u v * pivotProb φ x rf c u w) * B v w +
        (1 - pivotProb φ x rf c v w * pivotProb φ x rf c v u) * B w u)
    (S : Finset V) (hSsub : S ⊆ colorClass x c) :
    pmfExpect (pivotColorOn φ x hx rf c S)
      (fun Φ ↦ ∑ u ∈ S, ∑ v ∈ S, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) ≤
      ∑ u ∈ S, ∑ v ∈ S, B u v := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hS : S.Nonempty
    · rw [pivotColorOn, dite_eq_left hS, pmfExpect_bind]
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
      have hpivot : ∀ w ∈ (Cslib.Probability.PMF.uniformOfFinset S hS).support,
          pmfExpect ((samplePivotCluster φ x hx rf c S w).bind fun C ↦
            if hC : C.Nonempty ∧ C ⊆ S then
              (pivotColorOn φ x hx rf c (S \ C)).map (ChromaticClustering.overrideCluster C c)
            else PMF.pure (ChromaticClustering.allSingletons V L))
            (fun Φ ↦ ∑ u ∈ S, ∑ v ∈ S, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) ≤
          (∑ u ∈ S, ∑ v ∈ S, eCost φ x rf c w u v) +
          (∑ u ∈ S, ∑ v ∈ S, pivotProb φ x rf c w u * pivotProb φ x rf c w v * B u v) := by
        intro w hw
        have hwS : w ∈ S := by
          rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFinset_apply] at hw
          by_contra hnot; exact hw (ite_eq_right hnot)
        rw [pmfExpect_bind]
        have hstep : ∀ C ∈ (samplePivotCluster φ x hx rf c S w).support,
            pmfExpect (if hC : C.Nonempty ∧ C ⊆ S then
              (pivotColorOn φ x hx rf c (S \ C)).map (ChromaticClustering.overrideCluster C c)
            else PMF.pure (ChromaticClustering.allSingletons V L))
              (fun Φ ↦ ∑ u ∈ S, ∑ v ∈ S, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) ≤
            (∑ u ∈ S, ∑ v ∈ S,
              if u = v then 0
              else if u ∈ C ∧ v ∈ C then (if φ.edge u v ≠ CCCLabel.color c then (1 : ℝ) else 0)
              else if (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) then
                (if φ.edge u v ≠ CCCLabel.neg then (1 : ℝ) else 0)
              else 0) +
            (∑ u ∈ S, ∑ v ∈ S, if u ∉ C ∧ v ∉ C then B u v else 0) := by
          intro C hCsupp
          have ⟨hwC, hCS⟩ := mem_support_samplePivotCluster φ x hx rf c hwS hCsupp
          have hCcond : C.Nonempty ∧ C ⊆ S := ⟨⟨w, hwC⟩, hCS⟩
          rw [dite_eq_left hCcond, pmfExpect_map]
          have hdecomp : ∀ Φ : ChromaticClustering V L,
              (∑ u ∈ S, ∑ v ∈ S,
                if φ.edge u v ≠ (ChromaticClustering.overrideCluster C c Φ).val u v
                then (1 : ℝ) else 0) =
              (∑ u ∈ S, ∑ v ∈ S,
                if u = v then 0
                else if u ∈ C ∧ v ∈ C then (if φ.edge u v ≠ CCCLabel.color c then (1 : ℝ) else 0)
                else if (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) then
                  (if φ.edge u v ≠ CCCLabel.neg then (1 : ℝ) else 0)
                else 0) +
              (∑ u ∈ S \ C, ∑ v ∈ S \ C, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) := by
            intro Φ
            have hrem : (∑ u ∈ S \ C, ∑ v ∈ S \ C, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) =
                ∑ u ∈ S, ∑ v ∈ S,
                  if u ∉ C ∧ v ∉ C then (if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) else 0 := by
              rw [Finset.sdiff_eq_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases huC : u ∈ C
              · simp [huC]
              · simp only [huC, not_false_eq_true, ↓reduceIte, true_and, Finset.sum_filter]
            rw [hrem, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv
              by_cases huC : u ∈ C <;> simp [huC]
            · by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
              · simp [ChromaticClustering.overrideCluster_val_mem C c Φ huv huC hvC, huv, huC, hvC]
              · simp [ChromaticClustering.overrideCluster_val_cross C c Φ (Or.inl ⟨huC, hvC⟩),
                  huv, huC, hvC]
              · simp [ChromaticClustering.overrideCluster_val_cross C c Φ (Or.inr ⟨huC, hvC⟩),
                  huv, huC, hvC]
              · simp [ChromaticClustering.overrideCluster_val_not_mem C c Φ huC hvC, huv, huC, hvC]
          simp_rw [hdecomp]
          rw [pmfExpect_add, pmfExpect_const]
          have hlt : (S \ C).card < k := by
            rw [← hn]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.1 (heq ▸ hwS)).2 hwC⟩)
          have hIH := ih _ hlt (S \ C) (Finset.sdiff_subset.trans hSsub) rfl
          have hBrem : (∑ u ∈ S \ C, ∑ v ∈ S \ C, B u v) =
              ∑ u ∈ S, ∑ v ∈ S, if u ∉ C ∧ v ∉ C then B u v else 0 := by
            rw [Finset.sdiff_eq_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases huC : u ∈ C
            · simp [huC]
            · simp only [huC, not_false_eq_true, ↓reduceIte, true_and, Finset.sum_filter]
          linarith
        refine (pmfExpect_le_of_forall _ hstep).trans ?_
        rw [pmfExpect_add, pmfExpect_finset_sum, pmfExpect_finset_sum]
        refine add_le_add ?_ ?_
        · refine le_of_eq (Finset.sum_congr rfl fun u hu ↦ ?_)
          rw [pmfExpect_finset_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [pmfExpect_const]
          · simp only [huv, ↓reduceIte]
            exact (samplePivotCluster_edge_stats φ x hx rf c hu hv huv).2
        · refine le_of_eq (Finset.sum_congr rfl fun u hu ↦ ?_)
          rw [pmfExpect_finset_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [hB_self, pmfExpect_const]
          · have hmul : (fun C : Finset V ↦ if u ∉ C ∧ v ∉ C then B u v else 0) =
                fun C ↦ B u v * (if u ∉ C ∧ v ∉ C then (1 : ℝ) else 0) := by
              funext C; split_ifs <;> ring
            rw [hmul, pmfExpect_const_mul,
              (samplePivotCluster_edge_stats φ x hx rf c hu hv huv).1]
            ring
      refine (pmfExpect_le_of_forall _ hpivot).trans ?_
      have hunif : ∀ g : V → ℝ,
          pmfExpect (Cslib.Probability.PMF.uniformOfFinset S hS) g =
            (∑ w ∈ S, g w) / (S.card : ℝ) := by
        intro g
        rw [pmfExpect_eq_sum]
        have h1 : ∀ w : V, (Cslib.Probability.PMF.uniformOfFinset S hS w).toReal * g w =
            if w ∈ S then g w / (S.card : ℝ) else 0 := by
          intro w
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          split_ifs
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
          · simp
        simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_div]
      rw [hunif]
      have hcyc : ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, eCost φ x rf c w u v ≤
          ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
            (1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v) * B u v := by
        have h3 : ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
            (eCost φ x rf c w u v + eCost φ x rf c u v w + eCost φ x rf c v w u) ≤
            ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
              ((1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v) * B u v +
               (1 - pivotProb φ x rf c u v * pivotProb φ x rf c u w) * B v w +
               (1 - pivotProb φ x rf c v w * pivotProb φ x rf c v u) * B w u) :=
          Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
            htri u (hSsub hu) v (hSsub hv) w (hSsub hw)
        have hrot : ∀ f : V → V → V → ℝ,
            (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f u v w) = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f w u v := by
          intro f
          calc ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f u v w
              = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S, f u v w := Finset.sum_comm
            _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        have hrot2 : ∀ f : V → V → V → ℝ,
            (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f v w u) = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f w u v := by
          intro f
          calc ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f v w u
              = ∑ w ∈ S, ∑ v ∈ S, ∑ u ∈ S, f v w u :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ v ∈ S, ∑ w ∈ S, ∑ u ∈ S, f v w u := Finset.sum_comm
        simp only [Finset.sum_add_distrib] at h3
        rw [hrot (eCost φ x rf c), hrot2 (eCost φ x rf c)] at h3
        rw [hrot (fun a b d ↦ (1 - pivotProb φ x rf c a b * pivotProb φ x rf c a d) * B b d),
          hrot2 (fun a b d ↦ (1 - pivotProb φ x rf c a b * pivotProb φ x rf c a d) * B b d)] at h3
        linarith
      have hcomb : ∑ w ∈ S, ((∑ u ∈ S, ∑ v ∈ S, eCost φ x rf c w u v) +
          ∑ u ∈ S, ∑ v ∈ S, pivotProb φ x rf c w u * pivotProb φ x rf c w v * B u v) ≤
          (S.card : ℝ) * ∑ u ∈ S, ∑ v ∈ S, B u v := by
        rw [Finset.sum_add_distrib]
        calc (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, eCost φ x rf c w u v) +
              (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
                pivotProb φ x rf c w u * pivotProb φ x rf c w v * B u v)
            ≤ (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
                (1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v) * B u v) +
              (∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S,
                pivotProb φ x rf c w u * pivotProb φ x rf c w v * B u v) :=
              add_le_add hcyc le_rfl
          _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, B u v := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (S.card : ℝ) * ∑ u ∈ S, ∑ v ∈ S, B u v := by
              rw [Finset.sum_const, nsmul_eq_mul]
      exact (div_le_iff₀ hcard_pos).2 (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp [pmfExpect_const]

/-- Algorithm 2 (`alg:alg2`, `main.tex:306-346`): Pivot-Based Rounding across all color classes
`V_c = colorClass x c`. -/
noncomputable def pivotBasedRounding (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) : PMF (ChromaticClustering V L) :=
  (Cslib.Probability.PMF.pi fun c : L ↦ pivotColorOn φ x hx rf c (colorClass x c)).map
    (ChromaticClustering.mergeDisjoint (colorClass x) (pairwise_disjoint_colorClass hx))

/-- Helper: rewriting double indicator sums over a subset `A : Finset V`. -/
private theorem sum_ite_mem_pair (A : Finset V) (g : V → V → ℝ) :
    (∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ A then g u v else 0) =
      ∑ u ∈ A, ∑ v ∈ A, g u v := by
  have hinner : ∀ u : V, (∑ v : V, if u ∈ A ∧ v ∈ A then g u v else 0) =
      if u ∈ A then ∑ v ∈ A, g u v else 0 := by
    intro u
    by_cases hu : u ∈ A
    · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [hu]
  simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Expected objective decomposition of Algorithm 2 (`alg:alg2`) into unpaired edges (always set to
`γ`) plus color-wise pivot costs on `V_c × V_c`. -/
theorem pivotBasedRounding_expect_obj (φ : CCCInstance V L) (x : StandardLPSol V L)
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) :
    pmfExpect (pivotBasedRounding φ x hx rf) (fun Φ ↦ (obj φ Φ : ℝ)) =
      (1 / 2 : ℝ) *
        ((∑ u : V, ∑ v : V,
          if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
          else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
         ∑ c : L, pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
          (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
            if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)) := by
  have hdisj := pairwise_disjoint_colorClass hx
  unfold pivotBasedRounding
  rw [pmfExpect_obj_eq_half_sum]
  congr 1
  have hpair : ∀ u v : V,
      pmfExpect ((Cslib.Probability.PMF.pi fun c : L ↦
          pivotColorOn φ x hx rf c (colorClass x c)).map
          (ChromaticClustering.mergeDisjoint (colorClass x) hdisj))
        (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) =
      (if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
       else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
      ∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
        pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
          (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)
      else 0 := by
    intro u v
    rw [pmfExpect_map]
    by_cases hex : ∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c
    · rw [ite_eq_left hex, zero_add]
      rcases hex with ⟨c₀, hu0, hv0⟩
      have huniq : ∀ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c → c = c₀ := by
        intro c hc
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj hne) hc.1 hu0
      rw [Finset.sum_eq_single c₀]
      · rw [ite_eq_left ⟨hu0, hv0⟩]
        have hfn : ∀ Φs : L → ChromaticClustering V L,
            (if φ.edge u v ≠ (ChromaticClustering.mergeDisjoint (colorClass x) hdisj Φs).val u v
             then (1 : ℝ) else 0) =
            if φ.edge u v ≠ (Φs c₀).val u v then (1 : ℝ) else 0 := by
          intro Φs
          rw [ChromaticClustering.mergeDisjoint_val_mem (colorClass x) hdisj Φs hu0 hv0]
        simp_rw [hfn]
        have hproj := Cslib.Probability.PMF.pi_map_eval
          (fun c : L ↦ pivotColorOn φ x hx rf c (colorClass x c)) c₀
        rw [← hproj, pmfExpect_map]
      · intro c _ hne
        exact ite_eq_right fun hc ↦ hne (huniq c hc)
      · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
    · rw [ite_eq_right hex]
      have hsum0 : (∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
          pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
            (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hc ↦ hex ⟨c, hc⟩
      rw [hsum0, add_zero]
      by_cases huv : u = v
      · subst huv
        simp [pmfExpect_const]
      · have hfn : ∀ Φs : L → ChromaticClustering V L,
            (if φ.edge u v ≠ (ChromaticClustering.mergeDisjoint (colorClass x) hdisj Φs).val u v
             then (1 : ℝ) else 0) =
            if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0 := by
          intro Φs
          rw [ChromaticClustering.mergeDisjoint_val_not_mem (colorClass x) hdisj Φs huv
            (fun c hc ↦ hex ⟨c, hc⟩)]
          simp [huv]
        simp_rw [hfn]
        exact pmfExpect_const _ _
  simp_rw [hpair, Finset.sum_add_distrib]
  congr 1
  calc ∑ u : V, ∑ v : V, ∑ c : L,
        (if u ∈ colorClass x c ∧ v ∈ colorClass x c then
          pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
            (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) else 0)
      = ∑ c : L, ∑ u : V, ∑ v : V,
        (if u ∈ colorClass x c ∧ v ∈ colorClass x c then
          pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
            (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) else 0) := by
          exact (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ c : L, pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
          (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
            if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [sum_ite_mem_pair, pmfExpect_finset_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [pmfExpect_finset_sum]

/-! ### Algorithm 3: Cluster/Pivot-Based Rounding (`alg:mix`, `main.tex:347-355`) -/

/-- Algorithm 3 (`alg:mix`, `main.tex:347-355`): runs Algorithm 1 with probability `α / 2` and
Algorithm 2 with probability `1 - α / 2` (for `α ∈ [0, 2]`). -/
noncomputable def clusterPivotMix (φ : CCCInstance V L) (z : ClusterLPSol V L) (hz : z.Feasible)
    (rf : RoundingFuncs) (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    PMF (ChromaticClustering V L) :=
  (bernoulliPMF (α / 2) (by linarith) (by linarith)).bind fun b ↦
    if b then clusterBasedRounding z hz
    else pivotBasedRounding φ z.toStandardLPSol hz.toStandardLPFeasible rf

/-- Expected objective of Algorithm 3 (`alg:mix`) is the convex combination
`(α / 2) * E[Alg 1] + (1 - α / 2) * E[Alg 2]`. -/
theorem clusterPivotMix_expect_obj (φ : CCCInstance V L) (z : ClusterLPSol V L) (hz : z.Feasible)
    (rf : RoundingFuncs) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    pmfExpect (clusterPivotMix φ z hz rf α hα0 hα2) (fun Φ ↦ (obj φ Φ : ℝ)) =
      (α / 2) * pmfExpect (clusterBasedRounding z hz) (fun Φ ↦ (obj φ Φ : ℝ)) +
      (1 - α / 2) * pmfExpect (pivotBasedRounding φ z.toStandardLPSol hz.toStandardLPFeasible rf)
        (fun Φ ↦ (obj φ Φ : ℝ)) := by
  unfold clusterPivotMix
  rw [pmfExpect_bind, pmfExpect_eq_sum, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]

/-! ### Self-contained 3-approximation via Algorithm 2 on the standard LP -/

omit [DecidableEq V] in
/-- Single-triangle 3-approximation check for greedy Pivot-Based Rounding on a feasible standard
LP solution. -/
private theorem greedy_three_approx_triangle (φ : CCCInstance V L)
    (x : StandardLPSol V L) (hx : StandardLPFeasible x) (c : L)
    {u v w : V} (hu : u ∈ colorClass x c) (hv : v ∈ colorClass x c) (hw : w ∈ colorClass x c) :
    eCost φ x greedyRoundingFuncs c w u v +
      eCost φ x greedyRoundingFuncs c u v w +
      eCost φ x greedyRoundingFuncs c v w u ≤
      (1 - pivotProb φ x greedyRoundingFuncs c w u *
        pivotProb φ x greedyRoundingFuncs c w v) * (3 * lpEdgeCost φ x.xe u v) +
      (1 - pivotProb φ x greedyRoundingFuncs c u v *
        pivotProb φ x greedyRoundingFuncs c u w) * (3 * lpEdgeCost φ x.xe v w) +
      (1 - pivotProb φ x greedyRoundingFuncs c v w *
        pivotProb φ x greedyRoundingFuncs c v u) * (3 * lpEdgeCost φ x.xe w u) := by
  classical
  have hge_pos : ∀ a b : V, φ.edge a b = CCCLabel.color c →
      3 * x.xe a b c ≤ 3 * lpEdgeCost φ x.xe a b := fun a b h ↦ by
    rw [lpEdgeCost_of_color h]
  have hge_neg : ∀ a b : V, φ.edge a b = CCCLabel.neg →
      3 * (1 - x.xe a b c) ≤ 3 * lpEdgeCost φ x.xe a b := fun a b h ↦ by
    rw [lpEdgeCost_of_neg h]
    have hle : 1 - x.xe a b c ≤ ∑ d : L, (1 - x.xe a b d) :=
      Finset.single_le_sum (f := fun d : L ↦ 1 - x.xe a b d)
        (fun d _ ↦ by linarith [(hx.xe_bounds a b d).2]) (Finset.mem_univ c)
    linarith
  have hge_other : ∀ a ∈ colorClass x c, ∀ b : V, ∀ d : L,
      φ.edge a b = CCCLabel.color d → d ≠ c →
      (3 / 2 : ℝ) ≤ 3 * lpEdgeCost φ x.xe a b ∧
      3 * (1 - x.xe a b c) ≤ 3 * lpEdgeCost φ x.xe a b := by
    intro a ha b d hφ hd
    rw [mem_colorClass] at ha
    rw [lpEdgeCost_of_color hφ]
    have h1 := hx.evdom a b c
    have h2 := hx.one_sub_xv_le_xv_of_ne a hd
    have h3 := hx.evdom a b d
    exact ⟨by linarith, by linarith⟩
  have hnn : ∀ a b : V, 0 ≤ 3 * lpEdgeCost φ x.xe a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · cases hφ : φ.edge a b with
      | diag => exact absurd hφ (φ.edge_ne_diag hab)
      | color d => rw [lpEdgeCost_of_color hφ]; linarith [(hx.xe_bounds a b d).1]
      | neg =>
        rw [lpEdgeCost_of_neg hφ]
        have h0 : 0 ≤ ∑ d : L, (1 - x.xe a b d) :=
          Finset.sum_nonneg fun d _ ↦ by linarith [(hx.xe_bounds a b d).2]
        linarith
  -- Classify each of the 3 edges into 4 cases: `diag`, `color c`, `other`, `neg`.
  have hp_eq : ∀ a b : V,
      pivotProb φ x greedyRoundingFuncs c a b =
        match φ.edge a b with
        | CCCLabel.diag => 0
        | CCCLabel.color d => if d = c then 0 else 1
        | CCCLabel.neg => 1 := fun a b ↦ rfl
  -- Direct case split on the 3 edge signs `(s₁, s₂, s₃) ∈ {diag, pos, neg, other}³`.
  -- Express `p_{ab} ∈ {0, 1}` via boolean `isZero a b := φ.edge a b = diag ∨ φ.edge a b = color c`.
  have htri_uv := hx.triangle u v w c
  have htri_vw := hx.triangle v w u c
  have htri_wu := hx.triangle w u v c
  have hsym_uv := hx.xe_symm u v c
  have hsym_vw := hx.xe_symm v w c
  have hsym_wu := hx.xe_symm w u c
  have hnn_uv := hnn u v
  have hnn_vw := hnn v w
  have hnn_wu := hnn w u
  -- Evaluate `eCost` and `pivotProb` symmetrically.
  have he_p : ∀ a b : V, pivotProb φ x greedyRoundingFuncs c a b =
      pivotProb φ x greedyRoundingFuncs c b a := fun a b ↦ pivotProb_symm φ hx _ c a b
  -- Split by whether each pair is `diag`, `+` (`color c`), `-` (`neg`), or `∘` (`color d ≠ c`).
  have hself_bound : ∀ a ∈ colorClass x c, ∀ b : V,
      eCost φ x greedyRoundingFuncs c a a b ≤ 3 * lpEdgeCost φ x.xe a b := by
    intro a ha b
    unfold eCost
    rw [pivotProb_self]
    cases hφ : φ.edge a b with
    | diag =>
      have hab : a = b := (φ.eq_diag_iff a b).1 hφ
      subst hab; simp
    | color d =>
      dsimp only
      by_cases hd : d = c
      · subst hd
        rw [ite_eq_left rfl, hp_eq, hφ]
        dsimp only
        rw [ite_eq_left rfl]
        have := hnn a b; linarith
      · rw [ite_eq_right hd]
        linarith [(hge_other a ha b d hφ hd).1]
    | neg =>
      dsimp only
      rw [hp_eq, hφ]
      have := hnn a b; linarith
  by_cases huv_eq : u = v
  · subst huv_eq
    simp only [eCost_self, pivotProb_self, zero_mul, mul_zero, sub_zero, one_mul, zero_add,
      lpEdgeCost_self]
    rw [eCost_symm φ x _ c u w u, lpEdgeCost_symm φ hx.xe_symm w u]
    linarith [hself_bound u hu w]
  by_cases hvw_eq : v = w
  · subst hvw_eq
    simp only [eCost_self, pivotProb_self, zero_mul, mul_zero, sub_zero, one_mul, add_zero,
      lpEdgeCost_self]
    rw [eCost_symm φ x _ c v u v, lpEdgeCost_symm φ hx.xe_symm u v]
    linarith [hself_bound v hv u]
  by_cases hwu_eq : w = u
  · subst hwu_eq
    simp only [eCost_self, pivotProb_self, zero_mul, mul_zero, sub_zero, one_mul, add_zero,
      lpEdgeCost_self]
    rw [eCost_symm φ x _ c w v w, lpEdgeCost_symm φ hx.xe_symm v w]
    linarith [hself_bound w hw v]
  -- Now `u, v, w` are pairwise distinct; classify each of `uv, vw, wu` as `+`, `-`, or `∘`.
  have hcase : ∀ a b : V, a ≠ b →
      (φ.edge a b = CCCLabel.color c ∧ pivotProb φ x greedyRoundingFuncs c a b = 0 ∧
        3 * x.xe a b c ≤ 3 * lpEdgeCost φ x.xe a b) ∨
      (φ.edge a b = CCCLabel.neg ∧ pivotProb φ x greedyRoundingFuncs c a b = 1 ∧
        3 * (1 - x.xe a b c) ≤ 3 * lpEdgeCost φ x.xe a b) ∨
      (∃ d : L, d ≠ c ∧ φ.edge a b = CCCLabel.color d ∧
        pivotProb φ x greedyRoundingFuncs c a b = 1 ∧
        (a ∈ colorClass x c → (3 / 2 : ℝ) ≤ 3 * lpEdgeCost φ x.xe a b ∧
          3 * (1 - x.xe a b c) ≤ 3 * lpEdgeCost φ x.xe a b)) := by
    intro a b hab
    cases hφ : φ.edge a b with
    | diag => exact absurd hφ (φ.edge_ne_diag hab)
    | color d =>
      by_cases hd : d = c
      · subst hd; exact Or.inl ⟨rfl, by simp [hp_eq, hφ], hge_pos a b hφ⟩
      · exact Or.inr (Or.inr
          ⟨d, hd, rfl, by simp [hp_eq, hφ, hd], fun ha ↦ hge_other a ha b d hφ hd⟩)
    | neg => exact Or.inr (Or.inl ⟨rfl, by simp [hp_eq, hφ], hge_neg a b hφ⟩)
  -- Rewrite all reverse `pivotProb` to canonical orientations `(u, v)`, `(v, w)`, `(w, u)`.
  have hr1 : pivotProb φ x greedyRoundingFuncs c w v = pivotProb φ x greedyRoundingFuncs c v w :=
    he_p w v
  have hr2 : pivotProb φ x greedyRoundingFuncs c u w = pivotProb φ x greedyRoundingFuncs c w u :=
    he_p u w
  have hr3 : pivotProb φ x greedyRoundingFuncs c v u = pivotProb φ x greedyRoundingFuncs c u v :=
    he_p v u
  unfold eCost
  rw [hr1, hr2, hr3]
  rcases hcase u v huv_eq with ⟨h1, hp1, hb1⟩ | ⟨h1, hp1, hb1⟩ | ⟨d1, hd1, h1, hp1, hb1⟩ <;>
  rcases hcase v w hvw_eq with ⟨h2, hp2, hb2⟩ | ⟨h2, hp2, hb2⟩ | ⟨d2, hd2, h2, hp2, hb2⟩ <;>
  rcases hcase w u hwu_eq with ⟨h3, hp3, hb3⟩ | ⟨h3, hp3, hb3⟩ | ⟨d3, hd3, h3, hp3, hb3⟩
  all_goals
    try (have h1' := hb1 hu)
    try (have h2' := hb2 hv)
    try (have h3' := hb3 hw)
    simp only [h1, h2, h3, hp1, hp2, hp3, ↓reduceIte]
    try simp only [hd1, ↓reduceIte]
    try simp only [hd2, ↓reduceIte]
    try simp only [hd3, ↓reduceIte]
    linarith

/-- Greedy Pivot-Based Rounding applied to any feasible standard LP solution achieves expected
cost at most `3 * standardLPObj φ x`. -/
theorem pivotBasedRounding_greedy_three_approx (φ : CCCInstance V L)
    (x : StandardLPSol V L) (hx : StandardLPFeasible x) :
    pmfExpect (pivotBasedRounding φ x hx greedyRoundingFuncs) (fun Φ ↦ (obj φ Φ : ℝ)) ≤
      3 * standardLPObj φ x := by
  rw [pivotBasedRounding_expect_obj, standardLPObj_eq_half_sum]
  have hB_self : ∀ u : V, 3 * lpEdgeCost φ x.xe u u = 0 := fun u ↦ by simp
  have hcolor : ∀ c : L,
      pmfExpect (pivotColorOn φ x hx greedyRoundingFuncs c (colorClass x c))
        (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
          if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) ≤
      ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c, 3 * lpEdgeCost φ x.xe u v := fun c ↦
    pivotColorOn_expect_violations_le φ x hx greedyRoundingFuncs c
      (fun u v ↦ 3 * lpEdgeCost φ x.xe u v) hB_self
      (fun u hu v hv w hw ↦ greedy_three_approx_triangle φ x hx c hu hv hw)
      (colorClass x c) Finset.Subset.rfl
  have hunpaired : (∑ u : V, ∑ v : V,
      if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
      else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) ≤
      ∑ u : V, ∑ v : V,
        if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
        else 3 * lpEdgeCost φ x.xe u v := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hex hne
    · exact le_rfl
    · cases hφ : φ.edge u v with
      | diag => exact absurd hφ (φ.edge_ne_diag hne.2)
      | neg => exact absurd hφ hne.1
      | color c =>
        rw [lpEdgeCost_of_color hφ]
        have hnot : ¬ (x.xv u c < 1 / 2 ∧ x.xv v c < 1 / 2) := by
          intro h; exact hex ⟨c, (mem_colorClass x c u).2 h.1, (mem_colorClass x c v).2 h.2⟩
        have hge : 1 / 2 ≤ x.xe u v c := by
          by_cases hu : x.xv u c < 1 / 2
          · have hv : 1 / 2 ≤ x.xv v c := not_lt.1 fun h ↦ hnot ⟨hu, h⟩
            exact hv.trans (hx.evdom_right u v c)
          · exact (not_lt.1 hu).trans (hx.evdom u v c)
        linarith
    · by_cases huv : u = v
      · subst huv; simp
      · cases hφ : φ.edge u v with
        | diag => exact absurd hφ (φ.edge_ne_diag huv)
        | color c => rw [lpEdgeCost_of_color hφ]; linarith [(hx.xe_bounds u v c).1]
        | neg =>
          rw [lpEdgeCost_of_neg hφ]
          have hnn : 0 ≤ ∑ d : L, (1 - x.xe u v d) :=
            Finset.sum_nonneg fun d _ ↦ by linarith [(hx.xe_bounds u v d).2]
          linarith
  have hsum_paired : (∑ c : L, ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
      3 * lpEdgeCost φ x.xe u v) =
      ∑ u : V, ∑ v : V,
        if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 3 * lpEdgeCost φ x.xe u v
        else 0 := by
    have hdisj := pairwise_disjoint_colorClass hx
    calc ∑ c : L, ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c, 3 * lpEdgeCost φ x.xe u v
        = ∑ c : L, ∑ u : V, ∑ v : V,
            if u ∈ colorClass x c ∧ v ∈ colorClass x c then 3 * lpEdgeCost φ x.xe u v else 0 :=
          Finset.sum_congr rfl fun c _ ↦ (sum_ite_mem_pair (colorClass x c) _).symm
      _ = ∑ u : V, ∑ v : V, ∑ c : L,
            if u ∈ colorClass x c ∧ v ∈ colorClass x c then 3 * lpEdgeCost φ x.xe u v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hex : ∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c
          · rw [ite_eq_left hex]
            rcases hex with ⟨c₀, hu0, hv0⟩
            rw [Finset.sum_eq_single c₀]
            · rw [ite_eq_left ⟨hu0, hv0⟩]
            · intro c _ hne
              refine ite_eq_right fun hc ↦ hne ?_
              by_contra hne'
              exact Finset.disjoint_left.1 (hdisj hne') hc.1 hu0
            · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
          · rw [ite_eq_right hex]
            exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hc ↦ hex ⟨c, hc⟩
  have htot := add_le_add hunpaired (Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hcolor c)
  rw [hsum_paired, ← Finset.sum_add_distrib] at htot
  have hmerge : (∑ u : V, ((∑ v : V, if ∃ c, u ∈ colorClass x c ∧ v ∈ colorClass x c then 0
      else 3 * lpEdgeCost φ x.xe u v) +
      ∑ v : V, if ∃ c, u ∈ colorClass x c ∧ v ∈ colorClass x c then 3 * lpEdgeCost φ x.xe u v
      else 0)) = 3 * ∑ u : V, ∑ v : V, lpEdgeCost φ x.xe u v := by
    simp_rw [← Finset.sum_add_distrib]
    have hpt : ∀ u v : V,
        (if ∃ c, u ∈ colorClass x c ∧ v ∈ colorClass x c then 0 else 3 * lpEdgeCost φ x.xe u v) +
        (if ∃ c, u ∈ colorClass x c ∧ v ∈ colorClass x c then 3 * lpEdgeCost φ x.xe u v else 0) =
        3 * lpEdgeCost φ x.xe u v := fun u v ↦ by split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hmerge] at htot
  linarith

end PivotAlgorithm

/-- Every finite CCC instance with nonempty finite color set `L` admits a `3`-approximate
chromatic clustering `Φ` with `obj φ Φ ≤ 3 * opt φ`. -/
theorem exists_three_approx_clustering {V L : Type*} [Fintype V] [Finite L] [Nonempty L]
    [DecidableEq L] (φ : CCCInstance V L) :
    ∃ Φ : ChromaticClustering V L, obj φ Φ ≤ 3 * opt φ := by
  classical
  cases nonempty_fintype L
  rcases exists_optimal_standardLPSol φ with ⟨x, hx, _, hopt⟩
  have hexp := pivotBasedRounding_greedy_three_approx φ x hx
  rcases exists_mem_support_le_pmfExpect (pivotBasedRounding φ x hx greedyRoundingFuncs)
      (fun Φ ↦ (obj φ Φ : ℝ)) with ⟨Φ, _, hΦ⟩
  refine ⟨Φ, ?_⟩
  have hreal : (obj φ Φ : ℝ) ≤ (3 * opt φ : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hreal

end Papers.arxiv_2507_15417
