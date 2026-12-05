module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.RandomSubtreeDecomp
public import Papers.arxiv_2510_20288.RandomSubtreeRoot

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_20288.MajorizationPB
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Random-Subtree (RS) Algorithm on HST Metrics (`arXiv:2510.20288`, Section 3)

Completes Section 3 of `arXiv:2510.20288` (*Smoothed Analysis of Online Metric Matching with a
Single Sample: Beyond Metric Distortion*):

* Constructs the genuine causal online matching algorithm `rsAlg : OnlineMatchingAlg` for the
  Random-Subtree (`RS`) algorithm of Gupta–Lewi (ICALP 2012), proves `algCost rsAlg S R` equals
  `rsMixedCost`, and proves server-order invariance (`ServerPermInvariant`).
* Proves the inductive mixed-request bound `rs_hst_det_mixed_bound` (`main.tex` line 524) and
  specializes to `R' = ∅` to obtain **Lemma `lem:framework-hst-det`** (`rs_hst_det_bound`).
* Combines `rs_hst_det_bound` with `TauCeti.Probability.hasLaw_card_filter_mem_pi`,
  `poissonBinomial_mad_le_sqrt_sum`, and Cauchy–Schwarz to prove
  **Theorem `thm:cost-random-subtree`** (`cost_random_subtree`, `main.tex` lines 435–442).

## Main definitions

* `Papers.arxiv_2510_20288.rsAlg`: the causal randomized Random-Subtree online matching
  algorithm on any `Δ`-ary `α`-HST leaf metric.

## Main results

* `Papers.arxiv_2510_20288.rs_hst_det_mixed_bound`: mixed leaf+root inductive bound.
* `Papers.arxiv_2510_20288.rs_hst_det_bound`: Lemma `lem:framework-hst-det`.
* `Papers.arxiv_2510_20288.serverPermInvariant_rsAlg`: server-order invariance of `rsAlg`.
* `Papers.arxiv_2510_20288.cost_random_subtree`: Theorem `thm:cost-random-subtree`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Cslib.Probability.PMF TauCeti.Probability

/-! ### Inductive Bound for Mixed Leaf and Root Requests -/

section MixedInduction

variable {Δ : ℕ}

private lemma hstNode_ext {h : ℕ} {v w : HSTNode Δ h} (hd : v.1 = w.1)
    (hc : ∀ i : Fin v.1.1, v.2 i = w.2 ⟨i.1, hd ▸ i.2⟩) : v = w := by
  rcases v with ⟨dv, pv⟩
  rcases w with ⟨dw, pw⟩
  cases hd
  exact congrArg (Sigma.mk dv) (funext hc)

private lemma rsMixedCost_zero {m : ℕ} [Nonempty (Fin m)] {α : ℝ} (hα : 1 ≤ α)
    (S : Fin m → Fin 0 → Fin Δ) (Q : List (Option (Fin 0 → Fin Δ))) :
    ∀ avail : Finset (Fin m), rsMixedCost 0 α hα S avail Q = 0 := by
  induction Q with
  | nil => intro avail; exact rsMixedCost_nil 0 α hα S avail
  | cons q qs ih =>
    intro avail
    rw [rsMixedCost_cons]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [mixedReqDist_zero, ih, add_zero, mul_zero]

private lemma sum_geom_succ (ξ : ℝ) (h : ℕ) :
    1 + ξ * ∑ k ∈ Finset.range h, ξ ^ k = ∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ := by
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']

/-- Lift a height-`j` node of the depth-`h` HST into child `i` of the depth-`(h + 1)` HST. -/
private def liftNode (h : ℕ) (i : Fin Δ) (v : HSTNode Δ h) : HSTNode Δ (h + 1) :=
  ⟨⟨v.1.1 + 1, Nat.succ_lt_succ v.1.2⟩, Fin.cons (α := fun _ ↦ Fin Δ) i v.2⟩

private lemma sum_nodesAtHeight_succ_lt {h j : ℕ} (hj : j < h) (f : HSTNode Δ (h + 1) → ℝ) :
    ∑ w ∈ nodesAtHeight Δ (h + 1) j, f w =
      ∑ i : Fin Δ, ∑ v ∈ nodesAtHeight Δ h j, f (liftNode h i v) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w hw ↦
      have hw_h : h + 1 - w.1.1 = j := mem_nodesAtHeight_iff.1 hw
      have hw_le : w.1.1 ≤ h + 1 := Nat.le_of_lt_succ w.1.2
      have hw_pos : 0 < w.1.1 := by omega
      (w.2 ⟨0, hw_pos⟩,
        ⟨⟨w.1.1 - 1, by omega⟩,
          fun r ↦ w.2 ⟨r.1 + 1, by have hr : r.1 < w.1.1 - 1 := r.2; omega⟩⟩)) ?_ ?_ ?_ ?_
  · intro w hw
    have hw_h : h + 1 - w.1.1 = j := mem_nodesAtHeight_iff.1 hw
    have hw_le : w.1.1 ≤ h + 1 := Nat.le_of_lt_succ w.1.2
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, mem_nodesAtHeight_iff.2 ?_⟩
    change h - (w.1.1 - 1) = j
    omega
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : h + 1 - w₁.1.1 = j := mem_nodesAtHeight_iff.1 hw₁
    have h2 : h + 1 - w₂.1.1 = j := mem_nodesAtHeight_iff.1 hw₂
    have h1_le : w₁.1.1 ≤ h + 1 := Nat.le_of_lt_succ w₁.1.2
    have h2_le : w₂.1.1 ≤ h + 1 := Nat.le_of_lt_succ w₂.1.2
    have hfst : w₁.2 ⟨0, by omega⟩ = w₂.2 ⟨0, by omega⟩ := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    have hd : w₁.1 = w₂.1 := Fin.ext (by omega)
    refine hstNode_ext hd fun a ↦ ?_
    by_cases ha0 : a.1 = 0
    · have ha1 : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha1]
      exact hfst
    · have hfn : ∀ r : Fin (w₁.1.1 - 1),
          w₁.2 ⟨r.1 + 1, by have hr := r.2; omega⟩ =
            w₂.2 ⟨r.1 + 1, by have hr := r.2; omega⟩ := by
        intro r
        have hnode : (⟨⟨w₁.1.1 - 1, by omega⟩, fun r : Fin (w₁.1.1 - 1) ↦
              w₁.2 ⟨r.1 + 1, by have hr := r.2; omega⟩⟩ : HSTNode Δ h) =
            ⟨⟨w₂.1.1 - 1, by omega⟩, fun r : Fin (w₂.1.1 - 1) ↦
              w₂.2 ⟨r.1 + 1, by have hr := r.2; omega⟩⟩ := hsnd
        rcases w₁ with ⟨⟨d1, hd1⟩, p1⟩
        rcases w₂ with ⟨⟨d2, hd2⟩, p2⟩
        dsimp only at hd hnode ⊢
        have hdeq : d1 = d2 := congrArg Fin.val hd
        subst hdeq
        exact congrFun (eq_of_heq (Sigma.mk.inj hnode).2) r
      have ha_lt : a.1 < w₁.1.1 := a.2
      have hspec := hfn ⟨a.1 - 1, by omega⟩
      have ha1 : (⟨(a.1 - 1) + 1, by omega⟩ : Fin w₁.1.1) = a := Fin.ext (by dsimp; omega)
      have ha2 : (⟨(a.1 - 1) + 1, by omega⟩ : Fin w₂.1.1) = ⟨a.1, hd ▸ a.2⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [ha1, ha2] using hspec
  · rintro ⟨i, v⟩ hiv
    have hv_h : h - v.1.1 = j := mem_nodesAtHeight_iff.1 (Finset.mem_product.1 hiv).2
    have hv_le : v.1.1 ≤ h := Nat.le_of_lt_succ v.1.2
    refine ⟨liftNode h i v, mem_nodesAtHeight_iff.2 (by change h + 1 - (v.1.1 + 1) = j; omega), ?_⟩
    refine Prod.ext (by simp [liftNode]) ?_
    refine hstNode_ext (Fin.ext (by simp [liftNode])) fun r ↦ ?_
    have hr : r.1 < v.1.1 := by simpa [liftNode] using r.2
    simp only [liftNode]
    have hsucc : (⟨r.1 + 1, by omega⟩ : Fin (v.1.1 + 1)) = (⟨r.1, hr⟩ : Fin v.1.1).succ :=
      Fin.ext rfl
    rw [hsucc, Fin.cons_succ]
  · intro w hw
    have hw_h : h + 1 - w.1.1 = j := mem_nodesAtHeight_iff.1 hw
    have hw_le : w.1.1 ≤ h + 1 := Nat.le_of_lt_succ w.1.2
    congr 1
    dsimp only [liftNode]
    refine hstNode_ext (Fin.ext (by change w.1.1 = (w.1.1 - 1) + 1; omega)) fun a ↦ ?_
    have ha_lt : a.1 < w.1.1 := a.2
    by_cases ha0 : a.1 = 0
    · have ha1 : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha1]
      rfl
    · have hidx : (⟨a.1, by omega⟩ : Fin ((w.1.1 - 1) + 1)) =
          (⟨a.1 - 1, by omega⟩ : Fin (w.1.1 - 1)).succ := Fin.ext (by simp; omega)
      change w.2 a = Fin.cons (α := fun _ ↦ Fin Δ) _ _ ⟨a.1, by omega⟩
      rw [hidx, Fin.cons_succ]
      exact congrArg w.2 (Fin.ext (by change a.1 = (a.1 - 1) + 1; omega))

private lemma sum_nodesAtHeight_top (h : ℕ) (f : HSTNode Δ (h + 1) → ℝ) :
    ∑ w ∈ nodesAtHeight Δ (h + 1) h, f w =
      ∑ i : Fin Δ, f ⟨⟨1, by omega⟩, fun _ ↦ i⟩ := by
  refine Finset.sum_bij (fun w hw ↦
      have hw_h : h + 1 - w.1.1 = h := mem_nodesAtHeight_iff.1 hw
      w.2 ⟨0, by have := w.1.2; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : h + 1 - w₁.1.1 = h := mem_nodesAtHeight_iff.1 hw₁
    have h2 : h + 1 - w₂.1.1 = h := mem_nodesAtHeight_iff.1 hw₂
    have h1_le : w₁.1.1 ≤ h + 1 := Nat.le_of_lt_succ w₁.1.2
    have h2_le : w₂.1.1 ≤ h + 1 := Nat.le_of_lt_succ w₂.1.2
    have hd : w₁.1 = w₂.1 := Fin.ext (by omega)
    refine hstNode_ext hd fun a ↦ ?_
    have ha1 : a = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [ha1]
    exact heq
  · intro i _
    refine ⟨⟨⟨1, by omega⟩, fun _ ↦ i⟩,
      mem_nodesAtHeight_iff.2 (by change h + 1 - 1 = h; omega), rfl⟩
  · intro w hw
    have hw_h : h + 1 - w.1.1 = h := mem_nodesAtHeight_iff.1 hw
    have hw_le : w.1.1 ≤ h + 1 := Nat.le_of_lt_succ w.1.2
    have hd1 : w.1.1 = 1 := by omega
    congr 1
    refine hstNode_ext (Fin.ext hd1) fun a ↦ ?_
    have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [ha]

private lemma availSubtreeCount_lift {m h : ℕ} (S : Fin m → Fin (h + 1) → Fin Δ)
    (avail : Finset (Fin m)) (i : Fin Δ) (v : HSTNode Δ h) :
    availSubtreeCount (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = i) v =
      availSubtreeCount S avail (liftNode h i v) := by
  rw [availSubtreeCount_eq_card, availSubtreeCount_eq_card]
  unfold liftNode
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hs, hs0⟩, hall⟩
    refine ⟨hs, fun j ↦ ?_⟩
    refine Fin.cases hs0 (fun r ↦ ?_) j
    exact hall r
  · rintro ⟨hs, hall⟩
    refine ⟨⟨hs, hall 0⟩, fun r ↦ ?_⟩
    exact hall r.succ

private lemma topRootCount_map_zero {h : ℕ} (Q : List (Option (Fin (h + 1) → Fin Δ))) :
    topRootCount (Q.map (Option.map fun u ↦ u 0)) = mixedRootCount Q := by
  rw [topRootCount_eq_countP, mixedRootCount_eq_countP]
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp [ih]

private lemma topLeafCount_map_zero {h : ℕ} (Q : List (Option (Fin (h + 1) → Fin Δ))) (i : Fin Δ) :
    topLeafCount (Q.map (Option.map fun u ↦ u 0)) i =
      mixedReqSubtreeCount Q ⟨⟨1, by omega⟩, fun _ ↦ i⟩ := by
  rw [topLeafCount_eq_countP, mixedReqSubtreeCount_eq_countP]
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none =>
      simp only [List.map_cons, Option.map_none, List.countP_cons] at ih ⊢
      have hfalse : (none == some i) = false := rfl
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih
    | some u =>
      simp only [List.map_cons, Option.map_some, List.countP_cons] at ih ⊢
      have heq : (some (u 0) == some i) =
          decide (∀ j : Fin 1, u ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ (by omega))⟩ = i) := by
        by_cases h0 : u 0 = i
        · simp [h0]
        · simp [h0]
      rw [heq, ih]

private lemma availSubtreeCount_top {m h : ℕ} (S : Fin m → Fin (h + 1) → Fin Δ)
    (avail : Finset (Fin m)) (i : Fin Δ) :
    (avail.filter fun s ↦ S s 0 = i).card =
      availSubtreeCount S avail ⟨⟨1, by omega⟩, fun _ ↦ i⟩ := by
  rw [availSubtreeCount_eq_card]
  congr 1
  ext s
  simp only [Finset.mem_filter, Fin.forall_fin_one]
  rfl

/-- Stronger inductive bound for `lem:framework-hst-det` with mixed leaf and root requests
(`main.tex` line 524). -/
theorem rs_hst_det_mixed_bound {m : ℕ} [Nonempty (Fin m)] {α : ℝ} (hα : 2 ≤ α) :
    ∀ (h : ℕ) (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m))
      (Q : List (Option (Fin h → Fin Δ))),
      Q.length ≤ avail.card →
      let ξ : ℝ := (harmonic Δ : ℝ) / α
      rsMixedCost h α (by linarith) S avail Q ≤
        3 * (harmonic Δ : ℝ) *
          ((mixedRootCount Q : ℝ) * (∑ j ∈ Finset.range h, ξ ^ j) +
            ∑ j ∈ Finset.range h,
              (∑ v ∈ nodesAtHeight Δ h j,
                ((mixedReqSubtreeCount Q v - availSubtreeCount S avail v : ℕ) : ℝ)) /
                α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by
  intro h
  induction h with
  | zero =>
    intro S avail Q _
    simp [rsMixedCost_zero]
  | succ h ih =>
    intro S avail Q hcap
    dsimp only
    set ξ : ℝ := (harmonic Δ : ℝ) / α
    have : Nonempty (Fin Δ) := ⟨S (Classical.arbitrary (Fin m)) 0⟩
    have hα1 : 1 ≤ α := by linarith
    have hα_pos : 0 < α := by linarith
    have hH_nonneg : (0 : ℝ) ≤ (harmonic Δ : ℝ) := by
      simpa [harmonic_zero] using harmonic_mono (Nat.zero_le Δ)
    have hξ_nonneg : 0 ≤ ξ := div_nonneg hH_nonneg hα_pos.le
    set a : Fin Δ → ℕ := fun i ↦ (avail.filter fun s ↦ S s 0 = i).card
    have ha_sum : ∑ i : Fin Δ, a i = avail.card := by
      have hpart : avail =
          Finset.univ.biUnion (fun i : Fin Δ ↦ avail.filter fun s ↦ S s 0 = i) := by
        ext s; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
          (fun i : Fin Δ ↦ avail.filter fun s ↦ S s 0 = i) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro s hs1 hs2
        exact hij ((Finset.mem_filter.1 hs1).2.symm.trans (Finset.mem_filter.1 hs2).2)
      conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
    have hcap_a : Q.length ≤ ∑ i : Fin Δ, a i := ha_sum.symm ▸ hcap
    have hsum_route_one :
        ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal = 1 := by
      have ht := (rsTopRoute h a Q).tsum_coe
      rw [tsum_fintype] at ht
      have := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_sum (fun c _ ↦ PMF.apply_ne_top _ c), ENNReal.toReal_one] at this
      exact this
    have hbeta : subtreeDepthTail (h + 1) α ≤ 1 := subtreeDepthTail_le_one (h + 1) hα
    -- Step 1: Apply repaired Fact 4.8 and bound each term in the support by the IH.
    let lowerSum : ℝ :=
      ∑ j ∈ Finset.range h,
        (∑ w ∈ nodesAtHeight Δ (h + 1) j,
          ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
          α ^ (h + 1 - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)
    have hchoice_ub : ∀ choice : Fin Q.length → Fin Δ,
        (rsTopRoute h a Q choice).toReal *
          (α⁻¹ * (∑ i : Fin Δ,
              rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)) +
            (2 + subtreeDepthTail (h + 1) α) *
              (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) ≤
        (rsTopRoute h a Q choice).toReal *
          (3 * (∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ) *
              (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
            3 * (harmonic Δ : ℝ) * lowerSum) := by
      intro choice
      by_cases h0 : rsTopRoute h a Q choice = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsupp : choice ∈ (rsTopRoute h a Q).support := (PMF.mem_support_iff _ _).2 h0
        obtain ⟨hlen, hroot, hsub⟩ := rsTopRoute_support_props Q a hcap_a choice hsupp
        have hsub_ih : ∑ i : Fin Δ,
            rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i) ≤
            3 * (harmonic Δ : ℝ) *
              ((∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) * (∑ k ∈ Finset.range h, ξ ^ k) +
                ∑ j ∈ Finset.range h,
                  (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                    ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                    α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by
          calc
            ∑ i : Fin Δ, rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)
              ≤ ∑ i : Fin Δ, 3 * (harmonic Δ : ℝ) *
                  ((mixedRootCount (routedSubReqs Q choice i) : ℝ) * (∑ k ∈ Finset.range h, ξ ^ k) +
                    ∑ j ∈ Finset.range h,
                      (∑ v ∈ nodesAtHeight Δ h j,
                        ((mixedReqSubtreeCount (routedSubReqs Q choice i) v -
                          availSubtreeCount (fun s k ↦ S s k.succ)
                            (avail.filter fun s ↦ S s 0 = i) v : ℕ) : ℝ)) /
                        α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) :=
                Finset.sum_le_sum fun i _ ↦ ih _ _ _ (hlen i)
            _ = 3 * (harmonic Δ : ℝ) *
                  ((∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) *
                      (∑ k ∈ Finset.range h, ξ ^ k) +
                    ∑ j ∈ Finset.range h,
                      (∑ i : Fin Δ, ∑ v ∈ nodesAtHeight Δ h j,
                        ((mixedReqSubtreeCount (routedSubReqs Q choice i) v -
                          availSubtreeCount S avail (liftNode h i v) : ℕ) : ℝ)) /
                        α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                congr 1
                · refine congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ by rw [hroot i])
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp_rw [← Finset.sum_mul, ← Finset.sum_div, availSubtreeCount_lift]
            _ ≤ 3 * (harmonic Δ : ℝ) *
                  ((∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) *
                      (∑ k ∈ Finset.range h, ξ ^ k) +
                    ∑ j ∈ Finset.range h,
                      (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                        ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                        α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by
                gcongr with j hj
                rw [sum_nodesAtHeight_succ_lt (Finset.mem_range.1 hj)]
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
                exact_mod_cast Nat.sub_le_sub_right (hsub i v) _
        have hscaled : α⁻¹ * (∑ i : Fin Δ,
              rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)) ≤
            3 * (ξ * ∑ k ∈ Finset.range h, ξ ^ k) *
              (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
            3 * (harmonic Δ : ℝ) * lowerSum := by
          calc
            α⁻¹ * (∑ i : Fin Δ, rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i))
              ≤ α⁻¹ * (3 * (harmonic Δ : ℝ) *
                  ((∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) *
                      (∑ k ∈ Finset.range h, ξ ^ k) +
                    ∑ j ∈ Finset.range h,
                      (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                        ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                        α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ))) := by
                gcongr
            _ = 3 * (ξ * ∑ k ∈ Finset.range h, ξ ^ k) *
                  (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
                3 * (harmonic Δ : ℝ) * lowerSum := by
                have hlow : α⁻¹ * ∑ j ∈ Finset.range h,
                    (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                      ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                      α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) = lowerSum := by
                  unfold lowerSum
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjlt : j < h := Finset.mem_range.1 hj
                  have hexp : h + 1 - j - 1 = (h - j - 1) + 1 := by omega
                  rw [hexp, pow_succ]
                  field_simp [hα_pos.ne']
                calc
                  α⁻¹ * (3 * (harmonic Δ : ℝ) *
                      ((∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) *
                          (∑ k ∈ Finset.range h, ξ ^ k) +
                        ∑ j ∈ Finset.range h,
                          (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                            ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                            α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)))
                    = 3 * (α⁻¹ * (harmonic Δ : ℝ)) * (∑ k ∈ Finset.range h, ξ ^ k) *
                        (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
                      3 * (harmonic Δ : ℝ) * (α⁻¹ * ∑ j ∈ Finset.range h,
                        (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                          ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                          α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by ring
                  _ = 3 * (ξ * ∑ k ∈ Finset.range h, ξ ^ k) *
                        (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
                      3 * (harmonic Δ : ℝ) * lowerSum := by
                      rw [hlow, show α⁻¹ * (harmonic Δ : ℝ) = ξ by simp [ξ, div_eq_inv_mul]]
                      ring
        have hinc_nonneg : 0 ≤ ∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hgeom := sum_geom_succ ξ h
        nlinarith [hscaled, hbeta, hinc_nonneg, hgeom]
    -- Step 2: Sum over `choice`, apply `sum_routedIncomingCount_eq_rsTopTraversals`.
    have htop_bound : ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
          (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) ≤
        (harmonic Δ : ℝ) *
          ((mixedRootCount Q : ℝ) +
            ∑ w ∈ nodesAtHeight Δ (h + 1) h,
              ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) := by
      rw [sum_routedIncomingCount_eq_rsTopTraversals Q a hcap_a]
      have hre := rs_root_edge_bound a (Q.map (Option.map fun u ↦ u 0)) (by simpa using hcap_a)
      rw [topRootCount_map_zero] at hre
      have htop_sum : ∑ w ∈ nodesAtHeight Δ (h + 1) h,
          ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ) =
          ∑ i : Fin Δ, ((topLeafCount (Q.map (Option.map fun u ↦ u 0)) i - a i : ℕ) : ℝ) := by
        rw [sum_nodesAtHeight_top]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a]
        rw [topLeafCount_map_zero, availSubtreeCount_top]
      rwa [← htop_sum] at hre
    have hgeom_nonneg : 0 ≤ ∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hξ_nonneg _
    calc
      rsMixedCost (h + 1) α hα1 S avail Q
        ≤ ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
            (α⁻¹ * (∑ i : Fin Δ,
                rsMixedCost h α hα1 (fun s k ↦ S s k.succ)
                  (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)) +
              (2 + subtreeDepthTail (h + 1) α) *
                (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) :=
          rs_fact_4_8_le hα1 S Q avail hcap
      _ ≤ ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
            (3 * (∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ) *
                (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) +
              3 * (harmonic Δ : ℝ) * lowerSum) :=
          Finset.sum_le_sum fun choice _ ↦ hchoice_ub choice
      _ = 3 * (∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ) *
            (∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
              (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) +
          3 * (harmonic Δ : ℝ) * lowerSum := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum (s := Finset.univ)]
            refine Finset.sum_congr rfl fun choice _ ↦ by ring
          · rw [← Finset.sum_mul, hsum_route_one, one_mul]
      _ ≤ 3 * (∑ ℓ ∈ Finset.range (h + 1), ξ ^ ℓ) *
            ((harmonic Δ : ℝ) *
              ((mixedRootCount Q : ℝ) +
                ∑ w ∈ nodesAtHeight Δ (h + 1) h,
                  ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ))) +
          3 * (harmonic Δ : ℝ) * lowerSum := by
          gcongr
      _ = 3 * (harmonic Δ : ℝ) *
            ((mixedRootCount Q : ℝ) * (∑ j ∈ Finset.range (h + 1), ξ ^ j) +
              ∑ j ∈ Finset.range (h + 1),
                (∑ w ∈ nodesAtHeight Δ (h + 1) j,
                  ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
                  α ^ (h + 1 - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) := by
          have hsplit := Finset.sum_range_succ (fun j ↦
            (∑ w ∈ nodesAtHeight Δ (h + 1) j,
              ((mixedReqSubtreeCount Q w - availSubtreeCount S avail w : ℕ) : ℝ)) /
              α ^ (h + 1 - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)) h
          have hpow0 : h + 1 - h - 1 = 0 := by omega
          rw [hsplit, hpow0, pow_zero, div_one]
          dsimp only [lowerSum]
          ring

end MixedInduction

/-! ### Causal `OnlineMatchingAlg` Instance, Server-Order Invariance & Main Section 3 Theorems -/

section RSOnline

variable {Δ h : ℕ} {α : ℝ} {hα : 1 ≤ α}

private lemma rsStep_runPrefix_invariants {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα) :
    ∀ (k : ℕ) (hk : k ≤ n) (p : (Fin k → Fin n) × Finset (Fin n)),
      p ∈ (runPrefix (fun _ ↦ PMF.pure (Finset.univ : Finset (Fin n)))
        (fun t S' avail r ↦
          have : Nonempty (Fin n) := ⟨t⟩
          PMF.map (fun s ↦ (s, avail.erase s))
            (rsStep h (fun i ↦ (S' i).coords) avail (some r.coords))) S R k hk).support →
      p.2.card = n - k ∧ (∀ i : Fin k, p.1 i ∉ p.2) ∧ Function.Injective p.1 := by
  intro k
  induction k with
  | zero =>
    intro hk p hp
    simp only [runPrefix_zero, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hp
    rcases hp with ⟨_, rfl, rfl⟩
    exact ⟨by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk p hp
    simp only [runPrefix_succ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨⟨m, av⟩, hm, ⟨s, av'⟩, ⟨s₀, hs₀, heq_pair⟩, rfl⟩
    cases heq_pair
    obtain ⟨hcard, hnot, hinj⟩ := ih (Nat.le_of_succ_le hk) (m, av) hm
    have hav_ne : av.Nonempty :=
      Finset.card_pos.1 (hcard.symm ▸ Nat.sub_pos_of_lt (Nat.lt_of_succ_le hk))
    have : Nonempty (Fin n) := ⟨⟨k, hk⟩⟩
    have hs_mem : s ∈ av := rsStep_support_subset h _ _ _ hav_ne s hs₀
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [Finset.card_erase_of_mem hs_mem, hcard]; omega
    · intro i
      dsimp only
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [Fin.snoc_castSucc, Finset.mem_erase, not_and]
        intro _; exact hnot j
    · intro i₁ i₂ heq
      dsimp only at heq
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ heq
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j₂ heq' ↦ ?_) i₂
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
        exact absurd (by dsimp only; rw [← heq']; exact hs_mem) (hnot j₂)
      · refine Fin.lastCases (fun heq' ↦ ?_) (fun j₂ heq' ↦ ?_) i₂
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
          exact absurd (by dsimp only; rw [heq']; exact hs_mem) (hnot j₁)
        · simp only [Fin.snoc_castSucc] at heq'
          exact congrArg Fin.castSucc (hinj heq')

/-- The causal randomized Random-Subtree (`RS`) online metric matching algorithm on a `Δ`-ary
`α`-HST leaf metric (`main.tex` lines 429–432). -/
noncomputable def rsAlg (n : ℕ) : OnlineMatchingAlg (HSTLeaf Δ h α hα) n where
  State := Finset (Fin n)
  init _ := PMF.pure Finset.univ
  step t S avail r :=
    have : Nonempty (Fin n) := ⟨t⟩
    PMF.map (fun s ↦ (s, avail.erase s))
      (rsStep h (fun i ↦ (S i).coords) avail (some r.coords))
  valid S R f hf := by
    simp only [runSeq_eq, PMF.mem_support_map_iff] at hf
    rcases hf with ⟨⟨m, av⟩, hm, rfl⟩
    exact Finite.injective_iff_bijective.1 (rsStep_runPrefix_invariants S R n le_rfl (m, av) hm).2.2

/-- Expected cost of `rsAlg` equals `rsMixedCost` on the full leaf request list. -/
lemma algCost_rsAlg_eq_rsMixedCost {n : ℕ} [Nonempty (Fin n)]
    (S R : Fin n → HSTLeaf Δ h α hα) :
    algCost (rsAlg (Δ := Δ) (h := h) (hα := hα) n) S R =
      rsMixedCost h α hα (fun i ↦ (S i).coords) Finset.univ
        (List.ofFn fun i : Fin n ↦ some (R i).coords) := by
  let rsInit : (Fin n → HSTLeaf Δ h α hα) → PMF (Finset (Fin n)) :=
    fun _ ↦ PMF.pure Finset.univ
  let rsStepK : Fin n → (Fin n → HSTLeaf Δ h α hα) → Finset (Fin n) → HSTLeaf Δ h α hα →
      PMF (Fin n × Finset (Fin n)) :=
    fun t S' avail r ↦
      have : Nonempty (Fin n) := ⟨t⟩
      PMF.map (fun s ↦ (s, avail.erase s))
        (rsStep h (fun i ↦ (S' i).coords) avail (some r.coords))
  let Qrem : (k : ℕ) → k ≤ n → List (Option (Fin h → Fin Δ)) :=
    fun k hk ↦ List.ofFn fun i : Fin (n - k) ↦ some (R ⟨k + i.1, by omega⟩).coords
  have htele : ∀ (k : ℕ) (hk : k ≤ n),
      ∑ p : (Fin k → Fin n) × Finset (Fin n),
          (runPrefix rsInit rsStepK S R k hk p).toReal *
            ((∑ i : Fin k, dist (S (p.1 i)) (R ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) +
              rsMixedCost h α hα (fun i ↦ (S i).coords) p.2 (Qrem k hk)) =
        rsMixedCost h α hα (fun i ↦ (S i).coords) Finset.univ (Qrem 0 (Nat.zero_le n)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [runPrefix_zero, Cslib.Probability.PMF.sum_map_mul]
      simp only [rsInit, PMF.pure_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [Finset.sum_eq_single Finset.univ]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk
      rw [← ih (Nat.le_of_succ_le hk), runPrefix_succ, Cslib.Probability.PMF.sum_bind_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      have hqcons : Qrem k (Nat.le_of_succ_le hk) =
          some (R ⟨k, hk⟩).coords :: Qrem (k + 1) hk := by
        refine List.ext_getElem (by simp [Qrem]; omega) fun i h1 h2 ↦ ?_
        cases i with
        | zero => simp [Qrem]
        | succ i =>
          simp only [Qrem, List.getElem_cons_succ, List.getElem_ofFn]
          congr 2
          exact congrArg R (Fin.ext (by dsimp; omega))
      dsimp only [rsStepK]
      rw [PMF.map_comp, Cslib.Probability.PMF.sum_map_mul, hqcons]
      have hinst : (⟨⟨k, hk⟩⟩ : Nonempty (Fin n)) = (inferInstance : Nonempty (Fin n)) :=
        Subsingleton.elim _ _
      rw [hinst]
      set p_s := rsStep h (fun i ↦ (S i).coords) p.2 (some (R ⟨k, hk⟩).coords)
      have hcost : rsMixedCost h α hα (fun i ↦ (S i).coords) p.2
            (some (R ⟨k, hk⟩).coords :: Qrem (k + 1) hk) =
          ∑ s : Fin n, (p_s s).toReal *
            (dist (S s) (R ⟨k, hk⟩) +
              rsMixedCost h α hα (fun i ↦ (S i).coords) (p.2.erase s) (Qrem (k + 1) hk)) := by
        rw [rsMixedCost_cons]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mixedReqDist_some, dist_comm]
      have hsum_step : ∑ s : Fin n, (p_s s).toReal = 1 := by
        have ht := p_s.tsum_coe
        rw [tsum_fintype] at ht
        have := congrArg ENNReal.toReal ht
        rw [ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top _ s), ENNReal.toReal_one] at this
        exact this
      rw [hcost]
      have hsplit : ∑ s : Fin n, (p_s s).toReal *
            ((∑ i : Fin (k + 1),
              dist (S (Fin.snoc (α := fun _ ↦ Fin n) p.1 s i))
                (R ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) +
              rsMixedCost h α hα (fun i ↦ (S i).coords) (p.2.erase s) (Qrem (k + 1) hk)) =
          ∑ s : Fin n, (p_s s).toReal *
            (∑ i : Fin k, dist (S (p.1 i)) (R ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)) +
          ∑ s : Fin n, (p_s s).toReal *
            (dist (S s) (R ⟨k, hk⟩) +
              rsMixedCost h α hα (fun i ↦ (S i).coords) (p.2.erase s) (Qrem (k + 1) hk)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        ring
      change ∑ s : Fin n, (p_s s).toReal * _ = _
      simp only [Function.comp_apply]
      rw [hsplit, ← Finset.sum_mul, hsum_step, one_mul]
  have hn := htele n le_rfl
  have hqn : Qrem n le_rfl = [] := by
    simp [Qrem]
  have hq0 : Qrem 0 (Nat.zero_le n) = List.ofFn fun i : Fin n ↦ some (R i).coords := by
    simp only [Qrem]
    have h0 : n - 0 = n := Nat.sub_zero n
    cases h0
    refine List.ofFn_inj.2 (funext fun i ↦ ?_)
    simp
  rw [hqn, hq0] at hn
  simp only [rsMixedCost_nil, add_zero] at hn
  rw [← hn, algCost_eq, OnlineMatchingAlg.run_eq, runSeq_eq]
  change ∑ f : Fin n → Fin n, (PMF.map Prod.fst (runPrefix rsInit rsStepK S R n le_rfl) f).toReal *
      ∑ i : Fin n, dist (S (f i)) (R i) = _
  rw [Cslib.Probability.PMF.sum_map_mul]

private lemma pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

/-- Distributional server-permutation equivariance of `rsAlg`. -/
theorem rsAlg_run_comp_perm (n : ℕ) (S R : Fin n → HSTLeaf Δ h α hα) (τ : Equiv.Perm (Fin n)) :
    (rsAlg (Δ := Δ) (h := h) (hα := hα) n).run S R =
      ((rsAlg (Δ := Δ) (h := h) (hα := hα) n).run (S ∘ τ) R).map (fun f ↦ τ ∘ f) := by
  by_cases hn : n = 0
  · subst hn
    have hS : S ∘ τ = S := funext fun i ↦ Fin.elim0 i
    have hid : (fun f : Fin 0 → Fin 0 ↦ τ ∘ f) = id := by
      funext f; funext i; exact Fin.elim0 i
    rw [hS, hid, PMF.map_id]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hstep_ne : ∀ (h' : ℕ) (S' : Fin n → Fin h' → Fin Δ) (avail : Finset (Fin n))
        (q : Option (Fin h' → Fin Δ)), avail.Nonempty →
        rsStep h' (S' ∘ τ) (avail.map τ.symm.toEmbedding) q =
          PMF.map τ.symm (rsStep h' S' avail q) := by
      intro h'
      induction h' with
      | zero =>
        intro S' avail q hne
        have hne' : (avail.map τ.symm.toEmbedding).Nonempty := hne.map
        rw [rsStep_zero, rsStep_zero]
        simp only [hne, hne', ↓reduceDIte]
        ext s
        rw [PMF.map_apply, tsum_eq_single (τ s)]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte, uniformOfFinset_apply, Finset.mem_map,
            Equiv.coe_toEmbedding, Finset.card_map]
          by_cases hmem : τ s ∈ avail
          · have hmem' : ∃ a ∈ avail, τ.symm a = s := ⟨τ s, hmem, by simp⟩
            simp [hmem, hmem']
          · have hnot : ¬ ∃ a ∈ avail, τ.symm a = s := by
              rintro ⟨a, ha, rfl⟩
              rw [Equiv.apply_symm_apply] at hmem
              exact hmem ha
            simp [hmem, hnot]
        · intro b hb
          have hne_eq : s ≠ τ.symm b := fun h ↦ hb (by rw [h]; simp)
          simp [hne_eq]
      | succ h' ih' =>
        intro S' avail q hne
        have hfilt_eq : ∀ j : Fin Δ,
            (avail.map τ.symm.toEmbedding).filter (fun s ↦ (S' ∘ τ) s 0 = j) =
              (avail.filter fun s ↦ S' s 0 = j).map τ.symm.toEmbedding := by
          intro j; ext s
          simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, h0⟩
            exact ⟨a, ⟨ha, by simpa using h0⟩, rfl⟩
          · rintro ⟨a, ⟨ha, h0⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, by simpa using h0⟩
        have hact_eq : (Finset.univ.filter fun j : Fin Δ ↦
              ((avail.map τ.symm.toEmbedding).filter fun s ↦ (S' ∘ τ) s 0 = j).Nonempty) =
            (Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S' s 0 = j).Nonempty) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfilt_eq j, Finset.map_nonempty]
        have hact_ne : (Finset.univ.filter fun j : Fin Δ ↦
            (avail.filter fun s ↦ S' s 0 = j).Nonempty).Nonempty := by
          rcases hne with ⟨s, hs⟩
          exact ⟨S' s 0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩⟩⟩
        have hact_ne' : (Finset.univ.filter fun j : Fin Δ ↦
            ((avail.map τ.symm.toEmbedding).filter fun s ↦ (S' ∘ τ) s 0 = j).Nonempty).Nonempty :=
          hact_eq.symm ▸ hact_ne
        cases q with
        | none =>
          rw [rsStep_succ_none, rsStep_succ_none]
          simp only [hact_ne, hact_ne', ↓reduceDIte]
          rw [PMF.map_bind]
          have hunif : uniformOfFinset (Finset.univ.filter fun j : Fin Δ ↦
                ((avail.map τ.symm.toEmbedding).filter fun s ↦ (S' ∘ τ) s 0 = j).Nonempty)
                hact_ne' =
              uniformOfFinset (Finset.univ.filter fun j : Fin Δ ↦
                (avail.filter fun s ↦ S' s 0 = j).Nonempty) hact_ne := by
            ext j; simp only [uniformOfFinset_apply, hact_eq]
          rw [hunif]
          refine pmf_bind_congr_support _ _ _ fun j hj ↦ ?_
          rw [mem_support_uniformOfFinset_iff] at hj
          have hj_ne : (avail.filter fun s ↦ S' s 0 = j).Nonempty := (Finset.mem_filter.1 hj).2
          rw [hfilt_eq j]
          exact ih' (fun s k ↦ S' s k.succ) (avail.filter fun s ↦ S' s 0 = j) none hj_ne
        | some u =>
          by_cases hsub : (avail.filter fun s ↦ S' s 0 = u 0).Nonempty
          · have hsub' : ((avail.map τ.symm.toEmbedding).filter fun s ↦
                (S' ∘ τ) s 0 = u 0).Nonempty := by
              rw [hfilt_eq]; exact hsub.map
            rw [rsStep_succ_some, rsStep_succ_some]
            simp only [hsub, hsub', ↓reduceDIte]
            rw [hfilt_eq (u 0)]
            exact ih' (fun s k ↦ S' s k.succ) (avail.filter fun s ↦ S' s 0 = u 0)
              (some fun k ↦ u k.succ) hsub
          · have hsub' : ¬ ((avail.map τ.symm.toEmbedding).filter fun s ↦
                (S' ∘ τ) s 0 = u 0).Nonempty := by
              rw [hfilt_eq]; simpa using hsub
            rw [rsStep_succ_some, rsStep_succ_some]
            simp only [hsub, hsub', hact_ne, hact_ne', ↓reduceDIte]
            rw [PMF.map_bind]
            have hunif : uniformOfFinset (Finset.univ.filter fun j : Fin Δ ↦
                  ((avail.map τ.symm.toEmbedding).filter fun s ↦ (S' ∘ τ) s 0 = j).Nonempty)
                  hact_ne' =
                uniformOfFinset (Finset.univ.filter fun j : Fin Δ ↦
                  (avail.filter fun s ↦ S' s 0 = j).Nonempty) hact_ne := by
              ext j; simp only [uniformOfFinset_apply, hact_eq]
            rw [hunif]
            refine pmf_bind_congr_support _ _ _ fun j hj ↦ ?_
            rw [mem_support_uniformOfFinset_iff] at hj
            have hj_ne : (avail.filter fun s ↦ S' s 0 = j).Nonempty := (Finset.mem_filter.1 hj).2
            rw [hfilt_eq j]
            exact ih' (fun s k ↦ S' s k.succ) (avail.filter fun s ↦ S' s 0 = j) none hj_ne
    let rsInit : (Fin n → HSTLeaf Δ h α hα) → PMF (Finset (Fin n)) :=
      fun _ ↦ PMF.pure Finset.univ
    let rsStepK : Fin n → (Fin n → HSTLeaf Δ h α hα) → Finset (Fin n) → HSTLeaf Δ h α hα →
        PMF (Fin n × Finset (Fin n)) :=
      fun t S' avail r ↦
        have : Nonempty (Fin n) := ⟨t⟩
        PMF.map (fun s ↦ (s, avail.erase s))
          (rsStep h (fun i ↦ (S' i).coords) avail (some r.coords))
    have hpref : ∀ (k : ℕ) (hk : k ≤ n),
        runPrefix rsInit rsStepK (S ∘ τ) R k hk =
          (runPrefix rsInit rsStepK S R k hk).map
            (fun p ↦ (τ.symm ∘ p.1, p.2.map τ.symm.toEmbedding)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [runPrefix_zero, runPrefix_zero]
        dsimp only [rsInit]
        rw [PMF.map_comp]
        have huniv : (Finset.univ : Finset (Fin n)).map τ.symm.toEmbedding = Finset.univ := by
          ext s
          simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, iff_true]
          exact ⟨τ s, by simp⟩
        have heq0 : τ.symm ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 :=
          funext fun i ↦ Fin.elim0 i
        ext p
        rw [PMF.map_apply, PMF.map_apply,
          tsum_eq_single (Finset.univ : Finset (Fin n)),
          tsum_eq_single (Finset.univ : Finset (Fin n))]
        · simp [Function.comp_apply, huniv, heq0]
        · intro a ha; simp [PMF.pure_apply, ha]
        · intro a ha; simp [PMF.pure_apply, ha]
      | succ k ih =>
        intro hk
        rw [runPrefix_succ, runPrefix_succ, ih (Nat.le_of_succ_le hk), PMF.bind_map, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun ⟨m, av⟩ hmem ↦ ?_
        have hcard := (rsStep_runPrefix_invariants S R k (Nat.le_of_succ_le hk) (m, av) hmem).1
        have hav_ne : av.Nonempty :=
          Finset.card_pos.1 (hcard.symm ▸ Nat.sub_pos_of_lt (Nat.lt_of_succ_le hk))
        dsimp only [rsStepK, Function.comp_apply]
        have hinst : (⟨⟨k, hk⟩⟩ : Nonempty (Fin n)) = (inferInstance : Nonempty (Fin n)) :=
          Subsingleton.elim _ _
        rw [hinst]
        have hcomp : (fun i ↦ (S (τ i)).coords) = (fun i ↦ (S i).coords) ∘ τ := rfl
        rw [hcomp, hstep_ne h (fun i ↦ (S i).coords) av (some (R ⟨k, hk⟩).coords) hav_ne]
        simp only [PMF.map_comp]
        refine congrArg (fun f ↦ PMF.map f (rsStep h (fun i ↦ (S i).coords) av
          (some (R ⟨k, hk⟩).coords))) ?_
        funext s
        dsimp only [Function.comp_apply]
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
        · ext x
          simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨hxne, ⟨a, ha, rfl⟩⟩
            exact ⟨a, ⟨fun has ↦ hxne (congrArg τ.symm has), ha⟩, rfl⟩
          · rintro ⟨a, ⟨hane, ha⟩, rfl⟩
            exact ⟨fun h' ↦ hane (τ.symm.injective h'), ⟨a, ha, rfl⟩⟩
    rw [OnlineMatchingAlg.run_eq, OnlineMatchingAlg.run_eq, runSeq_eq, runSeq_eq]
    change PMF.map Prod.fst (runPrefix rsInit rsStepK S R n le_rfl) =
      PMF.map (fun f ↦ τ ∘ f) (PMF.map Prod.fst (runPrefix rsInit rsStepK (S ∘ τ) R n le_rfl))
    rw [hpref n le_rfl, PMF.map_comp, PMF.map_comp]
    have hfn : (((fun f ↦ τ ∘ f) ∘ Prod.fst) ∘
        fun p : (Fin n → Fin n) × Finset (Fin n) ↦
          (τ.symm ∘ p.1, p.2.map τ.symm.toEmbedding)) =
        Prod.fst := by
      funext ⟨m, av⟩
      dsimp only [Function.comp_apply]
      funext i
      simp
    rw [hfn]

/-- Server-order invariance of `rsAlg`: its expected cost depends only on the multiset of
server locations (`ServerPermInvariant`). -/
theorem serverPermInvariant_rsAlg (n : ℕ) :
    ServerPermInvariant (rsAlg (Δ := Δ) (h := h) (hα := hα) n) := by
  intro S R τ
  rw [algCost_eq, algCost_eq, rsAlg_run_comp_perm n S R τ, Cslib.Probability.PMF.sum_map_mul]
  rfl

/-- **Lemma `lem:framework-hst-det`** (`main.tex` lines 459–466):
for any `Δ`-ary `α`-HST metric with height `h` and `α ≥ 2`, and for all `S, R : Fin n → HSTLeaf`,
`\cost(\RS; S, R) ≤ 3 H_Δ ∑_{j=0}^{h-1} ∑_{v ∈ V_j} ((r̂(v) - ŝ(v))^+ / α^{h-j-1}) ∑_{ℓ=0}^j ξ^ℓ`
where `ξ = H_Δ / α`. -/
theorem rs_hst_det_bound {n : ℕ} (hα2 : 2 ≤ α) (S R : Fin n → HSTLeaf Δ h α (by linarith)) :
    let ξ : ℝ := (harmonic Δ : ℝ) / α
    algCost (rsAlg (Δ := Δ) (h := h) (hα := by linarith) n) S R ≤
      3 * (harmonic Δ : ℝ) *
        ∑ j ∈ Finset.range h,
          (∑ v ∈ nodesAtHeight Δ h j,
            ((requestCount R v - serverCount S v : ℕ) : ℝ)) /
            α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
  dsimp only
  set ξ : ℝ := (harmonic Δ : ℝ) / α
  by_cases hn : n = 0
  · subst hn
    rw [algCost_zero]
    have hH : (0 : ℝ) ≤ (harmonic Δ : ℝ) := by
      simpa [harmonic_zero] using harmonic_mono (Nat.zero_le Δ)
    have hα_pos : 0 < α := by linarith
    have hξ : 0 ≤ ξ := div_nonneg hH hα_pos.le
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hξ _))
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [algCost_rsAlg_eq_rsMixedCost]
    set Q : List (Option (Fin h → Fin Δ)) := List.ofFn fun i : Fin n ↦ some (R i).coords
    have hcap : Q.length ≤ (Finset.univ : Finset (Fin n)).card := by simp [Q]
    have hmixed := rs_hst_det_mixed_bound (Δ := Δ) hα2 h (fun i ↦ (S i).coords) Finset.univ Q hcap
    have hroot0 : mixedRootCount Q = 0 := by
      rw [mixedRootCount_eq_countP, List.countP_eq_zero]
      intro x hx
      simp only [Q, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      simp
    have hreq_eq : ∀ v : HSTNode Δ h, mixedReqSubtreeCount Q v = requestCount R v := by
      intro v
      rw [mixedReqSubtreeCount_eq_countP, requestCount_eq_card]
      simp only [Q, List.countP_ofFn, decide_eq_true_eq]
      congr 1
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      exact Iff.rfl
    have hsrv_eq : ∀ v : HSTNode Δ h,
        availSubtreeCount (fun i ↦ (S i).coords) Finset.univ v = serverCount S v := by
      intro v
      rw [availSubtreeCount_eq_card, serverCount_eq_card]
      congr 1
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      exact Iff.rfl
    simp only [hroot0, Nat.cast_zero, zero_mul, zero_add, hreq_eq, hsrv_eq] at hmixed
    exact hmixed

/-- **Theorem `thm:cost-random-subtree`** (`main.tex` lines 435–442):
for any `Δ`-ary `α`-HST metric with height `h` and `α ≥ 2`, and any product distribution
`D = ∏_{i=1}^n D_i` on `HSTLeaf Δ h α _`,
`\cost(\RS; \D, \D) ≤ 6 H_Δ √n ∑_{j=0}^{h-1} (√(Δ^{h-j}) / α^{h-j-1}) ∑_{ℓ=0}^j ξ^ℓ`
where `ξ = H_Δ / α`. -/
theorem cost_random_subtree {n : ℕ} (hα2 : 2 ≤ α)
    (D : Fin n → Measure (HSTLeaf Δ h α (by linarith)))
    [∀ i, IsProbabilityMeasure (D i)] :
    let ξ : ℝ := (harmonic Δ : ℝ) / α
    expAlgCostBoth (rsAlg (Δ := Δ) (h := h) (hα := by linarith) n) (Measure.pi D) ≤
      6 * (harmonic Δ : ℝ) * Real.sqrt n *
        ∑ j ∈ Finset.range h,
          (Real.sqrt ((Δ ^ (h - j) : ℕ) : ℝ) / α ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
  dsimp only
  have hα1 : 1 ≤ α := by linarith
  set ξ : ℝ := (harmonic Δ : ℝ) / α
  set μ := Measure.pi D
  have hα_pos : 0 < α := by linarith
  have hH_nonneg : (0 : ℝ) ≤ (harmonic Δ : ℝ) := by
    simpa [harmonic_zero] using harmonic_mono (Nat.zero_le Δ)
  have hξ_nonneg : 0 ≤ ξ := div_nonneg hH_nonneg hα_pos.le
  -- Step 1: Integrate `rs_hst_det_bound` over `S ~ μ` and `R ~ μ`.
  have hint_alg : ∀ S : Fin n → HSTLeaf Δ h α hα1,
      Integrable (fun R ↦ algCost (rsAlg (Δ := Δ) (h := h) (hα := hα1) n) S R) μ :=
    fun _ ↦ Integrable.of_finite
  have hint_excess : ∀ (S : Fin n → HSTLeaf Δ h α hα1) (v : HSTNode Δ h),
      Integrable (fun R ↦ ((requestCount R v - serverCount S v : ℕ) : ℝ)) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hinner : ∀ S : Fin n → HSTLeaf Δ h α hα1,
      expAlgCost (rsAlg (Δ := Δ) (h := h) (hα := hα1) n) S μ ≤
        3 * (harmonic Δ : ℝ) *
          ∑ j ∈ Finset.range h,
            (∑ v ∈ nodesAtHeight Δ h j,
              ∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) /
              α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
    intro S
    rw [expAlgCost_eq]
    calc
      ∫ R, algCost (rsAlg (Δ := Δ) (h := h) (hα := hα1) n) S R ∂μ
        ≤ ∫ R, 3 * (harmonic Δ : ℝ) *
            ∑ j ∈ Finset.range h,
              (∑ v ∈ nodesAtHeight Δ h j,
                ((requestCount R v - serverCount S v : ℕ) : ℝ)) /
                α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) ∂μ :=
          integral_mono (hint_alg S) Integrable.of_finite (fun R ↦ rs_hst_det_bound hα2 S R)
      _ = 3 * (harmonic Δ : ℝ) *
            ∑ j ∈ Finset.range h,
              (∑ v ∈ nodesAtHeight Δ h j,
                ∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) /
                α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
          rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_mul_const, integral_div,
            integral_finsetSum _ (fun v _ ↦ hint_excess S v)]
  have houter : expAlgCostBoth (rsAlg (Δ := Δ) (h := h) (hα := hα1) n) μ ≤
      3 * (harmonic Δ : ℝ) *
        ∑ j ∈ Finset.range h,
          (∑ v ∈ nodesAtHeight Δ h j,
            ∫ S, (∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) ∂μ) /
            α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
    rw [expAlgCostBoth_eq]
    calc
      ∫ S, expAlgCost (rsAlg (Δ := Δ) (h := h) (hα := hα1) n) S μ ∂μ
        ≤ ∫ S, 3 * (harmonic Δ : ℝ) *
            ∑ j ∈ Finset.range h,
              (∑ v ∈ nodesAtHeight Δ h j,
                ∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) /
                α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hinner
      _ = 3 * (harmonic Δ : ℝ) *
            ∑ j ∈ Finset.range h,
              (∑ v ∈ nodesAtHeight Δ h j,
                ∫ S, (∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) ∂μ) /
                α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
          rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_mul_const, integral_div,
            integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  -- Step 2: For each node `v`, bound `E[(r̂(v) - ŝ(v))^+] ≤ 2 E[|r̂(v) - μ_D(v)|] ≤ 2 √(μ_D(v))`.
  have hnode : ∀ v : HSTNode Δ h,
      ∫ S, (∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) ∂μ ≤
        2 * Real.sqrt (subtreeExpected D v) := by
    intro v
    set p : Fin n → unitInterval := fun i ↦
      ⟨(D i).real {u : HSTLeaf Δ h α hα1 | v.inSubtree u}, by simp⟩
    have hlaw : HasLaw (fun R : Fin n → HSTLeaf Δ h α hα1 ↦ requestCount R v)
        (poissonBinomialMeasure p) μ := by
      have h := hasLaw_card_filter_mem_pi D
        (s := fun _ ↦ {u : HSTLeaf Δ h α hα1 | v.inSubtree u}) (fun _ ↦ trivial)
      simpa [requestCount_eq_card] using h
    have hsum_p : ∑ i : Fin n, (p i : ℝ) = subtreeExpected D v := by
      rw [subtreeExpected_eq]
      refine Finset.sum_congr rfl fun i _ ↦ (subtreeProb_eq (D i) v).symm
    have hmad : ∫ R, |(requestCount R v : ℝ) - subtreeExpected D v| ∂μ ≤
        Real.sqrt (subtreeExpected D v) := by
      have hcomp : ∫ R, |(requestCount R v : ℝ) - subtreeExpected D v| ∂μ =
          ∫ k, |(k : ℝ) - ∑ i : Fin n, (p i : ℝ)| ∂poissonBinomialMeasure p := by
        rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable, hsum_p]
      rw [hcomp, ← hsum_p]
      exact poissonBinomial_mad_le_sqrt_sum p
    have htri : ∀ S R : Fin n → HSTLeaf Δ h α hα1,
        ((requestCount R v - serverCount S v : ℕ) : ℝ) ≤
          |(requestCount R v : ℝ) - subtreeExpected D v| +
          |(requestCount S v : ℝ) - subtreeExpected D v| := by
      intro S R
      rw [serverCount_eq_requestCount]
      by_cases hle : requestCount S v ≤ requestCount R v
      · rw [Nat.cast_sub hle]
        have h1 : (requestCount R v : ℝ) - (requestCount S v : ℝ) ≤
            |(requestCount R v : ℝ) - (requestCount S v : ℝ)| := le_abs_self _
        have h2 : |(requestCount R v : ℝ) - (requestCount S v : ℝ)| ≤
            |(requestCount R v : ℝ) - subtreeExpected D v| +
            |(requestCount S v : ℝ) - subtreeExpected D v| := by
          have habs := abs_sub_le (requestCount R v : ℝ)
            (subtreeExpected D v) (requestCount S v : ℝ)
          rw [abs_sub_comm (subtreeExpected D v)] at habs
          exact habs
        linarith
      · have h0 : requestCount R v - requestCount S v = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0, Nat.cast_zero]
        positivity
    calc
      ∫ S, (∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) ∂μ
        ≤ ∫ S, (∫ R, (|(requestCount R v : ℝ) - subtreeExpected D v| +
            |(requestCount S v : ℝ) - subtreeExpected D v|) ∂μ) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite fun S ↦
            integral_mono Integrable.of_finite Integrable.of_finite (htri S)
      _ = 2 * ∫ R, |(requestCount R v : ℝ) - subtreeExpected D v| ∂μ := by
          have h1 : ∀ S : Fin n → HSTLeaf Δ h α hα1,
              ∫ R, (|(requestCount R v : ℝ) - subtreeExpected D v| +
                |(requestCount S v : ℝ) - subtreeExpected D v|) ∂μ =
              (∫ R, |(requestCount R v : ℝ) - subtreeExpected D v| ∂μ) +
              |(requestCount S v : ℝ) - subtreeExpected D v| := by
            intro S
            rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
              probReal_univ, one_smul]
          simp_rw [h1]
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
            probReal_univ, one_smul, two_mul]
      _ ≤ 2 * Real.sqrt (subtreeExpected D v) := by gcongr
  -- Step 3: For each height `j < h`, `∑_{v ∈ V_j} √(μ_D(v)) ≤ √(n * Δ^{h - j})` by Cauchy–Schwarz.
  have hlevel : ∀ j ∈ Finset.range h,
      ∑ v ∈ nodesAtHeight Δ h j, Real.sqrt (subtreeExpected D v) ≤
        Real.sqrt n * Real.sqrt ((Δ ^ (h - j) : ℕ) : ℝ) := by
    intro j hj
    have hj_le : j ≤ h := le_of_lt (Finset.mem_range.1 hj)
    have hsum_exp : ∑ v ∈ nodesAtHeight Δ h j, subtreeExpected D v = (n : ℝ) := by
      simp_rw [subtreeExpected_eq]
      rw [Finset.sum_comm]
      have hprob_one : ∀ i : Fin n, ∑ v ∈ nodesAtHeight Δ h j, subtreeProb (D i) v = 1 := by
        intro i
        simp_rw [subtreeProb_eq]
        have hdisj : Set.PairwiseDisjoint (↑(nodesAtHeight Δ h j) : Set (HSTNode Δ h))
            (fun v : HSTNode Δ h ↦ {u : HSTLeaf Δ h α hα1 | v.inSubtree u}) := by
          intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro u hu₁ hu₂
          have h1 := HSTNode.inSubtree_iff_eq_ancestor.1 hu₁
          have h2 := HSTNode.inSubtree_iff_eq_ancestor.1 hu₂
          have hh1 : v₁.height = j := mem_nodesAtHeight_iff.1 hv₁
          have hh2 : v₂.height = j := mem_nodesAtHeight_iff.1 hv₂
          have heq_anc : u.ancestor v₁.height v₁.height_le = u.ancestor v₂.height v₂.height_le := by
            simp only [hh1, hh2]
          exact hne (h1.symm.trans (heq_anc.trans h2))
        have hunion : (⋃ v ∈ nodesAtHeight Δ h j,
            {u : HSTLeaf Δ h α hα1 | v.inSubtree u}) = Set.univ := by
          ext u
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ⟨u.ancestor j hj_le, mem_nodesAtHeight_iff.2 (u.ancestor_height j hj_le),
            HSTLeaf.ancestor_inSubtree u j hj_le⟩
        rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ trivial), hunion, probReal_univ]
      simp [hprob_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (nodesAtHeight Δ h j)
      (fun _ ↦ (1 : ℝ)) (fun v ↦ Real.sqrt (subtreeExpected D v))
    have hsq_rhs : (∑ v ∈ nodesAtHeight Δ h j, Real.sqrt (subtreeExpected D v)) ^ 2 ≤
        (Real.sqrt n * Real.sqrt ((Δ ^ (h - j) : ℕ) : ℝ)) ^ 2 := by
      have hcard_eq : ((nodesAtHeight Δ h j).card : ℝ) = ((Δ ^ (h - j) : ℕ) : ℝ) := by
        exact_mod_cast card_nodesAtHeight (Δ := Δ) (h := h) hj_le
      have hsq_exp : ∑ v ∈ nodesAtHeight Δ h j, Real.sqrt (subtreeExpected D v) ^ 2 = (n : ℝ) := by
        rw [← hsum_exp]
        refine Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (subtreeExpected_nonneg D v)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        hcard_eq, hsq_exp] at hcs
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    exact le_of_sq_le_sq hsq_rhs (by positivity)
  -- Step 4: Combine everything!
  calc
    expAlgCostBoth (rsAlg (Δ := Δ) (h := h) (hα := by linarith) n) μ
      ≤ 3 * (harmonic Δ : ℝ) *
          ∑ j ∈ Finset.range h,
            (∑ v ∈ nodesAtHeight Δ h j,
              ∫ S, (∫ R, ((requestCount R v - serverCount S v : ℕ) : ℝ) ∂μ) ∂μ) /
              α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := houter
    _ ≤ 3 * (harmonic Δ : ℝ) *
          ∑ j ∈ Finset.range h,
            (∑ v ∈ nodesAtHeight Δ h j, 2 * Real.sqrt (subtreeExpected D v)) /
              α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
        gcongr with j _ v _
        exact hnode v
    _ ≤ 3 * (harmonic Δ : ℝ) *
          ∑ j ∈ Finset.range h,
            (2 * (Real.sqrt n * Real.sqrt ((Δ ^ (h - j) : ℕ) : ℝ))) /
              α ^ (h - j - 1) * (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
        gcongr with j hj
        rw [← Finset.mul_sum]
        gcongr
        exact hlevel j hj
    _ = 6 * (harmonic Δ : ℝ) * Real.sqrt n *
          ∑ j ∈ Finset.range h,
            (Real.sqrt ((Δ ^ (h - j) : ℕ) : ℝ) / α ^ (h - j - 1)) *
              (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

end RSOnline

end Papers.arxiv_2510_20288
