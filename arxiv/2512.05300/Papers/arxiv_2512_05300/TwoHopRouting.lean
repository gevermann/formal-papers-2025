module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_05300.RegionGrowing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Hop Routing Reduction from SCC Cut-Expansion to Component-Constrained Flow-Expansion

Proves that product-demand routability implies general `d`-respecting demand routability with at
most a factor-`2` congestion loss via 2-hop routing, lifting SCC-wise cut-expansion to
`[G \ B]`-component-constrained flow-expansion in `G`.

## Main results

* `canRoute_of_productDemand_canRoute`: 2-hop routing reduction from `productDemand` to any
  `d`-respecting demand with congestion `2 · γ₀`.
* `flowExpanding_of_scc_cutExpanding`: if every SCC `C ∈ [G \ B]` induces a `ψ`-cut-expanding
  subdigraph `G[C]`, then `E*` is `[G \ B]`-component-constrained
  `ψ / (36 · ln(1 + n) + 16)`-flow-expanding in `G`.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow

/-! ### 2-Hop Reduction from General `d`-Respecting Demands to SCC Cut-Expansion -/

/-- If `productDemand` can be routed in `H` with congestion `γ₀`, then every `d`-respecting demand
on `U` can be routed in `H` with congestion `2 · γ₀` via 2-hop routing. -/
theorem canRoute_of_productDemand_canRoute {U : Type*} [Fintype U]
    {H : WeightedDigraph U} {d : U → ℝ} (hd : ∀ u, 0 ≤ d u) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hprod : CanRoute H (productDemand d hd) γ₀)
    {D : Demand U} (hresp : D.IsRespecting d) :
    CanRoute H D (2 * γ₀) := by
  classical
  have : Fintype (SimplePath H.digraph) := Fintype.ofFinite _
  rw [Demand.isRespecting_iff] at hresp
  let dTot := ∑ w : U, d w
  by_cases hdTot : ¬ 0 < dTot
  · -- Every d(v) = 0, so D ≡ 0
    have hd0 : ∀ v : U, d v = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hd w)).mp
        (le_antisymm (not_lt.mp hdTot) (Finset.sum_nonneg fun w _ ↦ hd w)) v (Finset.mem_univ v)
    have hD0 : ∀ u v : U, D.val u v = 0 := fun u v ↦ by
      have h1 := hresp u
      rw [hd0 u] at h1
      have h2 := Finset.single_le_sum (f := fun w ↦ D.val w u + D.val u w)
        (fun w _ ↦ add_nonneg (D.nonneg w u) (D.nonneg u w)) (Finset.mem_univ v)
      linarith [D.nonneg v u, D.nonneg u v]
    rw [canRoute_iff]
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ le_rfl⟩, ?_, ?_⟩
    · rw [Routing.routes_iff]; intro u v; simp [hD0 u v]
    · rw [Routing.hasCongestion_iff]
      intro u v _
      simp only [ite_self, finsum_zero]
      exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
  · push Not at hdTot
    obtain ⟨R₀, hR₀_routes, hR₀_cong⟩ := (canRoute_iff _ _ _).mp hprod
    have hR₀_sum : ∀ u v, (∑ p : SimplePath H.digraph,
        if p.start = u ∧ p.finish = v then R₀.val p else 0) = d u * d v / dTot := fun u v ↦ by
      have h := (Routing.routes_iff _ _).mp hR₀_routes u v
      rw [finsum_eq_sum_of_fintype, productDemand_val] at h
      have hdTot' : 0 < ∑ w : U, d w := hdTot
      simp only [hdTot', ↓reduceIte] at h
      rw [← h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.start = u ∧ p.finish = v <;> simp [hp]
    have hR₀_edge : ∀ u v, H.digraph.Adj u v →
        (∑ p : SimplePath H.digraph,
          if (u, v) ∈ pathArcs p.vertices then R₀.val p else 0) ≤ γ₀ * (H.cap u v : ℝ) := by
      intro u v hadj
      have h := (Routing.hasCongestion_iff _ _ _).mp hR₀_cong u v hadj
      rw [finsum_eq_sum_of_fintype] at h
      refine (le_of_eq ?_).trans h
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (u, v) ∈ pathArcs p.vertices <;> simp [hp]
    -- 2-hop pair weight W(p₁, p₂) for composable pairs p₁.finish = p₂.start
    let pairWt (p₁ p₂ : SimplePath H.digraph) : ℝ :=
      if p₁.finish = p₂.start ∧ 0 < d p₁.start ∧ 0 < d p₁.finish ∧ 0 < d p₂.finish then
        D.val p₁.start p₂.finish * R₀.val p₁ * R₀.val p₂ * dTot /
          (d p₁.start * d p₁.finish * d p₂.finish)
      else 0
    have hpairWt_nn : ∀ p₁ p₂, 0 ≤ pairWt p₁ p₂ := fun p₁ p₂ ↦ by
      dsimp only [pairWt]
      split_ifs with h
      · have h1 := D.nonneg p₁.start p₂.finish
        have h2 := R₀.nonneg p₁
        have h3 := R₀.nonneg p₂
        have h4 : 0 < d p₁.start * d p₁.finish * d p₂.finish :=
          mul_pos (mul_pos h.2.1 h.2.2.1) h.2.2.2
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (le_of_lt hdTot))
          (le_of_lt h4)
      · exact le_rfl
    let R : Routing H.digraph :=
      { val := fun q ↦ ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
          if h : p₁.finish = p₂.start then
            if p₁.concat p₂ h = q then pairWt p₁ p₂ else 0
          else 0
        nonneg := fun q ↦ Finset.sum_nonneg fun p₁ _ ↦ Finset.sum_nonneg fun p₂ _ ↦ by
          split_ifs
          · exact hpairWt_nn p₁ p₂
          · exact le_rfl
          · exact le_rfl }
    have hD_zero_of_d : ∀ u v, d u = 0 ∨ d v = 0 → D.val u v = 0 := by
      intro u v h
      rcases h with hu | hv
      · have h1 := hresp u
        rw [hu] at h1
        have h2 := Finset.single_le_sum (f := fun w ↦ D.val w u + D.val u w)
          (fun w _ ↦ add_nonneg (D.nonneg w u) (D.nonneg u w)) (Finset.mem_univ v)
        linarith [D.nonneg v u, D.nonneg u v]
      · have h1 := hresp v
        rw [hv] at h1
        have h2 := Finset.single_le_sum (f := fun w ↦ D.val w v + D.val v w)
          (fun w _ ↦ add_nonneg (D.nonneg w v) (D.nonneg v w)) (Finset.mem_univ u)
        linarith [D.nonneg u v, D.nonneg v u]
    rw [canRoute_iff]
    refine ⟨R, ?_, ?_⟩
    · -- Verify R routes D
      rw [Routing.routes_iff]
      intro u v
      rw [finsum_eq_sum_of_fintype]
      have hcollapse : (∑ q : SimplePath H.digraph,
            @ite ℝ (q.start = u ∧ q.finish = v) (Classical.propDecidable _) (R.val q) 0) =
          ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
            if p₁.start = u ∧ p₂.finish = v then pairWt p₁ p₂ else 0 := by
        have h1 : ∀ q : SimplePath H.digraph,
            (@ite ℝ (q.start = u ∧ q.finish = v) (Classical.propDecidable _) (R.val q) 0) =
            ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
              if h : p₁.finish = p₂.start then
                if p₁.concat p₂ h = q ∧ q.start = u ∧ q.finish = v then pairWt p₁ p₂ else 0
              else 0 := by
          intro q
          by_cases hq : q.start = u ∧ q.finish = v
          · simp only [hq, ↓reduceIte, and_true, R]
          · simp [hq]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        by_cases hj : p₁.finish = p₂.start
        · simp only [hj, ↓reduceDIte]
          have hqeq : ∀ q : SimplePath H.digraph,
              (if p₁.concat p₂ hj = q ∧ q.start = u ∧ q.finish = v then pairWt p₁ p₂ else 0) =
              if q = p₁.concat p₂ hj then
                (if p₁.start = u ∧ p₂.finish = v then pairWt p₁ p₂ else 0)
              else 0 := by
            intro q
            by_cases heq : q = p₁.concat p₂ hj
            · subst heq
              simp [SimplePath.concat_start, SimplePath.concat_finish]
            · have hne : p₁.concat p₂ hj ≠ q := Ne.symm heq
              simp [heq, hne]
          simp_rw [hqeq, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        · simp only [hj, ↓reduceDIte, Finset.sum_const_zero]
          have h0 : pairWt p₁ p₂ = 0 := by simp [pairWt, hj]
          simp [h0]
      rw [hcollapse]
      by_cases huv : 0 < d u ∧ 0 < d v
      · -- Group by middle vertex w = p₁.finish
        have hmid : (∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
              if p₁.start = u ∧ p₂.finish = v then pairWt p₁ p₂ else 0) =
            ∑ w : U, if 0 < d w then D.val u v * d w / dTot else 0 := by
          have hgroup : ∀ p₁ p₂ : SimplePath H.digraph,
              (if p₁.start = u ∧ p₂.finish = v then pairWt p₁ p₂ else 0) =
              ∑ w : U, if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v ∧
                  0 < d w then
                D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v)
              else 0 := by
            intro p₁ p₂
            split_ifs with h1
            · by_cases hj : p₁.finish = p₂.start
              · by_cases hw : 0 < d p₁.finish
                · dsimp only [pairWt]
                  split_ifs with hcond
                  · rw [h1.1, h1.2]
                    symm
                    rw [Finset.sum_eq_single p₁.finish]
                    · split_ifs with hc
                      · rfl
                      · exact absurd ⟨rfl, hj.symm, rfl, rfl, hw⟩ hc
                    · intro w _ hne
                      split_ifs with hc
                      · exact absurd hc.1.symm hne
                      · rfl
                    · intro habs; exact absurd (Finset.mem_univ _) habs
                  · exact absurd ⟨hj, h1.1.symm ▸ huv.1, hw, h1.2.symm ▸ huv.2⟩ hcond
                · dsimp only [pairWt]
                  split_ifs with hcond
                  · exact absurd hcond.2.2.1 hw
                  · symm
                    refine Finset.sum_eq_zero fun w _ ↦ ?_
                    split_ifs with hc
                    · exact absurd (hc.1 ▸ hw) (not_not.mpr hc.2.2.2.2)
                    · rfl
              · dsimp only [pairWt]
                split_ifs with hcond
                · exact absurd hcond.1 hj
                · symm
                  refine Finset.sum_eq_zero fun w _ ↦ ?_
                  split_ifs with hc
                  · exact absurd (hc.1.trans hc.2.1.symm) hj
                  · rfl
            · symm
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              split_ifs with hc
              · exact absurd ⟨hc.2.2.1, hc.2.2.2.1⟩ h1
              · rfl
          simp_rw [hgroup]
          have hswap : (∑ p₁ : SimplePath H.digraph, ∑ w : U, ∑ p₂ : SimplePath H.digraph,
                if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v ∧ 0 < d w then
                  D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v) else 0) =
              ∑ w : U, ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
                if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v ∧ 0 < d w then
                  D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v) else 0 :=
            Finset.sum_comm
          have hinner : (∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph, ∑ w : U,
                if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v ∧ 0 < d w then
                  D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v) else 0) =
              ∑ w : U, ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
                if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v ∧ 0 < d w then
                  D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v) else 0 := by
            rw [← hswap]
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
          rw [hinner]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : 0 < d w
          · simp only [hw, and_true, ↓reduceIte]
            have hfac : ∀ p₁ p₂ : SimplePath H.digraph,
                (if p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v then
                  D.val u v * R₀.val p₁ * R₀.val p₂ * dTot / (d u * d w * d v) else 0) =
                (D.val u v * dTot / (d u * d w * d v)) *
                  (if p₁.start = u ∧ p₁.finish = w then R₀.val p₁ else 0) *
                  (if p₂.start = w ∧ p₂.finish = v then R₀.val p₂ else 0) := fun p₁ p₂ ↦ by
              by_cases h1 : p₁.start = u ∧ p₁.finish = w <;>
              by_cases h2 : p₂.start = w ∧ p₂.finish = v
              · simp [h1.1, h1.2, h2.1, h2.2]; ring
              · have hc : ¬ (p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v) :=
                  fun h ↦ h2 ⟨h.2.1, h.2.2.2⟩
                simp [hc, h2]
              · have hc : ¬ (p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v) :=
                  fun h ↦ h1 ⟨h.2.2.1, h.1⟩
                simp [hc, h1]
              · have hc : ¬ (p₁.finish = w ∧ p₂.start = w ∧ p₁.start = u ∧ p₂.finish = v) :=
                  fun h ↦ h1 ⟨h.2.2.1, h.1⟩
                simp [hc, h1]
            simp_rw [hfac, ← Finset.mul_sum, hR₀_sum w v, ← Finset.sum_mul, ← Finset.mul_sum,
              hR₀_sum u w]
            field_simp [ne_of_gt huv.1, ne_of_gt huv.2, ne_of_gt hw, ne_of_gt hdTot]
          · simp [hw]
        rw [hmid]
        have hsum_pos : (∑ w : U, if 0 < d w then D.val u v * d w / dTot else 0) =
            ∑ w : U, D.val u v * d w / dTot := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hw
          · rfl
          · have : d w = 0 := le_antisymm (not_lt.mp hw) (hd w)
            simp [this]
        rw [hsum_pos, ← Finset.sum_div, ← Finset.mul_sum,
          mul_div_cancel_right₀ _ (ne_of_gt hdTot)]
      · have hduv : d u = 0 ∨ d v = 0 := by
          by_cases hu : 0 < d u
          · right; exact le_antisymm (not_lt.mp fun hv ↦ huv ⟨hu, hv⟩) (hd v)
          · left; exact le_antisymm (not_lt.mp hu) (hd u)
        rw [hD_zero_of_d u v hduv]
        refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
        split_ifs with hc
        · have hno : ¬ (p₁.finish = p₂.start ∧ 0 < d p₁.start ∧ 0 < d p₁.finish ∧
              0 < d p₂.finish) := fun h ↦ huv ⟨hc.1 ▸ h.2.1, hc.2 ▸ h.2.2.2⟩
          simp only [pairWt, hno, ↓reduceIte]
        · rfl
    · -- Verify congestion ≤ 2 · γ₀
      rw [Routing.hasCongestion_iff]
      intro u v hadj
      rw [finsum_eq_sum_of_fintype]
      have hcollapse : (∑ q : SimplePath H.digraph,
            @ite ℝ ((u, v) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R.val q) 0) ≤
          (∑ p₁ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₁.vertices then
            ∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂ else 0) +
          (∑ p₂ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₂.vertices then
            ∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂ else 0) := by
        have h1 : (∑ q : SimplePath H.digraph,
              @ite ℝ ((u, v) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R.val q) 0) =
            ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
              if h : p₁.finish = p₂.start then
                if (u, v) ∈ pathArcs (p₁.concat p₂ h).vertices then pairWt p₁ p₂ else 0
              else 0 := by
          have hq : ∀ q : SimplePath H.digraph,
              (@ite ℝ ((u, v) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R.val q) 0) =
              ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
                if h : p₁.finish = p₂.start then
                  if p₁.concat p₂ h = q ∧ (u, v) ∈ pathArcs q.vertices then pairWt p₁ p₂ else 0
                else 0 := by
            intro q
            by_cases hmem : (u, v) ∈ pathArcs q.vertices
            · simp only [hmem, ↓reduceIte, and_true, R]
            · simp [hmem]
          simp_rw [hq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          by_cases hj : p₁.finish = p₂.start
          · simp only [hj, ↓reduceDIte]
            have hqeq : ∀ q : SimplePath H.digraph,
                (if p₁.concat p₂ hj = q ∧ (u, v) ∈ pathArcs q.vertices then pairWt p₁ p₂ else 0) =
                if q = p₁.concat p₂ hj then
                  if (u, v) ∈ pathArcs (p₁.concat p₂ hj).vertices then pairWt p₁ p₂ else 0
                else 0 := fun q ↦ by
              by_cases heq : q = p₁.concat p₂ hj
              · subst heq; simp
              · simp [heq, Ne.symm heq]
            simp_rw [hqeq, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          · simp [hj]
        rw [h1]
        have hrhs : (∑ p₁ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₁.vertices then
              ∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂ else 0) +
            (∑ p₂ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₂.vertices then
              ∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂ else 0) =
            ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
              ((if (u, v) ∈ pathArcs p₁.vertices then pairWt p₁ p₂ else 0) +
               (if (u, v) ∈ pathArcs p₂.vertices then pairWt p₁ p₂ else 0)) := by
          have ha : (∑ p₁ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₁.vertices then
                ∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂ else 0) =
              ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
                if (u, v) ∈ pathArcs p₁.vertices then pairWt p₁ p₂ else 0 :=
            Finset.sum_congr rfl fun p₁ _ ↦ by split_ifs <;> simp
          have hb : (∑ p₂ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₂.vertices then
                ∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂ else 0) =
              ∑ p₁ : SimplePath H.digraph, ∑ p₂ : SimplePath H.digraph,
                if (u, v) ∈ pathArcs p₂.vertices then pairWt p₁ p₂ else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p₂ _ ↦ by split_ifs <;> simp
          rw [ha, hb, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p₁ _ ↦ (Finset.sum_add_distrib).symm
        rw [hrhs]
        refine Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun p₂ _ ↦ ?_
        by_cases hj : p₁.finish = p₂.start
        · simp only [hj, ↓reduceDIte]
          by_cases hmem : (u, v) ∈ pathArcs (p₁.concat p₂ hj).vertices
          · simp only [hmem, ↓reduceIte]
            rcases p₁.mem_pathArcs_concat p₂ hj hmem with h1' | h2'
            · simp only [h1', ↓reduceIte]
              have : 0 ≤ if (u, v) ∈ pathArcs p₂.vertices then pairWt p₁ p₂ else 0 := by
                split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl]
              linarith
            · simp only [h2', ↓reduceIte]
              have : 0 ≤ if (u, v) ∈ pathArcs p₁.vertices then pairWt p₁ p₂ else 0 := by
                split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl]
              linarith
          · simp only [hmem, ↓reduceIte]
            exact add_nonneg
              (by split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl])
              (by split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl])
        · simp only [hj, ↓reduceDIte]
          exact add_nonneg
            (by split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl])
            (by split_ifs <;> [exact hpairWt_nn p₁ p₂; exact le_rfl])
      -- Bound ∑_{p₂} pairWt p₁ p₂ ≤ R₀.val p₁ and ∑_{p₁} pairWt p₁ p₂ ≤ R₀.val p₂
      have hbound1 : ∀ p₁ : SimplePath H.digraph,
          (∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂) ≤ R₀.val p₁ := by
        intro p₁
        by_cases hp1 : 0 < d p₁.start ∧ 0 < d p₁.finish
        · have hgroup : (∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂) =
              ∑ y : U, if 0 < d y then D.val p₁.start y * R₀.val p₁ / d p₁.start else 0 := by
            have hg : ∀ p₂ : SimplePath H.digraph,
                pairWt p₁ p₂ = ∑ y : U,
                  if p₂.finish = y ∧ p₂.start = p₁.finish ∧ 0 < d y then
                    D.val p₁.start y * R₀.val p₁ * R₀.val p₂ * dTot /
                      (d p₁.start * d p₁.finish * d y)
                  else 0 := fun p₂ ↦ by
              symm
              rw [Finset.sum_eq_single p₂.finish]
              · dsimp only [pairWt]
                split_ifs with hcond1 hcond2 hcond3
                · rfl
                · exact absurd ⟨hcond1.2.1.symm, hp1.1, hp1.2, hcond1.2.2⟩ hcond2
                · exact absurd ⟨rfl, hcond3.1.symm, hcond3.2.2.2⟩ hcond1
                · rfl
              · intro y _ hne; simp [Ne.symm hne]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            simp_rw [hg]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : 0 < d y
            · simp only [hy, and_true, ↓reduceIte]
              have hfac : ∀ p₂ : SimplePath H.digraph,
                  (if p₂.finish = y ∧ p₂.start = p₁.finish then
                    D.val p₁.start y * R₀.val p₁ * R₀.val p₂ * dTot /
                      (d p₁.start * d p₁.finish * d y) else 0) =
                  (D.val p₁.start y * R₀.val p₁ * dTot / (d p₁.start * d p₁.finish * d y)) *
                    (if p₂.start = p₁.finish ∧ p₂.finish = y then R₀.val p₂ else 0) := fun p₂ ↦ by
                by_cases hc : p₂.start = p₁.finish ∧ p₂.finish = y
                · simp [hc.1, hc.2]; ring
                · have hc' : ¬ (p₂.finish = y ∧ p₂.start = p₁.finish) := fun h ↦ hc ⟨h.2, h.1⟩
                  simp [hc, hc']
              simp_rw [hfac, ← Finset.mul_sum, hR₀_sum p₁.finish y]
              field_simp [ne_of_gt hp1.1, ne_of_gt hp1.2, ne_of_gt hy, ne_of_gt hdTot]
            · simp [hy]
          rw [hgroup]
          have hsum_le : (∑ y : U, if 0 < d y then D.val p₁.start y else 0) ≤ d p₁.start := by
            calc ∑ y : U, (if 0 < d y then D.val p₁.start y else 0)
                ≤ ∑ y : U, (D.val y p₁.start + D.val p₁.start y) :=
                  Finset.sum_le_sum fun y _ ↦ by
                    split_ifs
                    · linarith [D.nonneg y p₁.start]
                    · exact add_nonneg (D.nonneg y p₁.start) (D.nonneg p₁.start y)
              _ ≤ d p₁.start := hresp p₁.start
          calc ∑ y : U, (if 0 < d y then D.val p₁.start y * R₀.val p₁ / d p₁.start else 0)
              = (∑ y : U, if 0 < d y then D.val p₁.start y else 0) * R₀.val p₁ / d p₁.start := by
                rw [Finset.sum_mul, Finset.sum_div]
                refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
            _ ≤ d p₁.start * R₀.val p₁ / d p₁.start :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hsum_le (R₀.nonneg p₁)) (le_of_lt hp1.1)
            _ = R₀.val p₁ := mul_div_cancel_left₀ _ (ne_of_gt hp1.1)
        · have h0 : ∀ p₂, pairWt p₁ p₂ = 0 := fun p₂ ↦ by
            simp only [pairWt]
            split_ifs with hc
            · exact absurd ⟨hc.2.1, hc.2.2.1⟩ hp1
            · rfl
          simp [h0, R₀.nonneg p₁]
      have hbound2 : ∀ p₂ : SimplePath H.digraph,
          (∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂) ≤ R₀.val p₂ := by
        intro p₂
        by_cases hp2 : 0 < d p₂.start ∧ 0 < d p₂.finish
        · have hgroup : (∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂) =
              ∑ x : U, if 0 < d x then D.val x p₂.finish * R₀.val p₂ / d p₂.finish else 0 := by
            have hg : ∀ p₁ : SimplePath H.digraph,
                pairWt p₁ p₂ = ∑ x : U,
                  if p₁.start = x ∧ p₁.finish = p₂.start ∧ 0 < d x then
                    D.val x p₂.finish * R₀.val p₁ * R₀.val p₂ * dTot /
                      (d x * d p₂.start * d p₂.finish)
                  else 0 := fun p₁ ↦ by
              symm
              rw [Finset.sum_eq_single p₁.start]
              · by_cases h1 : p₁.finish = p₂.start ∧ 0 < d p₁.start
                · simp [pairWt, hp2.1, hp2.2, h1.1, h1.2]
                · have hne : ¬ (p₁.finish = p₂.start ∧ 0 < d p₁.start ∧ 0 < d p₁.finish ∧
                      0 < d p₂.finish) := fun h ↦ h1 ⟨h.1, h.2.1⟩
                  simp only [pairWt, hne, ↓reduceIte]
                  split_ifs with hc
                  · exact absurd ⟨hc.2.1, hc.2.2⟩ h1
                  · rfl
              · intro x _ hne; simp [Ne.symm hne]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            simp_rw [hg]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : 0 < d x
            · simp only [hx, and_true, ↓reduceIte]
              have hfac : ∀ p₁ : SimplePath H.digraph,
                  (if p₁.start = x ∧ p₁.finish = p₂.start then
                    D.val x p₂.finish * R₀.val p₁ * R₀.val p₂ * dTot /
                      (d x * d p₂.start * d p₂.finish) else 0) =
                  (D.val x p₂.finish * R₀.val p₂ * dTot / (d x * d p₂.start * d p₂.finish)) *
                    (if p₁.start = x ∧ p₁.finish = p₂.start then R₀.val p₁ else 0) := fun p₁ ↦ by
                split_ifs <;> ring
              simp_rw [hfac, ← Finset.mul_sum, hR₀_sum x p₂.start]
              field_simp [ne_of_gt hp2.1, ne_of_gt hp2.2, ne_of_gt hx, ne_of_gt hdTot]
            · simp [hx]
          rw [hgroup]
          have hsum_le : (∑ x : U, if 0 < d x then D.val x p₂.finish else 0) ≤ d p₂.finish := by
            calc ∑ x : U, (if 0 < d x then D.val x p₂.finish else 0)
                ≤ ∑ x : U, (D.val x p₂.finish + D.val p₂.finish x) :=
                  Finset.sum_le_sum fun x _ ↦ by
                    split_ifs
                    · linarith [D.nonneg p₂.finish x]
                    · exact add_nonneg (D.nonneg x p₂.finish) (D.nonneg p₂.finish x)
              _ ≤ d p₂.finish := hresp p₂.finish
          calc ∑ x : U, (if 0 < d x then D.val x p₂.finish * R₀.val p₂ / d p₂.finish else 0)
              = (∑ x : U, if 0 < d x then D.val x p₂.finish else 0) * R₀.val p₂ / d p₂.finish := by
                rw [Finset.sum_mul, Finset.sum_div]
                refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
            _ ≤ d p₂.finish * R₀.val p₂ / d p₂.finish :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hsum_le (R₀.nonneg p₂)) (le_of_lt hp2.2)
            _ = R₀.val p₂ := mul_div_cancel_left₀ _ (ne_of_gt hp2.2)
        · have h0 : ∀ p₁, pairWt p₁ p₂ = 0 := fun p₁ ↦ by
            simp only [pairWt]
            split_ifs with hc
            · exact absurd ⟨hc.1 ▸ hc.2.2.1, hc.2.2.2⟩ hp2
            · rfl
          simp [h0, R₀.nonneg p₂]
      have hterm1 : (∑ p₁ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₁.vertices then
            ∑ p₂ : SimplePath H.digraph, pairWt p₁ p₂ else 0) ≤ γ₀ * (H.cap u v : ℝ) :=
        (Finset.sum_le_sum fun p₁ _ ↦ by
          split_ifs <;> [exact hbound1 p₁; exact le_rfl]).trans (hR₀_edge u v hadj)
      have hterm2 : (∑ p₂ : SimplePath H.digraph, if (u, v) ∈ pathArcs p₂.vertices then
            ∑ p₁ : SimplePath H.digraph, pairWt p₁ p₂ else 0) ≤ γ₀ * (H.cap u v : ℝ) :=
        (Finset.sum_le_sum fun p₂ _ ↦ by
          split_ifs <;> [exact hbound2 p₂; exact le_rfl]).trans (hR₀_edge u v hadj)
      linarith

/-- If every SCC `C ∈ [G \ B]` induces a `ψ`-cut-expanding subdigraph `G[C]` with respect to
`deg_{E*}`, then `E*` is `[G \ B]`-component-constrained `φ`-flow-expanding in `G` for
`φ = ψ / (36 · ln(1 + n) + 16)`. -/
theorem flowExpanding_of_scc_cutExpanding {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedDigraph V} {E_star B : Finset (V × V)} {ψ : ℝ}
    (hcut : ∀ C ∈ sccs (deleteEdges G.digraph B),
      IsCutExpanding (G.induced C) (fun v ↦ (G.deg E_star v.1 : ℝ)) ψ)
    (hψ : 0 < ψ) :
    IsFlowExpanding G E_star B (ψ / (36 * Real.log (1 + (Fintype.card V : ℝ)) + 16)) := by
  classical
  have hlog_nn : 0 ≤ Real.log (1 + (Fintype.card V : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _])
  have hden_pos : 0 < 36 * Real.log (1 + (Fintype.card V : ℝ)) + 16 := by linarith
  have hφ_pos : 0 < ψ / (36 * Real.log (1 + (Fintype.card V : ℝ)) + 16) :=
    div_pos hψ hden_pos
  rw [isFlowExpanding_iff]
  refine ⟨hφ_pos, fun D hcc hresp ↦ ?_⟩
  rw [Demand.isComponentConstrained_iff] at hcc
  rw [Demand.isRespecting_iff] at hresp
  let γ : ℝ := (36 * Real.log (1 + (Fintype.card V : ℝ)) + 16) / ψ
  have hinv : 1 / (ψ / (36 * Real.log (1 + (Fintype.card V : ℝ)) + 16)) = γ := by
    dsimp only [γ]; field_simp [ne_of_gt hψ, ne_of_gt hden_pos]
  rw [hinv]
  -- On each SCC C, construct an internal routing R_C of D|_C with congestion ≤ γ
  have hperSCC : ∀ C ∈ sccs (deleteEdges G.digraph B),
      ∃ R_C : Routing (G.induced C).digraph,
        R_C.Routes ⟨fun u v ↦ D.val u.1 v.1, fun u v ↦ D.nonneg u.1 v.1⟩ ∧
        R_C.HasCongestion (G.induced C) γ := by
    intro C hC
    have hsc := induced_stronglyConnected (G := G) (B := B) hC
    have hcutC := hcut C hC
    have hcardC : (Fintype.card { v : V // v ∈ C } : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : Fintype.card { v : V // v ∈ C } = C.card := Fintype.card_coe C
      rw [this]
      exact_mod_cast Finset.card_le_univ C
    have hlogC : Real.log (1 + (Fintype.card { v : V // v ∈ C } : ℝ)) ≤
        Real.log (1 + (Fintype.card V : ℝ)) := by
      have hc0 : (0 : ℝ) ≤ (Fintype.card { v : V // v ∈ C } : ℝ) := Nat.cast_nonneg _
      exact Real.log_le_log (by linarith) (by linarith)
    let γC := (18 * Real.log (1 + (Fintype.card { v : V // v ∈ C } : ℝ)) + 8) / ψ
    have hγC_nn : 0 ≤ γC := div_nonneg (by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + (Fintype.card { v : V // v ∈ C } : ℝ) by
        linarith [show (0 : ℝ) ≤ (Fintype.card { v : V // v ∈ C } : ℝ) from Nat.cast_nonneg _])])
      (le_of_lt hψ)
    have hprod := productDemand_canRoute_of_cutExpanding (G.induced C) hsc hcutC
    let DC : Demand { v : V // v ∈ C } := ⟨fun u v ↦ D.val u.1 v.1, fun u v ↦ D.nonneg u.1 v.1⟩
    have hrespC : DC.IsRespecting (fun v ↦ (G.deg E_star v.1 : ℝ)) := by
      rw [Demand.isRespecting_iff]
      intro v
      have h1 : (∑ u : { x : V // x ∈ C }, (D.val u.1 v.1 + D.val v.1 u.1)) =
          ∑ u ∈ C, (D.val u v.1 + D.val v.1 u) :=
        Finset.sum_coe_sort C (fun u ↦ D.val u v.1 + D.val v.1 u)
      rw [show (∑ u : { x : V // x ∈ C }, (DC.val u v + DC.val v u)) =
        ∑ u ∈ C, (D.val u v.1 + D.val v.1 u) from h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        fun u _ _ ↦ add_nonneg (D.nonneg u v.1) (D.nonneg v.1 u)).trans (hresp v.1)
    obtain ⟨R_C, hR_routes, hR_cong⟩ := (canRoute_iff _ _ _).mp
      (canRoute_of_productDemand_canRoute hcutC.weight_nonneg hγC_nn hprod hrespC)
    refine ⟨R_C, hR_routes, (Routing.hasCongestion_iff _ _ _).mpr fun u v hadj ↦
      ((Routing.hasCongestion_iff _ _ _).mp hR_cong u v hadj).trans ?_⟩
    have h2γC : 2 * γC ≤ γ := by
      dsimp only [γC, γ]
      rw [show 2 * ((18 * Real.log (1 + (Fintype.card { v : V // v ∈ C } : ℝ)) + 8) / ψ) =
        (36 * Real.log (1 + (Fintype.card { v : V // v ∈ C } : ℝ)) + 16) / ψ by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hψ)
    exact mul_le_mul_of_nonneg_right h2γC (Nat.cast_nonneg _)
  choose R_C hRC_routes hRC_cong using hperSCC
  -- Lift and sum R_C across all SCCs C ∈ [G \ B]
  have : Fintype (SimplePath G.digraph) := Fintype.ofFinite _
  let liftVal (C : Finset V) (hC : C ∈ sccs (deleteEdges G.digraph B))
      (p : SimplePath G.digraph) : ℝ :=
    if h : ∃ q : SimplePath (G.induced C).digraph, q.liftInduced = p then
      (R_C C hC).val h.choose
    else 0
  have hliftVal_eq : ∀ C hC (q : SimplePath (G.induced C).digraph),
      liftVal C hC q.liftInduced = (R_C C hC).val q := by
    intro C hC q
    have hex : ∃ q' : SimplePath (G.induced C).digraph, q'.liftInduced = q.liftInduced := ⟨q, rfl⟩
    simp only [liftVal, hex, ↓reduceDIte]
    rw [SimplePath.liftInduced_injective hex.choose_spec]
  have hliftVal_nn : ∀ C hC p, 0 ≤ liftVal C hC p := fun C hC p ↦ by
    dsimp only [liftVal]; split_ifs with h
    · exact (R_C C hC).nonneg _
    · exact le_rfl
  let R : Routing G.digraph :=
    { val := fun p ↦ ∑ C ∈ (sccs (deleteEdges G.digraph B)).attach, liftVal C.1 C.2 p
      nonneg := fun p ↦ Finset.sum_nonneg fun C _ ↦ hliftVal_nn C.1 C.2 p }
  rw [canRoute_iff]
  refine ⟨R, ?_, ?_⟩
  · -- Verify R routes D
    rw [Routing.routes_iff]
    intro u v
    rw [finsum_eq_sum_of_fintype]
    have hsplit : (∑ p : SimplePath G.digraph,
          @ite ℝ (p.start = u ∧ p.finish = v) (Classical.propDecidable _) (R.val p) 0) =
        ∑ C ∈ (sccs (deleteEdges G.digraph B)).attach,
          ∑ p : SimplePath G.digraph,
            if p.start = u ∧ p.finish = v then liftVal C.1 C.2 p else 0 := by
      have h1 : ∀ p : SimplePath G.digraph,
          (@ite ℝ (p.start = u ∧ p.finish = v) (Classical.propDecidable _) (R.val p) 0) =
          ∑ C ∈ (sccs (deleteEdges G.digraph B)).attach,
            if p.start = u ∧ p.finish = v then liftVal C.1 C.2 p else 0 := fun p ↦ by
        by_cases h : p.start = u ∧ p.finish = v <;> simp [h, R]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hsplit]
    have hperC_sum : ∀ C ∈ (sccs (deleteEdges G.digraph B)).attach,
        (∑ p : SimplePath G.digraph,
            if p.start = u ∧ p.finish = v then liftVal C.1 C.2 p else 0) =
        if u ∈ C.1 ∧ v ∈ C.1 then D.val u v else 0 := by
      intro ⟨C, hC⟩ _
      have : Fintype (SimplePath (G.induced C).digraph) := Fintype.ofFinite _
      by_cases huv : u ∈ C ∧ v ∈ C
      · simp only [huv, and_self, ↓reduceIte]
        have hr := (Routing.routes_iff _ _).mp (hRC_routes C hC) ⟨u, huv.1⟩ ⟨v, huv.2⟩
        rw [finsum_eq_sum_of_fintype] at hr
        rw [← hr]
        have himg : (∑ p : SimplePath G.digraph,
              if p.start = u ∧ p.finish = v then liftVal C hC p else 0) =
            ∑ p ∈ Finset.univ.image (SimplePath.liftInduced (G := G) (C := C)),
              if p.start = u ∧ p.finish = v then liftVal C hC p else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
          have hno : ¬ ∃ q : SimplePath (G.induced C).digraph, q.liftInduced = p := by
            rintro ⟨q, rfl⟩
            exact hp (Finset.mem_image_of_mem _ (Finset.mem_univ q))
          simp [liftVal, hno]
        rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ SimplePath.liftInduced_injective h)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hliftVal_eq C hC q, q.liftInduced_start, q.liftInduced_finish]
        have hiff : (q.start.1 = u ∧ q.finish.1 = v) ↔
            (q.start = ⟨u, huv.1⟩ ∧ q.finish = ⟨v, huv.2⟩) := by
          simp [Subtype.ext_iff]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      · simp only [huv, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        split_ifs with h1
        · dsimp only [liftVal]
          split_ifs with h2
          · exfalso
            obtain ⟨q, rfl⟩ := h2
            have huC : u ∈ C := h1.1 ▸ q.liftInduced_start ▸ q.start.2
            have hvC : v ∈ C := h1.2 ▸ q.liftInduced_finish ▸ q.finish.2
            exact huv ⟨huC, hvC⟩
          · rfl
        · rfl
    rw [Finset.sum_congr rfl hperC_sum]
    by_cases hsame : SameSCC (deleteEdges G.digraph B) u v
    · let C₀ := sccOf (deleteEdges G.digraph B) u
      have hC₀ : C₀ ∈ sccs (deleteEdges G.digraph B) := sccOf_mem_sccs _ u
      have hvC₀ : v ∈ C₀ := (mem_sccOf_iff _ u v).mpr hsame
      rw [Finset.sum_eq_single ⟨C₀, hC₀⟩]
      · simp [C₀, hvC₀]
      · intro ⟨C, hC⟩ _ hne
        have hnot : ¬ (u ∈ C ∧ v ∈ C) := by
          rintro ⟨huC, _⟩
          apply hne
          exact Subtype.ext (sccOf_eq_of_mem_sccs hC huC).symm
        simp [hnot]
      · intro habs; exact absurd (Finset.mem_attach _ _) habs
    · rw [hcc u v hsame]
      refine Finset.sum_eq_zero fun ⟨C, hC⟩ _ ↦ ?_
      have hnot : ¬ (u ∈ C ∧ v ∈ C) := by
        rintro ⟨huC, hvC⟩
        have hEq := sccOf_eq_of_mem_sccs hC huC
        exact hsame ((mem_sccOf_iff _ u v).mp (hEq ▸ hvC))
      simp [hnot]
  · -- Verify congestion ≤ γ
    rw [Routing.hasCongestion_iff]
    intro u v hadj
    rw [finsum_eq_sum_of_fintype]
    have hsplit : (∑ p : SimplePath G.digraph,
          @ite ℝ ((u, v) ∈ pathArcs p.vertices) (Classical.propDecidable _) (R.val p) 0) =
        ∑ C ∈ (sccs (deleteEdges G.digraph B)).attach,
          ∑ p : SimplePath G.digraph,
            if (u, v) ∈ pathArcs p.vertices then liftVal C.1 C.2 p else 0 := by
      have h1 : ∀ p : SimplePath G.digraph,
          (@ite ℝ ((u, v) ∈ pathArcs p.vertices) (Classical.propDecidable _) (R.val p) 0) =
          ∑ C ∈ (sccs (deleteEdges G.digraph B)).attach,
            if (u, v) ∈ pathArcs p.vertices then liftVal C.1 C.2 p else 0 := fun p ↦ by
        by_cases h : (u, v) ∈ pathArcs p.vertices <;> simp [h, R]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hsplit]
    have hperC_edge : ∀ C ∈ (sccs (deleteEdges G.digraph B)).attach,
        (∑ p : SimplePath G.digraph,
            if (u, v) ∈ pathArcs p.vertices then liftVal C.1 C.2 p else 0) ≤
        if u ∈ C.1 ∧ v ∈ C.1 then γ * (G.cap u v : ℝ) else 0 := by
      intro ⟨C, hC⟩ _
      have : Fintype (SimplePath (G.induced C).digraph) := Fintype.ofFinite _
      have himg : (∑ p : SimplePath G.digraph,
            if (u, v) ∈ pathArcs p.vertices then liftVal C hC p else 0) =
          ∑ q : SimplePath (G.induced C).digraph,
            if (u, v) ∈ pathArcs q.liftInduced.vertices then (R_C C hC).val q else 0 := by
        have hsub : (∑ p : SimplePath G.digraph,
              if (u, v) ∈ pathArcs p.vertices then liftVal C hC p else 0) =
            ∑ p ∈ Finset.univ.image (SimplePath.liftInduced (G := G) (C := C)),
              if (u, v) ∈ pathArcs p.vertices then liftVal C hC p else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
          have hno : ¬ ∃ q : SimplePath (G.induced C).digraph, q.liftInduced = p := by
            rintro ⟨q, rfl⟩
            exact hp (Finset.mem_image_of_mem _ (Finset.mem_univ q))
          simp [liftVal, hno]
        rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ SimplePath.liftInduced_injective h)]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [hliftVal_eq C hC q]
      rw [himg]
      by_cases huv : u ∈ C ∧ v ∈ C
      · simp only [huv, and_self, ↓reduceIte]
        have hadjC : (G.induced C).digraph.Adj ⟨u, huv.1⟩ ⟨v, huv.2⟩ :=
          (G.induced_adj C ⟨u, huv.1⟩ ⟨v, huv.2⟩).mpr hadj
        have hc := (Routing.hasCongestion_iff _ _ _).mp (hRC_cong C hC)
          ⟨u, huv.1⟩ ⟨v, huv.2⟩ hadjC
        rw [finsum_eq_sum_of_fintype] at hc
        calc (∑ q : SimplePath (G.induced C).digraph,
              if (u, v) ∈ pathArcs q.liftInduced.vertices then (R_C C hC).val q else 0)
            = ∑ q : SimplePath (G.induced C).digraph,
                @ite ℝ ((⟨u, huv.1⟩, ⟨v, huv.2⟩) ∈ pathArcs q.vertices)
                  (Classical.propDecidable _) ((R_C C hC).val q) 0 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              have hiff : (u, v) ∈ pathArcs q.liftInduced.vertices ↔
                  (⟨u, huv.1⟩, ⟨v, huv.2⟩) ∈ pathArcs q.vertices := by
                rw [q.mem_pathArcs_liftInduced]
                exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨huv.1, huv.2, h⟩⟩
              by_cases h1 : (u, v) ∈ pathArcs q.liftInduced.vertices
              · simp only [h1, hiff.mp h1, ↓reduceIte]
              · have h2 : (⟨u, huv.1⟩, ⟨v, huv.2⟩) ∉ pathArcs q.vertices :=
                  fun h ↦ h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceIte]
          _ ≤ γ * ((G.induced C).cap ⟨u, huv.1⟩ ⟨v, huv.2⟩ : ℝ) := hc
          _ = γ * (G.cap u v : ℝ) := by simp
      · simp only [huv, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun q _ ↦ ?_)
        have hnot : (u, v) ∉ pathArcs q.liftInduced.vertices := by
          intro hm
          obtain ⟨huC, hvC, _⟩ := (q.mem_pathArcs_liftInduced u v).mp hm
          exact huv ⟨huC, hvC⟩
        simp [hnot]
    refine (Finset.sum_le_sum fun C hC ↦ hperC_edge C hC).trans ?_
    by_cases hsame : SameSCC (deleteEdges G.digraph B) u v
    · let C₀ := sccOf (deleteEdges G.digraph B) u
      have hC₀ : C₀ ∈ sccs (deleteEdges G.digraph B) := sccOf_mem_sccs _ u
      have hvC₀ : v ∈ C₀ := (mem_sccOf_iff _ u v).mpr hsame
      rw [Finset.sum_eq_single ⟨C₀, hC₀⟩]
      · simp [C₀, hvC₀]
      · intro ⟨C, hC⟩ _ hne
        have hnot : ¬ (u ∈ C ∧ v ∈ C) := by
          rintro ⟨huC, _⟩
          apply hne
          exact Subtype.ext (sccOf_eq_of_mem_sccs hC huC).symm
        simp [hnot]
      · intro habs; exact absurd (Finset.mem_attach _ _) habs
    · have h0 : (∑ C ∈ (sccs (deleteEdges G.digraph B)).attach,
          if u ∈ C.1 ∧ v ∈ C.1 then γ * (G.cap u v : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ⟨C, hC⟩ _ ↦ ?_
        have hnot : ¬ (u ∈ C ∧ v ∈ C) := by
          rintro ⟨huC, hvC⟩
          have hEq := sccOf_eq_of_mem_sccs hC huC
          exact hsame ((mem_sccOf_iff _ u v).mp (hEq ▸ hvC))
        simp [hnot]
      rw [h0]
      exact mul_nonneg (div_nonneg (le_of_lt hden_pos) (le_of_lt hψ)) (Nat.cast_nonneg _)


end Papers.arxiv_2512_05300
