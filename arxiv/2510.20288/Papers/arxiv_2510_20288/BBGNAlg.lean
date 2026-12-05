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

public import Papers.arxiv_2510_20288.BBGNPool
public import Papers.arxiv_2510_20288.BBGNState
public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.HSTOptMatching

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBGN Worst-Case Cost Bounds & Case-1 Counterexamples (`arXiv:2510.20288`, Section 4)

Inductive harmonic-overflow analysis of `bbgnAlg` (`BBGNState.lean`) proving the Section 4 lemmas
of `arXiv:2510.20288`:

1. `bbgn_worst_bound_harmonic` and `bbgn_worst_bound`: repaired **Lemma `lem:ub-bbgn-worst`**
   (`main.tex` lines 646–652) using `1 + H_{ŝ(v)} ≤ log_2(4 ŝ(v))` over
   `V_j^+ = {v ∈ V_j | 1 ≤ ŝ(v)}`.
2. `bbgn_cost_condition`: repaired **Lemma `lem:BBGN-cost-condition`** (`main.tex` lines 623–631)
   for every min-cost perfect matching `π` (hence also for `chooseMinCostMatching S R`).
3. `bbgn_cost_condition_literal_false_at_one_server` and `bbgn_worst_literal_false_on_Vj_prime`:
   compiling Case-1 counterexamples (`Δ = 2, h = 2, α = 2, n = 2`) showing that the literal
   `log ŝ(v)` / `V_j' = {ŝ(v) ≥ 2}` forms in `main.tex` lines 623–631 and 646–652 give RHS `0`
   while `optCost S R = 1 > 0`.

## Main definitions

* `Papers.arxiv_2510_20288.childSurplus`: `∑_i (r̂(c_i(v)) - ŝ(c_i(v)))^+` at internal node `v`.
* `Papers.arxiv_2510_20288.ancestorServerCount`: `ŝ(p(u, ℓ))`.

## Main results

* `Papers.arxiv_2510_20288.bbgn_worst_bound`: repaired **Lemma `lem:ub-bbgn-worst`**.
* `Papers.arxiv_2510_20288.bbgn_cost_condition`: repaired **Lemma `lem:BBGN-cost-condition`**.
* `Papers.arxiv_2510_20288.bbgn_cost_condition_literal_false_at_one_server`: Case-1
  counterexample to literal Lemma `lem:BBGN-cost-condition`.
* `Papers.arxiv_2510_20288.bbgn_worst_literal_false_on_Vj_prime`: Case-1 counterexample to
  literal Lemma `lem:ub-bbgn-worst`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open Cslib.Probability.PMF

/-! ### Inductive Expected-Cost Analysis of `bbgnAlg` -/

section BBGNAnalysis

private def rootNode (Δ h : ℕ) : HSTNode Δ h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, Fin.elim0⟩

private lemma match_option_eq_elim' {α β : Type*} (b : β) (f : α → β) (o : Option α) :
    (match o with | some s => f s | none => b) = Option.elim' b f o := by
  cases o <;> rfl

/-- Exact scaling of HST leaf distance when the top coordinates agree:
`dist u v = α⁻¹ * dist u_tail v_tail`. -/
private lemma hst_dist_succ_of_coord_zero_eq {Δ h : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (u v : HSTLeaf Δ (h + 1) α hα) (h0 : u.coords 0 = v.coords 0) :
    dist u v =
      α⁻¹ * dist (⟨fun k ↦ u.coords k.succ⟩ : HSTLeaf Δ h α hα) ⟨fun k ↦ v.coords k.succ⟩ := by
  let u' : HSTLeaf Δ h α hα := ⟨fun k ↦ u.coords k.succ⟩
  let v' : HSTLeaf Δ h α hα := ⟨fun k ↦ v.coords k.succ⟩
  have hlca : HSTLeaf.lcaDepth u v = HSTLeaf.lcaDepth u' v' + 1 := by
    apply le_antisymm
    · have hle : HSTLeaf.lcaDepth u v - 1 ≤ HSTLeaf.lcaDepth u' v' := by
        refine HSTLeaf.le_lcaDepth_of_agree
          (by have := HSTLeaf.lcaDepth_le u v; omega) fun k hk ↦ ?_
        exact HSTLeaf.coords_eq_of_lt_lcaDepth (i := k.succ) (by simp only [Fin.val_succ]; omega)
      have hpos : 1 ≤ HSTLeaf.lcaDepth u v := by
        refine HSTLeaf.le_lcaDepth_of_agree (Nat.succ_pos h) fun i hi ↦ ?_
        have hi0 : i = 0 := Fin.ext (by change i.1 = 0; omega)
        subst hi0; exact h0
      omega
    · refine HSTLeaf.le_lcaDepth_of_agree
        (by have := HSTLeaf.lcaDepth_le u' v'; omega) fun i ↦ ?_
      refine Fin.cases (fun _ ↦ h0) (fun k hi ↦ ?_) i
      have hk : k.1 < HSTLeaf.lcaDepth u' v' := by
        have : k.succ.1 = k.1 + 1 := Fin.val_succ k
        omega
      exact HSTLeaf.coords_eq_of_lt_lcaDepth (u := u') (v := v') (i := k) hk
  rw [HSTLeaf.dist_eq, HSTLeaf.dist_eq, hlca]
  have hα0 : α ≠ 0 := by linarith
  have hsum : ∑ i ∈ Finset.Ico (HSTLeaf.lcaDepth u' v' + 1) (h + 1), α ^ (-(i : ℤ)) =
      α⁻¹ * ∑ j ∈ Finset.Ico (HSTLeaf.lcaDepth u' v') h, α ^ (-(j : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have h1 : (-(i : ℤ)) = -1 + -((i - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_add₀ hα0, zpow_neg_one]
  rw [hsum]
  ring

/-- Expected number of top-level pool events (`ev = true`) at height `h + 1`. -/
private noncomputable def bbgnTopEvents {Δ h n : ℕ}
    (ch : Fin Δ → BBGNState Δ h n) (B : Finset (Fin n)) : List (Fin (h + 1) → Fin Δ) → ℝ
  | [] => 0
  | r :: rest =>
    let c := r 0
    let P := BBGNState.childUnion ch
    ∑ x : BBGNState Δ h n × Option (Fin n),
      (bbgnTreeStep (ch c) (fun k ↦ r k.succ) x).toReal *
        let ch' := Function.update ch c x.1
        let op : PoolOp (Fin n) := match x.2 with | some s => .shrink s | none => .overflow
        ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
          (bbgnPoolStep P B op y).toReal *
            ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest)

private lemma bbgnTopEvents_cons {Δ h n : ℕ}
    (ch : Fin Δ → BBGNState Δ h n) (B : Finset (Fin n))
    (r : Fin (h + 1) → Fin Δ) (rest : List (Fin (h + 1) → Fin Δ)) :
    bbgnTopEvents ch B (r :: rest) =
      ∑ x : BBGNState Δ h n × Option (Fin n),
        (bbgnTreeStep (ch (r 0)) (fun k ↦ r k.succ) x).toReal *
          ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
            (bbgnPoolStep (BBGNState.childUnion ch) B
              (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
              ((if y.2.2 then (1 : ℝ) else 0) +
                bbgnTopEvents (Function.update ch (r 0) x.1) y.1 rest) := by rfl

/-- Subsequence of requests in `qs` entering child `c : Fin Δ`, stripped of their top coordinate. -/
private def childReqs {Δ h : ℕ} (c : Fin Δ) (qs : List (Fin (h + 1) → Fin Δ)) :
    List (Fin h → Fin Δ) :=
  qs.filterMap fun r ↦ if r 0 = c then some (fun k ↦ r k.succ) else none

private lemma childReqs_cons_eq {Δ h : ℕ} (r : Fin (h + 1) → Fin Δ)
    (qs : List (Fin (h + 1) → Fin Δ)) :
    childReqs (r 0) (r :: qs) = (fun k ↦ r k.succ) :: childReqs (r 0) qs := by
  simp [childReqs]

private lemma childReqs_cons_ne {Δ h : ℕ} {c : Fin Δ} (r : Fin (h + 1) → Fin Δ)
    (qs : List (Fin (h + 1) → Fin Δ)) (hc : r 0 ≠ c) :
    childReqs c (r :: qs) = childReqs c qs := by
  simp [childReqs, hc]

/-- **One-level cost decomposition**: at height `h + 1` with `α ≥ 2`, `bbgnTreeCost` is bounded by
`α⁻¹ * ∑ c, bbgnTreeCost h (ch c) (childReqs c qs) + 4 * bbgnTopEvents ch B qs`. -/
private lemma bbgnTreeCost_succ_le {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α} (hα2 : 2 ≤ α)
    (S : Fin n → Fin (h + 1) → Fin Δ) :
    ∀ (qs : List (Fin (h + 1) → Fin Δ)) (ch : Fin Δ → BBGNState Δ h n) (B : Finset (Fin n)),
      BBGNState.Valid (h := h + 1) S (ch, B) →
      bbgnTreeCost (h + 1) α hα S (ch, B) qs ≤
        α⁻¹ * (∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ) (ch c) (childReqs c qs)) +
          4 * bbgnTopEvents ch B qs := by
  intro qs
  induction qs with
  | nil =>
    intro ch B _
    simp [bbgnTreeCost_nil, bbgnTopEvents, childReqs]
  | cons r rest ih =>
    intro ch B hval
    obtain ⟨hch_val, hch_coord, hBP⟩ := hval
    let c₀ := r 0
    let r' : Fin h → Fin Δ := fun k ↦ r k.succ
    let P := BBGNState.childUnion ch
    rw [bbgnTreeCost_cons, bbgnTreeStep_succ, sum_bind_mul]
    simp_rw [sum_map_mul]
    have hinner_le : ∀ x : BBGNState Δ h n × Option (Fin n),
        (bbgnTreeStep (ch c₀) r' x).toReal *
          ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
            (bbgnPoolStep P B
              (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
              ((match y.2.1 with
                | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                | none => 0) +
                bbgnTreeCost (h + 1) α hα S (Function.update ch c₀ x.1, y.1) rest) ≤
        (bbgnTreeStep (ch c₀) r' x).toReal *
          (α⁻¹ * ((match x.2 with
              | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
              | none => 0) +
              ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                (Function.update ch c₀ x.1 c) (childReqs c rest)) +
            4 * ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
              (bbgnPoolStep P B
                (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                ((if y.2.2 then (1 : ℝ) else 0) +
                  bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest)) := by
      intro ⟨stc', out_c⟩
      dsimp only
      by_cases hx0 : bbgnTreeStep (ch c₀) r' (stc', out_c) = 0
      · simp [hx0]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsupp_c := (PMF.mem_support_iff _ _).2 hx0
        obtain ⟨hstc'_val, hstc'_pool⟩ := bbgnTreeStep_support_props (hch_val c₀) r' hsupp_c
        let ch' := Function.update ch c₀ stc'
        have hgo : ∀ (op : PoolOp (Fin n)) (d_c : ℝ),
            op.ValidAt P →
            0 ≤ d_c →
            (∀ y : Finset (Fin n) × Option (Fin n) × Bool,
              y ∈ (bbgnPoolStep P B op).support →
              ((ch', y.1), y.2.1) ∈ (bbgnTreeStep (h := h + 1) (ch, B) r).support) →
            (∀ y : Finset (Fin n) × Option (Fin n) × Bool,
              y ∈ (bbgnPoolStep P B op).support → y.2.2 = false →
              (match y.2.1 with
                | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                | none => 0) ≤ α⁻¹ * d_c) →
            ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B op y).toReal *
                  ((match y.2.1 with
                    | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                    | none => 0) +
                    bbgnTreeCost (h + 1) α hα S (ch', y.1) rest) ≤
              α⁻¹ * (d_c +
                  ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                    (ch' c) (childReqs c rest)) +
                4 * ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                  (bbgnPoolStep P B op y).toReal *
                    ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) := by
          intro op d_c _ hdc_nn hsupp_lift hfalse_le
          have hstep_dist : ∀ y : Finset (Fin n) × Option (Fin n) × Bool,
              y ∈ (bbgnPoolStep P B op).support →
              (match y.2.1 with
                | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                | none => 0) +
                bbgnTreeCost (h + 1) α hα S (ch', y.1) rest ≤
              α⁻¹ * (d_c +
                  ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                    (ch' c) (childReqs c rest)) +
                4 * ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) := by
            intro y hsupp_y
            have hval_top : BBGNState.Valid (h := h + 1) S (ch, B) := ⟨hch_val, hch_coord, hBP⟩
            have hval' :=
              (bbgnTreeStep_support_props hval_top r (hsupp_lift y hsupp_y)).1
            have hih := ih ch' y.1 hval'
            have h1step : (match y.2.1 with
                  | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                  | none => 0) ≤
                α⁻¹ * d_c + 4 * (if y.2.2 then (1 : ℝ) else 0) := by
              by_cases hev : y.2.2 = true
              · simp only [hev, ↓reduceIte, mul_one]
                have hnn : 0 ≤ α⁻¹ * d_c := mul_nonneg (inv_nonneg.2 (by linarith)) hdc_nn
                cases hopt : y.2.1 with
                | none => linarith
                | some s =>
                  have hdiam := hst_dist_le_four_mul_zpow_of_inSubtree (Δ := Δ) (h := h + 1)
                    (α := α) (hα := hα) hα2
                    (v := rootNode Δ (h + 1)) (u := ⟨S s⟩) (w := ⟨r⟩)
                    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
                  have hroot_h : (rootNode Δ (h + 1)).height = h + 1 := rfl
                  rw [hroot_h, sub_self, zpow_zero, mul_one] at hdiam
                  linarith
              · have hevf : y.2.2 = false := Bool.eq_false_iff.2 hev
                simp only [hevf, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
                exact hfalse_le y hsupp_y hevf
            linarith
          calc
            ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B op y).toReal *
                  ((match y.2.1 with
                    | some s => dist (⟨S s⟩ : HSTLeaf Δ (h + 1) α hα) ⟨r⟩
                    | none => 0) +
                    bbgnTreeCost (h + 1) α hα S (ch', y.1) rest)
              ≤ ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                  (bbgnPoolStep P B op y).toReal *
                    (α⁻¹ * (d_c +
                        ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                          (ch' c) (childReqs c rest)) +
                      4 * ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest)) := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                by_cases hy0 : bbgnPoolStep P B op y = 0
                · simp [hy0]
                · exact mul_le_mul_of_nonneg_left (hstep_dist y ((PMF.mem_support_iff _ _).2 hy0))
                    ENNReal.toReal_nonneg
            _ = α⁻¹ * (d_c +
                  ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                    (ch' c) (childReqs c rest)) +
                4 * ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                  (bbgnPoolStep P B op y).toReal *
                    ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) := by
                have hrhs : ∀ y : Finset (Fin n) × Option (Fin n) × Bool,
                    (bbgnPoolStep P B op y).toReal *
                      (α⁻¹ * (d_c +
                          ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                            (ch' c) (childReqs c rest)) +
                        4 * ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest)) =
                    (bbgnPoolStep P B op y).toReal *
                      (α⁻¹ * (d_c +
                          ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                            (ch' c) (childReqs c rest))) +
                    4 * ((bbgnPoolStep P B op y).toReal *
                      ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest)) :=
                  fun y ↦ by ring
                simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one,
                  one_mul, ← Finset.mul_sum]
        cases out_c with
        | none =>
          refine hgo .overflow 0 trivial le_rfl (fun y hy ↦ ?_) (fun y hy hev ↦ ?_)
          · rw [bbgnTreeStep_succ, PMF.mem_support_bind_iff]
            exact ⟨(stc', none), hsupp_c, (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩⟩
          · have hf := (bbgnPoolStep_support_props hBP (op := .overflow) trivial hy).2.2 hev
            rw [hf]; simp
        | some sc =>
          have hop : PoolOp.ValidAt P (.shrink sc) := by
            change sc ∈ BBGNState.childUnion ch
            rw [BBGNState.childUnion_eq]
            exact Finset.mem_biUnion.2 ⟨c₀, Finset.mem_univ _, hstc'_pool.1⟩
          refine hgo (.shrink sc) (dist (⟨fun k ↦ S sc k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩)
            hop dist_nonneg (fun y hy ↦ ?_) (fun y hy hev ↦ ?_)
          · rw [bbgnTreeStep_succ, PMF.mem_support_bind_iff]
            exact ⟨(stc', some sc), hsupp_c, (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩⟩
          · have hf := (bbgnPoolStep_support_props hBP hop hy).2.2 hev
            rw [hf]
            exact le_of_eq
              (hst_dist_succ_of_coord_zero_eq ⟨S sc⟩ ⟨r⟩ (hch_coord c₀ sc hstc'_pool.1))
    refine (Finset.sum_le_sum fun x _ ↦ hinner_le x).trans (le_of_eq ?_)
    have hsplit_top :
        ∑ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            (α⁻¹ * ((match x.2 with
                | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
                | none => 0) +
                ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                  (Function.update ch c₀ x.1 c) (childReqs c rest)) +
              4 * ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B
                  (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                  ((if y.2.2 then (1 : ℝ) else 0) +
                    bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest)) =
        (∑ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            (α⁻¹ * ((match x.2 with
                | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
                | none => 0) +
                ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                  (Function.update ch c₀ x.1 c) (childReqs c rest)))) +
        ∑ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            (4 * ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
              (bbgnPoolStep P B
                (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                ((if y.2.2 then (1 : ℝ) else 0) +
                  bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ mul_add _ _ _
    rw [hsplit_top]
    congr 1
    · have hfactor : ∀ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            (α⁻¹ * ((match x.2 with
                | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
                | none => 0) +
                ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                  (Function.update ch c₀ x.1 c) (childReqs c rest))) =
          α⁻¹ * ((bbgnTreeStep (ch c₀) r' x).toReal *
            ((match x.2 with
                | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
                | none => 0) +
                ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
                  (Function.update ch c₀ x.1 c) (childReqs c rest))) := fun _ ↦ by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      congr 1
      have hsplit_c : ∀ x : BBGNState Δ h n × Option (Fin n),
          (match x.2 with
            | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
            | none => 0) +
          ∑ c : Fin Δ, bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
            (Function.update ch c₀ x.1 c) (childReqs c rest) =
          ((match x.2 with
            | some s => dist (⟨fun k ↦ S s k.succ⟩ : HSTLeaf Δ h α hα) ⟨r'⟩
            | none => 0) +
            bbgnTreeCost h α hα (fun j k ↦ S j k.succ) x.1 (childReqs c₀ rest)) +
          ∑ c ∈ Finset.univ.erase c₀,
            bbgnTreeCost h α hα (fun j k ↦ S j k.succ) (ch c) (childReqs c rest) := by
        intro x
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Function.update_self]
        have her : ∑ c ∈ Finset.univ.erase c₀,
            bbgnTreeCost h α hα (fun j k ↦ S j k.succ)
              (Function.update ch c₀ x.1 c) (childReqs c rest) =
            ∑ c ∈ Finset.univ.erase c₀,
              bbgnTreeCost h α hα (fun j k ↦ S j k.succ) (ch c) (childReqs c rest) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.1 hc).1]
        rw [her]; ring
      simp_rw [hsplit_c, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one,
        one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      congr 1
      · rw [childReqs_cons_eq, bbgnTreeCost_cons]
        simp_rw [mul_add, Finset.sum_add_distrib]
        rfl
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [childReqs_cons_ne r rest (Ne.symm (Finset.mem_erase.1 hc).1)]
    · rw [bbgnTopEvents_cons, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by dsimp only [c₀, r', P]; ring

/-- Deterministic total number of child overflows arriving at the root of height `h + 1`. -/
private def childOverflows {Δ h n : ℕ}
    (ch : Fin Δ → BBGNState Δ h n) (qs : List (Fin (h + 1) → Fin Δ)) : ℕ :=
  ∑ c : Fin Δ, (qs.countP (fun r ↦ decide (r 0 = c)) - (ch c).exportedPool.card)

private lemma harmonic_cast_nonneg' (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  exact_mod_cast (by
    rw [harmonic]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity : (0 : ℚ) ≤ harmonic k)

/-- **Top-level Uniform Pool Harmonic Bound**: averaging `bbgnTopEvents ch B qs` over
`B ~ uniformPowersetCard (childUnion ch) b hb` yields the exact harmonic overflow bound. -/
private lemma bbgnTopEvents_uniform_le {Δ h n : ℕ} (S : Fin n → Fin (h + 1) → Fin Δ) :
    ∀ (qs : List (Fin (h + 1) → Fin Δ)) (ch : Fin Δ → BBGNState Δ h n)
      (b : ℕ) (hb : b ≤ (BBGNState.childUnion ch).card),
      (∀ c : Fin Δ, (ch c).Valid (fun j k ↦ S j k.succ)) →
      (∀ c : Fin Δ, ∀ s ∈ (ch c).exportedPool, S s 0 = c) →
      ∑ B : Finset (Fin n),
          (uniformPowersetCard (BBGNState.childUnion ch) b hb B).toReal *
            bbgnTopEvents ch B qs ≤
        if (BBGNState.childUnion ch).card = 0 then 0
        else (childOverflows ch qs : ℝ) +
          ((b + childOverflows ch qs : ℕ) : ℝ) * (harmonic (BBGNState.childUnion ch).card : ℝ) := by
  intro qs
  induction qs with
  | nil =>
    intro ch b hb _ _
    simp only [bbgnTopEvents, mul_zero, Finset.sum_const_zero]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (harmonic_cast_nonneg' _))
  | cons r rest ih =>
    intro ch b hb hch_val hch_coord
    let c₀ := r 0
    let r' : Fin h → Fin Δ := fun k ↦ r k.succ
    let P := BBGNState.childUnion ch
    have hswap :
        ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
            bbgnTopEvents ch B (r :: rest) =
        ∑ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
              ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B
                  (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                  ((if y.2.2 then (1 : ℝ) else 0) +
                    bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest) := by
      simp_rw [bbgnTopEvents_cons, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hswap]
    have hbranch : ∀ x : BBGNState Δ h n × Option (Fin n),
        x ∈ (bbgnTreeStep (ch c₀) r').support →
        ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
            ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
              (bbgnPoolStep P B
                (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                ((if y.2.2 then (1 : ℝ) else 0) +
                  bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest) ≤
          if P.card = 0 then 0
          else (childOverflows ch (r :: rest) : ℝ) +
            ((b + childOverflows ch (r :: rest) : ℕ) : ℝ) * (harmonic P.card : ℝ) := by
      rintro ⟨stc', out_c⟩ hsupp_c
      dsimp only
      obtain ⟨hstc'_val, hstc'_pool⟩ := bbgnTreeStep_support_props (hch_val c₀) r' hsupp_c
      let ch' := Function.update ch c₀ stc'
      let op : PoolOp (Fin n) := Option.elim' .overflow .shrink out_c
      have hop_eq : (match out_c with | some s => PoolOp.shrink s | none => .overflow) = op := by
        cases out_c <;> rfl
      have hch'_val : ∀ c : Fin Δ, (ch' c).Valid (fun j k ↦ S j k.succ) := by
        intro c
        by_cases hc : c = c₀
        · subst hc; simpa [ch'] using hstc'_val
        · simp [ch', Function.update_of_ne hc, hch_val c]
      have hch'_coord : ∀ c : Fin Δ, ∀ s ∈ (ch' c).exportedPool, S s 0 = c := by
        intro c s hs
        by_cases hc : c = c₀
        · subst hc
          simp only [ch', Function.update_self] at hs
          cases out_c with
          | none => rw [hstc'_pool.2] at hs; exact absurd hs (Finset.notMem_empty s)
          | some sc =>
            rw [hstc'_pool.2] at hs
            exact hch_coord c₀ s (Finset.mem_of_mem_erase hs)
        · simp only [ch', Function.update_of_ne hc] at hs
          exact hch_coord c s hs
      have hop : op.ValidAt P := by
        cases out_c with
        | none => trivial
        | some sc =>
          change sc ∈ BBGNState.childUnion ch
          rw [BBGNState.childUnion_eq]
          exact Finset.mem_biUnion.2 ⟨c₀, Finset.mem_univ _, hstc'_pool.1⟩
      have hnext_union : BBGNState.childUnion ch' = op.nextPool P := by
        cases out_c with
        | none =>
          change BBGNState.childUnion ch' = PoolOp.nextPool P .overflow
          rw [PoolOp.nextPool_overflow]
          ext j
          simp only [BBGNState.childUnion_eq, Finset.mem_biUnion, Finset.mem_univ, true_and, P]
          constructor
          · rintro ⟨c, hc⟩
            by_cases hcr : c = c₀
            · subst hcr; simp only [ch', Function.update_self, hstc'_pool.2] at hc
              exact absurd hc (Finset.notMem_empty j)
            · simp only [ch', Function.update_of_ne hcr] at hc; exact ⟨c, hc⟩
          · rintro ⟨c, hc⟩
            by_cases hcr : c = c₀
            · subst hcr; rw [hstc'_pool.1] at hc; exact absurd hc (Finset.notMem_empty j)
            · exact ⟨c, by simp [ch', Function.update_of_ne hcr, hc]⟩
        | some sc =>
          change BBGNState.childUnion ch' = PoolOp.nextPool P (.shrink sc)
          rw [PoolOp.nextPool_shrink]
          ext j
          simp only [BBGNState.childUnion_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_erase, P]
          constructor
          · rintro ⟨c, hc⟩
            by_cases hcr : c = c₀
            · subst hcr
              simp only [ch', Function.update_self, hstc'_pool.2, Finset.mem_erase] at hc
              exact ⟨hc.1, c₀, hc.2⟩
            · simp only [ch', Function.update_of_ne hcr] at hc
              have hjne : j ≠ sc := by
                intro hjeq; subst hjeq
                exact hcr ((hch_coord c j hc).symm.trans (hch_coord c₀ j hstc'_pool.1))
              exact ⟨hjne, c, hc⟩
          · rintro ⟨hjne, c, hc⟩
            by_cases hcr : c = c₀
            · subst hcr
              exact ⟨c₀, by simp [ch', Function.update_self, hstc'_pool.2, hjne, hc]⟩
            · exact ⟨c, by simp [ch', Function.update_of_ne hcr, hc]⟩
      have hstep_decomp :
          ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
              ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B op y).toReal *
                  ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) =
          (∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
              ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B op y).toReal * (if y.2.2 then (1 : ℝ) else 0)) +
          ∑ B' : Finset (Fin n),
            (uniformPowersetCard (op.nextPool P) (op.nextCard P b)
              (op.nextCard_le hop) B').toReal * bbgnTopEvents ch' B' rest := by
        have h1 : ∀ B : Finset (Fin n),
            ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
              (bbgnPoolStep P B op y).toReal *
                ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) =
            (∑ y : Finset (Fin n) × Option (Fin n) × Bool,
              (bbgnPoolStep P B op y).toReal * (if y.2.2 then (1 : ℝ) else 0)) +
            ∑ B' : Finset (Fin n),
              ((bbgnPoolStep P B op).map Prod.fst B').toReal * bbgnTopEvents ch' B' rest := by
          intro B
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          exact (sum_map_mul (bbgnPoolStep P B op) Prod.fst
            (fun B' ↦ bbgnTopEvents ch' B' rest)).symm
        simp_rw [h1, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← bbgnPoolStep_uniform_marginal P b hb op hop, sum_bind_mul]
      have hop_fn : ∀ o : Option (Fin n),
          (match o with | some s => PoolOp.shrink s | none => PoolOp.overflow) =
            Option.elim' PoolOp.overflow PoolOp.shrink o := fun o ↦ by cases o <;> rfl
      simp_rw [hop_fn out_c]
      change ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
          ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
            (bbgnPoolStep P B op y).toReal *
              ((if y.2.2 then (1 : ℝ) else 0) + bbgnTopEvents ch' y.1 rest) ≤ _
      rw [hstep_decomp, bbgnPoolStep_expected_event P b hb op hop]
      have hb' : op.nextCard P b ≤ (BBGNState.childUnion ch').card := by
        rw [hnext_union]; exact op.nextCard_le hop
      have hih := ih ch' (op.nextCard P b) hb' hch'_val hch'_coord
      have hunif_eq : ∑ B' : Finset (Fin n),
          (uniformPowersetCard (op.nextPool P) (op.nextCard P b) (op.nextCard_le hop) B').toReal *
            bbgnTopEvents ch' B' rest =
          ∑ B' : Finset (Fin n),
            (uniformPowersetCard (BBGNState.childUnion ch') (op.nextCard P b) hb' B').toReal *
              bbgnTopEvents ch' B' rest := by
        refine Finset.sum_congr rfl fun B' _ ↦ ?_
        simp only [uniformPowersetCard_apply, hnext_union]
      rw [hunif_eq]
      refine (add_le_add le_rfl hih).trans ?_
      rw [hnext_union]
      cases out_c with
      | none =>
        have hK : childOverflows ch (r :: rest) = 1 + childOverflows ch' rest := by
          unfold childOverflows
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
          have her : ∑ c ∈ Finset.univ.erase c₀,
              ((r :: rest).countP (fun q ↦ decide (q 0 = c)) - (ch c).exportedPool.card) =
              ∑ c ∈ Finset.univ.erase c₀,
                (rest.countP (fun q ↦ decide (q 0 = c)) - (ch' c).exportedPool.card) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have hne : r 0 ≠ c := Ne.symm (Finset.mem_erase.1 hc).1
            simp [ch', Function.update_of_ne (Finset.mem_erase.1 hc).1, hne]
          rw [her]
          have hc0_eq : (r :: rest).countP (fun q ↦ decide (q 0 = c₀)) =
              rest.countP (fun q ↦ decide (q 0 = c₀)) + 1 := by simp [c₀]
          have hcard0 : (ch c₀).exportedPool.card = 0 := by rw [hstc'_pool.1]; rfl
          have hcard0' : (ch' c₀).exportedPool.card = 0 := by simp [ch', hstc'_pool.2]
          rw [hc0_eq, hcard0, hcard0']
          omega
        simp only [op, Option.elim', PoolOp.nextPool_overflow, PoolOp.nextCard_overflow]
        by_cases hP0 : P.card = 0
        · simp [hP0]
        · simp only [hP0, ↓reduceIte, hK]
          by_cases hlt : b < P.card
          · have hmin : min (b + 1) P.card = b + 1 := min_eq_left hlt
            simp only [hlt, ↓reduceIte, hmin]
            have hcast : ((b + 1 + childOverflows ch' rest : ℕ) : ℝ) =
                ((b + (1 + childOverflows ch' rest) : ℕ) : ℝ) := by congr 1; omega
            rw [hcast]; push_cast; linarith
          · simp only [hlt, ↓reduceIte]
            have hle : min (b + 1) P.card ≤ b + 1 := min_le_left _ _
            have hmono : ((min (b + 1) P.card + childOverflows ch' rest : ℕ) : ℝ) ≤
                ((b + (1 + childOverflows ch' rest) : ℕ) : ℝ) := by
              exact_mod_cast (by omega :
                min (b + 1) P.card + childOverflows ch' rest ≤
                  b + (1 + childOverflows ch' rest))
            have hmul := mul_le_mul_of_nonneg_right hmono (harmonic_cast_nonneg' P.card)
            push_cast at hmul ⊢
            linarith
      | some sc =>
        have hsc_in : sc ∈ P := by
          change sc ∈ BBGNState.childUnion ch
          rw [BBGNState.childUnion_eq]
          exact Finset.mem_biUnion.2 ⟨c₀, Finset.mem_univ _, hstc'_pool.1⟩
        have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨sc, hsc_in⟩
        have hPne : P.card ≠ 0 := by omega
        have hK : childOverflows ch (r :: rest) = childOverflows ch' rest := by
          unfold childOverflows
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
          have her : ∑ c ∈ Finset.univ.erase c₀,
              ((r :: rest).countP (fun q ↦ decide (q 0 = c)) - (ch c).exportedPool.card) =
              ∑ c ∈ Finset.univ.erase c₀,
                (rest.countP (fun q ↦ decide (q 0 = c)) - (ch' c).exportedPool.card) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have hne : r 0 ≠ c := Ne.symm (Finset.mem_erase.1 hc).1
            simp [ch', Function.update_of_ne (Finset.mem_erase.1 hc).1, hne]
          rw [her]
          have hc0_eq : (r :: rest).countP (fun q ↦ decide (q 0 = c₀)) =
              rest.countP (fun q ↦ decide (q 0 = c₀)) + 1 := by simp [c₀]
          have hcard0' : (ch' c₀).exportedPool.card = (ch c₀).exportedPool.card - 1 := by
            simp [ch', hstc'_pool.2, Finset.card_erase_of_mem hstc'_pool.1]
          have hpos0 : 1 ≤ (ch c₀).exportedPool.card := Finset.card_pos.2 ⟨sc, hstc'_pool.1⟩
          rw [hc0_eq, hcard0']
          omega
        simp only [op, Option.elim', PoolOp.nextPool_shrink, PoolOp.nextCard_shrink,
          Finset.card_erase_of_mem hsc_in, hPne, ↓reduceIte, hK]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hPpos
        have hcard_er : P.card - 1 = m := by omega
        rw [hcard_er, hm]
        have hH_succ : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [harmonic_succ]; push_cast; ring
        have hb_le : (b : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            ((b + childOverflows ch' rest : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.le_add_right b (childOverflows ch' rest)
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, add_zero]
          have hK_nn : (0 : ℝ) ≤ (childOverflows ch' rest : ℝ) := by positivity
          rw [hH_succ]
          simp only [harmonic_zero, Rat.cast_zero, zero_add]
          linarith
        · simp only [hm0, ↓reduceIte]
          have hmin_le : ((min b m + childOverflows ch' rest : ℕ) : ℝ) ≤
              ((b + childOverflows ch' rest : ℕ) : ℝ) := by
            exact_mod_cast (by have := min_le_left b m; omega :
              min b m + childOverflows ch' rest ≤ b + childOverflows ch' rest)
          have hmul := mul_le_mul_of_nonneg_right hmin_le (harmonic_cast_nonneg' m)
          rw [hH_succ, mul_add]
          linarith
    calc
      ∑ x : BBGNState Δ h n × Option (Fin n),
          (bbgnTreeStep (ch c₀) r' x).toReal *
            ∑ B : Finset (Fin n), (uniformPowersetCard P b hb B).toReal *
              ∑ y : Finset (Fin n) × Option (Fin n) × Bool,
                (bbgnPoolStep P B
                  (match x.2 with | some s => .shrink s | none => .overflow) y).toReal *
                  ((if y.2.2 then (1 : ℝ) else 0) +
                    bbgnTopEvents (Function.update ch c₀ x.1) y.1 rest)
        ≤ ∑ x : BBGNState Δ h n × Option (Fin n),
            (bbgnTreeStep (ch c₀) r' x).toReal *
              (if P.card = 0 then 0
               else (childOverflows ch (r :: rest) : ℝ) +
                 ((b + childOverflows ch (r :: rest) : ℕ) : ℝ) * (harmonic P.card : ℝ)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx0 : bbgnTreeStep (ch c₀) r' x = 0
          · simp [hx0]
          · exact mul_le_mul_of_nonneg_left (hbranch x ((PMF.mem_support_iff _ _).2 hx0))
              ENNReal.toReal_nonneg
      _ = if P.card = 0 then 0
          else (childOverflows ch (r :: rest) : ℝ) +
            ((b + childOverflows ch (r :: rest) : ℕ) : ℝ) * (harmonic P.card : ℝ) := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Specialize `bbgnTopEvents_uniform_le` to `b = 0` (`B = ∅`). -/
private lemma bbgnTopEvents_empty_le {Δ h n : ℕ} (S : Fin n → Fin (h + 1) → Fin Δ)
    (ch : Fin Δ → BBGNState Δ h n) (qs : List (Fin (h + 1) → Fin Δ))
    (hch_val : ∀ c : Fin Δ, (ch c).Valid (fun j k ↦ S j k.succ))
    (hch_coord : ∀ c : Fin Δ, ∀ s ∈ (ch c).exportedPool, S s 0 = c) :
    bbgnTopEvents ch ∅ qs ≤
      if (BBGNState.childUnion ch).card = 0 then 0
      else (1 + (harmonic (BBGNState.childUnion ch).card : ℝ)) * (childOverflows ch qs : ℝ) := by
  have h := bbgnTopEvents_uniform_le S qs ch 0 (Nat.zero_le _) hch_val hch_coord
  have hleft : ∑ B : Finset (Fin n),
      (uniformPowersetCard (BBGNState.childUnion ch) 0 (Nat.zero_le _) B).toReal *
        bbgnTopEvents ch B qs = bbgnTopEvents ch ∅ qs := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp [uniformPowersetCard_apply, Finset.powersetCard_zero]
    · intro B _ hBne; simp [uniformPowersetCard_apply, Finset.powersetCard_zero, hBne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hleft] at h
  refine h.trans (le_of_eq ?_)
  split_ifs
  · rfl
  · simp only [zero_add]; ring

private def consNode {Δ h : ℕ} (c : Fin Δ) (w : HSTNode Δ h) : HSTNode Δ (h + 1) :=
  ⟨⟨w.1.1 + 1, Nat.succ_lt_succ w.1.2⟩, Fin.cons (α := fun _ ↦ Fin Δ) c w.2⟩

private lemma consNode_height {Δ h : ℕ} (c : Fin Δ) (w : HSTNode Δ h) :
    (consNode c w).height = w.height := by
  change (h + 1) - (w.1.1 + 1) = h - w.1.1
  omega

private lemma consNode_child {Δ h : ℕ} (c : Fin Δ) (w : HSTNode Δ h) (hw : w.1.1 < h) (i : Fin Δ) :
    childNode (consNode c w) (Nat.succ_lt_succ hw) i = consNode c (childNode w hw i) := by
  rw [childNode_eq (consNode c w) (Nat.succ_lt_succ hw) i, childNode_eq w hw i]
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
  refine Fin.cases ?_ (fun r ↦ ?_) k
  · change Fin.snoc (α := fun _ ↦ Fin Δ) (Fin.cons c w.2) i (0 : Fin (w.1.1 + 1)).castSucc =
      Fin.cons (α := fun _ ↦ Fin Δ) c (Fin.snoc w.2 i) 0
    rw [Fin.snoc_castSucc]; simp
  · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · simp [consNode, Fin.snoc_last]
    · change Fin.snoc (α := fun _ ↦ Fin Δ) (Fin.cons c w.2) i r'.succ.castSucc =
        Fin.cons (α := fun _ ↦ Fin Δ) c (Fin.snoc w.2 i) r'.castSucc.succ
      rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

private def subServers {Δ h n : ℕ} (A : Finset (Fin n)) (S : Fin n → Fin h → Fin Δ)
    (v : HSTNode Δ h) : ℕ :=
  (A.filter fun j ↦ ∀ k : Fin v.1.1,
    S j ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k).card

private def subReqs {Δ h : ℕ} (qs : List (Fin h → Fin Δ)) (v : HSTNode Δ h) : ℕ :=
  qs.countP fun r ↦ decide (∀ k : Fin v.1.1,
    r ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k)

private def subChildSurplus {Δ h n : ℕ} (A : Finset (Fin n)) (S : Fin n → Fin h → Fin Δ)
    (qs : List (Fin h → Fin Δ)) (v : HSTNode Δ h) : ℕ :=
  if hv : v.1.1 < h then
    ∑ i : Fin Δ, (subReqs qs (childNode v hv i) - subServers A S (childNode v hv i))
  else 0

private lemma subServers_consNode {Δ h n : ℕ} (A : Finset (Fin n))
    (S : Fin n → Fin (h + 1) → Fin Δ) (c : Fin Δ) (w : HSTNode Δ h) :
    subServers A S (consNode c w) =
      subServers (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ) w := by
  unfold subServers
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  dsimp only [consNode]
  constructor
  · rintro ⟨hjA, hall⟩
    refine ⟨⟨hjA, by simpa using hall 0⟩, fun k ↦ ?_⟩
    simpa [Fin.cons_succ] using hall k.succ
  · rintro ⟨⟨hjA, hj0⟩, htail⟩
    refine ⟨hjA, fun k ↦ ?_⟩
    refine Fin.cases ?_ (fun r ↦ ?_) k
    · simpa using hj0
    · simpa [Fin.cons_succ] using htail r

private lemma subReqs_consNode {Δ h : ℕ} (qs : List (Fin (h + 1) → Fin Δ))
    (c : Fin Δ) (w : HSTNode Δ h) :
    subReqs qs (consNode c w) = subReqs (childReqs c qs) w := by
  induction qs with
  | nil => simp [subReqs, childReqs]
  | cons r rest ih =>
    have hiff : (∀ k : Fin (consNode c w).1.1,
        r ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ (consNode c w).1.2)⟩ = (consNode c w).2 k) ↔
        r 0 = c ∧ ∀ k : Fin w.1.1,
          r (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h).succ = w.2 k := by
      dsimp only [consNode]
      constructor
      · intro hall
        exact ⟨by simpa using hall 0, fun k ↦ by simpa [Fin.cons_succ] using hall k.succ⟩
      · rintro ⟨h0, htail⟩ k
        refine Fin.cases (by simpa using h0) (fun k' ↦ by simpa [Fin.cons_succ] using htail k') k
    by_cases hrc : r 0 = c
    · rw [childReqs_cons_eq_of_eq r rest hrc]
      · simp only [subReqs, List.countP_cons] at ih ⊢
        have heq_dec : decide (∀ k : Fin (consNode c w).1.1,
            r ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ (consNode c w).1.2)⟩ =
              (consNode c w).2 k) =
            decide (∀ k : Fin w.1.1,
              r (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h).succ = w.2 k) := by
          simp [hiff, hrc]
        rw [heq_dec, ih]
    · rw [childReqs_cons_ne r rest hrc]
      simp only [subReqs, List.countP_cons] at ih ⊢
      have hfalse : ¬ (∀ k : Fin (consNode c w).1.1,
          r ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ (consNode c w).1.2)⟩ =
            (consNode c w).2 k) := fun h ↦ hrc (hiff.1 h).1
      simp only [hfalse, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih
where
  childReqs_cons_eq_of_eq {Δ h : ℕ} {c : Fin Δ} (r : Fin (h + 1) → Fin Δ)
      (qs : List (Fin (h + 1) → Fin Δ)) (hrc : r 0 = c) :
      childReqs c (r :: qs) = (fun k ↦ r k.succ) :: childReqs c qs := by
    simp [childReqs, hrc]

/-- Full inductive harmonic bound on `bbgnTreeCost h α hα S (BBGNState.init Δ S A) qs`
for `α ≥ 2`. -/
private lemma bbgnTreeCost_init_le {Δ n : ℕ} {α : ℝ} {hα : 1 ≤ α} (hα2 : 2 ≤ α) :
    ∀ (h : ℕ) (S : Fin n → Fin h → Fin Δ) (A : Finset (Fin n)) (qs : List (Fin h → Fin Δ)),
      bbgnTreeCost h α hα S (BBGNState.init Δ S A) qs ≤
        4 * ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
          ∑ v ∈ nodesAtHeight Δ h j,
            if subServers A S v = 0 then 0
            else (1 + (harmonic (subServers A S v) : ℝ)) * (subChildSurplus A S qs v : ℝ) := by
  intro h
  induction h with
  | zero =>
    intro S A qs
    rw [bbgnTreeCost_zero]
    simp
  | succ h ih =>
    intro S A qs
    let ch : Fin Δ → BBGNState Δ h n := fun c ↦
      BBGNState.init Δ (fun j k ↦ S j k.succ) (A.filter fun j ↦ S j 0 = c)
    have hval : BBGNState.Valid (h := h + 1) S (ch, ∅) := by
      have hv := BBGNState.valid_init S A
      rwa [BBGNState.init_succ] at hv
    have h1 := bbgnTreeCost_succ_le (hα := hα) hα2 S qs ch ∅ hval
    have h2 := bbgnTopEvents_empty_le S ch qs hval.1 hval.2.1
    have h3 : ∀ c : Fin Δ,
        bbgnTreeCost h α hα (fun j k ↦ S j k.succ) (ch c) (childReqs c qs) ≤
          4 * ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
            ∑ w ∈ nodesAtHeight Δ h j,
              if subServers (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ) w = 0 then 0
              else (1 + (harmonic (subServers (A.filter fun j ↦ S j 0 = c)
                  (fun j k ↦ S j k.succ) w) : ℝ)) *
                (subChildSurplus (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ)
                  (childReqs c qs) w : ℝ) := fun c ↦
      ih (fun j k ↦ S j k.succ) (A.filter fun j ↦ S j 0 = c) (childReqs c qs)
    have hunion : BBGNState.childUnion ch = A := by
      have hpool := BBGNState.exportedPool_init (Δ := Δ) (h := h + 1) S A
      rw [BBGNState.init_succ, BBGNState.exportedPool_succ, Finset.sdiff_empty] at hpool
      exact hpool
    have hover : childOverflows ch qs = subChildSurplus A S qs (rootNode Δ (h + 1)) := by
      unfold childOverflows subChildSurplus
      have hlt : (rootNode Δ (h + 1)).1.1 < h + 1 := Nat.succ_pos h
      simp only [hlt, ↓reduceDIte]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsnoc0 : Fin.snoc (α := fun _ ↦ Fin Δ) Fin.elim0 c 0 = c := by
        change Fin.snoc (α := fun _ ↦ Fin Δ) Fin.elim0 c (Fin.last 0) = c
        exact Fin.snoc_last _ _
      have hcard_c : (ch c).exportedPool.card =
          subServers A S (childNode (rootNode Δ (h + 1)) hlt c) := by
        rw [BBGNState.exportedPool_init, childNode_eq]
        unfold subServers
        congr 1; ext j
        rw [Finset.mem_filter, Finset.mem_filter]
        dsimp only [rootNode]
        constructor
        · rintro ⟨hjA, hj0⟩
          refine ⟨hjA, fun k ↦ ?_⟩
          have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
          subst hk0; simpa [hsnoc0] using hj0
        · rintro ⟨hjA, hall⟩
          exact ⟨hjA, by simpa [hsnoc0] using hall 0⟩
      have hreq_c : qs.countP (fun r ↦ decide (r 0 = c)) =
          subReqs qs (childNode (rootNode Δ (h + 1)) hlt c) := by
        unfold subReqs
        rw [childNode_eq]
        congr 1; funext r
        dsimp only [rootNode]
        have hiff : (∀ k : Fin 1, r ⟨k.1, lt_of_lt_of_le k.2 (by omega)⟩ =
            Fin.snoc (α := fun _ ↦ Fin Δ) Fin.elim0 c k) ↔ r 0 = c := by
          constructor
          · intro hall; simpa [hsnoc0] using hall 0
          · intro h0 k; have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
            subst hk0; simpa [hsnoc0] using h0
        simp [hsnoc0]
      rw [hcard_c, hreq_c]
    have hroot_srv : subServers A S (rootNode Δ (h + 1)) = A.card := by
      unfold subServers
      have hfilt : (A.filter fun j ↦ ∀ k : Fin (rootNode Δ (h + 1)).1.1,
          S j ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ (rootNode Δ (h + 1)).1.2)⟩ =
            (rootNode Δ (h + 1)).2 k) = A := by
        ext j; rw [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, fun k ↦ Fin.elim0 k⟩⟩
      rw [hfilt]
    have hnodes_top : nodesAtHeight Δ (h + 1) (h + 1) = {rootNode Δ (h + 1)} := by
      ext v
      rw [mem_nodesAtHeight_iff, Finset.mem_singleton]
      constructor
      · intro hv
        have hv0 : v.1.1 = 0 := by
          change h + 1 - v.1.1 = h + 1 at hv
          have := v.1.2
          omega
        rcases v with ⟨⟨k, hk⟩, p⟩
        dsimp only at hv0
        subst hv0
        refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
      · rintro rfl; rfl
    have hicc : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : h + 1 ∉ Finset.Icc 1 h := by simp
    have hcomb : bbgnTreeCost (h + 1) α hα S (BBGNState.init Δ S A) qs ≤
        α⁻¹ * ∑ c : Fin Δ, (4 * ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
            ∑ w ∈ nodesAtHeight Δ h j,
              if subServers (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ) w = 0 then 0
              else (1 + (harmonic (subServers (A.filter fun j ↦ S j 0 = c)
                  (fun j k ↦ S j k.succ) w) : ℝ)) *
                (subChildSurplus (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ)
                  (childReqs c qs) w : ℝ)) +
        4 * (if A.card = 0 then 0
            else (1 + (harmonic A.card : ℝ)) *
              (subChildSurplus A S qs (rootNode Δ (h + 1)) : ℝ)) := by
      have hsum_c := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ h3 c
      have hα_nn : (0 : ℝ) ≤ α⁻¹ := inv_nonneg.2 (by linarith)
      rw [BBGNState.init_succ]
      rw [hunion, hover] at h2
      linarith [mul_le_mul_of_nonneg_left hsum_c hα_nn]
    refine hcomb.trans (le_of_eq ?_)
    rw [hicc, Finset.sum_insert hnotmem, mul_add]
    have htop_eq : 4 * (α ^ (((h + 1 : ℕ) : ℤ) - ((h + 1 : ℕ) : ℤ)) *
        ∑ v ∈ nodesAtHeight Δ (h + 1) (h + 1),
          if subServers A S v = 0 then 0
          else (1 + (harmonic (subServers A S v) : ℝ)) * (subChildSurplus A S qs v : ℝ)) =
        4 * (if A.card = 0 then 0
          else (1 + (harmonic A.card : ℝ)) *
            (subChildSurplus A S qs (rootNode Δ (h + 1)) : ℝ)) := by
      rw [sub_self, zpow_zero, one_mul, hnodes_top, Finset.sum_singleton, hroot_srv]
    rw [htop_eq, add_comm]
    congr 1
    rw [← Finset.mul_sum, mul_left_comm α⁻¹ 4, Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ h := (Finset.mem_Icc.1 hj).2
    rw [← Finset.mul_sum]
    have hα0 : α ≠ 0 := by linarith
    have hexp : α⁻¹ * α ^ ((j : ℤ) - (h : ℤ)) = α ^ ((j : ℤ) - ((h + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hα0]
      congr 1; omega
    rw [← mul_assoc, hexp]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ consNode p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨c, w⟩ hw
      rw [Finset.mem_product] at hw
      rw [mem_nodesAtHeight_iff, consNode_height]
      exact mem_nodesAtHeight_iff.1 hw.2
    · rintro ⟨c₁, w₁⟩ _ ⟨c₂, w₂⟩ _ heq
      have hd : w₁.1.1 = w₂.1.1 := by
        have := congrArg (fun x : HSTNode Δ (h + 1) ↦ x.1.1) heq
        dsimp [consNode] at this; omega
      have h0 : c₁ = c₂ := by
        rcases w₁ with ⟨⟨k₁, hk₁⟩, p₁⟩
        rcases w₂ with ⟨⟨k₂, hk₂⟩, p₂⟩
        dsimp only at hd; subst hd
        have hp := eq_of_heq (Sigma.mk.inj heq).2
        simpa [consNode] using congrFun hp 0
      subst h0
      refine Prod.ext rfl ?_
      rcases w₁ with ⟨⟨k₁, hk₁⟩, p₁⟩
      rcases w₂ with ⟨⟨k₂, hk₂⟩, p₂⟩
      dsimp only at hd; subst hd
      have hp := eq_of_heq (Sigma.mk.inj heq).2
      refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
      simpa [consNode, Fin.cons_succ] using congrFun hp k.succ
    · intro v hv
      have hvh : v.height = j := mem_nodesAtHeight_iff.1 hv
      have hv_pos : 0 < v.1.1 := by
        change h + 1 - v.1.1 = j at hvh; have := v.1.2; omega
      let c : Fin Δ := v.2 ⟨0, hv_pos⟩
      let w : HSTNode Δ h :=
        ⟨⟨v.1.1 - 1, by have := v.1.2; omega⟩,
          fun k ↦ v.2 ⟨k.1 + 1, by have hk := k.2; dsimp only at hk; omega⟩⟩
      refine ⟨(c, w), Finset.mem_product.2 ⟨Finset.mem_univ c, mem_nodesAtHeight_iff.2 ?_⟩, ?_⟩
      · change h - (v.1.1 - 1) = j
        have hv_le : v.1.1 ≤ h + 1 := Nat.le_of_lt_succ v.1.2
        change h + 1 - v.1.1 = j at hvh
        omega
      · refine Sigma.ext (Fin.ext (by dsimp [consNode, w]; omega)) ?_
        have hlen_eq : (consNode c w).1.1 = v.1.1 := by dsimp [consNode, w]; omega
        refine Function.hfunext (congrArg Fin hlen_eq) fun i₁ i₂ ↦ ?_
        have hval_eq : ∀ {m k : ℕ} (hmk : m = k) (a : Fin m) (b : Fin k), HEq a b → a.1 = b.1 := by
          rintro m _ rfl a b hab; rw [eq_of_heq hab]
        refine Fin.cases (fun hi ↦ ?_) (fun r hi ↦ ?_) i₁
        · have hi2 : i₂ = ⟨0, hv_pos⟩ :=
            Fin.ext (by simpa using (hval_eq hlen_eq ⟨0, Nat.zero_lt_succ _⟩ i₂ hi).symm)
          rw [hi2]; exact heq_of_eq (by simp [consNode, c])
        · have hi2 : i₂ = ⟨r.1 + 1, by have := r.2; dsimp [w] at this; omega⟩ :=
            Fin.ext (by simpa using (hval_eq hlen_eq r.succ i₂ hi).symm)
          rw [hi2]; exact heq_of_eq (by simp [consNode, w, Fin.cons_succ])
    · rintro ⟨c, w⟩ _
      rw [subServers_consNode]
      have hsurp : subChildSurplus A S qs (consNode c w) =
          subChildSurplus (A.filter fun j ↦ S j 0 = c) (fun j k ↦ S j k.succ)
            (childReqs c qs) w := by
        unfold subChildSurplus
        by_cases hw : w.1.1 < h
        · have hcw : (consNode c w).1.1 < h + 1 := Nat.succ_lt_succ hw
          simp only [hw, hcw, ↓reduceDIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [consNode_child, subReqs_consNode, subServers_consNode]
        · have hcw : ¬ (consNode c w).1.1 < h + 1 := by
            change ¬ w.1.1 + 1 < h + 1; omega
          simp [hw, hcw]
      rw [hsurp]

end BBGNAnalysis

/-! ### Section 4 Lemmas (`lem:ub-bbgn-worst`, `lem:BBGN-cost-condition`) & Counterexamples -/

section BBGNLemmas

variable {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}

/-- Total positive child request surplus `∑_i (r̂(c_i(v)) - ŝ(c_i(v)))^+` at an internal node `v`
(`0` at leaves). -/
def childSurplus (S R : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) : ℕ :=
  if hv : v.1.1 < h then
    ∑ i : Fin Δ, (requestCount R (childNode v hv i) - serverCount S (childNode v hv i))
  else 0

lemma childSurplus_eq (S R : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) (hv : v.1.1 < h) :
    childSurplus S R v =
      ∑ i : Fin Δ, (requestCount R (childNode v hv i) - serverCount S (childNode v hv i)) := by
  simp [childSurplus, hv]

/-- Number of servers `ŝ(p(u, ℓ))` in the height-`ℓ` ancestor of leaf `u` (`0` if `ℓ > h`). -/
def ancestorServerCount (S : Fin n → HSTLeaf Δ h α hα) (u : HSTLeaf Δ h α hα) (ℓ : ℕ) : ℕ :=
  if hℓ : ℓ ≤ h then serverCount S (u.ancestor ℓ hℓ) else 0

lemma ancestorServerCount_eq (S : Fin n → HSTLeaf Δ h α hα) (u : HSTLeaf Δ h α hα)
    {ℓ : ℕ} (hℓ : ℓ ≤ h) :
    ancestorServerCount S u ℓ = serverCount S (u.ancestor ℓ hℓ) := by
  simp [ancestorServerCount, hℓ]

/-- Sharp harmonic worst-case bound for `bbgnAlg` on any `(S, R)` (`α ≥ 2`). -/
theorem bbgn_worst_bound_harmonic (hα2 : 2 ≤ α) (S R : Fin n → HSTLeaf Δ h α hα) :
    algCost (bbgnAlg n) S R ≤
      4 * ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
        ∑ v ∈ (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v),
          (1 + (harmonic (serverCount S v) : ℝ)) * (childSurplus S R v : ℝ) := by
  rw [algCost_bbgnAlg_eq_bbgnTreeCost]
  refine (bbgnTreeCost_init_le (hα := hα) hα2 h (fun j ↦ (S j).coords) Finset.univ
    (List.ofFn fun i : Fin n ↦ (R i).coords)).trans (le_of_eq ?_)
  have hsrv : ∀ v : HSTNode Δ h,
      subServers Finset.univ (fun j ↦ (S j).coords) v = serverCount S v := by
    intro v
    unfold subServers
    rw [serverCount_eq_card]
    congr 1; ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hreq : ∀ v : HSTNode Δ h,
      subReqs (List.ofFn fun i : Fin n ↦ (R i).coords) v = requestCount R v := by
    intro v
    rw [requestCount_eq_card, subReqs, List.countP_ofFn]
    congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
    rfl
  have hsurp : ∀ v : HSTNode Δ h,
      subChildSurplus Finset.univ (fun j ↦ (S j).coords)
        (List.ofFn fun i : Fin n ↦ (R i).coords) v = childSurplus S R v := by
    intro v
    unfold subChildSurplus childSurplus
    split_ifs with hv
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hreq, hsrv]
    · rfl
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  simp_rw [hsrv, hsurp]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h0 : serverCount S v = 0
  · simp [h0]
  · have hpos : 1 ≤ serverCount S v := by omega
    simp [h0, hpos]

/-- **Repaired Lemma `lem:ub-bbgn-worst`** (`main.tex` lines 646–652): for any `α`-HST with
`α ≥ 2` and all `S, R`,
`algCost (bbgnAlg n) S R ≤ 4 * ∑_{j=1}^h α^{j-h} ∑_{v ∈ V_j^+} log_2(4 ŝ(v)) * childSurplus S R v`,
where `V_j^+ = {v ∈ V_j | 1 ≤ ŝ(v)}`. -/
theorem bbgn_worst_bound (hα2 : 2 ≤ α) (S R : Fin n → HSTLeaf Δ h α hα) :
    algCost (bbgnAlg n) S R ≤
      4 * ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
        ∑ v ∈ (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v),
          Real.logb 2 (4 * (serverCount S v : ℝ)) * (childSurplus S R v : ℝ) := by
  refine (bbgn_worst_bound_harmonic hα2 S R).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (zpow_nonneg (by linarith) _)
  have hpos : 1 ≤ serverCount S v := (Finset.mem_filter.1 hv).2
  exact mul_le_mul_of_nonneg_right (one_add_harmonic_le_logb_four_mul hpos) (Nat.cast_nonneg _)

/-- **Repaired Lemma `lem:BBGN-cost-condition`** (`main.tex` lines 623–631): for any `α`-HST with
`α ≥ 2`, all `S, R`, and EVERY min-cost perfect matching `π` (`IsMinCostMatching S R π`, in
particular `chooseMinCostMatching S R`),
`algCost (bbgnAlg n) S R ≤ 4 * ∑_k ∑_{ℓ=1}^{L_π(k)} α^{ℓ-h} * log_2(4 * max 1 ŝ(p(R k, ℓ)))`. -/
theorem bbgn_cost_condition (hα2 : 2 ≤ α) (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (hπ : IsMinCostMatching S R π) :
    algCost (bbgnAlg n) S R ≤
      4 * ∑ k : Fin n,
        ∑ ℓ ∈ Finset.Icc 1 (HSTLeaf.lcaHeight (R k) (S (π k))),
          α ^ ((ℓ : ℤ) - (h : ℤ)) *
            Real.logb 2 (4 * ((max 1 (ancestorServerCount S (R k) ℓ) : ℕ) : ℝ)) := by
  refine (bbgn_worst_bound hα2 S R).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hstep1 :
      ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
        ∑ v ∈ (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v),
          Real.logb 2 (4 * (serverCount S v : ℝ)) * (childSurplus S R v : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
        ∑ v ∈ nodesAtHeight Δ h j,
          Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ)) * (childSurplus S R v : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by linarith) _)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases h1 : 1 ≤ serverCount S v
    · simp only [h1, ↓reduceIte, max_eq_right h1, le_refl]
    · simp only [h1, ↓reduceIte]
      have hlog_nn : 0 ≤ Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ)) := by
        refine Real.logb_nonneg (by norm_num) ?_
        have hm : (1 : ℝ) ≤ ((max 1 (serverCount S v) : ℕ) : ℝ) := by
          exact_mod_cast le_max_left 1 (serverCount S v)
        linarith
      exact mul_nonneg hlog_nn (Nat.cast_nonneg _)
  refine hstep1.trans (le_of_eq ?_)
  have hinner : ∀ j ∈ Finset.Icc 1 h,
      ∑ v ∈ nodesAtHeight Δ h j,
        Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ)) * (childSurplus S R v : ℝ) =
      ∑ k : Fin n,
        if j ≤ HSTLeaf.lcaHeight (R k) (S (π k)) then
          Real.logb 2 (4 * ((max 1 (ancestorServerCount S (R k) j) : ℕ) : ℝ))
        else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hjh : j ≤ h := (Finset.mem_Icc.1 hj).2
    have hcount : ∀ v ∈ nodesAtHeight Δ h j,
        (childSurplus S R v : ℝ) =
          ∑ k : Fin n,
            if v.inSubtree (R k) ∧ j ≤ HSTLeaf.lcaHeight (R k) (S (π k)) then (1 : ℝ) else 0 := by
      intro v hv
      have hvh : v.height = j := mem_nodesAtHeight_iff.1 hv
      have hv_lt : v.1.1 < h := by change h - v.1.1 = j at hvh; have := v.1.2; omega
      rw [childSurplus_eq S R v hv_lt, ← hst_opt_lcaHeight_ge_count S R π hπ v hv_lt, hvh,
        Finset.sum_boole]
    have hrew : ∑ v ∈ nodesAtHeight Δ h j,
        Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ)) * (childSurplus S R v : ℝ) =
        ∑ v ∈ nodesAtHeight Δ h j, ∑ k : Fin n,
          if v.inSubtree (R k) ∧ j ≤ HSTLeaf.lcaHeight (R k) (S (π k)) then
            Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hcount v hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let w := (R k).ancestor j hjh
    have hw_mem : w ∈ nodesAtHeight Δ h j := mem_nodesAtHeight_iff.2 ((R k).ancestor_height j hjh)
    rw [Finset.sum_eq_single w]
    · have hin : w.inSubtree (R k) := (R k).ancestor_inSubtree j hjh
      simp only [hin, true_and, ancestorServerCount_eq S (R k) hjh]
      rfl
    · intro v hv hvw
      have hnot : ¬ v.inSubtree (R k) := by
        intro hin
        apply hvw
        have hvh : v.height = j := mem_nodesAtHeight_iff.1 hv
        have heq := (HSTNode.inSubtree_iff_eq_ancestor (v := v) (u := R k)).1 hin
        simpa only [w, hvh] using heq.symm
      simp [hnot]
    · intro h0; exact absurd hw_mem h0
  have h1 : ∑ j ∈ Finset.Icc 1 h, α ^ ((j : ℤ) - (h : ℤ)) *
        ∑ v ∈ nodesAtHeight Δ h j,
          Real.logb 2 (4 * ((max 1 (serverCount S v) : ℕ) : ℝ)) * (childSurplus S R v : ℝ) =
      ∑ j ∈ Finset.Icc 1 h, ∑ k : Fin n,
        if j ≤ HSTLeaf.lcaHeight (R k) (S (π k)) then
          α ^ ((j : ℤ) - (h : ℤ)) *
            Real.logb 2 (4 * ((max 1 (ancestorServerCount S (R k) j) : ℕ) : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hinner j hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ℓ
  have hle := HSTLeaf.lcaHeight_le (R k) (S (π k))
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-! ### Case-1 Public Counterexamples to Literal `log ŝ(v)` / `V_j'` Statements -/

private def ceLeaf (a b : Fin 2) : HSTLeaf 2 2 2 (by norm_num) :=
  ⟨fun i ↦ if i.1 = 0 then a else b⟩

private def ceServers : Fin 2 → HSTLeaf 2 2 2 (by norm_num) :=
  fun i ↦ if i.1 = 0 then ceLeaf 0 0 else ceLeaf 1 0

private def ceRequests : Fin 2 → HSTLeaf 2 2 2 (by norm_num) :=
  fun i ↦ if i.1 = 0 then ceLeaf 0 1 else ceLeaf 1 0

private lemma ce_dist_00_01 : dist (ceLeaf 0 0) (ceLeaf 0 1) = 1 := by
  rw [HSTLeaf.dist_eq]
  have hlca : HSTLeaf.lcaDepth (ceLeaf 0 0) (ceLeaf 0 1) = 1 := by
    apply le_antisymm
    · by_contra hgt
      have h2 : (1 : Fin 2).1 < HSTLeaf.lcaDepth (ceLeaf 0 0) (ceLeaf 0 1) := by omega
      have hEq := HSTLeaf.coords_eq_of_lt_lcaDepth (i := (1 : Fin 2)) h2
      simp [ceLeaf] at hEq
    · refine HSTLeaf.le_lcaDepth_of_agree (by norm_num) fun i hi ↦ ?_
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; simp [ceLeaf]
  rw [hlca]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton]
  norm_num

private lemma ce_dist_00_10 : dist (ceLeaf 0 0) (ceLeaf 1 0) = 3 := by
  rw [HSTLeaf.dist_eq]
  have hlca : HSTLeaf.lcaDepth (ceLeaf 0 0) (ceLeaf 1 0) = 0 := by
    by_contra hne
    have hpos : (0 : Fin 2).1 < HSTLeaf.lcaDepth (ceLeaf 0 0) (ceLeaf 1 0) := by omega
    have hEq := HSTLeaf.coords_eq_of_lt_lcaDepth (i := (0 : Fin 2)) hpos
    simp [ceLeaf] at hEq
  rw [hlca]
  have hico : Finset.Ico 0 2 = {0, 1} := by decide
  rw [hico, Finset.sum_pair (by norm_num)]
  norm_num

private lemma ce_dist_10_01 : dist (ceLeaf 1 0) (ceLeaf 0 1) = 3 := by
  rw [HSTLeaf.dist_eq]
  have hlca : HSTLeaf.lcaDepth (ceLeaf 1 0) (ceLeaf 0 1) = 0 := by
    by_contra hne
    have hpos : (0 : Fin 2).1 < HSTLeaf.lcaDepth (ceLeaf 1 0) (ceLeaf 0 1) := by omega
    have hEq := HSTLeaf.coords_eq_of_lt_lcaDepth (i := (0 : Fin 2)) hpos
    simp [ceLeaf] at hEq
  rw [hlca]
  have hico : Finset.Ico 0 2 = {0, 1} := by decide
  rw [hico, Finset.sum_pair (by norm_num)]
  norm_num

private lemma ce_optCost_eq_one : optCost ceServers ceRequests = 1 := by
  have hid : matchingCost ceServers ceRequests 1 = 1 := by
    rw [matchingCost_eq, Fin.sum_univ_two]
    simp [ceServers, ceRequests, ce_dist_00_01]
  apply le_antisymm
  · exact (optCost_le_matchingCost ceServers ceRequests 1).trans (le_of_eq hid)
  · rw [le_optCost_iff]
    intro π
    rw [matchingCost_eq, Fin.sum_univ_two]
    have h0 : π 0 = 0 ∨ π 0 = 1 := by
      have hv := (π 0).2
      rcases Nat.eq_zero_or_pos (π 0).1 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext (by omega)
    have h1 : π 1 = 0 ∨ π 1 = 1 := by
      have hv := (π 1).2
      rcases Nat.eq_zero_or_pos (π 1).1 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext (by omega)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · simp [h0, h1, ceServers, ceRequests, ce_dist_00_01]
    · simp [h0, h1, ceServers, ceRequests, ce_dist_10_01, ce_dist_00_10]; norm_num
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma ce_id_isMinCost : IsMinCostMatching ceServers ceRequests 1 := by
  rw [isMinCostMatching_iff, ce_optCost_eq_one, matchingCost_eq, Fin.sum_univ_two]
  simp [ceServers, ceRequests, ce_dist_00_01]

/-- **Case-1 Counterexample to literal Lemma `lem:BBGN-cost-condition`** (`main.tex` lines 623–631):
on the 2-ary 2-HST of height `2` with `n = 2`, `S = ((0,0), (1,0))`, `R = ((0,1), (1,0))`,
the unique min-cost matching `π = 1` satisfies `L(0) = 1` with `ŝ(p(R 0, 1)) = 1` (`log 1 = 0`)
and `L(1) = 0`, so the literal RHS is `0` for every constant `C : ℝ`, whereas EVERY online
algorithm `A` has `algCost A S R ≥ optCost S R = 1 > 0`. -/
theorem bbgn_cost_condition_literal_false_at_one_server :
    ∃ (S R : Fin 2 → HSTLeaf 2 2 2 (by norm_num)) (π : Equiv.Perm (Fin 2)),
      IsMinCostMatching S R π ∧
      optCost S R = 1 ∧
      ∀ (C : ℝ) (A : OnlineMatchingAlg (HSTLeaf 2 2 2 (by norm_num)) 2),
        ¬ (algCost A S R ≤
          C * ∑ k : Fin 2,
            ∑ ℓ ∈ Finset.Icc 1 (HSTLeaf.lcaHeight (R k) (S (π k))),
              (2 : ℝ) ^ ((ℓ : ℤ) - (2 : ℤ)) *
                Real.logb 2 (ancestorServerCount S (R k) ℓ : ℝ)) := by
  refine ⟨ceServers, ceRequests, 1, ce_id_isMinCost, ce_optCost_eq_one, fun C A hle ↦ ?_⟩
  have hcost_ge : 1 ≤ algCost A ceServers ceRequests :=
    ce_optCost_eq_one ▸ optCost_le_algCost A ceServers ceRequests
  have hlca0 : HSTLeaf.lcaHeight (ceRequests 0) (ceServers 0) = 1 := by
    rw [HSTLeaf.lcaHeight_eq]
    have hd : HSTLeaf.lcaDepth (ceRequests 0) (ceServers 0) = 1 := by
      rw [HSTLeaf.lcaDepth_comm]
      apply le_antisymm
      · by_contra hgt
        have h2 : (1 : Fin 2).1 < HSTLeaf.lcaDepth (ceServers 0) (ceRequests 0) := by omega
        have hEq := HSTLeaf.coords_eq_of_lt_lcaDepth (i := (1 : Fin 2)) h2
        simp [ceServers, ceRequests, ceLeaf] at hEq
      · refine HSTLeaf.le_lcaDepth_of_agree (by norm_num) fun i hi ↦ ?_
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0; simp [ceServers, ceRequests, ceLeaf]
    omega
  have hlca1 : HSTLeaf.lcaHeight (ceRequests 1) (ceServers 1) = 0 := by
    rw [HSTLeaf.lcaHeight_eq]
    have heq : ceRequests 1 = ceServers 1 := rfl
    rw [heq, HSTLeaf.lcaDepth_self]
  have hsrv0 : ancestorServerCount ceServers (ceRequests 0) 1 = 1 := by
    rw [ancestorServerCount_eq _ _ (by norm_num), serverCount_eq_card]
    let anc : HSTNode 2 2 := ⟨⟨1, by norm_num⟩, fun _ ↦ (0 : Fin 2)⟩
    have hanc : (ceRequests 0).ancestor 1 (by norm_num) = anc := by
      rw [HSTLeaf.ancestor_eq]
      refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
      have hklt : k.1 < 1 := k.2
      have hk0 : k = ⟨0, by norm_num⟩ := Fin.ext (Nat.lt_one_iff.1 hklt)
      subst hk0; simp [anc, ceRequests, ceLeaf]
    rw [hanc]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ anc.inSubtree (ceServers i)) = {0} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      fin_cases i
      · simp only [Fin.zero_eta, iff_true]
        intro k
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0; simp [anc, ceServers, ceLeaf]
      · simp only [Fin.mk_one, one_ne_zero, iff_false]
        intro hall
        have h0 := hall 0
        simp [anc, ceServers, ceLeaf] at h0
    rw [hfilt, Finset.card_singleton]
  have hrhs0 : ∑ k : Fin 2,
      ∑ ℓ ∈ Finset.Icc 1
          (HSTLeaf.lcaHeight (ceRequests k) (ceServers ((1 : Equiv.Perm (Fin 2)) k))),
        (2 : ℝ) ^ ((ℓ : ℤ) - (2 : ℤ)) *
          Real.logb 2 (ancestorServerCount ceServers (ceRequests k) ℓ : ℝ) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Equiv.Perm.one_apply, hlca0, hlca1, Finset.Icc_self, Finset.sum_singleton, hsrv0,
      Nat.cast_one, Real.logb_one, mul_zero, zero_add]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty]
  rw [hrhs0, mul_zero] at hle
  linarith

/-- **Case-1 Counterexample to literal Lemma `lem:ub-bbgn-worst`** (`main.tex` lines 646–652):
on the same `n = 2` instance (`Δ = 2, h = 2, α = 2`), `V_1' = {v ∈ V_1 | ŝ(v) ≥ 2} = ∅` and the
unique node in `V_2'` (the root, with `ŝ(root) = 2`) has `childSurplus = 0`, so the literal RHS
over `V_j'` is `0` for every constant `C : ℝ`, while `algCost A S R ≥ optCost S R = 1 > 0`. -/
theorem bbgn_worst_literal_false_on_Vj_prime :
    ∃ (S R : Fin 2 → HSTLeaf 2 2 2 (by norm_num)),
      optCost S R = 1 ∧
      ((nodesAtHeight 2 2 2).filter (fun v ↦ 2 ≤ serverCount S v)).Nonempty ∧
      ∀ (C : ℝ) (A : OnlineMatchingAlg (HSTLeaf 2 2 2 (by norm_num)) 2),
        ¬ (algCost A S R ≤
          C * ∑ j ∈ Finset.Icc (1 : ℕ) 2, (2 : ℝ) ^ ((j : ℤ) - (2 : ℤ)) *
            ∑ v ∈ (nodesAtHeight 2 2 j).filter (fun v ↦ 2 ≤ serverCount S v),
              Real.logb 2 (serverCount S v : ℝ) * (childSurplus S R v : ℝ)) := by
  have hroot_srv : serverCount ceServers (rootNode 2 2) = 2 := by
    rw [serverCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (rootNode 2 2).inSubtree (ceServers i)) =
        Finset.univ := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ i, fun k ↦ Fin.elim0 k⟩⟩
    rw [hfilt]; rfl
  have hroot_mem : rootNode 2 2 ∈
      (nodesAtHeight 2 2 2).filter (fun v ↦ 2 ≤ serverCount ceServers v) := by
    rw [Finset.mem_filter, mem_nodesAtHeight_iff]
    exact ⟨rfl, by rw [hroot_srv]⟩
  refine ⟨ceServers, ceRequests, ce_optCost_eq_one, ⟨rootNode 2 2, hroot_mem⟩, fun C A hle ↦ ?_⟩
  have hcost_ge : 1 ≤ algCost A ceServers ceRequests :=
    ce_optCost_eq_one ▸ optCost_le_algCost A ceServers ceRequests
  have h1_empty : (nodesAtHeight 2 2 1).filter (fun v ↦ 2 ≤ serverCount ceServers v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv
    have hvh : v.height = 1 := mem_nodesAtHeight_iff.1 hv
    have hv1 : v.1.1 = 1 := by change 2 - v.1.1 = 1 at hvh; have := v.1.2; omega
    have hcard_le : serverCount ceServers v ≤ 1 := by
      rw [serverCount_eq_card]
      have hsub : (Finset.univ.filter fun i : Fin 2 ↦ v.inSubtree (ceServers i)).card < 2 := by
        by_contra hge
        have hcard_ge : (Finset.univ : Finset (Fin 2)).card ≤
            (Finset.univ.filter fun i : Fin 2 ↦ v.inSubtree (ceServers i)).card := by
          change 2 ≤ _; omega
        have hall : (Finset.univ.filter fun i : Fin 2 ↦ v.inSubtree (ceServers i)) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_ge
        have h0 : v.inSubtree (ceServers 0) := by
          have : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ v.inSubtree (ceServers i) := by
            rw [hall]; exact Finset.mem_univ 0
          exact (Finset.mem_filter.1 this).2
        have h1 : v.inSubtree (ceServers 1) := by
          have : (1 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ v.inSubtree (ceServers i) := by
            rw [hall]; exact Finset.mem_univ 1
          exact (Finset.mem_filter.1 this).2
        have heq0 := h0 ⟨0, by omega⟩
        have heq1 := h1 ⟨0, by omega⟩
        have hcontra := heq0.trans heq1.symm
        simp [ceServers, ceLeaf] at hcontra
      omega
    omega
  have hroot_lt : (rootNode 2 2).1.1 < 2 := Nat.zero_lt_two
  have hroot_surp : childSurplus ceServers ceRequests (rootNode 2 2) = 0 := by
    rw [childSurplus_eq _ _ _ hroot_lt, Fin.sum_univ_two]
    have hc : ∀ i : Fin 2,
        requestCount ceRequests (childNode (rootNode 2 2) hroot_lt i) =
          serverCount ceServers (childNode (rootNode 2 2) hroot_lt i) := by
      intro i
      rw [requestCount_eq_card, serverCount_eq_card]
      congr 1; ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, childNode_inSubtree_iff]
      have hroot_in : ∀ u : HSTLeaf 2 2 2 (by norm_num), (rootNode 2 2).inSubtree u :=
        fun _ j ↦ Fin.elim0 j
      simp only [hroot_in, true_and]
      fin_cases k <;> fin_cases i <;> simp [rootNode, ceServers, ceRequests, ceLeaf]
    simp [hc]
  have h2_only : nodesAtHeight 2 2 2 = {rootNode 2 2} := by
    ext v
    rw [mem_nodesAtHeight_iff, Finset.mem_singleton]
    constructor
    · intro hv
      have hv0 : v.1.1 = 0 := by
        change 2 - v.1.1 = 2 at hv
        have := v.1.2
        omega
      rcases v with ⟨⟨k, hk⟩, p⟩
      dsimp only at hv0; subst hv0
      exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
    · rintro rfl; rfl
  have hrhs0 : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (2 : ℝ) ^ ((j : ℤ) - (2 : ℤ)) *
      ∑ v ∈ (nodesAtHeight 2 2 j).filter (fun v ↦ 2 ≤ serverCount ceServers v),
        Real.logb 2 (serverCount ceServers v : ℝ) *
          (childSurplus ceServers ceRequests v : ℝ) = 0 := by
    have hicc : Finset.Icc 1 2 = {1, 2} := by decide
    have hge2 : 2 ≤ serverCount ceServers (rootNode 2 2) := by rw [hroot_srv]
    rw [hicc, Finset.sum_pair (by norm_num), h1_empty, Finset.sum_empty, mul_zero, zero_add,
      h2_only, Finset.filter_singleton]
    simp only [hge2, ↓reduceIte, Finset.sum_singleton, hroot_surp]
    simp
  rw [hrhs0, mul_zero] at hle
  linarith

end BBGNLemmas

end Papers.arxiv_2510_20288
