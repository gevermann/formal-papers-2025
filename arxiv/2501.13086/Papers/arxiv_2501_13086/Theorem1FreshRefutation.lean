module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.Theorem1FreshSeries
public import Papers.arxiv_2501_13086.Theorem1FreshTrie
public import Papers.arxiv_2501_13086.Theorem1K2Finite

import Mathlib.Tactic.FinCases

/-!
# Fresh-Timestamp ($\lambda_e = \infty$) Refutation of Theorem 1 on Connected Undirected Graphs

This module resolves Theorem 1 (`\label{thm:general}`, equation (3)) of Maranzatto, Srivastava, and
Ulukus, *"Information Degradation and Misinformation in Gossip Networks"* (`arXiv:2501.13086v1`),
in the fresh-timestamp ($\lambda_e = \infty$) regime for connected undirected gossip networks under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact $m = 6$ reversed boundary-cut coefficient on `triLeafGraph` (target vertex `1`)**:
   - `revCutDiscreteCoeff_triLeaf_six`: exact reversed boundary-cut hop-count distribution after
     $6$ uniformized jumps.
   - `forwardDiscreteQualityCoeff_sub_revCutDiscreteCoeff_triLeaf_six`: exact discrepancy
     $(M_0(3)_s - M_0(2)_s) / 2700000$, arising from the asymmetric degree rates on `triLeafGraph`.
2. **Case-2 refutation of Theorem 1 in the fresh-timestamp limit**:
   - `standingHypotheses_nonvacuous_triLeaf_fresh`, `thm_general_false_fresh`,
     `thm_general_false_fresh_misinfoChain`, `not_thm_general_fresh_triLeaf`, and
     `not_thm_general_fresh`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 4. Exact $m = 6$ Reversed Boundary-Cut Coefficient on `triLeafGraph` -/

section TriLeafRevCut

private abbrev TL : SimpleGraph (Fin 4) := triLeafGraph

private structure HopVec where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  deriving DecidableEq

private def HopVec.zero : HopVec := ⟨0, 0, 0, 0⟩

private def HopVec.add (a b : HopVec) : HopVec :=
  ⟨a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

private def HopVec.smul (c : ℕ) (a : HopVec) : HopVec :=
  ⟨c * a.c1, c * a.c2, c * a.c3, c * a.c4⟩

private def HopVec.unit (h w : ℕ) : HopVec :=
  match h with
  | 1 => ⟨w, 0, 0, 0⟩
  | 2 => ⟨0, w, 0, 0⟩
  | 3 => ⟨0, 0, w, 0⟩
  | 4 => ⟨0, 0, 0, w⟩
  | _ => HopVec.zero

private def HopVec.eval (q : ℕ → ℝ) (v : HopVec) : ℝ :=
  (v.c1 : ℝ) * q 1 + (v.c2 : ℝ) * q 2 + (v.c3 : ℝ) * q 3 + (v.c4 : ℝ) * q 4

private lemma HopVec.eval_zero (q : ℕ → ℝ) : HopVec.zero.eval q = 0 := by
  simp [HopVec.eval, HopVec.zero]

private lemma HopVec.eval_add (q : ℕ → ℝ) (a b : HopVec) :
    (a.add b).eval q = a.eval q + b.eval q := by
  simp [HopVec.eval, HopVec.add, Nat.cast_add]; ring

private lemma HopVec.eval_smul (q : ℕ → ℝ) (c : ℕ) (a : HopVec) :
    (a.smul c).eval q = (c : ℝ) * a.eval q := by
  simp [HopVec.eval, HopVec.smul, Nat.cast_mul]; ring

private lemma HopVec.eval_unit (q : ℕ → ℝ) {h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 4) (w : ℕ) :
    (HopVec.unit h w).eval q = (w : ℝ) * q h := by
  rcases h with _ | n
  · omega
  · rcases n with _ | n
    · simp [HopVec.unit, HopVec.eval]
    · rcases n with _ | n
      · simp [HopVec.unit, HopVec.eval]
      · rcases n with _ | n
        · simp [HopVec.unit, HopVec.eval]
        · rcases n with _ | n
          · simp [HopVec.unit, HopVec.eval]
          · omega

private def revCutVec (b0 b1 b2 b3 : Bool) (h0 h1 h2 h3 : ℕ) : ℕ → HopVec
  | 0 => HopVec.zero
  | m + 1 =>
    let p60 := 60 ^ m
    let stayStep (cond : Bool) (w : ℕ) (term : HopVec) : ℕ × HopVec :=
      if cond then (0, term) else (w, HopVec.zero)
    let (s0, t0) := stayStep b0 3 (HopVec.unit (h0 + 1) (3 * p60))
    let (s1, t1) := stayStep b1 3 (HopVec.unit (h1 + 1) (3 * p60))
    let (s2, t2) := stayStep b2 3 (HopVec.unit (h2 + 1) (3 * p60))
    let (s3, t3) := stayStep b3 3 (HopVec.unit (h3 + 1) (3 * p60))
    let (s4, t4) := stayStep (b1 && !b0) 4
      (HopVec.smul 4 (revCutVec true b1 b2 b3 (h1 + 1) h1 h2 h3 m))
    let (s5, t5) := stayStep (b2 && !b0) 4
      (HopVec.smul 4 (revCutVec true b1 b2 b3 (h2 + 1) h1 h2 h3 m))
    let (s6, t6) := stayStep (b3 && !b0) 4
      (HopVec.smul 4 (revCutVec true b1 b2 b3 (h3 + 1) h1 h2 h3 m))
    let (s7, t7) := stayStep (b0 && !b1) 6
      (HopVec.smul 6 (revCutVec b0 true b2 b3 h0 (h0 + 1) h2 h3 m))
    let (s8, t8) := stayStep (b2 && !b1) 6
      (HopVec.smul 6 (revCutVec b0 true b2 b3 h0 (h2 + 1) h2 h3 m))
    let (s9, t9) := stayStep (b0 && !b2) 6
      (HopVec.smul 6 (revCutVec b0 b1 true b3 h0 h1 (h0 + 1) h3 m))
    let (s10, t10) := stayStep (b1 && !b2) 6
      (HopVec.smul 6 (revCutVec b0 b1 true b3 h0 h1 (h1 + 1) h3 m))
    let (s11, t11) := stayStep (b0 && !b3) 12
      (HopVec.smul 12 (revCutVec b0 b1 b2 true h0 h1 h2 (h0 + 1) m))
    let stayW := s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11
    let stayT := if stayW = 0 then HopVec.zero
      else HopVec.smul stayW (revCutVec b0 b1 b2 b3 h0 h1 h2 h3 m)
    stayT.add (t0.add (t1.add (t2.add (t3.add (t4.add (t5.add (t6.add (t7.add (t8.add
      (t9.add (t10.add t11)))))))))))

private noncomputable def revCutEdgeTerm {k : ℕ} [NeZero k] (M : QualityChain k)
    (S : Finset (Fin 4)) (h0 : Fin 4 → ℕ) (s : Fin k) (m w : ℕ) (e : AuxEdge TL) : ℝ :=
  (w : ℝ) *
    if e ∈ cutOutEdges TL S then
      match e.val.2 with
      | none => (60 : ℝ) ^ m * M.qualityDist 0 (h0 (auxEdgeSrcVertex e) + 1) s
      | some v => (60 : ℝ) ^ m * revCutDiscreteCoeff TL 1 M (insert v S)
          (Function.update h0 v (h0 (auxEdgeSrcVertex e) + 1)) s m
    else (60 : ℝ) ^ m * revCutDiscreteCoeff TL 1 M S h0 s m

private lemma revCutDiscreteCoeff_succ_sum12 {k : ℕ} [NeZero k]
    (M : QualityChain k) (S : Finset (Fin 4)) (h0 : Fin 4 → ℕ) (s : Fin k) (m : ℕ) :
    (60 : ℝ) ^ (m + 1) * revCutDiscreteCoeff TL 1 M S h0 s (m + 1) =
      ∑ idx : Fin 12, revCutEdgeTerm M S h0 s m (tlWeight idx) (fwdToAux TL (tlEdge idx)) := by
  rw [revCutDiscreteCoeff_succ]
  have hsub : (fwdTotalRate TL 1 - cutTotalRate TL 1 S) / fwdTotalRate TL 1 =
      ∑ e₀ ∈ (Finset.univ : Finset (AuxEdge TL)) \ cutOutEdges TL S,
        auxEdgeRate TL 1 e₀ / fwdTotalRate TL 1 := by
    rw [← Finset.sum_div, cutTotalRate_def]
    have hR : fwdTotalRate TL 1 = ∑ e₀ : AuxEdge TL, auxEdgeRate TL 1 e₀ := by
      rw [fwdTotalRate_def]
      exact Fintype.sum_equiv (fwdToAux TL) _ _ (fun e ↦ fwdEdgeRate_eq_auxEdgeRate TL 1 e)
    rw [hR, ← Finset.sum_sdiff (Finset.subset_univ (cutOutEdges TL S))
      (f := fun e₀ : AuxEdge TL ↦ auxEdgeRate TL 1 e₀)]
    congr 1; ring
  rw [hsub]
  have hcomb (f : AuxEdge TL → ℝ) :
      ((∑ e₀ ∈ (Finset.univ : Finset (AuxEdge TL)) \ cutOutEdges TL S,
          auxEdgeRate TL 1 e₀ / fwdTotalRate TL 1) * revCutDiscreteCoeff TL 1 M S h0 s m) +
        (∑ e₀ ∈ cutOutEdges TL S, auxEdgeRate TL 1 e₀ / fwdTotalRate TL 1 * f e₀) =
      ∑ e₀ : AuxEdge TL, auxEdgeRate TL 1 e₀ / fwdTotalRate TL 1 *
        if e₀ ∈ cutOutEdges TL S then f e₀ else revCutDiscreteCoeff TL 1 M S h0 s m := by
    rw [Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ (cutOutEdges TL S))
      (f := fun e₀ : AuxEdge TL ↦ auxEdgeRate TL 1 e₀ / fwdTotalRate TL 1 *
        if e₀ ∈ cutOutEdges TL S then f e₀ else revCutDiscreteCoeff TL 1 M S h0 s m)]
    congr 1
    · refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      rw [ite_eq_right (Finset.mem_sdiff.mp he₀).2]
    · refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      rw [ite_eq_left he₀]
  rw [hcomb _, ← (tlEdgeEquiv.trans (fwdToAux TL)).sum_comp]
  simp_rw [Equiv.trans_apply, tlEdgeEquiv_apply]
  rw [pow_succ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hrate :
      (60 : ℝ) * (auxEdgeRate TL 1 (fwdToAux TL (tlEdge idx)) / fwdTotalRate TL 1) =
        (tlWeight idx : ℝ) := by
    rw [← fwdEdgeRate_eq_auxEdgeRate]
    rw [tlEdgeRate_div_total]
    ring
  dsimp only [revCutEdgeTerm]
  rw [mul_assoc (60 : ℝ) ((60 : ℝ) ^ m), mul_left_comm ((60 : ℝ) ^ m), ← mul_assoc, hrate]
  split_ifs
  · cases (fwdToAux TL (tlEdge idx)).val.2 <;> simp
  · ring

private def boolAt (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

private def boolSet (b0 b1 b2 b3 : Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun v : Fin 4 ↦ boolAt b0 b1 b2 b3 v = true

private def hFun (h0 h1 h2 h3 : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma hFun_0 (h0 h1 h2 h3 : ℕ) : hFun h0 h1 h2 h3 0 = h0 := rfl
private lemma hFun_1 (h0 h1 h2 h3 : ℕ) : hFun h0 h1 h2 h3 1 = h1 := rfl
private lemma hFun_2 (h0 h1 h2 h3 : ℕ) : hFun h0 h1 h2 h3 2 = h2 := rfl
private lemma hFun_3 (h0 h1 h2 h3 : ℕ) : hFun h0 h1 h2 h3 3 = h3 := rfl

private lemma mem_boolSet_iff (b0 b1 b2 b3 : Bool) (v : Fin 4) :
    v ∈ boolSet b0 b1 b2 b3 ↔ boolAt b0 b1 b2 b3 v = true := by
  rw [boolSet, Finset.mem_filter]; simp

private lemma mem_boolSet_0 (b0 b1 b2 b3 : Bool) :
    (0 : Fin 4) ∈ boolSet b0 b1 b2 b3 ↔ b0 = true := by simp [mem_boolSet_iff, boolAt]
private lemma mem_boolSet_1 (b0 b1 b2 b3 : Bool) :
    (1 : Fin 4) ∈ boolSet b0 b1 b2 b3 ↔ b1 = true := by simp [mem_boolSet_iff, boolAt]
private lemma mem_boolSet_2 (b0 b1 b2 b3 : Bool) :
    (2 : Fin 4) ∈ boolSet b0 b1 b2 b3 ↔ b2 = true := by simp [mem_boolSet_iff, boolAt]
private lemma mem_boolSet_3 (b0 b1 b2 b3 : Bool) :
    (3 : Fin 4) ∈ boolSet b0 b1 b2 b3 ↔ b3 = true := by simp [mem_boolSet_iff, boolAt]

private lemma insert_boolSet_0 (b0 b1 b2 b3 : Bool) :
    insert (0 : Fin 4) (boolSet b0 b1 b2 b3) = boolSet true b1 b2 b3 := by
  ext v; fin_cases v <;> simp [mem_boolSet_iff, boolAt]
private lemma insert_boolSet_1 (b0 b1 b2 b3 : Bool) :
    insert (1 : Fin 4) (boolSet b0 b1 b2 b3) = boolSet b0 true b2 b3 := by
  ext v; fin_cases v <;> simp [mem_boolSet_iff, boolAt]
private lemma insert_boolSet_2 (b0 b1 b2 b3 : Bool) :
    insert (2 : Fin 4) (boolSet b0 b1 b2 b3) = boolSet b0 b1 true b3 := by
  ext v; fin_cases v <;> simp [mem_boolSet_iff, boolAt]
private lemma insert_boolSet_3 (b0 b1 b2 b3 : Bool) :
    insert (3 : Fin 4) (boolSet b0 b1 b2 b3) = boolSet b0 b1 b2 true := by
  ext v; fin_cases v <;> simp [mem_boolSet_iff, boolAt]

private lemma update_hFun_0 (h0 h1 h2 h3 val : ℕ) :
    Function.update (hFun h0 h1 h2 h3) 0 val = hFun val h1 h2 h3 := by
  funext v; fin_cases v <;> simp [hFun]
private lemma update_hFun_1 (h0 h1 h2 h3 val : ℕ) :
    Function.update (hFun h0 h1 h2 h3) 1 val = hFun h0 val h2 h3 := by
  funext v; fin_cases v <;> simp [hFun]
private lemma update_hFun_2 (h0 h1 h2 h3 val : ℕ) :
    Function.update (hFun h0 h1 h2 h3) 2 val = hFun h0 h1 val h3 := by
  funext v; fin_cases v <;> simp [hFun]
private lemma update_hFun_3 (h0 h1 h2 h3 val : ℕ) :
    Function.update (hFun h0 h1 h2 h3) 3 val = hFun h0 h1 h2 val := by
  funext v; fin_cases v <;> simp [hFun]

private lemma mem_cutOutEdges_toSource_iff (S : Finset (Fin 4)) (u : Fin 4) :
    AuxEdge.toSource TL u ∈ cutOutEdges TL S ↔ u ∈ S := by
  rw [mem_cutOutEdges_iff]
  simp

private lemma mem_cutOutEdges_internal_iff (S : Finset (Fin 4)) {u v : Fin 4} (h : TL.Adj u v) :
    AuxEdge.internal h ∈ cutOutEdges TL S ↔ u ∈ S ∧ v ∉ S := by
  rw [mem_cutOutEdges_iff]
  constructor
  · rintro ⟨⟨x, hxS, hx⟩, hv⟩
    have hux : x = u := Option.some.inj (by simpa [AuxEdge.internal_val] using hx.symm)
    exact ⟨hux ▸ hxS, fun hvS ↦ hv v hvS (by simp [AuxEdge.internal_val])⟩
  · rintro ⟨hu, hv⟩
    refine ⟨⟨u, hu, rfl⟩, fun z hz hval ↦ ?_⟩
    have hzv : z = v := Option.some.inj (by simpa [AuxEdge.internal_val] using hval.symm)
    exact hv (hzv ▸ hz)

private lemma hBounded_card_le (b0 b1 b2 b3 : Bool) (h0 h1 h2 h3 : ℕ)
    (hb : ∀ v ∈ boolSet b0 b1 b2 b3, hFun h0 h1 h2 h3 v + 1 ≤ (boolSet b0 b1 b2 b3).card) :
    (b0 = true → h0 + 1 ≤ 4) ∧ (b1 = true → h1 + 1 ≤ 4) ∧
      (b2 = true → h2 + 1 ≤ 4) ∧ (b3 = true → h3 + 1 ≤ 4) := by
  have hcard : (boolSet b0 b1 b2 b3).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (by decide)
  refine ⟨fun h ↦ (hb 0 ((mem_boolSet_0 ..).mpr h)).trans hcard,
    fun h ↦ (hb 1 ((mem_boolSet_1 ..).mpr h)).trans hcard,
    fun h ↦ (hb 2 ((mem_boolSet_2 ..).mpr h)).trans hcard,
    fun h ↦ (hb 3 ((mem_boolSet_3 ..).mpr h)).trans hcard⟩

private lemma hBounded_insert {S : Finset (Fin 4)} {h : Fin 4 → ℕ}
    (hb : ∀ x ∈ S, h x + 1 ≤ S.card) {u v : Fin 4} (hu : u ∈ S) (hv : v ∉ S) :
    ∀ x ∈ insert v S, Function.update h v (h u + 1) x + 1 ≤ (insert v S).card := by
  intro x hx
  rw [Finset.card_insert_of_notMem hv]
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · rw [Function.update_self]; exact Nat.add_le_add_right (hb u hu) 1
  · have hxv : x ≠ v := fun heq ↦ hv (heq ▸ hxS)
    rw [Function.update_of_ne hxv]; exact (hb x hxS).trans (Nat.le_succ _)

private lemma revCut_sourceEdge_eq {k : ℕ} [NeZero k] (M : QualityChain k)
    (S : Finset (Fin 4)) (h0 : Fin 4 → ℕ) (s : Fin k) (m w : ℕ)
    (v : Fin 4) {bv : Bool} (hbv : v ∈ S ↔ bv = true)
    (hbdv : bv = true → h0 v + 1 ≤ 4) :
    ((if bv then (0, HopVec.unit (h0 v + 1) (w * 60 ^ m)) else (w, HopVec.zero)).1 : ℝ) *
        ((60 : ℝ) ^ m * revCutDiscreteCoeff TL 1 M S h0 s m) +
      (if bv then (0, HopVec.unit (h0 v + 1) (w * 60 ^ m)) else (w, HopVec.zero)).2.eval
        (fun h ↦ M.qualityDist 0 h s) =
      revCutEdgeTerm M S h0 s m w (AuxEdge.toSource TL v) := by
  dsimp only [revCutEdgeTerm]
  cases hbv_eq : bv
  · have hnot : AuxEdge.toSource TL v ∉ cutOutEdges TL S := by
      rw [mem_cutOutEdges_toSource_iff, hbv, hbv_eq]; decide
    rw [ite_eq_right hnot]
    simp [HopVec.eval_zero]
  · have hmem : AuxEdge.toSource TL v ∈ cutOutEdges TL S :=
      (mem_cutOutEdges_toSource_iff S v).mpr (hbv.mpr hbv_eq)
    rw [ite_eq_left hmem]
    simp only [↓reduceIte, AuxEdge.toSource_val, auxEdgeSrcVertex_toSource,
      Nat.cast_zero, zero_mul, zero_add]
    rw [HopVec.eval_unit _ (by omega) (hbdv hbv_eq)]
    push_cast; ring

private lemma revCut_internalEdge_eq {k : ℕ} [NeZero k] (M : QualityChain k)
    (S : Finset (Fin 4)) (h0 : Fin 4 → ℕ) (s : Fin k) (m w : ℕ)
    {v u : Fin 4} (hadj : TL.Adj v u) {bv bu : Bool}
    (hbv : v ∈ S ↔ bv = true) (hbu : u ∈ S ↔ bu = true)
    {S' : Finset (Fin 4)} (hS' : insert u S = S')
    {h0' : Fin 4 → ℕ} (hh0' : Function.update h0 u (h0 v + 1) = h0')
    (vec' : HopVec)
    (hvec' : bv = true → bu = false →
      vec'.eval (fun h ↦ M.qualityDist 0 h s) =
        (60 : ℝ) ^ m * revCutDiscreteCoeff TL 1 M S' h0' s m) :
    ((if (bv && !bu) then (0, HopVec.smul w vec') else (w, HopVec.zero)).1 : ℝ) *
        ((60 : ℝ) ^ m * revCutDiscreteCoeff TL 1 M S h0 s m) +
      (if (bv && !bu) then (0, HopVec.smul w vec') else (w, HopVec.zero)).2.eval
        (fun h ↦ M.qualityDist 0 h s) =
      revCutEdgeTerm M S h0 s m w (AuxEdge.internal hadj) := by
  dsimp only [revCutEdgeTerm]
  cases hbv_eq : bv <;> cases hbu_eq : bu
  · have hnot : AuxEdge.internal hadj ∉ cutOutEdges TL S := by
      rw [mem_cutOutEdges_internal_iff, hbv, hbv_eq]; simp
    rw [ite_eq_right hnot]; simp [HopVec.eval_zero]
  · have hnot : AuxEdge.internal hadj ∉ cutOutEdges TL S := by
      rw [mem_cutOutEdges_internal_iff, hbv, hbv_eq]; simp
    rw [ite_eq_right hnot]; simp [HopVec.eval_zero]
  · have hmem : AuxEdge.internal hadj ∈ cutOutEdges TL S := by
      rw [mem_cutOutEdges_internal_iff, hbv, hbu, hbv_eq, hbu_eq]; decide
    rw [ite_eq_left hmem]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, AuxEdge.internal_val,
      auxEdgeSrcVertex_internal, Nat.cast_zero, zero_mul, zero_add, hS', hh0', HopVec.eval_smul]
    rw [hvec' hbv_eq hbu_eq]
  · have hnot : AuxEdge.internal hadj ∉ cutOutEdges TL S := by
      rw [mem_cutOutEdges_internal_iff, hbu, hbu_eq]; simp
    rw [ite_eq_right hnot]; simp [HopVec.eval_zero]

private lemma sum_fin12_revCutEdgeTerm {k : ℕ} [NeZero k] (M : QualityChain k)
    (S : Finset (Fin 4)) (h0 : Fin 4 → ℕ) (s : Fin k) (m : ℕ) :
    (∑ idx : Fin 12, revCutEdgeTerm M S h0 s m (tlWeight idx) (fwdToAux TL (tlEdge idx))) =
      revCutEdgeTerm M S h0 s m 3 (AuxEdge.toSource TL 0) +
      revCutEdgeTerm M S h0 s m 3 (AuxEdge.toSource TL 1) +
      revCutEdgeTerm M S h0 s m 3 (AuxEdge.toSource TL 2) +
      revCutEdgeTerm M S h0 s m 3 (AuxEdge.toSource TL 3) +
      revCutEdgeTerm M S h0 s m 4 (AuxEdge.internal (by decide : TL.Adj 1 0)) +
      revCutEdgeTerm M S h0 s m 4 (AuxEdge.internal (by decide : TL.Adj 2 0)) +
      revCutEdgeTerm M S h0 s m 4 (AuxEdge.internal (by decide : TL.Adj 3 0)) +
      revCutEdgeTerm M S h0 s m 6 (AuxEdge.internal (by decide : TL.Adj 0 1)) +
      revCutEdgeTerm M S h0 s m 6 (AuxEdge.internal (by decide : TL.Adj 2 1)) +
      revCutEdgeTerm M S h0 s m 6 (AuxEdge.internal (by decide : TL.Adj 0 2)) +
      revCutEdgeTerm M S h0 s m 6 (AuxEdge.internal (by decide : TL.Adj 1 2)) +
      revCutEdgeTerm M S h0 s m 12 (AuxEdge.internal (by decide : TL.Adj 0 3)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change revCutEdgeTerm M S h0 s m (tlWeight 0) (fwdToAux TL (tlEdge 0)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 1) (fwdToAux TL (tlEdge 1)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 2) (fwdToAux TL (tlEdge 2)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 3) (fwdToAux TL (tlEdge 3)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 4) (fwdToAux TL (tlEdge 4)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 5) (fwdToAux TL (tlEdge 5)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 6) (fwdToAux TL (tlEdge 6)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 7) (fwdToAux TL (tlEdge 7)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 8) (fwdToAux TL (tlEdge 8)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 9) (fwdToAux TL (tlEdge 9)) +
    (revCutEdgeTerm M S h0 s m (tlWeight 10) (fwdToAux TL (tlEdge 10)) +
     revCutEdgeTerm M S h0 s m (tlWeight 11) (fwdToAux TL (tlEdge 11)))))))))))) = _
  rw [tlWeight_0, tlWeight_1, tlWeight_2, tlWeight_3, tlWeight_4, tlWeight_5,
    tlWeight_6, tlWeight_7, tlWeight_8, tlWeight_9, tlWeight_10, tlWeight_11,
    tlEdge_0, tlEdge_1, tlEdge_2, tlEdge_3,
    tlEdge_4 (by decide), tlEdge_5 (by decide), tlEdge_6 (by decide), tlEdge_7 (by decide),
    tlEdge_8 (by decide), tlEdge_9 (by decide), tlEdge_10 (by decide), tlEdge_11 (by decide),
    fwdToAux_fromSource, fwdToAux_fromSource, fwdToAux_fromSource, fwdToAux_fromSource,
    fwdToAux_internal, fwdToAux_internal, fwdToAux_internal, fwdToAux_internal,
    fwdToAux_internal, fwdToAux_internal, fwdToAux_internal, fwdToAux_internal]
  ring

private lemma eval_stayVec (q : ℕ → ℝ) (stayW : ℕ) (v : HopVec) :
    (if stayW = 0 then HopVec.zero else HopVec.smul stayW v).eval q = (stayW : ℝ) * v.eval q := by
  split_ifs with h
  · simp [h, HopVec.eval_zero]
  · rw [HopVec.eval_smul]

private lemma eval_revCutVec {k : ℕ} [NeZero k] (M : QualityChain k) (s : Fin k) (m : ℕ) :
    ∀ (b0 b1 b2 b3 : Bool) (h0 h1 h2 h3 : ℕ),
      (∀ v ∈ boolSet b0 b1 b2 b3, hFun h0 h1 h2 h3 v + 1 ≤ (boolSet b0 b1 b2 b3).card) →
      (revCutVec b0 b1 b2 b3 h0 h1 h2 h3 m).eval (fun h ↦ M.qualityDist 0 h s) =
        (60 : ℝ) ^ m *
          revCutDiscreteCoeff TL 1 M (boolSet b0 b1 b2 b3) (hFun h0 h1 h2 h3) s m := by
  induction m with
  | zero =>
    intro b0 b1 b2 b3 h0 h1 h2 h3 _
    simp [revCutVec, HopVec.eval_zero]
  | succ m ih =>
    intro b0 b1 b2 b3 h0 h1 h2 h3 hbd
    let S := boolSet b0 b1 b2 b3
    let hf := hFun h0 h1 h2 h3
    have h4 := hBounded_card_le b0 b1 b2 b3 h0 h1 h2 h3 hbd
    rw [revCutDiscreteCoeff_succ_sum12, sum_fin12_revCutEdgeTerm]
    dsimp only [revCutVec]
    rw [HopVec.eval_add, HopVec.eval_add, HopVec.eval_add, HopVec.eval_add, HopVec.eval_add,
      HopVec.eval_add, HopVec.eval_add, HopVec.eval_add, HopVec.eval_add, HopVec.eval_add,
      HopVec.eval_add, HopVec.eval_add, eval_stayVec, ih b0 b1 b2 b3 h0 h1 h2 h3 hbd]
    have e0 := revCut_sourceEdge_eq M S hf s m 3 0 (mem_boolSet_0 b0 b1 b2 b3) h4.1
    have e1 := revCut_sourceEdge_eq M S hf s m 3 1 (mem_boolSet_1 b0 b1 b2 b3) h4.2.1
    have e2 := revCut_sourceEdge_eq M S hf s m 3 2 (mem_boolSet_2 b0 b1 b2 b3) h4.2.2.1
    have e3 := revCut_sourceEdge_eq M S hf s m 3 3 (mem_boolSet_3 b0 b1 b2 b3) h4.2.2.2
    have e4 := revCut_internalEdge_eq M S hf s m 4 (by decide : TL.Adj 1 0)
      (mem_boolSet_1 b0 b1 b2 b3) (mem_boolSet_0 b0 b1 b2 b3)
      (insert_boolSet_0 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_0, hFun_1])
      (revCutVec true b1 b2 b3 (h1 + 1) h1 h2 h3 m)
      (fun h1t h0f ↦ ih true b1 b2 b3 (h1 + 1) h1 h2 h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_1 ..).mpr h1t)
          (by rw [mem_boolSet_0]; simp [h0f])
        rw [insert_boolSet_0, update_hFun_0, hFun_1] at hbi
        exact hbi))
    have e5 := revCut_internalEdge_eq M S hf s m 4 (by decide : TL.Adj 2 0)
      (mem_boolSet_2 b0 b1 b2 b3) (mem_boolSet_0 b0 b1 b2 b3)
      (insert_boolSet_0 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_0, hFun_2])
      (revCutVec true b1 b2 b3 (h2 + 1) h1 h2 h3 m)
      (fun h2t h0f ↦ ih true b1 b2 b3 (h2 + 1) h1 h2 h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_2 ..).mpr h2t)
          (by rw [mem_boolSet_0]; simp [h0f])
        rw [insert_boolSet_0, update_hFun_0, hFun_2] at hbi
        exact hbi))
    have e6 := revCut_internalEdge_eq M S hf s m 4 (by decide : TL.Adj 3 0)
      (mem_boolSet_3 b0 b1 b2 b3) (mem_boolSet_0 b0 b1 b2 b3)
      (insert_boolSet_0 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_0, hFun_3])
      (revCutVec true b1 b2 b3 (h3 + 1) h1 h2 h3 m)
      (fun h3t h0f ↦ ih true b1 b2 b3 (h3 + 1) h1 h2 h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_3 ..).mpr h3t)
          (by rw [mem_boolSet_0]; simp [h0f])
        rw [insert_boolSet_0, update_hFun_0, hFun_3] at hbi
        exact hbi))
    have e7 := revCut_internalEdge_eq M S hf s m 6 (by decide : TL.Adj 0 1)
      (mem_boolSet_0 b0 b1 b2 b3) (mem_boolSet_1 b0 b1 b2 b3)
      (insert_boolSet_1 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_1, hFun_0])
      (revCutVec b0 true b2 b3 h0 (h0 + 1) h2 h3 m)
      (fun h0t h1f ↦ ih b0 true b2 b3 h0 (h0 + 1) h2 h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_0 ..).mpr h0t)
          (by rw [mem_boolSet_1]; simp [h1f])
        rw [insert_boolSet_1, update_hFun_1, hFun_0] at hbi
        exact hbi))
    have e8 := revCut_internalEdge_eq M S hf s m 6 (by decide : TL.Adj 2 1)
      (mem_boolSet_2 b0 b1 b2 b3) (mem_boolSet_1 b0 b1 b2 b3)
      (insert_boolSet_1 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_1, hFun_2])
      (revCutVec b0 true b2 b3 h0 (h2 + 1) h2 h3 m)
      (fun h2t h1f ↦ ih b0 true b2 b3 h0 (h2 + 1) h2 h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_2 ..).mpr h2t)
          (by rw [mem_boolSet_1]; simp [h1f])
        rw [insert_boolSet_1, update_hFun_1, hFun_2] at hbi
        exact hbi))
    have e9 := revCut_internalEdge_eq M S hf s m 6 (by decide : TL.Adj 0 2)
      (mem_boolSet_0 b0 b1 b2 b3) (mem_boolSet_2 b0 b1 b2 b3)
      (insert_boolSet_2 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_2, hFun_0])
      (revCutVec b0 b1 true b3 h0 h1 (h0 + 1) h3 m)
      (fun h0t h2f ↦ ih b0 b1 true b3 h0 h1 (h0 + 1) h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_0 ..).mpr h0t)
          (by rw [mem_boolSet_2]; simp [h2f])
        rw [insert_boolSet_2, update_hFun_2, hFun_0] at hbi
        exact hbi))
    have e10 := revCut_internalEdge_eq M S hf s m 6 (by decide : TL.Adj 1 2)
      (mem_boolSet_1 b0 b1 b2 b3) (mem_boolSet_2 b0 b1 b2 b3)
      (insert_boolSet_2 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_2, hFun_1])
      (revCutVec b0 b1 true b3 h0 h1 (h1 + 1) h3 m)
      (fun h1t h2f ↦ ih b0 b1 true b3 h0 h1 (h1 + 1) h3 (by
        have hbi := hBounded_insert hbd ((mem_boolSet_1 ..).mpr h1t)
          (by rw [mem_boolSet_2]; simp [h2f])
        rw [insert_boolSet_2, update_hFun_2, hFun_1] at hbi
        exact hbi))
    have e11 := revCut_internalEdge_eq M S hf s m 12 (by decide : TL.Adj 0 3)
      (mem_boolSet_0 b0 b1 b2 b3) (mem_boolSet_3 b0 b1 b2 b3)
      (insert_boolSet_3 b0 b1 b2 b3) (by dsimp only [hf]; rw [update_hFun_3, hFun_0])
      (revCutVec b0 b1 b2 true h0 h1 h2 (h0 + 1) m)
      (fun h0t h3f ↦ ih b0 b1 b2 true h0 h1 h2 (h0 + 1) (by
        have hbi := hBounded_insert hbd ((mem_boolSet_0 ..).mpr h0t)
          (by rw [mem_boolSet_3]; simp [h3f])
        rw [insert_boolSet_3, update_hFun_3, hFun_0] at hbi
        exact hbi))
    dsimp only [S, hf] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ⊢
    rw [hFun_0] at e0
    rw [hFun_1] at e1
    rw [hFun_2] at e2
    rw [hFun_3] at e3
    have hrearr : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ)
        (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℝ) (v : ℝ),
        ((a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 : ℕ) : ℝ) * v +
          (c0 + (c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + (c9 +
            (c10 + c11))))))))))) =
        ((a0 : ℝ) * v + c0) + ((a1 : ℝ) * v + c1) + ((a2 : ℝ) * v + c2) +
          ((a3 : ℝ) * v + c3) + ((a4 : ℝ) * v + c4) + ((a5 : ℝ) * v + c5) +
          ((a6 : ℝ) * v + c6) + ((a7 : ℝ) * v + c7) + ((a8 : ℝ) * v + c8) +
          ((a9 : ℝ) * v + c9) + ((a10 : ℝ) * v + c10) + ((a11 : ℝ) * v + c11) := by
      intros; simp only [Nat.cast_add]; ring
    rw [hrearr, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

private lemma revCutVec_triLeaf_six :
    revCutVec false true false false 0 0 0 0 6 =
      ⟨12014587611, 4106717130, 760881600, 29959200⟩ := by
  rfl

/-- **Exact $m = 6$ Reversed Boundary-Cut Coefficient on `triLeafGraph` (Vertex `1`)**:
for every `rate > 0`, quality chain `M`, and state `s`,
`revCutDiscreteCoeff triLeafGraph rate M {1} (fun _ ↦ 0) s 6` equals the exact rational linear
combination of $M_0(1)_s, M_0(2)_s, M_0(3)_s, M_0(4)_s$ over $60^6 = 46656000000$. -/
theorem revCutDiscreteCoeff_triLeaf_six {k : ℕ} [NeZero k] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (s : Fin k) :
    revCutDiscreteCoeff triLeafGraph rate M {1} (fun _ ↦ 0) s 6 =
      (12014587611 * M.qualityDist 0 1 s + 4106717130 * M.qualityDist 0 2 s +
        760881600 * M.qualityDist 0 3 s + 29959200 * M.qualityDist 0 4 s) / 46656000000 := by
  rw [revCutDiscreteCoeff_rate_indep triLeafGraph hrate]
  have hS : boolSet false true false false = ({1} : Finset (Fin 4)) := by
    ext v; fin_cases v <;> simp [mem_boolSet_iff, boolAt]
  have hh : hFun 0 0 0 0 = (fun _ : Fin 4 ↦ 0) := by
    funext v; fin_cases v <;> rfl
  have hbd : ∀ v ∈ boolSet false true false false,
      hFun 0 0 0 0 v + 1 ≤ (boolSet false true false false).card := by
    rw [hS, hh]; intro v _; simp
  have hev := eval_revCutVec M s 6 false true false false 0 0 0 0 hbd
  rw [revCutVec_triLeaf_six, hS, hh] at hev
  simp only [HopVec.eval] at hev
  have hden : (60 : ℝ) ^ 6 = 46656000000 := by norm_num
  rw [hden] at hev
  norm_num at hev
  rw [QualityChain.qualityDist_one]
  linarith

/-- **Exact $m = 6$ Discrepancy Between Forward and Reversed Uniformized Coefficients on
`triLeafGraph` (Vertex `1`)**:
$$\mathrm{forwardDiscreteQualityCoeff} - \mathrm{revCutDiscreteCoeff}
  = \frac{M_0(3)_s - M_0(2)_s}{2700000}.$$ -/
theorem forwardDiscreteQualityCoeff_sub_revCutDiscreteCoeff_triLeaf_six {k : ℕ} [NeZero k]
    {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k) (s : Fin k) :
    forwardDiscreteQualityCoeff triLeafGraph rate M 1 (some s) 6 -
      revCutDiscreteCoeff triLeafGraph rate M {1} (fun _ ↦ 0) s 6 =
      (M.qualityDist 0 3 s - M.qualityDist 0 2 s) / 2700000 := by
  rw [forwardDiscreteQualityCoeff_triLeaf_six hrate M s,
    revCutDiscreteCoeff_triLeaf_six hrate M s]
  ring

end TriLeafRevCut

/-! ### 5. Fresh-Timestamp ($\lambda_e = \infty$) Refutation of Theorem 1 -/

section FreshRefutation

/-- Non-vacuity witness for the fresh-timestamp Theorem 1 refutation on `triLeafGraph`,
jointly inhabiting every §II-A/B standing hypothesis together with
$M_0(2)_0 \neq M_0(3)_0$ for `misinfoChain (1 / 2)`. -/
theorem standingHypotheses_nonvacuous_triLeaf_fresh :
    let M := misinfoChain (1 / 2) (by norm_num) (by norm_num)
    Nontrivial (Fin 4) ∧ triLeafGraph.Connected ∧ triLeafGraph.degree 0 ≠ triLeafGraph.degree 3 ∧
      (0 : ℝ) < 1 ∧ NeZero 2 ∧ (0 : ℝ≥0) < 1 ∧
      M.qualityDist 0 2 0 ≠ M.qualityDist 0 3 0 := by
  refine ⟨inferInstance, connected_triLeafGraph, by decide, one_pos, inferInstance, one_pos, ?_⟩
  simp only [misinfoChain_qualityDist_true]
  norm_num

/-- **Fresh-Timestamp ($\lambda_e = \infty$) Case-2 Refutation of Theorem 1
on `triLeafGraph`**: for every positive gossip rate `rate > 0`, quality chain `M`, and state `s`
with $M_0(2)_s \neq M_0(3)_s$, there exists a strictly positive time $t > 0$ at which the genuine
forward fresh-timestamp quality probability at vertex `1` differs from the first-passage
percolation formula `gossipQualityProb`. -/
theorem thm_general_false_fresh {k : ℕ} [NeZero k] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (s : Fin k) (hne : M.qualityDist 0 2 s ≠ M.qualityDist 0 3 s) :
    ∃ t : ℝ≥0, 0 < t ∧
      forwardQualityProb triLeafGraph rate M 1 t (some s) ≠
        gossipQualityProb triLeafGraph rate M 1 (t : ℝ) (some s) := by
  by_contra hall
  push Not at hall
  have hR_pos : 0 < fwdTotalRate triLeafGraph rate := fwdTotalRate_pos triLeafGraph hrate
  have ha_bd : ∀ m : ℕ, |forwardDiscreteQualityCoeff triLeafGraph rate M 1 (some s) m| ≤ 1 := by
    intro m
    rw [forwardDiscreteQualityCoeff_def]
    have : Nonempty (FwdEdge triLeafGraph) := ⟨FwdEdge.fromSource triLeafGraph 0⟩
    refine discreteJumpCoeff_abs_le (fwdEdgeRate triLeafGraph rate)
      (fwdEdgeRate_pos triLeafGraph hrate) _ 1 (fun l ↦ ?_) m
    have hnn : 0 ≤ ((freshQualityStatePMF triLeafGraph M l).map (· 1) (some s)).toReal :=
      ENNReal.toReal_nonneg
    rw [abs_of_nonneg hnn]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  have hb_bd : ∀ m : ℕ, |revCutDiscreteCoeff triLeafGraph rate M {1} (fun _ ↦ 0) s m| ≤ 1 :=
    fun m ↦ revCutDiscreteCoeff_abs_le_one triLeafGraph hrate M {1} (fun _ ↦ 0) s m
  have hseries : ∀ t : ℝ≥0, 0 < t →
      (∑' m : ℕ, Real.exp (-(fwdTotalRate triLeafGraph rate * (t : ℝ))) *
          ((fwdTotalRate triLeafGraph rate * (t : ℝ)) ^ m / (m ! : ℝ)) *
          forwardDiscreteQualityCoeff triLeafGraph rate M 1 (some s) m) =
        ∑' m : ℕ, Real.exp (-(fwdTotalRate triLeafGraph rate * (t : ℝ))) *
          ((fwdTotalRate triLeafGraph rate * (t : ℝ)) ^ m / (m ! : ℝ)) *
          revCutDiscreteCoeff triLeafGraph rate M {1} (fun _ ↦ 0) s m := by
    intro t ht
    rw [← forwardQualityProb_eq_tsum_poisson triLeafGraph hrate M 1 t (some s),
      ← gossipQualityProb_eq_tsum_revCut triLeafGraph hrate M 1 t.coe_nonneg s]
    exact hall t ht
  have heq6 := eq_of_poisson_series_eq hR_pos _ _ ha_bd hb_bd hseries 6
  have hdiff := forwardDiscreteQualityCoeff_sub_revCutDiscreteCoeff_triLeaf_six hrate M s
  rw [heq6, sub_self] at hdiff
  have hsub : M.qualityDist 0 3 s - M.qualityDist 0 2 s = 0 := by linarith
  exact hne (sub_eq_zero.mp hsub).symm

/-- Specialization of `thm_general_false_fresh` to the misinformation chain `misinfoChain p`
for every `p ∈ (0, 1)` and every positive gossip rate `rate > 0`. -/
theorem thm_general_false_fresh_misinfoChain {rate p : ℝ} (hrate : 0 < rate)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t : ℝ≥0, 0 < t ∧
      forwardQualityProb triLeafGraph rate (misinfoChain p hp.1.le hp.2.le) 1 t (some 0) ≠
        gossipQualityProb triLeafGraph rate
          (misinfoChain p hp.1.le hp.2.le) 1 (t : ℝ) (some 0) := by
  refine thm_general_false_fresh hrate _ 0 ?_
  simp only [misinfoChain_qualityDist_true]
  intro heq
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp.1
  have h1 : p ^ 2 * (1 - p) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h3
  · exact hp2.ne' h2
  · linarith [hp.2]

/-- Universally quantified Case-2 refutation of `\label{thm:general}` in the fresh-timestamp
($\lambda_e = \infty$) regime on `triLeafGraph` for any `rate > 0`. -/
theorem not_thm_general_fresh_triLeaf {rate : ℝ} (hrate : 0 < rate) :
    ¬ (∀ (M : QualityChain 2) (i : Fin 4) (t : ℝ≥0) (s : Fin 2),
      forwardQualityProb triLeafGraph rate M i t (some s) =
        gossipQualityProb triLeafGraph rate M i (t : ℝ) (some s)) := by
  intro hall
  obtain ⟨t, _, hne⟩ := thm_general_false_fresh_misinfoChain hrate
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  exact hne (hall _ 1 t 0)

/-- Universally quantified Case-2 refutation of `\label{thm:general}` in the fresh-timestamp
($\lambda_e = \infty$) regime across connected finite undirected gossip networks. -/
theorem not_thm_general_fresh :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
        ∀ {k : ℕ} [NeZero k] (rate : ℝ), 0 < rate →
        ∀ (M : QualityChain k) (i : V) (t : ℝ≥0) (s : Fin k),
          forwardQualityProb G rate M i t (some s) =
            gossipQualityProb G rate M i (t : ℝ) (some s)) := by
  intro hall
  exact not_thm_general_fresh_triLeaf one_pos
    (fun M i t s ↦ hall triLeafGraph connected_triLeafGraph 1 one_pos M i t s)

end FreshRefutation

end Papers.arxiv_2501_13086
