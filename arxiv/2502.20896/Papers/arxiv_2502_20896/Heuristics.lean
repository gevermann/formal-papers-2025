module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps
public import Papers.arxiv_2502_20896.DummyOrdering
public import Papers.arxiv_2502_20896.SideGaps
public import Papers.arxiv_2502_20896.KGapsDP
public import Papers.arxiv_2502_20896.KGapsContraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# OSCM Heuristics, Dummy-Independence, and Non-Vacuity (`main.tex:242-280`)

Formalization of the heuristic algorithms and dummy-independence results referenced in Sections 3
and 4 (`main.tex:242, 249, 280, 352, 355`) of `arXiv:2502.20896`:

## Main definitions

- `medianAlg`: median heuristic for OSCM (Eades–Wormald 1994, refined with slope tie-breaking for
  multigraphs), instrumented in `Cslib.Algorithms.Lean.TimeM`.
- `barycenterAlg`: barycenter heuristic for OSCM, instrumented in `Cslib.Algorithms.Lean.TimeM`.

## Main results

- `medianAlg_isDummyIndependent`: the median heuristic is dummy-independent (`main.tex:249`).
- `medianAlg_hasApproxRatio_three`: the median heuristic is a 3-approximation on all bipartite
  multigraphs (Eades–Wormald 1994, `main.tex:242, 352, 355`).
- `medianSideGaps_three_approx`, `medianKGaps_three_approx`: unconditional 3-approximation
  algorithms for OSCM-SG and OSCM-kG obtained by combining Theorems 1 and 2 with `medianAlg`.
- `barycenterAlg_isDummyIndependent`: the barycenter heuristic is dummy-independent
  (`main.tex:249`).
- `not_isSimpleDummyIndependent_of_exact`, `not_isDummyIndependent_of_exact`: no exact OSCM
  algorithm (`α = 1`) is dummy-independent (`main.tex:280`).
- `thm_oscmsg_nonvacuous`, `thm_oscmkg_nonvacuous`: concrete non-degenerate joint-hypothesis
  witnesses for Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2502_20896

open Cslib.Algorithms.Lean

/-! ### Neighbor-Position Counts and Sorted Neighbor Lists -/

section MedianHeuristic

/-- Sorted nondecreasing list of bottom-layer positions of all edges incident to `v` (with
multiplicity). -/
def neighborPosList {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : List ℕ :=
  (π₁.toList.map (fun u ↦ List.replicate (G.edgeMult u v) (π₁.pos u))).flatten

/-- Number of incident edges of `v` whose bottom-layer endpoint has `π₁.pos u < p`. -/
def ltCount {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (p : ℕ) : ℕ :=
  ∑ u : Fin n₁, if π₁.pos u < p then G.edgeMult u v else 0

/-- Number of incident edges of `v` whose bottom-layer endpoint has `π₁.pos u = p`. -/
def eqCount {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (p : ℕ) : ℕ :=
  ∑ u : Fin n₁, if π₁.pos u = p then G.edgeMult u v else 0

/-- Number of incident edges of `v` whose bottom-layer endpoint has `p < π₁.pos u`. -/
def gtCount {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (p : ℕ) : ℕ :=
  ∑ u : Fin n₁, if p < π₁.pos u then G.edgeMult u v else 0

private theorem ltCount_add_eqCount_add_gtCount {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (v : Fin n₂) (p : ℕ) :
    ltCount G π₁ v p + eqCount G π₁ v p + gtCount G π₁ v p = G.degreeV₂ v := by
  unfold ltCount eqCount gtCount
  rw [TwoLayerGraph.degreeV₂_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases lt_trichotomy (π₁.pos u) p with h | h | h
  · have hne : π₁.pos u ≠ p := ne_of_lt h
    have hng : ¬p < π₁.pos u := not_lt.mpr (le_of_lt h)
    simp [h, hne, hng]
  · simp [h]
  · have hnl : ¬π₁.pos u < p := not_lt.mpr (le_of_lt h)
    have hne : π₁.pos u ≠ p := ne_of_gt h
    simp [h, hnl, hne]

private theorem ltCount_mono {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) {p q : ℕ} (hpq : p < q) :
    ltCount G π₁ v p + eqCount G π₁ v p ≤ ltCount G π₁ v q := by
  unfold ltCount eqCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hlt : π₁.pos u < p
  · have hq : π₁.pos u < q := lt_trans hlt hpq
    have hne : π₁.pos u ≠ p := ne_of_lt hlt
    simp [hlt, hne, hq]
  · by_cases heq : π₁.pos u = p
    · simp [heq, hpq]
    · simp [hlt, heq]

private theorem neighborPosList_length {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) :
    (neighborPosList G π₁ v).length = G.degreeV₂ v := by
  unfold neighborPosList
  rw [TwoLayerGraph.degreeV₂_eq_sum]
  have hfin : π₁.toList.toFinset = Finset.univ := by ext u; simp [π₁.complete u]
  rw [← hfin, List.sum_toFinset _ π₁.nodup, List.length_flatten, List.map_map]
  have heq : (List.length ∘ fun u ↦ List.replicate (G.edgeMult u v) (π₁.pos u)) =
      fun u ↦ G.edgeMult u v := by
    funext u; simp
  rw [heq]

private theorem neighborPosList_pairwise_le {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (v : Fin n₂) :
    (neighborPosList G π₁ v).Pairwise (· ≤ ·) := by
  unfold neighborPosList
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_map]
    have hpair : π₁.toList.Pairwise (fun u₁ u₂ ↦ π₁.pos u₁ ≤ π₁.pos u₂) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [π₁.pos_getElem hi, π₁.pos_getElem hj]
      exact le_of_lt hij
    exact hpair.imp fun {u₁ u₂} hle a ha b hb ↦ by
      rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
      exact hle

private theorem neighborPosList_countP {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (P : ℕ → Bool) :
    (neighborPosList G π₁ v).countP P =
      ∑ u : Fin n₁, if P (π₁.pos u) = true then G.edgeMult u v else 0 := by
  unfold neighborPosList
  have hfin : π₁.toList.toFinset = Finset.univ := by ext u; simp [π₁.complete u]
  rw [← hfin, List.sum_toFinset _ π₁.nodup]
  clear hfin
  induction π₁.toList with
  | nil => simp
  | cons u tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.countP_append, List.sum_cons, ih]
    congr 1
    induction (G.edgeMult u v) with
    | zero => simp
    | succ m ihm =>
      simp only [List.replicate_succ, List.countP_cons, ihm]
      cases P (π₁.pos u) <;> simp

private theorem countP_lt_le_of_pairwise_le (l : List ℕ) (hsort : l.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < l.length) :
    l.countP (fun x ↦ decide (x < l[k]'hk)) ≤ k := by
  let x₀ := l[k]'hk
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hcnt : l.countP (fun x ↦ decide (x < x₀)) =
      (l.take k).countP (fun x ↦ decide (x < x₀)) +
      (l.drop k).countP (fun x ↦ decide (x < x₀)) := by
    conv_lhs => rw [hsplit]
    exact List.countP_append
  change l.countP (fun x ↦ decide (x < x₀)) ≤ k
  rw [hcnt]
  have hdrop0 : (l.drop k).countP (fun x ↦ decide (x < x₀)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    simp only [List.getElem_drop, decide_eq_true_eq, not_lt, x₀]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hkj : k < k + j := by omega
      have hkj_lt : k + j < l.length := by
        simp only [List.length_drop] at hj
        omega
      exact List.pairwise_iff_getElem.mp hsort k (k + j) hk hkj_lt hkj
  rw [hdrop0, add_zero]
  exact (List.countP_le_length).trans (by simp)

private theorem countP_gt_le_of_pairwise_le (l : List ℕ) (hsort : l.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < l.length) :
    l.countP (fun x ↦ decide (l[k]'hk < x)) ≤ l.length - 1 - k := by
  let x₀ := l[k]'hk
  have hsplit : l = l.take (k + 1) ++ l.drop (k + 1) := (List.take_append_drop (k + 1) l).symm
  have hcnt : l.countP (fun x ↦ decide (x₀ < x)) =
      (l.take (k + 1)).countP (fun x ↦ decide (x₀ < x)) +
      (l.drop (k + 1)).countP (fun x ↦ decide (x₀ < x)) := by
    conv_lhs => rw [hsplit]
    exact List.countP_append
  change l.countP (fun x ↦ decide (x₀ < x)) ≤ l.length - 1 - k
  rw [hcnt]
  have htake0 : (l.take (k + 1)).countP (fun x ↦ decide (x₀ < x)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    simp only [List.getElem_take, decide_eq_true_eq, not_lt, x₀]
    simp only [List.length_take] at hj
    have hjk : j ≤ k := by omega
    rcases lt_or_eq_of_le hjk with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hsort j k (by omega) hk hlt
    · exact le_rfl
  rw [htake0, zero_add]
  exact (List.countP_le_length).trans (by simp; omega)

/-- Lower median of the bottom-layer neighbor positions of `v` (`0` if `degreeV₂ v = 0`). -/
def lowerMed {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : ℕ :=
  let l := neighborPosList G π₁ v
  if h : 0 < l.length then l[(l.length - 1) / 2]'(by omega) else 0

/-- Upper median of the bottom-layer neighbor positions of `v` (`0` if `degreeV₂ v = 0`). -/
def upperMed {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : ℕ :=
  let l := neighborPosList G π₁ v
  if h : 0 < l.length then l[l.length / 2]'(by omega) else 0

private theorem lowerMed_le_upperMed {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) :
    lowerMed G π₁ v ≤ upperMed G π₁ v := by
  unfold lowerMed upperMed
  dsimp only
  split_ifs with h
  · have hle : ((neighborPosList G π₁ v).length - 1) / 2 ≤ (neighborPosList G π₁ v).length / 2 := by
      omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact List.pairwise_iff_getElem.mp (neighborPosList_pairwise_le G π₁ v) _ _ _ _ hlt
    · simp [heq]
  · exact le_rfl

private theorem two_mul_ltCount_lowerMed_lt {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (hd : 0 < G.degreeV₂ v) :
    2 * ltCount G π₁ v (lowerMed G π₁ v) < G.degreeV₂ v := by
  have hlen : (neighborPosList G π₁ v).length = G.degreeV₂ v := neighborPosList_length G π₁ v
  have hpos : 0 < (neighborPosList G π₁ v).length := by omega
  have hmed : lowerMed G π₁ v =
      (neighborPosList G π₁ v)[((neighborPosList G π₁ v).length - 1) / 2]'(by omega) := by
    unfold lowerMed
    simp only [hpos, ↓reduceDIte]
  have hcnt : ltCount G π₁ v (lowerMed G π₁ v) =
      (neighborPosList G π₁ v).countP (fun x ↦ decide (x < lowerMed G π₁ v)) := by
    rw [neighborPosList_countP]
    unfold ltCount
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hcnt, hmed]
  have hle := countP_lt_le_of_pairwise_le (neighborPosList G π₁ v)
    (neighborPosList_pairwise_le G π₁ v) (((neighborPosList G π₁ v).length - 1) / 2) (by omega)
  omega

private theorem two_mul_gtCount_lowerMed_le {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (hd : 0 < G.degreeV₂ v) :
    2 * gtCount G π₁ v (lowerMed G π₁ v) ≤ G.degreeV₂ v := by
  have hlen : (neighborPosList G π₁ v).length = G.degreeV₂ v := neighborPosList_length G π₁ v
  have hpos : 0 < (neighborPosList G π₁ v).length := by omega
  have hmed : lowerMed G π₁ v =
      (neighborPosList G π₁ v)[((neighborPosList G π₁ v).length - 1) / 2]'(by omega) := by
    unfold lowerMed
    simp only [hpos, ↓reduceDIte]
  have hcnt : gtCount G π₁ v (lowerMed G π₁ v) =
      (neighborPosList G π₁ v).countP (fun x ↦ decide (lowerMed G π₁ v < x)) := by
    rw [neighborPosList_countP]
    unfold gtCount
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hcnt, hmed]
  have hle := countP_gt_le_of_pairwise_le (neighborPosList G π₁ v)
    (neighborPosList_pairwise_le G π₁ v) (((neighborPosList G π₁ v).length - 1) / 2) (by omega)
  omega

private theorem two_mul_ltCount_upperMed_le {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (hd : 0 < G.degreeV₂ v) :
    2 * ltCount G π₁ v (upperMed G π₁ v) ≤ G.degreeV₂ v := by
  have hlen : (neighborPosList G π₁ v).length = G.degreeV₂ v := neighborPosList_length G π₁ v
  have hpos : 0 < (neighborPosList G π₁ v).length := by omega
  have hmed : upperMed G π₁ v =
      (neighborPosList G π₁ v)[(neighborPosList G π₁ v).length / 2]'(by omega) := by
    unfold upperMed
    simp only [hpos, ↓reduceDIte]
  have hcnt : ltCount G π₁ v (upperMed G π₁ v) =
      (neighborPosList G π₁ v).countP (fun x ↦ decide (x < upperMed G π₁ v)) := by
    rw [neighborPosList_countP]
    unfold ltCount
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hcnt, hmed]
  have hle := countP_lt_le_of_pairwise_le (neighborPosList G π₁ v)
    (neighborPosList_pairwise_le G π₁ v) ((neighborPosList G π₁ v).length / 2) (by omega)
  omega

private theorem two_mul_gtCount_upperMed_lt {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) (hd : 0 < G.degreeV₂ v) :
    2 * gtCount G π₁ v (upperMed G π₁ v) < G.degreeV₂ v := by
  have hlen : (neighborPosList G π₁ v).length = G.degreeV₂ v := neighborPosList_length G π₁ v
  have hpos : 0 < (neighborPosList G π₁ v).length := by omega
  have hmed : upperMed G π₁ v =
      (neighborPosList G π₁ v)[(neighborPosList G π₁ v).length / 2]'(by omega) := by
    unfold upperMed
    simp only [hpos, ↓reduceDIte]
  have hcnt : gtCount G π₁ v (upperMed G π₁ v) =
      (neighborPosList G π₁ v).countP (fun x ↦ decide (upperMed G π₁ v < x)) := by
    rw [neighborPosList_countP]
    unfold gtCount
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hcnt, hmed]
  have hle := countP_gt_le_of_pairwise_le (neighborPosList G π₁ v)
    (neighborPosList_pairwise_le G π₁ v) ((neighborPosList G π₁ v).length / 2) (by omega)
  omega

/-- Signed imbalance `gtCount - ltCount` around the lower median `lowerMed G π₁ v`, used as the
multigraph tie-breaker when `lowerMed = upperMed`. -/
def medSlopeNum {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : ℤ :=
  (gtCount G π₁ v (lowerMed G π₁ v) : ℤ) - (ltCount G π₁ v (lowerMed G π₁ v) : ℤ)

/-- Strict total order on `Fin n₂` used by the multigraph median heuristic:
1. Degree-`0` vertices first (in index order).
2. Ascending by `lowerMed`.
3. Ascending by `upperMed`.
4. Ascending by normalized imbalance `(gtCount - ltCount) / degreeV₂`.
5. Tie-break by vertex index `v.1`. -/
def medianLt {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (u v : Fin n₂) : Prop :=
  let du := G.degreeV₂ u
  let dv := G.degreeV₂ v
  (du = 0 ∧ 0 < dv) ∨
  (du = 0 ∧ dv = 0 ∧ u.1 < v.1) ∨
  (0 < du ∧ 0 < dv ∧
    (lowerMed G π₁ u < lowerMed G π₁ v ∨
     (lowerMed G π₁ u = lowerMed G π₁ v ∧
       (upperMed G π₁ u < upperMed G π₁ v ∨
        (upperMed G π₁ u = upperMed G π₁ v ∧
          (medSlopeNum G π₁ u * (dv : ℤ) < medSlopeNum G π₁ v * (du : ℤ) ∨
           (medSlopeNum G π₁ u * (dv : ℤ) = medSlopeNum G π₁ v * (du : ℤ) ∧ u.1 < v.1)))))))

private instance medianLt_decidable {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) : DecidableRel (medianLt G π₁) := by
  intro u v
  unfold medianLt
  infer_instance

private theorem medianLt_irrefl {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (u : Fin n₂) : ¬medianLt G π₁ u u := by
  unfold medianLt
  omega

private theorem medianLt_trans {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) {u v w : Fin n₂}
    (huv : medianLt G π₁ u v) (hvw : medianLt G π₁ v w) : medianLt G π₁ u w := by
  unfold medianLt at huv hvw ⊢
  rcases huv with ⟨hdu, hdv⟩ | ⟨hdu, hdv, huv_i⟩ | ⟨hdu, hdv, h1⟩
  · rcases hvw with ⟨hdv0, _⟩ | ⟨hdv0, _, _⟩ | ⟨_, hdw, _⟩
    · omega
    · omega
    · exact Or.inl ⟨hdu, hdw⟩
  · rcases hvw with ⟨_, hdw⟩ | ⟨_, hdw, hvw_i⟩ | ⟨hdv_p, _, _⟩
    · exact Or.inl ⟨hdu, hdw⟩
    · exact Or.inr (Or.inl ⟨hdu, hdw, by omega⟩)
    · omega
  · rcases hvw with ⟨hdv0, _⟩ | ⟨hdv0, _, _⟩ | ⟨_, hdw, h2⟩
    · omega
    · omega
    · right; right; refine ⟨hdu, hdw, ?_⟩
      rcases h1 with hm1 | ⟨hm1, hu1 | ⟨hu1, hs1 | ⟨hs1, hi1⟩⟩⟩ <;>
        rcases h2 with hm2 | ⟨hm2, hu2 | ⟨hu2, hs2 | ⟨hs2, hi2⟩⟩⟩
      · exact Or.inl (lt_trans hm1 hm2)
      · exact Or.inl (hm2 ▸ hm1)
      · exact Or.inl (hm2 ▸ hm1)
      · exact Or.inl (hm2 ▸ hm1)
      · exact Or.inl (hm1.symm ▸ hm2)
      · exact Or.inr ⟨hm1.trans hm2, Or.inl (lt_trans hu1 hu2)⟩
      · exact Or.inr ⟨hm1.trans hm2, Or.inl (hu2 ▸ hu1)⟩
      · exact Or.inr ⟨hm1.trans hm2, Or.inl (hu2 ▸ hu1)⟩
      · exact Or.inl (hm1.symm ▸ hm2)
      · exact Or.inr ⟨hm1.trans hm2, Or.inl (hu1.symm ▸ hu2)⟩
      · refine Or.inr ⟨hm1.trans hm2, Or.inr ⟨hu1.trans hu2, Or.inl ?_⟩⟩
        have hduz : (0 : ℤ) < G.degreeV₂ u := Int.natCast_pos.mpr hdu
        have hdvz : (0 : ℤ) < G.degreeV₂ v := Int.natCast_pos.mpr hdv
        have hdwz : (0 : ℤ) < G.degreeV₂ w := Int.natCast_pos.mpr hdw
        nlinarith
      · refine Or.inr ⟨hm1.trans hm2, Or.inr ⟨hu1.trans hu2, Or.inl ?_⟩⟩
        have hduz : (0 : ℤ) < G.degreeV₂ u := Int.natCast_pos.mpr hdu
        have hdvz : (0 : ℤ) < G.degreeV₂ v := Int.natCast_pos.mpr hdv
        have hdwz : (0 : ℤ) < G.degreeV₂ w := Int.natCast_pos.mpr hdw
        nlinarith
      · exact Or.inl (hm1.symm ▸ hm2)
      · exact Or.inr ⟨hm1.trans hm2, Or.inl (hu1.symm ▸ hu2)⟩
      · refine Or.inr ⟨hm1.trans hm2, Or.inr ⟨hu1.trans hu2, Or.inl ?_⟩⟩
        have hduz : (0 : ℤ) < G.degreeV₂ u := Int.natCast_pos.mpr hdu
        have hdvz : (0 : ℤ) < G.degreeV₂ v := Int.natCast_pos.mpr hdv
        have hdwz : (0 : ℤ) < G.degreeV₂ w := Int.natCast_pos.mpr hdw
        nlinarith
      · refine Or.inr ⟨hm1.trans hm2, Or.inr ⟨hu1.trans hu2, Or.inr ⟨?_, by omega⟩⟩⟩
        have hdvz : (0 : ℤ) < G.degreeV₂ v := Int.natCast_pos.mpr hdv
        nlinarith

private theorem medianLt_trichot {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) {u v : Fin n₂} (hne : u ≠ v) :
    medianLt G π₁ u v ∨ medianLt G π₁ v u := by
  have hne_val : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  unfold medianLt
  by_cases hdu : G.degreeV₂ u = 0
  · by_cases hdv : G.degreeV₂ v = 0
    · rcases lt_or_gt_of_ne hne_val with h | h
      · left; exact Or.inr (Or.inl ⟨hdu, hdv, h⟩)
      · right; exact Or.inr (Or.inl ⟨hdv, hdu, h⟩)
    · left; exact Or.inl ⟨hdu, by omega⟩
  · by_cases hdv : G.degreeV₂ v = 0
    · right; exact Or.inl ⟨hdv, by omega⟩
    · have hdu_p : 0 < G.degreeV₂ u := by omega
      have hdv_p : 0 < G.degreeV₂ v := by omega
      rcases lt_trichotomy (lowerMed G π₁ u) (lowerMed G π₁ v) with hm | hm | hm
      · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inl hm⟩)
      · rcases lt_trichotomy (upperMed G π₁ u) (upperMed G π₁ v) with hu | hu | hu
        · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inr ⟨hm, Or.inl hu⟩⟩)
        · rcases lt_trichotomy (medSlopeNum G π₁ u * (G.degreeV₂ v : ℤ))
              (medSlopeNum G π₁ v * (G.degreeV₂ u : ℤ)) with hs | hs | hs
          · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inr ⟨hm, Or.inr ⟨hu, Or.inl hs⟩⟩⟩)
          · rcases lt_or_gt_of_ne hne_val with hi | hi
            · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inr ⟨hm, Or.inr ⟨hu, Or.inr ⟨hs, hi⟩⟩⟩⟩)
            · right
              exact Or.inr (Or.inr ⟨hdv_p, hdu_p,
                Or.inr ⟨hm.symm, Or.inr ⟨hu.symm, Or.inr ⟨hs.symm, hi⟩⟩⟩⟩)
          · right
            exact Or.inr (Or.inr ⟨hdv_p, hdu_p, Or.inr ⟨hm.symm, Or.inr ⟨hu.symm, Or.inl hs⟩⟩⟩)
        · right; exact Or.inr (Or.inr ⟨hdv_p, hdu_p, Or.inr ⟨hm.symm, Or.inl hu⟩⟩)
      · right; exact Or.inr (Or.inr ⟨hdv_p, hdu_p, Or.inl hm⟩)

/-- The multigraph median heuristic for OSCM (`main.tex:242, 249, 352, 355`), instrumented in
`Cslib.Algorithms.Lean.TimeM`. -/
noncomputable def medianAlg : OSCMAlgorithm where
  run n₁ n₂ G π₁ := do
    TimeM.tick (n₁ + n₂ * n₂ + G.numEdges)
    pure (PermList.ofStrictTotalOrder (medianLt G π₁)
      (medianLt_irrefl G π₁) (fun _ _ _ ↦ medianLt_trans G π₁)
      (fun _ _ h ↦ medianLt_trichot G π₁ h))

/-- Return value characterization of `medianAlg`. -/
theorem medianAlg_before_iff {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (u v : Fin n₂) :
    (medianAlg.run n₁ n₂ G π₁).ret.Before u v ↔ medianLt G π₁ u v := by
  simp [medianAlg, PermList.ofStrictTotalOrder_before_iff]

/-- Runtime bound for `medianAlg`: `O(n² + m)`. -/
theorem medianAlg_hasRuntime :
    medianAlg.HasRuntime (fun n m ↦ n + n * n + m) := by
  rw [OSCMAlgorithm.hasRuntime_iff]
  refine ⟨1, fun n₁ n₂ G π₁ ↦ ?_⟩
  simp only [medianAlg, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, one_mul]
  have hsq : n₂ * n₂ ≤ (n₁ + n₂) * (n₁ + n₂) := by nlinarith
  omega

/-- `medianAlg` is unconditionally dummy-independent on all bipartite multigraphs
(`main.tex:249`). -/
theorem medianAlg_isDummyIndependent : medianAlg.IsDummyIndependent := by
  rw [OSCMAlgorithm.isDummyIndependent_iff]
  intro n₁ n₂ d G π₁ E u v
  rw [medianAlg_before_iff, medianAlg_before_iff]
  have hdeg : ∀ w : Fin n₂, (G.extendRight E).degreeV₂ (Fin.castAdd d w) = G.degreeV₂ w := by
    intro w
    rw [TwoLayerGraph.degreeV₂_eq_sum, TwoLayerGraph.degreeV₂_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ G.extendRight_castAdd E x w
  have hlist : ∀ w : Fin n₂,
      neighborPosList (G.extendRight E) π₁ (Fin.castAdd d w) = neighborPosList G π₁ w := by
    intro w
    unfold neighborPosList
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    rw [G.extendRight_castAdd E x w]
  have hlt : ∀ w p, ltCount (G.extendRight E) π₁ (Fin.castAdd d w) p = ltCount G π₁ w p := by
    intro w p
    unfold ltCount
    refine Finset.sum_congr rfl fun x _ ↦ by rw [G.extendRight_castAdd E x w]
  have hgt : ∀ w p, gtCount (G.extendRight E) π₁ (Fin.castAdd d w) p = gtCount G π₁ w p := by
    intro w p
    unfold gtCount
    refine Finset.sum_congr rfl fun x _ ↦ by rw [G.extendRight_castAdd E x w]
  have hlm : ∀ w, lowerMed (G.extendRight E) π₁ (Fin.castAdd d w) = lowerMed G π₁ w := fun w ↦ by
    unfold lowerMed; simp only [hlist w]
  have hum : ∀ w, upperMed (G.extendRight E) π₁ (Fin.castAdd d w) = upperMed G π₁ w := fun w ↦ by
    unfold upperMed; simp only [hlist w]
  have hsl : ∀ w, medSlopeNum (G.extendRight E) π₁ (Fin.castAdd d w) = medSlopeNum G π₁ w :=
    fun w ↦ by unfold medSlopeNum; rw [hlm w, hlt, hgt]
  unfold medianLt
  simp only [hdeg, hlm, hum, hsl, Fin.val_castAdd]

/-! ### Proof that `medianAlg` is a 3-Approximation (Eades–Wormald 1994) -/

private theorem vertexPairCrossings_add_swap_le {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (u v : Fin n₂) :
    vertexPairCrossings G π₁ u v + vertexPairCrossings G π₁ v u ≤ G.degreeV₂ u * G.degreeV₂ v := by
  rw [vertexPairCrossings_eq_sum, vertexPairCrossings_eq_sum, TwoLayerGraph.degreeV₂_eq_sum,
    TwoLayerGraph.degreeV₂_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x y ↦ if π₁.Before y x then G.edgeMult x v * G.edgeMult y u else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : π₁.Before y x
  · have h2 : ¬π₁.Before x y := fun h ↦ π₁.before_asymm h1 h
    simp [h1, h2]
  · by_cases h2 : π₁.Before x y
    · simp [h1, h2, Nat.mul_comm]
    · simp [h1, h2]

private theorem leCount_mul_gtCount_le_crossings {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (u v : Fin n₂) (p : ℕ) :
    (ltCount G π₁ u p + eqCount G π₁ u p) * gtCount G π₁ v p ≤ vertexPairCrossings G π₁ v u := by
  unfold ltCount eqCount gtCount
  rw [← Finset.sum_add_distrib, Finset.sum_mul, vertexPairCrossings_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : π₁.pos y ≤ p
  · by_cases hx : p < π₁.pos x
    · have hbef : π₁.Before y x := (π₁.before_iff_pos_lt y x).mpr (by omega)
      rcases lt_or_eq_of_le hy with hlt | heq
      · have hne : π₁.pos y ≠ p := ne_of_lt hlt
        simp [hlt, hne, hx, hbef, Nat.mul_comm]
      · simp [heq, hx, hbef, Nat.mul_comm]
    · simp [hx]
  · have hnl : ¬π₁.pos y < p := by omega
    have hne : π₁.pos y ≠ p := by omega
    simp [hnl, hne]

private theorem crossings_lower_three_band {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (u v : Fin n₂) (m : ℕ) :
    ltCount G π₁ u m * eqCount G π₁ v m + ltCount G π₁ u m * gtCount G π₁ v m +
      eqCount G π₁ u m * gtCount G π₁ v m ≤ vertexPairCrossings G π₁ v u := by
  unfold ltCount eqCount gtCount
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [vertexPairCrossings_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases lt_trichotomy (π₁.pos x) m with hx | hx | hx <;>
    rcases lt_trichotomy (π₁.pos y) m with hy | hy | hy
  · simp [hx, ne_of_lt hx, not_lt.mpr (le_of_lt hy), ne_of_lt hy]
  · have hbef : π₁.Before x y := (π₁.before_iff_pos_lt x y).mpr (by omega)
    simp [hx, ne_of_lt hx, hy, hbef, Nat.mul_comm]
  · have hbef : π₁.Before x y := (π₁.before_iff_pos_lt x y).mpr (by omega)
    simp [hx, ne_of_lt hx, hy, ne_of_gt hy, hbef, Nat.mul_comm]
  · simp [hx, ne_of_lt hy, not_lt.mpr (le_of_lt hy)]
  · simp [hx, hy]
  · have hbef : π₁.Before x y := (π₁.before_iff_pos_lt x y).mpr (by omega)
    simp [hx, hy, hbef, Nat.mul_comm]
  · simp [not_lt.mpr (le_of_lt hx), ne_of_gt hx]
  · simp [not_lt.mpr (le_of_lt hx), ne_of_gt hx]
  · simp [not_lt.mpr (le_of_lt hx), ne_of_gt hx]

private theorem crossings_upper_three_band {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) (u v : Fin n₂) (m : ℕ) :
    vertexPairCrossings G π₁ u v ≤
      eqCount G π₁ u m * ltCount G π₁ v m +
      gtCount G π₁ u m * ltCount G π₁ v m +
      gtCount G π₁ u m * eqCount G π₁ v m +
      ltCount G π₁ u m * ltCount G π₁ v m +
      gtCount G π₁ u m * gtCount G π₁ v m := by
  unfold ltCount eqCount gtCount
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [vertexPairCrossings_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases lt_trichotomy (π₁.pos x) m with hx | hx | hx <;>
    rcases lt_trichotomy (π₁.pos y) m with hy | hy | hy
  · by_cases hbef : π₁.Before y x <;>
      simp [hx, hy, ne_of_lt hx, not_lt.mpr (le_of_lt hx), hbef]
  · have hnb : ¬π₁.Before y x := by rw [PermList.before_iff_pos_lt]; omega
    simp [hnb]
  · have hnb : ¬π₁.Before y x := by rw [PermList.before_iff_pos_lt]; omega
    simp [hnb]
  · by_cases hbef : π₁.Before y x <;>
      simp [hx, hy, hbef]
  · have hnb : ¬π₁.Before y x := by rw [PermList.before_iff_pos_lt]; omega
    simp [hnb]
  · have hnb : ¬π₁.Before y x := by rw [PermList.before_iff_pos_lt]; omega
    simp [hnb]
  · by_cases hbef : π₁.Before y x <;>
      simp [hx, hy, ne_of_gt hx, not_lt.mpr (le_of_lt hx), ne_of_lt hy, not_lt.mpr (le_of_lt hy),
        hbef]
  · by_cases hbef : π₁.Before y x <;>
      simp [hx, hy, ne_of_gt hx, not_lt.mpr (le_of_lt hx), hbef]
  · by_cases hbef : π₁.Before y x <;>
      simp [hx, hy, ne_of_gt hx, not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy), ne_of_gt hy,
        hbef]

private theorem vertexPairCrossings_eq_zero_of_degree_zero_left {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) {u v : Fin n₂}
    (hdu : G.degreeV₂ u = 0) : vertexPairCrossings G π₁ u v = 0 := by
  have hle := vertexPairCrossings_add_swap_le G π₁ u v
  rw [hdu, zero_mul] at hle
  omega

private theorem three_band_algebra (aL aM aR bL bM bR : ℤ)
    (haL_nn : 0 ≤ aL) (haM_nn : 0 ≤ aM) (haR_nn : 0 ≤ aR)
    (hbL_nn : 0 ≤ bL) (hbM_nn : 0 ≤ bM) (hbR_nn : 0 ≤ bR)
    (ha_r : aR ≤ aL + aM) (hb_l : bL ≤ bM + bR)
    (hslope : (aR - aL) * (bL + bM + bR) ≤ (bR - bL) * (aL + aM + aR)) :
    aM * bL + aR * bL + aR * bM + aL * bL + aR * bR ≤
      3 * (aL * bM + aL * bR + aM * bR) := by
  by_cases ha_sign : aL ≤ aR
  · by_cases hb_sign : bL ≤ bR
    · have hprod : (aR - aL) * (bR - bL) ≤ aM * bR :=
        mul_le_mul (by omega) (by omega) (by omega) haM_nn
      nlinarith
    · have hprod : (aR - aL) * (bR - bL) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      nlinarith
  · by_cases hb_sign : bL ≤ bR
    · have hprod : (aR - aL) * (bR - bL) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      nlinarith
    · have hprod : (aL - aR) * (bL - bR) ≤ aL * bM :=
        mul_le_mul (by omega) (by omega) (by omega) haL_nn
      nlinarith

private theorem medianLt_pair_three_approx {n₁ n₂ : ℕ}
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)) {u v : Fin n₂}
    (huv : medianLt G π₁ u v) :
    vertexPairCrossings G π₁ u v ≤ 3 * vertexPairCrossings G π₁ v u := by
  unfold medianLt at huv
  rcases huv with ⟨hdu, _⟩ | ⟨hdu, _, _⟩ | ⟨hdu, hdv, hord⟩
  · rw [vertexPairCrossings_eq_zero_of_degree_zero_left G π₁ hdu]; exact Nat.zero_le _
  · rw [vertexPairCrossings_eq_zero_of_degree_zero_left G π₁ hdu]; exact Nat.zero_le _
  · -- Both `u` and `v` have positive degree!
    by_cases hcross : lowerMed G π₁ u < upperMed G π₁ v
    · -- Unified Case A (`m_L(u) < m_U(v)`): covers `m_L(u) < m_L(v)`, `m_U(u) < m_U(v)`, and
      -- `m_L(u) = m_L(v) < m_U(u) = m_U(v)` simultaneously!
      have hu_part := ltCount_add_eqCount_add_gtCount G π₁ u (lowerMed G π₁ u)
      have hu_gt := two_mul_gtCount_lowerMed_le G π₁ u hdu
      have hu_le : G.degreeV₂ u ≤ 2 * (ltCount G π₁ u (lowerMed G π₁ u) +
          eqCount G π₁ u (lowerMed G π₁ u)) := by omega
      have hv_part := ltCount_add_eqCount_add_gtCount G π₁ v (lowerMed G π₁ u)
      have hv_mon := ltCount_mono G π₁ v hcross
      have hv_lt := two_mul_ltCount_upperMed_le G π₁ v hdv
      have hv_gt : G.degreeV₂ v ≤ 2 * gtCount G π₁ v (lowerMed G π₁ u) := by omega
      have hcr_lb := leCount_mul_gtCount_le_crossings G π₁ u v (lowerMed G π₁ u)
      have hcr_sum := vertexPairCrossings_add_swap_le G π₁ u v
      nlinarith
    · -- Case B (`m_L(u) = m_U(u) = m_L(v) = m_U(v) = m`): slope tie-breaker closes the bound!
      have hlu_le : lowerMed G π₁ u ≤ upperMed G π₁ u := lowerMed_le_upperMed G π₁ u
      have hlv_le : lowerMed G π₁ v ≤ upperMed G π₁ v := lowerMed_le_upperMed G π₁ v
      have hm_eq : lowerMed G π₁ u = lowerMed G π₁ v ∧
          upperMed G π₁ u = lowerMed G π₁ u ∧
          upperMed G π₁ v = lowerMed G π₁ u ∧
          medSlopeNum G π₁ u * (G.degreeV₂ v : ℤ) ≤ medSlopeNum G π₁ v * (G.degreeV₂ u : ℤ) := by
        rcases hord with hm | ⟨hm, hu | ⟨hu, hs | ⟨hs, _⟩⟩⟩
        · omega
        · omega
        · refine ⟨hm, by omega, by omega, le_of_lt hs⟩
        · refine ⟨hm, by omega, by omega, le_of_eq hs⟩
      obtain ⟨hm_uv, hmu_eq, hmv_eq, hslope⟩ := hm_eq
      let m := lowerMed G π₁ u
      have ha_part := ltCount_add_eqCount_add_gtCount G π₁ u m
      have hb_part := ltCount_add_eqCount_add_gtCount G π₁ v m
      have ha_lt : 2 * ltCount G π₁ u m < G.degreeV₂ u := by
        simpa [m] using two_mul_ltCount_lowerMed_lt G π₁ u hdu
      have ha_gt : 2 * gtCount G π₁ u m < G.degreeV₂ u := by
        simpa [m, hmu_eq] using two_mul_gtCount_upperMed_lt G π₁ u hdu
      have hb_lt : 2 * ltCount G π₁ v m < G.degreeV₂ v := by
        simpa [m, hm_uv] using two_mul_ltCount_lowerMed_lt G π₁ v hdv
      have hb_gt : 2 * gtCount G π₁ v m < G.degreeV₂ v := by
        simpa [m, hmv_eq] using two_mul_gtCount_upperMed_lt G π₁ v hdv
      have hlb := crossings_lower_three_band G π₁ u v m
      have hub := crossings_upper_three_band G π₁ u v m
      have hslope' :
          ((gtCount G π₁ u m : ℤ) - (ltCount G π₁ u m : ℤ)) *
            ((ltCount G π₁ v m : ℤ) + (eqCount G π₁ v m : ℤ) + (gtCount G π₁ v m : ℤ)) ≤
          ((gtCount G π₁ v m : ℤ) - (ltCount G π₁ v m : ℤ)) *
            ((ltCount G π₁ u m : ℤ) + (eqCount G π₁ u m : ℤ) + (gtCount G π₁ u m : ℤ)) := by
        have hsl_u : medSlopeNum G π₁ u = (gtCount G π₁ u m : ℤ) - (ltCount G π₁ u m : ℤ) := rfl
        have hsl_v : medSlopeNum G π₁ v = (gtCount G π₁ v m : ℤ) - (ltCount G π₁ v m : ℤ) := by
          unfold medSlopeNum
          rw [← hm_uv]
        have hdu_z : (G.degreeV₂ u : ℤ) =
            (ltCount G π₁ u m : ℤ) + (eqCount G π₁ u m : ℤ) + (gtCount G π₁ u m : ℤ) := by
          rw [← ha_part]; push_cast; rfl
        have hdv_z : (G.degreeV₂ v : ℤ) =
            (ltCount G π₁ v m : ℤ) + (eqCount G π₁ v m : ℤ) + (gtCount G π₁ v m : ℤ) := by
          rw [← hb_part]; push_cast; rfl
        rw [hsl_u, hsl_v, hdu_z, hdv_z] at hslope
        exact hslope
      have hcore_z := three_band_algebra
        (ltCount G π₁ u m : ℤ) (eqCount G π₁ u m : ℤ) (gtCount G π₁ u m : ℤ)
        (ltCount G π₁ v m : ℤ) (eqCount G π₁ v m : ℤ) (gtCount G π₁ v m : ℤ)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by omega) (by omega) hslope'
      have hcore :
          eqCount G π₁ u m * ltCount G π₁ v m +
          gtCount G π₁ u m * ltCount G π₁ v m +
          gtCount G π₁ u m * eqCount G π₁ v m +
          ltCount G π₁ u m * ltCount G π₁ v m +
          gtCount G π₁ u m * gtCount G π₁ v m ≤
          3 * (ltCount G π₁ u m * eqCount G π₁ v m +
            ltCount G π₁ u m * gtCount G π₁ v m +
            eqCount G π₁ u m * gtCount G π₁ v m) := by
        exact_mod_cast hcore_z
      omega

/-- **Eades–Wormald (1994) 3-approximation theorem** (`main.tex:242, 352, 355`): `medianAlg` is a
3-approximation algorithm for OSCM on ALL bipartite multigraphs. -/
theorem medianAlg_hasApproxRatio_three : medianAlg.HasApproxRatio 3 := by
  rw [OSCMAlgorithm.hasApproxRatio_iff]
  intro n₁ n₂ G π₁ π₂
  let π_m := (medianAlg.run n₁ n₂ G π₁).ret
  suffices hnat : crossings G π₁ π_m ≤ 3 * crossings G π₁ π₂ by
    exact_mod_cast hnat
  -- Express `crossings G π₁ π₂` by re-indexing along `π_m.Before`
  have hreindex :
      crossings G π₁ π₂ =
      ∑ u : Fin n₂, ∑ v : Fin n₂,
        if π_m.Before u v then
          (if π₂.Before u v then vertexPairCrossings G π₁ u v
           else vertexPairCrossings G π₁ v u)
        else 0 := by
    rw [crossings_eq_sum]
    have hsplit_rhs :
        (∑ u : Fin n₂, ∑ v : Fin n₂,
          if π_m.Before u v then
            (if π₂.Before u v then vertexPairCrossings G π₁ u v
             else vertexPairCrossings G π₁ v u)
          else 0) =
        (∑ u : Fin n₂, ∑ v : Fin n₂,
          if π_m.Before u v ∧ π₂.Before u v then vertexPairCrossings G π₁ u v else 0) +
        (∑ u : Fin n₂, ∑ v : Fin n₂,
          if π_m.Before u v ∧ ¬π₂.Before u v then vertexPairCrossings G π₁ v u else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hm : π_m.Before u v <;> by_cases h2 : π₂.Before u v <;> simp [hm, h2]
    rw [hsplit_rhs]
    -- Swap `(u, v)` in the second double sum
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u v ↦ if π_m.Before u v ∧ ¬π₂.Before u v then
        vertexPairCrossings G π₁ v u else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h2 : π₂.Before u v
    · have huv : u ≠ v := π₂.before_ne h2
      have h2_rev : ¬π₂.Before v u := fun h ↦ π₂.before_asymm h2 h
      rcases π_m.before_trichotomous huv with hm | hm
      · have hm_rev : ¬π_m.Before v u := fun h ↦ π_m.before_asymm hm h
        simp [h2, hm, hm_rev]
      · have hm_rev : ¬π_m.Before u v := fun h ↦ π_m.before_asymm hm h
        simp [h2, h2_rev, hm, hm_rev]
    · by_cases hm : π_m.Before v u
      · have huv : u ≠ v := (π_m.before_ne hm).symm
        have h2_rev : π₂.Before v u := (π₂.not_before_iff huv).mp h2
        simp [h2, h2_rev]
      · simp [h2, hm]
  rw [crossings_eq_sum, hreindex, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hm : π_m.Before u v
  · simp only [hm, ↓reduceIte]
    by_cases h2 : π₂.Before u v
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      have hlt : medianLt G π₁ u v := (medianAlg_before_iff G π₁ u v).mp hm
      exact medianLt_pair_three_approx G π₁ hlt
  · simp [hm]

/-- Corollary of Theorem 1 + Eades–Wormald (`main.tex:242, 352`): `sideGapAlg medianAlg` is a
3-approximation algorithm for OSCM-SG on all bipartite (multi)graphs. -/
theorem medianSideGaps_three_approx : (sideGapAlg medianAlg).HasApproxRatio 3 :=
  sideGapAlg_hasApproxRatio medianAlg medianAlg_hasApproxRatio_three

/-- Corollary of Theorem 2 + Eades–Wormald (`main.tex:355`): `kGapsAlg medianAlg` is a
3-approximation algorithm for OSCM-kG on all bipartite (multi)graphs. -/
theorem medianKGaps_three_approx : (kGapsAlg medianAlg).HasApproxRatio 3 :=
  kGapsAlg_hasApproxRatio medianAlg medianAlg_hasApproxRatio_three medianAlg_isDummyIndependent

end MedianHeuristic

/-! ### Barycenter Heuristic and Dummy-Independence (`main.tex:249`) -/

section BarycenterHeuristic

/-- Sum of incident bottom-layer positions of `v` (numerator of the barycenter). -/
def baryNum {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (v : Fin n₂) : ℕ :=
  ∑ u : Fin n₁, G.edgeMult u v * π₁.pos u

/-- Strict total order on `Fin n₂` used by the barycenter heuristic: degree-0 vertices first,
then ascending by rational barycenter `baryNum / degreeV₂`, tie-broken by vertex index. -/
def barycenterLt {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (u v : Fin n₂) : Prop :=
  let du := G.degreeV₂ u
  let dv := G.degreeV₂ v
  (du = 0 ∧ 0 < dv) ∨
  (du = 0 ∧ dv = 0 ∧ u.1 < v.1) ∨
  (0 < du ∧ 0 < dv ∧
    (baryNum G π₁ u * dv < baryNum G π₁ v * du ∨
     (baryNum G π₁ u * dv = baryNum G π₁ v * du ∧ u.1 < v.1)))

private instance barycenterLt_decidable {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) : DecidableRel (barycenterLt G π₁) := by
  intro u v
  unfold barycenterLt
  infer_instance

private theorem barycenterLt_irrefl {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) (u : Fin n₂) : ¬barycenterLt G π₁ u u := by
  unfold barycenterLt
  omega

private theorem barycenterLt_trans {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) {u v w : Fin n₂}
    (huv : barycenterLt G π₁ u v) (hvw : barycenterLt G π₁ v w) : barycenterLt G π₁ u w := by
  unfold barycenterLt at huv hvw ⊢
  rcases huv with ⟨hdu, hdv⟩ | ⟨hdu, hdv, huv_i⟩ | ⟨hdu, hdv, h1⟩
  · rcases hvw with ⟨hdv0, _⟩ | ⟨hdv0, _, _⟩ | ⟨_, hdw, _⟩
    · omega
    · omega
    · exact Or.inl ⟨hdu, hdw⟩
  · rcases hvw with ⟨_, hdw⟩ | ⟨_, hdw, hvw_i⟩ | ⟨hdv_p, _, _⟩
    · exact Or.inl ⟨hdu, hdw⟩
    · exact Or.inr (Or.inl ⟨hdu, hdw, by omega⟩)
    · omega
  · rcases hvw with ⟨hdv0, _⟩ | ⟨hdv0, _, _⟩ | ⟨_, hdw, h2⟩
    · omega
    · omega
    · right; right; refine ⟨hdu, hdw, ?_⟩
      rcases h1 with hb1 | ⟨hb1, hi1⟩ <;> rcases h2 with hb2 | ⟨hb2, hi2⟩
      · left; nlinarith
      · left; nlinarith
      · left; nlinarith
      · right; exact ⟨by nlinarith, by omega⟩

private theorem barycenterLt_trichot {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (π₁ : PermList (Fin n₁)) {u v : Fin n₂} (hne : u ≠ v) :
    barycenterLt G π₁ u v ∨ barycenterLt G π₁ v u := by
  have hne_val : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  unfold barycenterLt
  by_cases hdu : G.degreeV₂ u = 0
  · by_cases hdv : G.degreeV₂ v = 0
    · rcases lt_or_gt_of_ne hne_val with h | h
      · left; exact Or.inr (Or.inl ⟨hdu, hdv, h⟩)
      · right; exact Or.inr (Or.inl ⟨hdv, hdu, h⟩)
    · left; exact Or.inl ⟨hdu, by omega⟩
  · by_cases hdv : G.degreeV₂ v = 0
    · right; exact Or.inl ⟨hdv, by omega⟩
    · have hdu_p : 0 < G.degreeV₂ u := by omega
      have hdv_p : 0 < G.degreeV₂ v := by omega
      rcases lt_trichotomy (baryNum G π₁ u * G.degreeV₂ v)
          (baryNum G π₁ v * G.degreeV₂ u) with hb | hb | hb
      · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inl hb⟩)
      · rcases lt_or_gt_of_ne hne_val with hi | hi
        · left; exact Or.inr (Or.inr ⟨hdu_p, hdv_p, Or.inr ⟨hb, hi⟩⟩)
        · right; exact Or.inr (Or.inr ⟨hdv_p, hdu_p, Or.inr ⟨hb.symm, hi⟩⟩)
      · right; exact Or.inr (Or.inr ⟨hdv_p, hdu_p, Or.inl hb⟩)

/-- The barycenter heuristic for OSCM (`main.tex:249`), instrumented in
`Cslib.Algorithms.Lean.TimeM`. -/
noncomputable def barycenterAlg : OSCMAlgorithm where
  run n₁ n₂ G π₁ := do
    TimeM.tick (n₁ + n₂ * n₂ + G.numEdges)
    pure (PermList.ofStrictTotalOrder (barycenterLt G π₁)
      (barycenterLt_irrefl G π₁) (fun _ _ _ ↦ barycenterLt_trans G π₁)
      (fun _ _ h ↦ barycenterLt_trichot G π₁ h))

/-- `barycenterAlg` is unconditionally dummy-independent on all bipartite multigraphs
(`main.tex:249`). -/
theorem barycenterAlg_isDummyIndependent : barycenterAlg.IsDummyIndependent := by
  rw [OSCMAlgorithm.isDummyIndependent_iff]
  intro n₁ n₂ d G π₁ E u v
  simp only [barycenterAlg, TimeM.ret_bind, TimeM.ret_pure,
    PermList.ofStrictTotalOrder_before_iff]
  have hdeg : ∀ w : Fin n₂, (G.extendRight E).degreeV₂ (Fin.castAdd d w) = G.degreeV₂ w := by
    intro w
    rw [TwoLayerGraph.degreeV₂_eq_sum, TwoLayerGraph.degreeV₂_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ G.extendRight_castAdd E x w
  have hnum : ∀ w : Fin n₂, baryNum (G.extendRight E) π₁ (Fin.castAdd d w) = baryNum G π₁ w := by
    intro w
    unfold baryNum
    refine Finset.sum_congr rfl fun x _ ↦ by rw [G.extendRight_castAdd E x w]
  unfold barycenterLt
  simp only [hdeg, hnum, Fin.val_castAdd]

end BarycenterHeuristic

/-! ### Exact OSCM Algorithms Are Not Dummy-Independent (`main.tex:280`) -/

section NonDummyIndependence

/-- **Remark (`main.tex:280`)**: NO exact simple-graph OSCM algorithm (`α = 1`) is
dummy-independent. Witness: on `V₁ = Fin 8` with real vertices `N(r₀) = {2, 3, 7}` and
`N(r₁) = {1, 5, 6}`, the unique optimal real ordering is `(r₁, r₀)` (`4 < 5` crossings), but adding
two degree-1 dummy vertices adjacent to `4 ∈ Fin 8` forces every optimal ordering to place `r₀`
before `r₁` (`9 < 10` crossings). -/
theorem not_isSimpleDummyIndependent_of_exact (A : OSCMAlgorithm)
    (hA : A.HasSimpleApproxRatio 1) : ¬A.IsSimpleDummyIndependent := by
  intro hdi
  let G : TwoLayerGraph (Fin 8) (Fin 2) :=
    ⟨fun u v ↦
      if (v = 0 ∧ (u = 2 ∨ u = 3 ∨ u = 7)) ∨ (v = 1 ∧ (u = 1 ∨ u = 5 ∨ u = 6)) then 1 else 0⟩
  let E : Fin 8 → Fin 2 → ℕ := fun u _ ↦ if u = 4 then 1 else 0
  let π₁ : PermList (Fin 8) := PermList.finRange 8
  have hG_simple : G.IsSimple := by
    rw [TwoLayerGraph.isSimple_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hE_simple : ∀ u d, E u d ≤ 1 := by
    intro u d
    fin_cases u <;> fin_cases d <;> decide
  have hG'_simple : (G.extendRight E).IsSimple := G.isSimple_extendRight hG_simple hE_simple
  -- Pairwise crossing numbers on `G` and `G' = G.extendRight E`
  have hcr01 : vertexPairCrossings G π₁ 0 1 = 5 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [π₁, PermList.finRange_before_iff]
    decide
  have hcr10 : vertexPairCrossings G π₁ 1 0 = 4 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [π₁, PermList.finRange_before_iff]
    decide
  -- On `G`, `A` must put `1` before `0` (since `[1, 0]` has 4 crossings while `[0, 1]` has 5)
  let π_10 : PermList (Fin 2) := ⟨[(1 : Fin 2), 0], by decide, fun v ↦ by fin_cases v <;> decide⟩
  have hcr_10 : crossings G π₁ π_10 = 4 := by
    rw [crossings_eq_sum]
    simp only [vertexPairCrossings_eq_sum, π₁, PermList.finRange_before_iff]
    simp only [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf]
    decide
  let π_A := (A.run 8 2 G π₁).ret
  have hA_le4 : crossings G π₁ π_A ≤ 4 := by
    have h1 := (A.hasSimpleApproxRatio_iff 1).mp hA 8 2 G hG_simple π₁ π_10
    rw [one_mul, hcr_10] at h1
    exact_mod_cast h1
  have hA_10 : π_A.Before 1 0 := by
    by_contra hnot
    have h01 : π_A.Before 0 1 := (π_A.not_before_iff (by decide)).mp hnot
    have hge5 : 5 ≤ crossings G π₁ π_A := by
      rw [crossings_eq_sum]
      calc
        5 = vertexPairCrossings G π₁ 0 1 := hcr01.symm
        _ = if π_A.Before 0 1 then vertexPairCrossings G π₁ 0 1 else 0 := by simp [h01]
        _ ≤ ∑ v : Fin 2, if π_A.Before 0 v then vertexPairCrossings G π₁ 0 v else 0 :=
            Finset.single_le_sum (f := fun v ↦ if π_A.Before 0 v then
              vertexPairCrossings G π₁ 0 v else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 1)
        _ ≤ ∑ u : Fin 2, ∑ v : Fin 2,
              if π_A.Before u v then vertexPairCrossings G π₁ u v else 0 :=
            Finset.single_le_sum (f := fun u ↦ ∑ v : Fin 2,
              if π_A.Before u v then vertexPairCrossings G π₁ u v else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    omega
  -- By dummy-independence, on `G' = G.extendRight E`, `A` must also put `1` before `0`
  let G' := G.extendRight E
  let π_A' := (A.run 8 4 G' π₁).ret
  have hA'_10 : π_A'.Before (1 : Fin 4) (0 : Fin 4) := by
    have hiff := (A.isSimpleDummyIndependent_iff).mp hdi 8 2 2 G hG_simple π₁ E hE_simple 1 0
    exact hiff.mp hA_10
  -- Yet `[0, 2, 3, 1]` achieves 9 crossings on `G'`!
  let π_good : PermList (Fin 4) :=
    ⟨[(0 : Fin 4), 2, 3, 1], by decide, fun v ↦ by fin_cases v <;> decide⟩
  have hcr_good : crossings G' π₁ π_good = 9 := by
    rw [crossings_eq_sum]
    simp only [vertexPairCrossings_eq_sum, G', TwoLayerGraph.extendRight_edgeMult,
      π₁, PermList.finRange_before_iff]
    simp only [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf]
    decide
  have hA'_le9 : crossings G' π₁ π_A' ≤ 9 := by
    have h1 := (A.hasSimpleApproxRatio_iff 1).mp hA 8 4 G' hG'_simple π₁ π_good
    rw [one_mul, hcr_good] at h1
    exact_mod_cast h1
  -- On the other hand, ANY permutation `π` of `Fin 4` with `π.Before 1 0` has `≥ 10` crossings!
  have hv_10 : vertexPairCrossings G' π₁ 1 0 = 4 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_20 : vertexPairCrossings G' π₁ 2 0 = 2 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_02 : vertexPairCrossings G' π₁ 0 2 = 1 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_21 : vertexPairCrossings G' π₁ 2 1 = 1 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_12 : vertexPairCrossings G' π₁ 1 2 = 2 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_30 : vertexPairCrossings G' π₁ 3 0 = 2 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_03 : vertexPairCrossings G' π₁ 0 3 = 1 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_31 : vertexPairCrossings G' π₁ 3 1 = 1 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  have hv_13 : vertexPairCrossings G' π₁ 1 3 = 2 := by
    rw [vertexPairCrossings_eq_sum]
    simp only [G', TwoLayerGraph.extendRight_edgeMult, π₁, PermList.finRange_before_iff]
    decide
  -- Expand the 16-term sum `crossings G' π₁ π_A'` and bound using `hA'_10` + transitivity!
  have hge10 : 10 ≤ crossings G' π₁ π_A' := by
    rw [crossings_eq_sum]
    have hsum4 : ∀ f : Fin 4 → ℕ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
      intro f; simp [Fin.sum_univ_four]
    simp_rw [hsum4]
    have h00 : ¬π_A'.Before 0 0 := π_A'.before_irrefl 0
    have h11 : ¬π_A'.Before 1 1 := π_A'.before_irrefl 1
    have h22 : ¬π_A'.Before 2 2 := π_A'.before_irrefl 2
    have h33 : ¬π_A'.Before 3 3 := π_A'.before_irrefl 3
    have h01 : ¬π_A'.Before 0 1 := fun h ↦ π_A'.before_asymm hA'_10 h
    -- For each dummy `d ∈ {2, 3}`, its crossings with `{0, 1}` total at least 3!
    have hd2 : 3 ≤
        (if π_A'.Before 0 2 then vertexPairCrossings G' π₁ 0 2 else 0) +
        (if π_A'.Before 1 2 then vertexPairCrossings G' π₁ 1 2 else 0) +
        (if π_A'.Before 2 0 then vertexPairCrossings G' π₁ 2 0 else 0) +
        (if π_A'.Before 2 1 then vertexPairCrossings G' π₁ 2 1 else 0) := by
      rcases π_A'.before_trichotomous (u := 2) (v := 1) (by decide) with h21 | h12
      · have h20 : π_A'.Before 2 0 := π_A'.before_trans h21 hA'_10
        have hn12 : ¬π_A'.Before 1 2 := fun h ↦ π_A'.before_asymm h21 h
        have hn02 : ¬π_A'.Before 0 2 := fun h ↦ π_A'.before_asymm h20 h
        simp [h21, h20, hn12, hn02, hv_20, hv_21]
      · have hn21 : ¬π_A'.Before 2 1 := fun h ↦ π_A'.before_asymm h12 h
        rcases π_A'.before_trichotomous (u := 2) (v := 0) (by decide) with h20 | h02
        · have hn02 : ¬π_A'.Before 0 2 := fun h ↦ π_A'.before_asymm h20 h
          simp [h12, hn21, h20, hn02, hv_12, hv_20]
        · have hn20 : ¬π_A'.Before 2 0 := fun h ↦ π_A'.before_asymm h02 h
          simp [h12, hn21, h02, hn20, hv_12, hv_02]
    have hd3 : 3 ≤
        (if π_A'.Before 0 3 then vertexPairCrossings G' π₁ 0 3 else 0) +
        (if π_A'.Before 1 3 then vertexPairCrossings G' π₁ 1 3 else 0) +
        (if π_A'.Before 3 0 then vertexPairCrossings G' π₁ 3 0 else 0) +
        (if π_A'.Before 3 1 then vertexPairCrossings G' π₁ 3 1 else 0) := by
      rcases π_A'.before_trichotomous (u := 3) (v := 1) (by decide) with h31 | h13
      · have h30 : π_A'.Before 3 0 := π_A'.before_trans h31 hA'_10
        have hn13 : ¬π_A'.Before 1 3 := fun h ↦ π_A'.before_asymm h31 h
        have hn03 : ¬π_A'.Before 0 3 := fun h ↦ π_A'.before_asymm h30 h
        simp [h31, h30, hn13, hn03, hv_30, hv_31]
      · have hn31 : ¬π_A'.Before 3 1 := fun h ↦ π_A'.before_asymm h13 h
        rcases π_A'.before_trichotomous (u := 3) (v := 0) (by decide) with h30 | h03
        · have hn03 : ¬π_A'.Before 0 3 := fun h ↦ π_A'.before_asymm h30 h
          simp [h13, hn31, h30, hn03, hv_13, hv_30]
        · have hn30 : ¬π_A'.Before 3 0 := fun h ↦ π_A'.before_asymm h03 h
          simp [h13, hn31, h03, hn30, hv_13, hv_03]
    simp only [h00, h11, h22, h33, h01, hA'_10, ↓reduceIte, hv_10]
    omega
  omega

/-- No exact multigraph OSCM algorithm (`α = 1`) is dummy-independent (`main.tex:280`). -/
theorem not_isDummyIndependent_of_exact (A : OSCMAlgorithm) (hA : A.HasApproxRatio 1) :
    ¬A.IsDummyIndependent := by
  intro hdi
  exact not_isSimpleDummyIndependent_of_exact A (A.hasSimpleApproxRatio_of_hasApproxRatio hA)
    (by
      rw [OSCMAlgorithm.isSimpleDummyIndependent_iff]
      intro n₁ n₂ d G _ π₁ E _ u v
      exact (A.isDummyIndependent_iff).mp hdi n₁ n₂ d G π₁ E u v)

end NonDummyIndependence

/-! ### Non-Degenerate Joint-Hypothesis Witnesses for Theorems 1 and 2 -/

section NonVacuity

/-- Concrete non-degenerate joint-hypothesis witness for **Theorem 1** (`thm_oscmsg`): `medianAlg`
satisfies all hypotheses of Theorem 1 with `α = 3`, `f n m = n + n * n + m`, and produces a valid
side-gap permutation on a nontrivial simple bipartite graph with both real and dummy nodes. -/
theorem thm_oscmsg_nonvacuous :
    ∃ (A : OSCMAlgorithm) (α : ℝ) (f : ℕ → ℕ → ℕ),
      A.HasSimpleApproxRatio α ∧
      A.HasRuntime f ∧
      (∀ n₁ n₂ m₁ m₂, n₁ ≤ n₂ → m₁ ≤ m₂ → f n₁ m₁ ≤ f n₂ m₂) ∧
      (∀ n m, n ≤ f n m) ∧
      ∃ (G : TwoLayerGraph (Fin 3) (Fin 4)) (isDummy : Fin 4 → Bool) (π₁ : PermList (Fin 3)),
        G.IsSimple ∧ G.HasUnitDummyDegree isDummy ∧
        realCount 4 isDummy = 2 ∧ dummyCount 4 isDummy = 2 ∧
        0 < crossings G π₁ (PermList.finRange 4) := by
  refine ⟨medianAlg, 3, fun n m ↦ n + n * n + m,
    medianAlg.hasSimpleApproxRatio_of_hasApproxRatio medianAlg_hasApproxRatio_three,
    medianAlg_hasRuntime,
    fun n₁ n₂ m₁ m₂ hn hm ↦ by dsimp only; nlinarith,
    fun n m ↦ by dsimp only; omega, ?_⟩
  let G : TwoLayerGraph (Fin 3) (Fin 4) :=
    ⟨fun u v ↦
      if (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) then 1 else 0⟩
  let isDummy : Fin 4 → Bool := fun v ↦ decide (2 ≤ v.1)
  let π₁ : PermList (Fin 3) := PermList.finRange 3
  refine ⟨G, isDummy, π₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TwoLayerGraph.isSimple_iff]; intro u v; fin_cases u <;> fin_cases v <;> decide
  · rw [TwoLayerGraph.hasUnitDummyDegree_iff]
    intro v hv
    fin_cases v
    · simp [isDummy] at hv
    · simp [isDummy] at hv
    · rw [TwoLayerGraph.degreeV₂_eq_sum]; decide
    · rw [TwoLayerGraph.degreeV₂_eq_sum]; decide
  · rw [realCount_eq]; decide
  · rw [dummyCount_eq]; decide
  · rw [crossings_eq_sum]
    simp only [vertexPairCrossings_eq_sum, π₁, PermList.finRange_before_iff]
    decide

/-- Concrete non-degenerate joint-hypothesis witness for **Theorem 2** (`thm_oscmkg`): `medianAlg`
satisfies all hypotheses of Theorem 2 (`HasApproxRatio 3`, `IsDummyIndependent`, monotone linear+
runtime) on a nontrivial bipartite graph with `|V₂^r| = 2, |V₂^dm| = 2, k = 1`. -/
theorem thm_oscmkg_nonvacuous :
    ∃ (A : OSCMAlgorithm) (α : ℝ) (f : ℕ → ℕ → ℕ),
      A.HasApproxRatio α ∧
      A.IsDummyIndependent ∧
      A.HasRuntime f ∧
      (∀ n₁ n₂ m₁ m₂, n₁ ≤ n₂ → m₁ ≤ m₂ → f n₁ m₁ ≤ f n₂ m₂) ∧
      (∀ n m, n + m ≤ f n m) :=
  ⟨medianAlg, 3, fun n m ↦ n + n * n + m,
    medianAlg_hasApproxRatio_three,
    medianAlg_isDummyIndependent,
    medianAlg_hasRuntime,
    fun _ _ _ _ hn hm ↦ by dsimp only; nlinarith,
    fun _ _ ↦ by dsimp only; omega⟩

end NonVacuity

end Papers.arxiv_2502_20896
