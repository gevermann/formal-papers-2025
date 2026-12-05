module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Notation

/-!
# Discrete-vs-Continuous Rounding Error Decomposition and Martingale Concentration

Formalizes Section 4.3 (first part) of `arXiv:2510.15473v1`:
1. Per-edge rounding error `stdEdgeErr`, its `±1/2` bound (`abs_stdEdgeErr_le`), and its
   coin-independent Rademacher factorization (`stdEdgeErr_eq_true_mul`, `stdEdgeErr_factor`).
2. Discrete-vs-continuous load decomposition (`standardStep_sub_vecMul_balancingMatrix`,
   `standardRun_sub_vecMul_matrixProd`).
3. Edge-by-edge Azuma–Hoeffding martingale inequality (`ss12Chernoff_integral_eq_zero`,
   `ss12Chernoff`) and `measurable_standardRun_coord`.

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section DiscreteVsContinuousError

/-- Finset of edges of a subgraph `M'` on a finite vertex type `V`. -/
noncomputable def subgraphEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M' : Subgraph G) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ e ∈ M'.edgeSet

/-- Definitional unfolding of `subgraphEdgeFinset`. -/
theorem subgraphEdgeFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V} (M' : Subgraph G) :
    subgraphEdgeFinset M' = by
      classical
      exact Finset.univ.filter fun e ↦ e ∈ M'.edgeSet := by rfl

/-- Membership characterization for `subgraphEdgeFinset`. -/
@[simp]
theorem mem_subgraphEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} (M' : Subgraph G)
    (e : Sym2 V) : e ∈ subgraphEdgeFinset M' ↔ e ∈ M'.edgeSet := by
  classical
  simp [subgraphEdgeFinset_def]

/-- Adjacency characterization of `subgraphEdgeFinset` via `e.out`. -/
theorem mem_subgraphEdgeFinset_iff_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M' : Subgraph G) (e : Sym2 V) :
    e ∈ subgraphEdgeFinset M' ↔ M'.Adj e.out.1 e.out.2 := by
  have heq : s(e.out.1, e.out.2) = e := Quot.out_eq e
  rw [mem_subgraphEdgeFinset]
  conv_lhs => rw [← heq]
  exact Subgraph.mem_edgeSet

/-- Per-edge rounding error `E_{u,v}` in one round of `standardStep` using `u = e.out.1`,
`v = e.out.2`. -/
noncomputable def stdEdgeErr {V : Type*} {G : SimpleGraph V} (M' : Subgraph G)
    (hM' : M'.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) (e : Sym2 V) : ℝ :=
  (standardStep M' hM' coin x e.out.1 : ℝ) - ((x e.out.1 : ℝ) + (x e.out.2 : ℝ)) / 2

/-- Definitional unfolding of `stdEdgeErr`. -/
theorem stdEdgeErr_def {V : Type*} {G : SimpleGraph V} (M' : Subgraph G)
    (hM' : M'.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) (e : Sym2 V) :
    stdEdgeErr M' hM' coin x e =
      (standardStep M' hM' coin x e.out.1 : ℝ) - ((x e.out.1 : ℝ) + (x e.out.2 : ℝ)) / 2 := by
  rfl

private lemma standardStep_adj_cases {V : Type*} {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) {u v : V} (huv : M'.Adj u v) :
    (standardStep M' hM' coin x u + standardStep M' hM' coin x v = x u + x v) ∧
      |(standardStep M' hM' coin x u : ℝ) - ((x u : ℝ) + (x v : ℝ)) / 2| ≤ 1 / 2 ∧
      ((standardStep M' hM' coin x u : ℝ) - ((x u : ℝ) + (x v : ℝ)) / 2 =
        ((standardStep M' hM' (fun _ ↦ true) x u : ℝ) - ((x u : ℝ) + (x v : ℝ)) / 2) *
          (if coin s(u, v) then (1 : ℝ) else -1)) := by
  rw [standardStep_of_adj hM' coin x huv, standardStep_of_adj hM' coin x huv.symm,
    standardStep_of_adj hM' (fun _ ↦ true) x huv, Sym2.eq_swap (a := v) (b := u)]
  rcases Nat.even_or_odd (x u + x v) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsum : x u + x v = 2 * k := by omega
    have hdiv1 : (x u + x v) / 2 = k := by omega
    have hdiv2 : (x u + x v + 1) / 2 = k := by omega
    have hdiv3 : (x v + x u) / 2 = k := by omega
    have hdiv4 : (x v + x u + 1) / 2 = k := by omega
    have hcast : ((x u : ℝ) + (x v : ℝ)) / 2 = (k : ℝ) := by
      rw [← Nat.cast_add, hsum]
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> simp [hdiv1, hdiv2, hcast]
    · split_ifs <;> simp [hdiv1, hdiv2, hcast]
  · have hne : x u ≠ x v := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ x v ≤ x u := by omega
      have h2 : x u ≤ x v := by omega
      simp only [h1, h2, ↓reduceIte]
      have hcast : ((x u : ℝ) + (x v : ℝ)) / 2 = (k : ℝ) + 1 / 2 := by
        rw [show (x u : ℝ) + (x v : ℝ) = ((x u + x v : ℕ) : ℝ) by push_cast; rfl, hk]
        push_cast; ring
      cases hc : coin s(u, v) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hcast,
          show (x u + x v) / 2 = k by omega, show (x u + x v + 1) / 2 = k + 1 by omega,
          show (x v + x u) / 2 = k by omega, show (x v + x u + 1) / 2 = k + 1 by omega] <;>
        refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> norm_num
    · have h1 : x v ≤ x u := by omega
      have h2 : ¬ x u ≤ x v := by omega
      simp only [h1, h2, ↓reduceIte]
      have hcast : ((x u : ℝ) + (x v : ℝ)) / 2 = (k : ℝ) + 1 / 2 := by
        rw [show (x u : ℝ) + (x v : ℝ) = ((x u + x v : ℕ) : ℝ) by push_cast; rfl, hk]
        push_cast; ring
      cases hc : coin s(u, v) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hcast,
          show (x u + x v) / 2 = k by omega, show (x u + x v + 1) / 2 = k + 1 by omega,
          show (x v + x u) / 2 = k by omega, show (x v + x u + 1) / 2 = k + 1 by omega] <;>
        refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> norm_num

/-- Each per-edge rounding error has absolute value at most `1 / 2`. -/
theorem abs_stdEdgeErr_le {V : Type*} {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) {e : Sym2 V}
    (he : M'.Adj e.out.1 e.out.2) : |stdEdgeErr M' hM' coin x e| ≤ 1 / 2 := by
  rw [stdEdgeErr_def]
  exact (standardStep_adj_cases hM' coin x he).2.1

/-- Explicit factorization of `stdEdgeErr` via the `coin = fun _ ↦ true` coefficient. -/
theorem stdEdgeErr_eq_true_mul {V : Type*} {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) {e : Sym2 V}
    (he : M'.Adj e.out.1 e.out.2) :
    stdEdgeErr M' hM' coin x e =
      stdEdgeErr M' hM' (fun _ ↦ true) x e * (if coin e then (1 : ℝ) else -1) := by
  rw [stdEdgeErr_def, stdEdgeErr_def]
  have h := (standardStep_adj_cases hM' coin x he).2.2
  have heq : s(e.out.1, e.out.2) = e := Quot.out_eq e
  rwa [heq] at h

/-- Factorization of `stdEdgeErr` into a coin-independent coefficient of magnitude `≤ 1 / 2`
times the Rademacher sign `(if coin e then 1 else -1)`. -/
theorem stdEdgeErr_factor {V : Type*} {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) (x : V → ℕ) {e : Sym2 V} (he : M'.Adj e.out.1 e.out.2) :
    ∃ c : ℝ, |c| ≤ 1 / 2 ∧
      ∀ coin : Sym2 V → Bool, stdEdgeErr M' hM' coin x e = c * (if coin e then (1 : ℝ) else -1) :=
  ⟨stdEdgeErr M' hM' (fun _ ↦ true) x e, abs_stdEdgeErr_le hM' _ x he,
    fun coin ↦ stdEdgeErr_eq_true_mul hM' coin x he⟩

private lemma vecMul_balancingMatrix_eq_avg {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M' : Subgraph G} (hM' : M'.IsMatching) (f : V → ℝ) {w v : V} (hwv : M'.Adj w v) :
    (f ᵥ* balancingMatrix M') w = (f w + f v) / 2 := by
  classical
  have hw : w ∈ M'.support := (Subgraph.mem_support M').mpr ⟨v, hwv⟩
  have hne : v ≠ w := (M'.adj_sub hwv).ne.symm
  have huniq : ∀ y, M'.Adj w y → y = v :=
    fun y hy ↦ (matching_partner_exists_unique hM' hw).unique hy hwv
  have hsum : ∑ u : V, f u * balancingMatrix M' u w =
      f w * balancingMatrix M' w w + f v * balancingMatrix M' v w := by
    rw [← Finset.add_sum_erase _ _ (mem_univ w),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ v⟩),
      Finset.sum_eq_zero fun y hy ↦ by
        have hyw : y ≠ w := (mem_erase.mp (mem_erase.mp hy).2).1
        have hnot : ¬M'.Adj y w := fun h ↦ (mem_erase.mp hy).1 (huniq y h.symm)
        rw [balancingMatrix_of_ne_of_not_adj hyw hnot, mul_zero],
      add_zero]
  simp only [Matrix.vecMul, dotProduct]
  rw [hsum, balancingMatrix_self_of_mem hw, balancingMatrix_of_adj hwv.symm]; ring

private lemma vecMul_balancingMatrix_eq_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M' : Subgraph G} (f : V → ℝ) {w : V} (hw : w ∉ M'.support) :
    (f ᵥ* balancingMatrix M') w = f w := by
  classical
  have hsum : ∑ u : V, f u * balancingMatrix M' u w = f w * balancingMatrix M' w w :=
    Finset.sum_eq_single w (fun y _ hyw ↦ by
      have hnot : ¬M'.Adj y w := fun h ↦ hw ((Subgraph.mem_support M').mpr ⟨y, h.symm⟩)
      rw [balancingMatrix_of_ne_of_not_adj hyw hnot, mul_zero]) (by simp)
  simp only [Matrix.vecMul, dotProduct]
  rw [hsum, balancingMatrix_self_of_not_mem hw, mul_one]

/-- One-round discrete-vs-continuous difference decomposition across the edges of `M'`. -/
theorem standardStep_sub_vecMul_balancingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M' : Subgraph G) (hM' : M'.IsMatching) (coin : Sym2 V → Bool)
    (x : V → ℕ) (w : V) :
    (standardStep M' hM' coin x w : ℝ) - ((fun u ↦ (x u : ℝ)) ᵥ* balancingMatrix M') w =
      ∑ e ∈ subgraphEdgeFinset M', stdEdgeErr M' hM' coin x e *
        ((if w = e.out.1 then (1 : ℝ) else 0) - (if w = e.out.2 then 1 else 0)) := by
  by_cases hw : w ∈ M'.support
  · obtain ⟨v, hwv, huniq⟩ := matching_partner_exists_unique hM' hw
    have hne : w ≠ v := (M'.adj_sub hwv).ne
    have hmem : s(w, v) ∈ subgraphEdgeFinset M' :=
      (mem_subgraphEdgeFinset M' _).mpr (Subgraph.mem_edgeSet.mpr hwv)
    have hsingle : ∑ e ∈ subgraphEdgeFinset M', stdEdgeErr M' hM' coin x e *
        ((if w = e.out.1 then (1 : ℝ) else 0) - (if w = e.out.2 then 1 else 0)) =
        stdEdgeErr M' hM' coin x s(w, v) *
          ((if w = s(w, v).out.1 then (1 : ℝ) else 0) -
            (if w = s(w, v).out.2 then 1 else 0)) := by
      refine Finset.sum_eq_single s(w, v) (fun e he hne_e ↦ ?_) (fun h ↦ absurd hmem h)
      have hadj : M'.Adj e.out.1 e.out.2 := (mem_subgraphEdgeFinset_iff_adj M' e).mp he
      have heq : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hw1 : w ≠ e.out.1 := by
        intro hw_eq
        have h2 : e.out.2 = v := huniq e.out.2 (hw_eq ▸ hadj)
        exact hne_e (heq.symm.trans (by rw [← hw_eq, h2]))
      have hw2 : w ≠ e.out.2 := by
        intro hw_eq
        have h2 : e.out.1 = v := huniq e.out.1 (hw_eq ▸ hadj.symm)
        exact hne_e (heq.symm.trans (by rw [← hw_eq, h2, Sym2.eq_swap]))
      simp [hw1, hw2]
    rw [hsingle, vecMul_balancingMatrix_eq_avg hM' _ hwv]
    have hout : (s(w, v).out.1 = w ∧ s(w, v).out.2 = v) ∨
        (s(w, v).out.1 = v ∧ s(w, v).out.2 = w) :=
      Sym2.eq_iff.mp (Quot.out_eq s(w, v))
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [stdEdgeErr_def, h1, h2, ↓reduceIte, hne, sub_zero, mul_one]
    · simp only [stdEdgeErr_def, h1, h2, hne, ↓reduceIte, zero_sub, mul_neg, mul_one]
      have hcon := (standardStep_adj_cases hM' coin x hwv).1
      have hcon_r : (standardStep M' hM' coin x w : ℝ) + (standardStep M' hM' coin x v : ℝ) =
          (x w : ℝ) + (x v : ℝ) := by exact_mod_cast hcon
      linarith
  · rw [standardStep_of_not_mem hM' coin x hw, vecMul_balancingMatrix_eq_self _ hw, sub_self]
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hadj : M'.Adj e.out.1 e.out.2 := (mem_subgraphEdgeFinset_iff_adj M' e).mp he
    have hw1 : w ≠ e.out.1 := fun h ↦ hw (h ▸ (Subgraph.mem_support M').mpr ⟨e.out.2, hadj⟩)
    have hw2 : w ≠ e.out.2 := fun h ↦ hw (h ▸ (Subgraph.mem_support M').mpr ⟨e.out.1, hadj.symm⟩)
    simp [hw1, hw2]

/-- Multi-round discrete-vs-continuous decomposition. -/
theorem standardRun_sub_vecMul_matrixProd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) (t : ℕ) (w : V) :
    (standardRun M hM coins x₀ t w : ℝ) -
      ((fun u ↦ (x₀ u : ℝ)) ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) w =
      ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
        stdEdgeErr (M s) (hM s) (coins s) (standardRun M hM coins x₀ (s - 1)) e *
          (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.1 w -
           matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.2 w) := by
  induction t generalizing w with
  | zero =>
    rw [standardRun_zero, matrixProd_of_lt _ (by omega : 0 < 1), Matrix.vecMul_one, sub_self]
    simp
  | succ t ih =>
    have hsplit : (standardRun M hM coins x₀ (t + 1) w : ℝ) -
        ((fun u ↦ (x₀ u : ℝ)) ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 (t + 1)) w =
        ((standardRun M hM coins x₀ (t + 1) w : ℝ) -
          ((fun u ↦ (standardRun M hM coins x₀ t u : ℝ)) ᵥ*
            balancingMatrix (M (t + 1))) w) +
          ∑ u : V, ((standardRun M hM coins x₀ t u : ℝ) -
            ((fun u' ↦ (x₀ u' : ℝ)) ᵥ*
              matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) u) *
            balancingMatrix (M (t + 1)) u w := by
      rw [matrixProd_succ_right (fun s ↦ balancingMatrix (M s)) (by omega : 1 ≤ t + 1),
        ← Matrix.vecMul_vecMul]
      simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
      ring
    have hlast : (standardRun M hM coins x₀ (t + 1) w : ℝ) -
        ((fun u ↦ (standardRun M hM coins x₀ t u : ℝ)) ᵥ*
          balancingMatrix (M (t + 1))) w =
        ∑ e ∈ subgraphEdgeFinset (M (t + 1)),
          stdEdgeErr (M (t + 1)) (hM (t + 1)) (coins (t + 1))
            (standardRun M hM coins x₀ t) e *
            (matrixProd (fun r ↦ balancingMatrix (M r)) (t + 2) (t + 1) e.out.1 w -
             matrixProd (fun r ↦ balancingMatrix (M r)) (t + 2) (t + 1) e.out.2 w) := by
      rw [standardRun_succ]
      have hstep := standardStep_sub_vecMul_balancingMatrix (M (t + 1)) (hM (t + 1))
        (coins (t + 1)) (standardRun M hM coins x₀ t) w
      have hP : matrixProd (fun r ↦ balancingMatrix (M r)) (t + 2) (t + 1) = 1 :=
        matrixProd_of_lt _ (by omega : t + 1 < t + 2)
      refine hstep.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
      simp only [hP, Matrix.one_apply, eq_comm (a := w)]
    have hprev : ∑ u : V, ((standardRun M hM coins x₀ t u : ℝ) -
          ((fun u' ↦ (x₀ u' : ℝ)) ᵥ*
            matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) u) *
          balancingMatrix (M (t + 1)) u w =
        ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
          stdEdgeErr (M s) (hM s) (coins s) (standardRun M hM coins x₀ (s - 1)) e *
            (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) (t + 1) e.out.1 w -
             matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) (t + 1) e.out.2 w) := by
      calc ∑ u : V, ((standardRun M hM coins x₀ t u : ℝ) -
            ((fun u' ↦ (x₀ u' : ℝ)) ᵥ*
              matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) u) *
            balancingMatrix (M (t + 1)) u w
          = ∑ u : V, (∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
              stdEdgeErr (M s) (hM s) (coins s) (standardRun M hM coins x₀ (s - 1)) e *
                (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.1 u -
                 matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t e.out.2 u)) *
              balancingMatrix (M (t + 1)) u w :=
            Finset.sum_congr rfl fun u _ ↦ by rw [ih u]
        _ = ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
              stdEdgeErr (M s) (hM s) (coins s) (standardRun M hM coins x₀ (s - 1)) e *
                (matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) (t + 1) e.out.1 w -
                 matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) (t + 1) e.out.2 w) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hsm : s + 1 ≤ t + 1 := by
              have := (Finset.mem_Icc.mp hs).2; omega
            have hprod : matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) (t + 1) =
                matrixProd (fun r ↦ balancingMatrix (M r)) (s + 1) t *
                  balancingMatrix (M (t + 1)) :=
              matrixProd_succ_right _ hsm
            simp_rw [hprod, Matrix.mul_apply, mul_assoc, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 2
            ext u
            ring
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, hlast, hprev, hIcc, Finset.sum_insert (by simp)]
    simp

end DiscreteVsContinuousError

section MartingaleConcentration

/-- Measurability of a coordinate `standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w`. -/
theorem measurable_standardRun_coord {V Ω : Type*} [Finite V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ s, (M s).IsMatching) (sCoins : ℕ → Sym2 V → Ω → Bool)
    (hs_meas : ∀ s e, Measurable (sCoins s e)) (x₀ : V → ℕ) (t : ℕ) (w : V) :
    Measurable fun ω ↦ standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w := by
  classical
  let coinMap : Ω → (Fin t × Sym2 V → Bool) := fun ω p ↦ sCoins (p.1.1 + 1) p.2 ω
  have hcm : Measurable coinMap := measurable_pi_iff.2 fun p ↦ hs_meas (p.1.1 + 1) p.2
  let eval (f : Fin t × Sym2 V → Bool) : ℕ :=
    standardRun M hM (fun s e ↦ if hs : 1 ≤ s ∧ s ≤ t then f (⟨s - 1, by omega⟩, e) else false)
      x₀ t w
  have heq : (fun ω ↦ standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t w) = eval ∘ coinMap := by
    ext ω
    exact congrFun (standardRun_congr_pos x₀ (fun _ _ _ ↦ rfl) fun s hs1 hst ↦ by
      ext e; simp [coinMap, hs1, hst, show s - 1 + 1 = s by omega]) w
  have heval : Measurable eval := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [heq]
  exact heval.comp hcm

private lemma bool_rademacher_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Bool} (hm : Measurable f)
    (hf : P.real {ω | f ω = true} = 1 / 2) :
    ∫ ω, (if f ω then (1 : ℝ) else -1) ∂P = 0 := by
  have hf_false : P.real {ω | f ω = false} = 1 / 2 := by
    rw [show {ω | f ω = false} = (f ⁻¹' {true})ᶜ by ext; simp,
      measureReal_compl (hm (MeasurableSet.singleton true)), probReal_univ]
    change 1 - P.real {ω | f ω = true} = 1 / 2; rw [hf]; norm_num
  have hsplit : (fun ω ↦ if f ω then (1 : ℝ) else -1) =
      fun ω ↦ (f ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω +
        (f ⁻¹' {false}).indicator (fun _ ↦ (-1 : ℝ)) ω := by
    ext ω; cases h : f ω <;> simp [h]
  rw [hsplit, integral_add
      ((integrable_const _).indicator (hm (MeasurableSet.singleton true)))
      ((integrable_const _).indicator (hm (MeasurableSet.singleton false))),
    integral_indicator_const _ (hm (MeasurableSet.singleton true)),
    integral_indicator_const _ (hm (MeasurableSet.singleton false)),
    smul_eq_mul, smul_eq_mul]
  change P.real {ω | f ω = true} * 1 + P.real {ω | f ω = false} * -1 = 0
  rw [hf, hf_false]
  norm_num

private lemma ss12Chernoff_empty_card {V Ω : Type*} [Fintype V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) (x₀ : V → ℕ) (t : ℕ) (g : ℕ → Sym2 V → ℝ)
    (hK0 : Fintype.card (Sym2 V) = 0) (ω : Ω) :
    ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
      stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
        (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e = 0 := by
  have hempty : IsEmpty (Sym2 V) := Fintype.card_eq_zero_iff.mp hK0
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun e _ ↦ hempty.elim e

private lemma ss12Chernoff_filtration_aux {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t : ℕ) (g : ℕ → Sym2 V → ℝ) (hK : 0 < Fintype.card (Sym2 V)) :
    let K := Fintype.card (Sym2 V)
    let eIdx : Sym2 V ≃ Fin K := Fintype.equivFin (Sym2 V)
    let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
      { seq := fun m ↦ ⨆ (p : {p : ℕ × Sym2 V // 1 ≤ p.1 ∧ (p.1 - 1) * K + (eIdx p.2).1 < m}),
          MeasurableSpace.comap (sCoins p.1.1 p.1.2) inferInstance
        mono' := fun _m₁ _m₂ hm ↦ iSup_le fun p ↦
          le_iSup_of_le ⟨p.1, p.2.1, p.2.2.trans_le hm⟩ le_rfl
        le' := fun _ ↦ iSup_le fun p ↦ (hs_meas p.1.1 p.1.2).comap_le }
    let D : ℕ → Ω → ℝ := fun m ω ↦
      let s := m / K + 1
      let e := eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩
      if e ∈ subgraphEdgeFinset (M s) then
        stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
          (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e
      else 0
    let c : ℕ → ℝ := fun m ↦
      let s := m / K + 1
      let e := eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩
      if e ∈ subgraphEdgeFinset (M s) then (1 / 2 : ℝ) * |g s e| else 0
    (∀ ω, ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
        stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
          (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e =
        ∑ m ∈ Finset.range (t * K), D m ω) ∧
      (∑ m ∈ Finset.range (t * K), c m ^ 2 =
        (1 / 4 : ℝ) * ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2) ∧
      (∀ m, StronglyMeasurable[ℱ (m + 1)] (D m)) ∧
      (∀ m, 0 ≤ c m) ∧
      (∀ m, ∀ᵐ ω ∂P, |D m ω| ≤ c m) ∧
      (∀ m, P[D m | ℱ m] =ᵐ[P] 0) ∧
      (∀ m, Integrable (D m) P) ∧
      (∀ m, ∫ ω, D m ω ∂P = 0) := by
  classical
  intro K eIdx ℱ D c
  let idxEquiv : Fin t × Sym2 V ≃ Fin (t * K) :=
    (Equiv.prodCongr (Equiv.refl (Fin t)) eIdx).trans finProdFinEquiv
  have hsum_eq (F : ℕ → Sym2 V → ℝ) :
      (∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), F s e) =
        ∑ m ∈ Finset.range (t * K),
          let s := m / K + 1
          let e := eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩
          if e ∈ subgraphEdgeFinset (M s) then F s e else 0 := by
    have h1 : (∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), F s e) =
        ∑ s : Fin t, ∑ e : Sym2 V,
          if e ∈ subgraphEdgeFinset (M (s.1 + 1)) then F (s.1 + 1) e else 0 := by
      have hIcc : Finset.Icc 1 t = (Finset.univ : Finset (Fin t)).image (fun s ↦ s.1 + 1) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨s - 1, by omega⟩, by dsimp; omega⟩,
          by rintro ⟨⟨j, hj⟩, rfl⟩; dsimp; omega⟩
      rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      symm
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, ← Fintype.sum_prod_type', Fintype.sum_equiv idxEquiv _
      (fun m : Fin (t * K) ↦
        let s := m.1 / K + 1
        let e := eIdx.symm ⟨m.1 % K, Nat.mod_lt m.1 hK⟩
        if e ∈ subgraphEdgeFinset (M s) then F s e else 0)
      fun ⟨s, e⟩ ↦ ?_]
    · rw [Fin.sum_univ_eq_sum_range (n := t * K) (fun m ↦
        let s := m / K + 1
        let e := eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩
        if e ∈ subgraphEdgeFinset (M s) then F s e else 0)]
    · have hm : (idxEquiv (s, e)).1 = (eIdx e).1 + K * s.1 := rfl
      have hdiv : ((eIdx e).1 + K * s.1) / K = s.1 := by
        rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (eIdx e).isLt, zero_add]
      have hmod : ((eIdx e).1 + K * s.1) % K = (eIdx e).1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eIdx e).isLt]
      have he_eq : eIdx.symm ⟨((eIdx e).1 + K * s.1) % K, Nat.mod_lt _ hK⟩ = e := by
        rw [show (⟨((eIdx e).1 + K * s.1) % K, Nat.mod_lt _ hK⟩ : Fin K) = eIdx e from
          Fin.ext hmod, Equiv.symm_apply_apply]
      dsimp only
      rw [hm, hdiv]
      simp_rw [he_eq]
  have hc_sq : ∑ m ∈ Finset.range (t * K), c m ^ 2 =
      (1 / 4 : ℝ) * ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2 := by
    have hpt (s) (e) : (if e ∈ subgraphEdgeFinset (M s) then ((1 / 2 : ℝ) * |g s e|) else 0) ^ 2 =
        if e ∈ subgraphEdgeFinset (M s) then (1 / 4 : ℝ) * g s e ^ 2 else 0 := by
      split_ifs
      · rw [mul_pow, sq_abs]; ring
      · simp
    simp only [c, hpt, ← hsum_eq (fun s e ↦ (1 / 4 : ℝ) * g s e ^ 2), ← Finset.mul_sum]
  have hdecomp (m : ℕ) :
      let s := m / K + 1
      let e := eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩
      let A : Ω → ℝ := fun ω ↦
        if e ∈ subgraphEdgeFinset (M s) then
          stdEdgeErr (M s) (hM s) (fun _ ↦ true)
            (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e
        else 0
      let B : Ω → ℝ := fun ω ↦ if sCoins s e ω then (1 : ℝ) else -1
      (∀ ω, D m ω = A ω * B ω) ∧
        StronglyMeasurable[ℱ m] A ∧
        StronglyMeasurable[ℱ (m + 1)] B ∧
        (∀ ω, |A ω| ≤ c m) ∧
        (∀ ω, |B ω| = 1) ∧
        P[B | ℱ m] =ᵐ[P] 0 := by
    intro s e A B
    have hAm : StronglyMeasurable[ℱ m] A := by
      let coinMap : Ω → (Fin (s - 1) × Sym2 V → Bool) := fun ω p ↦ sCoins (p.1.1 + 1) p.2 ω
      let eval (f : Fin (s - 1) × Sym2 V → Bool) : ℝ :=
        if e ∈ subgraphEdgeFinset (M s) then
          stdEdgeErr (M s) (hM s) (fun _ ↦ true)
            (standardRun M hM (fun r e' ↦
              if hr : 1 ≤ r ∧ r ≤ s - 1 then f (⟨r - 1, by omega⟩, e') else false)
              x₀ (s - 1)) e * g s e
        else 0
      have hA_eq : A = eval ∘ coinMap := by
        ext ω
        simp only [Function.comp_apply, A, eval]
        split_ifs
        · have hr := standardRun_congr_pos (M₁ := M) (M₂ := M) (hM₁ := hM) (hM₂ := hM)
            x₀ (fun _ _ _ ↦ rfl) (t := s - 1)
            (c₁ := fun r e' ↦ sCoins r e' ω)
            (c₂ := fun r e' ↦
              if hr : 1 ≤ r ∧ r ≤ s - 1 then coinMap ω (⟨r - 1, by omega⟩, e') else false)
            fun r hr1 hrs ↦ by
              ext e'
              simp only [coinMap, hr1, hrs, and_self, ↓reduceDIte, Nat.sub_add_cancel hr1]
          rw [hr]
        · rfl
      have hcm : @Measurable Ω (Fin (s - 1) × Sym2 V → Bool) (ℱ m) inferInstance coinMap := by
        rw [@measurable_pi_iff Ω (Fin (s - 1) × Sym2 V) (fun _ ↦ Bool) (ℱ m)]
        intro p
        have hp_lt : (p.1.1 + 1 - 1) * K + (eIdx p.2).1 < m := by
          have hdiv := Nat.div_add_mod m K
          have h1 : p.1.1 * K + (eIdx p.2).1 < (p.1.1 + 1) * K := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (eIdx p.2).isLt _
          have h2 : (p.1.1 + 1) * K ≤ (m / K) * K := Nat.mul_le_mul_right K p.1.isLt
          have h3 : (m / K) * K ≤ m := by rw [Nat.mul_comm]; omega
          simp only [Nat.add_sub_cancel]
          omega
        have hle : MeasurableSpace.comap (sCoins (p.1.1 + 1) p.2) inferInstance ≤ ℱ m :=
          le_iSup (fun (q : {q : ℕ × Sym2 V // 1 ≤ q.1 ∧ (q.1 - 1) * K + (eIdx q.2).1 < m}) ↦
            MeasurableSpace.comap (sCoins q.1.1 q.1.2) inferInstance)
            ⟨(p.1.1 + 1, p.2), Nat.succ_pos _, hp_lt⟩
        exact (@measurable_iff_comap_le Ω Bool (ℱ m) inferInstance
          (fun ω ↦ coinMap ω p)).mpr hle
      have heval : Measurable eval := fun _ _ ↦ (Set.toFinite _).measurableSet
      rw [hA_eq]
      exact heval.stronglyMeasurable.comp_measurable hcm
    have hm_idx : (s - 1) * K + (eIdx e).1 = m := by
      simp only [s, e, Nat.add_sub_cancel, Equiv.apply_symm_apply]
      have := Nat.div_add_mod m K
      linarith
    have hBm : StronglyMeasurable[ℱ (m + 1)] B := by
      have hm_lt : (s - 1) * K + (eIdx e).1 < m + 1 := by
        rw [hm_idx]; exact Nat.lt_succ_self m
      have hle : MeasurableSpace.comap (sCoins s e) inferInstance ≤ ℱ (m + 1) :=
        le_iSup (fun (q : {q : ℕ × Sym2 V // 1 ≤ q.1 ∧ (q.1 - 1) * K + (eIdx q.2).1 < m + 1}) ↦
          MeasurableSpace.comap (sCoins q.1.1 q.1.2) inferInstance)
          ⟨(s, e), Nat.succ_pos _, hm_lt⟩
      have hcm : @Measurable Ω Bool (ℱ (m + 1)) inferInstance (sCoins s e) :=
        measurable_iff_comap_le.mpr hle
      have hBool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
        fun _ _ ↦ (Set.toFinite _).measurableSet
      exact hBool.stronglyMeasurable.comp_measurable hcm
    have hB_m1 : StronglyMeasurable[MeasurableSpace.comap (sCoins s e) inferInstance] B := by
      have hBool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
        fun _ _ ↦ (Set.toFinite _).measurableSet
      exact hBool.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    have hInd_B : Indep (MeasurableSpace.comap (sCoins s e) inferInstance) (ℱ m) P := by
      let S₁ : Set (ℕ × Sym2 V) := {(s, e)}
      let S₂ : Set (ℕ × Sym2 V) := {p | 1 ≤ p.1 ∧ (p.1 - 1) * K + (eIdx p.2).1 < m}
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_singleton_left.mpr fun hp ↦ by
        have hp2 := hp.2
        rw [hm_idx] at hp2
        exact lt_irrefl m hp2
      have hind_set := hs_ind.indepFun_set S₁ S₂ hdisj fun p ↦ hs_meas p.1 p.2
      refine indep_of_indep_of_le hind_set ?_ ?_
      · rw [show sCoins s e = (fun f : S₁ → Bool ↦ f ⟨(s, e), rfl⟩) ∘
            (fun ω (p : S₁) ↦ sCoins p.1.1 p.1.2 ω) from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
      · refine iSup_le fun p ↦ ?_
        rw [show sCoins p.1.1 p.1.2 = (fun f : S₂ → Bool ↦ f ⟨p.1, p.2⟩) ∘
            (fun ω (q : S₂) ↦ sCoins q.1.1 q.1.2 ω) from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    have hcondB : P[B | ℱ m] =ᵐ[P] 0 := by
      have hce := condExp_indep_eq (hs_meas s e).comap_le (ℱ.le m) hB_m1 hInd_B
      have hint0 : ∫ ω, B ω ∂P = 0 := bool_rademacher_integral_eq_zero (hs_meas s e) (hs_fair s e)
      filter_upwards [hce] with ω hω
      simpa [hint0] using hω
    refine ⟨fun ω ↦ ?_, hAm, hBm, fun ω ↦ ?_, fun ω ↦ ?_, hcondB⟩
    · dsimp only [D, A, B, s, e]
      by_cases he : eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩ ∈ subgraphEdgeFinset (M (m / K + 1))
      · have hadj : (M (m / K + 1)).Adj (eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩).out.1
            (eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩).out.2 :=
          (mem_subgraphEdgeFinset_iff_adj (M (m / K + 1)) _).mp he
        simp only [he, ↓reduceIte, Nat.add_sub_cancel]
        rw [stdEdgeErr_eq_true_mul (hM (m / K + 1)) _ _ hadj]
        ring
      · simp only [he, ↓reduceIte, zero_mul]
    · dsimp only [A, c]
      split_ifs with he
      · have hadj : (M s).Adj e.out.1 e.out.2 := (mem_subgraphEdgeFinset_iff_adj (M s) e).mp he
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_stdEdgeErr_le (hM s) _ _ hadj) (abs_nonneg _)
      · simp
    · dsimp only [B]; split_ifs <;> norm_num
  have hD_adapted : ∀ m, StronglyMeasurable[ℱ (m + 1)] (D m) := fun m ↦ by
    obtain ⟨hAB, hAm, hBm, _, _, _⟩ := hdecomp m
    rw [show D m = fun ω ↦ _ from funext hAB]
    exact (hAm.mono (ℱ.mono m.le_succ)).mul hBm
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ by
    dsimp only [c]; split_ifs <;> positivity
  have hD_bound : ∀ m, ∀ᵐ ω ∂P, |D m ω| ≤ c m := fun m ↦
    Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨hAB, _, _, hA_bdd, hB_eq, _⟩ := hdecomp m
      rw [hAB ω, abs_mul, hB_eq ω, mul_one]
      exact hA_bdd ω
  have hD_int : ∀ m, Integrable (D m) P := fun m ↦
    Integrable.of_bound ((hD_adapted m).mono (ℱ.le (m + 1))).aestronglyMeasurable (c m)
      (hD_bound m)
  have hD_mart : ∀ m, P[D m | ℱ m] =ᵐ[P] 0 := fun m ↦ by
    obtain ⟨hAB, hAm, _, hA_bdd, hB_eq, hcondB⟩ := hdecomp m
    have hB_int : Integrable (fun ω ↦ if sCoins (m / K + 1)
        (eIdx.symm ⟨m % K, Nat.mod_lt m hK⟩) ω then (1 : ℝ) else -1) P := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, hB_eq ω])
      exact ((hdecomp m).2.2.1.mono (ℱ.le (m + 1))).aestronglyMeasurable
    have hpull := condExp_mul_known hAm
      (by simpa [funext hAB] using hD_int m) hB_int
    filter_upwards [hpull, hcondB] with ω h1 h2
    change P[D m | ℱ m] ω = 0
    rw [show D m = fun ω' ↦ _ from funext hAB, h1, h2]
    simp
  have hD_zero : ∀ m, ∫ ω, D m ω ∂P = 0 := fun m ↦ by
    rw [← integral_condExp (ℱ.le m), integral_congr_ae (hD_mart m)]
    simp
  exact ⟨fun ω ↦ hsum_eq (fun s e ↦ stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
      (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e),
    hc_sq, hD_adapted, hc_nonneg, hD_bound, hD_mart, hD_int, hD_zero⟩

private lemma sum_integrable_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ m, Integrable (f m) P) (S : Finset ℕ) :
    Integrable (fun ω ↦ ∑ m ∈ S, f m ω) P := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma integral_sum_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ m, Integrable (f m) P) (S : Finset ℕ) :
    (∫ ω, (∑ m ∈ S, f m ω) ∂P) = ∑ m ∈ S, ∫ ω, f m ω ∂P := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a) (sum_integrable_of_integrable f hf S), ih]

/-- Expectation of the weighted sum of rounding errors is `0`. -/
theorem ss12Chernoff_integral_eq_zero {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t : ℕ) (g : ℕ → Sym2 V → ℝ) :
    ∫ ω, (∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
      stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
        (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e) ∂P = 0 := by
  classical
  by_cases hK : Fintype.card (Sym2 V) = 0
  · simp [ss12Chernoff_empty_card M hM sCoins x₀ t g hK]
  · obtain ⟨hZ_eq, _, _, _, _, _, hD_int, hD_zero⟩ := ss12Chernoff_filtration_aux M hM sCoins
      hs_meas hs_fair hs_ind x₀ t g (Nat.pos_of_ne_zero hK)
    simp_rw [hZ_eq]
    rw [integral_sum_of_integrable _ hD_int]
    exact Finset.sum_eq_zero fun m _ ↦ hD_zero m

/-- Azuma–Hoeffding bound for arbitrary weighted sums of per-edge rounding errors. -/
theorem ss12Chernoff {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t : ℕ) (g : ℕ → Sym2 V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
      stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
        (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ∑ s ∈ Finset.Icc 1 t,
        ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2)) := by
  classical
  by_cases hK : Fintype.card (Sym2 V) = 0
  · have hempty : IsEmpty (Sym2 V) := Fintype.card_eq_zero_iff.mp hK
    have hZ0 : ∀ ω, ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s),
        stdEdgeErr (M s) (hM s) (fun e' ↦ sCoins s e' ω)
          (standardRun M hM (fun r e' ↦ sCoins r e' ω) x₀ (s - 1)) e * g s e = 0 :=
      ss12Chernoff_empty_card M hM sCoins x₀ t g hK
    have hg0 : ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun e _ ↦ hempty.elim e
    simp_rw [hZ0, hg0]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp [probReal_univ]
    · have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      simp [abs_zero, not_le.mpr hδp]
  · obtain ⟨hZ_eq, hc_sq, hD_adapted, hc_nonneg, hD_bound, hD_mart, _⟩ :=
      ss12Chernoff_filtration_aux M hM sCoins hs_meas hs_fair hs_ind x₀ t g
        (Nat.pos_of_ne_zero hK)
    have haz := azuma_hoeffding_diff_abs_ge_le hD_adapted hc_nonneg hD_bound hD_mart
      (t * Fintype.card (Sym2 V)) hδ
    simp_rw [← hZ_eq] at haz
    refine haz.trans ?_
    rw [hc_sq]
    set S := ∑ s ∈ Finset.Icc 1 t, ∑ e ∈ subgraphEdgeFinset (M s), g s e ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hS with hS0 | hSp
    · simp [← hS0]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hle : 2 * ((1 / 4 : ℝ) * S) ≤ 2 * S := by linarith
      exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hle

end MartingaleConcentration

end Papers.arxiv_2510_15473
