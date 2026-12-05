module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11595.ForwardSubtreePoles
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Density of Subtree Poles on `(-∞, -1]` (`arXiv:2512.11595`)

Formalizes Lemma 2.10, Lemma 2.11 (`\label{lem: b is one only once}`), Theorem 1.2
(`\label{th:dense}`), and the concrete irrational finite-expansion example
`[6, 2]_{1 + √14 / 2} = 1 / 3` (`FirstDraft.tex:420`) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`), proved
under standard Lean axioms.

## Main declarations

* `nextPoleDigit`: Optimal branch digit `b(w, α) = max 1 (1 - ⌊α + evalForwardTree α w⌋)`.
* `poleInInterval`, `add_evalForwardTree_poleInInterval`, `poleInInterval_nextPoleDigit_le`,
  `nextPoleDigit_pole_isGreatest`: Lemma 2.10 (`poleInInterval` solves
  `x + evalForwardTree x w₀ = -(N - 1)` and `nextPoleDigit` realizes the greatest pole `≤ α`).
* `two_le_nextPoleDigit_cons_false`, `wSeq`, `two_le_nextPoleDigit_wSeq`:
  Lemma 2.11 (`b_i ≥ 2` for all `i ≥ 2`, i.e., from `wSeq w₀ α 1` onward).
* `Iic_neg_one_subset_closure_subtree_poles`: Theorem 1.2 (`(-∞, -1]` lies in the closure of
  the poles of any subtree).
* `forwardBracket_six_two_sqrt_fourteen`: Verification that `1 + √14 / 2` is irrational and
  `[6, 2]_{1 + √14 / 2} = 1 / 3` with `(T_{1 + √14 / 2})^[2] (1 / 3) = 0`.
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial Filter Set
open scoped Topology

/-! ### Optimal digit selection (`\label{eqn: function b}`) -/

/-- Optimal digit `b(w, α) = max 1 (1 - ⌊α + evalForwardTree α w⌋)` selecting the closest
subtree pole to `α` from the left. -/
noncomputable def nextPoleDigit (w : List Bool) (α : ℝ) : ℕ :=
  Int.toNat (max 1 (1 - ⌊α + evalForwardTree α w⌋))

theorem nextPoleDigit_def :
    nextPoleDigit = fun w α ↦ Int.toNat (max 1 (1 - ⌊α + evalForwardTree α w⌋)) := by rfl

@[simp] theorem nextPoleDigit_apply (w : List Bool) (α : ℝ) :
    nextPoleDigit w α = Int.toNat (max 1 (1 - ⌊α + evalForwardTree α w⌋)) := by rfl

theorem one_le_nextPoleDigit (w : List Bool) (α : ℝ) : 1 ≤ nextPoleDigit w α := by
  rw [nextPoleDigit_apply]
  have h : (1 : ℤ) ≤ max 1 (1 - ⌊α + evalForwardTree α w⌋) := le_max_left _ _
  omega

theorem nextPoleDigit_eq_one_of_nonneg (w : List Bool) {α : ℝ}
    (h : 0 ≤ α + evalForwardTree α w) : nextPoleDigit w α = 1 := by
  have hfl : 0 ≤ ⌊α + evalForwardTree α w⌋ := Int.floor_nonneg.mpr h
  rw [nextPoleDigit_apply]
  omega

theorem nextPoleDigit_eq_one_sub_floor (w : List Bool) {α : ℝ}
    (h : α + evalForwardTree α w < 0) :
    (nextPoleDigit w α : ℤ) = 1 - ⌊α + evalForwardTree α w⌋ := by
  have hfl : ⌊α + evalForwardTree α w⌋ < 0 := Int.floor_lt.mpr (by simpa using h)
  rw [nextPoleDigit_apply]
  omega

theorem nextPoleDigit_cast_of_neg (w : List Bool) {α : ℝ}
    (h : α + evalForwardTree α w < 0) :
    (nextPoleDigit w α : ℝ) = 1 - (⌊α + evalForwardTree α w⌋ : ℝ) := by
  have hz := nextPoleDigit_eq_one_sub_floor w h
  exact_mod_cast hz

theorem two_le_nextPoleDigit_of_neg (w : List Bool) {α : ℝ}
    (h : α + evalForwardTree α w < 0) : 2 ≤ nextPoleDigit w α := by
  have hfl : ⌊α + evalForwardTree α w⌋ < 0 := Int.floor_lt.mpr (by simpa using h)
  have hz := nextPoleDigit_eq_one_sub_floor w h
  omega

theorem nextPoleDigit_eq_one_iff (w : List Bool) (α : ℝ) :
    nextPoleDigit w α = 1 ↔ 0 ≤ α + evalForwardTree α w := by
  constructor
  · intro h1
    by_contra hlt
    have h2 := two_le_nextPoleDigit_of_neg w (lt_of_not_ge hlt)
    omega
  · exact nextPoleDigit_eq_one_of_nonneg w

theorem two_le_nextPoleDigit_iff (w : List Bool) (α : ℝ) :
    2 ≤ nextPoleDigit w α ↔ α + evalForwardTree α w < 0 := by
  constructor
  · intro h2
    by_contra hge
    have h1 := nextPoleDigit_eq_one_of_nonneg w (le_of_not_gt hge)
    omega
  · exact two_le_nextPoleDigit_of_neg w

/-! ### Roots and poles along `false :: w` and `subtreeRightPath` -/

private theorem roots_eq_of_prod_X_sub_C {m : ℕ} {a b : Fin m → ℝ}
    (ha : StrictMono a) (hb : StrictMono b)
    (hprod : (∏ i : Fin m, (X - C (a i))) = ∏ i : Fin m, (X - C (b i))) : a = b := by
  refine eq_of_strictMono_range_eq ha hb fun x ↦ ?_
  have hev : (∏ i : Fin m, (X - C (a i))).eval x = 0 ↔
      (∏ i : Fin m, (X - C (b i))).eval x = 0 := by rw [hprod]
  simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using hev

theorem subtreeRightPath_one (w : List Bool) : subtreeRightPath w 1 = false :: w := by
  simp [subtreeRightPath_apply]

theorem subtreeRightPath_eq_append (w : List Bool) (N : ℕ) :
    subtreeRightPath w N = (List.replicate (N - 1) true ++ [false]) ++ w := by
  simp [subtreeRightPath_apply, List.append_assoc]

theorem natDegree_cons_false_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) :
    (forwardVertex (false :: w)).2.natDegree = (forwardVertex w).2.natDegree := by
  rw [← (forwardVertex_props (false :: w)).natDegree_eq, forwardVertex_cons_false,
    forwardPhi0_of_eval_zero hp0]

theorem vertexRoots_cons_false_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) (i : Fin (forwardVertex w).2.natDegree) :
    vertexRoots (false :: w) ⟨i.1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ i.2⟩ =
      vertexPoles w i := by
  let n := (forwardVertex w).2.natDegree
  have hdeg := natDegree_cons_false_of_eval_zero w hp0
  have hP' := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots (false :: w))).1
  have hQ := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1
  let r_act : Fin n → ℝ := fun k ↦ vertexRoots (false :: w) ⟨k.1, hdeg.symm ▸ k.2⟩
  have hact_mono : StrictMono r_act := fun a b hab ↦
    vertexRoots_strictMono (false :: w) (Fin.mk_lt_mk.mpr hab)
  have hprod_act : (∏ k : Fin n, (X - C (r_act k))) =
      (forwardVertex (false :: w)).1.map (Int.castRingHom ℝ) := by
    rw [hP']
    exact (Finset.prod_equiv (Fin.castOrderIso hdeg).toEquiv (by simp) (by simp [r_act])).symm
  have hprod_exp : (forwardVertex (false :: w)).1.map (Int.castRingHom ℝ) =
      ∏ k : Fin n, (X - C (vertexPoles w k)) := by
    rw [forwardVertex_cons_false, forwardPhi0_of_eval_zero hp0, hQ]
  exact congrFun (roots_eq_of_prod_X_sub_C hact_mono (vertexPoles_strictMono w)
    (hprod_act.trans hprod_exp)) i

theorem vertexPoles_cons_false_interlace_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) :
    vertexPoles (false :: w) ⟨0, (forwardVertex_props (false :: w)).one_le_natDegree⟩ <
        vertexPoles w ⟨0, (forwardVertex_props w).one_le_natDegree⟩ ∧
      ∀ i : Fin (forwardVertex w).2.natDegree, (hi : i.1 + 1 < (forwardVertex w).2.natDegree) →
        vertexPoles w i <
            vertexPoles (false :: w)
              ⟨i.1 + 1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ hi⟩ ∧
          vertexPoles (false :: w)
              ⟨i.1 + 1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ hi⟩ <
            vertexPoles w ⟨i.1 + 1, hi⟩ := by
  have hdeg := natDegree_cons_false_of_eval_zero w hp0
  obtain ⟨_, _, _, hsr, hrs, _⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots (false :: w))
  refine ⟨?_, fun i hi ↦ ⟨?_, ?_⟩⟩
  · have h0 := hsr ⟨0, (forwardVertex_props (false :: w)).one_le_natDegree⟩
    have hr0 := vertexRoots_cons_false_of_eval_zero w hp0
      ⟨0, (forwardVertex_props w).one_le_natDegree⟩
    simpa [hr0] using h0
  · have hri := vertexRoots_cons_false_of_eval_zero w hp0 i
    have hrsi := hrs ⟨i.1, hdeg.symm ▸ i.2⟩ (by dsimp only; omega)
    dsimp only at hri hrsi
    simpa [hri] using hrsi
  · have hri1 := vertexRoots_cons_false_of_eval_zero w hp0 ⟨i.1 + 1, hi⟩
    have hsri := hsr ⟨i.1 + 1, hdeg.symm ▸ hi⟩
    dsimp only at hri1 hsri
    simpa [hri1] using hsri

theorem vertexRoots_subtreeRightPath (w : List Bool) {N : ℕ} (hN : 2 ≤ N)
    (i : Fin ((forwardVertex w).2.natDegree + 1)) :
    vertexRoots (subtreeRightPath w N) ⟨i.1, (natDegree_subtreeRightPath w hN).symm ▸ i.2⟩ =
      if hi : i.1 < (forwardVertex w).2.natDegree then vertexPoles w ⟨i.1, hi⟩ else 0 := by
  let w' := subtreeRightPath w N
  let n := (forwardVertex w).2.natDegree
  have hn := (forwardVertex_props w).one_le_natDegree
  have hdeg := natDegree_subtreeRightPath w hN
  have hP' := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w')).1
  have hQ := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1
  have hfst : (forwardVertex w').1 = X * (forwardVertex w).2 := by
    rw [show w' = subtreeRightPath w N from rfl, forwardVertex_subtreeRightPath,
      forwardPhi1_iter_phi0_eq w hN]
  let r_exp : Fin (n + 1) → ℝ := fun k ↦
    if hk : k.1 < n then vertexPoles w ⟨k.1, hk⟩ else 0
  have hr_mono : StrictMono r_exp := strictMono_of_step fun k hk ↦ by
    by_cases hk1 : k.1 + 1 < n
    · simp only [r_exp, show k.1 < n by omega, hk1, ↓reduceDIte]
      exact vertexPoles_strictMono w (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    · have hk0 : k.1 < n := by omega
      have hlt0 : vertexPoles w ⟨k.1, hk0⟩ < 0 := lt_of_lt_of_le
        (((IsAlternatingRootOrdering_iff _ _ _ _).mp
          (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.1 ⟨k.1, hk0⟩)
        (nonpos_roots_forwardVertex w (Or.inl ((evalIntPoly_fst_eq_zero_iff w _).mpr
          ⟨⟨k.1, hk0⟩, rfl⟩)))
      simp [r_exp, hk0, hk1, hlt0]
  let r_act : Fin (n + 1) → ℝ := fun k ↦ vertexRoots w' ⟨k.1, hdeg.symm ▸ k.2⟩
  have hact_mono : StrictMono r_act := fun a b hab ↦
    vertexRoots_strictMono w' (Fin.mk_lt_mk.mpr hab)
  have hprod_act : (∏ k : Fin (n + 1), (X - C (r_act k))) =
      (forwardVertex w').1.map (Int.castRingHom ℝ) := by
    rw [hP']
    exact (Finset.prod_equiv (Fin.castOrderIso hdeg).toEquiv (by simp) (by simp [r_act])).symm
  have hprod_exp : (forwardVertex w').1.map (Int.castRingHom ℝ) =
      ∏ k : Fin (n + 1), (X - C (r_exp k)) := by
    rw [hfst, Polynomial.map_mul, Polynomial.map_X, hQ, mul_comm]
    symm; rw [Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by simp [r_exp, Fin.castSucc]
    · simp [r_exp]
  exact congrFun (roots_eq_of_prod_X_sub_C hact_mono hr_mono (hprod_act.trans hprod_exp)) i

private theorem vertexRoots_last_eq_zero_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) :
    vertexRoots w ⟨(forwardVertex w).2.natDegree - 1,
      Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ = 0 := by
  have h0 : evalIntPoly (forwardVertex w).1 0 = 0 := by simp [hp0]
  obtain ⟨i, hi⟩ := (evalIntPoly_fst_eq_zero_iff w 0).mp h0
  have hle : vertexRoots w i ≤ vertexRoots w ⟨(forwardVertex w).2.natDegree - 1,
      Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ :=
    (vertexRoots_strictMono w).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
  have hr_last := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.2.2
  linarith [hi, hle, hr_last]

private theorem evalIntPoly_snd_ne_zero_of_mem_Ioo (w : List Bool)
    {j : Fin (forwardVertex w).2.natDegree} {hj : j.1 + 1 < (forwardVertex w).2.natDegree}
    {x : ℝ} (hx : x ∈ Set.Ioo (vertexPoles w j) (vertexPoles w ⟨j.1 + 1, hj⟩)) :
    evalIntPoly (forwardVertex w).2 x ≠ 0 := by
  intro h0
  obtain ⟨m, rfl⟩ := (evalIntPoly_snd_eq_zero_iff w x).mp h0
  rcases lt_or_ge j.1 m.1 with hjm | hmj
  · have hle : vertexPoles w ⟨j.1 + 1, hj⟩ ≤ vertexPoles w m :=
      (vertexPoles_strictMono w).monotone (Fin.le_def.mpr hjm)
    linarith [hx.2, hle]
  · have hle : vertexPoles w m ≤ vertexPoles w j :=
      (vertexPoles_strictMono w).monotone (Fin.le_def.mpr hmj)
    linarith [hx.1, hle]

private theorem neg_of_mem_Ioo_poles (w : List Bool)
    {j : Fin (forwardVertex w).2.natDegree} {hj : j.1 + 1 < (forwardVertex w).2.natDegree}
    {x : ℝ} (hx : x ∈ Set.Ioo (vertexPoles w j) (vertexPoles w ⟨j.1 + 1, hj⟩)) : x < 0 := by
  have hle : vertexPoles w ⟨j.1 + 1, hj⟩ ≤ 0 :=
    nonpos_roots_forwardVertex w (Or.inr ((evalIntPoly_snd_eq_zero_iff w _).mpr ⟨_, rfl⟩))
  linarith [hx.2, hle]

private theorem evalIntPoly_subtreeRightPath_snd (w : List Bool) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    evalIntPoly (forwardVertex (subtreeRightPath w N)).2 x =
      (x + (N : ℝ) - 1) * evalIntPoly (forwardVertex w).2 x +
        evalIntPoly (forwardVertex w).1 x := by
  rw [forwardVertex_subtreeRightPath, forwardPhi1_iter_phi0_eq w hN]
  simp only [evalIntPoly_add, evalIntPoly_mul, evalIntPoly_X, evalIntPoly_C, Int.cast_sub,
    Int.cast_natCast, Int.cast_one]
  ring

private theorem vertexPoles_congr {w₁ w₂ : List Bool} (hw : w₁ = w₂)
    {i j : ℕ} (hi : i < (forwardVertex w₁).2.natDegree)
    (hj : j < (forwardVertex w₂).2.natDegree) (hij : i = j) :
    vertexPoles w₁ ⟨i, hi⟩ = vertexPoles w₂ ⟨j, hj⟩ := by
  subst hw; subst hij; rfl

private theorem vertexRoots_congr {w₁ w₂ : List Bool} (hw : w₁ = w₂)
    {i j : ℕ} (hi : i < (forwardVertex w₁).2.natDegree)
    (hj : j < (forwardVertex w₂).2.natDegree) (hij : i = j) :
    vertexRoots w₁ ⟨i, hi⟩ = vertexRoots w₂ ⟨j, hj⟩ := by
  subst hw; subst hij; rfl

private theorem evalIntPoly_cons_false_snd_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) (x : ℝ) :
    x * evalIntPoly (forwardVertex (false :: w)).2 x =
      x * evalIntPoly (forwardVertex w).2 x + evalIntPoly (forwardVertex w).1 x := by
  rw [forwardVertex_cons_false, forwardPhi0_of_eval_zero hp0, evalIntPoly_add, mul_add,
    evalIntPoly_X_mul_divX hp0 x]

/-! ### Lemma 2.10: Unique pole in `(sⱼ, sⱼ₊₁)` and optimality of `nextPoleDigit` -/

/-- The unique pole of `subtreeRightPath w₀ N` inside `(vertexPoles w₀ j, vertexPoles w₀ (j+1))`
when `(forwardVertex w₀).1.eval 0 = 0` and `N ≥ 1`. -/
noncomputable def poleInInterval (w₀ : List Bool)
    (j : Fin (forwardVertex w₀).2.natDegree)
    (_hj : j.1 + 1 < (forwardVertex w₀).2.natDegree) (N : ℕ) : ℝ :=
  if hdeg : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ N)).2.natDegree then
    vertexPoles (subtreeRightPath w₀ N) ⟨j.1 + 1, hdeg⟩
  else 0

theorem poleInInterval_def :
    @poleInInterval = fun w₀ j _hj N ↦
      if hdeg : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ N)).2.natDegree then
        vertexPoles (subtreeRightPath w₀ N) ⟨j.1 + 1, hdeg⟩
      else 0 := by rfl

@[simp] theorem poleInInterval_apply (w₀ : List Bool)
    (j : Fin (forwardVertex w₀).2.natDegree)
    (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree) (N : ℕ) :
    poleInInterval w₀ j hj N =
      if hdeg : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ N)).2.natDegree then
        vertexPoles (subtreeRightPath w₀ N) ⟨j.1 + 1, hdeg⟩
      else 0 := by rfl

theorem poleInInterval_one (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree) :
    poleInInterval w₀ j hj 1 =
      vertexPoles (false :: w₀)
        ⟨j.1 + 1, (natDegree_cons_false_of_eval_zero w₀ hp0).symm ▸ hj⟩ := by
  have h1 : subtreeRightPath w₀ 1 = false :: w₀ := subtreeRightPath_one w₀
  have hdeg : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ 1)).2.natDegree := by
    rw [h1, natDegree_cons_false_of_eval_zero w₀ hp0]; exact hj
  rw [poleInInterval_apply, dite_eq_left hdeg]
  exact vertexPoles_congr h1 hdeg _ rfl

theorem poleInInterval_of_two_le (w₀ : List Bool)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {N : ℕ} (hN : 2 ≤ N) :
    poleInInterval w₀ j hj N = subtreeRightPoles w₀ N hN ⟨j.1 + 1, by omega⟩ := by
  have hdeg : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ N)).2.natDegree := by
    rw [natDegree_subtreeRightPath w₀ hN]; omega
  rw [poleInInterval_apply, dite_eq_left hdeg, subtreeRightPoles_apply]

theorem poleInInterval_mem_Ioo (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {N : ℕ} (hN : 1 ≤ N) :
    poleInInterval w₀ j hj N ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩) := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · rw [poleInInterval_one w₀ hp0 j hj]
    exact (vertexPoles_cons_false_interlace_of_eval_zero w₀ hp0).2 j hj
  · rw [poleInInterval_of_two_le w₀ j hj (by omega)]
    exact (subtreeRightPoles_interlace w₀ (by omega)).2.1 j hj

theorem isPole_poleInInterval (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {N : ℕ} (hN : 1 ≤ N) :
    evalIntPoly (forwardVertex (subtreeRightPath w₀ N)).2 (poleInInterval w₀ j hj N) = 0 := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · rw [poleInInterval_one w₀ hp0 j hj, subtreeRightPath_one, evalIntPoly_snd_eq_zero_iff]
    exact ⟨_, rfl⟩
  · rw [poleInInterval_of_two_le w₀ j hj (by omega), subtreeRightPoles_apply,
      evalIntPoly_snd_eq_zero_iff]
    exact ⟨_, rfl⟩

/-- Uniqueness in Lemma 2.10: `poleInInterval w₀ j hj N` is the unique pole of
`subtreeRightPath w₀ N` inside `(vertexPoles w₀ j, vertexPoles w₀ (j + 1))`. -/
theorem poleInInterval_unique (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩))
    (hpole : evalIntPoly (forwardVertex (subtreeRightPath w₀ N)).2 x = 0) :
    x = poleInInterval w₀ j hj N := by
  obtain ⟨m, rfl⟩ := (evalIntPoly_snd_eq_zero_iff _ x).mp hpole
  have hsr := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots (subtreeRightPath w₀ N))).2.2.2.1
  have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots (subtreeRightPath w₀ N))).2.2.2.2.1
  have hm_eq : m.1 = j.1 + 1 := by
    rcases Nat.eq_or_lt_of_le hN with rfl | hN2
    · have h1 := subtreeRightPath_one w₀
      have hdeg : (forwardVertex (subtreeRightPath w₀ 1)).2.natDegree =
          (forwardVertex w₀).2.natDegree := by
        rw [h1, natDegree_cons_false_of_eval_zero w₀ hp0]
      rcases lt_trichotomy m.1 (j.1 + 1) with hlt | heq | hgt
      · have hle : vertexPoles (subtreeRightPath w₀ 1) m ≤
            vertexPoles (subtreeRightPath w₀ 1) ⟨j.1, by omega⟩ :=
          (vertexPoles_strictMono _).monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hlt))
        have hr_lt := hsr ⟨j.1, by omega⟩
        have hr_eq : vertexRoots (subtreeRightPath w₀ 1) ⟨j.1, by omega⟩ = vertexPoles w₀ j := by
          rw [vertexRoots_congr h1 (by omega) _ rfl]
          exact vertexRoots_cons_false_of_eval_zero w₀ hp0 j
        linarith [hx.1, hle, hr_lt, hr_eq]
      · exact heq
      · have hle : vertexPoles (subtreeRightPath w₀ 1) ⟨j.1 + 2, by omega⟩ ≤
            vertexPoles (subtreeRightPath w₀ 1) m :=
          (vertexPoles_strictMono _).monotone (Fin.le_def.mpr hgt)
        have hr_lt := hrs ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)
        have hr_eq : vertexRoots (subtreeRightPath w₀ 1) ⟨j.1 + 1, by omega⟩ =
            vertexPoles w₀ ⟨j.1 + 1, hj⟩ := by
          rw [vertexRoots_congr h1 (by omega) _ rfl]
          exact vertexRoots_cons_false_of_eval_zero w₀ hp0 ⟨j.1 + 1, hj⟩
        linarith [hx.2, hle, hr_lt, hr_eq]
    · have hN2' : 2 ≤ N := by omega
      have hdeg := natDegree_subtreeRightPath w₀ hN2'
      rcases lt_trichotomy m.1 (j.1 + 1) with hlt | heq | hgt
      · have hle : vertexPoles (subtreeRightPath w₀ N) m ≤
            vertexPoles (subtreeRightPath w₀ N) ⟨j.1, by omega⟩ :=
          (vertexPoles_strictMono _).monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hlt))
        have hr_lt := hsr ⟨j.1, by omega⟩
        have hr_eq : vertexRoots (subtreeRightPath w₀ N) ⟨j.1, by omega⟩ = vertexPoles w₀ j := by
          have h := vertexRoots_subtreeRightPath w₀ hN2' ⟨j.1, by omega⟩
          simpa [j.2] using h
        linarith [hx.1, hle, hr_lt, hr_eq]
      · exact heq
      · have hle : vertexPoles (subtreeRightPath w₀ N) ⟨j.1 + 2, by omega⟩ ≤
            vertexPoles (subtreeRightPath w₀ N) m :=
          (vertexPoles_strictMono _).monotone (Fin.le_def.mpr hgt)
        have hr_lt := hrs ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)
        have hr_eq : vertexRoots (subtreeRightPath w₀ N) ⟨j.1 + 1, by omega⟩ =
            vertexPoles w₀ ⟨j.1 + 1, hj⟩ := by
          have h := vertexRoots_subtreeRightPath w₀ hN2' ⟨j.1 + 1, by omega⟩
          simpa [hj] using h
        linarith [hx.2, hle, hr_lt, hr_eq]
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · rw [poleInInterval_one w₀ hp0 j hj]
    exact vertexPoles_congr (subtreeRightPath_one w₀) m.2 _ hm_eq
  · rw [poleInInterval_of_two_le w₀ j hj (by omega), subtreeRightPoles_apply]
    exact vertexPoles_congr rfl m.2 _ hm_eq

/-- Lemma 2.10 equation: `poleInInterval w₀ j hj N` solves `x + evalForwardTree x w₀ = -(N - 1)`. -/
theorem add_evalForwardTree_poleInInterval (w₀ : List Bool)
    (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {N : ℕ} (hN : 1 ≤ N) :
    poleInInterval w₀ j hj N + evalForwardTree (poleInInterval w₀ j hj N) w₀ = -((N : ℝ) - 1) := by
  set x := poleInInterval w₀ j hj N
  have hx_mem := poleInInterval_mem_Ioo w₀ hp0 j hj hN
  have hqx : evalIntPoly (forwardVertex w₀).2 x ≠ 0 :=
    evalIntPoly_snd_ne_zero_of_mem_Ioo w₀ hx_mem
  have hx_pole : evalIntPoly (forwardVertex (subtreeRightPath w₀ N)).2 x = 0 :=
    isPole_poleInInterval w₀ hp0 j hj hN
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · rw [subtreeRightPath_one] at hx_pole
    have heq := evalIntPoly_cons_false_snd_of_eval_zero w₀ hp0 x
    rw [hx_pole, mul_zero] at heq
    rw [evalForwardTree_apply, evalIntRat_apply, Nat.cast_one, sub_self, neg_zero]
    field_simp [hqx]; linarith [heq]
  · rw [evalIntPoly_subtreeRightPath_snd w₀ (by omega) x] at hx_pole
    rw [evalForwardTree_apply, evalIntRat_apply]
    field_simp [hqx]; linarith [hx_pole]

theorem poleInInterval_strictAnti (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    poleInInterval w₀ j hj N < poleInInterval w₀ j hj M := by
  have hmemM := poleInInterval_mem_Ioo w₀ hp0 j hj hM
  have hmemN := poleInInterval_mem_Ioo w₀ hp0 j hj (by omega : 1 ≤ N)
  have heqM := add_evalForwardTree_poleInInterval w₀ hp0 j hj hM
  have heqN := add_evalForwardTree_poleInInterval w₀ hp0 j hj (by omega : 1 ≤ N)
  have hmono := strictMonoOn_add_evalForwardTree_Ioo w₀ j hj
  by_contra hle
  rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
  · rw [← heq, heqM] at heqN
    have hlt_real : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
    linarith
  · have hlt_val := hmono hmemM hmemN hlt
    dsimp only at hlt_val
    rw [heqM, heqN] at hlt_val
    have hlt_real : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
    linarith

theorem poleInInterval_antitone (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    poleInInterval w₀ j hj N ≤ poleInInterval w₀ j hj M := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · exact le_rfl
  · exact (poleInInterval_strictAnti w₀ hp0 j hj hM hlt).le

/-- Lemma 2.10(1): `poleInInterval w₀ j hj (nextPoleDigit w₀ α) ≤ α`. -/
theorem poleInInterval_nextPoleDigit_le (w₀ : List Bool)
    (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {α : ℝ} (hα : α ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩)) :
    poleInInterval w₀ j hj (nextPoleDigit w₀ α) ≤ α := by
  let b := nextPoleDigit w₀ α
  have hb1 : 1 ≤ b := one_le_nextPoleDigit w₀ α
  have hmem := poleInInterval_mem_Ioo w₀ hp0 j hj hb1
  have heq := add_evalForwardTree_poleInInterval w₀ hp0 j hj hb1
  have hmono := strictMonoOn_add_evalForwardTree_Ioo w₀ j hj
  by_contra hgt
  have hlt_val := hmono hα hmem (lt_of_not_ge hgt)
  dsimp only at hlt_val
  rw [heq] at hlt_val
  by_cases hsign : 0 ≤ α + evalForwardTree α w₀
  · have hb_eq : b = 1 := nextPoleDigit_eq_one_of_nonneg w₀ hsign
    rw [hb_eq, Nat.cast_one, sub_self, neg_zero] at hlt_val
    linarith
  · have hb_cast := nextPoleDigit_cast_of_neg w₀ (lt_of_not_ge hsign)
    have hfl : (⌊α + evalForwardTree α w₀⌋ : ℝ) ≤ α + evalForwardTree α w₀ := Int.floor_le _
    rw [hb_cast] at hlt_val
    linarith

/-- Lemma 2.10(2): `poleInInterval w₀ j hj (nextPoleDigit w₀ α)` is the greatest pole in
`(vertexPoles w₀ j, vertexPoles w₀ (j + 1))` not exceeding `α`. -/
theorem nextPoleDigit_pole_isGreatest (w₀ : List Bool)
    (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {α : ℝ} (hα : α ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩)) :
    ∀ {N : ℕ}, 1 ≤ N → poleInInterval w₀ j hj N ≤ α →
      poleInInterval w₀ j hj N ≤ poleInInterval w₀ j hj (nextPoleDigit w₀ α) := by
  intro N hN hle
  by_cases hsign : 0 ≤ α + evalForwardTree α w₀
  · rw [nextPoleDigit_eq_one_of_nonneg w₀ hsign]
    exact poleInInterval_antitone w₀ hp0 j hj le_rfl hN
  · have hmemN := poleInInterval_mem_Ioo w₀ hp0 j hj hN
    have hmono := (strictMonoOn_add_evalForwardTree_Ioo w₀ j hj).monotoneOn
    have hle_val := hmono hmemN hα hle
    dsimp only at hle_val
    rw [add_evalForwardTree_poleInInterval w₀ hp0 j hj hN] at hle_val
    have hlt_fl : α + evalForwardTree α w₀ < (⌊α + evalForwardTree α w₀⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hb_cast := nextPoleDigit_cast_of_neg w₀ (lt_of_not_ge hsign)
    have hlt_r : (nextPoleDigit w₀ α : ℝ) - 1 < (N : ℝ) := by linarith
    have hb_le : nextPoleDigit w₀ α ≤ N := by
      have hlt_z : ((nextPoleDigit w₀ α : ℤ) - 1) < (N : ℤ) := by exact_mod_cast hlt_r
      omega
    exact poleInInterval_antitone w₀ hp0 j hj (one_le_nextPoleDigit w₀ α) hb_le

/-! ### Uniform pole-root sign invariant and Lemma 2.11 (`\label{lem: b is one only once}`) -/

/-- If `α` lies strictly between pole `k` and root `k` of `forwardVertex w`, then
`evalForwardTree α w < 0`. -/
theorem evalForwardTree_neg_of_pole_lt_lt_root {w : List Bool}
    {k : Fin (forwardVertex w).2.natDegree} {α : ℝ}
    (hlo : vertexPoles w k < α) (hhi : α < vertexRoots w k) :
    evalForwardTree α w < 0 := by
  rw [evalForwardTree_eq_prod_div, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  obtain ⟨_, _, _, hsr, hrs, _⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)
  have hk_neg : (α - vertexRoots w k) / (α - vertexPoles w k) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hhi) (sub_pos.mpr hlo)
  have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase k,
      (α - vertexRoots w i) / (α - vertexPoles w i) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hne with hik | hki
    · have hk1 : i.1 + 1 < (forwardVertex w).2.natDegree := lt_of_le_of_lt (Fin.lt_def.mp hik) k.2
      have hsk : vertexPoles w ⟨i.1 + 1, hk1⟩ ≤ vertexPoles w k :=
        (vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Fin.lt_def.mp hik))
      have hri_lt : vertexRoots w i < α := lt_trans (lt_of_lt_of_le (hrs i hk1) hsk) hlo
      have hsi_lt : vertexPoles w i < α := lt_trans (hsr i) hri_lt
      exact div_pos (sub_pos.mpr hri_lt) (sub_pos.mpr hsi_lt)
    · have hk1 : k.1 + 1 < (forwardVertex w).2.natDegree := lt_of_le_of_lt (Fin.lt_def.mp hki) i.2
      have hsi : vertexPoles w ⟨k.1 + 1, hk1⟩ ≤ vertexPoles w i :=
        (vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Fin.lt_def.mp hki))
      have hlt_si : α < vertexPoles w i := lt_of_lt_of_le (lt_trans hhi (hrs k hk1)) hsi
      have hlt_ri : α < vertexRoots w i := lt_trans hlt_si (hsr i)
      exact div_pos_of_neg_of_neg (sub_neg.mpr hlt_ri) (sub_neg.mpr hlt_si)
  exact mul_neg_of_neg_of_pos hk_neg hrest_pos

/-- Under the uniform invariant `vertexPoles w k < α < vertexRoots w k` and `α < 0`,
`2 ≤ nextPoleDigit w α`. -/
theorem two_le_nextPoleDigit_of_pole_lt_lt_root {w : List Bool}
    {k : Fin (forwardVertex w).2.natDegree} {α : ℝ} (hα : α < 0)
    (hlo : vertexPoles w k < α) (hhi : α < vertexRoots w k) :
    2 ≤ nextPoleDigit w α :=
  two_le_nextPoleDigit_of_neg w (add_neg hα (evalForwardTree_neg_of_pole_lt_lt_root hlo hhi))

private theorem add_evalForwardTree_lt_of_pole_lt_lt_root {w : List Bool}
    {k : Fin (forwardVertex w).2.natDegree} {x y α : ℝ} (hhi : α < vertexRoots w k)
    (hx : vertexPoles w k < x) (hy : y ≤ α) (hxy : x < y) :
    x + evalForwardTree x w < y + evalForwardTree y w := by
  by_cases hk1 : k.1 + 1 < (forwardVertex w).2.natDegree
  · have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
      (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.2.1 k hk1
    have hα_up : α < vertexPoles w ⟨k.1 + 1, hk1⟩ := lt_trans hhi hrs
    exact strictMonoOn_add_evalForwardTree_Ioo w k hk1
      ⟨hx, lt_trans hxy (lt_of_le_of_lt hy hα_up)⟩
      ⟨lt_trans hx hxy, lt_of_le_of_lt hy hα_up⟩ hxy
  · have hk_eq : k = ⟨(forwardVertex w).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ := by
      have := k.2; ext; dsimp only; omega
    exact StrictMonoOn.lt_iff_lt (strictMonoOn_add_evalForwardTree_Ioi w)
      (by simpa [← hk_eq] using hx) (by simpa [← hk_eq] using lt_trans hx hxy) |>.mpr hxy

private theorem step_invariant_of_pole_lt_lt_root {w : List Bool}
    {k : Fin (forwardVertex w).2.natDegree} {α : ℝ} (hα : α < 0)
    (hlo : vertexPoles w k < α) (hhi : α < vertexRoots w k) :
    let b := nextPoleDigit w α
    let w' := subtreeRightPath w b
    2 ≤ b ∧ ∃ k' : Fin (forwardVertex w').2.natDegree,
      k'.1 = k.1 + 1 ∧
      vertexPoles w k < vertexPoles w' k' ∧
      vertexPoles w' k' ≤ α ∧
      α < vertexRoots w' k' ∧
      vertexPoles w' k' + evalForwardTree (vertexPoles w' k') w = -((b : ℝ) - 1) := by
  have hb : 2 ≤ nextPoleDigit w α := two_le_nextPoleDigit_of_pole_lt_lt_root hα hlo hhi
  let b := nextPoleDigit w α
  let w' := subtreeRightPath w b
  have hdeg : (forwardVertex w').2.natDegree = (forwardVertex w).2.natDegree + 1 :=
    natDegree_subtreeRightPath w hb
  let k' : Fin (forwardVertex w').2.natDegree := ⟨k.1 + 1, hdeg.symm ▸ Nat.succ_lt_succ k.2⟩
  set ζ := vertexPoles w' k'
  have hζ_eq : ζ = subtreeRightPoles w b hb ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ := by
    dsimp only [ζ, k', w']; rw [subtreeRightPoles_apply]
  have hint := subtreeRightPoles_interlace w hb
  have hlt_left : vertexPoles w k < ζ := by
    rw [hζ_eq]
    by_cases hk1 : k.1 + 1 < (forwardVertex w).2.natDegree
    · exact (hint.2.1 k hk1).1
    · have hk_eq : k = ⟨(forwardVertex w).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ := by
        have := k.2; ext; dsimp only; omega
      have hinter_last := hint.2.2.1
      rw [← hk_eq] at hinter_last
      have hidx_eq : (⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :
          Fin ((forwardVertex w).2.natDegree + 1)) =
          ⟨(forwardVertex w).2.natDegree, Nat.lt_succ_self _⟩ := by
        have := k.2; ext; dsimp only; omega
      rw [hidx_eq]
      exact hinter_last
  have hr_gt : α < vertexRoots w' k' := by
    have hrt := vertexRoots_subtreeRightPath w hb ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
    have hrt' : vertexRoots w' k' =
        if hk1 : k.1 + 1 < (forwardVertex w).2.natDegree then vertexPoles w ⟨k.1 + 1, hk1⟩
        else 0 := by simpa [k', w'] using hrt
    rw [hrt']
    by_cases hk1 : k.1 + 1 < (forwardVertex w).2.natDegree
    · rw [dite_eq_left hk1]
      have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
        (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.2.1 k hk1
      exact lt_trans hhi hrs
    · rw [dite_eq_right hk1]; exact hα
  have hζ_pole : evalIntPoly (forwardVertex w').2 ζ = 0 := by
    rw [evalIntPoly_snd_eq_zero_iff]; exact ⟨k', rfl⟩
  have hqζ : evalIntPoly (forwardVertex w).2 ζ ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := (evalIntPoly_snd_eq_zero_iff w ζ).mp h0
    by_cases hk1 : k.1 + 1 < (forwardVertex w).2.natDegree
    · have hlt_right : ζ < vertexPoles w ⟨k.1 + 1, hk1⟩ := by
        rw [hζ_eq]; exact (hint.2.1 k hk1).2
      rcases lt_or_ge k.1 m.1 with hkm | hmk
      · have hle := (vertexPoles_strictMono w).monotone (Fin.le_def.mpr hkm : ⟨k.1 + 1, hk1⟩ ≤ m)
        linarith [hm, hlt_right, hle]
      · have hle := (vertexPoles_strictMono w).monotone (Fin.le_def.mpr hmk : m ≤ k)
        linarith [hm, hlt_left, hle]
    · have hle := (vertexPoles_strictMono w).monotone
        (Fin.le_def.mpr (by have := m.2; have := k.2; omega) : m ≤ k)
      linarith [hm, hlt_left, hle]
  have hζ_eqn : ζ + evalForwardTree ζ w = -((b : ℝ) - 1) := by
    have hpoly := evalIntPoly_subtreeRightPath_snd w hb ζ
    dsimp only [w'] at hζ_pole
    rw [hζ_pole] at hpoly
    rw [evalForwardTree_apply, evalIntRat_apply]
    field_simp [hqζ]; linarith [hpoly]
  have hζ_le : ζ ≤ α := by
    have hneg_add : α + evalForwardTree α w < 0 :=
      add_neg hα (evalForwardTree_neg_of_pole_lt_lt_root hlo hhi)
    have hb_cast := nextPoleDigit_cast_of_neg w hneg_add
    have hfl : (⌊α + evalForwardTree α w⌋ : ℝ) ≤ α + evalForwardTree α w := Int.floor_le _
    have hle_val : ζ + evalForwardTree ζ w ≤ α + evalForwardTree α w := by
      rw [hζ_eqn, hb_cast]; linarith
    by_cases hk1 : k.1 + 1 < (forwardVertex w).2.natDegree
    · have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
        (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.2.1 k hk1
      have hα_mem : α ∈ Set.Ioo (vertexPoles w k) (vertexPoles w ⟨k.1 + 1, hk1⟩) :=
        ⟨hlo, lt_trans hhi hrs⟩
      have hζ_mem : ζ ∈ Set.Ioo (vertexPoles w k) (vertexPoles w ⟨k.1 + 1, hk1⟩) := by
        rw [hζ_eq]; exact hint.2.1 k hk1
      by_contra hgt
      have hlt_val := strictMonoOn_add_evalForwardTree_Ioo w k hk1 hα_mem hζ_mem (lt_of_not_ge hgt)
      dsimp only at hlt_val
      linarith
    · have hk_eq : k = ⟨(forwardVertex w).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ := by
        have := k.2; ext; dsimp only; omega
      have hα_mem : α ∈ Set.Ioi (vertexPoles w ⟨(forwardVertex w).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩) := by
        simpa [← hk_eq] using hlo
      have hζ_mem : ζ ∈ Set.Ioi (vertexPoles w ⟨(forwardVertex w).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩) := by
        simpa [← hk_eq] using hlt_left
      by_contra hgt
      have hlt_val := strictMonoOn_add_evalForwardTree_Ioi w hα_mem hζ_mem (lt_of_not_ge hgt)
      dsimp only at hlt_val
      linarith
  exact ⟨hb, k', rfl, hlt_left, hζ_le, hr_gt, hζ_eqn⟩

/-- Lemma 2.11 (`\label{lem: b is one only once}`, single-step form): if `nextPoleDigit w α = 1`
and `α` is not a pole of `false :: w`, then `2 ≤ nextPoleDigit (false :: w) α`. -/
theorem two_le_nextPoleDigit_cons_false (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0)
    (j : Fin (forwardVertex w).2.natDegree) (hj : j.1 + 1 < (forwardVertex w).2.natDegree)
    {α : ℝ} (hα : α ∈ Set.Ioo (vertexPoles w j) (vertexPoles w ⟨j.1 + 1, hj⟩))
    (hb1 : nextPoleDigit w α = 1) (hnot : evalIntPoly (forwardVertex (false :: w)).2 α ≠ 0) :
    2 ≤ nextPoleDigit (false :: w) α := by
  have hle := poleInInterval_nextPoleDigit_le w hp0 j hj hα
  rw [hb1, poleInInterval_one w hp0 j hj] at hle
  have hne : vertexPoles (false :: w)
      ⟨j.1 + 1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ hj⟩ ≠ α := by
    intro heq
    apply hnot
    rw [← heq, evalIntPoly_snd_eq_zero_iff]
    exact ⟨_, rfl⟩
  have hlo : vertexPoles (false :: w)
      ⟨j.1 + 1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ hj⟩ < α :=
    lt_of_le_of_ne hle hne
  have hhi : α < vertexRoots (false :: w)
      ⟨j.1 + 1, (natDegree_cons_false_of_eval_zero w hp0).symm ▸ hj⟩ := by
    rw [vertexRoots_cons_false_of_eval_zero w hp0 ⟨j.1 + 1, hj⟩]
    exact hα.2
  exact two_le_nextPoleDigit_of_pole_lt_lt_root (neg_of_mem_Ioo_poles w hα) hlo hhi

/-- Inductive vertex sequence `w_{i+1} = subtreeRightPath w_i (nextPoleDigit w_i α)`. -/
noncomputable def wSeq (w₀ : List Bool) (α : ℝ) : ℕ → List Bool
  | 0 => w₀
  | i + 1 => subtreeRightPath (wSeq w₀ α i) (nextPoleDigit (wSeq w₀ α i) α)

theorem wSeq_def :
    wSeq = fun w₀ α i ↦ match i with
      | 0 => w₀
      | k + 1 => subtreeRightPath (wSeq w₀ α k) (nextPoleDigit (wSeq w₀ α k) α) := by
  funext w₀ α i; cases i <;> rfl

@[simp] theorem wSeq_zero (w₀ : List Bool) (α : ℝ) : wSeq w₀ α 0 = w₀ := by rfl

@[simp] theorem wSeq_succ (w₀ : List Bool) (α : ℝ) (i : ℕ) :
    wSeq w₀ α (i + 1) = subtreeRightPath (wSeq w₀ α i) (nextPoleDigit (wSeq w₀ α i) α) := by rfl

theorem wSeq_eq_append (w₀ : List Bool) (α : ℝ) (i : ℕ) :
    ∃ pre : List Bool, wSeq w₀ α i = pre ++ w₀ := by
  induction i with
  | zero => exact ⟨[], rfl⟩
  | succ i ih =>
    obtain ⟨pre, hpre⟩ := ih
    refine ⟨(List.replicate (nextPoleDigit (wSeq w₀ α i) α - 1) true ++ [false]) ++ pre, ?_⟩
    rw [wSeq_succ, subtreeRightPath_eq_append, hpre]
    simp only [List.append_assoc]

private theorem wSeq_one_invariant (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {α : ℝ} (hα : α ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩))
    (hnot : evalIntPoly (forwardVertex (wSeq w₀ α 1)).2 α ≠ 0) :
    ∃ k : Fin (forwardVertex (wSeq w₀ α 1)).2.natDegree,
      vertexPoles (wSeq w₀ α 1) k < α ∧ α < vertexRoots (wSeq w₀ α 1) k := by
  let b := nextPoleDigit w₀ α
  have hb1 : 1 ≤ b := one_le_nextPoleDigit w₀ α
  have hle : poleInInterval w₀ j hj b ≤ α := poleInInterval_nextPoleDigit_le w₀ hp0 j hj hα
  have hne : poleInInterval w₀ j hj b ≠ α := by
    intro heq
    have hpole := isPole_poleInInterval w₀ hp0 j hj hb1
    rw [heq] at hpole
    rw [wSeq_succ, wSeq_zero] at hnot
    exact hnot hpole
  have hlt : poleInInterval w₀ j hj b < α := lt_of_le_of_ne hle hne
  have hw1 : wSeq w₀ α 1 = subtreeRightPath w₀ b := by rw [wSeq_succ, wSeq_zero]
  rcases Nat.eq_or_lt_of_le hb1 with hb_eq | hb2
  · have hb_eq1 : b = 1 := hb_eq.symm
    have hw1_f : wSeq w₀ α 1 = false :: w₀ := by
      rw [hw1, hb_eq1, subtreeRightPath_one]
    have hdeg : j.1 + 1 < (forwardVertex (wSeq w₀ α 1)).2.natDegree := by
      rw [hw1_f, natDegree_cons_false_of_eval_zero w₀ hp0]; exact hj
    refine ⟨⟨j.1 + 1, hdeg⟩, ?_, ?_⟩
    · have hpole1 : poleInInterval w₀ j hj b = vertexPoles (wSeq w₀ α 1) ⟨j.1 + 1, hdeg⟩ := by
        rw [hb_eq1, poleInInterval_one w₀ hp0 j hj]
        exact vertexPoles_congr hw1_f.symm _ hdeg rfl
      rwa [← hpole1]
    · have hrt := vertexRoots_cons_false_of_eval_zero w₀ hp0 ⟨j.1 + 1, hj⟩
      have hdeg' : j.1 + 1 < (forwardVertex (false :: w₀)).2.natDegree := by
        rw [natDegree_cons_false_of_eval_zero w₀ hp0]; exact hj
      rw [vertexRoots_congr hw1_f hdeg hdeg' rfl, hrt]
      exact hα.2
  · have hb2' : 2 ≤ b := hb2
    have hdeg : j.1 + 1 < (forwardVertex (wSeq w₀ α 1)).2.natDegree := by
      rw [hw1, natDegree_subtreeRightPath w₀ hb2']; omega
    refine ⟨⟨j.1 + 1, hdeg⟩, ?_, ?_⟩
    · have hpole2 : poleInInterval w₀ j hj b = vertexPoles (wSeq w₀ α 1) ⟨j.1 + 1, hdeg⟩ := by
        rw [poleInInterval_of_two_le w₀ j hj hb2', subtreeRightPoles_apply]
        exact vertexPoles_congr hw1.symm _ hdeg rfl
      rwa [← hpole2]
    · have hrt := vertexRoots_subtreeRightPath w₀ hb2' ⟨j.1 + 1, by omega⟩
      rw [dite_eq_left hj] at hrt
      have hdeg' : j.1 + 1 < (forwardVertex (subtreeRightPath w₀ b)).2.natDegree := by
        rw [natDegree_subtreeRightPath w₀ hb2']; omega
      rw [vertexRoots_congr hw1 hdeg hdeg' rfl, hrt]
      exact hα.2

/-- Lemma 2.11 (`\label{lem: b is one only once}`, general inductive form): along `wSeq w₀ α`,
every digit `nextPoleDigit (wSeq w₀ α i) α` for `i ≥ 1` satisfies `2 ≤ nextPoleDigit ...` unless
an earlier vertex `wSeq w₀ α m` (`1 ≤ m ≤ i`) already has `α` as a pole. -/
theorem two_le_nextPoleDigit_wSeq (w₀ : List Bool) (hp0 : (forwardVertex w₀).1.eval 0 = 0)
    (j : Fin (forwardVertex w₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex w₀).2.natDegree)
    {α : ℝ} (hα : α ∈ Set.Ioo (vertexPoles w₀ j) (vertexPoles w₀ ⟨j.1 + 1, hj⟩))
    {i : ℕ} (hi : 1 ≤ i)
    (hnot : ∀ m ≤ i, 1 ≤ m → evalIntPoly (forwardVertex (wSeq w₀ α m)).2 α ≠ 0) :
    2 ≤ nextPoleDigit (wSeq w₀ α i) α := by
  have hα_neg : α < 0 := neg_of_mem_Ioo_poles w₀ hα
  have hinv : ∀ m ≥ 1,
      (∀ t ≤ m, 1 ≤ t → evalIntPoly (forwardVertex (wSeq w₀ α t)).2 α ≠ 0) →
      ∃ k : Fin (forwardVertex (wSeq w₀ α m)).2.natDegree,
        vertexPoles (wSeq w₀ α m) k < α ∧ α < vertexRoots (wSeq w₀ α m) k := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm_not
      rcases Nat.eq_or_lt_of_le hm with hm1 | hm2
      · have hm_eq : m = 0 := by omega
        subst hm_eq
        exact wSeq_one_invariant w₀ hp0 j hj hα (hm_not 1 le_rfl le_rfl)
      · obtain ⟨k, hlo, hhi⟩ := ih (by omega) fun t ht1 ht2 ↦ hm_not t (Nat.le_succ_of_le ht1) ht2
        obtain ⟨_, k', hk', _, hζ_le, hr_gt, _⟩ := step_invariant_of_pole_lt_lt_root hα_neg hlo hhi
        have hdeg_eq : (forwardVertex (wSeq w₀ α (m + 1))).2.natDegree =
            (forwardVertex (subtreeRightPath (wSeq w₀ α m)
              (nextPoleDigit (wSeq w₀ α m) α))).2.natDegree := by
          rw [wSeq_succ]
        let k'' : Fin (forwardVertex (wSeq w₀ α (m + 1))).2.natDegree :=
          ⟨k'.1, by rw [hdeg_eq]; exact k'.2⟩
        have hne : vertexPoles (wSeq w₀ α (m + 1)) k'' ≠ α := by
          intro heq
          have hpole := (evalIntPoly_snd_eq_zero_iff (wSeq w₀ α (m + 1)) _).mpr ⟨k'', rfl⟩
          rw [heq] at hpole
          exact hm_not (m + 1) le_rfl (by omega) hpole
        have hp_eq : vertexPoles (wSeq w₀ α (m + 1)) k'' =
            vertexPoles (subtreeRightPath (wSeq w₀ α m) (nextPoleDigit (wSeq w₀ α m) α)) k' :=
          vertexPoles_congr (wSeq_succ w₀ α m) k''.2 k'.2 rfl
        have hr_eq : vertexRoots (wSeq w₀ α (m + 1)) k'' =
            vertexRoots (subtreeRightPath (wSeq w₀ α m) (nextPoleDigit (wSeq w₀ α m) α)) k' :=
          vertexRoots_congr (wSeq_succ w₀ α m) k''.2 k'.2 rfl
        have hζ_lt' : vertexPoles (wSeq w₀ α (m + 1)) k'' < α := by
          refine lt_of_le_of_ne ?_ hne
          rw [hp_eq]; exact hζ_le
        have hr_gt' : α < vertexRoots (wSeq w₀ α (m + 1)) k'' := by
          rw [hr_eq]; exact hr_gt
        exact ⟨k'', hζ_lt', hr_gt'⟩
  obtain ⟨k, hlo, hhi⟩ := hinv i hi hnot
  exact two_le_nextPoleDigit_of_pole_lt_lt_root hα_neg hlo hhi

/-! ### Theorem 1.2 (`\label{th:dense}`): Density of subtree poles in `(-∞, -1]` -/

private theorem neg_one_lt_largestPole_subtreeRightPath_two_of_eval_zero (w : List Bool)
    (hp0 : (forwardVertex w).1.eval 0 = 0) :
    -1 < vertexPoles (subtreeRightPath w 2)
      ⟨(forwardVertex (subtreeRightPath w 2)).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props (subtreeRightPath w 2)).one_le_natDegree Nat.one_pos⟩ := by
  let n := (forwardVertex w).2.natDegree
  have hn := (forwardVertex_props w).one_le_natDegree
  have hdeg := natDegree_subtreeRightPath w (by decide : 2 ≤ 2)
  let s_last := vertexPoles w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let s'_last := subtreeRightPoles w 2 (by decide : 2 ≤ 2) ⟨n, Nat.lt_succ_self n⟩
  have hs'_eq : vertexPoles (subtreeRightPath w 2)
      ⟨(forwardVertex (subtreeRightPath w 2)).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props (subtreeRightPath w 2)).one_le_natDegree Nat.one_pos⟩ =
      s'_last := by
    simp only [s'_last, subtreeRightPoles_apply]
    congr 1; ext; dsimp only; omega
  rw [hs'_eq]
  have hinter : s_last < s'_last := (subtreeRightPoles_interlace w (by decide : 2 ≤ 2)).2.2.1
  rcases le_or_gt (-1 : ℝ) s_last with hge | hlt
  · exact lt_of_le_of_lt hge hinter
  · have hrl : vertexRoots w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 :=
      vertexRoots_last_eq_zero_of_eval_zero w hp0
    have hv_neg : evalForwardTree (-1) w < 0 :=
      evalForwardTree_neg_of_pole_lt_lt_root (k := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        hlt (by rw [hrl]; norm_num)
    have hq_ne : evalIntPoly (forwardVertex w).2 s'_last ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := (evalIntPoly_snd_eq_zero_iff w s'_last).mp h0
      have hle : vertexPoles w m ≤ s_last :=
        (vertexPoles_strictMono w).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt m.2))
      linarith [hm, hinter, hle]
    have hs'_root : evalIntPoly (forwardVertex (subtreeRightPath w 2)).2 s'_last = 0 := by
      dsimp only [s'_last]; rw [subtreeRightPoles_apply, evalIntPoly_snd_eq_zero_iff]
      exact ⟨_, rfl⟩
    rw [evalIntPoly_subtreeRightPath_snd w (by decide : 2 ≤ 2) s'_last] at hs'_root
    norm_num at hs'_root
    have hs'_eqn : s'_last + evalForwardTree s'_last w = -1 := by
      rw [evalForwardTree_apply, evalIntRat_apply]
      field_simp [hq_ne]; linarith [hs'_root]
    have h1_mem : (-1 : ℝ) ∈ Set.Ioi s_last := hlt
    have hs'_mem : s'_last ∈ Set.Ioi s_last := hinter
    by_contra hle
    have hge_val := (strictMonoOn_add_evalForwardTree_Ioi w).monotoneOn hs'_mem h1_mem
      (le_of_not_gt hle)
    linarith [hs'_eqn, hv_neg]

private theorem exists_base_vertex_for_lt_neg_one (w₀ : List Bool) {α : ℝ} (_hα : α < -1) :
    ∃ pre₀ : List Bool,
      let v₀ := pre₀ ++ w₀
      (forwardVertex v₀).1.eval 0 = 0 ∧
      2 ≤ (forwardVertex v₀).2.natDegree ∧
      vertexPoles v₀ ⟨0, (forwardVertex_props v₀).one_le_natDegree⟩ < α ∧
      -1 < vertexPoles v₀ ⟨(forwardVertex v₀).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props v₀).one_le_natDegree Nat.one_pos⟩ := by
  let w_a := subtreeRightPath w₀ 2
  have ha_p0 : (forwardVertex w_a).1.eval 0 = 0 := by
    rw [show w_a = subtreeRightPath w₀ 2 from rfl, forwardVertex_subtreeRightPath,
      forwardPhi1_iter_phi0_eq w₀ (by decide : 2 ≤ 2)]
    simp
  let w_b := subtreeRightPath w_a 2
  have hb_deg : 2 ≤ (forwardVertex w_b).2.natDegree := by
    have h1 := natDegree_subtreeRightPath w_a (by decide : 2 ≤ 2)
    have h2 := (forwardVertex_props w_a).one_le_natDegree
    change (forwardVertex w_b).2.natDegree = (forwardVertex w_a).2.natDegree + 1 at h1
    omega
  have hb_last : -1 < vertexPoles w_b ⟨(forwardVertex w_b).2.natDegree - 1,
      Nat.sub_lt (forwardVertex_props w_b).one_le_natDegree Nat.one_pos⟩ :=
    neg_one_lt_largestPole_subtreeRightPath_two_of_eval_zero w_a ha_p0
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atBot.mp (tendsto_subtreeRightPoles_zero w_b) (α - 1)
  let N := K + 2
  have hN : 2 ≤ N := by omega
  have hlt_α : subtreeRightPoles w_b N hN 0 < α := by
    have hle := hK K le_rfl
    linarith
  let v₀ := subtreeRightPath w_b N
  have hv₀_eq : ∃ pre₀ : List Bool, v₀ = pre₀ ++ w₀ := by
    refine ⟨(List.replicate (N - 1) true ++ [false]) ++
        (List.replicate 1 true ++ [false]) ++ (List.replicate 1 true ++ [false]), ?_⟩
    simp only [v₀, w_b, w_a, subtreeRightPath_eq_append, List.append_assoc]
  obtain ⟨pre₀, hpre₀⟩ := hv₀_eq
  refine ⟨pre₀, ?_⟩
  rw [← hpre₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show v₀ = subtreeRightPath w_b N from rfl, forwardVertex_subtreeRightPath,
      forwardPhi1_iter_phi0_eq w_b hN]
    simp
  · have hdeg := natDegree_subtreeRightPath w_b hN
    change (forwardVertex v₀).2.natDegree = (forwardVertex w_b).2.natDegree + 1 at hdeg
    omega
  · simpa [v₀, subtreeRightPoles_apply] using hlt_α
  · have hdeg := natDegree_subtreeRightPath w_b hN
    have hinter := (subtreeRightPoles_interlace w_b hN).2.2.1
    have hs'_eq : vertexPoles v₀ ⟨(forwardVertex v₀).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props v₀).one_le_natDegree Nat.one_pos⟩ =
        subtreeRightPoles w_b N hN ⟨(forwardVertex w_b).2.natDegree, Nat.lt_succ_self _⟩ := by
      simp only [v₀, subtreeRightPoles_apply]
      congr 1; ext; dsimp only; omega
    rw [hs'_eq]
    exact lt_trans hb_last hinter

private theorem exists_interval_of_lt_neg_one_not_pole (v₀ : List Bool) {α : ℝ}
    (h0_lt : vertexPoles v₀ ⟨0, (forwardVertex_props v₀).one_le_natDegree⟩ < α)
    (hlt_last : α < vertexPoles v₀ ⟨(forwardVertex v₀).2.natDegree - 1,
      Nat.sub_lt (forwardVertex_props v₀).one_le_natDegree Nat.one_pos⟩)
    (hnot : evalIntPoly (forwardVertex v₀).2 α ≠ 0) :
    ∃ (j : Fin (forwardVertex v₀).2.natDegree) (hj : j.1 + 1 < (forwardVertex v₀).2.natDegree),
      α ∈ Set.Ioo (vertexPoles v₀ j) (vertexPoles v₀ ⟨j.1 + 1, hj⟩) := by
  let n := (forwardVertex v₀).2.natDegree
  have hn := (forwardVertex_props v₀).one_le_natDegree
  let S := Finset.univ.filter (fun m : Fin n ↦ vertexPoles v₀ m < α)
  have hne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lt⟩⟩
  let j := S.max' hne
  have hj_mem : vertexPoles v₀ j < α := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hj_lt : j.1 < n - 1 := by
    by_contra hge
    have hj_eq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      have := j.2; ext; dsimp only; omega
    rw [hj_eq] at hj_mem
    linarith
  have hj1 : j.1 + 1 < n := by omega
  have hnext_not_lt : ¬ vertexPoles v₀ ⟨j.1 + 1, hj1⟩ < α := by
    intro hlt
    have hle := Finset.le_max' S ⟨j.1 + 1, hj1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact absurd hle (not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self j.1)))
  have hnext_ne : vertexPoles v₀ ⟨j.1 + 1, hj1⟩ ≠ α := fun heq ↦
    hnot ((evalIntPoly_snd_eq_zero_iff v₀ α).mpr ⟨⟨j.1 + 1, hj1⟩, heq.symm⟩)
  exact ⟨j, hj1, hj_mem, lt_of_le_of_ne (le_of_not_gt hnext_not_lt) hnext_ne.symm⟩

private theorem evalForwardTree_subtreeRightPath_eq_div (w : List Bool) {b : ℕ} (hb : 2 ≤ b)
    {x : ℝ} (hq : evalIntPoly (forwardVertex w).2 x ≠ 0)
    (hden : x + ((b : ℝ) - 1) + evalForwardTree x w ≠ 0) :
    evalForwardTree x (subtreeRightPath w b) = x / (x + ((b : ℝ) - 1) + evalForwardTree x w) := by
  have hpoly := evalIntPoly_subtreeRightPath_snd w hb x
  have hden_poly : evalIntPoly (forwardVertex (subtreeRightPath w b)).2 x =
      (x + ((b : ℝ) - 1) + evalForwardTree x w) * evalIntPoly (forwardVertex w).2 x := by
    rw [hpoly, evalForwardTree_apply, evalIntRat_apply]
    field_simp [hq]; ring
  have hq' : evalIntPoly (forwardVertex (subtreeRightPath w b)).2 x ≠ 0 := by
    rw [hden_poly]; exact mul_ne_zero hden hq
  have hnum : evalIntPoly (forwardVertex (subtreeRightPath w b)).1 x =
      x * evalIntPoly (forwardVertex w).2 x := by
    rw [forwardVertex_subtreeRightPath, forwardPhi1_iter_phi0_eq w hb]
    simp
  rw [evalForwardTree_apply, evalIntRat_apply, hnum, hden_poly]
  field_simp [hq, hden]

private theorem deriv_add_subtreeRightPath_gt (w : List Bool) {b : ℕ} (hb : 2 ≤ b)
    {α x : ℝ} (hα : α < -1) (hx_le : x ≤ α)
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0)
    (hD_pos : 0 < x + ((b : ℝ) - 1) + evalForwardTree x w)
    (hD_lt : x + ((b : ℝ) - 1) + evalForwardTree x w < 1) :
    (-α) * deriv (fun t ↦ t + evalForwardTree t w) x <
      deriv (fun t ↦ t + evalForwardTree t (subtreeRightPath w b)) x := by
  let w' := subtreeRightPath w b
  let D : ℝ → ℝ := fun t ↦ t + ((b : ℝ) - 1) + evalForwardTree t w
  have hDx_ne : D x ≠ 0 := hD_pos.ne'
  have hpoly := evalIntPoly_subtreeRightPath_snd w hb x
  have hq'_ne : evalIntPoly (forwardVertex w').2 x ≠ 0 := by
    have heq : evalIntPoly (forwardVertex w').2 x = D x * evalIntPoly (forwardVertex w).2 x := by
      dsimp only [D, w']; rw [hpoly, evalForwardTree_apply, evalIntRat_apply]
      field_simp [hq]; ring
    rw [heq]; exact mul_ne_zero hDx_ne hq
  let U : Set ℝ := {t : ℝ |
      ((forwardVertex w).2.map (Int.castRingHom ℝ)).eval t ≠ 0 ∧
      ((forwardVertex w').2.map (Int.castRingHom ℝ)).eval t ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage ((forwardVertex w).2.map (Int.castRingHom ℝ)).continuous).inter
      (isOpen_ne.preimage ((forwardVertex w').2.map (Int.castRingHom ℝ)).continuous)
  have hx_U : x ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, ← evalIntPoly_apply] using ⟨hq, hq'_ne⟩
  have hev_eq : (fun t ↦ t + evalForwardTree t w') =ᶠ[𝓝 x] fun t ↦ t + t / D t := by
    filter_upwards [hU_open.mem_nhds hx_U] with t ht
    have ht1 : evalIntPoly (forwardVertex w).2 t ≠ 0 := by
      simpa only [evalIntPoly_apply] using ht.1
    have ht2 : evalIntPoly (forwardVertex w').2 t ≠ 0 := by
      simpa only [evalIntPoly_apply] using ht.2
    have hDt_ne : D t ≠ 0 := by
      intro h0
      apply ht2
      have hpt := evalIntPoly_subtreeRightPath_snd w hb t
      have heq : evalIntPoly (forwardVertex w').2 t = D t * evalIntPoly (forwardVertex w).2 t := by
        dsimp only [D, w']; rw [hpt, evalForwardTree_apply, evalIntRat_apply]
        field_simp [ht1]; ring
      rw [h0, zero_mul] at heq
      exact heq
    rw [show w' = subtreeRightPath w b from rfl,
      evalForwardTree_subtreeRightPath_eq_div w hb ht1 hDt_ne]
  have hv_deriv : HasDerivAt (fun t ↦ evalForwardTree t w)
      (deriv (fun t ↦ evalForwardTree t w) x) x := by
    have hd := hasDerivAt_evalForwardTree w hq
    rw [← hd.deriv] at hd
    exact hd
  have hg_deriv : HasDerivAt (fun t ↦ t + evalForwardTree t w)
      (1 + deriv (fun t ↦ evalForwardTree t w) x) x :=
    (hasDerivAt_id x).add hv_deriv
  have hD_deriv : HasDerivAt D (deriv (fun t ↦ t + evalForwardTree t w) x) x := by
    have hD_eq : D = fun t ↦ (t + evalForwardTree t w) + ((b : ℝ) - 1) := by
      ext t; dsimp only [D]; ring
    rw [hD_eq, hg_deriv.deriv]
    exact hg_deriv.add_const ((b : ℝ) - 1)
  have hdiv_deriv : HasDerivAt (fun t ↦ t / D t)
      ((1 * D x - x * deriv (fun t ↦ t + evalForwardTree t w) x) / D x ^ 2) x :=
    (hasDerivAt_id x).div hD_deriv hDx_ne
  have hg'_deriv : HasDerivAt (fun t ↦ t + evalForwardTree t w')
      (1 + (1 * D x - x * deriv (fun t ↦ t + evalForwardTree t w) x) / D x ^ 2) x :=
    ((hasDerivAt_id x).add hdiv_deriv).congr_of_eventuallyEq hev_eq
  rw [hg'_deriv.deriv]
  have hv'_pos : 0 < deriv (fun t ↦ evalForwardTree t w) x := deriv_evalForwardTree_pos w hq
  have hg'_pos : 0 < deriv (fun t ↦ t + evalForwardTree t w) x := by
    rw [hg_deriv.deriv]; linarith
  have hneg_x_ge : -α ≤ -x := by linarith
  have hD2_pos : 0 < D x ^ 2 := sq_pos_of_ne_zero hDx_ne
  have hD2_lt : D x ^ 2 < 1 := by nlinarith
  have hstep1 : (-α) * deriv (fun t ↦ t + evalForwardTree t w) x <
      ((-x) * deriv (fun t ↦ t + evalForwardTree t w) x) / D x ^ 2 := by
    rw [lt_div_iff₀ hD2_pos]
    have h1 : (-α) * deriv (fun t ↦ t + evalForwardTree t w) x * D x ^ 2 <
        (-α) * deriv (fun t ↦ t + evalForwardTree t w) x * 1 :=
      mul_lt_mul_of_pos_left hD2_lt (mul_pos (by linarith) hg'_pos)
    have h2 : (-α) * deriv (fun t ↦ t + evalForwardTree t w) x ≤
        (-x) * deriv (fun t ↦ t + evalForwardTree t w) x :=
      mul_le_mul_of_nonneg_right hneg_x_ge hg'_pos.le
    linarith
  have hform : 1 + (1 * D x - x * deriv (fun t ↦ t + evalForwardTree t w) x) / D x ^ 2 =
      (1 + 1 / D x) + ((-x) * deriv (fun t ↦ t + evalForwardTree t w) x) / D x ^ 2 := by
    field_simp [hDx_ne]; ring
  have hpos_term : 0 < 1 + 1 / D x := by positivity
  linarith [hform, hstep1, hpos_term]

/-- Theorem 1.2 (`\label{th:dense}`): For any subtree rooted at `w₀`, the set of all poles of
vertices in the subtree is dense in `(-∞, -1]`. -/
theorem Iic_neg_one_subset_closure_subtree_poles (w₀ : List Bool) :
    Set.Iic (-1 : ℝ) ⊆
      closure {x : ℝ | ∃ pre : List Bool, evalIntPoly (forwardVertex (pre ++ w₀)).2 x = 0} := by
  let R : Set ℝ := {x : ℝ | ∃ pre : List Bool, evalIntPoly (forwardVertex (pre ++ w₀)).2 x = 0}
  suffices hio : Set.Iio (-1 : ℝ) ⊆ closure R by
    rw [← closure_Iio (-1 : ℝ)]
    exact closure_minimal hio isClosed_closure
  intro α hα
  have hα_lt : α < -1 := Set.mem_Iio.mp hα
  by_contra hnot_cl
  have hnot_R : α ∉ R := fun hR ↦ hnot_cl (subset_closure hR)
  have hnot_cl' := hnot_cl
  rw [Metric.mem_closure_iff] at hnot_cl'
  push Not at hnot_cl'
  obtain ⟨ε, hε, hball⟩ := hnot_cl'
  obtain ⟨pre₀, hv₀_p0, hv₀_deg, hv₀_0, hv₀_last⟩ := exists_base_vertex_for_lt_neg_one w₀ hα_lt
  let v₀ := pre₀ ++ w₀
  have hv₀_not : evalIntPoly (forwardVertex v₀).2 α ≠ 0 :=
    fun h0 ↦ hnot_R ⟨pre₀, h0⟩
  obtain ⟨j, hj, hα_mem⟩ :=
    exists_interval_of_lt_neg_one_not_pole v₀ hv₀_0 (lt_trans hα_lt hv₀_last) hv₀_not
  have hnot_wSeq : ∀ m : ℕ, evalIntPoly (forwardVertex (wSeq v₀ α m)).2 α ≠ 0 := by
    intro m h0
    obtain ⟨prem, hprem⟩ := wSeq_eq_append v₀ α m
    apply hnot_R
    refine ⟨prem ++ pre₀, ?_⟩
    simpa [v₀, hprem, List.append_assoc] using h0
  let u : ℕ → List Bool := fun m ↦ wSeq v₀ α (m + 1)
  have hu_mem : ∀ m : ℕ, ∃ k : Fin (forwardVertex (u m)).2.natDegree,
      vertexPoles (u m) k < α ∧ α < vertexRoots (u m) k := by
    intro m
    induction m with
    | zero => exact wSeq_one_invariant v₀ hv₀_p0 j hj hα_mem (hnot_wSeq 1)
    | succ m ih =>
      obtain ⟨k, hlo, hhi⟩ := ih
      obtain ⟨_, k', _, _, hζ_le, hr_gt, _⟩ :=
        step_invariant_of_pole_lt_lt_root (by linarith [hα_lt] : α < 0) hlo hhi
      have hdeg_eq : (forwardVertex (u (m + 1))).2.natDegree =
          (forwardVertex (subtreeRightPath (u m) (nextPoleDigit (u m) α))).2.natDegree := by
        dsimp only [u]; rw [wSeq_succ]
      let k'' : Fin (forwardVertex (u (m + 1))).2.natDegree :=
        ⟨k'.1, by rw [hdeg_eq]; exact k'.2⟩
      have hne : vertexPoles (u (m + 1)) k'' ≠ α := by
        intro heq
        have hpole := (evalIntPoly_snd_eq_zero_iff (u (m + 1)) _).mpr ⟨k'', rfl⟩
        rw [heq] at hpole
        exact hnot_wSeq (m + 2) hpole
      have hp_eq : vertexPoles (u (m + 1)) k'' =
          vertexPoles (subtreeRightPath (u m) (nextPoleDigit (u m) α)) k' :=
        vertexPoles_congr (wSeq_succ v₀ α (m + 1)) k''.2 k'.2 rfl
      have hr_eq : vertexRoots (u (m + 1)) k'' =
          vertexRoots (subtreeRightPath (u m) (nextPoleDigit (u m) α)) k' :=
        vertexRoots_congr (wSeq_succ v₀ α (m + 1)) k''.2 k'.2 rfl
      have hlo' : vertexPoles (u (m + 1)) k'' < α := by
        refine lt_of_le_of_ne ?_ hne
        rw [hp_eq]; exact hζ_le
      have hr' : α < vertexRoots (u (m + 1)) k'' := by
        rw [hr_eq]; exact hr_gt
      exact ⟨k'', hlo', hr'⟩
  choose idx hidx using hu_mem
  let ζ : ℕ → ℝ := fun m ↦ vertexPoles (u m) (idx m)
  have hstep_all : ∀ m : ℕ, 2 ≤ nextPoleDigit (u m) α ∧
      ζ m < ζ (m + 1) ∧
      ζ (m + 1) + evalForwardTree (ζ (m + 1)) (u m) =
        -((nextPoleDigit (u m) α : ℝ) - 1) := by
    intro m
    have hlo := (hidx m).1
    have hhi := (hidx m).2
    obtain ⟨hb, k', hk', hlt, hζ_le, hr_gt, heqn⟩ :=
      step_invariant_of_pole_lt_lt_root (by linarith [hα_lt] : α < 0) hlo hhi
    have hdeg_eq : (forwardVertex (u (m + 1))).2.natDegree =
        (forwardVertex (subtreeRightPath (u m) (nextPoleDigit (u m) α))).2.natDegree := by
      dsimp only [u]; rw [wSeq_succ]
    let k'' : Fin (forwardVertex (u (m + 1))).2.natDegree :=
      ⟨k'.1, by rw [hdeg_eq]; exact k'.2⟩
    have hcongr_p : vertexPoles (u (m + 1)) k'' =
        vertexPoles (subtreeRightPath (u m) (nextPoleDigit (u m) α)) k' :=
      vertexPoles_congr (wSeq_succ v₀ α (m + 1)) k''.2 k'.2 rfl
    have hcongr_r : vertexRoots (u (m + 1)) k'' =
        vertexRoots (subtreeRightPath (u m) (nextPoleDigit (u m) α)) k' :=
      vertexRoots_congr (wSeq_succ v₀ α (m + 1)) k''.2 k'.2 rfl
    have hk''_eq : k'' = idx (m + 1) := by
      have hrt := (hidx (m + 1)).2
      have hlo' := (hidx (m + 1)).1
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_idx | hgt_idx
      · have hlt_rt : vertexRoots (u (m + 1)) k'' < vertexPoles (u (m + 1)) (idx (m + 1)) := by
          have hk1 : k''.1 + 1 < (forwardVertex (u (m + 1))).2.natDegree :=
            lt_of_le_of_lt hlt_idx (idx (m + 1)).2
          have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
            (isAlternatingRootOrdering_vertexPoles_vertexRoots (u (m + 1)))).2.2.2.2.1
            k'' hk1
          have hle2 := (vertexPoles_strictMono _).monotone
            (Fin.le_def.mpr hlt_idx : ⟨k''.1 + 1, hk1⟩ ≤ idx (m + 1))
          exact lt_of_lt_of_le hrs hle2
        linarith [hcongr_r, hr_gt, hlt_rt, hlo']
      · have hle : vertexRoots (u (m + 1)) (idx (m + 1)) <
            vertexPoles (u (m + 1)) k'' := by
          have hi1 : (idx (m + 1)).1 + 1 < (forwardVertex (u (m + 1))).2.natDegree :=
            lt_of_le_of_lt hgt_idx k''.2
          have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
            (isAlternatingRootOrdering_vertexPoles_vertexRoots (u (m + 1)))).2.2.2.2.1
            (idx (m + 1)) hi1
          have hle2 := (vertexPoles_strictMono _).monotone
            (Fin.le_def.mpr hgt_idx : ⟨(idx (m + 1)).1 + 1, hi1⟩ ≤ k'')
          exact lt_of_lt_of_le hrs hle2
        linarith [hrt, hle, hcongr_p, hζ_le]
    refine ⟨hb, ?_, ?_⟩
    · dsimp only [ζ]; rw [← hk''_eq, hcongr_p]; exact hlt
    · dsimp only [ζ]; rw [← hk''_eq, hcongr_p]; exact heqn
  have hζ_strictMono : StrictMono ζ := strictMono_nat_of_lt_succ fun m ↦ (hstep_all m).2.1
  have hζ_in_R : ∀ m : ℕ, ζ m ∈ R := by
    intro m
    obtain ⟨prem, hprem⟩ := wSeq_eq_append v₀ α (m + 1)
    refine ⟨prem ++ pre₀, ?_⟩
    rw [List.append_assoc, ← hprem]
    exact (evalIntPoly_snd_eq_zero_iff (u m) (ζ m)).mpr ⟨idx m, rfl⟩
  have hζ_le_sub : ∀ m : ℕ, ζ m ≤ α - ε := by
    intro m
    have hnd : ε ≤ dist α (ζ m) := hball (ζ m) (hζ_in_R m)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hidx m).1)] at hnd
    linarith
  have hbdd : BddAbove (Set.range ζ) := ⟨α - ε, by rintro _ ⟨m, rfl⟩; exact hζ_le_sub m⟩
  let S := ⨆ m : ℕ, ζ m
  have hζ_lt_S : ∀ m : ℕ, ζ m < S := fun m ↦
    lt_of_lt_of_le (hζ_strictMono (Nat.lt_succ_self m)) (le_ciSup hbdd (m + 1))
  have hS_lt_α : S < α := lt_of_le_of_lt (ciSup_le hζ_le_sub) (by linarith)
  have hfree : ∀ m : ℕ, ∀ x ∈ Set.Icc S α, evalIntPoly (forwardVertex (u m)).2 x ≠ 0 := by
    intro m x hx h0
    obtain ⟨k, hk⟩ := (evalIntPoly_snd_eq_zero_iff (u m) x).mp h0
    have hlt_S := hζ_lt_S m
    rcases le_or_gt k.1 (idx m).1 with hle | hgt
    · have hmono := (vertexPoles_strictMono (u m)).monotone (Fin.le_def.mpr hle)
      linarith [hx.1, hk, hlt_S, hmono]
    · have hi1 : (idx m).1 + 1 < (forwardVertex (u m)).2.natDegree := lt_of_le_of_lt hgt k.2
      have hrs := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
        (isAlternatingRootOrdering_vertexPoles_vertexRoots (u m))).2.2.2.2.1 (idx m) hi1
      have hmono := (vertexPoles_strictMono (u m)).monotone
        (Fin.le_def.mpr hgt : ⟨(idx m).1 + 1, hi1⟩ ≤ k)
      linarith [hx.2, hk, (hidx m).2, hrs, hmono]
  have hderiv_lb : ∀ m : ℕ, ∀ x ∈ Set.Icc S α,
      (-α) ^ m < deriv (fun t ↦ t + evalForwardTree t (u m)) x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hq := hfree 0 x hx
      have hd := (hasDerivAt_id x).add (hasDerivAt_evalForwardTree (u 0) hq)
      rw [show (fun t ↦ t + evalForwardTree t (u 0)) =
          (id + fun t ↦ evalForwardTree t (u 0)) from rfl, hd.deriv]
      have hpos : 0 < fareyWronskian (forwardVertex (u 0)) x /
          evalIntPoly (forwardVertex (u 0)).2 x ^ 2 :=
        div_pos ((IsFareyWronskianPair_iff _).mp (forwardVertex_wronskian (u 0)) |>.1 x)
          (sq_pos_of_ne_zero hq)
      simpa using hpos
    | succ m ih =>
      intro x hx
      have hqm := hfree m x hx
      have hb := (hstep_all m).1
      have hζ1 := (hstep_all m).2.1
      have heqn := (hstep_all m).2.2
      have hζ_lt_x : ζ (m + 1) < x := lt_of_lt_of_le (hζ_lt_S (m + 1)) hx.1
      have hD_pos : 0 < x + ((nextPoleDigit (u m) α : ℝ) - 1) + evalForwardTree x (u m) := by
        have hlt_f := add_evalForwardTree_lt_of_pole_lt_lt_root (hidx m).2 hζ1 hx.2 hζ_lt_x
        linarith
      have hD_lt : x + ((nextPoleDigit (u m) α : ℝ) - 1) + evalForwardTree x (u m) < 1 := by
        have hneg_add : α + evalForwardTree α (u m) < 0 :=
          add_neg (by linarith [hα_lt])
            (evalForwardTree_neg_of_pole_lt_lt_root (hidx m).1 (hidx m).2)
        have hb_cast := nextPoleDigit_cast_of_neg (u m) hneg_add
        have hlt_fl : α + evalForwardTree α (u m) < (⌊α + evalForwardTree α (u m)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hle_f : x + evalForwardTree x (u m) ≤ α + evalForwardTree α (u m) := by
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact le_rfl
          · exact (add_evalForwardTree_lt_of_pole_lt_lt_root (hidx m).2
              (lt_trans hζ1 hζ_lt_x) le_rfl hx_lt).le
        linarith
      have hstep_deriv := deriv_add_subtreeRightPath_gt (u m) hb hα_lt hx.2 hqm hD_pos hD_lt
      have hih := ih x hx
      have hmul : (-α) ^ (m + 1) < (-α) * deriv (fun t ↦ t + evalForwardTree t (u m)) x := by
        rw [pow_succ']
        exact mul_lt_mul_of_pos_left hih (by linarith [hα_lt])
      simpa [u, wSeq_succ] using lt_trans hmul hstep_deriv
  have hbound : ∀ m : ℕ, (-α) ^ m * (α - S) < 1 := by
    intro m
    let g : ℝ → ℝ := fun t ↦ t + evalForwardTree t (u m)
    have hcont : ContinuousOn g (Set.Icc S α) := by
      refine continuousOn_id.add ?_
      have heq : (fun t ↦ evalForwardTree t (u m)) =
          fun t ↦ ((forwardVertex (u m)).1.map (Int.castRingHom ℝ)).eval t /
            ((forwardVertex (u m)).2.map (Int.castRingHom ℝ)).eval t := by
        ext t; rw [evalForwardTree_apply, evalIntRat_apply, evalIntPoly_apply, evalIntPoly_apply]
      rw [heq]
      exact ContinuousOn.div
        (Polynomial.continuousOn ((forwardVertex (u m)).1.map (Int.castRingHom ℝ)))
        (Polynomial.continuousOn ((forwardVertex (u m)).2.map (Int.castRingHom ℝ)))
        fun t ht ↦ by simpa only [← evalIntPoly_apply] using hfree m t ht
    have hdiff : ∀ x ∈ Set.Ioo S α, HasDerivAt g (deriv g x) x := by
      intro x hx
      have hqx := hfree m x ⟨hx.1.le, hx.2.le⟩
      have hd := (hasDerivAt_id x).add (hasDerivAt_evalForwardTree (u m) hqx)
      have hd' : HasDerivAt g (1 + fareyWronskian (forwardVertex (u m)) x /
          evalIntPoly (forwardVertex (u m)).2 x ^ 2) x := hd
      rw [hd'.deriv]
      exact hd'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ deriv g x) hS_lt_α hcont hdiff
    have hderiv_c := hderiv_lb m c ⟨hc.1.le, hc.2.le⟩
    have hmul_c : (-α) ^ m * (α - S) < g α - g S := by
      have hpos : 0 < α - S := sub_pos.mpr hS_lt_α
      have heq_sub : deriv g c * (α - S) = g α - g S := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      linarith [mul_lt_mul_of_pos_right hderiv_c hpos]
    have hS_lt_g : g (ζ (m + 1)) < g S :=
      add_evalForwardTree_lt_of_pole_lt_lt_root (hidx m).2 (hstep_all m).2.1
        hS_lt_α.le (hζ_lt_S (m + 1))
    have hneg_add : α + evalForwardTree α (u m) < 0 :=
      add_neg (by linarith [hα_lt])
        (evalForwardTree_neg_of_pole_lt_lt_root (hidx m).1 (hidx m).2)
    have hb_cast := nextPoleDigit_cast_of_neg (u m) hneg_add
    have hlt_fl : α + evalForwardTree α (u m) < (⌊α + evalForwardTree α (u m)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hg_ub : g α - g S < 1 := by
      have heqn := (hstep_all m).2.2
      change g (ζ (m + 1)) = -((nextPoleDigit (u m) α : ℝ) - 1) at heqn
      change α + evalForwardTree α (u m) - g S < 1
      linarith
    exact lt_trans hmul_c hg_ub
  have hlim : Tendsto (fun m : ℕ ↦ (-α) ^ m * (α - S)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith [hα_lt] : 1 < -α)).atTop_mul_const
      (sub_pos.mpr hS_lt_α)
  obtain ⟨m, hm⟩ := (hlim.eventually (eventually_ge_atTop 1)).exists
  exact absurd (hbound m) (not_lt.mpr hm)

/-! ### Concrete irrational finite expansion (`FirstDraft.tex:420`) -/

/-- Concrete irrational finite-expansion example (`FirstDraft.tex:420`): `1 + √14 / 2` is
irrational, `[6, 2]_{1 + √14 / 2} = 1 / 3`, and `(T_{1 + √14 / 2})^[2] (1 / 3) = 0`. -/
theorem forwardBracket_six_two_sqrt_fourteen :
    Irrational (1 + Real.sqrt 14 / 2) ∧
      evalIntRat (forwardBracket [6, 2]) (1 + Real.sqrt 14 / 2) = 1 / 3 ∧
      (forwardGaussMap (1 + Real.sqrt 14 / 2))^[2] (1 / 3) = 0 := by
  have hnot_sq : ¬ IsSquare (14 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk_lt : k < 4 := by nlinarith
    interval_cases k <;> norm_num at hk
  have hirr : Irrational (1 + Real.sqrt 14 / 2) := by
    have h1 :=
      ((irrational_sqrt_natCast_iff.mpr hnot_sq).div_natCast (m := 2) (by decide)).natCast_add 1
    simpa [add_comm] using h1
  let x : ℝ := 1 + Real.sqrt 14 / 2
  have hx_pos : 0 < x := by positivity
  have hsq : Real.sqrt 14 * Real.sqrt 14 = 14 := Real.mul_self_sqrt (by norm_num)
  have hquad : 2 * x ^ 2 = 4 * x + 5 := by
    dsimp only [x]
    nlinarith [hsq]
  obtain ⟨hp2, hq2⟩ := evalIntPoly_nonneg_pos_forwardBracket hx_pos [2]
  have h2 : evalIntRat (forwardBracket [2]) x = x / (x + 1) := by
    rw [forwardBracket_singleton, evalRat_forwardPhi1_iter_one (by decide) hx_pos]
    norm_num; ring
  have h62 : evalIntRat (forwardBracket [6, 2]) x = 1 / 3 := by
    rw [forwardBracket_cons_cons, evalRat_forwardPhi1_iter_phi0 (by decide) hx_pos hp2 hq2, h2]
    have hden1 : x + 1 ≠ 0 := by linarith
    have hden2 : x + ((6 : ℕ) : ℝ) - 1 + x / (x + 1) ≠ 0 := by
      have hdiv : 0 < x / (x + 1) := by positivity
      norm_num; linarith
    norm_num at hden2 ⊢
    field_simp [hden1, hden2]
    nlinarith [hquad]
  have hT1 : forwardGaussMap x (1 / 3) = evalIntRat (forwardBracket [2]) x := by
    have h2_pos : 0 < evalIntRat (forwardBracket [2]) x := by rw [h2]; positivity
    have h2_lt : evalIntRat (forwardBracket [2]) x < 1 := by
      rw [h2, div_lt_one (by linarith)]; linarith
    have hstep := (forwardGaussMap_evalForwardTree_bracket_cons (a := 6) (l := [2])
      (List.cons_ne_nil _ _) hx_pos h2_pos h2_lt).1
    change forwardGaussMap x (evalIntRat (forwardBracket [6, 2]) x) =
      evalIntRat (forwardBracket [2]) x at hstep
    rwa [h62] at hstep
  have hT2 : (forwardGaussMap x)^[2] (1 / 3) = 0 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hT1]
    exact (forwardGaussMap_evalForwardTree_bracket_one (a := 2) (by decide) hx_pos).1
  exact ⟨hirr, h62, hT2⟩

end Papers.arxiv_2512_11595
