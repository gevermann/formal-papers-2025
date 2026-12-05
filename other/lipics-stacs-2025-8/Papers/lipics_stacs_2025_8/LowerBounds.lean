module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.MPPC
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MP-NSR Size Lower Bounds and Non-Deducibility Results

This module formalizes Section 6.3 and Section 6.4 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* **Theorem 25** (`theorem25_bvp_size_lower_bound`): any `MP-NSR` refutation of the simplified
  tropical Binary Value Principle `x^k = c` (`c : ℚ`) has size strictly greater than `k`.
* **Theorem 26** (`theorem26_eq01_non_derivable`): replacing dual-variable Boolean axioms by the
  single-variable axiom `(01/E)` (`x^2 ⊕ 1 = x`) cannot derive `Γ ⊕ c ≤ x ⊕ Δ` in `MP-NS`
  for any `c : TropVal` and any `Γ ≻ Δ`.
* **Theorem 27** (`theorem27_square_non_derivable`): `Γ ⊕ x^2 ≤ 0 ⊕ Δ` is not derivable in
  `MP-NSR` from `bool01Axioms` for any `Γ ≻ Δ`, ruling out a direct simulation of `(⊙RES)`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section Helpers

theorem X_pow_eq_monomial {V : Type*} (v : V) (k : ℕ) :
    (X v : TropPoly V) ^ k = monomial (Finsupp.single v k) (1 : TropVal) := by
  induction k with
  | zero =>
    rw [pow_zero, Finsupp.single_zero, MvPolynomial.monomial_zero', map_one]
  | succ k ih =>
    rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      Finsupp.single_add]

theorem coeff_term_mul_monomial {V : Type*} [DecidableEq V] (t : TropTerm V) (d : V →₀ ℕ)
    (a : TropVal) (m : V →₀ ℕ) :
    (t.toPoly * monomial d a).coeff m =
      if t.monom + d = m then MinTropical.trop t.coeff * a else 0 := by
  rw [TropTerm.toPoly_def, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]

theorem coeff_term_mul_monomial_eq_of {V : Type*} (t : TropTerm V) (d m : V →₀ ℕ) (a : TropVal)
    (hm : t.monom + d = m) :
    (t.toPoly * monomial d a).coeff m = MinTropical.trop t.coeff * a := by
  classical
  rw [coeff_term_mul_monomial]
  simp [hm]

theorem coeff_term_mul_monomial_ne_zero {V : Type*} {t : TropTerm V} {d : V →₀ ℕ} {a : TropVal}
    {m : V →₀ ℕ} (hne : (t.toPoly * monomial d a).coeff m ≠ 0) :
    ∃ q : ℚ, t.coeff = (q : WithTop ℚ) ∧ m = t.monom + d ∧
      (t.toPoly * monomial d a).coeff m = ofRat q * a := by
  classical
  rw [coeff_term_mul_monomial] at hne
  split_ifs at hne with hm
  · have htf : t.coeff ≠ ⊤ := by
      intro htop
      apply hne
      simp [htop]
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 htf
    refine ⟨q, hq.symm, hm.symm, ?_⟩
    rw [coeff_term_mul_monomial_eq_of t d m a hm, ← hq]
    rfl
  · contradiction

theorem coeff_term_mul_add_ne_zero {V : Type*} {t : TropTerm V} {u w : V} {m : V →₀ ℕ}
    (hne : (t.toPoly * (X u + X w)).coeff m ≠ 0) :
    ∃ q : ℚ, t.coeff = (q : WithTop ℚ) ∧
      ((m = t.monom + Finsupp.single u 1 ∨ m = t.monom + Finsupp.single w 1) ∧
        (t.toPoly * (X u + X w)).coeff m = ofRat q) := by
  rw [mul_add, trop_coeff_add] at hne
  rcases le_total ((t.toPoly * X u).coeff m) ((t.toPoly * X w).coeff m) with hle | hle
  · have hmin : (t.toPoly * X u).coeff m + (t.toPoly * X w).coeff m =
        (t.toPoly * X u).coeff m := min_eq_left hle
    rw [hmin] at hne
    rw [MvPolynomial.X] at hne
    obtain ⟨q, hq, hm, hval⟩ := coeff_term_mul_monomial_ne_zero hne
    refine ⟨q, hq, Or.inl hm, ?_⟩
    rw [mul_add, trop_coeff_add, hmin, MvPolynomial.X, hval, mul_one]
  · have hmin : (t.toPoly * X u).coeff m + (t.toPoly * X w).coeff m =
        (t.toPoly * X w).coeff m := min_eq_right hle
    rw [hmin] at hne
    rw [MvPolynomial.X] at hne
    obtain ⟨q, hq, hm, hval⟩ := coeff_term_mul_monomial_ne_zero hne
    refine ⟨q, hq, Or.inr hm, ?_⟩
    rw [mul_add, trop_coeff_add, hmin, MvPolynomial.X, hval, mul_one]

theorem coeff_lt_of_strictSucc_bound {V : Type*} {L R : TropPoly V}
    (h : strictSucc L R) {m : V →₀ ℕ} {bound : ℚ} (hL : L.coeff m ≤ ofRat bound) :
    m ∈ R.support ∧ (R.coeff m).untrop.untopD 0 < bound := by
  have hL_ne : L.coeff m ≠ 0 := by
    intro h0
    rw [h0] at hL
    exact absurd (le_antisymm (MinTropical.le_zero (ofRat bound)) hL) (ofRat_ne_zero bound)
  have hlt : R.coeff m < L.coeff m := strictSucc_iff.1 h m hL_ne
  have hR_lt : R.coeff m < ofRat bound := lt_of_lt_of_le hlt hL
  have hR_ne : R.coeff m ≠ 0 := by
    intro h0
    rw [h0] at hR_lt
    exact absurd hR_lt (not_lt_of_ge (MinTropical.le_zero _))
  obtain ⟨q, hq⟩ := eq_ofRat_of_ne_zero hR_ne
  refine ⟨MvPolynomial.mem_support_iff.2 hR_ne, ?_⟩
  rw [hq, untrop_ofRat, WithTop.untopD_coe]
  rw [hq, ofRat_lt_ofRat] at hR_lt
  exact hR_lt

private theorem list_exists_fin_rhs_eq {V : Type*} (m : V →₀ ℕ) :
    ∀ (l : List (AlgStep V)),
      (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m ≠ 0 →
      ∃ i : Fin l.length,
        (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m =
          (l[i].term.toPoly * l[i].ineq.2).coeff m
  | [], h => by simp at h
  | a :: t, h => by
    rw [List.map_cons, List.sum_cons, trop_coeff_add] at h ⊢
    change min ((a.term.toPoly * a.ineq.2).coeff m)
        ((t.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m) ≠ 0 at h
    rcases le_total ((a.term.toPoly * a.ineq.2).coeff m)
        ((t.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m) with hle | hle
    · exact ⟨⟨0, Nat.succ_pos _⟩, min_eq_left hle⟩
    · have ht_ne : (t.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m ≠ 0 := by
        intro h0
        rw [min_eq_right hle, h0] at h
        exact h rfl
      obtain ⟨j, hj⟩ := list_exists_fin_rhs_eq m t ht_ne
      refine ⟨j.succ, ?_⟩
      change min _ _ = _
      rw [min_eq_right hle, hj]
      rfl

theorem exists_step_fin_rhs_eq {V : Type*} (comb : AlgCombination V) {m : V →₀ ℕ}
    (hm : m ∈ comb.rhs.support) :
    ∃ i : Fin comb.steps.length,
      comb.rhs.coeff m = (comb.steps[i].term.toPoly * comb.steps[i].ineq.2).coeff m :=
  list_exists_fin_rhs_eq m comb.steps (MvPolynomial.mem_support_iff.1 hm)

private theorem list_lhs_coeff_le {V : Type*} (m : V →₀ ℕ) :
    ∀ (l : List (AlgStep V)) (i : Fin l.length),
      (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.1).sum.coeff m ≤
        (l[i].term.toPoly * l[i].ineq.1).coeff m
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => by
    rw [List.map_cons, List.sum_cons, trop_coeff_add]
    exact min_le_left _ _
  | _ :: t, ⟨k + 1, hk⟩ => by
    rw [List.map_cons, List.sum_cons, trop_coeff_add]
    exact (min_le_right _ _).trans (list_lhs_coeff_le m t ⟨k, Nat.succ_lt_succ_iff.1 hk⟩)

theorem lhs_coeff_le_step {V : Type*} (comb : AlgCombination V) (i : Fin comb.steps.length)
    (m : V →₀ ℕ) :
    comb.lhs.coeff m ≤ (comb.steps[i].term.toPoly * comb.steps[i].ineq.1).coeff m :=
  list_lhs_coeff_le m comb.steps i

theorem rhs_coeff_eq_ofRat_of_mem {V : Type*} {comb : AlgCombination V} {m : V →₀ ℕ}
    (hm : m ∈ comb.rhs.support) :
    comb.rhs.coeff m = ofRat ((comb.rhs.coeff m).untrop.untopD 0) := by
  obtain ⟨q, hq⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
  simp [hq]

end Helpers

section Theorem25

/-- Positive literal `((), true)` representing `x` over `Unit`. -/
abbrev litT : Literal Unit := ((), true)

/-- Negative literal `((), false)` representing `\bar{x}` over `Unit`. -/
abbrev litF : Literal Unit := ((), false)

theorem litT_ne_litF : litT ≠ litF := by decide

/-- Axiom system for the simplified tropical Binary Value Principle `x^k = c` over `{0, 1}`
dual variables. -/
@[expose] noncomputable def bvpAxioms (k : ℕ) (c : ℚ) : Set (TropIneq (Literal Unit)) :=
  bool01Axioms Unit ∪ {(X litT ^ k, C (ofRat c)), (C (ofRat c), X litT ^ k)}

/-- Seven cases `(12)–(18)` for how a monomial in `g` arises in a refutation of `x^k = c`. -/
inductive BVPEdgeKind
  | c12 | c13 | c14 | c15 | c16 | c17 | c18
  deriving DecidableEq

/-- Upper bound offset on `c(next) - c(m)` for each edge case `(19)–(25)`. -/
@[expose] def bvpDeltaBound (c : ℚ) : BVPEdgeKind → ℚ
  | .c12 | .c13 | .c14 => 0
  | .c15 => -1
  | .c16 => 1
  | .c17 => -c
  | .c18 => c

/-- Change in `litT`-degree along each edge case. -/
@[expose] def bvpDeltaT (k : ℕ) : BVPEdgeKind → ℤ
  | .c12 => 1
  | .c13 => -1
  | .c14 => 0
  | .c15 => 1
  | .c16 => -1
  | .c17 => (k : ℤ)
  | .c18 => -(k : ℤ)

/-- Change in `litF`-degree along each edge case. -/
@[expose] def bvpDeltaF : BVPEdgeKind → ℤ
  | .c12 | .c13 | .c17 | .c18 => 0
  | .c14 => -1
  | .c15 => 1
  | .c16 => -1

/-- Inequality shape expected for each `BVPEdgeKind`. -/
@[expose] noncomputable def bvpExpectedIneq (k : ℕ) (c : ℚ) :
    BVPEdgeKind → TropIneq (Literal Unit)
  | .c12 => (X litT + X litF, 1)
  | .c13 => (1, X litT + X litF)
  | .c14 => (1, X litT + X litF)
  | .c15 => (X litT * X litF, C (ofRat 1))
  | .c16 => (C (ofRat 1), X litT * X litF)
  | .c17 => (X litT ^ k, C (ofRat c))
  | .c18 => (C (ofRat c), X litT ^ k)

/-- Directed edge from a monomial `m ∈ comb.rhs.support` in the proof of Theorem 25. -/
structure BVPEdge (comb : AlgCombination (Literal Unit)) (k : ℕ) (c : ℚ)
    (m : Literal Unit →₀ ℕ) where
  /-- Edge rule label identifying which BVP axiom produces this step. -/
  kind : BVPEdgeKind
  /-- Target monomial reached by the edge. -/
  next : Literal Unit →₀ ℕ
  /-- Index of the witnessing step inside `comb.steps`. -/
  stepIdx : Fin comb.steps.length
  next_mem : next ∈ comb.rhs.support
  val_lt : (comb.rhs.coeff next).untrop.untopD 0 <
    (comb.rhs.coeff m).untrop.untopD 0 + bvpDeltaBound c kind
  monom_eq : (if kind = .c12 ∨ kind = .c15 ∨ kind = .c17 then m else next) =
    comb.steps[stepIdx].term.monom
  ineq_eq : comb.steps[stepIdx].ineq = bvpExpectedIneq k c kind
  litT_eq : (next litT : ℤ) - (m litT : ℤ) = bvpDeltaT k kind
  litF_eq : (next litF : ℤ) - (m litF : ℤ) = bvpDeltaF kind

private theorem single_litT_at_litT : Finsupp.single litT 1 litT = 1 := by
  simp

private theorem single_litT_at_litF : Finsupp.single litT 1 litF = 0 := by
  simp [litT, litF]

private theorem single_litF_at_litF : Finsupp.single litF 1 litF = 1 := by
  simp

private theorem single_litF_at_litT : Finsupp.single litF 1 litT = 0 := by
  simp [litT, litF]

private theorem bvpEdge_of_mem {comb : AlgCombination (Literal Unit)} {k : ℕ} {c : ℚ}
    (huses : comb.UsesFrom (mpnsAxioms (bvpAxioms k c)))
    (hsucc : strictSucc comb.lhs comb.rhs)
    {m : Literal Unit →₀ ℕ} (hm : m ∈ comb.rhs.support) :
    Nonempty (BVPEdge comb k c m) := by
  obtain ⟨idx, hidx⟩ := exists_step_fin_rhs_eq comb hm
  set s := comb.steps[idx]
  have hs_ne : (s.term.toPoly * s.ineq.2).coeff m ≠ 0 := by
    rw [← hidx]
    exact MvPolynomial.mem_support_iff.1 hm
  have hR_val : comb.rhs.coeff m = ofRat ((comb.rhs.coeff m).untrop.untopD 0) :=
    rhs_coeff_eq_ofRat_of_mem hm
  have hs_mem := huses s (List.getElem_mem _)
  rcases hs_mem with ((hax | h11) | ⟨J, -, hJ⟩) | h10
  · rcases hax with ⟨⟨⟩, hbool⟩ | hbvp
    · rcases hbool with hI | hI | hI | hI
      · have hs2 : s.ineq.2 = monomial 0 (ofRat 1) := by rw [hI, MvPolynomial.C_apply]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q + 1 := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat (q + 1) := by
            rw [← hR_val, hidx, hval, ← ofRat_add]
          exact ofRat_inj.1 hEq
        have hm' : m = comb.steps[idx].term.monom := by simpa [s] using hm_eq
        let next := m + Finsupp.single litT 1 + Finsupp.single litF 1
        have hs1 : s.ineq.1 = monomial (Finsupp.single litT 1 + Finsupp.single litF 1) 1 := by
          rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hL_le : comb.lhs.coeff next ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (by rw [← hm', ← add_assoc]), hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        refine ⟨⟨.c15, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
        · dsimp [bvpDeltaBound]; linarith
        · simp [hm']
        · simp [next, bvpDeltaT]
        · simp [next, bvpDeltaF]
      · have hs2 : s.ineq.2 = monomial (Finsupp.single litT 1 + Finsupp.single litF 1) 1 := by
          rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq hm_eq
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat q := by
            rw [← hR_val, hidx, hval]
            change ofRat q * ofRat 0 = ofRat q
            rw [← ofRat_add, add_zero]
          exact ofRat_inj.1 hEq
        let next := s.term.monom
        have hs1 : s.ineq.1 = monomial 0 (ofRat 1) := by rw [hI, MvPolynomial.C_apply]
        have hL_le : comb.lhs.coeff next ≤ ofRat (q + 1) := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (add_zero _), hq]
          change ofRat q * ofRat 1 ≤ ofRat (q + 1)
          rw [← ofRat_add]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        refine ⟨⟨.c16, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
        · dsimp [bvpDeltaBound]; linarith
        · simp [next, s]
        · have hm_s : m = s.term.monom + (Finsupp.single litT 1 + Finsupp.single litF 1) := by
            simpa [s] using hm_eq
          dsimp [next, bvpDeltaT]
          rw [hm_s]
          simp only [Finsupp.add_apply, single_litT_at_litT, single_litF_at_litT, add_zero,
            Nat.cast_add, Nat.cast_one]
          ring
        · have hm_s : m = s.term.monom + (Finsupp.single litT 1 + Finsupp.single litF 1) := by
            simpa [s] using hm_eq
          dsimp [next, bvpDeltaF]
          rw [hm_s]
          simp only [Finsupp.add_apply, single_litT_at_litF, single_litF_at_litF, zero_add,
            Nat.cast_add, Nat.cast_one]
          ring
      · have hs2 : s.ineq.2 = monomial 0 1 := by rw [hI]; rfl
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat q := by
            rw [← hR_val, hidx, hval]
            change ofRat q * ofRat 0 = ofRat q
            rw [← ofRat_add, add_zero]
          exact ofRat_inj.1 hEq
        have hm' : m = comb.steps[idx].term.monom := by simpa [s] using hm_eq
        let next := m + Finsupp.single litT 1
        have hL_le : comb.lhs.coeff next ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hI, mul_add, trop_coeff_add]
          refine (min_le_left _ _).trans ?_
          rw [MvPolynomial.X,
            coeff_term_mul_monomial_eq_of _ _ _ _ (by dsimp [next]; rw [hm']; rfl),
            hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        refine ⟨⟨.c12, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
        · dsimp [bvpDeltaBound]; linarith
        · simp [hm']
        · simp [next, bvpDeltaT]
        · simp [next, bvpDeltaF]
      · have hs2 : s.ineq.2 = X litT + X litF := by rw [hI]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_or, hval⟩ := coeff_term_mul_add_ne_zero hs_ne
        dsimp only [s] at hq hm_or
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat q := by
            rw [← hR_val, hidx, hval]
          exact ofRat_inj.1 hEq
        let next := comb.steps[idx].term.monom
        have hs1 : s.ineq.1 = monomial 0 1 := by rw [hI]; rfl
        have hL_le : comb.lhs.coeff next ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (add_zero _), hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        rcases hm_or with hm_t | hm_f
        · refine ⟨⟨.c13, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
          · dsimp [bvpDeltaBound]; linarith
          · simp [next]
          · dsimp [next, bvpDeltaT]; rw [hm_t]; simp
          · dsimp [next, bvpDeltaF]; rw [hm_t]; simp
        · refine ⟨⟨.c14, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
          · dsimp [bvpDeltaBound]; linarith
          · simp [next]
          · dsimp [next, bvpDeltaT]; rw [hm_f]; simp
          · dsimp [next, bvpDeltaF]; rw [hm_f]; simp
    · rcases hbvp with hI | hI
      · have hs2 : s.ineq.2 = monomial 0 (ofRat c) := by rw [hI, MvPolynomial.C_apply]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q + c := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat (q + c) := by
            rw [← hR_val, hidx, hval, ← ofRat_add]
          exact ofRat_inj.1 hEq
        have hm' : m = comb.steps[idx].term.monom := by simpa [s] using hm_eq
        let next := m + Finsupp.single litT k
        have hs1 : s.ineq.1 = monomial (Finsupp.single litT k) 1 := by
          rw [hI, X_pow_eq_monomial]
        have hL_le : comb.lhs.coeff next ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (by rw [← hm']), hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        refine ⟨⟨.c17, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
        · dsimp [bvpDeltaBound]; linarith
        · simp [hm']
        · dsimp [next, bvpDeltaT]; simp
        · dsimp [next, bvpDeltaF]; simp [litT, litF]
      · have hs2 : s.ineq.2 = monomial (Finsupp.single litT k) 1 := by
          rw [hI, X_pow_eq_monomial]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq hm_eq
        have hRc : (comb.rhs.coeff m).untrop.untopD 0 = q := by
          have hEq : ofRat ((comb.rhs.coeff m).untrop.untopD 0) = ofRat q := by
            rw [← hR_val, hidx, hval]
            change ofRat q * ofRat 0 = ofRat q
            rw [← ofRat_add, add_zero]
          exact ofRat_inj.1 hEq
        let next := comb.steps[idx].term.monom
        have hs1 : s.ineq.1 = monomial 0 (ofRat c) := by rw [hI, MvPolynomial.C_apply]
        have hL_le : comb.lhs.coeff next ≤ ofRat (q + c) := by
          refine (lhs_coeff_le_step comb idx next).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (add_zero _), hq]
          change ofRat q * ofRat c ≤ ofRat (q + c)
          rw [← ofRat_add]
        obtain ⟨hnext_mem, hnext_lt⟩ := coeff_lt_of_strictSucc_bound hsucc hL_le
        refine ⟨⟨.c18, next, idx, hnext_mem, ?_, ?_, hI, ?_, ?_⟩⟩
        · dsimp [bvpDeltaBound]; linarith
        · simp [next]
        · dsimp [next, bvpDeltaT]; rw [hm_eq]; simp
        · dsimp [next, bvpDeltaF]; rw [hm_eq]; simp [litT, litF]
  · have hL_le : comb.lhs.coeff m ≤ comb.rhs.coeff m := by
      refine (lhs_coeff_le_step comb idx m).trans ?_
      rw [hidx, h11]
    have hL_ne : comb.lhs.coeff m ≠ 0 := by
      intro h0
      rw [h0] at hL_le
      exact (MvPolynomial.mem_support_iff.1 hm) (le_antisymm (MinTropical.le_zero _) hL_le)
    exact absurd hL_le (not_le_of_gt (strictSucc_iff.1 hsucc m hL_ne))
  · exfalso; apply hs_ne; rw [hJ]; simp
  · exfalso; apply hs_ne; rw [h10]; simp

private theorem bvpExpectedIneq_lhs_const_iff {k : ℕ} (hk : 0 < k) (c : ℚ)
    (kd : BVPEdgeKind) :
    ((bvpExpectedIneq k c kd).1.coeff (Finsupp.single litT 1 + Finsupp.single litF 1) = 0 ∧
      (bvpExpectedIneq k c kd).1.coeff (Finsupp.single litF 1) = 0 ∧
      (bvpExpectedIneq k c kd).1.coeff (Finsupp.single litT k) = 0) ↔
    (kd = .c13 ∨ kd = .c14 ∨ kd = .c16 ∨ kd = .c18) := by
  have h1 : (Finsupp.single litT 1 + Finsupp.single litF 1 : Literal Unit →₀ ℕ) ≠
      Finsupp.single litT 1 := fun h => by
    have := DFunLike.congr_fun h litF
    simp at this
  have h2 : (Finsupp.single litT 1 + Finsupp.single litF 1 : Literal Unit →₀ ℕ) ≠
      Finsupp.single litF 1 := fun h => by
    have := DFunLike.congr_fun h litT
    simp at this
  have h3 : (Finsupp.single litT 1 : Literal Unit →₀ ℕ) ≠ Finsupp.single litF 1 := fun h => by
    have := DFunLike.congr_fun h litT
    simp at this
  have h5 : (Finsupp.single litF 1 : Literal Unit →₀ ℕ) ≠ 0 := fun h => by
    have := DFunLike.congr_fun h litF
    simp at this
  have h6 : (Finsupp.single litT k : Literal Unit →₀ ℕ) ≠ 0 := fun h => by
    have := DFunLike.congr_fun h litT
    simp [hk.ne'] at this
  have h7 : (Finsupp.single litT 1 + Finsupp.single litF 1 : Literal Unit →₀ ℕ) ≠ 0 := fun h => by
    have := DFunLike.congr_fun h litF
    simp at this
  have hone : (1 : TropVal) ≠ 0 := ofRat_ne_zero 0
  cases kd
  · dsimp [bvpExpectedIneq]
    refine ⟨fun ⟨_, hB, _⟩ => by
      change ((X litT : TropPoly (Literal Unit)).coeff (Finsupp.single litF 1)) +
          ((X litF : TropPoly (Literal Unit)).coeff (Finsupp.single litF 1)) = 0 at hB
      have hcT : ((X litT : TropPoly (Literal Unit)).coeff (Finsupp.single litF 1)) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [h3]
      have hcF : ((X litF : TropPoly (Literal Unit)).coeff (Finsupp.single litF 1)) = 1 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
      rw [hcT, hcF, zero_add] at hB
      exact absurd hB hone, by rintro (_ | _ | _ | _) <;> contradiction⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
    rw [← MvPolynomial.C_1]
    exact ⟨by rw [MvPolynomial.coeff_C]; simp [h7.symm],
      by rw [MvPolynomial.coeff_C]; simp [h5.symm],
      by rw [MvPolynomial.coeff_C]; simp [h6.symm]⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ?_⟩
    rw [← MvPolynomial.C_1]
    exact ⟨by rw [MvPolynomial.coeff_C]; simp [h7.symm],
      by rw [MvPolynomial.coeff_C]; simp [h5.symm],
      by rw [MvPolynomial.coeff_C]; simp [h6.symm]⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun ⟨hA, _⟩ => by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial] at hA
      simp only [↓reduceIte] at hA
      exact absurd hA hone, by rintro (_ | _ | _ | _) <;> contradiction⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => ?_⟩
    exact ⟨by rw [MvPolynomial.coeff_C]; simp [h7.symm],
      by rw [MvPolynomial.coeff_C]; simp [h5.symm],
      by rw [MvPolynomial.coeff_C]; simp [h6.symm]⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun ⟨_, _, hC⟩ => by
      rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hC
      simp only [↓reduceIte] at hC
      exact absurd hC hone, by rintro (_ | _ | _ | _) <;> contradiction⟩
  · dsimp [bvpExpectedIneq]
    refine ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => ?_⟩
    exact ⟨by rw [MvPolynomial.coeff_C]; simp [h7.symm],
      by rw [MvPolynomial.coeff_C]; simp [h5.symm],
      by rw [MvPolynomial.coeff_C]; simp [h6.symm]⟩

private theorem bvpExpectedIneq_ne {k : ℕ} (hk : 0 < k) (c : ℚ)
    {kd₁ kd₂ : BVPEdgeKind} (heq : bvpExpectedIneq k c kd₁ = bvpExpectedIneq k c kd₂) :
    (kd₁ = .c12 ∨ kd₁ = .c15 ∨ kd₁ = .c17) ↔
      (kd₂ = .c12 ∨ kd₂ = .c15 ∨ kd₂ = .c17) := by
  have hiff₁ := bvpExpectedIneq_lhs_const_iff hk c kd₁
  have hiff₂ := bvpExpectedIneq_lhs_const_iff hk c kd₂
  rw [heq] at hiff₁
  have hdisj : ∀ kd : BVPEdgeKind,
      (kd = .c12 ∨ kd = .c15 ∨ kd = .c17) ↔
        ¬ (kd = .c13 ∨ kd = .c14 ∨ kd = .c16 ∨ kd = .c18) := by
    intro kd; cases kd <;> simp
  rw [hdisj kd₁, hdisj kd₂]
  exact not_congr (hiff₁.symm.trans hiff₂)

private theorem sum_fin_succ_sub_eq_zero {G : Type*} [AddCommGroup G] (r : ℕ) (hr : 0 < r)
    (v : Fin r → G) :
    (∑ t : Fin r, (v ⟨(t.1 + 1) % r, Nat.mod_lt _ hr⟩ - v t)) = 0 := by
  have h1 : (∑ t : Fin r, v ⟨(t.1 + 1) % r, Nat.mod_lt _ hr⟩) = ∑ t : Fin r, v t := by
    refine Fintype.sum_equiv (Equiv.ofBijective
        (fun t : Fin r => (⟨(t.1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r)) ?_) _ _ (fun _ => rfl)
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    intro a b hab
    have hmod : (a.1 + 1) % r = (b.1 + 1) % r := congrArg Fin.val hab
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have hsub : a.1 + 1 < r := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) b.2
      rw [Nat.mod_eq_of_lt hsub] at hmod
      by_cases hb : b.1 + 1 < r
      · rw [Nat.mod_eq_of_lt hb] at hmod; omega
      · have hbr : b.1 + 1 = r := by omega
        rw [hbr, Nat.mod_self] at hmod; omega
    · exact Fin.ext heq
    · have hsub : b.1 + 1 < r := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hgt) a.2
      rw [Nat.mod_eq_of_lt hsub] at hmod
      by_cases ha : a.1 + 1 < r
      · rw [Nat.mod_eq_of_lt ha] at hmod; omega
      · have har : a.1 + 1 = r := by omega
        rw [har, Nat.mod_self] at hmod; omega
  rw [Finset.sum_sub_distrib, h1, sub_self]

/-- **Theorem 25 (generalized to `mpnsAxioms`)**: any algebraic refutation of `x^k = c`
(`c : ℚ`) from `mpnsAxioms (bvpAxioms k c)` has size strictly greater than `k`. -/
theorem theorem25_mpnsAxioms_size_lower_bound (k : ℕ) (c : ℚ)
    (comb : AlgCombination (Literal Unit))
    (huses : comb.UsesFrom (mpnsAxioms (bvpAxioms k c)))
    (hsucc : strictSucc comb.lhs comb.rhs)
    (h0 : (0 : Literal Unit →₀ ℕ) ∈ comb.rhs.support) :
    k < comb.size := by
  classical
  cases k with
  | zero => exact List.length_pos_of_ne_nil comb.nonempty
  | succ k' =>
    let k := k' + 1
    have hk : 0 < k := Nat.succ_pos k'
    let stepNext : (Literal Unit →₀ ℕ) → (Literal Unit →₀ ℕ) := fun m =>
      if hm : m ∈ comb.rhs.support then (bvpEdge_of_mem huses hsucc hm).some.next else m
    have hstepNext_mem : ∀ n : ℕ, stepNext^[n] 0 ∈ comb.rhs.support := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp only [stepNext, ih, ↓reduceDIte]
        exact (bvpEdge_of_mem huses hsucc ih).some.next_mem
    have hex_repeat : ∃ b : ℕ, ∃ a < b, stepNext^[a] 0 = stepNext^[b] 0 := by
      let f : Fin (comb.rhs.support.card + 1) → comb.rhs.support :=
        fun i => ⟨stepNext^[i.1] 0, hstepNext_mem i.1⟩
      have hcard : Fintype.card comb.rhs.support <
          Fintype.card (Fin (comb.rhs.support.card + 1)) := by
        simp
      obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have heq : stepNext^[x.1] 0 = stepNext^[y.1] 0 := congrArg Subtype.val hxy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact ⟨y.1, x.1, hlt, heq⟩
      · exact ⟨x.1, y.1, hlt, heq.symm⟩
    let b := Nat.find hex_repeat
    have hb_spec : ∃ a < b, stepNext^[a] 0 = stepNext^[b] 0 := Nat.find_spec hex_repeat
    let a := hb_spec.choose
    have ha_lt : a < b := hb_spec.choose_spec.1
    have hab_eq : stepNext^[a] 0 = stepNext^[b] 0 := hb_spec.choose_spec.2
    let r := b - a
    have hr : 0 < r := Nat.sub_pos_of_lt ha_lt
    let v : Fin r → (Literal Unit →₀ ℕ) := fun t => stepNext^[a + t.1] 0
    have hv_mem : ∀ t : Fin r, v t ∈ comb.rhs.support := fun t => hstepNext_mem (a + t.1)
    have hv_inj : Function.Injective v := by
      intro t₁ t₂ ht
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
      · exfalso
        have hlt_b : a + t₂.1 < b := by omega
        have hlt_t : a + t₁.1 < a + t₂.1 := by omega
        exact Nat.find_min hex_repeat hlt_b ⟨a + t₁.1, hlt_t, ht⟩
      · exact Fin.ext heq
      · exfalso
        have hlt_b : a + t₁.1 < b := by omega
        have hlt_t : a + t₂.1 < a + t₁.1 := by omega
        exact Nat.find_min hex_repeat hlt_b ⟨a + t₂.1, hlt_t, ht.symm⟩
    let nextIdx (t : Fin r) : Fin r := ⟨(t.1 + 1) % r, Nat.mod_lt _ hr⟩
    have hv_next : ∀ t : Fin r, stepNext (v t) = v (nextIdx t) := by
      intro t
      dsimp only [v, nextIdx]
      rw [← Function.iterate_succ_apply' stepNext, Nat.succ_eq_add_one, add_assoc a t.1 1]
      by_cases hlast : t.1 + 1 < r
      · rw [Nat.mod_eq_of_lt hlast]
      · have hlast' : t.1 + 1 = r := by omega
        have hab_r : a + r = b := Nat.add_sub_of_le ha_lt.le
        rw [hlast', Nat.mod_self, add_zero, hab_r, ← hab_eq]
    let e : ∀ t : Fin r, BVPEdge comb k c (v t) :=
      fun t => (bvpEdge_of_mem huses hsucc (hv_mem t)).some
    have he_next : ∀ t : Fin r, (e t).next = v (nextIdx t) := by
      intro t
      rw [← hv_next t]
      simp only [e, stepNext, hv_mem t, ↓reduceDIte]
    have hnext_inj : Function.Injective nextIdx := by
      intro u₁ u₂ hu
      have hmod : (u₁.1 + 1) % r = (u₂.1 + 1) % r := congrArg Fin.val hu
      rcases lt_trichotomy u₁.1 u₂.1 with h12 | h12 | h12
      · have hs1 : u₁.1 + 1 < r := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h12) u₂.2
        rw [Nat.mod_eq_of_lt hs1] at hmod
        by_cases hs2 : u₂.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hs2] at hmod; omega
        · have h2r : u₂.1 + 1 = r := by omega
          rw [h2r, Nat.mod_self] at hmod; omega
      · exact Fin.ext h12
      · have hs2 : u₂.1 + 1 < r := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h12) u₁.2
        rw [Nat.mod_eq_of_lt hs2] at hmod
        by_cases hs1 : u₁.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hs1] at hmod; omega
        · have h1r : u₁.1 + 1 = r := by omega
          rw [h1r, Nat.mod_self] at hmod; omega
    have hstep_inj : Function.Injective (fun t : Fin r => (e t).stepIdx) := by
      intro t₁ t₂ hidx
      have hsame_step : comb.steps[(e t₁).stepIdx] = comb.steps[(e t₂).stepIdx] := by
        simp [hidx]
      have hineq_eq : bvpExpectedIneq k c (e t₁).kind = bvpExpectedIneq k c (e t₂).kind := by
        rw [← (e t₁).ineq_eq, ← (e t₂).ineq_eq, hsame_step]
      have hcompat := bvpExpectedIneq_ne hk c hineq_eq
      have hm1 := (e t₁).monom_eq
      have hm2 := (e t₂).monom_eq
      rw [congrArg AlgStep.term hsame_step] at hm1
      cases hkd1 : (e t₁).kind <;> cases hkd2 : (e t₂).kind <;>
        simp only [hkd1, hkd2] at hcompat hm1 hm2
      all_goals
        try (exfalso; exact absurd hcompat (by decide))
      all_goals
        simp [he_next] at hm1 hm2
        first
        | exact hv_inj (hm1.trans hm2.symm)
        | exact hnext_inj (hv_inj (hm1.trans hm2.symm))
    have hr_le : r ≤ comb.size := by
      have hcard := Fintype.card_le_of_injective _ hstep_inj
      simpa [AlgCombination.size_def] using hcard
    let ind : BVPEdgeKind → Fin r → ℕ := fun kd t => if (e t).kind = kd then 1 else 0
    let cnt : BVPEdgeKind → ℕ := fun kd => ∑ t : Fin r, ind kd t
    have hsum_r : cnt .c12 + cnt .c13 + cnt .c14 + cnt .c15 + cnt .c16 + cnt .c17 + cnt .c18 =
        r := by
      simp only [cnt, ← Finset.sum_add_distrib]
      have hall : ∀ t : Fin r, ind .c12 t + ind .c13 t + ind .c14 t + ind .c15 t +
          ind .c16 t + ind .c17 t + ind .c18 t = 1 := by
        intro t; cases hkd : (e t).kind <;> simp [ind, hkd]
      simp_rw [hall]
      simp
    have hsum_T : (cnt .c12 : ℤ) - cnt .c13 + cnt .c15 - cnt .c16 +
        (k : ℤ) * ((cnt .c17 : ℤ) - cnt .c18) = 0 := by
      have h0_sum : (∑ t : Fin r, bvpDeltaT k (e t).kind) = 0 := by
        have hstep : ∀ t : Fin r, bvpDeltaT k (e t).kind =
            ((v (nextIdx t) litT : ℤ) - (v t litT : ℤ)) := by
          intro t
          rw [← he_next t]
          exact ((e t).litT_eq).symm
        simp_rw [hstep]
        exact sum_fin_succ_sub_eq_zero r hr (fun t => (v t litT : ℤ))
      have hexp : ∀ t : Fin r, bvpDeltaT k (e t).kind =
          (ind .c12 t : ℤ) - (ind .c13 t : ℤ) + (ind .c15 t : ℤ) - (ind .c16 t : ℤ) +
            ((k : ℤ) * (ind .c17 t : ℤ) - (k : ℤ) * (ind .c18 t : ℤ)) := by
        intro t; cases hkd : (e t).kind <;> simp [ind, bvpDeltaT, hkd]
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Nat.cast_sum] at h0_sum
      dsimp only [cnt] at h0_sum ⊢
      linarith only [h0_sum]
    have hsum_F : (cnt .c15 : ℤ) - cnt .c16 - cnt .c14 = 0 := by
      have h0_sum : (∑ t : Fin r, bvpDeltaF (e t).kind) = 0 := by
        have hstep : ∀ t : Fin r, bvpDeltaF (e t).kind =
            ((v (nextIdx t) litF : ℤ) - (v t litF : ℤ)) := by
          intro t
          rw [← he_next t]
          exact ((e t).litF_eq).symm
        simp_rw [hstep]
        exact sum_fin_succ_sub_eq_zero r hr (fun t => (v t litF : ℤ))
      have hexp : ∀ t : Fin r, bvpDeltaF (e t).kind =
          (ind .c15 t : ℤ) - (ind .c16 t : ℤ) - (ind .c14 t : ℤ) := by
        intro t; cases hkd : (e t).kind <;> simp [ind, bvpDeltaF, hkd]
      simp only [hexp, Finset.sum_sub_distrib, ← Nat.cast_sum] at h0_sum
      dsimp only [cnt] at h0_sum ⊢
      linarith only [h0_sum]
    have hsum_val : (0 : ℚ) < -(cnt .c15 : ℚ) + cnt .c16 - c * ((cnt .c17 : ℚ) - cnt .c18) := by
      have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩
      have hlt_sum :
          (∑ t : Fin r,
            ((comb.rhs.coeff (v (nextIdx t))).untrop.untopD 0 -
              (comb.rhs.coeff (v t)).untrop.untopD 0)) <
          ∑ t : Fin r, bvpDeltaBound c (e t).kind := by
        refine Finset.sum_lt_sum_of_nonempty hne fun t _ => ?_
        have hlt := (e t).val_lt
        rw [he_next t] at hlt
        linarith
      have hlhs0 :
          (∑ t : Fin r,
            ((comb.rhs.coeff (v (nextIdx t))).untrop.untopD 0 -
              (comb.rhs.coeff (v t)).untrop.untopD 0)) = 0 :=
        sum_fin_succ_sub_eq_zero r hr (fun t => (comb.rhs.coeff (v t)).untrop.untopD 0)
      rw [hlhs0] at hlt_sum
      have hexp : ∀ t : Fin r, bvpDeltaBound c (e t).kind =
          -(ind .c15 t : ℚ) + (ind .c16 t : ℚ) - (c * (ind .c17 t : ℚ) - c * (ind .c18 t : ℚ)) := by
        intro t; cases hkd : (e t).kind <;> simp [ind, bvpDeltaBound, hkd]
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Nat.cast_sum] at hlt_sum
      dsimp only [cnt] at hlt_sum ⊢
      linarith only [hlt_sum]
    have hne17_18 : cnt .c17 ≠ cnt .c18 := by
      intro heq
      rw [heq, sub_self, mul_zero, sub_zero] at hsum_val
      have hF' : (cnt .c15 : ℚ) - cnt .c16 - cnt .c14 = 0 := by exact_mod_cast hsum_F
      linarith
    have hk_lt_r : k < r := by
      have hsum_r_Z : (cnt .c12 : ℤ) + cnt .c13 + cnt .c14 + cnt .c15 + cnt .c16 +
          cnt .c17 + cnt .c18 = r := by exact_mod_cast hsum_r
      rcases lt_or_gt_of_ne hne17_18 with hlt | hgt
      · have h1 : 1 ≤ (cnt .c18 : ℤ) - cnt .c17 := by omega
        have hmul_le : (k : ℤ) ≤ (k : ℤ) * ((cnt .c18 : ℤ) - cnt .c17) :=
          le_mul_of_one_le_right (by omega) h1
        have hneg : (k : ℤ) * ((cnt .c17 : ℤ) - cnt .c18) =
            -((k : ℤ) * ((cnt .c18 : ℤ) - cnt .c17)) := by ring
        have hk_le_Z : (k : ℤ) ≤ (cnt .c12 : ℤ) - cnt .c13 + cnt .c15 - cnt .c16 := by
          linarith only [hsum_T, hmul_le, hneg]
        have hsum_bound : (cnt .c12 : ℤ) + cnt .c15 < r := by
          have : 1 ≤ (cnt .c18 : ℤ) := by omega
          omega
        omega
      · have h1 : 1 ≤ (cnt .c17 : ℤ) - cnt .c18 := by omega
        have hmul_le : (k : ℤ) ≤ (k : ℤ) * ((cnt .c17 : ℤ) - cnt .c18) :=
          le_mul_of_one_le_right (by omega) h1
        have hk_le_Z : (k : ℤ) ≤ (cnt .c13 : ℤ) + cnt .c16 - cnt .c12 - cnt .c15 := by
          linarith only [hsum_T, hmul_le]
        have hsum_bound : (cnt .c13 : ℤ) + cnt .c16 < r := by
          have : 1 ≤ (cnt .c17 : ℤ) := by omega
          omega
        omega
    exact lt_of_lt_of_le hk_lt_r hr_le

/-- **Theorem 25**: Any `MP-NSR` refutation of `x^k = c` (`c : ℚ`) has size strictly greater
than `k`. -/
theorem theorem25_bvp_size_lower_bound (k : ℕ) (c : ℚ)
    (comb : AlgCombination (Literal Unit)) (href : IsMPNSRefutation (bvpAxioms k c) comb) :
    k < comb.size :=
  theorem25_mpnsAxioms_size_lower_bound k c comb
    (fun s hs => mpnsSystem_subset_mpnsAxioms _ (href.1 s hs)) href.2.1 href.2.2

end Theorem25

section Theorem26

/-- Single-variable Boolean axiom `(01/E)`: `x^2 ⊕ 1 = x` over `Unit`. -/
@[expose] noncomputable def eq01Axioms : Set (TropIneq Unit) :=
  {(X () ^ 2 + 1, X ()), (X (), X () ^ 2 + 1)}

/-- **Theorem 26 (for `mpnsAxioms`)**: `(01/E)` cannot statically derive `Γ ⊕ c ≤ x ⊕ Δ` for
any `c : TropVal` and `Γ ≻ Δ`. -/
theorem theorem26_eq01_mpnsAxioms (c : TropVal) {Γ Δ : TropPoly Unit} (hsucc : strictSucc Γ Δ)
    (comb : AlgCombination Unit) (huses : comb.UsesFrom (mpnsAxioms eq01Axioms))
    (hlhs : comb.lhs = Γ + C c) (hrhs : comb.rhs = X () + Δ) : False := by
  classical
  let S_pos := comb.rhs.support.filter (fun m : Unit →₀ ℕ => 1 ≤ m ())
  have hm1_mem : Finsupp.single () 1 ∈ S_pos := by
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff, hrhs, trop_coeff_add]
    refine ⟨?_, by simp⟩
    intro h0
    have hle : ((X () : TropPoly Unit).coeff (Finsupp.single () 1)) +
        (Δ.coeff (Finsupp.single () 1)) ≤ 1 := by
      have hX : (X () : TropPoly Unit).coeff (Finsupp.single () 1) = 1 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        simp
      exact (min_le_left _ _).trans_eq hX
    rw [h0] at hle
    exact absurd (le_antisymm (MinTropical.le_zero (1 : TropVal)) hle) (by
      change (1 : TropVal) ≠ 0; exact ofRat_ne_zero 0)
  obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image S_pos comb.rhs.coeff ⟨_, hm1_mem⟩
  have hm₀_supp : m₀ ∈ comb.rhs.support := (Finset.mem_filter.1 hm₀).1
  have hm₀_pos : 1 ≤ m₀ () := (Finset.mem_filter.1 hm₀).2
  have rhs_lt_lhs_of_pos : ∀ {m : Unit →₀ ℕ}, m ∈ comb.rhs.support → 1 ≤ m () →
      comb.rhs.coeff m < comb.lhs.coeff m := by
    intro m hm hpos
    have hm_ne : m ≠ 0 := fun h0 => by simp [h0] at hpos
    have hL : comb.lhs.coeff m = Γ.coeff m := by
      rw [hlhs, trop_coeff_add, MvPolynomial.coeff_C]
      simp only [hm_ne.symm, ↓reduceIte]
      change min (Γ.coeff m) 0 = Γ.coeff m
      exact min_eq_left (MinTropical.le_zero _)
    rw [hL]
    rcases eq_or_ne (Γ.coeff m) 0 with hΓ0 | hΓ_ne
    · rw [hΓ0]
      exact lt_of_le_of_ne (MinTropical.le_zero _) (MvPolynomial.mem_support_iff.1 hm)
    · have hΔ_lt : Δ.coeff m < Γ.coeff m := strictSucc_iff.1 hsucc m hΓ_ne
      have hR_le : comb.rhs.coeff m ≤ Δ.coeff m := by
        rw [hrhs, trop_coeff_add]; exact min_le_right _ _
      exact lt_of_le_of_lt hR_le hΔ_lt
  have pos_mem_lt_of_lhs : ∀ {m : Unit →₀ ℕ} {bound : ℚ}, 1 ≤ m () →
      comb.lhs.coeff m ≤ ofRat bound →
      m ∈ S_pos ∧ comb.rhs.coeff m < ofRat bound := by
    intro m bound hpos hL
    have hm_ne : m ≠ 0 := fun h0 => by simp [h0] at hpos
    have hΓ : Γ.coeff m = comb.lhs.coeff m := by
      rw [hlhs, trop_coeff_add, MvPolynomial.coeff_C]
      simp only [hm_ne.symm, ↓reduceIte]
      change Γ.coeff m = min (Γ.coeff m) 0
      exact (min_eq_left (MinTropical.le_zero (Γ.coeff m))).symm
    have hΓ_ne : Γ.coeff m ≠ 0 := by
      intro h0
      rw [hΓ] at h0
      rw [h0] at hL
      exact absurd (le_antisymm (MinTropical.le_zero (ofRat bound)) hL) (ofRat_ne_zero bound)
    have hΔ_lt : Δ.coeff m < Γ.coeff m := strictSucc_iff.1 hsucc m hΓ_ne
    have hR_lt : comb.rhs.coeff m < ofRat bound := by
      have hle : comb.rhs.coeff m ≤ Δ.coeff m := by
        rw [hrhs, trop_coeff_add]; exact min_le_right _ _
      exact lt_of_lt_of_le (hle.trans_lt hΔ_lt) (hΓ ▸ hL)
    have hR_ne : comb.rhs.coeff m ≠ 0 := by
      intro h0; rw [h0] at hR_lt
      exact absurd hR_lt (not_lt_of_ge (MinTropical.le_zero _))
    exact ⟨Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hR_ne, hpos⟩, hR_lt⟩
  obtain ⟨idx, hidx⟩ := exists_step_fin_rhs_eq comb hm₀_supp
  set s := comb.steps[idx]
  have hs_ne : (s.term.toPoly * s.ineq.2).coeff m₀ ≠ 0 := by
    rw [← hidx]; exact MvPolynomial.mem_support_iff.1 hm₀_supp
  have hs_mem := huses s (List.getElem_mem _)
  rcases hs_mem with ((hax | h11) | ⟨J, -, hJ⟩) | h10
  · rcases hax with hI | hI
    · have hs2 : s.ineq.2 = monomial (Finsupp.single () 1) 1 := by rw [hI, MvPolynomial.X]
      rw [hs2] at hs_ne hidx
      obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
      dsimp only [s] at hq
      have hm₀_val : comb.rhs.coeff m₀ = ofRat q := by
        rw [hidx, hval, mul_one]
      let m₁ := s.term.monom + Finsupp.single () 2
      have hm₁_pos : 1 ≤ m₁ () := by simp [m₁]
      have hs1 : s.ineq.1 = monomial (Finsupp.single () 2) 1 + 1 := by
        rw [hI, X_pow_eq_monomial]
      have hL₁ : comb.lhs.coeff m₁ ≤ ofRat q := by
        refine (lhs_coeff_le_step comb idx m₁).trans ?_
        rw [hs1, mul_add, trop_coeff_add]
        refine (min_le_left _ _).trans ?_
        rw [coeff_term_mul_monomial_eq_of _ _ _ _ rfl, hq]
        change ofRat q * ofRat 0 ≤ ofRat q
        rw [← ofRat_add, add_zero]
      obtain ⟨hm₁_mem, hm₁_lt⟩ := pos_mem_lt_of_lhs hm₁_pos hL₁
      exact not_lt_of_ge (hm₀_min m₁ hm₁_mem) (hm₀_val ▸ hm₁_lt)
    · have hm₀_val_ofRat := rhs_coeff_eq_ofRat_of_mem hm₀_supp
      have hsq : s.ineq.2 = monomial (Finsupp.single () 2) 1 + 1 := by
        rw [hI, X_pow_eq_monomial]
      rw [hsq, mul_add, trop_coeff_add] at hs_ne hidx
      have hmin : ∃ q : ℚ, s.term.coeff = (q : WithTop ℚ) ∧ comb.rhs.coeff m₀ = ofRat q := by
        rcases le_total ((s.term.toPoly * monomial (Finsupp.single () 2) 1).coeff m₀)
            ((s.term.toPoly * 1).coeff m₀) with hle | hle
        · have hm : min ((s.term.toPoly * monomial (Finsupp.single () 2) 1).coeff m₀)
              ((s.term.toPoly * 1).coeff m₀) =
              (s.term.toPoly * monomial (Finsupp.single () 2) 1).coeff m₀ := min_eq_left hle
          change min _ _ ≠ 0 at hs_ne
          rw [hm] at hs_ne
          obtain ⟨q, hq, _, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
          refine ⟨q, hq, ?_⟩
          change comb.rhs.coeff m₀ = min _ _ at hidx
          rw [hidx, hm, hval, mul_one]
        · have hm : min ((s.term.toPoly * monomial (Finsupp.single () 2) 1).coeff m₀)
              ((s.term.toPoly * 1).coeff m₀) = (s.term.toPoly * 1).coeff m₀ := min_eq_right hle
          change min _ _ ≠ 0 at hs_ne
          rw [hm] at hs_ne
          change (s.term.toPoly * monomial 0 1).coeff m₀ ≠ 0 at hs_ne
          obtain ⟨q, hq, _, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
          refine ⟨q, hq, ?_⟩
          change comb.rhs.coeff m₀ = min _ _ at hidx
          rw [hidx, hm]
          change (s.term.toPoly * monomial 0 1).coeff m₀ = ofRat q
          rw [hval, mul_one]
      obtain ⟨q, hq, hm₀_val⟩ := hmin
      dsimp only [s] at hq
      let m₁ := s.term.monom + Finsupp.single () 1
      have hm₁_pos : 1 ≤ m₁ () := by simp [m₁]
      have hs1 : s.ineq.1 = monomial (Finsupp.single () 1) 1 := by rw [hI, MvPolynomial.X]
      have hL₁ : comb.lhs.coeff m₁ ≤ ofRat q := by
        refine (lhs_coeff_le_step comb idx m₁).trans ?_
        rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ rfl, hq]
        change ofRat q * ofRat 0 ≤ ofRat q
        rw [← ofRat_add, add_zero]
      obtain ⟨hm₁_mem, hm₁_lt⟩ := pos_mem_lt_of_lhs hm₁_pos hL₁
      exact not_lt_of_ge (hm₀_min m₁ hm₁_mem) (hm₀_val ▸ hm₁_lt)
  · have hlt := rhs_lt_lhs_of_pos hm₀_supp hm₀_pos
    have hle : comb.lhs.coeff m₀ ≤ comb.rhs.coeff m₀ := by
      refine (lhs_coeff_le_step comb idx m₀).trans ?_
      rw [hidx, h11]
    exact not_lt_of_ge hle hlt
  · exfalso; apply hs_ne; rw [hJ]; simp
  · exfalso; apply hs_ne; rw [h10]; simp

/-- **Theorem 26**: `(01/E)` cannot derive `Γ ⊕ c ≤ x ⊕ Δ` in `MP-NS` for any `c : TropVal`
and `Γ ≻ Δ`. -/
theorem theorem26_eq01_non_derivable (c : TropVal) {Γ Δ : TropPoly Unit} (hsucc : strictSucc Γ Δ)
    (comb : AlgCombination Unit) (huses : comb.UsesFrom (mpnsSystem eq01Axioms))
    (hlhs : comb.lhs = Γ + C c) (hrhs : comb.rhs = X () + Δ) : False :=
  theorem26_eq01_mpnsAxioms c hsucc comb (fun s hs => mpnsSystem_subset_mpnsAxioms _ (huses s hs))
    hlhs hrhs

end Theorem26

section Theorem27

/-- **Theorem 27 (for `mpnsAxioms`)**: `Γ ⊕ x^2 ≤ 0 ⊕ Δ` (`(Γ + X litT ^ 2, 1 + Δ)`) is not
derivable from `mpnsAxioms (bool01Axioms Unit)` for any `Γ ≻ Δ`. -/
theorem theorem27_square_mpnsAxioms {Γ Δ : TropPoly (Literal Unit)} (hsucc : strictSucc Γ Δ)
    (comb : AlgCombination (Literal Unit))
    (huses : comb.UsesFrom (mpnsAxioms (bool01Axioms Unit)))
    (hlhs : comb.lhs = Γ + X litT ^ 2) (hrhs : comb.rhs = 1 + Δ) : False := by
  classical
  let m₂ : Literal Unit →₀ ℕ := Finsupp.single litT 2
  let pot : (Literal Unit →₀ ℕ) → ℚ := fun m => (comb.rhs.coeff m).untrop.untopD 0 + (m litF : ℚ)
  let T := comb.rhs.support.filter (fun m => m ≠ m₂ ∨ comb.rhs.coeff m < 1)
  have h0_mem_supp : (0 : Literal Unit →₀ ℕ) ∈ comb.rhs.support := by
    rw [MvPolynomial.mem_support_iff, hrhs, trop_coeff_add]
    intro h0
    have hle : (1 : TropPoly (Literal Unit)).coeff 0 + Δ.coeff 0 ≤ 1 := by
      change min _ _ ≤ 1; exact (min_le_left _ _).trans_eq (by simp)
    rw [h0] at hle
    exact absurd (le_antisymm (MinTropical.le_zero (1 : TropVal)) hle) (by
      change (1 : TropVal) ≠ 0; exact ofRat_ne_zero 0)
  have h0_ne_m2 : (0 : Literal Unit →₀ ℕ) ≠ m₂ := fun h => by
    have := DFunLike.congr_fun h litT
    simp [m₂] at this
  have h0_mem_T : (0 : Literal Unit →₀ ℕ) ∈ T :=
    Finset.mem_filter.2 ⟨h0_mem_supp, Or.inl h0_ne_m2⟩
  have h0_pot_le : pot 0 ≤ 0 := by
    have hle : comb.rhs.coeff 0 ≤ 1 := by
      rw [hrhs, trop_coeff_add]
      have h1 : (1 : TropPoly (Literal Unit)).coeff 0 = 1 := by simp
      exact (min_le_left _ _).trans_eq h1
    rw [rhs_coeff_eq_ofRat_of_mem h0_mem_supp] at hle
    have hq : (comb.rhs.coeff 0).untrop.untopD 0 ≤ 0 := by
      rw [← ofRat_zero, ofRat_le_ofRat] at hle; exact hle
    simp [pot, hq]
  have rhs_lt_lhs_of_T : ∀ {m : Literal Unit →₀ ℕ}, m ∈ T →
    comb.rhs.coeff m < comb.lhs.coeff m := by
    intro m hm
    obtain ⟨hm_supp, hcond⟩ := Finset.mem_filter.1 hm
    rcases hcond with hne | hlt1
    · have hX2 : (X litT ^ 2 : TropPoly (Literal Unit)).coeff m = 0 := by
        rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exact absurd heq.symm hne
        · rfl
      have hL : comb.lhs.coeff m = Γ.coeff m := by
        rw [hlhs, trop_coeff_add, hX2]
        change min (Γ.coeff m) 0 = Γ.coeff m
        exact min_eq_left (MinTropical.le_zero _)
      rw [hL]
      rcases eq_or_ne (Γ.coeff m) 0 with hΓ0 | hΓ_ne
      · rw [hΓ0]
        exact lt_of_le_of_ne (MinTropical.le_zero _) (MvPolynomial.mem_support_iff.1 hm_supp)
      · have hΔ_lt := strictSucc_iff.1 hsucc m hΓ_ne
        have hR_le : comb.rhs.coeff m ≤ Δ.coeff m := by
          rw [hrhs, trop_coeff_add]; exact min_le_right _ _
        exact lt_of_le_of_lt hR_le hΔ_lt
    · have hX2_ge : (1 : TropVal) ≤ (X litT ^ 2 : TropPoly (Literal Unit)).coeff m := by
        rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · exact le_rfl
        · exact MinTropical.le_zero _
      rcases le_or_gt (1 : TropVal) (Γ.coeff m) with hΓ1 | hΓ1
      · have hL : 1 ≤ comb.lhs.coeff m := by
          rw [hlhs, trop_coeff_add]; exact le_min hΓ1 hX2_ge
        exact lt_of_lt_of_le hlt1 hL
      · have hΓ_ne : Γ.coeff m ≠ 0 := by
          intro h0; rw [h0] at hΓ1
          exact absurd hΓ1 (not_lt_of_ge (MinTropical.le_zero _))
        have hΔ_lt := strictSucc_iff.1 hsucc m hΓ_ne
        have hR_le : comb.rhs.coeff m ≤ Δ.coeff m := by
          rw [hrhs, trop_coeff_add]; exact min_le_right _ _
        have hL_eq : comb.lhs.coeff m = Γ.coeff m := by
          rw [hlhs, trop_coeff_add]; exact min_eq_left (hΓ1.le.trans hX2_ge)
        rw [hL_eq]
        exact lt_of_le_of_lt hR_le hΔ_lt
  have mem_T_of_lhs_lt_zero : ∀ {m : Literal Unit →₀ ℕ} {bound : ℚ},
      bound < 0 → comb.lhs.coeff m ≤ ofRat bound → m ∈ T ∧ pot m < bound + (m litF : ℚ) := by
    intro m bound hneg hL
    have hX2_ge : (1 : TropVal) ≤ (X litT ^ 2 : TropPoly (Literal Unit)).coeff m := by
      rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs
      · exact le_rfl
      · exact MinTropical.le_zero _
    have hL_lt1 : comb.lhs.coeff m < 1 := lt_of_le_of_lt hL (ofRat_lt_ofRat.2 hneg)
    have hΓ_eq : Γ.coeff m = comb.lhs.coeff m := by
      rw [hlhs, trop_coeff_add]
      rcases le_total (Γ.coeff m) ((X litT ^ 2 : TropPoly (Literal Unit)).coeff m) with hle | hle
      · exact (min_eq_left hle).symm
      · exfalso
        rw [hlhs, trop_coeff_add] at hL_lt1
        change min (Γ.coeff m) ((X litT ^ 2 : TropPoly (Literal Unit)).coeff m) < 1 at hL_lt1
        rw [min_eq_right hle] at hL_lt1
        exact not_lt_of_ge hX2_ge hL_lt1
    have hΓ_ne : Γ.coeff m ≠ 0 := by
      intro h0; rw [hΓ_eq] at h0; rw [h0] at hL_lt1
      exact absurd hL_lt1 (not_lt_of_ge (MinTropical.le_zero _))
    have hΔ_lt := strictSucc_iff.1 hsucc m hΓ_ne
    have hR_lt : comb.rhs.coeff m < ofRat bound := by
      have hle : comb.rhs.coeff m ≤ Δ.coeff m := by
        rw [hrhs, trop_coeff_add]; exact min_le_right _ _
      exact lt_of_lt_of_le (hle.trans_lt hΔ_lt) (hΓ_eq ▸ hL)
    have hR_lt1 : comb.rhs.coeff m < 1 := lt_trans hR_lt (ofRat_lt_ofRat.2 hneg)
    have hR_ne : comb.rhs.coeff m ≠ 0 := by
      intro h0; rw [h0] at hR_lt1
      exact absurd hR_lt1 (not_lt_of_ge (MinTropical.le_zero _))
    have hm_T : m ∈ T := Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hR_ne, Or.inr hR_lt1⟩
    obtain ⟨qm, hqm⟩ := eq_ofRat_of_ne_zero hR_ne
    have hqm_lt : qm < bound := by
      rw [hqm, ofRat_lt_ofRat] at hR_lt; exact hR_lt
    refine ⟨hm_T, ?_⟩
    simp only [pot, hqm, untrop_ofRat, WithTop.untopD_coe]
    linarith
  have mem_T_of_lhs_ne_m2 : ∀ {m : Literal Unit →₀ ℕ} {bound : ℚ},
      m ≠ m₂ → comb.lhs.coeff m ≤ ofRat bound → m ∈ T ∧ pot m < bound + (m litF : ℚ) := by
    intro m bound hm_ne hL
    have hX2 : (X litT ^ 2 : TropPoly (Literal Unit)).coeff m = 0 := by
      rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exact absurd heq.symm hm_ne
      · rfl
    have hΓ_eq : Γ.coeff m = comb.lhs.coeff m := by
      rw [hlhs, trop_coeff_add, hX2]
      change Γ.coeff m = min (Γ.coeff m) 0
      exact (min_eq_left (MinTropical.le_zero (Γ.coeff m))).symm
    have hΓ_ne : Γ.coeff m ≠ 0 := by
      intro h0; rw [hΓ_eq] at h0; rw [h0] at hL
      exact absurd (le_antisymm (MinTropical.le_zero (ofRat bound)) hL) (ofRat_ne_zero bound)
    have hΔ_lt := strictSucc_iff.1 hsucc m hΓ_ne
    have hR_lt : comb.rhs.coeff m < ofRat bound := by
      have hle : comb.rhs.coeff m ≤ Δ.coeff m := by
        rw [hrhs, trop_coeff_add]; exact min_le_right _ _
      exact lt_of_lt_of_le (hle.trans_lt hΔ_lt) (hΓ_eq ▸ hL)
    have hR_ne : comb.rhs.coeff m ≠ 0 := by
      intro h0; rw [h0] at hR_lt
      exact absurd hR_lt (not_lt_of_ge (MinTropical.le_zero _))
    obtain ⟨qm, hqm⟩ := eq_ofRat_of_ne_zero hR_ne
    have hqm_lt : qm < bound := by rw [hqm, ofRat_lt_ofRat] at hR_lt; exact hR_lt
    refine ⟨Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hR_ne, Or.inl hm_ne⟩, ?_⟩
    simp only [pot, hqm, untrop_ofRat, WithTop.untopD_coe]
    linarith
  have hex_neg : ∃ m₁ ∈ T, pot m₁ < 0 := by
    obtain ⟨idx, hidx⟩ := exists_step_fin_rhs_eq comb h0_mem_supp
    set s := comb.steps[idx]
    have hs_ne : (s.term.toPoly * s.ineq.2).coeff 0 ≠ 0 := by
      rw [← hidx]; exact MvPolynomial.mem_support_iff.1 h0_mem_supp
    have hs_mem := huses s (List.getElem_mem _)
    rcases hs_mem with ((hax | h11) | ⟨J, -, hJ⟩) | h10
    · obtain ⟨⟨⟩, hbool⟩ := hax
      rcases hbool with hI | hI | hI | hI
      · have hs2 : s.ineq.2 = monomial 0 (ofRat 1) := by rw [hI, MvPolynomial.C_apply]
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq
        have hpot0 : pot 0 = q + 1 := by
          have h0c : comb.rhs.coeff 0 = ofRat (q + 1) := by
            rw [hidx, hval, ← ofRat_add]
          dsimp only [pot]
          rw [h0c, untrop_ofRat, WithTop.untopD_coe]
          simp
        have hterm0 : comb.steps[idx].term.monom = 0 := by simpa [s] using hm_eq.symm
        let m₁ := Finsupp.single litT 1 + Finsupp.single litF 1
        have hm₁_ne : m₁ ≠ m₂ := fun h => by
          have := DFunLike.congr_fun h litF
          simp [m₁, m₂] at this
        have hs1 : s.ineq.1 = monomial m₁ 1 := by
          rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hL₁ : comb.lhs.coeff m₁ ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx m₁).trans ?_
          rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (by rw [hterm0, zero_add]), hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hm₁_T, hpot₁⟩ := mem_T_of_lhs_ne_m2 hm₁_ne hL₁
        refine ⟨m₁, hm₁_T, ?_⟩
        have hf1 : (m₁ litF : ℚ) = 1 := by
          simp [m₁]
        linarith
      · exfalso
        have hs2 : s.ineq.2 = monomial (Finsupp.single litT 1 + Finsupp.single litF 1) 1 := by
          rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hs2] at hs_ne
        obtain ⟨_, _, hm_eq, _⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        have := DFunLike.congr_fun hm_eq litF
        simp at this
      · have hs2 : s.ineq.2 = monomial 0 1 := by rw [hI]; rfl
        rw [hs2] at hs_ne hidx
        obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
        dsimp only [s] at hq
        have hpot0 : pot 0 = q := by
          have h0c : comb.rhs.coeff 0 = ofRat q := by
            rw [hidx, hval, mul_one]
          dsimp only [pot]
          rw [h0c, untrop_ofRat, WithTop.untopD_coe]
          simp
        have hterm0 : comb.steps[idx].term.monom = 0 := by simpa [s] using hm_eq.symm
        let m₁ := Finsupp.single litT 1
        have hm₁_ne : m₁ ≠ m₂ := fun h => by
          have := DFunLike.congr_fun h litT
          simp [m₁, m₂] at this
        have hL₁ : comb.lhs.coeff m₁ ≤ ofRat q := by
          refine (lhs_coeff_le_step comb idx m₁).trans ?_
          rw [hI, mul_add, trop_coeff_add]
          refine (min_le_left _ _).trans ?_
          rw [MvPolynomial.X, coeff_term_mul_monomial_eq_of _ _ _ _ (by rw [hterm0, zero_add]),
            hq]
          change ofRat q * ofRat 0 ≤ ofRat q
          rw [← ofRat_add, add_zero]
        obtain ⟨hm₁_T, hpot₁⟩ := mem_T_of_lhs_ne_m2 hm₁_ne hL₁
        refine ⟨m₁, hm₁_T, ?_⟩
        have hf1 : (m₁ litF : ℚ) = 0 := by simp [m₁]
        linarith
      · exfalso
        have hs2 : s.ineq.2 = X litT + X litF := by rw [hI]
        rw [hs2] at hs_ne
        obtain ⟨_, _, hm_or, _⟩ := coeff_term_mul_add_ne_zero hs_ne
        rcases hm_or with hm_t | hm_f
        · have := DFunLike.congr_fun hm_t litT
          simp at this
        · have := DFunLike.congr_fun hm_f litF
          simp at this
    · have hle : comb.lhs.coeff 0 ≤ comb.rhs.coeff 0 := by
        refine (lhs_coeff_le_step comb idx 0).trans ?_
        rw [hidx, h11]
      exact absurd hle (not_le_of_gt (rhs_lt_lhs_of_T h0_mem_T))
    · exfalso; apply hs_ne; rw [hJ]; simp
    · exfalso; apply hs_ne; rw [h10]; simp
  obtain ⟨m₁, hm₁_T, hpot₁⟩ := hex_neg
  obtain ⟨m₀, hm₀_T, hm₀_min⟩ := Finset.exists_min_image T pot ⟨0, h0_mem_T⟩
  have hpot₀_neg : pot m₀ < 0 := lt_of_le_of_lt (hm₀_min m₁ hm₁_T) hpot₁
  have hm₀_supp : m₀ ∈ comb.rhs.support := (Finset.mem_filter.1 hm₀_T).1
  obtain ⟨idx, hidx⟩ := exists_step_fin_rhs_eq comb hm₀_supp
  set s := comb.steps[idx]
  have hs_ne : (s.term.toPoly * s.ineq.2).coeff m₀ ≠ 0 := by
    rw [← hidx]; exact MvPolynomial.mem_support_iff.1 hm₀_supp
  have hR_val := rhs_coeff_eq_ofRat_of_mem hm₀_supp
  have hs_mem := huses s (List.getElem_mem _)
  rcases hs_mem with ((hax | h11) | ⟨J, -, hJ⟩) | h10
  · obtain ⟨⟨⟩, hbool⟩ := hax
    rcases hbool with hI | hI | hI | hI
    · have hs2 : s.ineq.2 = monomial 0 (ofRat 1) := by rw [hI, MvPolynomial.C_apply]
      rw [hs2] at hs_ne hidx
      obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
      dsimp only [s] at hq
      have hRc : (comb.rhs.coeff m₀).untrop.untopD 0 = q + 1 := by
        have hEq : ofRat ((comb.rhs.coeff m₀).untrop.untopD 0) = ofRat (q + 1) := by
          rw [← hR_val, hidx, hval, ← ofRat_add]
        exact ofRat_inj.1 hEq
      have hm' : comb.steps[idx].term.monom = m₀ := by simpa [s] using hm_eq.symm
      let m' := m₀ + Finsupp.single litT 1 + Finsupp.single litF 1
      have hs1 : s.ineq.1 = monomial (Finsupp.single litT 1 + Finsupp.single litF 1) 1 := by
        rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have h_eq : comb.steps[idx].term.monom + (Finsupp.single litT 1 + Finsupp.single litF 1) =
          m' :=
        (congrArg (· + (Finsupp.single litT 1 + Finsupp.single litF 1)) hm').trans
          (add_assoc m₀ (Finsupp.single litT 1) (Finsupp.single litF 1)).symm
      have hL' : comb.lhs.coeff m' ≤ ofRat q := by
        refine (lhs_coeff_le_step comb idx m').trans ?_
        rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ h_eq, hq]
        change ofRat q * ofRat 0 ≤ ofRat q
        rw [← ofRat_add, add_zero]
      have hneg : q < 0 := by
        have hm₀_f : (0 : ℚ) ≤ m₀ litF := Nat.cast_nonneg _
        dsimp [pot] at hpot₀_neg; linarith
      obtain ⟨hm'_T, hpot'⟩ := mem_T_of_lhs_lt_zero hneg hL'
      have hf' : (m' litF : ℚ) = (m₀ litF : ℚ) + 1 := by
        simp [m']
      exact not_lt_of_ge (hm₀_min m' hm'_T) (by dsimp [pot] at hpot₀_neg ⊢; linarith)
    · have hs2 : s.ineq.2 = monomial (Finsupp.single litT 1 + Finsupp.single litF 1) 1 := by
        rw [hI, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hs2] at hs_ne hidx
      obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
      dsimp only [s] at hq hm_eq
      have hRc : (comb.rhs.coeff m₀).untrop.untopD 0 = q := by
        have hEq : ofRat ((comb.rhs.coeff m₀).untrop.untopD 0) = ofRat q := by
          rw [← hR_val, hidx, hval, mul_one]
        exact ofRat_inj.1 hEq
      let m' := comb.steps[idx].term.monom
      have hs1 : s.ineq.1 = monomial 0 (ofRat 1) := by rw [hI, MvPolynomial.C_apply]
      have hL' : comb.lhs.coeff m' ≤ ofRat (q + 1) := by
        refine (lhs_coeff_le_step comb idx m').trans ?_
        rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (add_zero _), hq]
        change ofRat q * ofRat 1 ≤ ofRat (q + 1)
        rw [← ofRat_add]
      have hf0 : (m₀ litF : ℚ) = (m' litF : ℚ) + 1 := by
        rw [hm_eq]; simp [m']
      have hneg : q + 1 < 0 := by
        have hm'_f : (0 : ℚ) ≤ m' litF := Nat.cast_nonneg _
        dsimp [pot] at hpot₀_neg; linarith
      obtain ⟨hm'_T, hpot'⟩ := mem_T_of_lhs_lt_zero hneg hL'
      exact not_lt_of_ge (hm₀_min m' hm'_T) (by dsimp [pot] at hpot₀_neg ⊢; linarith)
    · have hs2 : s.ineq.2 = monomial 0 1 := by rw [hI]; rfl
      rw [hs2] at hs_ne hidx
      obtain ⟨q, hq, hm_eq, hval⟩ := coeff_term_mul_monomial_ne_zero hs_ne
      dsimp only [s] at hq
      have hRc : (comb.rhs.coeff m₀).untrop.untopD 0 = q := by
        have hEq : ofRat ((comb.rhs.coeff m₀).untrop.untopD 0) = ofRat q := by
          rw [← hR_val, hidx, hval, mul_one]
        exact ofRat_inj.1 hEq
      have hm' : comb.steps[idx].term.monom = m₀ := by simpa [s] using hm_eq.symm
      let m' := m₀ + Finsupp.single litT 1
      have hL' : comb.lhs.coeff m' ≤ ofRat q := by
        refine (lhs_coeff_le_step comb idx m').trans ?_
        rw [hI, mul_add, trop_coeff_add]
        refine (min_le_left _ _).trans ?_
        rw [MvPolynomial.X, coeff_term_mul_monomial_eq_of _ _ _ _ (by rw [hm']), hq]
        change ofRat q * ofRat 0 ≤ ofRat q
        rw [← ofRat_add, add_zero]
      have hneg : q < 0 := by
        have hm₀_f : (0 : ℚ) ≤ m₀ litF := Nat.cast_nonneg _
        dsimp [pot] at hpot₀_neg; linarith
      obtain ⟨hm'_T, hpot'⟩ := mem_T_of_lhs_lt_zero hneg hL'
      have hf' : (m' litF : ℚ) = (m₀ litF : ℚ) := by simp [m']
      exact not_lt_of_ge (hm₀_min m' hm'_T) (by dsimp [pot] at hpot₀_neg ⊢; linarith)
    · have hs2 : s.ineq.2 = X litT + X litF := by rw [hI]
      rw [hs2] at hs_ne hidx
      obtain ⟨q, hq, hm_or, hval⟩ := coeff_term_mul_add_ne_zero hs_ne
      dsimp only [s] at hq hm_or
      have hRc : (comb.rhs.coeff m₀).untrop.untopD 0 = q := by
        have hEq : ofRat ((comb.rhs.coeff m₀).untrop.untopD 0) = ofRat q := by
          rw [← hR_val, hidx, hval]
        exact ofRat_inj.1 hEq
      let m' := comb.steps[idx].term.monom
      have hs1 : s.ineq.1 = monomial 0 1 := by rw [hI]; rfl
      have hL' : comb.lhs.coeff m' ≤ ofRat q := by
        refine (lhs_coeff_le_step comb idx m').trans ?_
        rw [hs1, coeff_term_mul_monomial_eq_of _ _ _ _ (add_zero _), hq]
        change ofRat q * ofRat 0 ≤ ofRat q
        rw [← ofRat_add, add_zero]
      have hf_le : (m' litF : ℚ) ≤ (m₀ litF : ℚ) := by
        rcases hm_or with hm_t | hm_f
        · rw [hm_t]; simp [m']
        · rw [hm_f]; simp [m']
      have hneg : q < 0 := by
        have hm₀_f : (0 : ℚ) ≤ m₀ litF := Nat.cast_nonneg _
        dsimp [pot] at hpot₀_neg; linarith
      obtain ⟨hm'_T, hpot'⟩ := mem_T_of_lhs_lt_zero hneg hL'
      exact not_lt_of_ge (hm₀_min m' hm'_T) (by dsimp [pot] at hpot₀_neg ⊢; linarith)
  · have hle : comb.lhs.coeff m₀ ≤ comb.rhs.coeff m₀ := by
      refine (lhs_coeff_le_step comb idx m₀).trans ?_
      rw [hidx, h11]
    exact absurd hle (not_le_of_gt (rhs_lt_lhs_of_T hm₀_T))
  · exfalso; apply hs_ne; rw [hJ]; simp
  · exfalso; apply hs_ne; rw [h10]; simp

/-- **Theorem 27**: `Γ ⊕ x^2 ≤ 0 ⊕ Δ` is not derivable in `MP-NSR` from `bool01Axioms` for
any `Γ ≻ Δ`. -/
theorem theorem27_square_non_derivable {Γ Δ : TropPoly (Literal Unit)} (hsucc : strictSucc Γ Δ)
    (comb : AlgCombination (Literal Unit))
    (huses : comb.UsesFrom (mpnsSystem (bool01Axioms Unit)))
    (hlhs : comb.lhs = Γ + X litT ^ 2) (hrhs : comb.rhs = 1 + Δ) : False :=
  theorem27_square_mpnsAxioms hsucc comb (fun s hs => mpnsSystem_subset_mpnsAxioms _ (huses s hs))
    hlhs hrhs

end Theorem27

end Papers.lipics_stacs_2025_8
