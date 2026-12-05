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

public import Papers.lipics_stacs_2025_8.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Plus Nullstellensatz (Theorems 5 and 6)

This module proves completeness and soundness of Min-Plus Nullstellensatz (MP-NS) from
Section 4.1 of *Tropical Proof Systems: Between R(CP) and Resolution*
(`lipics-stacs-2025-8`, DOI `10.4230/LIPIcs.STACS.2025.8`):

* **Theorem 6 over `ℚ`** (`mpns_complete_finite`, `theorem6_finite`): a finite system `S` of
  min-plus polynomial inequalities has no roots over `ℚ` iff there is an algebraic combination
  `(f, g)` of `S` (and hence of `mpnsSystem S`) with `f ≻ g` and `g ≠ 0`.
* **Theorem 6 over `ℚ_∞`** (`mpns_complete_trop`, `theorem6_trop`): a finite system `S` of
  min-plus polynomial inequalities has no roots over `ℚ_∞` iff there is an algebraic combination
  `(f, g)` of `S` (and hence of `mpnsSystem S`) with `f ≻ g` and `0 ∈ g.support`.
* **Theorem 5** (`theorem5_nullstellensatz`): for a symmetric finite system `F` of min-plus
  polynomials, `F` has no roots over `ℚ_∞` iff there is an algebraic combination `(f, g)` of `F`
  with `f ≻ g` and `0 ∈ g.support` (`g.coeff 0 < f.coeff 0`).
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Matrix

section FiniteCompleteness

private theorem finset_sum_toList_map {α R : Type*} [AddCommMonoid R]
    (s : Finset α) (f : α → R) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]

private theorem list_sum_coeff_le_mem' {V : Type*} {l : List (TropPoly V)} {p : TropPoly V}
    (hp : p ∈ l) (m : V →₀ ℕ) : l.sum.coeff m ≤ p.coeff m := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.sum_cons, trop_coeff_add]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hp)

private noncomputable def combMulPoly {V : Type*} (P : TropPoly V) (c : AlgCombination V) :
    AlgCombination V :=
  by classical
     exact if hne : (P.support.toList.flatMap fun m =>
         if hc : P.coeff m = 0 then []
         else (c.mulTerm ⟨(P.coeff m).untrop, m⟩).steps) ≠ [] then
       ⟨P.support.toList.flatMap fun m =>
          if hc : P.coeff m = 0 then []
          else (c.mulTerm ⟨(P.coeff m).untrop, m⟩).steps, hne⟩
     else c

private theorem list_flatMap_eq_nil_iff {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = [] ↔ ∀ a ∈ l, f a = [] := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_mul_right {R : Type*} [Semiring R] (l : List R) (x : R) :
    l.sum * x = (l.map (· * x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private theorem combMulPoly_eq {V : Type*} {P : TropPoly V} (hP : P ≠ 0) (c : AlgCombination V) :
    (combMulPoly P c).lhs = P * c.lhs ∧ (combMulPoly P c).rhs = P * c.rhs ∧
      ∀ F : Set (TropIneq V), c.UsesFrom F → (combMulPoly P c).UsesFrom F := by
  classical
  let steps : List (AlgStep V) := P.support.toList.flatMap fun m =>
    if hc : P.coeff m = 0 then []
    else (c.mulTerm ⟨(P.coeff m).untrop, m⟩).steps
  have hne : steps ≠ [] := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hP
    intro h
    have h0 := (list_flatMap_eq_nil_iff _ _).1 h m (Finset.mem_toList.2 hm)
    have hm0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
    rw [dite_eq_right_of_eq_false (eq_false hm0)] at h0
    exact c.nonempty (List.map_eq_nil_iff.1 h0)
  have hcomb : combMulPoly P c = ⟨steps, hne⟩ := by
    change (if h : steps ≠ [] then ⟨steps, h⟩ else c) = ⟨steps, hne⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
  have heval : ∀ (proj : TropIneq V → TropPoly V),
      (steps.map fun s => s.term.toPoly * proj s.ineq).sum =
        P * (c.steps.map fun s => s.term.toPoly * proj s.ineq).sum := by
    intro proj
    have hPsum : P = (P.support.toList.map fun m => monomial m (P.coeff m)).sum := by
      rw [finset_sum_toList_map]
      exact MvPolynomial.as_sum P
    conv_rhs => rw [hPsum, list_sum_mul_right, List.map_map]
    clear hcomb hne hPsum
    have hstep : ∀ l : List (V →₀ ℕ),
        ((l.flatMap fun m => if hc : P.coeff m = 0 then []
            else (c.mulTerm ⟨(P.coeff m).untrop, m⟩).steps).map
              fun s => s.term.toPoly * proj s.ineq).sum =
          (l.map fun m => monomial m (P.coeff m) *
            (c.steps.map fun s => s.term.toPoly * proj s.ineq).sum).sum := by
      intro l
      induction l with
      | nil => simp
      | cons m t ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
        congr 1
        by_cases hm : P.coeff m = 0
        · simp [hm]
        · rw [dite_eq_right_of_eq_false (eq_false hm)]
          have hterm : (⟨(P.coeff m).untrop, m⟩ : TropTerm V).toPoly =
              monomial m (P.coeff m) := by
            simp [TropTerm.toPoly_def]
          simp only [AlgCombination.mulTerm_steps, List.map_map, Function.comp_def,
            TropTerm.toPoly_mul, hterm, mul_assoc]
          rw [List.sum_map_mul_left]
    exact hstep P.support.toList
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomb]
    simpa [AlgCombination.lhs_def] using heval Prod.fst
  · rw [hcomb]
    simpa [AlgCombination.rhs_def] using heval Prod.snd
  · intro F hF s hs
    rw [hcomb] at hs
    rcases List.mem_flatMap.1 hs with ⟨m, _, hm⟩
    by_cases h0 : P.coeff m = 0
    · simp [h0] at hm
    · rw [dite_eq_right_of_eq_false (eq_false h0)] at hm
      exact AlgCombination.usesFrom_mulTerm hF s hm

private noncomputable def polyFromSteps {V : Type*} (steps : List (AlgStep V))
    (I : TropIneq V) : TropPoly V :=
  by classical
     exact ((steps.filter fun s => decide (s.ineq = I)).map fun s => s.term.toPoly).sum

private noncomputable def substIneq {V : Type*} (I J : TropIneq V) (s : AlgStep V) : AlgStep V :=
  by classical
     exact ⟨s.term, if s.ineq = I then J else s.ineq⟩

private theorem substIneq_eq_of_eq {V : Type*} {I J : TropIneq V} {s : AlgStep V} (h : s.ineq = I) :
    substIneq I J s = ⟨s.term, J⟩ := by
  classical
  change ({ term := s.term, ineq := if s.ineq = I then J else s.ineq } : AlgStep V) = _
  simp [h]

private theorem substIneq_eq_of_ne {V : Type*} {I J : TropIneq V} {s : AlgStep V} (h : s.ineq ≠ I) :
    substIneq I J s = s := by
  classical
  change ({ term := s.term, ineq := if s.ineq = I then J else s.ineq } : AlgStep V) = s
  simp [h]

private theorem split_algStep_lhs {V : Type*} (steps : List (AlgStep V))
    (A₁ A₂ B₀ : TropPoly V) :
    ∃ R : TropPoly V,
      (steps.map fun s => s.term.toPoly * s.ineq.1).sum =
        polyFromSteps steps (A₁, B₀) * A₁ + R ∧
      ((steps.map (substIneq (A₁, B₀) (A₁ + A₂, B₀))).map
        fun s => s.term.toPoly * s.ineq.1).sum =
        polyFromSteps steps (A₁, B₀) * (A₁ + A₂) + R := by
  classical
  induction steps with
  | nil => exact ⟨0, by simp [polyFromSteps], by simp [polyFromSteps]⟩
  | cons a t ih =>
    obtain ⟨R, h1, h2⟩ := ih
    by_cases ha : a.ineq = (A₁, B₀)
    · have hp : polyFromSteps (a :: t) (A₁, B₀) = a.term.toPoly + polyFromSteps t (A₁, B₀) := by
        simp [polyFromSteps, ha]
      refine ⟨R, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, h1, hp, ha]; ring
      · rw [List.map_cons, List.map_cons, List.sum_cons, substIneq_eq_of_eq ha, h2, hp]; ring
    · have hp : polyFromSteps (a :: t) (A₁, B₀) = polyFromSteps t (A₁, B₀) := by
        simp [polyFromSteps, ha]
      refine ⟨a.term.toPoly * a.ineq.1 + R, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, h1, hp]; ring
      · rw [List.map_cons, List.map_cons, List.sum_cons, substIneq_eq_of_ne ha, h2, hp]; ring

private theorem replace_steps_rhs {V : Type*} (steps : List (AlgStep V))
    (A₁ A₂ B₀ : TropPoly V) :
    ((steps.map (substIneq (A₁, B₀) (A₁ + A₂, B₀))).map
      fun s => s.term.toPoly * s.ineq.2).sum =
      (steps.map fun s => s.term.toPoly * s.ineq.2).sum := by
  classical
  induction steps with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    by_cases ha : a.ineq = (A₁, B₀)
    · rw [substIneq_eq_of_eq ha, ha]
    · rw [substIneq_eq_of_ne ha]

private theorem trop_add_self {V : Type*} (p : TropPoly V) : p + p = p := by
  ext m
  rw [trop_coeff_add]
  exact min_self _

private theorem trop_evalFin_monomial_lt {V : Type*} (x : V → ℚ) (q : ℚ) (m : V →₀ ℕ) :
    evalFin x (monomial m (ofRat q)) =
      ofRat (q + m.sum fun v k => (k : ℚ) * x v) := by
  classical
  rw [evalFin_def, evalTrop_def, MvPolynomial.eval_monomial, Finsupp.prod]
  have hprod : (∏ v ∈ m.support, ofRat (x v) ^ m v) =
      ofRat (m.sum fun v k => (k : ℚ) * x v) := by
    simp only [Finsupp.sum]
    induction m.support using Finset.induction with
    | empty => simp
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, ih]
      have hpow : ∀ k : ℕ, ofRat (x v) ^ k = ofRat ((k : ℚ) * x v) := by
        intro k
        induction k with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, ihn, ← ofRat_add]
          congr 1; push_cast; ring
      rw [hpow, ← ofRat_add]
  rw [hprod, ← ofRat_add]

private theorem evalFin_sum_lt_iff {V : Type*} (x : V → ℚ) (B : TropPoly V) (a : ℚ) :
    evalFin x B < ofRat a ↔ ∃ d ∈ B.support,
      ∃ b : ℚ, B.coeff d = ofRat b ∧ b + (d.sum fun v k => (k : ℚ) * x v) < a := by
  classical
  by_cases hB : B = 0
  · subst hB
    simp only [evalFin_def, evalTrop_zero, MvPolynomial.support_zero, Finset.notMem_empty,
      false_and, exists_false, iff_false]
    exact not_lt_of_ge (MinTropical.le_zero _)
  · have hsupp : B.support.Nonempty := MvPolynomial.support_nonempty.2 hB
    have hev : evalFin x B = ∑ d ∈ B.support, B.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v := by
      simp [evalFin_def, evalTrop_def, MvPolynomial.eval_eq]
    rw [hev]
    obtain ⟨d₀, hd₀, heq⟩ := exists_mem_trop_sum_eq hsupp
      (fun d => B.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v)
    constructor
    · intro hlt
      rw [heq] at hlt
      obtain ⟨b, hb⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hd₀)
      have hmono := trop_evalFin_monomial_lt x b d₀
      have heq_mono : B.coeff d₀ * ∏ v ∈ d₀.support, ofRat (x v) ^ d₀ v =
          evalFin x (monomial d₀ (ofRat b)) := by
        simp [evalFin_def, evalTrop_def, MvPolynomial.eval_monomial, hb, Finsupp.prod]
      rw [heq_mono, hmono, ofRat_lt_ofRat] at hlt
      exact ⟨d₀, hd₀, b, hb, hlt⟩
    · rintro ⟨d, hd, b, hb, hlt⟩
      refine lt_of_le_of_lt (trop_sum_le_mem B.support _ hd) ?_
      have heq_mono : B.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v =
          evalFin x (monomial d (ofRat b)) := by
        simp [evalFin_def, evalTrop_def, MvPolynomial.eval_monomial, hb, Finsupp.prod]
      rw [heq_mono, trop_evalFin_monomial_lt, ofRat_lt_ofRat]
      exact hlt

private theorem mpns_finite_base_case {V : Type*} [Finite V]
    (S : Finset (TropIneq V))
    (hsupp : ∀ I ∈ S, I.1.support.card = 1 ∧ I.2 ≠ 0)
    (hno : ∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I) :
    ∃ comb : AlgCombination V, comb.UsesFrom {I | I ∈ S} ∧
      strictSucc comb.lhs comb.rhs ∧ comb.rhs ≠ 0 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let ι := Σ I : S, I.1.2.support
  have h1m : ∀ I ∈ S, ∃ m₁ : V →₀ ℕ, ∃ a₁ : ℚ,
      I.1 = monomial m₁ (ofRat a₁) ∧ I.1.coeff m₁ = ofRat a₁ := by
    intro I hI
    obtain ⟨m₁, hm₁⟩ := Finset.card_eq_one.1 (hsupp I hI).1
    have hm₁_mem : m₁ ∈ I.1.support := by rw [hm₁]; exact Finset.mem_singleton_self m₁
    obtain ⟨a₁, ha₁⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm₁_mem)
    refine ⟨m₁, a₁, ?_, ha₁⟩
    ext m
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hm
    · subst hm; exact ha₁
    · have hnot : m ∉ I.1.support := by rw [hm₁]; exact Finset.notMem_singleton.2 (Ne.symm hm)
      exact MvPolynomial.notMem_support_iff.1 hnot
  let mOf (I : S) : V →₀ ℕ := (h1m I.1 I.2).choose
  let aOf (I : S) : ℚ := (h1m I.1 I.2).choose_spec.choose
  have hIa : ∀ I : S,
      I.1.1 = monomial (mOf I) (ofRat (aOf I)) ∧ I.1.1.coeff (mOf I) = ofRat (aOf I) :=
    fun I => (h1m I.1 I.2).choose_spec.choose_spec
  let bOf (r : ι) : ℚ := (eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 r.2.2)).choose
  have hIb : ∀ r : ι, r.1.1.2.coeff r.2.1 = ofRat (bOf r) :=
    fun r => (eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 r.2.2)).choose_spec
  let A : Matrix ι V ℚ := fun r v => ((mOf r.1 v : ℕ) : ℚ) - (r.2.1 v : ℚ)
  let rhsVec : ι → ℚ := fun r => bOf r - aOf r.1
  have hinfeas : ¬ ∃ x : V → ℚ, A *ᵥ x ≤ rhsVec := by
    rintro ⟨x, hx⟩
    obtain ⟨I, hI, hnot⟩ := hno x
    apply hnot
    rw [isFiniteRoot_iff, isRoot_iff]
    change evalFin x I.1 ≤ evalFin x I.2
    obtain ⟨hm_eq, _⟩ := hIa ⟨I, hI⟩
    have hlhs_ev : evalFin x I.1 =
        ofRat (aOf ⟨I, hI⟩ + (mOf ⟨I, hI⟩).sum fun v k => (k : ℚ) * x v) := by
      rw [hm_eq, trop_evalFin_monomial_lt]
    rw [hlhs_ev]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨d, hd, b, hb, hdb⟩ := (evalFin_sum_lt_iff x I.2 _).1 hlt
    let r : ι := ⟨⟨I, hI⟩, ⟨d, hd⟩⟩
    have hxr := hx r
    have hb_eq : b = bOf r := by
      have : ofRat b = ofRat (bOf r) := hb.symm.trans (hIb r)
      exact ofRat_inj.1 this
    have hsum_eq : ((mOf ⟨I, hI⟩).sum fun v k => (k : ℚ) * x v) -
        (d.sum fun v k => (k : ℚ) * x v) = (A *ᵥ x) r := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp)]
      change (∑ v : V, ((mOf ⟨I, hI⟩ v : ℕ) : ℚ) * x v) - (∑ v : V, ((d v : ℕ) : ℚ) * x v) =
        ∑ v : V, (((mOf ⟨I, hI⟩ v : ℕ) : ℚ) - (d v : ℕ)) * x v
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp only [rhsVec] at hxr
    linarith
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A rhsVec).1 hinfeas
  let D : ℕ := ∏ r : ι, (y r).den
  have hD : 0 < D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => (y r).den_nz)
  let N (r : ι) : ℕ := (y r).num.natAbs * ∏ s ∈ Finset.univ.erase r, (y s).den
  have hN_cast : ∀ r : ι, (N r : ℚ) = (D : ℚ) * y r := by
    intro r
    have hyr0 : 0 ≤ y r := hy0 r
    have hnum0 : 0 ≤ (y r).num := Rat.num_nonneg.2 hyr0
    have hnat : ((y r).num.natAbs : ℤ) = (y r).num := Int.natAbs_of_nonneg hnum0
    have hnum_eq : ((y r).num.natAbs : ℚ) = ((y r).num : ℚ) := by
      have : (((y r).num.natAbs : ℤ) : ℚ) = ((y r).num : ℚ) := congrArg Int.cast hnat
      simpa using this
    have hDprod : (D : ℚ) = ((y r).den : ℚ) *
        ((∏ s ∈ Finset.univ.erase r, (y s).den : ℕ) : ℚ) := by
      have hr_mem : r ∈ (Finset.univ : Finset ι) := Finset.mem_univ r
      have := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun s => (y s).den) hr_mem
      exact_mod_cast this.symm
    have hden0 : ((y r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (y r).den_nz
    calc (N r : ℚ)
      _ = ((y r).num : ℚ) * ((∏ s ∈ Finset.univ.erase r, (y s).den : ℕ) : ℚ) := by
        simp only [N, Nat.cast_mul, hnum_eq]
      _ = ((y r).den : ℚ) * (((y r).num : ℚ) / ((y r).den : ℚ)) *
          ((∏ s ∈ Finset.univ.erase r, (y s).den : ℕ) : ℚ) := by
        rw [mul_div_cancel₀ _ hden0]
      _ = (D : ℚ) * y r := by rw [Rat.num_div_den, hDprod]; ring
  let seq : List ι := (Finset.univ : Finset ι).toList.flatMap fun r => List.replicate (N r) r
  have hseq_ne : seq ≠ [] := by
    by_contra h
    have hN0 : ∀ r : ι, N r = 0 := by
      intro r
      have hr := (list_flatMap_eq_nil_iff _ _).1 h r (Finset.mem_toList.2 (Finset.mem_univ r))
      exact (List.replicate_eq_nil_iff r).1 hr
    have hy_zero : ∀ r : ι, y r = 0 := by
      intro r
      have h1 : (D : ℚ) * y r = 0 := by rw [← hN_cast r, hN0 r]; simp
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hD.ne')
    have hsum0 : y ⬝ᵥ rhsVec = 0 := by simp [dotProduct, hy_zero]
    linarith
  have hcount : ∀ {f : ι → ℚ}, (seq.map f).sum = ∑ r : ι, (N r : ℚ) * f r := by
    intro f
    have hgen : ∀ l : List ι,
        ((l.flatMap fun r => List.replicate (N r) r).map f).sum =
          (l.map fun r => (N r : ℚ) * f r).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
        congr 1
        induction (N a) with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, List.map_cons, List.sum_cons, ihk]
          push_cast; ring
    rw [← finset_sum_toList_map Finset.univ (fun r => (N r : ℚ) * f r)]
    exact hgen Finset.univ.toList
  have hlist_apply : ∀ (f : ι → V →₀ ℕ) (v : V),
      (seq.map f).sum v = (seq.map fun r => f r v).sum := by
    intro f v
    suffices hgen : ∀ l : List ι, (l.map f).sum v = (l.map fun r => f r v).sum from hgen seq
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]
  have hM_eq : (seq.map fun r => mOf r.1).sum = (seq.map fun r => (r.2 : V →₀ ℕ)).sum := by
    ext v
    rw [hlist_apply (fun r => mOf r.1) v, hlist_apply (fun r => (r.2 : V →₀ ℕ)) v]
    have hnat_cast : ∀ (g : ι → ℕ),
        ((seq.map g).sum : ℚ) = (seq.map fun r => (g r : ℚ)).sum := by
      intro g
      suffices hgen : ∀ l : List ι, ((l.map g).sum : ℚ) = (l.map fun r => (g r : ℚ)).sum from
        hgen seq
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    have hv_rat : ((seq.map fun r => mOf r.1 v).sum : ℚ) =
        ((seq.map fun r => (r.2 : V →₀ ℕ) v).sum : ℚ) := by
      rw [hnat_cast (fun r => mOf r.1 v), hnat_cast (fun r => (r.2 : V →₀ ℕ) v), hcount, hcount]
      have hyAv := congrFun hyA v
      simp only [vecMul, dotProduct, Pi.zero_apply] at hyAv
      have hmulD : (D : ℚ) * ∑ r : ι, y r * (((mOf r.1 v : ℕ) : ℚ) - ((r.2 : V →₀ ℕ) v : ℚ)) =
          0 := by
        simp [A, hyAv]
      rw [Finset.mul_sum] at hmulD
      have hrew : ∀ r : ι, (D : ℚ) * (y r * (((mOf r.1 v : ℕ) : ℚ) - ((r.2 : V →₀ ℕ) v : ℚ))) =
          (N r : ℚ) * ((mOf r.1 v : ℕ) : ℚ) - (N r : ℚ) * ((r.2 : V →₀ ℕ) v : ℚ) := by
        intro r
        rw [← mul_assoc, ← hN_cast r, mul_sub]
      simp_rw [hrew, Finset.sum_sub_distrib, sub_eq_zero] at hmulD
      exact hmulD
    exact Nat.cast_injective hv_rat
  have hδ : 0 < (seq.map fun r => aOf r.1 - bOf r).sum := by
    rw [hcount]
    have hmulD : (D : ℚ) * (y ⬝ᵥ rhsVec) < 0 :=
      mul_neg_of_pos_of_neg (Nat.cast_pos.2 hD) hyb
    rw [dotProduct, Finset.mul_sum] at hmulD
    have hrew : ∀ r : ι, (D : ℚ) * (y r * rhsVec r) =
        -((N r : ℚ) * (aOf r.1 - bOf r)) := by
      intro r
      rw [← mul_assoc, ← hN_cast r]
      simp only [rhsVec]; ring
    simp_rw [hrew, Finset.sum_neg_distrib, neg_lt_zero] at hmulD
    exact hmulD
  let L := seq.length
  have hL : 0 < L := List.length_pos_of_ne_nil hseq_ne
  let δ : ℚ := (seq.map fun r => aOf r.1 - bOf r).sum
  let ε : ℚ := δ / (L : ℚ)
  have hε : 0 < ε := div_pos hδ (Nat.cast_pos.2 hL)
  let prefixD (k : ℕ) : V →₀ ℕ := ((seq.take k).map fun r => r.2.1).sum
  let suffixM (k : ℕ) : V →₀ ℕ := ((seq.drop (k + 1)).map fun r => mOf r.1).sum
  let prefixB (k : ℕ) : ℚ := ((seq.take k).map fun r => bOf r).sum
  let suffixA (k : ℕ) : ℚ := ((seq.drop (k + 1)).map fun r => aOf r.1).sum
  let stepK (k : Fin L) : AlgStep V :=
    let r := seq[k]
    ⟨TropTerm.ofRatMonom (prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε)
      (prefixD k.1 + suffixM k.1), r.1.1⟩
  let steps : List (AlgStep V) := List.ofFn stepK
  have hsteps_ne : steps ≠ [] := by
    simp [steps, List.ofFn_eq_nil_iff, hL.ne']
  let comb : AlgCombination V := ⟨steps, hsteps_ne⟩
  let P_mon (k : ℕ) : V →₀ ℕ :=
    prefixD k + ((seq.drop k).map fun r => mOf r.1).sum
  let q_val (k : ℕ) : ℚ :=
    prefixB k + ((seq.drop k).map fun r => aOf r.1).sum + (k : ℚ) * ε
  have htake_drop_m : ∀ k : Fin L,
      prefixD k.1 + suffixM k.1 + mOf seq[k].1 = P_mon k.1 := by
    intro k
    have hdrop : seq.drop k.1 = seq[k] :: seq.drop (k.1 + 1) :=
      List.drop_eq_getElem_cons k.isLt
    simp only [P_mon, suffixM, hdrop, List.map_cons, List.sum_cons]; abel
  have htake_drop_d : ∀ k : Fin L,
      prefixD k.1 + suffixM k.1 + seq[k].2.1 = P_mon (k.1 + 1) := by
    intro k
    have htake : seq.take (k.1 + 1) = seq.take k.1 ++ [seq[k]] :=
      List.take_succ_eq_append_getElem k.isLt
    simp only [P_mon, prefixD, suffixM, htake, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]; abel
  have htake_drop_a : ∀ k : Fin L,
      prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε + aOf seq[k].1 = q_val k.1 := by
    intro k
    have hdrop : seq.drop k.1 = seq[k] :: seq.drop (k.1 + 1) :=
      List.drop_eq_getElem_cons k.isLt
    simp only [q_val, suffixA, hdrop, List.map_cons, List.sum_cons]; ring
  have htake_drop_b : ∀ k : Fin L,
      prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε + bOf seq[k] = q_val (k.1 + 1) - ε := by
    intro k
    have htake : seq.take (k.1 + 1) = seq.take k.1 ++ [seq[k]] :=
      List.take_succ_eq_append_getElem k.isLt
    simp only [q_val, prefixB, suffixA, htake, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_one]; ring
  have hPL_eq : P_mon L = P_mon 0 := by
    simp only [P_mon, prefixD, L, List.take_length, List.drop_length, List.map_nil, List.sum_nil,
      add_zero, List.take_zero, List.drop_zero, zero_add]
    exact hM_eq.symm
  have hqL_eq : q_val L - ε = q_val 0 - ε := by
    have ha : ∀ l : List ι,
        ((l.map fun r => aOf r.1).sum) - ((l.map fun r => bOf r).sum) =
          (l.map fun r => aOf r.1 - bOf r).sum := by
      intro l
      induction l with
      | nil => simp
      | cons r t ih => simp only [List.map_cons, List.sum_cons]; linarith
    have hseq_d : ((seq.map fun r => aOf r.1).sum) - ((seq.map fun r => bOf r).sum) = δ := ha seq
    simp only [q_val, prefixB, L, List.take_length, List.drop_length, List.map_nil, List.sum_nil,
      add_zero, Nat.cast_zero, zero_mul, List.take_zero, List.drop_zero, zero_add]
    have hLε : (L : ℚ) * ε = δ := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hL.ne')
    linarith
  have hlhs_step : ∀ k : Fin L,
      (stepK k).term.toPoly * (stepK k).ineq.1 =
        monomial (P_mon k.1) (ofRat (q_val k.1)) := by
    intro k
    simp only [stepK, TropTerm.toPoly_ofRatMonom]
    rw [(hIa seq[k].1).1, MvPolynomial.monomial_mul_monomial,
      htake_drop_m k, ← ofRat_add, htake_drop_a k]
  have hrhs_step_le : ∀ k : Fin L,
      ((stepK k).term.toPoly * (stepK k).ineq.2).coeff (P_mon (k.1 + 1)) ≤
        ofRat (q_val (k.1 + 1) - ε) := by
    intro k
    have hmon : (TropTerm.ofRatMonom (prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε)
        (prefixD k.1 + suffixM k.1)).monom + seq[k].2.1 = P_mon (k.1 + 1) := htake_drop_d k
    have htc : MinTropical.trop (TropTerm.ofRatMonom (prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε)
        (prefixD k.1 + suffixM k.1)).coeff =
        ofRat (prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε) := rfl
    change ((TropTerm.ofRatMonom (prefixB k.1 + suffixA k.1 + (k.1 : ℚ) * ε)
        (prefixD k.1 + suffixM k.1)).toPoly * seq[k].1.1.2).coeff (P_mon (k.1 + 1)) ≤ _
    rw [← hmon, TropTerm.coeff_toPoly_mul, htc, hIb seq[k], ← ofRat_add, htake_drop_b k]
  refine ⟨comb, ?_, ?_, ?_⟩
  · intro s hs
    simp only [comb, steps, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact seq[k].1.2
  · rw [strictSucc_iff]
    intro m hm
    have hlhs_sum : comb.lhs = ∑ k : Fin L, monomial (P_mon k.1) (ofRat (q_val k.1)) := by
      simp only [comb, AlgCombination.lhs_def, steps, List.map_ofFn, Function.comp_def, hlhs_step]
      rw [← List.sum_ofFn]
    have hsupp_ne : (Finset.univ.filter fun k : Fin L => P_mon k.1 = m).Nonempty := by
      by_contra hempty
      apply hm
      rw [hlhs_sum]
      simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left] at hempty
      simp [MvPolynomial.coeff_monomial, hempty]
    have hlhs_coeff : comb.lhs.coeff m =
        ∑ k ∈ Finset.univ.filter (fun k : Fin L => P_mon k.1 = m), ofRat (q_val k.1) := by
      rw [hlhs_sum, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_filter]
    obtain ⟨kstar, hkstar_mem, hkstar_eq⟩ := exists_mem_trop_sum_eq hsupp_ne
      (fun k : Fin L => ofRat (q_val k.1))
    have hm_eq : P_mon kstar.1 = m := (Finset.mem_filter.1 hkstar_mem).2
    rw [hlhs_coeff, hkstar_eq]
    rcases Nat.eq_zero_or_pos kstar.1 with h0 | hpos
    · let kprev : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
      have hkL : kprev.1 + 1 = L := Nat.sub_add_cancel hL
      have hstep_mem : stepK kprev ∈ comb.steps := List.mem_ofFn.2 ⟨kprev, rfl⟩
      have hrhs_le : comb.rhs.coeff m ≤
        ((stepK kprev).term.toPoly * (stepK kprev).ineq.2).coeff m :=
        list_sum_coeff_le_mem' (List.mem_map.2 ⟨stepK kprev, hstep_mem, rfl⟩) m
      have hm_eqL : m = P_mon (kprev.1 + 1) := by rw [← hm_eq, h0, ← hPL_eq, hkL]
      have hstep_le := hrhs_step_le kprev
      rw [← hm_eqL] at hstep_le
      rw [hkL, hqL_eq] at hstep_le
      refine lt_of_le_of_lt (hrhs_le.trans hstep_le) ?_
      rw [h0, ofRat_lt_ofRat]; linarith
    · let kprev : Fin L := ⟨kstar.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) kstar.isLt⟩
      have hkprev : kprev.1 + 1 = kstar.1 := Nat.sub_add_cancel hpos
      have hstep_mem : stepK kprev ∈ comb.steps := List.mem_ofFn.2 ⟨kprev, rfl⟩
      have hrhs_le : comb.rhs.coeff m ≤
        ((stepK kprev).term.toPoly * (stepK kprev).ineq.2).coeff m :=
        list_sum_coeff_le_mem' (List.mem_map.2 ⟨stepK kprev, hstep_mem, rfl⟩) m
      have hstep_le := hrhs_step_le kprev
      rw [hkprev, hm_eq] at hstep_le
      refine lt_of_le_of_lt (hrhs_le.trans hstep_le) ?_
      rw [ofRat_lt_ofRat]; linarith
  · intro h0
    let k0 : Fin L := ⟨0, hL⟩
    have hstep0 := hrhs_step_le k0
    have hrhs_le : comb.rhs.coeff (P_mon (k0.1 + 1)) ≤
        ((stepK k0).term.toPoly * (stepK k0).ineq.2).coeff (P_mon (k0.1 + 1)) :=
      list_sum_coeff_le_mem' (List.mem_map.2 ⟨stepK k0, List.mem_ofFn.2 ⟨k0, rfl⟩, rfl⟩) _
    have hbad : (0 : TropVal) ≤ ofRat (q_val (k0.1 + 1) - ε) := by
      simpa [h0] using hrhs_le.trans hstep0
    have hlt : ofRat (q_val (k0.1 + 1) - ε) < 0 :=
      lt_of_le_of_ne (MinTropical.le_zero _) (ofRat_ne_zero _)
    exact not_lt_of_ge hbad hlt

private theorem mpns_finite_inductive {V : Type*} [Finite V] :
    ∀ M : ℕ, ∀ S : Finset (TropIneq V),
      (∀ I ∈ S, I.1 ≠ 0 ∧ I.2 ≠ 0) →
      (∑ I ∈ S, (I.1.support.card - 1)) = M →
      (∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I) →
      ∃ comb : AlgCombination V, comb.UsesFrom {I | I ∈ S} ∧
        strictSucc comb.lhs comb.rhs ∧ comb.rhs ≠ 0 := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro S hne hM hno
    by_cases hM0 : M = 0
    · apply mpns_finite_base_case S
      · intro I hI
        have hsum0 : ∑ J ∈ S, (J.1.support.card - 1) = 0 := hM.trans hM0
        have hle := Finset.sum_eq_zero_iff.1 hsum0 I hI
        have hpos : 0 < I.1.support.card :=
          Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hne I hI).1)
        exact ⟨by omega, (hne I hI).2⟩
      · exact hno
    · have hgt : ∃ I ∈ S, 1 < I.1.support.card := by
        by_contra hnone; push Not at hnone; apply hM0; rw [← hM]
        exact Finset.sum_eq_zero fun I hI => by have := hnone I hI; omega
      obtain ⟨I₀, hI₀, hcard⟩ := hgt
      have hne1 : I₀.1.support.Nonempty := MvPolynomial.support_nonempty.2 (hne I₀ hI₀).1
      obtain ⟨m₀, hm₀⟩ := hne1
      let A₁ : TropPoly V := monomial m₀ (I₀.1.coeff m₀)
      let A₂ : TropPoly V := ∑ m ∈ I₀.1.support.erase m₀, monomial m (I₀.1.coeff m)
      have hA₁₂ : A₁ + A₂ = I₀.1 := by
        have has := MvPolynomial.as_sum I₀.1
        rw [← Finset.insert_erase hm₀, Finset.sum_insert (Finset.notMem_erase m₀ _)] at has
        exact has.symm
      have hA₁_card : A₁.support.card = 1 := by
        have hsupp1 : A₁.support = {m₀} := by
          ext m
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, Finset.mem_singleton]
          split_ifs with h
          · subst h; simpa using MvPolynomial.mem_support_iff.1 hm₀
          · simp [Ne.symm h]
        rw [hsupp1, Finset.card_singleton]
      have hA₂_card : A₂.support.card ≤ I₀.1.support.card - 1 := by
        have hsub : A₂.support ⊆ I₀.1.support.erase m₀ := MvPolynomial.support_sum.trans (by
          refine Finset.biUnion_subset.2 fun m hm => ?_
          intro k hk
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hk
          split_ifs at hk with heq
          · subst heq; exact hm
          · simp at hk)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hm₀])
      have hA₁_ne : A₁ ≠ 0 := MvPolynomial.support_nonempty.1 (Finset.card_pos.1 (by omega))
      have hA₂_ne : A₂ ≠ 0 := by
        intro h0
        have h1 : A₁ = I₀.1 := by rw [← hA₁₂, h0, add_zero]
        have := hA₁_card
        rw [h1] at this; omega
      let S₁ : Finset (TropIneq V) := insert (A₁, I₀.2) (S.erase I₀)
      let S₂ : Finset (TropIneq V) := insert (A₂, I₀.2) (S.erase I₀)
      have hne_erase : ∀ I ∈ S.erase I₀, I.1 ≠ 0 ∧ I.2 ≠ 0 :=
        fun I hI => hne I (Finset.mem_of_mem_erase hI)
      have hne₁ : ∀ I ∈ S₁, I.1 ≠ 0 ∧ I.2 ≠ 0 := by
        intro I hI
        rcases Finset.mem_insert.1 hI with rfl | hI
        · exact ⟨hA₁_ne, (hne I₀ hI₀).2⟩
        · exact hne_erase I hI
      have hne₂ : ∀ I ∈ S₂, I.1 ≠ 0 ∧ I.2 ≠ 0 := by
        intro I hI
        rcases Finset.mem_insert.1 hI with rfl | hI
        · exact ⟨hA₂_ne, (hne I₀ hI₀).2⟩
        · exact hne_erase I hI
      have hI₀_le_M : I₀.1.support.card - 1 ≤ M := by
        rw [← hM]
        exact Finset.single_le_sum (f := fun I : TropIneq V => I.1.support.card - 1)
          (fun _ _ => Nat.zero_le _) hI₀
      have hM_erase : ∑ I ∈ S.erase I₀, (I.1.support.card - 1) = M - (I₀.1.support.card - 1) := by
        have := Finset.add_sum_erase S (fun I : TropIneq V => I.1.support.card - 1) hI₀
        omega
      have hM₁_lt : ∑ I ∈ S₁, (I.1.support.card - 1) < M := by
        by_cases hm : (A₁, I₀.2) ∈ S.erase I₀
        · rw [show S₁ = S.erase I₀ from Finset.insert_eq_of_mem hm, hM_erase]; omega
        · rw [Finset.sum_insert hm, hA₁_card, Nat.sub_self, zero_add, hM_erase]; omega
      have hM₂_lt : ∑ I ∈ S₂, (I.1.support.card - 1) < M := by
        by_cases hm : (A₂, I₀.2) ∈ S.erase I₀
        · rw [show S₂ = S.erase I₀ from Finset.insert_eq_of_mem hm, hM_erase]; omega
        · have hsub : ∑ I ∈ S₂, (I.1.support.card - 1) =
              (A₂.support.card - 1) + ∑ I ∈ S.erase I₀, (I.1.support.card - 1) :=
            Finset.sum_insert hm
          rw [hsub, hM_erase]
          omega
      have hno₁ : ∀ x : V → ℚ, ∃ I ∈ S₁, ¬ IsFiniteRoot x I := by
        intro x
        obtain ⟨I, hI, hnot⟩ := hno x
        by_cases hIeq : I = I₀
        · subst hIeq
          refine ⟨(A₁, I.2), Finset.mem_insert_self _ _, ?_⟩
          intro hroot; apply hnot
          have hle : evalFin x I.1 ≤ evalFin x A₁ := by
            rw [← hA₁₂, evalFin_def, evalTrop_add]; exact min_le_left _ _
          exact hle.trans hroot
        · exact ⟨I, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hIeq, hI⟩), hnot⟩
      have hno₂ : ∀ x : V → ℚ, ∃ I ∈ S₂, ¬ IsFiniteRoot x I := by
        intro x
        obtain ⟨I, hI, hnot⟩ := hno x
        by_cases hIeq : I = I₀
        · subst hIeq
          refine ⟨(A₂, I.2), Finset.mem_insert_self _ _, ?_⟩
          intro hroot; apply hnot
          have hle : evalFin x I.1 ≤ evalFin x A₂ := by
            rw [← hA₁₂, evalFin_def, evalTrop_add]; exact min_le_right _ _
          exact hle.trans hroot
        · exact ⟨I, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hIeq, hI⟩), hnot⟩
      obtain ⟨C₁, hU₁, hS₁, hR₁⟩ := ih _ hM₁_lt S₁ hne₁ rfl hno₁
      obtain ⟨C₂, hU₂, hS₂, hR₂⟩ := ih _ hM₂_lt S₂ hne₂ rfl hno₂
      let P₁ := polyFromSteps C₁.steps (A₁, I₀.2)
      let P₂ := polyFromSteps C₂.steps (A₂, I₀.2)
      let C₁' : AlgCombination V := ⟨C₁.steps.map (substIneq (A₁, I₀.2) I₀), by simp [C₁.nonempty]⟩
      let C₂' : AlgCombination V := ⟨C₂.steps.map (substIneq (A₂, I₀.2) I₀), by simp [C₂.nonempty]⟩
      have hU₁' : C₁'.UsesFrom {I | I ∈ S} := by
        intro s hs; rw [List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
        by_cases heq : s₀.ineq = (A₁, I₀.2)
        · rw [substIneq_eq_of_eq heq]; exact hI₀
        · rw [substIneq_eq_of_ne heq]
          rcases Finset.mem_insert.1 (hU₁ s₀ hs₀) with heq' | her
          · exact absurd heq' heq
          · exact Finset.mem_of_mem_erase her
      have hU₂' : C₂'.UsesFrom {I | I ∈ S} := by
        intro s hs; rw [List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
        by_cases heq : s₀.ineq = (A₂, I₀.2)
        · rw [substIneq_eq_of_eq heq]; exact hI₀
        · rw [substIneq_eq_of_ne heq]
          rcases Finset.mem_insert.1 (hU₂ s₀ hs₀) with heq' | her
          · exact absurd heq' heq
          · exact Finset.mem_of_mem_erase her
      obtain ⟨R₁, hL₁, hL₁'⟩ := split_algStep_lhs C₁.steps A₁ A₂ I₀.2
      obtain ⟨R₂, hL₂, hL₂'⟩ := split_algStep_lhs C₂.steps A₂ A₁ I₀.2
      have hC₁'_lhs : C₁'.lhs = C₁.lhs + P₁ * A₂ := by
        have hI₀p : I₀ = (A₁ + A₂, I₀.2) := Prod.ext hA₁₂.symm rfl
        change ((C₁.steps.map (substIneq (A₁, I₀.2) I₀)).map
          fun s => s.term.toPoly * s.ineq.1).sum = _
        rw [hI₀p, hL₁']
        have hC₁_eq : C₁.lhs = P₁ * A₁ + R₁ := hL₁
        rw [hC₁_eq]; ring
      have hC₂'_lhs : C₂'.lhs = C₂.lhs + P₂ * A₁ := by
        have hI₀p : I₀ = (A₂ + A₁, I₀.2) := Prod.ext (by rw [add_comm, hA₁₂]) rfl
        change ((C₂.steps.map (substIneq (A₂, I₀.2) I₀)).map
          fun s => s.term.toPoly * s.ineq.1).sum = _
        rw [hI₀p, hL₂']
        have hC₂_eq : C₂.lhs = P₂ * A₂ + R₂ := hL₂
        rw [hC₂_eq]; ring
      have hC₁'_rhs : C₁'.rhs = C₁.rhs := by
        have hI₀p : I₀ = (A₁ + A₂, I₀.2) := Prod.ext hA₁₂.symm rfl
        change ((C₁.steps.map (substIneq (A₁, I₀.2) I₀)).map
          fun s => s.term.toPoly * s.ineq.2).sum = C₁.rhs
        rw [hI₀p]; exact replace_steps_rhs C₁.steps A₁ A₂ I₀.2
      have hC₂'_rhs : C₂'.rhs = C₂.rhs := by
        have hI₀p : I₀ = (A₂ + A₁, I₀.2) := Prod.ext (by rw [add_comm, hA₁₂]) rfl
        change ((C₂.steps.map (substIneq (A₂, I₀.2) I₀)).map
          fun s => s.term.toPoly * s.ineq.2).sum = C₂.rhs
        rw [hI₀p]; exact replace_steps_rhs C₂.steps A₂ A₁ I₀.2
      by_cases hP₁ : P₁ = 0
      · refine ⟨C₁', hU₁', ?_, ?_⟩
        · rwa [hC₁'_lhs, hP₁, zero_mul, add_zero, hC₁'_rhs]
        · rwa [hC₁'_rhs]
      · by_cases hP₂ : P₂ = 0
        · refine ⟨C₂', hU₂', ?_, ?_⟩
          · rwa [hC₂'_lhs, hP₂, zero_mul, add_zero, hC₂'_rhs]
          · rwa [hC₂'_rhs]
        · let D₁ := combMulPoly P₂ C₁'
          let D₂ := combMulPoly P₁ C₂'
          let C := D₁.append D₂
          obtain ⟨hD₁_lhs, hD₁_rhs, hD₁_u⟩ := combMulPoly_eq hP₂ C₁'
          obtain ⟨hD₂_lhs, hD₂_rhs, hD₂_u⟩ := combMulPoly_eq hP₁ C₂'
          have hClhs : C.lhs = P₂ * C₁.lhs + P₁ * C₂.lhs := by
            rw [AlgCombination.lhs_append, hD₁_lhs, hD₂_lhs, hC₁'_lhs, hC₂'_lhs]
            have heq1 : C₁.lhs = P₁ * A₁ + R₁ := hL₁
            have heq2 : C₂.lhs = P₂ * A₂ + R₂ := hL₂
            calc P₂ * (C₁.lhs + P₁ * A₂) + P₁ * (C₂.lhs + P₂ * A₁)
              _ = (P₂ * P₁ * A₁ + P₂ * P₁ * A₁ + P₂ * R₁) +
                  (P₁ * P₂ * A₂ + P₁ * P₂ * A₂ + P₁ * R₂) := by rw [heq1, heq2]; ring
              _ = (P₂ * P₁ * A₁ + P₂ * R₁) + (P₁ * P₂ * A₂ + P₁ * R₂) := by
                rw [trop_add_self, trop_add_self]
              _ = P₂ * C₁.lhs + P₁ * C₂.lhs := by rw [heq1, heq2]; ring
          have hCrhs : C.rhs = P₂ * C₁.rhs + P₁ * C₂.rhs := by
            rw [AlgCombination.rhs_append, hD₁_rhs, hD₂_rhs, hC₁'_rhs, hC₂'_rhs]
          refine ⟨C, AlgCombination.usesFrom_append (hD₁_u _ hU₁') (hD₂_u _ hU₂'), ?_, ?_⟩
          · rw [hClhs, hCrhs, mul_comm P₂ C₁.lhs, mul_comm P₂ C₁.rhs,
              mul_comm P₁ C₂.lhs, mul_comm P₁ C₂.rhs]
            exact strictSucc_add (strictSucc_mul_poly hS₁ P₂) (strictSucc_mul_poly hS₂ P₁)
          · intro h0
            rw [hCrhs] at h0
            let x0 : V → ℚ := fun _ => 0
            have hev0 : evalFin x0 (P₂ * C₁.rhs + P₁ * C₂.rhs) = 0 := by
              rw [h0, evalFin_def, evalTrop_zero]
            have hev_add : evalFin x0 (P₂ * C₁.rhs + P₁ * C₂.rhs) =
                min (evalFin x0 P₂ * evalFin x0 C₁.rhs)
                  (evalFin x0 P₁ * evalFin x0 C₂.rhs) := by
              simp only [evalFin_def, evalTrop_add, evalTrop_mul]; rfl
            have hle : (0 : TropVal) ≤ evalFin x0 P₂ * evalFin x0 C₁.rhs := by
              rw [← hev0, hev_add]; exact min_le_left _ _
            have hprod0 : evalFin x0 P₂ * evalFin x0 C₁.rhs = 0 :=
              le_antisymm (show _ ≤ (0 : TropVal) from MinTropical.le_zero _) hle
            obtain ⟨r₂, hr₂⟩ := eq_ofRat_of_ne_zero (evalFin_ne_zero_of_ne_zero x0 hP₂)
            obtain ⟨r₁, hr₁⟩ := eq_ofRat_of_ne_zero (evalFin_ne_zero_of_ne_zero x0 hR₁)
            rw [hr₂, hr₁, ← ofRat_add] at hprod0
            exact ofRat_ne_zero _ hprod0

/-- **Completeness over `ℚ`**: if a finite system `S` of min-plus inequalities has no rational
roots, then there exists an algebraic combination of `S` (hence of `mpnsSystem S`) with
`comb.lhs ≻ comb.rhs` and `comb.rhs ≠ 0`. -/
theorem mpns_complete_finite_direct {V : Type*} [Finite V]
    (S : Finset (TropIneq V)) (hno : ∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I) :
    ∃ comb : AlgCombination V, comb.UsesFrom {I | I ∈ S} ∧
      strictSucc comb.lhs comb.rhs ∧ comb.rhs ≠ 0 := by
  classical
  by_cases h0 : ∃ I ∈ S, I.1 = 0 ∧ I.2 ≠ 0
  · obtain ⟨I, hI, hI1, hI2⟩ := h0
    let comb : AlgCombination V := ⟨[⟨TropTerm.ofRatMonom 0 0, I⟩], by simp⟩
    refine ⟨comb, ?_, ?_, ?_⟩
    · intro s hs; simp only [comb, List.mem_singleton] at hs; rw [hs]; exact hI
    · simp [comb, AlgCombination.lhs_def, hI1, strictSucc_iff]
    · simp [comb, AlgCombination.rhs_def, hI2]
  · let S' := S.filter fun I : TropIneq V => I.1 ≠ 0 ∧ I.2 ≠ 0
    have hno' : ∀ x : V → ℚ, ∃ I ∈ S', ¬ IsFiniteRoot x I := by
      intro x
      obtain ⟨I, hI, hnot⟩ := hno x
      refine ⟨I, Finset.mem_filter.2 ⟨hI, ?_, ?_⟩, hnot⟩
      · intro hI1; apply hnot
        have hI2 : I.2 = 0 := by
          by_contra hne; exact h0 ⟨I, hI, hI1, hne⟩
        simp [isFiniteRoot_iff, isRoot_iff, hI1, hI2]
      · intro hI2; apply hnot
        simp [isFiniteRoot_iff, isRoot_iff, hI2, MinTropical.le_zero]
    obtain ⟨comb, hU, hS, hR⟩ := mpns_finite_inductive (∑ I ∈ S', (I.1.support.card - 1)) S'
      (fun I hI => (Finset.mem_filter.1 hI).2) rfl hno'
    refine ⟨comb, fun s hs => (Finset.mem_filter.1 (hU s hs)).1, hS, hR⟩

/-- **Theorem 6 over `ℚ`** (finite-root version): a finite system `S` of min-plus inequalities
has no roots over `ℚ` iff it has an `IsMPNSFiniteRefutation`. -/
theorem theorem6_finite {V : Type*} [Finite V] (S : Finset (TropIneq V)) :
    (¬ ∃ x : V → ℚ, ∀ I ∈ S, IsFiniteRoot x I) ↔
      ∃ comb : AlgCombination V, IsMPNSFiniteRefutation {I | I ∈ S} comb := by
  constructor
  · intro hno
    have hno' : ∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I := by
      intro x; by_contra h; push Not at h; exact hno ⟨x, h⟩
    obtain ⟨comb, hU, hS, hR⟩ := mpns_complete_finite_direct S hno'
    exact ⟨comb, fun s hs => subset_mpnsSystem _ (hU s hs), hS, hR⟩
  · rintro ⟨comb, href⟩ ⟨x, hx⟩
    exact not_isFiniteRoot_of_isMPNSFiniteRefutation href x hx

end FiniteCompleteness

section TropCompleteness

private def Elim {V : Type*} (S : Set (TropIneq V)) : Set (V →₀ ℕ) :=
  { m : V →₀ ℕ | ∃ C : AlgCombination V, C.UsesFrom S ∧ strictSucc C.lhs C.rhs ∧
    m ∈ C.rhs.support }

private theorem elim_add {V : Type*} {S : Set (TropIneq V)} {m : V →₀ ℕ} (hm : m ∈ Elim S)
    (p : V →₀ ℕ) : m + p ∈ Elim S := by
  classical
  obtain ⟨C, hU, hS, hmem⟩ := hm
  let t : TropTerm V := TropTerm.ofRatMonom 0 p
  refine ⟨C.mulTerm t, AlgCombination.usesFrom_mulTerm hU, ?_, ?_⟩
  · rw [AlgCombination.lhs_mulTerm, AlgCombination.rhs_mulTerm,
      mul_comm t.toPoly C.lhs, mul_comm t.toPoly C.rhs]
    exact strictSucc_mul_term hS (TropTerm.isFinite_of_ofRatMonom 0 p)
  · rw [MvPolynomial.mem_support_iff, AlgCombination.rhs_mulTerm, add_comm m p]
    have hadd : p + m = t.monom + m := rfl
    have htc : MinTropical.trop t.coeff = 1 := by
      rw [show t.coeff = ((0 : ℚ) : WithTop ℚ) from rfl]; exact ofRat_zero
    rw [hadd, TropTerm.coeff_toPoly_mul, htc, one_mul]
    exact MvPolynomial.mem_support_iff.1 hmem

private theorem elim_of_le {V : Type*} {S : Set (TropIneq V)} {m q : V →₀ ℕ} (hm : m ∈ Elim S)
    (hle : m ≤ q) : q ∈ Elim S := by
  obtain ⟨p, hp⟩ := exists_add_of_le hle
  rw [hp]; exact elim_add hm p

private theorem elim_of_violators_in_elim {V : Type*} {S : Set (TropIneq V)}
    (B : AlgCombination V) (hU : B.UsesFrom S) {d : V →₀ ℕ} (hd : d ∈ B.rhs.support)
    (hviol : ∀ m ∈ B.lhs.support, ¬ B.rhs.coeff m < B.lhs.coeff m → m ∈ Elim S) :
    d ∈ Elim S := by
  classical
  let viol : AlgCombination V → Finset (V →₀ ℕ) :=
    fun X => X.lhs.support.filter fun m => ¬ X.rhs.coeff m < X.lhs.coeff m
  have hgen : ∀ k : ℕ, ∀ X : AlgCombination V,
      X.UsesFrom S → d ∈ X.rhs.support → (viol X).card = k →
      (∀ m ∈ X.lhs.support, ¬ X.rhs.coeff m < X.lhs.coeff m → m ∈ Elim S) →
      d ∈ Elim S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro X hUX hdX hk hviolX
      by_cases hk0 : k = 0
      · have hempty : viol X = ∅ := Finset.card_eq_zero.1 (hk.trans hk0)
        refine ⟨X, hUX, ?_, hdX⟩
        rw [strictSucc_iff]
        intro m hm
        by_contra hnot
        have hm_viol : m ∈ viol X := Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hm, hnot⟩
        rw [hempty] at hm_viol
        exact Finset.notMem_empty m hm_viol
      · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.1 (by omega : 0 < (viol X).card)
        have hm₀_supp : m₀ ∈ X.lhs.support := (Finset.mem_filter.1 hm₀).1
        have hm₀_not : ¬ X.rhs.coeff m₀ < X.lhs.coeff m₀ := (Finset.mem_filter.1 hm₀).2
        obtain ⟨C, hUC, hSC, hm₀C⟩ := hviolX m₀ hm₀_supp hm₀_not
        obtain ⟨l, hl⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm₀_supp)
        obtain ⟨r, hr⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm₀C)
        let q : ℚ := l - r - 1
        let t : TropTerm V := TropTerm.ofRatMonom q 0
        let C' := C.mulTerm t
        let X' := X.append C'
        have htfin : t.IsFinite := TropTerm.isFinite_of_ofRatMonom q 0
        have hSC' : strictSucc C'.lhs C'.rhs := by
          rw [AlgCombination.lhs_mulTerm, AlgCombination.rhs_mulTerm,
            mul_comm t.toPoly C.lhs, mul_comm t.toPoly C.rhs]
          exact strictSucc_mul_term hSC htfin
        have hC'rhs_m₀ : C'.rhs.coeff m₀ = ofRat (l - 1) := by
          rw [AlgCombination.rhs_mulTerm]
          have hadd : t.monom + m₀ = m₀ := zero_add m₀
          calc (t.toPoly * C.rhs).coeff m₀
            _ = (t.toPoly * C.rhs).coeff (t.monom + m₀) := by rw [hadd]
            _ = MinTropical.trop t.coeff * C.rhs.coeff m₀ := TropTerm.coeff_toPoly_mul t C.rhs m₀
            _ = ofRat q * ofRat r := by
              rw [show MinTropical.trop t.coeff = ofRat q from rfl, hr]
            _ = ofRat (q + r) := (ofRat_add q r).symm
            _ = ofRat (l - 1) := by congr 1; ring
        have hUX' : X'.UsesFrom S :=
          AlgCombination.usesFrom_append hUX (AlgCombination.usesFrom_mulTerm hUC)
        have hdX' : d ∈ X'.rhs.support := by
          rw [AlgCombination.rhs_append, MvPolynomial.mem_support_iff, trop_coeff_add]
          intro h0
          have hle : (0 : TropVal) ≤ X.rhs.coeff d := by
            rw [← h0]; exact min_le_left _ _
          exact MvPolynomial.mem_support_iff.1 hdX
            (le_antisymm (show _ ≤ (0 : TropVal) from MinTropical.le_zero _) hle)
        have hm₀_fixed : X'.rhs.coeff m₀ < X'.lhs.coeff m₀ := by
          rw [AlgCombination.rhs_append, AlgCombination.lhs_append, trop_coeff_add,
            trop_coeff_add]
          have hrhs_le : min (X.rhs.coeff m₀) (C'.rhs.coeff m₀) ≤ ofRat (l - 1) :=
            (min_le_right _ _).trans (le_of_eq hC'rhs_m₀)
          have hlt1 : ofRat (l - 1) < X.lhs.coeff m₀ := by rw [hl, ofRat_lt_ofRat]; linarith
          have hlt2 : ofRat (l - 1) < C'.lhs.coeff m₀ := by
            by_cases hm₀CL : m₀ ∈ C'.lhs.support
            · rw [← hC'rhs_m₀]; exact hSC' m₀ hm₀CL
            · rw [MvPolynomial.notMem_support_iff.1 hm₀CL]
              exact lt_of_le_of_ne (MinTropical.le_zero _) (ofRat_ne_zero _)
          exact lt_of_le_of_lt hrhs_le (lt_min hlt1 hlt2)
        have hsub : viol X' ⊆ (viol X).erase m₀ := by
          intro m hm
          rw [Finset.mem_erase]
          refine ⟨fun heq => by subst heq; exact (Finset.mem_filter.1 hm).2 hm₀_fixed, ?_⟩
          rw [Finset.mem_filter]
          have hm_lhs : m ∈ X'.lhs.support := (Finset.mem_filter.1 hm).1
          have hm_not : ¬ X'.rhs.coeff m < X'.lhs.coeff m := (Finset.mem_filter.1 hm).2
          rw [AlgCombination.lhs_append, MvPolynomial.mem_support_iff, trop_coeff_add] at hm_lhs
          have hm_old : m ∈ X.lhs.support := by
            rw [MvPolynomial.mem_support_iff]
            intro h0
            apply hm_not
            rw [AlgCombination.rhs_append, AlgCombination.lhs_append, trop_coeff_add,
              trop_coeff_add, h0, zero_add]
            have hmCL : C'.lhs.coeff m ≠ 0 := by
              intro h0C; apply hm_lhs; rw [h0, h0C, add_zero]
            exact (min_le_right _ _).trans_lt (hSC' m (MvPolynomial.mem_support_iff.2 hmCL))
          refine ⟨hm_old, fun hgood => hm_not ?_⟩
          rw [AlgCombination.rhs_append, AlgCombination.lhs_append, trop_coeff_add, trop_coeff_add]
          by_cases hmCL : m ∈ C'.lhs.support
          · exact lt_min ((min_le_left _ _).trans_lt hgood)
              ((min_le_right _ _).trans_lt (hSC' m hmCL))
          · rw [MvPolynomial.notMem_support_iff.1 hmCL, add_zero]
            exact (min_le_left _ _).trans_lt hgood
        have hlt_card : (viol X').card < k := by
          rw [← hk]
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hm₀)
        refine ih (viol X').card hlt_card X' hUX' hdX' rfl fun m hm hnot => ?_
        have hm_old := (Finset.mem_erase.1 (hsub (Finset.mem_filter.2 ⟨hm, hnot⟩))).2
        exact hviolX m (Finset.mem_filter.1 hm_old).1 (Finset.mem_filter.1 hm_old).2
  exact hgen (viol B).card B hU hd rfl hviol

private noncomputable def evalVar1 {V : Type*} (v₀ : V) :
    TropPoly V →+* TropPoly {u : V // u ≠ v₀} :=
  by classical
     exact MvPolynomial.eval₂Hom MvPolynomial.C
       fun v => if h : v = v₀ then 0 else MvPolynomial.X ⟨v, h⟩

private noncomputable def liftPoly1 {V : Type*} (v₀ : V) :
    TropPoly {u : V // u ≠ v₀} →+* TropPoly V :=
  (MvPolynomial.rename Subtype.val).toRingHom

private theorem evalTrop_evalVar1 {V : Type*} (v₀ : V)
    (y : {u : V // u ≠ v₀} → TropVal) (p : TropPoly V) :
    evalTrop y (evalVar1 v₀ p) =
      evalTrop (fun v => by classical exact if h : v = v₀ then 0 else y ⟨v, h⟩) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => change MvPolynomial.eval y (evalVar1 v₀ (C a)) = _; simp [evalVar1, evalTrop_def]
  | add p q hp hq => simp only [evalTrop_def, map_add] at hp hq ⊢; simp [hp, hq]
  | mul_X p v hp =>
    simp only [evalTrop_def, map_mul, MvPolynomial.eval_X] at hp ⊢
    rw [hp]; congr 1
    by_cases h : v = v₀
    · subst h; simp [evalVar1]
    · simp [evalVar1, h]

private theorem evalVar1_liftPoly1 {V : Type*} (v₀ : V)
    (q : TropPoly {u : V // u ≠ v₀}) : evalVar1 v₀ (liftPoly1 v₀ q) = q := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftPoly1, evalVar1]
  | add p₁ p₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | mul_X p u hp =>
    simp only [map_mul, liftPoly1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X] at hp ⊢
    rw [hp]; congr 1; simp [evalVar1, u.2]

private theorem mapDomain_val_apply {V : Type*} (v₀ : V) (m : {u : V // u ≠ v₀} →₀ ℕ)
    (v : V) :
    (m.mapDomain Subtype.val) v = by classical exact if h : v = v₀ then 0 else m ⟨v, h⟩ := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with hv
  · subst hv
    apply Finset.sum_eq_zero
    intro u _
    have hne : u.1 ≠ v := u.2
    simp [hne]
  · trans (∑ u ∈ m.support, if u = ⟨v, hv⟩ then m u else 0)
    · refine Finset.sum_congr rfl fun u _ => ?_
      have heq : (u.1 = v) ↔ (u = ⟨v, hv⟩) :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases h1 : u.1 = v
      · simp [heq.1 h1]
      · have h2 : u ≠ ⟨v, hv⟩ := fun h => h1 (heq.2 h)
        simp [h1, h2]
    · rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · exact (Finsupp.notMem_support_iff.1 hm).symm

private theorem coeff_mul_X_eq {W : Type*} (f : TropPoly W) (w : W) (m : W →₀ ℕ) :
    (f * MvPolynomial.X w).coeff m =
      if m w = 0 then 0 else f.coeff (m - Finsupp.single w 1) := by
  classical
  have h1 : f * MvPolynomial.X w =
      ∑ d ∈ f.support, monomial (d + Finsupp.single w 1) (f.coeff d) := by
    conv_lhs => rw [MvPolynomial.as_sum f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← pow_one (MvPolynomial.X w), ← MvPolynomial.monomial_add_single]
  rw [h1, MvPolynomial.coeff_sum]
  split_ifs with hm
  · apply Finset.sum_eq_zero
    intro d _
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hdw := congrArg (fun g : W →₀ ℕ => g w) heq
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hdw
      omega
    · rfl
  · have hm' : m - Finsupp.single w 1 + Finsupp.single w 1 = m := by
      ext u
      by_cases hu : u = w
      · subst hu; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [hu]
    trans (∑ d ∈ f.support, if d = m - Finsupp.single w 1 then f.coeff d else 0)
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.coeff_monomial]
      have heq : (d + Finsupp.single w 1 = m) ↔ (d = m - Finsupp.single w 1) := by
        constructor
        · intro h; rw [← h]; simp
        · intro h; rw [h, hm']
      by_cases h1 : d + Finsupp.single w 1 = m
      · simp [heq.1 h1, hm']
      · simp [h1, mt heq.2 h1]
    · rw [Finset.sum_ite_eq']
      split_ifs with hs
      · rfl
      · exact (MvPolynomial.notMem_support_iff.1 hs).symm

private theorem coeff_evalVar1 {V : Type*} (v₀ : V) (p : TropPoly V)
    (m : {u : V // u ≠ v₀} →₀ ℕ) :
    (evalVar1 v₀ p).coeff m = p.coeff (m.mapDomain Subtype.val) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    simp only [evalVar1, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.coeff_C]
    have h0 : m.mapDomain Subtype.val = 0 ↔ m = 0 := by
      constructor
      · intro h
        ext u
        have hu := congrFun (congrArg DFunLike.coe h) u.1
        rw [mapDomain_val_apply, dite_eq_right_of_eq_false (eq_false u.2)] at hu
        exact hu
      · intro h; subst h; simp
    by_cases h1 : m = 0
    · subst h1; simp
    · simp only [eq_comm (a := (0 : {u : V // u ≠ v₀} →₀ ℕ)), eq_comm (a := (0 : V →₀ ℕ))]
      simp [h1, mt h0.1 h1]
  | add p q hp hq => simp only [map_add, trop_coeff_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul]
    by_cases hv : v = v₀
    · subst hv
      have hX0 : evalVar1 v (MvPolynomial.X v) = 0 := by simp [evalVar1]
      rw [hX0, mul_zero, AddMonoidAlgebra.coeff_zero, coeff_mul_X_eq]
      have hm0 : (m.mapDomain Subtype.val) v = 0 := by
        rw [mapDomain_val_apply, dite_eq_left_of_eq_true (eq_true rfl)]
      simp [hm0]
    · have hXv : evalVar1 v₀ (MvPolynomial.X v) = MvPolynomial.X ⟨v, hv⟩ := by
        simp [evalVar1, hv]
      rw [hXv, coeff_mul_X_eq, coeff_mul_X_eq]
      have hmv : (m.mapDomain Subtype.val) v = m ⟨v, hv⟩ := by
        rw [mapDomain_val_apply, dite_eq_right_of_eq_false (eq_false hv)]
      rw [hmv]
      split_ifs with hm
      · rfl
      · have hsub : m.mapDomain Subtype.val - Finsupp.single v 1 =
            (m - Finsupp.single (⟨v, hv⟩ : {u : V // u ≠ v₀}) 1).mapDomain Subtype.val := by
          ext x
          rw [Finsupp.coe_tsub, Pi.sub_apply, mapDomain_val_apply, mapDomain_val_apply]
          by_cases hx : x = v₀
          · subst hx; simp [hv]
          · rw [dite_eq_right_of_eq_false (eq_false hx),
              dite_eq_right_of_eq_false (eq_false hx)]
            by_cases hxv : x = v
            · subst hxv
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
            · have hne : (⟨x, hx⟩ : {u : V // u ≠ v₀}) ≠ ⟨v, hv⟩ :=
                fun h => hxv (congrArg Subtype.val h)
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hxv,
                Finsupp.single_eq_of_ne hne, Nat.sub_zero]
        rw [hsub]
        exact hp _

private noncomputable def liftComb1 {V : Type*} (v₀ : V)
    (S : Finset (TropIneq V)) (C : AlgCombination {u : V // u ≠ v₀})
    (hU : C.UsesFrom (mpnsSystem {J | ∃ I ∈ S, J = (evalVar1 v₀ I.1, evalVar1 v₀ I.2)})) :
    Σ' C' : AlgCombination V,
      C'.UsesFrom (mpnsSystem {I | I ∈ S}) ∧
      evalVar1 v₀ C'.lhs = C.lhs ∧
      evalVar1 v₀ C'.rhs = C.rhs := by
  classical
  let liftIneq : TropIneq {u : V // u ≠ v₀} → TropIneq V := fun J =>
    if h1 : ∃ I ∈ S, J = (evalVar1 v₀ I.1, evalVar1 v₀ I.2) then h1.choose
    else if h2 : J = (1, 1) then (1, 1)
    else if h3 : ∃ I ∈ S, J = (evalVar1 v₀ I.2, 0) then (h3.choose.2, 0)
    else (1, 1)
  have hlift_spec : ∀ J, J ∈ mpnsSystem {J | ∃ I ∈ S, J = (evalVar1 v₀ I.1, evalVar1 v₀ I.2)} →
      liftIneq J ∈ mpnsSystem {I | I ∈ S} ∧
        (evalVar1 v₀ (liftIneq J).1, evalVar1 v₀ (liftIneq J).2) = J := by
    intro J hJ
    by_cases h1 : ∃ I ∈ S, J = (evalVar1 v₀ I.1, evalVar1 v₀ I.2)
    · have hc := h1.choose_spec
      simp only [liftIneq, dite_eq_left_of_eq_true (eq_true h1)]
      exact ⟨subset_mpnsSystem _ hc.1, hc.2.symm⟩
    · by_cases h2 : J = (1, 1)
      · simp only [liftIneq, dite_eq_right_of_eq_false (eq_false h1),
          dite_eq_left_of_eq_true (eq_true h2)]
        exact ⟨Or.inl (Or.inr rfl), by simp [h2]⟩
      · rcases hJ with ((h | h) | ⟨K, hK, rfl⟩)
        · exact absurd h h1
        · exact absurd h h2
        · obtain ⟨I, hI, rfl⟩ := hK
          have h3 : ∃ I' ∈ S, (evalVar1 v₀ I.2, (0 : TropPoly {u : V // u ≠ v₀})) =
              (evalVar1 v₀ I'.2, 0) := ⟨I, hI, rfl⟩
          have hc := h3.choose_spec
          simp only [liftIneq, dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
          refine ⟨Or.inr ⟨h3.choose, hc.1, rfl⟩, ?_⟩
          have heq1 : evalVar1 v₀ h3.choose.2 = evalVar1 v₀ I.2 := congrArg Prod.fst hc.2.symm
          exact Prod.ext heq1 (map_zero _)
  let liftStep : AlgStep {u : V // u ≠ v₀} → AlgStep V := fun s =>
    ⟨⟨s.term.coeff, s.term.monom.mapDomain Subtype.val⟩, liftIneq s.ineq⟩
  let C' : AlgCombination V := ⟨C.steps.map liftStep, by simp [C.nonempty]⟩
  have hterm_eq : ∀ t : TropTerm {u : V // u ≠ v₀},
      (⟨t.coeff, t.monom.mapDomain Subtype.val⟩ : TropTerm V).toPoly =
        liftPoly1 v₀ t.toPoly := by
    intro t
    simp only [TropTerm.toPoly_def, liftPoly1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_monomial]
  refine ⟨C', ?_, ?_, ?_⟩
  · intro s hs
    rw [List.mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    exact (hlift_spec s₀.ineq (hU s₀ hs₀)).1
  · rw [AlgCombination.lhs_def, AlgCombination.lhs_def, List.map_map]
    change evalVar1 v₀ (List.map (fun s => (liftStep s).term.toPoly * (liftStep s).ineq.1)
      C.steps).sum = _
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hl : evalVar1 v₀ (liftStep s).ineq.1 = s.ineq.1 :=
      congrArg Prod.fst (hlift_spec s.ineq (hU s hs)).2
    rw [Function.comp_apply, map_mul, hterm_eq s.term, evalVar1_liftPoly1, hl]
  · rw [AlgCombination.rhs_def, AlgCombination.rhs_def, List.map_map]
    change evalVar1 v₀ (List.map (fun s => (liftStep s).term.toPoly * (liftStep s).ineq.2)
      C.steps).sum = _
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hr : evalVar1 v₀ (liftStep s).ineq.2 = s.ineq.2 :=
      congrArg Prod.snd (hlift_spec s.ineq (hU s hs)).2
    rw [Function.comp_apply, map_mul, hterm_eq s.term, evalVar1_liftPoly1, hr]

private theorem mpns_complete_trop_card :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V],
      Fintype.card V = n →
      ∀ S : Finset (TropIneq V),
        (∀ x : V → TropVal, ∃ I ∈ S, ¬ IsRoot x I) →
        ∃ comb : AlgCombination V, IsMPNSRefutation {I | I ∈ S} comb := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard S hno
    classical
    by_cases hn0 : n = 0
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 (hcard.trans hn0)
      have hno_fin : ∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I :=
        fun x => hno (fun v => ofRat (x v))
      obtain ⟨comb, hU, hS, hR⟩ := mpns_complete_finite_direct S hno_fin
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hR
      have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      exact ⟨comb, fun s hs => subset_mpnsSystem _ (hU s hs), hS, hm⟩
    · have hno_fin : ∀ x : V → ℚ, ∃ I ∈ S, ¬ IsFiniteRoot x I :=
        fun x => hno (fun v => ofRat (x v))
      obtain ⟨C₀, hU₀, hS₀, hR₀⟩ := mpns_complete_finite_direct S hno_fin
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.2 hR₀
      let mpS : Set (TropIneq V) := mpnsSystem {I | I ∈ S}
      have hm₀_elim : m₀ ∈ Elim mpS :=
        ⟨C₀, fun s hs => subset_mpnsSystem _ (hU₀ s hs), hS₀, hm₀⟩
      have hdeg_elim : ∀ d : ℕ, ∀ m : V →₀ ℕ,
          (m.sum fun _ k => k) = d → m ∈ Elim mpS → (0 : V →₀ ℕ) ∈ Elim mpS := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih_deg =>
          intro m hd hm_elim
          by_cases hm_zero : m = 0
          · rwa [hm_zero] at hm_elim
          · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.2 hm_zero
            let W := {u : V // u ≠ v₀}
            have hWcard : Fintype.card W < n := by
              have hsub := Fintype.card_subtype_compl (fun u : V => u = v₀)
              change Fintype.card W = Fintype.card V - Fintype.card {u : V // u = v₀} at hsub
              have h1 : Fintype.card {u : V // u = v₀} = 1 := Fintype.card_unique
              rw [h1, hcard] at hsub
              have hpos : 0 < n := Nat.pos_of_ne_zero hn0
              omega
            let SW : Finset (TropIneq W) :=
              S.image fun I => (evalVar1 v₀ I.1, evalVar1 v₀ I.2)
            have hSW_no : ∀ y : W → TropVal, ∃ J ∈ SW, ¬ IsRoot y J := by
              intro y
              let x : V → TropVal := fun v => if h : v = v₀ then 0 else y ⟨v, h⟩
              obtain ⟨I, hI, hnot⟩ := hno x
              refine ⟨(evalVar1 v₀ I.1, evalVar1 v₀ I.2), Finset.mem_image_of_mem _ hI, ?_⟩
              intro hy
              apply hnot
              change evalTrop x I.1 ≤ evalTrop x I.2
              rw [← evalTrop_evalVar1 v₀ y I.1, ← evalTrop_evalVar1 v₀ y I.2]
              exact hy
            obtain ⟨CW, hUW, hSW_strict, hCW_0⟩ := ih (Fintype.card W) hWcard rfl SW hSW_no
            have hUW' : CW.UsesFrom (mpnsSystem {J | ∃ I ∈ S,
                J = (evalVar1 v₀ I.1, evalVar1 v₀ I.2)}) := by
              intro s hs
              simpa [SW, eq_comm] using hUW s hs
            obtain ⟨Clift, hUlift, hllift, hrlift⟩ := liftComb1 v₀ S CW hUW'
            have hClift_0 : (0 : V →₀ ℕ) ∈ Clift.rhs.support := by
              rw [MvPolynomial.mem_support_iff]
              have heq := coeff_evalVar1 v₀ Clift.rhs 0
              rw [Finsupp.mapDomain_zero, hrlift] at heq
              rw [← heq]
              exact MvPolynomial.mem_support_iff.1 hCW_0
            have hClift_good : ∀ k ∈ Clift.lhs.support, k v₀ = 0 →
                Clift.rhs.coeff k < Clift.lhs.coeff k := by
              intro k hk hkv0
              let kw : W →₀ ℕ := k.comapDomain Subtype.val Subtype.val_injective.injOn
              have hk_map : kw.mapDomain Subtype.val = k := by
                ext u
                rw [mapDomain_val_apply]
                by_cases hu : u = v₀
                · subst hu; rw [dite_eq_left_of_eq_true (eq_true rfl), hkv0]
                · rw [dite_eq_right_of_eq_false (eq_false hu)]
                  simp [kw, Finsupp.comapDomain_apply]
              have heqL := coeff_evalVar1 v₀ Clift.lhs kw
              have heqR := coeff_evalVar1 v₀ Clift.rhs kw
              rw [hk_map, hllift] at heqL
              rw [hk_map, hrlift] at heqR
              rw [← heqL, ← heqR]
              have hkw_supp : kw ∈ CW.lhs.support := by
                rw [MvPolynomial.mem_support_iff, heqL]
                exact MvPolynomial.mem_support_iff.1 hk
              exact hSW_strict kw hkw_supp
            let m' : V →₀ ℕ := m - Finsupp.single v₀ 1
            let t : TropTerm V := TropTerm.ofRatMonom 0 m'
            let B := Clift.mulTerm t
            have hBU : B.UsesFrom mpS := AlgCombination.usesFrom_mulTerm hUlift
            have htc : MinTropical.trop t.coeff = 1 := by
              rw [show t.coeff = ((0 : ℚ) : WithTop ℚ) from rfl]; exact ofRat_zero
            have htmon : t.monom = m' := rfl
            have hm'_supp : m' ∈ B.rhs.support := by
              rw [MvPolynomial.mem_support_iff, AlgCombination.rhs_mulTerm]
              have hadd : t.monom + 0 = m' := add_zero m'
              rw [← hadd, TropTerm.coeff_toPoly_mul, htc, one_mul]
              exact MvPolynomial.mem_support_iff.1 hClift_0
            have hm'_elim : m' ∈ Elim mpS := by
              refine elim_of_violators_in_elim B hBU hm'_supp ?_
              intro q hq hnot
              rw [AlgCombination.lhs_mulTerm, MvPolynomial.mem_support_iff,
                TropTerm.coeff_toPoly_mul', htmon] at hq
              have hm'_le : m' ≤ q := by
                by_contra hnot_le
                simp [hnot_le] at hq
              let k : V →₀ ℕ := q - m'
              have hqk : q = t.monom + k := (add_tsub_cancel_of_le hm'_le).symm
              have hk_supp : k ∈ Clift.lhs.support := by
                rw [MvPolynomial.mem_support_iff]
                intro hk0
                apply hq
                simp [hm'_le, k, hk0]
              have hk_not : ¬ Clift.rhs.coeff k < Clift.lhs.coeff k := by
                intro hlt
                apply hnot
                rw [AlgCombination.rhs_mulTerm, AlgCombination.lhs_mulTerm, hqk,
                  TropTerm.coeff_toPoly_mul, TropTerm.coeff_toPoly_mul, htc, one_mul, one_mul]
                exact hlt
              have hkv0 : k v₀ ≠ 0 := fun h0 => hk_not (hClift_good k hk_supp h0)
              have hmv0 : 1 ≤ m v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv₀)
              have hm_le_q : m ≤ q := by
                intro u
                rw [hqk, htmon, Finsupp.coe_add, Pi.add_apply]
                by_cases hu : u = v₀
                · subst hu
                  simp only [m', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
                  omega
                · simp only [m', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hu]
                  omega
              exact elim_of_le hm_elim hm_le_q
            have hdeg_lt : (m'.sum fun _ k => k) < d := by
              have hmv0 : 1 ≤ m v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv₀)
              have hm_eq : m = m' + Finsupp.single v₀ 1 := by
                ext u
                by_cases hu : u = v₀
                · subst hu; simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
                    Pi.sub_apply, Finsupp.single_eq_same]; omega
                · simp [m', hu]
              have hm_sum : (m.sum fun _ k => k) = (m'.sum fun _ k => k) +
                  ((Finsupp.single v₀ 1 : V →₀ ℕ).sum fun _ k => k) := by
                conv_lhs => rw [hm_eq]
                exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
              have hs_sum : ((Finsupp.single v₀ 1 : V →₀ ℕ).sum fun _ k => k) = 1 := by simp
              rw [hm_sum, hs_sum] at hd
              omega
            exact ih_deg (m'.sum fun _ k => k) hdeg_lt m' rfl hm'_elim
      exact hdeg_elim _ m₀ rfl hm₀_elim

/-- **Completeness over `ℚ_∞`**: if a finite system `S` of min-plus inequalities has no roots
over `ℚ_∞`, then `S` has an MP-NS refutation (`IsMPNSRefutation`). -/
theorem mpns_complete_trop {V : Type*} [Finite V]
    (S : Finset (TropIneq V)) (hno : ∀ x : V → TropVal, ∃ I ∈ S, ¬ IsRoot x I) :
    ∃ comb : AlgCombination V, IsMPNSRefutation {I | I ∈ S} comb := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact mpns_complete_trop_card (Fintype.card V) rfl S hno

/-- **Theorem 6 over `ℚ_∞`**: a finite system `S` of min-plus inequalities has no roots over `ℚ_∞`
iff there is an MP-NS refutation of `S` (`IsMPNSRefutation`). -/
theorem theorem6_trop {V : Type*} [Finite V] (S : Finset (TropIneq V)) :
    (¬ ∃ x : V → TropVal, ∀ I ∈ S, IsRoot x I) ↔
      ∃ comb : AlgCombination V, IsMPNSRefutation {I | I ∈ S} comb := by
  constructor
  · intro hno
    apply mpns_complete_trop S
    intro x; by_contra h; push Not at h; exact hno ⟨x, h⟩
  · rintro ⟨comb, href⟩ ⟨x, hx⟩
    exact not_isRoot_of_isMPNSRefutation href x hx

private theorem filter_mpnsSystem_to_direct {V : Type*} (S : Set (TropIneq V))
    {comb : AlgCombination V} (href : IsMPNSRefutation S comb) :
    ∃ comb' : AlgCombination V, comb'.UsesFrom S ∧
      strictSucc comb'.lhs comb'.rhs ∧ (0 : V →₀ ℕ) ∈ comb'.rhs.support := by
  classical
  let directSteps : List (AlgStep V) :=
    comb.steps.filter fun s : AlgStep V => decide (s.ineq ∈ S)
  let otherSteps : List (AlgStep V) :=
    comb.steps.filter fun s : AlgStep V => !decide (s.ineq ∈ S)
  have hpart_proj : ∀ (proj : TropIneq V → TropPoly V) (l : List (AlgStep V)) (m : V →₀ ℕ),
      (l.map fun s => s.term.toPoly * proj s.ineq).sum.coeff m = min
        (((l.filter fun s => decide (s.ineq ∈ S)).map
          fun s => s.term.toPoly * proj s.ineq).sum.coeff m)
        (((l.filter fun s => !decide (s.ineq ∈ S)).map
          fun s => s.term.toPoly * proj s.ineq).sum.coeff m) := by
    intro proj l m
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.ineq ∈ S
      · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true, List.map_cons, List.sum_cons, trop_coeff_add, ih]
        exact (min_assoc _ _ _).symm
      · simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, List.map_cons, List.sum_cons, trop_coeff_add, ih]
        exact min_left_comm _ _ _
  have hpart_lhs : ∀ m : V →₀ ℕ, comb.lhs.coeff m = min
      ((directSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m)
      ((otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m) :=
    hpart_proj Prod.fst comb.steps
  have hpart_rhs : ∀ m : V →₀ ℕ, comb.rhs.coeff m = min
      ((directSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m)
      ((otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m) :=
    hpart_proj Prod.snd comb.steps
  have hother_le : ∀ m : V →₀ ℕ,
      (otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m ≤
        (otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m := by
    intro m
    suffices h : ∀ l : List (AlgStep V), (∀ s ∈ l, s.ineq ∈ mpnsSystem S ∧ s.ineq ∉ S) →
        (l.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m ≤
          (l.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m by
      exact h otherSteps fun s hs => by
        rw [List.mem_filter] at hs
        exact ⟨href.1 s hs.1, by simpa using hs.2⟩
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, trop_coeff_add,
        trop_coeff_add]
      have ha := hl a List.mem_cons_self
      have ht := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
      have ha_le : (a.term.toPoly * a.ineq.1).coeff m ≤ (a.term.toPoly * a.ineq.2).coeff m := by
        rcases ha.1 with ((h | h) | ⟨J, _, h⟩)
        · exact absurd h ha.2
        · rw [h]
        · rw [h]; simp [MinTropical.le_zero]
      exact min_le_min ha_le ht
  have hrhs_direct : ∀ m : V →₀ ℕ,
      (directSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m =
        comb.rhs.coeff m := by
    intro m
    have hm_le := hother_le m
    have hL : comb.lhs.coeff m ≤
        (otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m := by
      rw [hpart_lhs m]; exact min_le_right _ _
    by_cases hmR : comb.rhs.coeff m = 0
    · rw [hmR]
      apply le_antisymm (show _ ≤ (0 : TropVal) from MinTropical.le_zero _)
      rw [← hmR, hpart_rhs m]
      exact min_le_left _ _
    · have hstrict_m : comb.rhs.coeff m < comb.lhs.coeff m := by
        by_cases hmL : comb.lhs.coeff m = 0
        · rw [hmL]; exact lt_of_le_of_ne (MinTropical.le_zero _) hmR
        · exact href.2.1 m (MvPolynomial.mem_support_iff.2 hmL)
      have hlt_other : comb.rhs.coeff m <
          (otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m :=
        hstrict_m.trans_le (hL.trans hm_le)
      have hpart := hpart_rhs m
      rw [min_eq_left] at hpart
      · exact hpart.symm
      · by_contra hgt
        rw [not_le] at hgt
        have hmin : min
            ((directSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m)
            ((otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m) =
            (otherSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff m :=
          min_eq_right hgt.le
        rw [← hpart] at hmin
        exact hlt_other.ne hmin
  have hne : directSteps ≠ [] := by
    intro hnil
    have h0 := hrhs_direct 0
    rw [hnil] at h0
    simp only [List.map_nil, List.sum_nil, AddMonoidAlgebra.coeff_zero] at h0
    exact MvPolynomial.mem_support_iff.1 href.2.2 h0.symm
  let comb' : AlgCombination V := ⟨directSteps, hne⟩
  refine ⟨comb', ?_, ?_, ?_⟩
  · intro s hs
    rw [List.mem_filter] at hs
    exact of_decide_eq_true hs.2
  · rw [strictSucc_iff]
    intro m hm
    have heqR : comb'.rhs.coeff m = comb.rhs.coeff m := hrhs_direct m
    have hleL : comb.lhs.coeff m ≤ comb'.lhs.coeff m := by
      rw [hpart_lhs m]; exact min_le_left _ _
    have hmL : m ∈ comb.lhs.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      exact hm (le_antisymm (show _ ≤ (0 : TropVal) from MinTropical.le_zero _) (h0 ▸ hleL))
    rw [heqR]
    exact (href.2.1 m hmL).trans_le hleL
  · rw [MvPolynomial.mem_support_iff]
    change (directSteps.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum.coeff 0 ≠ 0
    rw [hrhs_direct 0]
    exact MvPolynomial.mem_support_iff.1 href.2.2

/-- **Theorem 5** (Min-Plus Nullstellensatz over `ℚ_∞`, symmetric equations): a symmetric
finite system `F` of min-plus polynomial equations has no roots over `ℚ_∞` iff there exists an
algebraic combination `(f, g)` of `F` with `f ≻ g` and `0 ∈ g.support` (`g.coeff 0 < f.coeff 0`). -/
theorem theorem5_nullstellensatz {V : Type*} [Finite V]
    (F : Finset (TropIneq V)) (hsym : ∀ I ∈ F, (I.2, I.1) ∈ F) :
    (¬ ∃ x : V → TropVal, ∀ I ∈ F, IsEqRoot x I) ↔
      ∃ comb : AlgCombination V, comb.UsesFrom {I | I ∈ F} ∧
        strictSucc comb.lhs comb.rhs ∧ (0 : V →₀ ℕ) ∈ comb.rhs.support := by
  have heq_root : ∀ x : V → TropVal, (∀ I ∈ F, IsEqRoot x I) ↔ (∀ I ∈ F, IsRoot x I) := by
    intro x
    constructor
    · intro h I hI; exact (h I hI).le
    · intro h I hI; exact le_antisymm (h I hI) (h (I.2, I.1) (hsym I hI))
  simp_rw [heq_root, theorem6_trop F]
  constructor
  · rintro ⟨comb, href⟩
    exact filter_mpnsSystem_to_direct {I | I ∈ F} href
  · rintro ⟨comb, hU, hS, h0⟩
    exact ⟨comb, fun s hs => subset_mpnsSystem _ (hU s hs), hS, h0⟩

end TropCompleteness

end Papers.lipics_stacs_2025_8
