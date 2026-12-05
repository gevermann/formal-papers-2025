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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tropical Polynomials, Orders, and Min-Plus Nullstellensatz Definitions

This module defines the basic tropical ("min-plus") arithmetic and proof-system primitives from
Section 3 and Section 4.1 of *Tropical Proof Systems: Between R(CP) and Resolution*
(`lipics-stacs-2025-8`, DOI `10.4230/LIPIcs.STACS.2025.8`):

* `TropVal` (`MinTropical (WithTop ℚ)`): the min-plus semifield `ℚ ∪ {+∞}` where addition is
  `min` (neutral element `0 = trop ⊤ = +∞`) and multiplication is `+` (neutral element
  `1 = trop 0 = 0`).
* `TropPoly V` (`MvPolynomial V TropVal`): multivariate tropical polynomials over `V` (Def. 2).
* `TropTerm V`: tropical terms `c ⊙ x^I` (Def. 1), represented as a coefficient in `WithTop ℚ` and
  a monomial exponent vector `V →₀ ℕ`.
* `TropIneq V`: min-plus polynomial inequalities `f ≤ g`, with evaluation over `ℚ` and `ℚ_∞`.
* `preceq` (`⪯` / `⪰`) and `strictSucc` (`≻`): component-wise coefficient orders, together with
  Lemma 3 (`strictSucc_add`, `strictSucc_mul_term`) and soundness.
* `AlgCombination` (Def. 4), `IsMPNSRefutation` (Def. 7), Note 8 (`0 ≤ c`), and Proposition 9
  (polynomial-time derivation reconstruction with degree, term-count, and coefficient-size bounds).
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial

/-- The min-plus tropical semifield `ℚ_∞ = ℚ ∪ {+∞}`.
In `MinTropical (WithTop ℚ)`, `(0 : TropVal) = trop ⊤` represents `+∞`,
`(1 : TropVal) = trop 0` represents `0`, `+` is `min`, and `*` is `+`. -/
abbrev TropVal : Type := MinTropical (WithTop ℚ)

/-- Lift a rational number into the tropical semifield `ℚ_∞`. -/
@[expose] def ofRat (q : ℚ) : TropVal := MinTropical.trop (q : WithTop ℚ)

@[simp] theorem ofRat_zero : ofRat 0 = 1 := rfl

@[simp] theorem ofRat_ne_zero (q : ℚ) : ofRat q ≠ 0 :=
  MinTropical.trop_coe_ne_zero q

@[simp] theorem untrop_ofRat (q : ℚ) : (ofRat q).untrop = (q : WithTop ℚ) := rfl

@[simp] theorem ofRat_add (p q : ℚ) : ofRat (p + q) = ofRat p * ofRat q := by
  simp [ofRat, ← MinTropical.trop_add]

@[simp] theorem ofRat_min (p q : ℚ) : ofRat (min p q) = ofRat p + ofRat q := by
  simp [ofRat]

@[simp] theorem ofRat_le_ofRat {p q : ℚ} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  rw [ofRat, ofRat, ← MinTropical.untrop_le_iff]
  exact WithTop.coe_le_coe

@[simp] theorem ofRat_lt_ofRat {p q : ℚ} : ofRat p < ofRat q ↔ p < q := by
  rw [ofRat, ofRat, ← MinTropical.untrop_lt_iff]
  exact WithTop.coe_lt_coe

@[simp] theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q := by
  simp [ofRat]

/-- Every nonzero element of `TropVal` is `ofRat q` for a unique `q : ℚ`. -/
theorem eq_ofRat_of_ne_zero {a : TropVal} (ha : a ≠ 0) : ∃ q : ℚ, a = ofRat q := by
  have hunt : a.untrop ≠ ⊤ := by
    intro h
    apply ha
    exact MinTropical.untrop_injective h
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hunt
  exact ⟨q, MinTropical.untrop_injective hq.symm⟩

/-- In `MinTropical (WithTop ℚ)`, multiplication by a finite element is strictly monotone. -/
theorem mul_lt_mul_of_ofRat {a b : TropVal} (hab : a < b) (q : ℚ) :
    ofRat q * a < ofRat q * b := by
  rw [← MinTropical.untrop_lt_iff] at hab ⊢
  simp only [MinTropical.untrop_mul, untrop_ofRat]
  exact WithTop.add_lt_add_left WithTop.coe_ne_top hab

/-- Tropical `sum` (`min`) over a finset is at most any member term. -/
theorem trop_sum_le_mem {ι : Type*} (s : Finset ι) (f : ι → TropVal) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp at hi
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

/-- Any finite tropical sum over a nonempty finset attains its value at some member. -/
theorem exists_mem_trop_sum_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → TropVal) :
    ∃ i ∈ s, ∑ j ∈ s, f j = f i := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    by_cases ht : t.Nonempty
    · obtain ⟨i₁, hi₁, heq⟩ := ih ht
      rw [heq]
      rcases le_total (f a) (f i₁) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a t, min_eq_left hle⟩
      · exact ⟨i₁, Finset.mem_insert_of_mem hi₁, min_eq_right hle⟩
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 ht
      subst ht0
      simp only [Finset.sum_empty, add_zero]
      exact ⟨a, Finset.mem_insert_self a ∅, rfl⟩

/-- Multivariate tropical polynomials over variables `V` (Definition 2).
Tropical addition `f + g` is pointwise `min`, tropical multiplication `f * g` is pointwise `+`,
`0` is the empty tropical polynomial `+∞`, and `1` is the constant polynomial `0`. -/
abbrev TropPoly (V : Type*) : Type _ := MvPolynomial V TropVal

theorem trop_coeff_add {V : Type*} (p q : TropPoly V) (m : V →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m

/-- A tropical term `c ⊙ x^m` (Definition 1). If `coeff = ⊤`, it represents `+∞`. -/
@[ext]
structure TropTerm (V : Type*) where
  /-- The coefficient in `ℚ_∞`. -/
  coeff : WithTop ℚ
  /-- The monomial exponent vector `I : V →₀ ℕ`. -/
  monom : V →₀ ℕ

namespace TropTerm

variable {V : Type*}

/-- A term is finite (`≠ ∞`) when its coefficient is not `⊤`. -/
@[expose] def IsFinite (t : TropTerm V) : Prop := t.coeff ≠ ⊤

/-- A term is canonical (Definition 1) if either it is constant (`monom = 0`) or finite. -/
@[expose] def IsCanonical (t : TropTerm V) : Prop := t.monom = 0 ∨ t.IsFinite

/-- The tropical degree of a term is the total degree of its monomial (Definition 1). -/
@[expose] noncomputable def degTr (t : TropTerm V) : ℕ := t.monom.sum fun _ k => k

/-- Multiply two tropical terms (`(c₁ ⊙ m₁) ⊙ (c₂ ⊙ m₂) = (c₁ + c₂) ⊙ (m₁ + m₂)`). -/
@[expose] noncomputable def mul (t₁ t₂ : TropTerm V) : TropTerm V :=
  ⟨t₁.coeff + t₂.coeff, t₁.monom + t₂.monom⟩

/-- The constant term `c` (`c ⊙ 1`). -/
@[expose] def const (c : WithTop ℚ) : TropTerm V := ⟨c, 0⟩

/-- The finite term `q ⊙ x^m`. -/
@[expose] def ofRatMonom (q : ℚ) (m : V →₀ ℕ) : TropTerm V := ⟨(q : WithTop ℚ), m⟩

/-- The variable term `x_v` (`0 ⊙ x_v`). -/
@[expose] noncomputable def var (v : V) : TropTerm V := ⟨0, Finsupp.single v 1⟩

/-- Convert a tropical term to a tropical polynomial. -/
@[expose] noncomputable def toPoly (t : TropTerm V) : TropPoly V :=
  monomial t.monom (MinTropical.trop t.coeff)

@[simp] theorem toPoly_top (m : V →₀ ℕ) : (⟨⊤, m⟩ : TropTerm V).toPoly = 0 := by
  simp [toPoly]

@[simp] theorem toPoly_const (c : WithTop ℚ) :
    (const c : TropTerm V).toPoly = C (MinTropical.trop c) := by
  rw [const, toPoly, MvPolynomial.C_apply]

theorem toPoly_const_zero : (const 0 : TropTerm V).toPoly = 1 := by
  simp [const, toPoly]

@[simp] theorem toPoly_var (v : V) : (var v : TropTerm V).toPoly = X v := by
  simp [var, toPoly, MvPolynomial.X]

@[simp] theorem toPoly_ofRatMonom (q : ℚ) (m : V →₀ ℕ) :
    (ofRatMonom q m).toPoly = monomial m (ofRat q) := rfl

@[simp] theorem toPoly_mul (t₁ t₂ : TropTerm V) :
    (t₁.mul t₂).toPoly = t₁.toPoly * t₂.toPoly := by
  simp only [mul, toPoly, MinTropical.trop_add, monomial_mul_monomial]

theorem isFinite_of_ofRatMonom (q : ℚ) (m : V →₀ ℕ) : (ofRatMonom q m).IsFinite :=
  WithTop.coe_ne_top

theorem isFinite_var (v : V) : (var v).IsFinite :=
  WithTop.coe_ne_top

theorem isFinite_const_coe (q : ℚ) : (const (q : WithTop ℚ) : TropTerm V).IsFinite :=
  WithTop.coe_ne_top

theorem isFinite_mul {t₁ t₂ : TropTerm V} (h₁ : t₁.IsFinite) (h₂ : t₂.IsFinite) :
    (t₁.mul t₂).IsFinite := by
  simp only [IsFinite, mul, ne_eq, WithTop.add_eq_top, not_or] at *
  exact ⟨h₁, h₂⟩

theorem toPoly_ne_zero_iff {t : TropTerm V} : t.toPoly ≠ 0 ↔ t.IsFinite := by
  rw [toPoly, IsFinite]
  rcases eq_or_ne t.coeff ⊤ with h | h
  · simp [h]
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hq]
    refine iff_of_true (fun hz => ?_) WithTop.coe_ne_top
    have hcoeff := congrArg (fun p => p.coeff t.monom) hz
    classical
    rw [MvPolynomial.coeff_monomial] at hcoeff
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact MinTropical.trop_coe_ne_zero q hcoeff

theorem coeff_toPoly_mul (t : TropTerm V) (f : TropPoly V) (m : V →₀ ℕ) :
    (t.toPoly * f).coeff (t.monom + m) = MinTropical.trop t.coeff * f.coeff m := by
  rw [toPoly, coeff_monomial_mul]

theorem coeff_toPoly_mul' (t : TropTerm V) (f : TropPoly V) (m : V →₀ ℕ) :
    (t.toPoly * f).coeff m =
      if t.monom ≤ m then MinTropical.trop t.coeff * f.coeff (m - t.monom) else 0 := by
  rw [toPoly, coeff_monomial_mul']

end TropTerm

/-- Tropical degree of a tropical polynomial (Definition 2). -/
@[expose] noncomputable def degTr {V : Type*} (f : TropPoly V) : ℕ := f.totalDegree

/-- Number of nonzero (i.e. non-`∞`) terms in a tropical polynomial (Definition 2). -/
@[expose] noncomputable def numTerms {V : Type*} (f : TropPoly V) : ℕ := f.support.card

/-- A min-plus polynomial inequality `f ≤ g`, represented as a pair `(f, g)`. -/
abbrev TropIneq (V : Type*) : Type _ := TropPoly V × TropPoly V

/-- Evaluation of a tropical polynomial at a point in `ℚ_∞^V`. -/
@[expose] noncomputable def evalTrop {V : Type*} (x : V → TropVal) (f : TropPoly V) : TropVal :=
  MvPolynomial.eval x f

/-- Evaluation of a tropical polynomial at a finite rational point in `ℚ^V`. -/
@[expose] noncomputable def evalFin {V : Type*} (x : V → ℚ) (f : TropPoly V) : TropVal :=
  evalTrop (fun v => ofRat (x v)) f

/-- A point `x : V → TropVal` is a root of the min-plus inequality `I = (f, g)` iff
`f(x) ≤ g(x)`. -/
@[expose] noncomputable def IsRoot {V : Type*} (x : V → TropVal) (I : TropIneq V) : Prop :=
  evalTrop x I.1 ≤ evalTrop x I.2

/-- A finite point `x : V → ℚ` is a root of the min-plus inequality `I = (f, g)`. -/
@[expose] noncomputable def IsFiniteRoot {V : Type*} (x : V → ℚ) (I : TropIneq V) : Prop :=
  IsRoot (fun v => ofRat (x v)) I

/-- A point `x : V → TropVal` is a root of the min-plus equation `(f, g)` iff `f(x) = g(x)`. -/
@[expose] noncomputable def IsEqRoot {V : Type*} (x : V → TropVal) (p : TropPoly V × TropPoly V) :
    Prop :=
  evalTrop x p.1 = evalTrop x p.2

@[simp] theorem evalTrop_zero {V : Type*} (x : V → TropVal) :
    evalTrop x (0 : TropPoly V) = 0 := by
  simp [evalTrop]

@[simp] theorem evalTrop_one {V : Type*} (x : V → TropVal) :
    evalTrop x (1 : TropPoly V) = 1 := by
  simp [evalTrop]

@[simp] theorem evalTrop_add {V : Type*} (x : V → TropVal) (f g : TropPoly V) :
    evalTrop x (f + g) = evalTrop x f + evalTrop x g := by
  simp [evalTrop]

@[simp] theorem evalTrop_mul {V : Type*} (x : V → TropVal) (f g : TropPoly V) :
    evalTrop x (f * g) = evalTrop x f * evalTrop x g := by
  simp [evalTrop]

@[simp] theorem evalTrop_C {V : Type*} (x : V → TropVal) (c : TropVal) :
    evalTrop x (C c) = c := by
  simp [evalTrop]

@[simp] theorem evalTrop_X {V : Type*} (x : V → TropVal) (v : V) :
    evalTrop x (X v) = x v := by
  simp [evalTrop]

theorem evalTrop_sum {V ι : Type*} (x : V → TropVal) (s : Finset ι) (f : ι → TropPoly V) :
    evalTrop x (∑ i ∈ s, f i) = ∑ i ∈ s, evalTrop x (f i) := by
  simp [evalTrop]

theorem evalTrop_list_sum {V : Type*} (x : V → TropVal) (l : List (TropPoly V)) :
    evalTrop x l.sum = (l.map (evalTrop x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem prod_ofRat_pow {V : Type*} (x : V → ℚ) (m : V →₀ ℕ) :
    ∃ p : ℚ, (∏ v ∈ m.support, ofRat (x v) ^ m v) = ofRat p := by
  classical
  induction m.support using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert v s hv ih =>
    obtain ⟨p, hp⟩ := ih
    rw [Finset.prod_insert hv, hp]
    have hpow : ∃ q : ℚ, ofRat (x v) ^ m v = ofRat q := by
      clear hp
      induction m v with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        obtain ⟨q, hq⟩ := ihk
        exact ⟨q + x v, by rw [pow_succ, hq, ofRat_add]⟩
    obtain ⟨q, hq⟩ := hpow
    exact ⟨q + p, by rw [hq, ofRat_add]⟩

theorem evalFin_ne_zero_of_ne_zero {V : Type*} (x : V → ℚ) {f : TropPoly V} (hf : f ≠ 0) :
    evalFin x f ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hf
  have hle : evalFin x f ≤ f.coeff m * ∏ v ∈ m.support, ofRat (x v) ^ m v := by
    rw [evalFin, evalTrop, MvPolynomial.eval_eq]
    exact trop_sum_le_mem f.support (fun d => f.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v)
      (MvPolynomial.mem_support_iff.2 hm)
  intro hz
  rw [hz] at hle
  have h0 : f.coeff m * ∏ v ∈ m.support, ofRat (x v) ^ m v = 0 :=
    le_antisymm (MinTropical.le_zero _) hle
  rcases mul_eq_zero.1 h0 with h | h
  · exact hm h
  · rw [Finset.prod_eq_zero_iff] at h
    obtain ⟨v, _, hv⟩ := h
    exact pow_ne_zero _ (ofRat_ne_zero (x v)) hv

/-- Component-wise `≤` of tropical coefficients (`L ⪯ R`, meaning `∀ m, L.coeff m ≤ R.coeff m`).
Note: in `MinTropical (WithTop ℚ)`, `0 = +∞` is the top element, so `L ⪯ R` implies
`evalTrop x L ≤ evalTrop x R` for all `x`. -/
@[expose] noncomputable def preceq {V : Type*} (L R : TropPoly V) : Prop :=
  ∀ m : V →₀ ℕ, L.coeff m ≤ R.coeff m

/-- Component-wise strict inequality `L ≻ R` (Section 3): every monomial `m` occurring in `L`
(i.e. `L.coeff m ≠ +∞`) has strictly larger coefficient in `L` than in `R`
(in particular `R.coeff m < L.coeff m ≤ +∞`, so `m` must occur in `R`). -/
@[expose] noncomputable def strictSucc {V : Type*} (L R : TropPoly V) : Prop :=
  ∀ m ∈ L.support, R.coeff m < L.coeff m

theorem strictSucc_iff {V : Type*} {L R : TropPoly V} :
    strictSucc L R ↔ ∀ m : V →₀ ℕ, L.coeff m ≠ 0 → R.coeff m < L.coeff m := by
  simp [strictSucc, MvPolynomial.mem_support_iff]

@[simp] theorem strictSucc_zero_left {V : Type*} (R : TropPoly V) : strictSucc 0 R := by
  intro m hm
  simp at hm

theorem preceq_refl {V : Type*} (f : TropPoly V) : preceq f f := fun _ => le_rfl

theorem preceq_trans {V : Type*} {f g h : TropPoly V}
    (h₁ : preceq f g) (h₂ : preceq g h) : preceq f h :=
  fun m => (h₁ m).trans (h₂ m)

theorem preceq_add_left {V : Type*} (f g : TropPoly V) : preceq (f + g) f := by
  intro m
  rw [trop_coeff_add]
  exact min_le_left _ _

theorem preceq_add_right {V : Type*} (f g : TropPoly V) : preceq (f + g) g := by
  intro m
  rw [trop_coeff_add]
  exact min_le_right _ _

theorem preceq_add {V : Type*} {f₁ f₂ g₁ g₂ : TropPoly V}
    (h₁ : preceq f₁ g₁) (h₂ : preceq f₂ g₂) : preceq (f₁ + f₂) (g₁ + g₂) := by
  intro m
  simp only [trop_coeff_add]
  exact min_le_min (h₁ m) (h₂ m)

theorem preceq_zero_right {V : Type*} (f : TropPoly V) : preceq f 0 := by
  intro m
  simp [MinTropical.le_zero]

theorem preceq_mul_left {V : Type*} {f g : TropPoly V} (h : preceq f g) (p : TropPoly V) :
    preceq (p * f) (p * g) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_mul]
  refine Finset.sum_le_sum fun xy _ => ?_
  exact mul_le_mul_right (h xy.2) _

theorem preceq_mul_right {V : Type*} {f g : TropPoly V} (h : preceq f g) (p : TropPoly V) :
    preceq (f * p) (g * p) := by
  rw [mul_comm f, mul_comm g]
  exact preceq_mul_left h p

theorem evalTrop_le_of_preceq {V : Type*} (x : V → TropVal) {L R : TropPoly V}
    (h : preceq L R) : evalTrop x L ≤ evalTrop x R := by
  classical
  simp only [evalTrop, MvPolynomial.eval_eq]
  have hle : ∀ m : V →₀ ℕ,
      L.coeff m * ∏ v ∈ m.support, x v ^ m v ≤
        R.coeff m * ∏ v ∈ m.support, x v ^ m v :=
    fun m => mul_le_mul_left (h m) _
  have hL : (∑ d ∈ L.support, L.coeff d * ∏ i ∈ d.support, x i ^ d i) =
      ∑ d ∈ L.support ∪ R.support, L.coeff d * ∏ i ∈ d.support, x i ^ d i := by
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_
    simp [MvPolynomial.notMem_support_iff.1 hd]
  have hR : (∑ d ∈ R.support, R.coeff d * ∏ i ∈ d.support, x i ^ d i) =
      ∑ d ∈ L.support ∪ R.support, R.coeff d * ∏ i ∈ d.support, x i ^ d i := by
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_
    simp [MvPolynomial.notMem_support_iff.1 hd]
  rw [hL, hR]
  exact Finset.sum_le_sum fun d _ => hle d

/-- **Lemma 3 (Part 1)**: `≻` is preserved under tropical addition `⊕`. -/
theorem strictSucc_add {V : Type*} {Γ Δ Γ' Δ' : TropPoly V}
    (h₁ : strictSucc Γ Δ) (h₂ : strictSucc Γ' Δ') :
    strictSucc (Γ + Γ') (Δ + Δ') := by
  rw [strictSucc_iff] at h₁ h₂ ⊢
  intro m hm
  rw [trop_coeff_add] at hm ⊢
  change min (Δ.coeff m) (Δ'.coeff m) < min (Γ.coeff m) (Γ'.coeff m)
  rcases eq_or_ne (Γ.coeff m) 0 with hΓ | hΓ
  · have hΓ' : Γ'.coeff m ≠ 0 := by
      intro h0
      apply hm
      simp [hΓ, h0]
    have hlt := h₂ m hΓ'
    have hle : min (Γ.coeff m) (Γ'.coeff m) = Γ'.coeff m := min_eq_right (by
      rw [hΓ]; exact MinTropical.le_zero _)
    rw [hle]
    exact lt_of_le_of_lt (min_le_right _ _) hlt
  · rcases eq_or_ne (Γ'.coeff m) 0 with hΓ' | hΓ'
    · have hlt := h₁ m hΓ
      have hle : min (Γ.coeff m) (Γ'.coeff m) = Γ.coeff m := min_eq_left (by
        rw [hΓ']; exact MinTropical.le_zero _)
      rw [hle]
      exact lt_of_le_of_lt (min_le_left _ _) hlt
    · exact min_lt_min (h₁ m hΓ) (h₂ m hΓ')

/-- **Lemma 3 (Part 2)**: `≻` is preserved under tropical multiplication `⊙` by a finite term. -/
theorem strictSucc_mul_term {V : Type*} {Γ Δ : TropPoly V} (h : strictSucc Γ Δ)
    {t : TropTerm V} (ht : t.IsFinite) :
    strictSucc (Γ * t.toPoly) (Δ * t.toPoly) := by
  rw [strictSucc_iff]
  intro m hm
  rw [mul_comm Γ, t.coeff_toPoly_mul'] at hm
  split_ifs at hm with hle
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 ht
    have hcoeff : Γ.coeff (m - t.monom) ≠ 0 := by
      intro hz
      apply hm
      simp [hz]
    have hlt := strictSucc_iff.1 h (m - t.monom) hcoeff
    rw [mul_comm Γ, mul_comm Δ, t.coeff_toPoly_mul', t.coeff_toPoly_mul', ← hq]
    simp only [ite_true, hle]
    exact mul_lt_mul_of_ofRat hlt q
  · contradiction

/-- `≻` is also preserved when multiplying by any tropical polynomial `p`. -/
theorem strictSucc_mul_poly {V : Type*} {Γ Δ : TropPoly V} (h : strictSucc Γ Δ)
    (p : TropPoly V) : strictSucc (Γ * p) (Δ * p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [mul_add, mul_add]
    exact strictSucc_add hp₁ hp₂
  | monomial m c =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [map_zero, mul_zero, strictSucc_zero_left]
    · obtain ⟨q, hq⟩ := eq_ofRat_of_ne_zero hc
      have hm : (TropTerm.ofRatMonom q m).toPoly = monomial m c := by
        rw [TropTerm.toPoly_ofRatMonom, hq]
      rw [← hm]
      exact strictSucc_mul_term h (TropTerm.isFinite_of_ofRatMonom q m)

theorem strictSucc_of_preceq_left {V : Type*} {L L' R : TropPoly V}
    (hpre : preceq L L') (h : strictSucc L R) : strictSucc L' R := by
  rw [strictSucc_iff] at h ⊢
  intro m hm
  have hmL : L.coeff m ≠ 0 := fun hz => hm (le_antisymm (MinTropical.le_zero _) (hz ▸ hpre m))
  exact lt_of_lt_of_le (h m hmL) (hpre m)

theorem strictSucc_of_preceq_right {V : Type*} {L R R' : TropPoly V}
    (h : strictSucc L R) (hpre : preceq R' R) : strictSucc L R' := by
  rw [strictSucc_iff] at h ⊢
  intro m hm
  exact lt_of_le_of_lt (hpre m) (h m hm)

/-- Soundness of `strictSucc` over `ℚ`: if `L ≻ R` and `R ≠ 0`, then `R(x) < L(x)` for all
finite points `x : V → ℚ`, so `(R, L)` has no finite roots. -/
theorem evalFin_lt_of_strictSucc {V : Type*} (x : V → ℚ) {L R : TropPoly V}
    (h : strictSucc L R) (hR : R ≠ 0) : evalFin x R < evalFin x L := by
  classical
  rcases eq_or_ne L 0 with rfl | hL
  · simp only [evalFin, evalTrop_zero]
    exact lt_of_le_of_ne (MinTropical.le_zero _) (evalFin_ne_zero_of_ne_zero x hR)
  · simp only [evalFin, evalTrop, MvPolynomial.eval_eq]
    have hsupp : L.support.Nonempty := MvPolynomial.support_nonempty.2 hL
    have hterm : ∀ m ∈ L.support,
        (∑ d ∈ R.support, R.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v) <
          L.coeff m * ∏ v ∈ m.support, ofRat (x v) ^ m v := by
      intro m hm
      have hlt : R.coeff m < L.coeff m := h m hm
      have hmR : m ∈ R.support := by
        rw [MvPolynomial.mem_support_iff]
        intro hz
        rw [hz] at hlt
        exact not_lt_of_ge (MinTropical.le_zero (L.coeff m)) hlt
      have hleR : (∑ d ∈ R.support, R.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v) ≤
          R.coeff m * ∏ v ∈ m.support, ofRat (x v) ^ m v :=
        trop_sum_le_mem R.support (fun d => R.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v) hmR
      refine lt_of_le_of_lt hleR ?_
      obtain ⟨p, hp⟩ := prod_ofRat_pow x m
      rw [hp, mul_comm (R.coeff m), mul_comm (L.coeff m)]
      exact mul_lt_mul_of_ofRat hlt p
    obtain ⟨m, hm, heq⟩ := exists_mem_trop_sum_eq hsupp
      (fun d => L.coeff d * ∏ v ∈ d.support, ofRat (x v) ^ d v)
    rw [heq]
    exact hterm m hm

private theorem prod_pow_of_ne_zero {V : Type*} (x : V → TropVal) {m : V →₀ ℕ}
    (hx : ∀ v ∈ m.support, x v ≠ 0) :
    ∃ p : ℚ, (∏ v ∈ m.support, x v ^ m v) = ofRat p := by
  classical
  suffices hgen : ∀ s : Finset V, (∀ v ∈ s, x v ≠ 0) →
      ∃ p : ℚ, (∏ v ∈ s, x v ^ m v) = ofRat p from
    hgen m.support hx
  intro s hs
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert v t hv ih =>
    obtain ⟨p, hp⟩ := ih fun w hw => hs w (Finset.mem_insert_of_mem hw)
    obtain ⟨xv, hxv⟩ := eq_ofRat_of_ne_zero (hs v (Finset.mem_insert_self v t))
    rw [Finset.prod_insert hv, hp, hxv]
    have hpow : ∃ q : ℚ, ofRat xv ^ m v = ofRat q := by
      clear hp hxv
      induction m v with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        obtain ⟨q, hq⟩ := ihk
        exact ⟨q + xv, by rw [pow_succ, hq, ofRat_add]⟩
    obtain ⟨q, hq⟩ := hpow
    exact ⟨q + p, by rw [hq, ofRat_add]⟩

/-- Soundness of `strictSucc` over `ℚ_∞`: if `L ≻ R` and `R` has a finite constant term
(`0 ∈ R.support`), then `R(x) < L(x)` for all points `x : V → TropVal`. -/
theorem evalTrop_lt_of_strictSucc {V : Type*} (x : V → TropVal) {L R : TropPoly V}
    (h : strictSucc L R) (h0 : (0 : V →₀ ℕ) ∈ R.support) :
    evalTrop x R < evalTrop x L := by
  classical
  have hR_le : evalTrop x R ≤ R.coeff 0 := by
    rw [evalTrop, MvPolynomial.eval_eq]
    have hle := trop_sum_le_mem R.support
      (fun d => R.coeff d * ∏ v ∈ d.support, x v ^ d v) h0
    simpa using hle
  have hR_lt_zero : evalTrop x R < 0 :=
    lt_of_le_of_lt hR_le (lt_of_le_of_ne (MinTropical.le_zero _)
      (MvPolynomial.mem_support_iff.1 h0))
  rcases eq_or_ne (evalTrop x L) 0 with hL0 | hL0
  · rwa [hL0]
  · have hsupp : L.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hL0
      simp [evalTrop, MvPolynomial.support_eq_empty.1 hempty]
    obtain ⟨m, hm, heq⟩ := exists_mem_trop_sum_eq hsupp
      (fun d => L.coeff d * ∏ v ∈ d.support, x v ^ d v)
    have heq' : evalTrop x L = L.coeff m * ∏ v ∈ m.support, x v ^ m v := by
      simpa [evalTrop, MvPolynomial.eval_eq] using heq
    rw [heq']
    have hprod_ne : (∏ v ∈ m.support, x v ^ m v) ≠ 0 := by
      intro hz
      apply hL0
      rw [heq', hz, mul_zero]
    have hx_ne : ∀ v ∈ m.support, x v ≠ 0 := by
      intro v hv hxv
      apply hprod_ne
      refine Finset.prod_eq_zero hv ?_
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
      rw [hxv, zero_pow hpos.ne']
    obtain ⟨p, hp⟩ := prod_pow_of_ne_zero x hx_ne
    have hlt := h m hm
    have hmR : m ∈ R.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz
      rw [hz] at hlt
      exact not_lt_of_ge (MinTropical.le_zero (L.coeff m)) hlt
    have hleR : evalTrop x R ≤ R.coeff m * ∏ v ∈ m.support, x v ^ m v := by
      rw [evalTrop, MvPolynomial.eval_eq]
      exact trop_sum_le_mem R.support (fun d => R.coeff d * ∏ v ∈ d.support, x v ^ d v) hmR
    refine lt_of_le_of_lt hleR ?_
    rw [hp, mul_comm (R.coeff m), mul_comm (L.coeff m)]
    exact mul_lt_mul_of_ofRat hlt p

/-- One step `t ⊙ (f, g)` of an algebraic combination (Definition 4). -/
@[ext]
structure AlgStep (V : Type*) where
  /-- The multiplying tropical term `t`. -/
  term : TropTerm V
  /-- The input inequality `(f, g)`. -/
  ineq : TropIneq V

/-- An algebraic min-plus combination `⊕_{j=1}^K t_j ⊙ (f_{i_j}, g_{i_j})` with `K ≥ 1`
(Definition 4). -/
@[ext]
structure AlgCombination (V : Type*) where
  /-- The list of terms and inequalities `[(t_1, I_1), ..., (t_K, I_K)]`. -/
  steps : List (AlgStep V)
  /-- Nonemptiness condition `K ≥ 1`. -/
  nonempty : steps ≠ []

namespace AlgCombination

variable {V : Type*}

/-- Every inequality used in the algebraic combination belongs to `F`. -/
@[expose] noncomputable def UsesFrom (comb : AlgCombination V) (F : Set (TropIneq V)) : Prop :=
  ∀ s ∈ comb.steps, s.ineq ∈ F

/-- The left-hand side polynomial `f = ⊕_j t_j ⊙ f_{i_j}` of an algebraic combination. -/
@[expose] noncomputable def lhs (comb : AlgCombination V) : TropPoly V :=
  (comb.steps.map fun s => s.term.toPoly * s.ineq.1).sum

/-- The right-hand side polynomial `g = ⊕_j t_j ⊙ g_{i_j}` of an algebraic combination. -/
@[expose] noncomputable def rhs (comb : AlgCombination V) : TropPoly V :=
  (comb.steps.map fun s => s.term.toPoly * s.ineq.2).sum

/-- The number of summands `K` in the algebraic combination. -/
@[expose] def size (comb : AlgCombination V) : ℕ := comb.steps.length

/-- Concatenate two algebraic combinations. -/
@[expose] def append (c₁ c₂ : AlgCombination V) : AlgCombination V where
  steps := c₁.steps ++ c₂.steps
  nonempty := by simp [c₁.nonempty]

@[simp] theorem lhs_append (c₁ c₂ : AlgCombination V) :
    (c₁.append c₂).lhs = c₁.lhs + c₂.lhs := by
  simp [append, lhs]

@[simp] theorem rhs_append (c₁ c₂ : AlgCombination V) :
    (c₁.append c₂).rhs = c₁.rhs + c₂.rhs := by
  simp [append, rhs]

theorem usesFrom_append {c₁ c₂ : AlgCombination V} {F : Set (TropIneq V)}
    (h₁ : c₁.UsesFrom F) (h₂ : c₂.UsesFrom F) : (c₁.append c₂).UsesFrom F := by
  intro s hs
  rw [append, List.mem_append] at hs
  rcases hs with hs | hs
  · exact h₁ s hs
  · exact h₂ s hs

/-- Multiply every term in an algebraic combination by a term `t`. -/
@[expose] noncomputable def mulTerm (t : TropTerm V) (c : AlgCombination V) : AlgCombination V where
  steps := c.steps.map fun s => ⟨t.mul s.term, s.ineq⟩
  nonempty := by simp [c.nonempty]

@[simp] theorem lhs_mulTerm (t : TropTerm V) (c : AlgCombination V) :
    (c.mulTerm t).lhs = t.toPoly * c.lhs := by
  simp only [mulTerm, lhs, List.map_map, Function.comp_def, TropTerm.toPoly_mul, mul_assoc]
  rw [List.sum_map_mul_left]

@[simp] theorem rhs_mulTerm (t : TropTerm V) (c : AlgCombination V) :
    (c.mulTerm t).rhs = t.toPoly * c.rhs := by
  simp only [mulTerm, rhs, List.map_map, Function.comp_def, TropTerm.toPoly_mul, mul_assoc]
  rw [List.sum_map_mul_left]

theorem usesFrom_mulTerm {t : TropTerm V} {c : AlgCombination V} {F : Set (TropIneq V)}
    (h : c.UsesFrom F) : (c.mulTerm t).UsesFrom F := by
  intro s hs
  rw [mulTerm, List.mem_map] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  exact h s' hs'

/-- Soundness of algebraic combinations over `ℚ_∞`. -/
theorem isRoot_of_usesFrom {x : V → TropVal} {F : Set (TropIneq V)}
    (hx : ∀ I ∈ F, IsRoot x I) {comb : AlgCombination V} (hcomb : comb.UsesFrom F) :
    IsRoot x (comb.lhs, comb.rhs) := by
  rw [IsRoot, lhs, rhs, evalTrop_list_sum, evalTrop_list_sum]
  simp only [List.map_map, Function.comp_def, evalTrop_mul]
  suffices hsum : ∀ l : List (AlgStep V), (∀ s ∈ l, IsRoot x s.ineq) →
      (l.map fun s => evalTrop x s.term.toPoly * evalTrop x s.ineq.1).sum ≤
        (l.map fun s => evalTrop x s.term.toPoly * evalTrop x s.ineq.2).sum from
    hsum comb.steps fun s hs => hx s.ineq (hcomb s hs)
  intro l hl
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : evalTrop x a.ineq.1 ≤ evalTrop x a.ineq.2 := hl a List.mem_cons_self
    have ht := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    exact min_le_min (mul_le_mul_right ha _) ht

end AlgCombination

/-- The extended axiom system `F = S ∪ {(0, 0)} ∪ {(g, ∞) | (f, g) ∈ S}` of Theorem 6.
In `TropPoly`, tropical `0` is `1` and tropical `∞` is `0`. -/
@[expose] noncomputable def mpnsSystem {V : Type*} (S : Set (TropIneq V)) : Set (TropIneq V) :=
  S ∪ {(1, 1)} ∪ {I | ∃ J ∈ S, I = (J.2, 0)}

/-- The MP-NS axiom system including Note 8's `0 ≤ ∞` (`(1, 0)`), which allows deriving
`0 ≤ c` for any `c ≥ 0` and `p ≤ ∞` for any `p`. -/
@[expose] noncomputable def mpnsAxioms {V : Type*} (S : Set (TropIneq V)) : Set (TropIneq V) :=
  mpnsSystem S ∪ {(1, 0)}

theorem subset_mpnsSystem {V : Type*} (S : Set (TropIneq V)) : S ⊆ mpnsSystem S :=
  fun _ h => Or.inl (Or.inl h)

theorem mpnsSystem_subset_mpnsAxioms {V : Type*} (S : Set (TropIneq V)) :
    mpnsSystem S ⊆ mpnsAxioms S :=
  fun _ h => Or.inl h

/-- Every root of `S` over `ℚ_∞` is also a root of `mpnsAxioms S` (and `mpnsSystem S`). -/
theorem isRoot_mpnsAxioms {V : Type*} {x : V → TropVal} {S : Set (TropIneq V)}
    (hx : ∀ I ∈ S, IsRoot x I) : ∀ I ∈ mpnsAxioms S, IsRoot x I := by
  intro I hI
  rcases hI with ((h | rfl) | ⟨J, -, rfl⟩) | rfl
  · exact hx I h
  · exact le_rfl
  · simp [IsRoot, MinTropical.le_zero]
  · simp [IsRoot, MinTropical.le_zero]

/-- An **MP-NS refutation** of `S` over `ℚ_∞` (Definition 7, Theorem 6): an algebraic
combination `(f, g)` of `mpnsSystem S` such that `f ≻ g` and `g` has a finite constant term. -/
@[expose] noncomputable def IsMPNSRefutation {V : Type*} (S : Set (TropIneq V))
    (comb : AlgCombination V) : Prop :=
  comb.UsesFrom (mpnsSystem S) ∧ strictSucc comb.lhs comb.rhs ∧
    (0 : V →₀ ℕ) ∈ comb.rhs.support

/-- An **MP-NS refutation over `ℚ`** (Theorem 6 over `ℚ`): an algebraic combination `(f, g)`
of `mpnsSystem S` such that `f ≻ g` and `g ≠ 0` (at least one finite term in `g`). -/
@[expose] noncomputable def IsMPNSFiniteRefutation {V : Type*} (S : Set (TropIneq V))
    (comb : AlgCombination V) : Prop :=
  comb.UsesFrom (mpnsSystem S) ∧ strictSucc comb.lhs comb.rhs ∧ comb.rhs ≠ 0

/-- Soundness of MP-NS over `ℚ_∞` (Theorem 6, trivial direction). -/
theorem not_isRoot_of_isMPNSRefutation {V : Type*} {S : Set (TropIneq V)}
    {comb : AlgCombination V} (href : IsMPNSRefutation S comb) (x : V → TropVal) :
    ¬ ∀ I ∈ S, IsRoot x I := by
  intro hx
  have hroot := AlgCombination.isRoot_of_usesFrom
    (fun I hI => isRoot_mpnsAxioms hx I (mpnsSystem_subset_mpnsAxioms S hI)) href.1
  have hlt := evalTrop_lt_of_strictSucc x href.2.1 href.2.2
  exact not_lt_of_ge hroot hlt

/-- Soundness of MP-NS over `ℚ` (Theorem 6 over `ℚ`, trivial direction). -/
theorem not_isFiniteRoot_of_isMPNSFiniteRefutation {V : Type*} {S : Set (TropIneq V)}
    {comb : AlgCombination V} (href : IsMPNSFiniteRefutation S comb) (x : V → ℚ) :
    ¬ ∀ I ∈ S, IsFiniteRoot x I := by
  intro hx
  have hroot := AlgCombination.isRoot_of_usesFrom
    (fun I hI => isRoot_mpnsAxioms hx I (mpnsSystem_subset_mpnsAxioms S hI)) href.1
  have hlt := evalFin_lt_of_strictSucc x href.2.1 href.2.2
  exact not_lt_of_ge hroot hlt

/-- **Note 8**: For any `c ≥ 0` in `ℚ`, `0 ≤ c` (`(1, C (ofRat c))`) is an algebraic
combination of `{(1, 1), (1, 0)}` (hence of `mpnsAxioms S`). -/
noncomputable def note8Comb {V : Type*} (S : Set (TropIneq V)) (c : ℚ) (hc : 0 ≤ c) :
    Σ' comb : AlgCombination V, comb.UsesFrom (mpnsAxioms S) ∧
      comb.lhs = 1 ∧ comb.rhs = C (ofRat c) := by
  refine ⟨⟨[⟨TropTerm.const (c : WithTop ℚ), (1, 1)⟩, ⟨TropTerm.const 0, (1, 0)⟩],
    by simp⟩, ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr rfl
  · simp only [AlgCombination.lhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, TropTerm.toPoly_const, mul_one]
    have h1 : (1 : TropPoly V) = C 1 := rfl
    have hc' : 1 ≤ ofRat c := by simpa [ofRat_zero] using ofRat_le_ofRat.2 hc
    change C (ofRat c) + 1 = 1
    rw [h1, ← C_add]
    exact congrArg C (min_eq_right hc')
  · simp [AlgCombination.rhs, ofRat]

/-- Bit-size of a rational number (numerator bit-size plus denominator bit-size). -/
@[expose] def ratBitSize (q : ℚ) : ℕ :=
  q.num.natAbs.size + q.den.size

/-- Bit-size of a tropical value (`0` for `+∞`, `ratBitSize q` for `ofRat q`). -/
@[expose] noncomputable def tropValBitSize (a : TropVal) : ℕ :=
  by classical
     exact if h : a = 0 then 0 else ratBitSize (eq_ofRat_of_ne_zero h).choose

@[simp] theorem tropValBitSize_zero : tropValBitSize 0 = 0 := by
  simp [tropValBitSize]

theorem tropValBitSize_ofRat (q : ℚ) : tropValBitSize (ofRat q) = ratBitSize q := by
  classical
  have hne : ofRat q ≠ 0 := ofRat_ne_zero q
  simp only [tropValBitSize, hne, ↓reduceDIte]
  have hspec := (eq_ofRat_of_ne_zero hne).choose_spec
  rw [ofRat_inj.1 hspec.symm]

/-- Bit-size bound for `(a : ℚ) / b` in terms of `|a|` and `b`. -/
theorem ratBitSize_div_le (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ratBitSize ((a : ℚ) / (b : ℚ)) ≤ a.natAbs.size + b.size := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hq : q = (a : ℚ) / (b : ℚ) := rfl
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    have hrep : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_eq_div_iff hbQ hqd] at hrep
    exact hrep.symm
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hmul
  have hmulN : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hnum_dvd : q.num.natAbs ∣ a.natAbs :=
    q.reduced.dvd_of_dvd_mul_right ⟨b, by rw [mul_comm, hmulN, mul_comm]⟩
  have hden_dvd : q.den ∣ b :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by rw [hmulN, mul_comm]⟩
  have hden_le : q.den ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hden_dvd
  have hnum_le : q.num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a.natAbs 0 with ha0 | ha0
    · simp only [ha0, zero_mul] at hmulN
      rcases Nat.mul_eq_zero.1 hmulN with hq0 | hb0
      · omega
      · exact absurd hb0 hb
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hnum_dvd
  exact Nat.add_le_add (Nat.size_le_size hnum_le) (Nat.size_le_size hden_le)

theorem ratBitSize_sub_le (p q : ℚ) :
    ratBitSize (p - q) ≤ 2 * (ratBitSize p + ratBitSize q) + 1 := by
  have hden : p.den * q.den ≠ 0 := mul_ne_zero p.den_nz q.den_nz
  have hsub : p - q = ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) /
      ((p.den * q.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
    have hp : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.den_nz
    have hq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    rw [div_sub_div _ _ hp hq]
    push_cast
    ring
  rw [hsub]
  refine (ratBitSize_div_le _ hden).trans ?_
  have ha1 : (p.num * (q.den : ℤ) - q.num * (p.den : ℤ)).natAbs <
      2 ^ (p.num.natAbs.size + q.den.size + (q.num.natAbs.size + p.den.size) + 1) := by
    have hp1 : p.num.natAbs < 2 ^ p.num.natAbs.size := Nat.lt_size_self _
    have hq1 : q.den < 2 ^ q.den.size := Nat.lt_size_self _
    have hp2 : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _
    have hq2 : p.den < 2 ^ p.den.size := Nat.lt_size_self _
    have hle1 : (p.num * (q.den : ℤ) - q.num * (p.den : ℤ)).natAbs ≤
        p.num.natAbs * q.den + q.num.natAbs * p.den := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp [Int.natAbs_mul]
    have hpow1 : p.num.natAbs * q.den < 2 ^ (p.num.natAbs.size + q.den.size) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hp1 hq1
    have hpow2 : q.num.natAbs * p.den < 2 ^ (q.num.natAbs.size + p.den.size) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hp2 hq2
    let S := ratBitSize p + ratBitSize q
    have hS : p.num.natAbs.size + q.den.size + (q.num.natAbs.size + p.den.size) = S := by
      simp only [S, ratBitSize]; omega
    rw [hS, pow_succ, Nat.mul_two]
    have hpow1' : p.num.natAbs * q.den < 2 ^ S :=
      hpow1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow2' : q.num.natAbs * p.den < 2 ^ S :=
      hpow2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hb1 : p.den * q.den < 2 ^ (p.den.size + q.den.size) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  have ha_sz := Nat.size_le.2 ha1
  have hb_sz := Nat.size_le.2 hb1
  simp only [ratBitSize] at *
  omega

/-- Maximal rational bit-size appearing in a tropical polynomial. -/
noncomputable def polyMaxBitSize {V : Type*} (f : TropPoly V) : ℕ :=
  f.support.sup fun m => tropValBitSize (f.coeff m)

/-- Maximal rational bit-size appearing in a list of tropical inequalities. -/
noncomputable def sysMaxBitSize {V : Type*} (F : List (TropIneq V)) : ℕ :=
  (F.map fun I => max (polyMaxBitSize I.1) (polyMaxBitSize I.2)).foldr max 0

/-- Maximal number of terms appearing on either side of an inequality in `F`. -/
noncomputable def sysMaxTerms {V : Type*} (F : List (TropIneq V)) : ℕ :=
  (F.map fun I => max (numTerms I.1) (numTerms I.2)).foldr max 0

/-! ### Public API characterization lemmas -/

theorem ofRat_def (q : ℚ) : ofRat q = MinTropical.trop (q : WithTop ℚ) := rfl

theorem TropTerm.isFinite_iff {V : Type*} (t : TropTerm V) : t.IsFinite ↔ t.coeff ≠ ⊤ := Iff.rfl

theorem TropTerm.degTr_def {V : Type*} (t : TropTerm V) :
    t.degTr = t.monom.sum fun _ k => k := rfl

theorem TropTerm.mul_def {V : Type*} (t₁ t₂ : TropTerm V) :
    t₁.mul t₂ = ⟨t₁.coeff + t₂.coeff, t₁.monom + t₂.monom⟩ := rfl

theorem TropTerm.const_def {V : Type*} (c : WithTop ℚ) :
    (TropTerm.const c : TropTerm V) = ⟨c, 0⟩ := rfl

theorem TropTerm.ofRatMonom_def {V : Type*} (q : ℚ) (m : V →₀ ℕ) :
    TropTerm.ofRatMonom q m = ⟨(q : WithTop ℚ), m⟩ := rfl

theorem TropTerm.var_def {V : Type*} (v : V) :
    TropTerm.var v = ⟨0, Finsupp.single v 1⟩ := rfl

theorem TropTerm.toPoly_def {V : Type*} (t : TropTerm V) :
    t.toPoly = monomial t.monom (MinTropical.trop t.coeff) := rfl

theorem degTr_def {V : Type*} (f : TropPoly V) : degTr f = f.totalDegree := rfl

theorem numTerms_def {V : Type*} (f : TropPoly V) : numTerms f = f.support.card := rfl

theorem evalTrop_def {V : Type*} (x : V → TropVal) (f : TropPoly V) :
    evalTrop x f = MvPolynomial.eval x f := rfl

theorem evalFin_def {V : Type*} (x : V → ℚ) (f : TropPoly V) :
    evalFin x f = evalTrop (fun v => ofRat (x v)) f := rfl

theorem isRoot_iff {V : Type*} (x : V → TropVal) (I : TropIneq V) :
    IsRoot x I ↔ evalTrop x I.1 ≤ evalTrop x I.2 := Iff.rfl

theorem isFiniteRoot_iff {V : Type*} (x : V → ℚ) (I : TropIneq V) :
    IsFiniteRoot x I ↔ IsRoot (fun v => ofRat (x v)) I := Iff.rfl

theorem isEqRoot_iff {V : Type*} (x : V → TropVal) (p : TropPoly V × TropPoly V) :
    IsEqRoot x p ↔ evalTrop x p.1 = evalTrop x p.2 := Iff.rfl

theorem AlgCombination.lhs_def {V : Type*} (comb : AlgCombination V) :
    comb.lhs = (comb.steps.map fun s => s.term.toPoly * s.ineq.1).sum := rfl

theorem AlgCombination.rhs_def {V : Type*} (comb : AlgCombination V) :
    comb.rhs = (comb.steps.map fun s => s.term.toPoly * s.ineq.2).sum := rfl

theorem AlgCombination.size_def {V : Type*} (comb : AlgCombination V) :
    comb.size = comb.steps.length := rfl

theorem AlgCombination.append_steps {V : Type*} (c₁ c₂ : AlgCombination V) :
    (c₁.append c₂).steps = c₁.steps ++ c₂.steps := rfl

theorem AlgCombination.mulTerm_steps {V : Type*} (t : TropTerm V) (c : AlgCombination V) :
    (c.mulTerm t).steps = c.steps.map fun s => ⟨t.mul s.term, s.ineq⟩ := rfl

theorem ratBitSize_def (q : ℚ) : ratBitSize q = q.num.natAbs.size + q.den.size := rfl

theorem polyMaxBitSize_def {V : Type*} (f : TropPoly V) :
    polyMaxBitSize f = f.support.sup fun m => tropValBitSize (f.coeff m) := by
  rw [polyMaxBitSize]

theorem sysMaxBitSize_def {V : Type*} (F : List (TropIneq V)) :
    sysMaxBitSize F =
      (F.map fun I => max (polyMaxBitSize I.1) (polyMaxBitSize I.2)).foldr max 0 := by
  rw [sysMaxBitSize]

theorem sysMaxTerms_def {V : Type*} (F : List (TropIneq V)) :
    sysMaxTerms F = (F.map fun I => max (numTerms I.1) (numTerms I.2)).foldr max 0 := by
  rw [sysMaxTerms]

end Papers.lipics_stacs_2025_8
