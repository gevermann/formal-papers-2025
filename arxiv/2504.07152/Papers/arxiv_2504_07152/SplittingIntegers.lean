module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Roughan, "Evolutionary Generation
   of Random Surreal Numbers for Benchmarking", arXiv:2504.07152 (v1),
   https://arxiv.org/abs/2504.07152, DOI: https://doi.org/10.1145/3712255.3726584. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07152.Synthesis

import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Splitting Functions, Simon's Extra Option Theorem, and Integer Prevalence

Section 6 of Matthew Roughan, *"Evolutionary Generation of Random Surreal Numbers for
Benchmarking"* (`arXiv:2504.07152v1`), formalized under standard Lean axioms.

## Main declarations

- `surrealValue`, `sup_leftParents_surrealValue_lt`, `lt_inf_rightParents_surrealValue`,
  `surrealValue_fits_and_generation_lt`: dyadic Conway value `v(x)`, strict parent-value
  sandwiching, and unique minimal-generation simplicity characterization.
- `insertLeft_equiv_of_lt`, `equiv_insertRight_of_lt`, `extra_option_equiv`,
  `extra_option_equiv_of_formIdentical`: Simon's Extra Option Theorem (Theorem 3).
- `IsIntegerSurreal`, `isIntegerSurreal_iff_denExp_eq_zero`, `existsUnique_int_of_isEmpty_moves`,
  `existsUnique_int_of_parents_eq_empty`: `denExp = 0` criterion and minimal-magnitude integer
  theorem for one-sided short surreal forms (Theorem 4).
- `IsShortNumericInt`, `pmfEventProb`, `extremeSplitProb`, `expectedExtremeSplitProb`,
  `poisson_uniform_int_prob_ge`, `poisson_uniform_numericOffspring_int_prob_ge`,
  `expectedExtremeSplitProb_poisson_binomial_lt_uniform`: conditional `2 / (n_p + 1)` and
  Poisson–Uniform `(2 / λ)(1 - e^{-λ}) - e^{-λ}` integer bounds and Binomial `<` Uniform comparison.

## Source correspondence

- Section 6 (`paper.tex`, lines 670–745): Conway's parent-value inequality (lines 674–679),
  Theorem 3 (Simon's Extra Option Theorem, lines 685–690), Theorem 4 (one-sided short surreal
  integers, lines 694–712), Uniform/Poisson integer lower bounds (lines 714–729), denominator
  exponent discussion (line 734), and Binomial split comparison (lines 731–743).
-/

public noncomputable section

open scoped ENNReal NNReal
universe u

namespace Papers.arxiv_2504_07152

open SetTheory ProbabilityTheory MeasureTheory

/-! ### 1. Conway value and minimal-generation simplicity characterization -/

/-- Canonical dyadic rational value `v(x)` of a short numeric pre-game `x`. -/
def surrealValue (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x] : Dyadic :=
  PGame.IsShort.toDyadic x
theorem surrealValue_def (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x] :
    surrealValue x = PGame.IsShort.toDyadic x := by rfl
/-- The canonical Dalí form of `surrealValue x` is Conway-equivalent to `x`. -/
theorem dali_surrealValue_equiv (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x] :
    (dali (surrealValue x) : PGame.{u}).Equiv x := by
  rw [dali_def, surrealValue_def]; exact PGame.toPGame_toDyadic_equiv x
@[simp, grind =] theorem toSurreal_surrealValue (x : PGame.{u}) [PGame.IsShort x]
    [PGame.IsNumeric x] : (Dyadic.toSurreal (surrealValue x) : Surreal.{u}) = Surreal.mk x := by
  rw [surrealValue_def, PGame.toSurreal_toDyadic]
/-- `surrealValue x = d` holds if and only if `dali d` is Conway-equivalent to `x`. -/
theorem surrealValue_eq_iff {x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x] {d : Dyadic} :
    surrealValue x = d ↔ (dali d : PGame.{u}).Equiv x := by
  rw [surrealValue_def, dali_def, PGame.IsShort.toDyadic_eq_iff]
@[simp, grind =] theorem surrealValue_le_iff {x y : PGame.{u}} [PGame.IsShort x]
    [PGame.IsNumeric x] [PGame.IsShort y] [PGame.IsNumeric y] :
    surrealValue x ≤ surrealValue y ↔ x ≤ y := by
  rw [← Dyadic.toSurreal_le_iff.{u}, toSurreal_surrealValue, toSurreal_surrealValue,
    Surreal.mk_le_mk]
@[simp, grind =] theorem surrealValue_lt_iff {x y : PGame.{u}} [PGame.IsShort x]
    [PGame.IsNumeric x] [PGame.IsShort y] [PGame.IsNumeric y] :
    surrealValue x < surrealValue y ↔ x < y := by
  rw [← Dyadic.toSurreal_lt_iff.{u}, toSurreal_surrealValue, toSurreal_surrealValue,
    Surreal.mk_lt_mk]
@[simp, grind =] theorem surrealValue_dali (q : Dyadic) :
    surrealValue (dali q : PGame.{u}) = q := surrealValue_eq_iff.mpr (PGame.Equiv.refl _)
@[simp, grind =] theorem surrealValue_zero : surrealValue (0 : PGame.{u}) = 0 :=
  surrealValue_eq_iff.mpr (by rw [dali_zero])
@[simp, grind =] theorem surrealValue_one : surrealValue (1 : PGame.{u}) = 1 :=
  surrealValue_eq_iff.mpr (by rw [dali_one])
@[simp, grind =] theorem surrealValue_neg (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x] :
    surrealValue (-x) = -surrealValue x := by
  rw [surrealValue_eq_iff, dali_neg]; have h := dali_surrealValue_equiv x
  exact ⟨PGame.neg_le_neg_iff.mpr h.2, PGame.neg_le_neg_iff.mpr h.1⟩
/-- Every left move of a short numeric pre-game has strictly smaller dyadic value. -/
theorem surrealValue_moveLeft_lt (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (i : x.LeftMoves) : surrealValue (x.moveLeft i) < surrealValue x :=
  surrealValue_lt_iff.mpr (PGame.IsNumeric.moveLeft_lt x i)
/-- Every right move of a short numeric pre-game has strictly larger dyadic value. -/
theorem lt_surrealValue_moveRight (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (j : x.RightMoves) : surrealValue x < surrealValue (x.moveRight j) :=
  surrealValue_lt_iff.mpr (PGame.IsNumeric.lt_moveRight x j)
/-- Every member of `leftParents x` is short. -/
theorem isShort_of_mem_leftParents {p x : PGame.{u}} [PGame.IsShort x] (hp : p ∈ leftParents x) :
    PGame.IsShort p := by obtain ⟨_, rfl⟩ := mem_leftParents.mp hp; infer_instance
/-- Every member of `leftParents x` of a short numeric pre-game is numeric. -/
theorem isNumeric_of_mem_leftParents {p x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x]
    (hp : p ∈ leftParents x) : PGame.IsNumeric p := by
  obtain ⟨_, rfl⟩ := mem_leftParents.mp hp; infer_instance
/-- Every member of `rightParents x` is short. -/
theorem isShort_of_mem_rightParents {q x : PGame.{u}} [PGame.IsShort x] (hq : q ∈ rightParents x) :
    PGame.IsShort q := by obtain ⟨_, rfl⟩ := mem_rightParents.mp hq; infer_instance
/-- Every member of `rightParents x` of a short numeric pre-game is numeric. -/
theorem isNumeric_of_mem_rightParents {q x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x]
    (hq : q ∈ rightParents x) : PGame.IsNumeric q := by
  obtain ⟨_, rfl⟩ := mem_rightParents.mp hq; infer_instance
/-- Maximum left-parent value is strictly less than `surrealValue x`. -/
theorem sup_leftParents_surrealValue_lt (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (hL : (leftParents x).Nonempty) :
    (leftParents x).attach.sup' hL.attach (fun p ↦ @surrealValue p.1
      (isShort_of_mem_leftParents p.2) (isNumeric_of_mem_leftParents p.2)) < surrealValue x := by
  obtain ⟨⟨_, hp⟩, _, heq⟩ := Finset.exists_mem_eq_sup' hL.attach
    (fun p ↦ @surrealValue p.1 (isShort_of_mem_leftParents p.2) (isNumeric_of_mem_leftParents p.2))
  rw [heq]; obtain ⟨i, rfl⟩ := mem_leftParents.mp hp; exact surrealValue_moveLeft_lt x i
/-- `surrealValue x` is strictly less than the minimum right-parent value. -/
theorem lt_inf_rightParents_surrealValue (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (hR : (rightParents x).Nonempty) :
    surrealValue x < (rightParents x).attach.inf' hR.attach (fun q ↦ @surrealValue q.1
      (isShort_of_mem_rightParents q.2) (isNumeric_of_mem_rightParents q.2)) := by
  obtain ⟨⟨_, hq⟩, _, heq⟩ := Finset.exists_mem_eq_inf' hR.attach
    (fun q ↦
      @surrealValue q.1 (isShort_of_mem_rightParents q.2) (isNumeric_of_mem_rightParents q.2))
  rw [heq]; obtain ⟨j, rfl⟩ := mem_rightParents.mp hq; exact lt_surrealValue_moveRight x j
/-- `dali d` fits `x` if and only if `d` lies strictly between all left and right move values. -/
theorem dali_fits_iff {x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x] {d : Dyadic} :
    (dali d : PGame.{u}).Fits x ↔ (∀ i : x.LeftMoves, surrealValue (x.moveLeft i) < d) ∧
      (∀ j : x.RightMoves, d < surrealValue (x.moveRight j)) := by
  rw [PGame.fits_iff]
  exact and_congr (forall_congr' fun _ ↦ by rw [← surrealValue_lt_iff, surrealValue_dali])
    (forall_congr' fun _ ↦ by rw [← surrealValue_lt_iff, surrealValue_dali])
/-- Conway's simplicity characterization: `dali (surrealValue x)` fits `x` and has strictly smaller
generation than `dali d` for every `d ≠ surrealValue x` fitting `x`. -/
theorem surrealValue_fits_and_generation_lt (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x] :
    (dali (surrealValue x) : PGame.{u}).Fits x ∧
      ∀ d : Dyadic, (dali d : PGame.{u}).Fits x → d ≠ surrealValue x →
        generation (dali (surrealValue x) : PGame.{u}) < generation (dali d : PGame.{u}) := by
  classical
  have hfit : (dali (surrealValue x) : PGame.{u}).Fits x :=
    dali_fits_iff.mpr ⟨surrealValue_moveLeft_lt x, lt_surrealValue_moveRight x⟩
  have hex : ∃ b : ℕ, ∃ d : Dyadic, d.surrealBirthday = b ∧ (dali d : PGame.{u}).Fits x :=
    ⟨(surrealValue x).surrealBirthday, surrealValue x, rfl, hfit⟩
  have heq_of_le : ∀ d : Dyadic, (dali d : PGame.{u}).Fits x →
      d.surrealBirthday ≤ Nat.find hex → d = surrealValue x := fun d hdf hle ↦ by
    have hno : ∀ w : PGame.{u}, PGame.IsOption w (dali d) → ¬ w.Fits x := fun w hw hwf ↦ by
      rw [dali_def] at hw; obtain ⟨d', hd'⟩ := Dyadic.exists_toPGame_eq_of_isOption hw
      have hlt : (d'.surrealBirthday : Ordinal.{u}) < (d.surrealBirthday : Ordinal.{u}) := by
        rw [← Dyadic.birthday_toPGame, ← Dyadic.birthday_toPGame, hd']; exact hw.birthday_lt
      exact Nat.find_min hex (lt_of_lt_of_le (Nat.cast_lt.mp hlt) hle)
        ⟨d', rfl, by rwa [dali_def, hd']⟩
    exact (surrealValue_eq_iff.mpr (PGame.IsNumeric.equiv_of_fits_of_not_fits hdf
      (fun i ↦ hno _ (PGame.isOption_moveLeft _ i))
      (fun j ↦ hno _ (PGame.isOption_moveRight _ j)))).symm
  obtain ⟨d₀, hd₀_b, hd₀_f⟩ := Nat.find_spec hex
  have hmin : (surrealValue x).surrealBirthday = Nat.find hex :=
    (heq_of_le d₀ hd₀_f hd₀_b.le) ▸ hd₀_b
  refine ⟨hfit, fun d hdf hdne ↦ ?_⟩
  rw [generation_dali, generation_dali, hmin]
  by_contra hge; exact hdne (heq_of_le d hdf (le_of_not_gt hge))

/-! ### 2. Simon's Extra Option Theorem -/

/-- Adjoining a short left option preserves shortness. -/
instance instIsShortInsertLeft (x l : PGame.{u}) [PGame.IsShort x] [PGame.IsShort l] :
    PGame.IsShort (x.insertLeft l) := by
  rw [PGame.insertLeft_def, PGame.isShort_mk_iff]
  exact ⟨inferInstance, inferInstance,
    fun o ↦ o.casesOn (inferInstanceAs (PGame.IsShort l)) (PGame.IsShort.moveLeft x),
    PGame.IsShort.moveRight x⟩
/-- Adjoining a short right option preserves shortness. -/
instance instIsShortInsertRight (x r : PGame.{u}) [PGame.IsShort x] [PGame.IsShort r] :
    PGame.IsShort (x.insertRight r) := by
  rw [PGame.insertRight_def, PGame.isShort_mk_iff]
  exact ⟨inferInstance, inferInstance, PGame.IsShort.moveLeft x,
    fun o ↦ o.casesOn (inferInstanceAs (PGame.IsShort r)) (PGame.IsShort.moveRight x)⟩
/-- Adjoining a numeric left option `l < x` to a numeric pre-game `x` preserves numericity. -/
theorem isNumeric_insertLeft_of_lt {x l : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric l]
    (hl : l < x) : PGame.IsNumeric (x.insertLeft l) := by
  rw [PGame.insertLeft_def, PGame.isNumeric_mk_iff]
  exact ⟨fun o j ↦ o.casesOn (hl.trans (PGame.IsNumeric.lt_moveRight x j))
    (fun i ↦ PGame.IsNumeric.moveLeft_lt_moveRight x i j),
    fun o ↦ o.casesOn (inferInstanceAs (PGame.IsNumeric l)) (PGame.IsNumeric.moveLeft x),
    PGame.IsNumeric.moveRight x⟩
/-- Adjoining a numeric right option `x < r` to a numeric pre-game `x` preserves numericity. -/
theorem isNumeric_insertRight_of_lt {x r : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric r]
    (hr : x < r) : PGame.IsNumeric (x.insertRight r) := by
  rw [PGame.insertRight_def, PGame.isNumeric_mk_iff]
  exact ⟨fun i o ↦ o.casesOn ((PGame.IsNumeric.moveLeft_lt x i).trans hr)
    (fun j ↦ PGame.IsNumeric.moveLeft_lt_moveRight x i j), PGame.IsNumeric.moveLeft x,
    fun o ↦ o.casesOn (inferInstanceAs (PGame.IsNumeric r)) (PGame.IsNumeric.moveRight x)⟩

/-- Left half of Simon's Extra Option Theorem: if `l < x` are numeric,
`(x.insertLeft l).Equiv x`. -/
theorem insertLeft_equiv_of_lt {x l : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric l]
    (hl : l < x) : (x.insertLeft l).Equiv x :=
  PGame.insertLeft_equiv_of_lf (PGame.IsNumeric.lf_iff_lt.mpr hl)
/-- Right half of Simon's Extra Option Theorem: if `x < r` are numeric,
`x.Equiv (x.insertRight r)`. -/
theorem equiv_insertRight_of_lt {x r : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric r]
    (hr : x < r) : x.Equiv (x.insertRight r) :=
  (PGame.insertRight_equiv_of_lf (PGame.IsNumeric.lf_iff_lt.mpr hr)).symm
/-- Simon's Extra Option Theorem: for numeric `x, l, r` with `l < x < r`,
`(x.insertLeft l).Equiv x` and `x.Equiv (x.insertRight r)`. -/
theorem extra_option_equiv {x l r : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric l]
    [PGame.IsNumeric r] (hl : l < x) (hr : x < r) :
    (x.insertLeft l).Equiv x ∧ x.Equiv (x.insertRight r) :=
  ⟨insertLeft_equiv_of_lt hl, equiv_insertRight_of_lt hr⟩
/-- Form-identity version of Simon's Extra Option Theorem: if `FormIdentical x y` for numeric `x`
and `l < x < r`, then `(y.insertLeft l).Equiv x` and `x.Equiv (y.insertRight r)`. -/
theorem extra_option_equiv_of_formIdentical {x y l r : PGame.{u}} [PGame.IsNumeric x]
    [PGame.IsNumeric l] [PGame.IsNumeric r] (hxy : FormIdentical x y) (hl : l < x) (hr : x < r) :
    (y.insertLeft l).Equiv x ∧ x.Equiv (y.insertRight r) := by
  have _ : PGame.IsNumeric y := hxy.isNumeric_iff.mp inferInstance
  exact ⟨(insertLeft_equiv_of_lt (hl.trans_le hxy.equiv.1)).trans hxy.equiv.symm,
    hxy.equiv.trans (equiv_insertRight_of_lt (hxy.equiv.2.trans_lt hr))⟩

/-! ### 3. One-sided short surreal forms are minimal-magnitude integers -/

/-- A numeric pre-game `x` represents an integer surreal when `Surreal.mk x = (z : Surreal)`. -/
def IsIntegerSurreal (x : PGame.{u}) [PGame.IsNumeric x] : Prop :=
  ∃ z : ℤ, Surreal.mk x = (z : Surreal.{u})
theorem isIntegerSurreal_def (x : PGame.{u}) [PGame.IsNumeric x] :
    IsIntegerSurreal x = (∃ z : ℤ, Surreal.mk x = (z : Surreal.{u})) := by rfl
@[simp, grind =] theorem isIntegerSurreal_iff {x : PGame.{u}} [PGame.IsNumeric x] :
    IsIntegerSurreal x ↔ ∃ z : ℤ, Surreal.mk x = (z : Surreal.{u}) := by rfl
/-- `x` is an integer surreal if and only if `surrealValue x` is an integer cast in `Dyadic`. -/
theorem isIntegerSurreal_iff_surrealValue {x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x] :
    IsIntegerSurreal x ↔ ∃ z : ℤ, (z : Dyadic) = surrealValue x :=
  exists_congr fun _ ↦ by
    rw [← toSurreal_surrealValue, ← Dyadic.toSurreal_intCast, Dyadic.toSurreal_inj, eq_comm]
/-- A short numeric pre-game has integer value if and only if `(surrealValue x).denExp = 0`. -/
theorem isIntegerSurreal_iff_denExp_eq_zero (x : PGame.{u}) [PGame.IsShort x]
    [PGame.IsNumeric x] : IsIntegerSurreal x ↔ (surrealValue x).denExp = 0 := by
  rw [isIntegerSurreal_iff_surrealValue, Dyadic.denExp_eq_zero_iff]

private def singletonLeftForm (a : PGame.{u}) : PGame.{u} :=
  PGame.mk PUnit PEmpty (fun _ ↦ a) PEmpty.elim
private instance (a : PGame.{u}) [PGame.IsShort a] : PGame.IsShort (singletonLeftForm a) :=
  PGame.isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ inferInstance, fun j ↦ j.elim⟩
private instance (a : PGame.{u}) [PGame.IsNumeric a] : PGame.IsNumeric (singletonLeftForm a) :=
  PGame.isNumeric_mk_iff.mpr ⟨fun _ j ↦ j.elim, fun _ ↦ inferInstance, fun j ↦ j.elim⟩
private theorem singletonLeftForm_congr {a b : PGame.{u}} (h : a.Equiv b) :
    (singletonLeftForm a).Equiv (singletonLeftForm b) :=
  ⟨PGame.le_of_forall_lf (fun _ ↦ PGame.lf_of_le_moveLeft (y := singletonLeftForm b)
      (i := PUnit.unit) h.1) (fun j ↦ j.elim),
    PGame.le_of_forall_lf (fun _ ↦ PGame.lf_of_le_moveLeft (y := singletonLeftForm a)
      (i := PUnit.unit) h.2) (fun j ↦ j.elim)⟩
private theorem singletonLeftForm_equiv_of_max {x : PGame.{u}} [IsEmpty x.RightMoves]
    (m : x.LeftMoves) (hmax : ∀ i : x.LeftMoves, x.moveLeft i ≤ x.moveLeft m) :
    (singletonLeftForm (x.moveLeft m)).Equiv x :=
  ⟨PGame.le_of_forall_lf (fun _ ↦ PGame.moveLeft_lf x m) isEmptyElim,
    PGame.le_of_forall_lf (fun i ↦ PGame.lf_of_le_moveLeft
      (y := singletonLeftForm (x.moveLeft m)) (i := PUnit.unit) (hmax i)) (fun j ↦ j.elim)⟩
private theorem formIdentical_insertLeft_comm (a b : PGame.{u}) :
    FormIdentical ((singletonLeftForm b).insertLeft a) ((singletonLeftForm a).insertLeft b) := by
  rw [PGame.insertLeft_def, PGame.insertLeft_def]
  exact FormIdentical.mk (fun o ↦ o.casesOn ⟨some PUnit.unit, .refl a⟩ fun _ ↦ ⟨none, .refl b⟩)
    (fun o ↦ o.casesOn ⟨some PUnit.unit, .refl b⟩ fun _ ↦ ⟨none, .refl a⟩)
    (fun j ↦ j.elim) (fun j ↦ j.elim)
private theorem dyadic_intCast_zero : ((0 : ℤ) : Dyadic) = 0 := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast]; rfl
private theorem dyadic_intCast_neg (z : ℤ) : ((-z : ℤ) : Dyadic) = -(z : Dyadic) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_neg, Dyadic.toRat_intCast,
    Int.cast_neg]

private theorem exists_int_of_isEmpty_rightMoves (x : PGame.{u}) [PGame.IsShort x]
    [PGame.IsNumeric x] (hR : IsEmpty x.RightMoves) :
    ∃ z : ℤ, Surreal.mk x = (z : Surreal.{u}) ∧ surrealValue x = (z : Dyadic) ∧
      (dali (z : Dyadic) : PGame.{u}).Fits x ∧
      ∀ z' : ℤ, (dali (z' : Dyadic) : PGame.{u}).Fits x → z' ≠ z → z.natAbs < z'.natAbs := by
  classical
  have hval_and_min : ∃ z : ℤ, (dali (z : Dyadic) : PGame.{u}).Equiv x ∧
      ∀ z' : ℤ, (dali (z' : Dyadic) : PGame.{u}).Fits x → z' ≠ z → z.natAbs < z'.natAbs := by
    by_cases hL : Nonempty x.LeftMoves
    · let _ : Fintype x.LeftMoves := Fintype.ofFinite x.LeftMoves
      obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ
        (fun i : x.LeftMoves ↦ surrealValue (x.moveLeft i)) (Finset.univ_nonempty_iff.mpr hL)
      let xm : PGame.{u} := x.moveLeft m; let x' : PGame.{u} := singletonLeftForm xm
      have hx' : x'.Equiv x := singletonLeftForm_equiv_of_max m fun i ↦
        surrealValue_le_iff.mp (hm_max i (Finset.mem_univ i))
      let q : Dyadic := surrealValue xm
      by_cases hq0 : q < 0
      · have h0_fits : (dali (0 : Dyadic) : PGame.{u}).Fits x' :=
          PGame.fits_mk_iff.mpr ⟨fun _ ↦ surrealValue_lt_iff.mp (by simpa [q] using hq0),
            fun j ↦ j.elim⟩
        have hval0 : surrealValue x' = 0 := by
          by_contra hne0
          have hg := (surrealValue_fits_and_generation_lt x').2 0 h0_fits (Ne.symm hne0)
          simp at hg
        exact ⟨0, dyadic_intCast_zero ▸ (surrealValue_eq_iff.mp hval0).trans hx',
          fun z' _ hz' ↦ Int.natAbs_pos.mpr hz'⟩
      · have hq_rat : (0 : ℚ) ≤ q.toRat := by
          simpa using (Dyadic.toRat_le_toRat_iff (x := 0) (y := q)).mpr (le_of_not_gt hq0)
        let f : ℤ := ⌊q.toRat⌋; let n : ℕ := f.toNat
        have hn_eq : (n : ℤ) = f := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq_rat)
        let x''' : PGame.{u} := singletonLeftForm (dali (f : Dyadic))
        have hx'''_eq : x''' = dali (((n + 1 : ℕ) : ℤ) : Dyadic) := by
          rw [dali_intCast, Int.toPGame_natCast_succ, ← dali_intCast, hn_eq]; rfl
        have hx'''_x' : x'''.Equiv x' := by
          by_cases hfq : (f : Dyadic) = q
          · exact singletonLeftForm_congr (surrealValue_eq_iff.mp hfq.symm)
          · have hf_lt_q : (f : Dyadic) < q := by
              rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast]
              exact lt_of_le_of_ne (Int.floor_le q.toRat) fun heq ↦
                hfq (Dyadic.toRat_inj.mp (by simpa using heq))
            have hdali_lt_x' : (dali (f : Dyadic) : PGame.{u}) < x' :=
              (show (dali (f : Dyadic) : PGame.{u}) < xm by
                rwa [← surrealValue_lt_iff, surrealValue_dali]).trans
                (PGame.IsNumeric.moveLeft_lt x' PUnit.unit)
            let x'' : PGame.{u} := x'.insertLeft (dali (f : Dyadic))
            have hxm_lt_x''' : xm < x''' := by
              rw [hx'''_eq, ← surrealValue_lt_iff, surrealValue_dali, ← Dyadic.toRat_lt_toRat_iff,
                Dyadic.toRat_intCast, show (((n + 1 : ℕ) : ℤ) : ℚ) = (f : ℚ) + 1 by
                  exact_mod_cast congrArg (· + 1) hn_eq]
              exact Int.lt_floor_add_one q.toRat
            exact ((insertLeft_equiv_of_lt hxm_lt_x''').symm.trans
              (formIdentical_insertLeft_comm xm (dali (f : Dyadic))).equiv).trans
              (insertLeft_equiv_of_lt hdali_lt_x' : x''.Equiv x')
        refine ⟨(n + 1 : ℕ), hx'''_eq ▸ hx'''_x'.trans hx', fun z' hz' _ ↦ ?_⟩
        have hrat_lt : q.toRat < (z' : ℚ) := by
          simpa [Dyadic.toRat_intCast] using
            (Dyadic.toRat_lt_toRat_iff).mpr ((dali_fits_iff.mp hz').1 m)
        have hf_lt_z' : f < z' := by exact_mod_cast (Int.floor_le q.toRat).trans_lt hrat_lt
        omega
    · have hx0 : FormIdentical x 0 := formIdentical_zero_iff.mpr ⟨not_nonempty_iff.mp hL, hR⟩
      exact ⟨0, by rw [dyadic_intCast_zero, dali_zero]; exact hx0.equiv.symm,
        fun z' _ hz' ↦ Int.natAbs_pos.mpr hz'⟩
  obtain ⟨z, heqv, hmin⟩ := hval_and_min
  have hval : surrealValue x = (z : Dyadic) := surrealValue_eq_iff.mpr heqv
  exact ⟨z, by rw [← toSurreal_surrealValue, hval, Dyadic.toSurreal_intCast], hval,
    hval ▸ (surrealValue_fits_and_generation_lt x).1, hmin⟩

private theorem dali_intCast_fits_neg_iff {x : PGame.{u}} (z : ℤ) :
    (dali ((-z : ℤ) : Dyadic) : PGame.{u}).Fits (-x) ↔
      (dali (z : Dyadic) : PGame.{u}).Fits x := by
  rw [PGame.fits_iff, PGame.fits_iff, PGame.forall_leftMoves_neg, PGame.forall_rightMoves_neg,
    dyadic_intCast_neg, dali_neg]
  simp only [PGame.moveLeft_neg, PGame.moveRight_neg, PGame.neg_lt_neg_iff]; exact and_comm

/-- Every short numeric pre-game with an empty left or right move type equals the unique integer
of smallest magnitude satisfying Conway's strict parent-value inequality. -/
theorem existsUnique_int_of_isEmpty_moves (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (h : IsEmpty x.LeftMoves ∨ IsEmpty x.RightMoves) :
    ∃! z : ℤ, Surreal.mk x = (z : Surreal.{u}) ∧ surrealValue x = (z : Dyadic) ∧
      (dali (z : Dyadic) : PGame.{u}).Fits x ∧
      ∀ z' : ℤ, (dali (z' : Dyadic) : PGame.{u}).Fits x → z' ≠ z → z.natAbs < z'.natAbs := by
  refine existsUnique_of_exists_of_unique ?_ fun w z hw hz ↦ by exact_mod_cast hw.1.symm.trans hz.1
  rcases h with hL | hR
  · obtain ⟨w, hmk_n, hval_n, hfits_n, hmin_n⟩ :=
      exists_int_of_isEmpty_rightMoves (-x) (PGame.toRightMovesNeg.isEmpty_congr.mpr hL)
    refine ⟨-w, ?_, ?_, (dali_intCast_fits_neg_iff (-w)).mp (by simpa using hfits_n),
      fun z' hz' hne ↦ ?_⟩
    · rw [Surreal.mk_neg, neg_eq_iff_eq_neg] at hmk_n; simpa [Int.cast_neg] using hmk_n
    · rw [surrealValue_neg, neg_eq_iff_eq_neg] at hval_n; rw [dyadic_intCast_neg, hval_n]
    · simpa [Int.natAbs_neg] using
        hmin_n (-z') ((dali_intCast_fits_neg_iff z').mpr hz') (fun _ ↦ hne (by omega))
  · exact exists_int_of_isEmpty_rightMoves x hR

/-- Every short surreal form with `leftParents x = ∅` or `rightParents x = ∅` equals the unique
integer of smallest magnitude strictly between its left and right parent values. -/
theorem existsUnique_int_of_parents_eq_empty (x : PGame.{u}) [PGame.IsShort x] [PGame.IsNumeric x]
    (h : leftParents x = ∅ ∨ rightParents x = ∅) :
    ∃! z : ℤ, Surreal.mk x = (z : Surreal.{u}) ∧ surrealValue x = (z : Dyadic) ∧
      (dali (z : Dyadic) : PGame.{u}).Fits x ∧
      ∀ z' : ℤ, (dali (z' : Dyadic) : PGame.{u}).Fits x → z' ≠ z → z.natAbs < z'.natAbs := by
  rw [leftParents_eq_empty_iff, rightParents_eq_empty_iff] at h
  exact existsUnique_int_of_isEmpty_moves x h
/-- Every short surreal form with an empty left or right parent set is an integer surreal. -/
theorem isIntegerSurreal_of_parents_eq_empty {x : PGame.{u}} [PGame.IsShort x] [PGame.IsNumeric x]
    (h : leftParents x = ∅ ∨ rightParents x = ∅) : IsIntegerSurreal x := by
  obtain ⟨z, ⟨hz, _, _, _⟩, _⟩ := existsUnique_int_of_parents_eq_empty x h; exact ⟨z, hz⟩

/-! ### 4. Conditional, Poisson–Uniform, and Binomial integer prevalence bounds -/

/-- Total predicate on `PGame.{u}` asserting that `x` is short, numeric, and integer-valued. -/
def IsShortNumericInt (x : PGame.{u}) : Prop :=
  ∃ (_ : PGame.IsShort x) (hn : PGame.IsNumeric x) (z : ℤ), @Surreal.mk x hn = (z : Surreal.{u})
theorem isShortNumericInt_def (x : PGame.{u}) : IsShortNumericInt x =
    (∃ (_ : PGame.IsShort x) (hn : PGame.IsNumeric x) (z : ℤ),
      @Surreal.mk x hn = (z : Surreal.{u})) := by rfl
@[simp, grind =] theorem isShortNumericInt_iff_isIntegerSurreal (x : PGame.{u}) [PGame.IsShort x]
    [PGame.IsNumeric x] : IsShortNumericInt x ↔ IsIntegerSurreal x :=
  ⟨fun ⟨_, _, z, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨inferInstance, inferInstance, z, hz⟩⟩
/-- Splitting short numeric pre-games at `s = 0` always yields a short numeric integer. -/
theorem isShortNumericInt_splitForm_zero {P : List PGame.{u}} (hs : ∀ p ∈ P, PGame.IsShort p)
    (hn : ∀ p ∈ P, PGame.IsNumeric p) : IsShortNumericInt (splitForm P 0) := by
  have _ := isShort_splitForm hs 0; have _ := isNumeric_splitForm_zero hn
  exact (isShortNumericInt_iff_isIntegerSurreal _).mpr
    (isIntegerSurreal_of_parents_eq_empty (Or.inl ((leftParents_eq_empty_iff _).mpr inferInstance)))
/-- Splitting short numeric pre-games at `s = Fin.last P.length` always yields an integer. -/
theorem isShortNumericInt_splitForm_last {P : List PGame.{u}} (hs : ∀ p ∈ P, PGame.IsShort p)
    (hn : ∀ p ∈ P, PGame.IsNumeric p) :
    IsShortNumericInt (splitForm P (Fin.last P.length)) := by
  have _ := isShort_splitForm hs (Fin.last P.length); have _ := isNumeric_splitForm_last hn
  exact (isShortNumericInt_iff_isIntegerSurreal _).mpr
    (isIntegerSurreal_of_parents_eq_empty
      (Or.inr ((rightParents_eq_empty_iff _).mpr inferInstance)))
/-- Tie-safe splitting at `s = 0` always yields a short numeric integer. -/
theorem isShortNumericInt_numericSplitForm_zero {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) :
    IsShortNumericInt (numericSplitForm P 0) := by
  rw [numericSplitForm_zero]; exact isShortNumericInt_splitForm_zero hs hn
/-- Tie-safe splitting at `s = Fin.last P.length` always yields a short numeric integer. -/
theorem isShortNumericInt_numericSplitForm_last {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) :
    IsShortNumericInt (numericSplitForm P (Fin.last P.length)) := by
  rw [numericSplitForm_last]; exact isShortNumericInt_splitForm_last hs hn

/-- Real-valued probability assigned by `p : PMF α` to an event predicate `E : α → Prop`. -/
def pmfEventProb {α : Type*} (p : PMF α) (E : α → Prop) : ℝ :=
  (∑' x : α, if @decide (E x) (Classical.propDecidable _) then p x else 0).toReal
theorem pmfEventProb_def {α : Type*} (p : PMF α) (E : α → Prop) : pmfEventProb p E =
    (∑' x : α, if @decide (E x) (Classical.propDecidable _) then p x else 0).toReal := by rfl
private def pmfEventENNReal {α : Type*} (p : PMF α) (E : α → Prop) : ℝ≥0∞ :=
  ∑' x : α, if @decide (E x) (Classical.propDecidable _) then p x else 0
private theorem pmfEventProb_eq {α : Type*} (p : PMF α) (E : α → Prop) :
    pmfEventProb p E = (pmfEventENNReal p E).toReal := rfl
private theorem pmfEventENNReal_le_one {α : Type*} (p : PMF α) (E : α → Prop) :
    pmfEventENNReal p E ≤ 1 :=
  (tsum_le_tsum fun _ ↦ by split_ifs <;> [exact le_rfl; exact zero_le]).trans_eq p.tsum_coe
private theorem pmfEventENNReal_ne_top {α : Type*} (p : PMF α) (E : α → Prop) :
    pmfEventENNReal p E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfEventENNReal_le_one p E)
/-- Event probabilities of a `PMF` are at most `1`. -/
theorem pmfEventProb_le_one {α : Type*} (p : PMF α) (E : α → Prop) : pmfEventProb p E ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (pmfEventENNReal_le_one p E)
/-- On a `Fintype`, `pmfEventProb` equals the finite sum of `(p x).toReal` over outcomes in `E`. -/
theorem pmfEventProb_fintype {α : Type*} [Fintype α] (p : PMF α) (E : α → Prop) :
    pmfEventProb p E =
      ∑ x : α, if @decide (E x) (Classical.propDecidable _) then (p x).toReal else 0 := by
  rw [pmfEventProb_def, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact p.apply_ne_top x; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private theorem pmfEventENNReal_map {α β : Type*} (p : PMF α) (g : α → β) (E : β → Prop) :
    pmfEventENNReal (p.map g) E = pmfEventENNReal p (fun x ↦ E (g x)) := by
  classical
  unfold pmfEventENNReal; simp_rw [PMF.map_apply]
  have h1 : (fun y : β ↦ if @decide (E y) (Classical.propDecidable _) = true then
        ∑' a : α, if y = g a then p a else 0 else 0) = fun y : β ↦ ∑' a : α, if y = g a then
        (if @decide (E y) (Classical.propDecidable _) = true then p a else 0) else 0 := by
    ext y; split_ifs
    · refine tsum_congr fun _ ↦ ?_; split_ifs <;> rfl
    · symm; exact tsum_eq_zero_iff.mpr fun _ ↦ by split_ifs <;> rfl
  rw [h1, tsum_comm]; exact tsum_congr fun a ↦ tsum_ite_eq (g a)
    (fun y ↦ if @decide (E y) (Classical.propDecidable _) = true then p a else 0)
private theorem pmfEventENNReal_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (E : β → Prop) :
    pmfEventENNReal (p.bind f) E = ∑' a : α, p a * pmfEventENNReal (f a) E := by
  unfold pmfEventENNReal; simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [← tsum_comm]; exact tsum_congr fun _ ↦ by split_ifs <;> simp
/-- Probability that `Ds np` draws an extreme split `s = 0` or `s = Fin.last np`. -/
def extremeSplitProb (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) : ℝ :=
  (∑ s : Fin (np + 1), if s = 0 ∨ s = Fin.last np then Ds np s else 0).toReal
theorem extremeSplitProb_def (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) :
    extremeSplitProb Ds np =
      (∑ s : Fin (np + 1), if s = 0 ∨ s = Fin.last np then Ds np s else 0).toReal := by rfl
private def extremeSplitENNReal (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) : ℝ≥0∞ :=
  ∑ s : Fin (np + 1), if s = 0 ∨ s = Fin.last np then Ds np s else 0
private theorem extremeSplitProb_eq (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) :
    extremeSplitProb Ds np = (extremeSplitENNReal Ds np).toReal := rfl
private theorem extremeSplitENNReal_le_one (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) :
    extremeSplitENNReal Ds np ≤ 1 := by
  have h1 := (Ds np).tsum_coe; rw [tsum_fintype] at h1
  exact (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact zero_le]).trans_eq h1
private theorem ofReal_extremeSplitProb (Ds : (np : ℕ) → PMF (Fin (np + 1))) (np : ℕ) :
    ENNReal.ofReal (extremeSplitProb Ds np) = extremeSplitENNReal Ds np :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (extremeSplitENNReal_le_one Ds np))
/-- When `np ≤ 1`, every split index is extreme, so `extremeSplitProb Ds np = 1`. -/
theorem extremeSplitProb_eq_one_of_le_one (Ds : (np : ℕ) → PMF (Fin (np + 1))) {np : ℕ}
    (hnp : np ≤ 1) : extremeSplitProb Ds np = 1 := by
  have hall : ∀ s : Fin (np + 1), s = 0 ∨ s = Fin.last np := fun s ↦
    if hs0 : s.val = 0 then Or.inl (Fin.ext hs0) else Or.inr (Fin.ext (by simp; omega))
  have h1 := (Ds np).tsum_coe; rw [tsum_fintype] at h1
  have hsum : extremeSplitENNReal Ds np = 1 :=
    (Finset.sum_congr rfl fun s _ ↦ by simp only [hall s, ↓reduceIte]).trans h1
  rw [extremeSplitProb_eq, hsum, ENNReal.toReal_one]
private theorem extremeSplitENNReal_eq_add_of_one_le (Ds : (np : ℕ) → PMF (Fin (np + 1))) {np : ℕ}
    (hnp : 1 ≤ np) : extremeSplitENNReal Ds np = Ds np 0 + Ds np (Fin.last np) := by
  classical
  have hne : (0 : Fin (np + 1)) ≠ Fin.last np := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  unfold extremeSplitENNReal; rw [← Finset.sum_filter, show (Finset.univ.filter
    fun s : Fin (np + 1) ↦ s = 0 ∨ s = Fin.last np) = {0, Fin.last np} by ext s; simp,
    Finset.sum_pair hne]
/-- Under `uniformSplitPMF`, `extremeSplitProb` equals `2 / (np + 1)` for all `1 ≤ np`. -/
theorem extremeSplitProb_uniformSplitPMF {np : ℕ} (hnp : 1 ≤ np) :
    extremeSplitProb uniformSplitPMF np = 2 / (np + 1 : ℝ) := by
  rw [extremeSplitProb_eq, extremeSplitENNReal_eq_add_of_one_le uniformSplitPMF hnp,
    uniformSplitPMF_apply, uniformSplitPMF_apply,
    ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by positivity))
      (ENNReal.inv_ne_top.mpr (by positivity)), ENNReal.toReal_inv,
    show (((np + 1 : ℕ) : ℝ≥0∞)).toReal = (np + 1 : ℝ) by norm_cast]
  ring
/-- Under `binomialSplitPMF`, `extremeSplitProb` equals `2 / 2 ^ np` for all `1 ≤ np`. -/
theorem extremeSplitProb_binomialSplitPMF {np : ℕ} (hnp : 1 ≤ np) :
    extremeSplitProb binomialSplitPMF np = 2 / (2 : ℝ) ^ np := by
  rw [extremeSplitProb_eq, extremeSplitENNReal_eq_add_of_one_le binomialSplitPMF hnp,
    binomialSplitPMF_apply, binomialSplitPMF_apply]
  simp only [Fin.val_zero, Fin.val_last, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    mul_one]
  have hnt : ((2 : ℝ≥0∞) ^ np)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (pow_ne_zero np (by norm_num))
  rw [ENNReal.toReal_add hnt hnt, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring
private theorem add_one_lt_two_pow : ∀ {n : ℕ}, 2 ≤ n → n + 1 < 2 ^ n
  | 2, _ => by decide
  | n + 3, _ => by
    have _ := add_one_lt_two_pow (n := n + 2) (by omega)
    have _ : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by ring
    omega
/-- For all `np ≥ 2`, Binomial splitting has strictly smaller extreme-split probability than
Uniform splitting: `2 / 2 ^ np < 2 / (np + 1)`. -/
theorem extremeSplitProb_binomialSplitPMF_lt_uniformSplitPMF {np : ℕ} (hnp : 2 ≤ np) :
    extremeSplitProb binomialSplitPMF np < extremeSplitProb uniformSplitPMF np := by
  rw [extremeSplitProb_binomialSplitPMF (by omega), extremeSplitProb_uniformSplitPMF (by omega)]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by exact_mod_cast add_one_lt_two_pow hnp)
private theorem extremeSplitENNReal_le_pmfEventENNReal (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {np : ℕ} {f : Fin (np + 1) → PGame.{u}} (h0 : IsShortNumericInt (f 0))
    (hL : IsShortNumericInt (f (Fin.last np))) :
    extremeSplitENNReal Ds np ≤ pmfEventENNReal (Ds np) (fun s ↦ IsShortNumericInt (f s)) := by
  unfold extremeSplitENNReal pmfEventENNReal; rw [tsum_fintype]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s = 0 ∨ s = Fin.last np
  · rcases hs with rfl | rfl <;> [simp [h0]; simp [hL]]
  · simp [hs]
private theorem sum_uniform_eq_one_of_extreme {np : ℕ} {f : Fin (np + 1) → PGame.{u}}
    (h0 : IsShortNumericInt (f 0)) (hL : IsShortNumericInt (f (Fin.last np))) (hnp : np ≤ 1) :
    (∑ s : Fin (np + 1), if @decide (IsShortNumericInt (f s)) (Classical.propDecidable _)
      then (uniformSplitPMF np s).toReal else 0) = 1 := by
  rw [← pmfEventProb_fintype]; refine le_antisymm (pmfEventProb_le_one _ _) ?_
  rw [← extremeSplitProb_eq_one_of_le_one uniformSplitPMF hnp, extremeSplitProb_eq, pmfEventProb_eq]
  exact ENNReal.toReal_mono (pmfEventENNReal_ne_top _ _)
    (extremeSplitENNReal_le_pmfEventENNReal uniformSplitPMF h0 hL)
private theorem two_div_le_sum_uniform_of_extreme {np : ℕ} {f : Fin (np + 1) → PGame.{u}}
    (h0 : IsShortNumericInt (f 0)) (hL : IsShortNumericInt (f (Fin.last np))) (hnp : 1 ≤ np) :
    2 / (np + 1 : ℝ) ≤ ∑ s : Fin (np + 1),
      if @decide (IsShortNumericInt (f s)) (Classical.propDecidable _)
      then (uniformSplitPMF np s).toReal else 0 := by
  rw [← extremeSplitProb_uniformSplitPMF hnp, ← pmfEventProb_fintype, extremeSplitProb_eq,
    pmfEventProb_eq]
  exact ENNReal.toReal_mono (pmfEventENNReal_ne_top _ _)
    (extremeSplitENNReal_le_pmfEventENNReal uniformSplitPMF h0 hL)
/-- Conditional Uniform integer probability equals `1` when `P.length ≤ 1` under `splitForm`. -/
theorem sum_uniformSplitPMF_isShortNumericInt_eq_one {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) (hP : P.length ≤ 1) :
    (∑ s : Fin (P.length + 1), if @decide (IsShortNumericInt (splitForm P s))
      (Classical.propDecidable _) then (uniformSplitPMF P.length s).toReal else 0) = 1 :=
  sum_uniform_eq_one_of_extreme (isShortNumericInt_splitForm_zero hs hn)
    (isShortNumericInt_splitForm_last hs hn) hP
/-- Conditional Uniform integer probability equals `1` when `P.length ≤ 1` (`numericSplitForm`). -/
theorem sum_uniformSplitPMF_numericSplitForm_eq_one {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) (hP : P.length ≤ 1) :
    (∑ s : Fin (P.length + 1), if @decide (IsShortNumericInt (numericSplitForm P s))
      (Classical.propDecidable _) then (uniformSplitPMF P.length s).toReal else 0) = 1 :=
  sum_uniform_eq_one_of_extreme (isShortNumericInt_numericSplitForm_zero hs hn)
    (isShortNumericInt_numericSplitForm_last hs hn) hP
/-- Conditional Uniform integer probability is `≥ 2 / (P.length + 1)` for `1 ≤ P.length`. -/
theorem two_div_le_sum_uniformSplitPMF_isShortNumericInt {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) (hP : 1 ≤ P.length) :
    2 / (P.length + 1 : ℝ) ≤ ∑ s : Fin (P.length + 1),
      if @decide (IsShortNumericInt (splitForm P s)) (Classical.propDecidable _)
      then (uniformSplitPMF P.length s).toReal else 0 :=
  two_div_le_sum_uniform_of_extreme (isShortNumericInt_splitForm_zero hs hn)
    (isShortNumericInt_splitForm_last hs hn) hP
/-- Tie-safe conditional Uniform integer probability is `≥ 2 / (P.length + 1)` for
`1 ≤ P.length`. -/
theorem two_div_le_sum_uniformSplitPMF_numericSplitForm {P : List PGame.{u}}
    (hs : ∀ p ∈ P, PGame.IsShort p) (hn : ∀ p ∈ P, PGame.IsNumeric p) (hP : 1 ≤ P.length) :
    2 / (P.length + 1 : ℝ) ≤ ∑ s : Fin (P.length + 1),
      if @decide (IsShortNumericInt (numericSplitForm P s)) (Classical.propDecidable _)
      then (uniformSplitPMF P.length s).toReal else 0 :=
  two_div_le_sum_uniform_of_extreme (isShortNumericInt_numericSplitForm_zero hs hn)
    (isShortNumericInt_numericSplitForm_last hs hn) hP
/-- Expected extreme-split probability averaged over parent-count `Dp` and split family `Ds`. -/
def expectedExtremeSplitProb (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1))) : ℝ :=
  (∑' np : ℕ, Dp np *
    (∑ s : Fin (np + 1), if s = 0 ∨ s = Fin.last np then Ds np s else 0)).toReal
theorem expectedExtremeSplitProb_def (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1))) :
    expectedExtremeSplitProb Dp Ds = (∑' np : ℕ, Dp np *
      (∑ s : Fin (np + 1), if s = 0 ∨ s = Fin.last np then Ds np s else 0)).toReal := by rfl
private theorem expectedExtremeSplitProb_eq (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1))) :
    expectedExtremeSplitProb Dp Ds = (∑' np : ℕ, Dp np * extremeSplitENNReal Ds np).toReal := rfl
private theorem expectedExtremeSplitProb_le_splitFn
    (splitFn : (P : List PGame.{u}) → Fin (P.length + 1) → PGame.{u})
    (h0 : ∀ {P : List PGame.{u}}, (∀ p ∈ P, PGame.IsShort p) → (∀ p ∈ P, PGame.IsNumeric p) →
      IsShortNumericInt (splitFn P 0))
    (hL : ∀ {P : List PGame.{u}}, (∀ p ∈ P, PGame.IsShort p) → (∀ p ∈ P, PGame.IsNumeric p) →
      IsShortNumericInt (splitFn P (Fin.last P.length)))
    (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}}
    (hCS : ∀ x ∈ C, PGame.IsShort x) (hCN : ∀ x ∈ C, PGame.IsNumeric x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    expectedExtremeSplitProb Dp Ds ≤
      pmfEventProb (Dp.bind fun np ↦ (iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
        (Ds np).map fun s ↦ splitFn (sortParentVec v)
          (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) IsShortNumericInt := by
  rw [expectedExtremeSplitProb_eq, pmfEventProb_eq]
  refine ENNReal.toReal_mono (pmfEventENNReal_ne_top _ _) ?_
  rw [pmfEventENNReal_bind]; refine tsum_le_tsum fun np ↦ ?_
  rw [pmfEventENNReal_bind]; refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← one_mul (extremeSplitENNReal Ds np), ← (iidVecPMF (parentDrawPMF C w hw) np).tsum_coe,
    ← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun v ↦ ?_
  by_cases hv0 : iidVecPMF (parentDrawPMF C w hw) np v = 0
  · simp [hv0]
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hvC : ∀ i : Fin np, v i ∈ C := fun i ↦ by
      obtain ⟨idx, hidx, _⟩ := mem_support_parentDrawPMF_iff.mp
        (mem_support_iidVecPMF_iff.mp ((PMF.mem_support_iff _ _).mpr hv0) i)
      exact hidx ▸ List.getElem_mem _
    have hPS : ∀ p ∈ sortParentVec v, PGame.IsShort p := fun _ hp ↦
      let ⟨i, hi⟩ := mem_sortParentVec_iff.mp hp; hi ▸ hCS _ (hvC i)
    have hPN : ∀ p ∈ sortParentVec v, PGame.IsNumeric p := fun _ hp ↦
      let ⟨i, hi⟩ := mem_sortParentVec_iff.mp hp; hi ▸ hCN _ (hvC i)
    rw [pmfEventENNReal_map]
    refine extremeSplitENNReal_le_pmfEventENNReal Ds (by simpa using h0 hPS hPN) ?_
    have hc : (Fin.last np).cast ((congrArg (· + 1) (length_sortParentVec v)).symm) =
        Fin.last (sortParentVec v).length := by apply Fin.ext; simp
    rw [hc]; exact hL hPS hPN
private theorem hasSum_poisson_extreme_uniform {lam : ℝ≥0} (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) *
      extremeSplitProb uniformSplitPMF n)
      (2 / (lam : ℝ) * (1 - Real.exp (-(lam : ℝ))) - Real.exp (-(lam : ℝ))) := by
  have hr : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  let p : ℕ → ℝ := fun n ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)
  have hp : HasSum (fun n ↦ p (n + 1)) (1 - Real.exp (-(lam : ℝ))) := by
    simpa [p, Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (ProbabilityTheory.hasSum_one_poissonMeasure lam)
  refine ((hp.mul_left (2 / (lam : ℝ))).sub
    (hasSum_ite_eq 0 (Real.exp (-(lam : ℝ))))).congr_fun fun n ↦ ?_
  rcases n with _ | k
  · rw [extremeSplitProb_eq_one_of_le_one uniformSplitPMF (Nat.zero_le 1)]
    simp only [p, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    field_simp [hr.ne']; ring
  · rw [extremeSplitProb_uniformSplitPMF (Nat.succ_pos k)]
    simp only [p, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hr.ne', hfac, (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]; push_cast; ring
private theorem hasSum_poisson_extreme_binomial (lam : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) *
      extremeSplitProb binomialSplitPMF n)
      (2 * Real.exp (-(lam : ℝ) / 2) - Real.exp (-(lam : ℝ))) := by
  let q : ℕ → ℝ := fun n ↦ Real.exp (-((lam : ℝ) / 2)) * ((lam : ℝ) / 2) ^ n / (n.factorial : ℝ)
  have hq : HasSum q 1 := by
    simpa [q, NNReal.coe_div] using ProbabilityTheory.hasSum_one_poissonMeasure (lam / 2)
  have hexp : Real.exp (-((lam : ℝ) / 2)) * Real.exp (-((lam : ℝ) / 2)) =
      Real.exp (-(lam : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hscaled : HasSum (fun n ↦ 2 * Real.exp (-((lam : ℝ) / 2)) * q n)
      (2 * Real.exp (-(lam : ℝ) / 2)) := by
    simpa [neg_div, mul_one] using hq.mul_left (2 * Real.exp (-((lam : ℝ) / 2)))
  refine (hscaled.sub (hasSum_ite_eq 0 (Real.exp (-(lam : ℝ))))).congr_fun fun n ↦ ?_
  rcases n with _ | k
  · rw [extremeSplitProb_eq_one_of_le_one binomialSplitPMF (Nat.zero_le 1)]; symm
    simp only [q, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [mul_assoc, hexp]; ring
  · rw [extremeSplitProb_binomialSplitPMF (Nat.succ_pos k)]; symm
    simp only [q, Nat.succ_ne_zero, ↓reduceIte, sub_zero, div_pow]
    have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hfac : (((k + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    rw [show 2 * Real.exp (-((lam : ℝ) / 2)) * (Real.exp (-((lam : ℝ) / 2)) *
        ((lam : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) =
      (Real.exp (-((lam : ℝ) / 2)) * Real.exp (-((lam : ℝ) / 2))) * (lam : ℝ) ^ (k + 1) /
        ((k + 1).factorial : ℝ) * (2 / (2 : ℝ) ^ (k + 1)) by field_simp [h2, hfac], hexp]
private theorem expectedExtremeSplitProb_poisson_of_hasSum {lam : ℝ≥0}
    {Ds : (np : ℕ) → PMF (Fin (np + 1))} {S : ℝ}
    (hS : HasSum (fun n : ℕ ↦
      (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) * extremeSplitProb Ds n) S) :
    expectedExtremeSplitProb (poissonParentPMF lam) Ds = S := by
  let f : ℕ → ℝ := fun n ↦
    (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) * extremeSplitProb Ds n
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hterm : (fun np : ℕ ↦ poissonParentPMF lam np * extremeSplitENNReal Ds np) =
      fun np : ℕ ↦ ENNReal.ofReal (f np) := funext fun np ↦ by
    rw [poissonParentPMF_apply, ← ofReal_extremeSplitProb, ← ENNReal.ofReal_mul (by positivity)]
  rw [expectedExtremeSplitProb_eq, hterm, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hS.summable,
    hS.tsum_eq, ENNReal.toReal_ofReal (hS.nonneg hf_nn)]
/-- Closed-form Poisson–Uniform extreme-split probability `(2 / λ)(1 - e^{-λ}) - e^{-λ}`. -/
theorem expectedExtremeSplitProb_poisson_uniform {lam : ℝ≥0} (hlam : 0 < lam) :
    expectedExtremeSplitProb (poissonParentPMF lam) uniformSplitPMF =
      2 / (lam : ℝ) * (1 - Real.exp (-(lam : ℝ))) - Real.exp (-(lam : ℝ)) :=
  expectedExtremeSplitProb_poisson_of_hasSum (hasSum_poisson_extreme_uniform hlam)
/-- Closed-form Poisson–Binomial extreme-split probability `2 e^{-λ / 2} - e^{-λ}`. -/
theorem expectedExtremeSplitProb_poisson_binomial (lam : ℝ≥0) :
    expectedExtremeSplitProb (poissonParentPMF lam) binomialSplitPMF =
      2 * Real.exp (-(lam : ℝ) / 2) - Real.exp (-(lam : ℝ)) :=
  expectedExtremeSplitProb_poisson_of_hasSum (hasSum_poisson_extreme_binomial lam)
/-- Unconditional Poisson–Uniform integer lower bound `(2 / λ)(1 - e^{-λ}) - e^{-λ}` for
`offspringPMF`. -/
theorem poisson_uniform_int_prob_ge {lam : ℝ≥0} (hlam : 0 < lam) {C : List PGame.{u}}
    (hCS : ∀ x ∈ C, PGame.IsShort x) (hCN : ∀ x ∈ C, PGame.IsNumeric x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    2 / (lam : ℝ) * (1 - Real.exp (-(lam : ℝ))) - Real.exp (-(lam : ℝ)) ≤
      pmfEventProb (offspringPMF (poissonParentPMF lam) uniformSplitPMF C w hw)
        IsShortNumericInt := by
  rw [← expectedExtremeSplitProb_poisson_uniform hlam, offspringPMF_def]
  exact expectedExtremeSplitProb_le_splitFn splitForm isShortNumericInt_splitForm_zero
    isShortNumericInt_splitForm_last _ _ hCS hCN w hw
/-- Unconditional Poisson–Uniform integer lower bound `(2 / λ)(1 - e^{-λ}) - e^{-λ}` for
`numericOffspringPMF`. -/
theorem poisson_uniform_numericOffspring_int_prob_ge {lam : ℝ≥0} (hlam : 0 < lam)
    {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x) (hCN : ∀ x ∈ C, PGame.IsNumeric x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    2 / (lam : ℝ) * (1 - Real.exp (-(lam : ℝ))) - Real.exp (-(lam : ℝ)) ≤
      pmfEventProb (numericOffspringPMF (poissonParentPMF lam) uniformSplitPMF C w hw)
        IsShortNumericInt := by
  rw [← expectedExtremeSplitProb_poisson_uniform hlam, numericOffspringPMF_def]
  exact expectedExtremeSplitProb_le_splitFn numericSplitForm
    isShortNumericInt_numericSplitForm_zero isShortNumericInt_numericSplitForm_last _ _ hCS hCN w hw
/-- For every `0 < lam`, symmetric Binomial splitting strictly reduces the Poisson-averaged
extreme-split integer rate compared to Uniform splitting. -/
theorem expectedExtremeSplitProb_poisson_binomial_lt_uniform {lam : ℝ≥0} (hlam : 0 < lam) :
    expectedExtremeSplitProb (poissonParentPMF lam) binomialSplitPMF <
      expectedExtremeSplitProb (poissonParentPMF lam) uniformSplitPMF := by
  have hu := hasSum_poisson_extreme_uniform hlam; have hb := hasSum_poisson_extreme_binomial lam
  rw [expectedExtremeSplitProb_poisson_uniform hlam, expectedExtremeSplitProb_poisson_binomial lam]
  let wt : ℕ → ℝ := fun n ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)
  have hnn : ∀ n, 0 ≤ wt n * extremeSplitProb uniformSplitPMF n -
      wt n * extremeSplitProb binomialSplitPMF n := fun n ↦ by
    rw [← mul_sub]; refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rcases lt_or_ge n 2 with hn | hn
    · rw [extremeSplitProb_eq_one_of_le_one uniformSplitPMF (by omega),
        extremeSplitProb_eq_one_of_le_one binomialSplitPMF (by omega)]
    · exact (extremeSplitProb_binomialSplitPMF_lt_uniformSplitPMF hn).le
  have _ : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hpos2 : 0 < wt 2 * extremeSplitProb uniformSplitPMF 2 -
      wt 2 * extremeSplitProb binomialSplitPMF 2 := by
    rw [← mul_sub]
    exact mul_pos (by positivity)
      (sub_pos.mpr (extremeSplitProb_binomialSplitPMF_lt_uniformSplitPMF (le_refl 2)))
  have hle_sum := sum_le_hasSum ({2} : Finset ℕ) (fun n _ ↦ hnn n) (hu.sub hb)
  rw [Finset.sum_singleton] at hle_sum; linarith
/-- Explicit closed-form strict inequality between the Poisson–Binomial and Poisson–Uniform
extreme-split rates for every `0 < lam`. -/
theorem poisson_binomial_extreme_rate_lt_uniform {lam : ℝ≥0} (hlam : 0 < lam) :
    2 * Real.exp (-(lam : ℝ) / 2) - Real.exp (-(lam : ℝ)) <
      2 / (lam : ℝ) * (1 - Real.exp (-(lam : ℝ))) - Real.exp (-(lam : ℝ)) := by
  simpa only [expectedExtremeSplitProb_poisson_binomial,
    expectedExtremeSplitProb_poisson_uniform hlam] using
    expectedExtremeSplitProb_poisson_binomial_lt_uniform hlam

end Papers.arxiv_2504_07152
