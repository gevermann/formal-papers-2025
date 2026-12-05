module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lexicographic Real Vector Space `Lex5` and Uniform Mixed Fourier–Motzkin Projection

This module defines the 5-component lexicographically ordered real vector space `Lex5` (`ℝ^5_lex`,
modeling asymptotic expansions in `(λⱼ, λᵢ, 1, εᵢ, εⱼ)`) and proves uniform mixed strict/non-strict
Fourier–Motzkin projection over any densely ordered `ℝ`-vector space `V` (instantiated for both `ℝ`
and `Lex5`), built directly on `Matrix.FourierMotzkin.combination` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2511_05323.Lex5`: Five-component real vector ordered lexicographically.
* `Papers.arxiv_2511_05323.DenseOrderedRealSpace`: Typeclass of densely ordered `ℝ`-vector
  spaces (instantiated for `ℝ` and `Lex5`).
* `Papers.arxiv_2511_05323.MixedLe`: Unified strict/non-strict comparison (`<` vs `≤`).

## Main results

* `Papers.arxiv_2511_05323.fm_exists_projection_mixed`: Multi-variable uniform mixed `≤`/`<`
  Fourier–Motzkin projection valid simultaneously over `ℝ` and `Lex5`.
-/

public section

namespace Papers.arxiv_2511_05323

/-! ### Densely Ordered Real Vector Space `Lex5` (`ℝ^5` with Lexicographic Order) -/

/-- Five-component real vector ordered lexicographically, representing the asymptotic expansion
`(λⱼ, λᵢ, 1, εᵢ, εⱼ)`. -/
@[ext]
structure Lex5 where
  /-- Leading `λⱼ` coefficient. -/
  x1 : ℝ
  /-- Second `λᵢ` coefficient. -/
  x2 : ℝ
  /-- Constant `1` coefficient. -/
  x3 : ℝ
  /-- Fourth `εᵢ` coefficient. -/
  x4 : ℝ
  /-- Fifth `εⱼ` coefficient. -/
  x5 : ℝ

/-- Zero element of `Lex5`. -/
def Lex5.zero : Lex5 := ⟨0, 0, 0, 0, 0⟩
/-- Componentwise addition on `Lex5`. -/
def Lex5.add (u v : Lex5) : Lex5 :=
  ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4, u.x5 + v.x5⟩
/-- Componentwise negation on `Lex5`. -/
def Lex5.neg (u : Lex5) : Lex5 := ⟨-u.x1, -u.x2, -u.x3, -u.x4, -u.x5⟩
/-- Componentwise subtraction on `Lex5`. -/
def Lex5.sub (u v : Lex5) : Lex5 :=
  ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4, u.x5 - v.x5⟩
/-- Componentwise real scalar multiplication on `Lex5`. -/
def Lex5.smul (c : ℝ) (u : Lex5) : Lex5 :=
  ⟨c * u.x1, c * u.x2, c * u.x3, c * u.x4, c * u.x5⟩

instance instZeroLex5 : Zero Lex5 := ⟨Lex5.zero⟩
instance instAddLex5 : Add Lex5 := ⟨Lex5.add⟩
instance instNegLex5 : Neg Lex5 := ⟨Lex5.neg⟩
instance instSubLex5 : Sub Lex5 := ⟨Lex5.sub⟩
instance instSMulRealLex5 : SMul ℝ Lex5 := ⟨Lex5.smul⟩

@[simp] theorem Lex5.zero_x1 : (0 : Lex5).x1 = 0 := by rfl
@[simp] theorem Lex5.zero_x2 : (0 : Lex5).x2 = 0 := by rfl
@[simp] theorem Lex5.zero_x3 : (0 : Lex5).x3 = 0 := by rfl
@[simp] theorem Lex5.zero_x4 : (0 : Lex5).x4 = 0 := by rfl
@[simp] theorem Lex5.zero_x5 : (0 : Lex5).x5 = 0 := by rfl

@[simp] theorem Lex5.add_x1 (u v : Lex5) : (u + v).x1 = u.x1 + v.x1 := by rfl
@[simp] theorem Lex5.add_x2 (u v : Lex5) : (u + v).x2 = u.x2 + v.x2 := by rfl
@[simp] theorem Lex5.add_x3 (u v : Lex5) : (u + v).x3 = u.x3 + v.x3 := by rfl
@[simp] theorem Lex5.add_x4 (u v : Lex5) : (u + v).x4 = u.x4 + v.x4 := by rfl
@[simp] theorem Lex5.add_x5 (u v : Lex5) : (u + v).x5 = u.x5 + v.x5 := by rfl

@[simp] theorem Lex5.neg_x1 (u : Lex5) : (-u).x1 = -u.x1 := by rfl
@[simp] theorem Lex5.neg_x2 (u : Lex5) : (-u).x2 = -u.x2 := by rfl
@[simp] theorem Lex5.neg_x3 (u : Lex5) : (-u).x3 = -u.x3 := by rfl
@[simp] theorem Lex5.neg_x4 (u : Lex5) : (-u).x4 = -u.x4 := by rfl
@[simp] theorem Lex5.neg_x5 (u : Lex5) : (-u).x5 = -u.x5 := by rfl

@[simp] theorem Lex5.sub_x1 (u v : Lex5) : (u - v).x1 = u.x1 - v.x1 := by rfl
@[simp] theorem Lex5.sub_x2 (u v : Lex5) : (u - v).x2 = u.x2 - v.x2 := by rfl
@[simp] theorem Lex5.sub_x3 (u v : Lex5) : (u - v).x3 = u.x3 - v.x3 := by rfl
@[simp] theorem Lex5.sub_x4 (u v : Lex5) : (u - v).x4 = u.x4 - v.x4 := by rfl
@[simp] theorem Lex5.sub_x5 (u v : Lex5) : (u - v).x5 = u.x5 - v.x5 := by rfl

@[simp] theorem Lex5.smul_x1 (c : ℝ) (u : Lex5) : (c • u).x1 = c * u.x1 := by rfl
@[simp] theorem Lex5.smul_x2 (c : ℝ) (u : Lex5) : (c • u).x2 = c * u.x2 := by rfl
@[simp] theorem Lex5.smul_x3 (c : ℝ) (u : Lex5) : (c • u).x3 = c * u.x3 := by rfl
@[simp] theorem Lex5.smul_x4 (c : ℝ) (u : Lex5) : (c • u).x4 = c * u.x4 := by rfl
@[simp] theorem Lex5.smul_x5 (c : ℝ) (u : Lex5) : (c • u).x5 = c * u.x5 := by rfl

instance instAddCommGroupLex5 : AddCommGroup Lex5 where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp only [Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4,
    Lex5.add_x5] <;> ring
  zero_add a := by ext <;> simp only [Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4,
    Lex5.add_x5, Lex5.zero_x1, Lex5.zero_x2, Lex5.zero_x3, Lex5.zero_x4, Lex5.zero_x5] <;> ring
  add_zero a := by ext <;> simp only [Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4,
    Lex5.add_x5, Lex5.zero_x1, Lex5.zero_x2, Lex5.zero_x3, Lex5.zero_x4, Lex5.zero_x5] <;> ring
  neg_add_cancel a := by ext <;> simp only [Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4,
    Lex5.add_x5, Lex5.neg_x1, Lex5.neg_x2, Lex5.neg_x3, Lex5.neg_x4, Lex5.neg_x5,
    Lex5.zero_x1, Lex5.zero_x2, Lex5.zero_x3, Lex5.zero_x4, Lex5.zero_x5] <;> ring
  sub_eq_add_neg a b := by ext <;> simp only [Lex5.sub_x1, Lex5.sub_x2, Lex5.sub_x3, Lex5.sub_x4,
    Lex5.sub_x5, Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4, Lex5.add_x5,
    Lex5.neg_x1, Lex5.neg_x2, Lex5.neg_x3, Lex5.neg_x4, Lex5.neg_x5] <;> ring
  add_comm a b := by ext <;> simp only [Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4,
    Lex5.add_x5] <;> ring

instance instModuleRealLex5 : Module ℝ Lex5 where
  smul := (· • ·)
  one_smul a := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5, one_mul]
  mul_smul c d a := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5] <;> ring
  smul_zero c := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5, Lex5.zero_x1, Lex5.zero_x2, Lex5.zero_x3, Lex5.zero_x4, Lex5.zero_x5, mul_zero]
  smul_add c a b := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5, Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4, Lex5.add_x5] <;> ring
  add_smul c d a := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5, Lex5.add_x1, Lex5.add_x2, Lex5.add_x3, Lex5.add_x4, Lex5.add_x5] <;> ring
  zero_smul a := by ext <;> simp only [Lex5.smul_x1, Lex5.smul_x2, Lex5.smul_x3, Lex5.smul_x4,
    Lex5.smul_x5, Lex5.zero_x1, Lex5.zero_x2, Lex5.zero_x3, Lex5.zero_x4, Lex5.zero_x5, zero_mul]

@[simp] theorem Lex5.sum_x1 {ι : Type*} (s : Finset ι) (f : ι → Lex5) :
    (∑ i ∈ s, f i).x1 = ∑ i ∈ s, (f i).x1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem Lex5.sum_x2 {ι : Type*} (s : Finset ι) (f : ι → Lex5) :
    (∑ i ∈ s, f i).x2 = ∑ i ∈ s, (f i).x2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem Lex5.sum_x3 {ι : Type*} (s : Finset ι) (f : ι → Lex5) :
    (∑ i ∈ s, f i).x3 = ∑ i ∈ s, (f i).x3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem Lex5.sum_x4 {ι : Type*} (s : Finset ι) (f : ι → Lex5) :
    (∑ i ∈ s, f i).x4 = ∑ i ∈ s, (f i).x4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem Lex5.sum_x5 {ι : Type*} (s : Finset ι) (f : ι → Lex5) :
    (∑ i ∈ s, f i).x5 = ∑ i ∈ s, (f i).x5 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Strict lexicographic order on `Lex5`. -/
def Lex5.ltPred (u v : Lex5) : Prop :=
  u.x1 < v.x1 ∨
  (u.x1 = v.x1 ∧ (u.x2 < v.x2 ∨
  (u.x2 = v.x2 ∧ (u.x3 < v.x3 ∨
  (u.x3 = v.x3 ∧ (u.x4 < v.x4 ∨
  (u.x4 = v.x4 ∧ u.x5 < v.x5)))))))

/-- Non-strict lexicographic order on `Lex5`. -/
def Lex5.lePred (u v : Lex5) : Prop :=
  u.ltPred v ∨ u = v

private lemma Lex5.ltPred_irrefl (u : Lex5) : ¬ u.ltPred u := by
  rintro (h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩) <;> exact lt_irrefl _ h

private lemma Lex5.ltPred_trans {a b c : Lex5} (h1 : a.ltPred b) (h2 : b.ltPred c) :
    a.ltPred c := by
  rcases h1 with a1 | ⟨a1, a2 | ⟨a2, a3 | ⟨a3, a4 | ⟨a4, a5⟩⟩⟩⟩ <;>
    rcases h2 with b1 | ⟨b1, b2 | ⟨b2, b3 | ⟨b3, b4 | ⟨b4, b5⟩⟩⟩⟩
  all_goals first
    | exact Or.inl (by linarith)
    | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, Or.inl (by linarith)⟩⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, Or.inr ⟨by linarith, Or.inl (by linarith)⟩⟩⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, Or.inr ⟨by linarith,
        Or.inr ⟨by linarith, by linarith⟩⟩⟩⟩

private lemma Lex5.ltPred_trichotomy (a b : Lex5) : a.ltPred b ∨ a = b ∨ b.ltPred a := by
  rcases lt_trichotomy a.x1 b.x1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.x2 b.x2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
    · rcases lt_trichotomy a.x3 b.x3 with h3 | h3 | h3
      · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩)
      · rcases lt_trichotomy a.x4 b.x4 with h4 | h4 | h4
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inl h4⟩⟩⟩)
        · rcases lt_trichotomy a.x5 b.x5 with h5 | h5 | h5
          · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inr ⟨h4, h5⟩⟩⟩⟩)
          · exact Or.inr (Or.inl (Lex5.ext h1 h2 h3 h4 h5))
          · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm,
              Or.inr ⟨h4.symm, h5⟩⟩⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm, Or.inl h4⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inl h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

noncomputable instance instLinearOrderLex5 : LinearOrder Lex5 where
  le := Lex5.lePred
  lt := Lex5.ltPred
  le_refl _ := by exact Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · exact Or.inl (Lex5.ltPred_trans h1 h2)
      · exact Or.inl h1
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hba | rfl)
      · exact Lex5.ltPred_irrefl _ (Lex5.ltPred_trans h hba)
      · exact Lex5.ltPred_irrefl _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact absurd (Or.inr rfl) hnot
  le_antisymm _ _ hab hba := by
    rcases hab with h1 | rfl
    · rcases hba with h2 | rfl
      · exact absurd (Lex5.ltPred_trans h1 h2) (Lex5.ltPred_irrefl _)
      · rfl
    · rfl
  le_total a b := by
    rcases Lex5.ltPred_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

/-- Axioms of a densely ordered `ℝ`-vector space needed for uniform mixed `≤`/`<` Fourier–Motzkin
elimination (instantiated below for both `ℝ` and `Lex5`). -/
class DenseOrderedRealSpace (V : Type*) [AddCommGroup V] [Module ℝ V] [LinearOrder V] where
  /-- Addition on the left preserves strict inequality. -/
  add_lt_add_left : ∀ a b : V, a < b → ∀ c : V, c + a < c + b
  /-- Scaling by a positive real preserves strict inequality. -/
  smul_lt_smul_pos : ∀ {c : ℝ}, 0 < c → ∀ {a b : V}, a < b → c • a < c • b
  /-- Existence of a strictly positive vector. -/
  exists_pos : ∃ u : V, (0 : V) < u

private lemma DenseOrderedRealSpace.add_le_add_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {a b : V} (h : a ≤ b) (c : V) : c + a ≤ c + b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (DenseOrderedRealSpace.add_lt_add_left a b hlt c)
  · exact le_rfl

private lemma DenseOrderedRealSpace.add_le_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {a b c d : V} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  calc
    a + c ≤ a + d := DenseOrderedRealSpace.add_le_add_left h2 a
    _ = d + a := add_comm _ _
    _ ≤ d + b := DenseOrderedRealSpace.add_le_add_left h1 d
    _ = b + d := add_comm _ _

private lemma DenseOrderedRealSpace.add_lt_add_of_lt_of_le {V : Type*} [AddCommGroup V]
    [Module ℝ V] [LinearOrder V] [DenseOrderedRealSpace V] {a b c d : V}
    (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  calc
    a + c ≤ a + d := DenseOrderedRealSpace.add_le_add_left h2 a
    _ = d + a := add_comm _ _
    _ < d + b := DenseOrderedRealSpace.add_lt_add_left a b h1 d
    _ = b + d := add_comm _ _

private lemma DenseOrderedRealSpace.add_lt_add_of_le_of_lt {V : Type*} [AddCommGroup V]
    [Module ℝ V] [LinearOrder V] [DenseOrderedRealSpace V] {a b c d : V}
    (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  calc
    a + c < a + d := DenseOrderedRealSpace.add_lt_add_left c d h2 a
    _ = d + a := add_comm _ _
    _ ≤ d + b := DenseOrderedRealSpace.add_le_add_left h1 d
    _ = b + d := add_comm _ _

private lemma DenseOrderedRealSpace.smul_le_smul_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {c : ℝ} (hc : 0 ≤ c) {a b : V} (h : a ≤ b) :
    c • a ≤ c • b := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · rcases lt_or_eq_of_le h with hlt | rfl
    · exact le_of_lt (DenseOrderedRealSpace.smul_lt_smul_pos hpos hlt)
    · exact le_rfl

private lemma DenseOrderedRealSpace.smul_lt_smul_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {c : ℝ} (hc : c < 0) {a b : V} (h : a < b) :
    c • b < c • a := by
  have hpos : 0 < -c := by linarith
  have h1 : (-c) • a < (-c) • b := DenseOrderedRealSpace.smul_lt_smul_pos hpos h
  have h2 := DenseOrderedRealSpace.add_lt_add_left ((-c) • a) ((-c) • b) h1 (c • a + c • b)
  have hl : c • a + c • b + (-c) • a = c • b := by
    rw [neg_smul]; abel
  have hr : c • a + c • b + (-c) • b = c • a := by
    rw [neg_smul]; abel
  rwa [hl, hr] at h2

private lemma DenseOrderedRealSpace.smul_le_smul_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {c : ℝ} (hc : c ≤ 0) {a b : V} (h : a ≤ b) :
    c • b ≤ c • a := by
  rcases eq_or_lt_of_le hc with rfl | hneg
  · simp
  · rcases lt_or_eq_of_le h with hlt | rfl
    · exact le_of_lt (DenseOrderedRealSpace.smul_lt_smul_neg hneg hlt)
    · exact le_rfl

private lemma DenseOrderedRealSpace.midpoint_between {V : Type*} [AddCommGroup V] [Module ℝ V]
    [LinearOrder V] [DenseOrderedRealSpace V] {a b : V} (h : a < b) :
    a < (1 / 2 : ℝ) • (a + b) ∧ (1 / 2 : ℝ) • (a + b) < b := by
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have h1 : a + a < a + b := DenseOrderedRealSpace.add_lt_add_left a b h a
  have h2 : a + b < b + b := by
    rw [add_comm a b]
    exact DenseOrderedRealSpace.add_lt_add_left a b h b
  have ha : (1 / 2 : ℝ) • (a + a) = a := by
    rw [← two_smul ℝ a, smul_smul]; norm_num
  have hb : (1 / 2 : ℝ) • (b + b) = b := by
    rw [← two_smul ℝ b, smul_smul]; norm_num
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← ha]
    exact DenseOrderedRealSpace.smul_lt_smul_pos hhalf h1
  · conv_rhs => rw [← hb]
    exact DenseOrderedRealSpace.smul_lt_smul_pos hhalf h2

instance instDenseOrderedRealSpaceReal : DenseOrderedRealSpace ℝ where
  add_lt_add_left _ _ h c := by linarith
  smul_lt_smul_pos {c} hc {a b} h := by
    change c * a < c * b
    exact mul_lt_mul_of_pos_left h hc
  exists_pos := ⟨1, zero_lt_one⟩

instance instDenseOrderedRealSpaceLex5 : DenseOrderedRealSpace Lex5 where
  add_lt_add_left a b h c := by
    change (c + a).ltPred (c + b)
    rcases h with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
    · exact Or.inl (by simp only [Lex5.add_x1]; linarith)
    · exact Or.inr ⟨by simp only [Lex5.add_x1]; linarith,
        Or.inl (by simp only [Lex5.add_x2]; linarith)⟩
    · exact Or.inr ⟨by simp only [Lex5.add_x1]; linarith,
        Or.inr ⟨by simp only [Lex5.add_x2]; linarith,
          Or.inl (by simp only [Lex5.add_x3]; linarith)⟩⟩
    · exact Or.inr ⟨by simp only [Lex5.add_x1]; linarith,
        Or.inr ⟨by simp only [Lex5.add_x2]; linarith,
          Or.inr ⟨by simp only [Lex5.add_x3]; linarith,
            Or.inl (by simp only [Lex5.add_x4]; linarith)⟩⟩⟩
    · exact Or.inr ⟨by simp only [Lex5.add_x1]; linarith,
        Or.inr ⟨by simp only [Lex5.add_x2]; linarith,
          Or.inr ⟨by simp only [Lex5.add_x3]; linarith,
            Or.inr ⟨by simp only [Lex5.add_x4]; linarith,
              by simp only [Lex5.add_x5]; linarith⟩⟩⟩⟩
  smul_lt_smul_pos {c} hc {a b} h := by
    change (c • a).ltPred (c • b)
    rcases h with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩
    · exact Or.inl (mul_lt_mul_of_pos_left h1 hc)
    · exact Or.inr ⟨by simp only [Lex5.smul_x1, h1],
        Or.inl (mul_lt_mul_of_pos_left h2 hc)⟩
    · exact Or.inr ⟨by simp only [Lex5.smul_x1, h1],
        Or.inr ⟨by simp only [Lex5.smul_x2, h2],
          Or.inl (mul_lt_mul_of_pos_left h3 hc)⟩⟩
    · exact Or.inr ⟨by simp only [Lex5.smul_x1, h1],
        Or.inr ⟨by simp only [Lex5.smul_x2, h2],
          Or.inr ⟨by simp only [Lex5.smul_x3, h3],
            Or.inl (mul_lt_mul_of_pos_left h4 hc)⟩⟩⟩
    · exact Or.inr ⟨by simp only [Lex5.smul_x1, h1],
        Or.inr ⟨by simp only [Lex5.smul_x2, h2],
          Or.inr ⟨by simp only [Lex5.smul_x3, h3],
            Or.inr ⟨by simp only [Lex5.smul_x4, h4],
              mul_lt_mul_of_pos_left h5 hc⟩⟩⟩⟩
  exists_pos := ⟨⟨1, 0, 0, 0, 0⟩, Or.inl zero_lt_one⟩

theorem lex5_lt_zero_iff (u : Lex5) :
    u < 0 ↔
      u.x1 < 0 ∨ (u.x1 = 0 ∧ (u.x2 < 0 ∨ (u.x2 = 0 ∧ (u.x3 < 0 ∨
        (u.x3 = 0 ∧ (u.x4 < 0 ∨ (u.x4 = 0 ∧ u.x5 < 0))))))) := by
  rfl

theorem lex5_le_zero_iff (u : Lex5) :
    u ≤ 0 ↔
      u.x1 < 0 ∨ (u.x1 = 0 ∧ (u.x2 < 0 ∨ (u.x2 = 0 ∧ (u.x3 < 0 ∨
        (u.x3 = 0 ∧ (u.x4 < 0 ∨ (u.x4 = 0 ∧ u.x5 ≤ 0))))))) := by
  change u.ltPred Lex5.zero ∨ u = Lex5.zero ↔ _
  simp only [Lex5.ltPred, Lex5.zero, Lex5.ext_iff]
  constructor
  · rintro ((h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩) | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inl h4⟩⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inr ⟨h4, le_of_lt h5⟩⟩⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inr ⟨h4, le_of_eq h5⟩⟩⟩⟩
  · rintro (h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5⟩⟩⟩⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
    · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩)
    · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inl h4⟩⟩⟩)
    · rcases lt_or_eq_of_le h5 with hlt | heq
      · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, Or.inr ⟨h4, hlt⟩⟩⟩⟩)
      · exact Or.inr ⟨h1, h2, h3, h4, heq⟩

/-! ### Uniform Mixed `≤`/`<` Fourier–Motzkin Projection (on `CslibFrontier`) -/

/-- Mixed strict/non-strict inequality `x < y` (when `isStrict = true`) or `x ≤ y`. -/
def MixedLe {V : Type*} [LinearOrder V] (isStrict : Bool) (x y : V) : Prop :=
  if isStrict then x < y else x ≤ y

@[simp] theorem mixedLe_true {V : Type*} [LinearOrder V] (x y : V) :
    MixedLe true x y ↔ x < y := by
  simp [MixedLe]

@[simp] theorem mixedLe_false {V : Type*} [LinearOrder V] (x y : V) :
    MixedLe false x y ↔ x ≤ y := by
  simp [MixedLe]

/-- Combined strictness on `Matrix.FourierMotzkin.Row a` from `CslibFrontier`:
a positive combination of rows `p` and `q` is strict iff either row is strict. -/
private def fmCombinedStrict {ι : Type*} (a : ι → ℝ) (strict : ι → Bool) :
    Matrix.FourierMotzkin.Row a → Bool
  | .inl i => strict i.1
  | .inr (p, q) => strict p.1 || strict q.1

/-- **One-step mixed `≤`/`<` Fourier–Motzkin elimination over any densely ordered `ℝ`-vector space**
built directly on `Matrix.FourierMotzkin.combination` from `CslibFrontier`. -/
private theorem fm_one_step_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [LinearOrder V] [DenseOrderedRealSpace V]
    (a : ι → ℝ) (strict : ι → Bool) (v : ι → V) :
    (∃ t : V, ∀ i, MixedLe (strict i) (a i • t + v i) 0) ↔
    ∀ r : Matrix.FourierMotzkin.Row a,
      MixedLe (fmCombinedStrict a strict r)
        (∑ i, Matrix.FourierMotzkin.combination a r i • v i) 0 := by
  classical
  have hcomb_inl : ∀ (i : {i // a i = 0}) (w : ι → V),
      ∑ j, Matrix.FourierMotzkin.combination a (.inl i) j • w j = w i.1 := by
    intro i w
    simp [Matrix.FourierMotzkin.combination_inl, Pi.single_apply]
  have hcomb_inr : ∀ (p : {p // 0 < a p}) (q : {q // a q < 0}) (w : ι → V),
      ∑ j, Matrix.FourierMotzkin.combination a (.inr (p, q)) j • w j =
        (-a q.1) • w p.1 + (a p.1) • w q.1 := by
    intro p q w
    simp [Matrix.FourierMotzkin.combination_inr, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      Pi.single_apply]
  constructor
  · rintro ⟨t, ht⟩ r
    cases r with
    | inl i =>
      rw [hcomb_inl]
      have hi := ht i.1
      rw [i.2, zero_smul, zero_add] at hi
      exact hi
    | inr pq =>
      rcases pq with ⟨p, q⟩
      rw [hcomb_inr]
      have hp := ht p.1
      have hq := ht q.1
      have hnq_pos : 0 < -a q.1 := by linarith [q.2]
      have hap_pos : 0 < a p.1 := p.2
      have hcancel : (-a q.1) • (a p.1 • t + v p.1) + a p.1 • (a q.1 • t + v q.1) =
          (-a q.1) • v p.1 + a p.1 • v q.1 := by
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have h0 : (-a q.1 * a p.1) • t + (a p.1 * a q.1) • t = 0 := by
          rw [← add_smul]
          have : -a q.1 * a p.1 + a p.1 * a q.1 = 0 := by ring
          rw [this, zero_smul]
        calc
          (-a q.1 * a p.1) • t + (-a q.1) • v p.1 + ((a p.1 * a q.1) • t + a p.1 • v q.1) =
              ((-a q.1 * a p.1) • t + (a p.1 * a q.1) • t) +
                ((-a q.1) • v p.1 + a p.1 • v q.1) := by abel
          _ = (-a q.1) • v p.1 + a p.1 • v q.1 := by rw [h0, zero_add]
      rw [← hcancel]
      cases hsp : strict p.1 <;> cases hsq : strict q.1 <;>
        simp only [fmCombinedStrict, hsp, hsq, Bool.or_false, Bool.or_true, MixedLe,
          Bool.false_eq_true, ↓reduceIte] at hp hq ⊢
      · have h1 : (-a q.1) • (a p.1 • t + v p.1) ≤ 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_le_smul_nonneg hnq_pos.le hp
        have h2 : a p.1 • (a q.1 • t + v q.1) ≤ 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_le_smul_nonneg hap_pos.le hq
        simpa only [add_zero] using DenseOrderedRealSpace.add_le_add h1 h2
      · have h1 : (-a q.1) • (a p.1 • t + v p.1) ≤ 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_le_smul_nonneg hnq_pos.le hp
        have h2 : a p.1 • (a q.1 • t + v q.1) < 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_lt_smul_pos hap_pos hq
        simpa only [add_zero] using DenseOrderedRealSpace.add_lt_add_of_le_of_lt h1 h2
      · have h1 : (-a q.1) • (a p.1 • t + v p.1) < 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_lt_smul_pos hnq_pos hp
        have h2 : a p.1 • (a q.1 • t + v q.1) ≤ 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_le_smul_nonneg hap_pos.le hq
        simpa only [add_zero] using DenseOrderedRealSpace.add_lt_add_of_lt_of_le h1 h2
      · have h1 : (-a q.1) • (a p.1 • t + v p.1) < 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_lt_smul_pos hnq_pos hp
        have h2 : a p.1 • (a q.1 • t + v q.1) < 0 := by
          simpa only [smul_zero] using DenseOrderedRealSpace.smul_lt_smul_pos hap_pos hq
        simpa only [add_zero] using DenseOrderedRealSpace.add_lt_add_of_lt_of_le h1 (le_of_lt h2)
  · intro hcomb
    let PosIdx := {p : ι // 0 < a p}
    let NegIdx := {q : ι // a q < 0}
    let U : PosIdx → V := fun p => (-(a p.1)⁻¹) • v p.1
    let L : NegIdx → V := fun q => (-(a q.1)⁻¹) • v q.1
    have hLU : ∀ (q : NegIdx) (p : PosIdx), MixedLe (strict p.1 || strict q.1) (L q) (U p) := by
      intro q p
      have hr := hcomb (.inr (p, q))
      rw [hcomb_inr] at hr
      have hc : 0 < ((-a q.1) * a p.1)⁻¹ := inv_pos.mpr (mul_pos (by linarith [q.2]) p.2)
      have hscale : ((-a q.1) * a p.1)⁻¹ • ((-a q.1) • v p.1 + a p.1 • v q.1) = L q - U p := by
        rw [smul_add, smul_smul, smul_smul]
        have hpne : a p.1 ≠ 0 := ne_of_gt p.2
        have hqne : a q.1 ≠ 0 := ne_of_lt q.2
        have h1 : ((-a q.1) * a p.1)⁻¹ * (-a q.1) = (a p.1)⁻¹ := by field_simp [hpne, hqne]
        have h2 : ((-a q.1) * a p.1)⁻¹ * a p.1 = -(a q.1)⁻¹ := by field_simp [hpne, hqne]
        rw [h1, h2]
        dsimp only [L, U]
        rw [neg_smul (a p.1)⁻¹, sub_neg_eq_add, add_comm]
      have hdiff : MixedLe (strict p.1 || strict q.1) (L q - U p) 0 := by
        rw [← hscale]
        cases hsp : strict p.1 || strict q.1 <;>
          simp only [fmCombinedStrict, hsp, MixedLe, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        · simpa only [smul_zero] using DenseOrderedRealSpace.smul_le_smul_nonneg hc.le hr
        · simpa only [smul_zero] using DenseOrderedRealSpace.smul_lt_smul_pos hc hr
      cases hsp : strict p.1 || strict q.1 <;>
        simp only [hsp, MixedLe, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
      · have h1 := DenseOrderedRealSpace.add_le_add_left hdiff (U p)
        simpa [add_sub_cancel] using h1
      · have h1 := DenseOrderedRealSpace.add_lt_add_left (L q - U p) 0 hdiff (U p)
        simpa [add_sub_cancel] using h1
    have hDone : ∀ t : V,
        (∀ q : NegIdx, MixedLe (strict q.1) (L q) t) →
        (∀ p : PosIdx, MixedLe (strict p.1) t (U p)) →
        ∃ t' : V, ∀ i, MixedLe (strict i) (a i • t' + v i) 0 := by
      intro t htL htU
      refine ⟨t, fun i => ?_⟩
      rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
      · have hq := htL ⟨i, hneg⟩
        have hmul : a i • (-(a i)⁻¹ • v i) = -v i := by
          rw [smul_smul]
          have hne : a i ≠ 0 := ne_of_lt hneg
          have : a i * -(a i)⁻¹ = -1 := by field_simp [hne]
          rw [this, neg_one_smul]
        cases hs : strict i <;> simp only [hs, MixedLe, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        · have h1 := DenseOrderedRealSpace.smul_le_smul_nonpos hneg.le hq
          dsimp only [L] at h1
          rw [hmul] at h1
          have h2 := DenseOrderedRealSpace.add_le_add_left h1 (v i)
          simpa [add_comm] using h2
        · have h1 := DenseOrderedRealSpace.smul_lt_smul_neg hneg hq
          dsimp only [L] at h1
          rw [hmul] at h1
          have h2 := DenseOrderedRealSpace.add_lt_add_left (a i • t) (-v i) h1 (v i)
          simpa [add_comm] using h2
      · have hi := hcomb (.inl ⟨i, hzero⟩)
        rw [hcomb_inl] at hi
        rw [hzero, zero_smul, zero_add]
        exact hi
      · have hp := htU ⟨i, hpos⟩
        have hmul : a i • (-(a i)⁻¹ • v i) = -v i := by
          rw [smul_smul]
          have hne : a i ≠ 0 := ne_of_gt hpos
          have : a i * -(a i)⁻¹ = -1 := by field_simp [hne]
          rw [this, neg_one_smul]
        cases hs : strict i <;> simp only [hs, MixedLe, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        · have h1 := DenseOrderedRealSpace.smul_le_smul_nonneg hpos.le hp
          dsimp only [U] at h1
          rw [hmul] at h1
          have h2 := DenseOrderedRealSpace.add_le_add_left h1 (v i)
          simpa [add_comm] using h2
        · have h1 := DenseOrderedRealSpace.smul_lt_smul_pos hpos hp
          dsimp only [U] at h1
          rw [hmul] at h1
          have h2 := DenseOrderedRealSpace.add_lt_add_left (a i • t) (-v i) h1 (v i)
          simpa [add_comm] using h2
    obtain ⟨uPos, huPos⟩ := DenseOrderedRealSpace.exists_pos (V := V)
    by_cases hN : Nonempty NegIdx
    · have hNfin : (Finset.univ : Finset NegIdx).Nonempty := Finset.univ_nonempty
      obtain ⟨qMax, -, hqMax⟩ := Finset.exists_max_image (Finset.univ : Finset NegIdx) L hNfin
      by_cases hP : Nonempty PosIdx
      · have hPfin : (Finset.univ : Finset PosIdx).Nonempty := Finset.univ_nonempty
        obtain ⟨pMin, -, hpMin⟩ := Finset.exists_min_image (Finset.univ : Finset PosIdx) U hPfin
        have hle_LU : L qMax ≤ U pMin := by
          have h := hLU qMax pMin
          cases hsp : strict pMin.1 || strict qMax.1 <;>
            simp only [hsp, MixedLe, Bool.false_eq_true, ↓reduceIte] at h
          · exact h
          · exact le_of_lt h
        rcases lt_or_eq_of_le hle_LU with hlt | heq
        · obtain ⟨hLmid, hUmid⟩ := DenseOrderedRealSpace.midpoint_between hlt
          refine hDone ((1 / 2 : ℝ) • (L qMax + U pMin)) (fun q => ?_) (fun p => ?_)
          · have hltq : L q < (1 / 2 : ℝ) • (L qMax + U pMin) :=
              lt_of_le_of_lt (hqMax q (Finset.mem_univ q)) hLmid
            cases strict q.1
            · exact le_of_lt hltq
            · exact hltq
          · have hltp : (1 / 2 : ℝ) • (L qMax + U pMin) < U p :=
              lt_of_lt_of_le hUmid (hpMin p (Finset.mem_univ p))
            cases strict p.1
            · exact le_of_lt hltp
            · exact hltp
        · refine hDone (L qMax) (fun q => ?_) (fun p => ?_)
          · have hle : L q ≤ L qMax := hqMax q (Finset.mem_univ q)
            rcases lt_or_eq_of_le hle with hlt | hqeq
            · cases strict q.1
              · exact le_of_lt hlt
              · exact hlt
            · cases hs : strict q.1
              · simp [MixedLe, hqeq]
              · have hbad := hLU q pMin
                simp only [hs, Bool.or_true, MixedLe, ↓reduceIte, hqeq, heq] at hbad
                exact absurd hbad (lt_irrefl _)
          · have hle : L qMax ≤ U p := heq ▸ hpMin p (Finset.mem_univ p)
            rcases lt_or_eq_of_le hle with hlt | hpeq
            · cases strict p.1
              · exact le_of_lt hlt
              · exact hlt
            · cases hs : strict p.1
              · simp [MixedLe, hpeq]
              · have hbad := hLU qMax p
                simp only [hs, Bool.true_or, MixedLe, ↓reduceIte, ← hpeq] at hbad
                exact absurd hbad (lt_irrefl _)
      · refine hDone (L qMax + uPos) (fun q => ?_) (fun p => (hP ⟨p⟩).elim)
        have hlt : L q < L qMax + uPos := by
          have h1 : L qMax < L qMax + uPos := by
            simpa only [add_zero] using DenseOrderedRealSpace.add_lt_add_left 0 uPos huPos (L qMax)
          exact lt_of_le_of_lt (hqMax q (Finset.mem_univ q)) h1
        cases strict q.1
        · exact le_of_lt hlt
        · exact hlt
    · by_cases hP : Nonempty PosIdx
      · have hPfin : (Finset.univ : Finset PosIdx).Nonempty := Finset.univ_nonempty
        obtain ⟨pMin, -, hpMin⟩ := Finset.exists_min_image (Finset.univ : Finset PosIdx) U hPfin
        refine hDone (U pMin - uPos) (fun q => (hN ⟨q⟩).elim) (fun p => ?_)
        have hlt : U pMin - uPos < U p := by
          have h1 : U pMin - uPos < U pMin := by
            have h2 := DenseOrderedRealSpace.add_lt_add_left 0 uPos huPos (U pMin - uPos)
            simpa [add_zero, sub_add_cancel] using h2
          exact lt_of_lt_of_le h1 (hpMin p (Finset.mem_univ p))
        cases strict p.1
        · exact le_of_lt hlt
        · exact hlt
      · exact hDone 0 (fun q => (hN ⟨q⟩).elim) (fun p => (hP ⟨p⟩).elim)

private theorem finset_sum_smul {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (f : ι → ℝ) (v : V) :
    (∑ i ∈ s, f i) • v = ∑ i ∈ s, f i • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

/-- **Multi-variable uniform mixed `≤`/`<` Fourier–Motzkin projection**:
for any coefficient matrix `C : Matrix (Fin r) (Fin m) ℝ` and strictness vector `strict`, there
exist `r' : ℕ`, a matrix `T : Matrix (Fin r') (Fin r) ℝ`, and `strict' : Fin r' → Bool` such that
for EVERY densely ordered `ℝ`-vector space `V` (in particular both `ℝ` and `Lex5`), eliminating
`e : Fin m → V` is equivalent to the projected system `(T, strict')`. -/
theorem fm_exists_projection_mixed {r m : ℕ}
    (C : Matrix (Fin r) (Fin m) ℝ) (strict : Fin r → Bool) :
    ∃ (r' : ℕ) (T : Matrix (Fin r') (Fin r) ℝ) (strict' : Fin r' → Bool),
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [LinearOrder V] [DenseOrderedRealSpace V]
        (v : Fin r → V),
        (∃ e : Fin m → V, ∀ i : Fin r, MixedLe (strict i) ((∑ l : Fin m, C i l • e l) + v i) 0) ↔
        (∀ j : Fin r', MixedLe (strict' j) (∑ i : Fin r, T j i • v i) 0) := by
  classical
  induction m generalizing r with
  | zero =>
    refine ⟨r, 1, strict, fun V _ _ _ _ v => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | succ m ih =>
    let a : Fin r → ℝ := fun i => C i 0
    let Ctail : Matrix (Fin r) (Fin m) ℝ := fun i l => C i l.succ
    let eRow : Matrix.FourierMotzkin.Row a ≃ Fin (Fintype.card (Matrix.FourierMotzkin.Row a)) :=
      Fintype.equivFin _
    let r1 : ℕ := Fintype.card (Matrix.FourierMotzkin.Row a)
    let K : Matrix (Fin r1) (Fin r) ℝ := fun j i =>
      Matrix.FourierMotzkin.combination a (eRow.symm j) i
    let strict1 : Fin r1 → Bool := fun j => fmCombinedStrict a strict (eRow.symm j)
    obtain ⟨r', T', strict', hIH⟩ := ih (K * Ctail) strict1
    refine ⟨r', T' * K, strict', fun V _ _ _ _ v => ?_⟩
    have hstep1 :
        (∃ e : Fin (m + 1) → V,
          ∀ i : Fin r, MixedLe (strict i) ((∑ l : Fin (m + 1), C i l • e l) + v i) 0) ↔
        (∃ eTail : Fin m → V, ∀ j : Fin r1,
          MixedLe (strict1 j)
            ((∑ l : Fin m, (K * Ctail) j l • eTail l) + (∑ i : Fin r, K j i • v i)) 0) := by
      constructor
      · rintro ⟨e, he⟩
        refine ⟨fun l => e l.succ, fun j => ?_⟩
        have h1 : ∃ t : V, ∀ i,
            MixedLe (strict i) (a i • t + ((∑ l : Fin m, Ctail i l • e l.succ) + v i)) 0 := by
          refine ⟨e 0, fun i => ?_⟩
          have hi := he i
          rw [Fin.sum_univ_succ, add_assoc] at hi
          exact hi
        have hproj := (fm_one_step_mixed a strict
          (fun i => (∑ l : Fin m, Ctail i l • e l.succ) + v i)).mp h1 (eRow.symm j)
        have hEq : (∑ i : Fin r, K j i • ((∑ l : Fin m, Ctail i l • e l.succ) + v i)) =
            (∑ l : Fin m, (K * Ctail) j l • e l.succ) + ∑ i : Fin r, K j i • v i := by
          simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
            Matrix.mul_apply, finset_sum_smul]
          congr 1
          rw [Finset.sum_comm]
        rw [← hEq]
        exact hproj
      · rintro ⟨eTail, heTail⟩
        have hproj : ∀ r0 : Matrix.FourierMotzkin.Row a,
            MixedLe (fmCombinedStrict a strict r0)
              (∑ i : Fin r, Matrix.FourierMotzkin.combination a r0 i •
                ((∑ l : Fin m, Ctail i l • eTail l) + v i)) 0 := by
          intro r0
          have hj := heTail (eRow r0)
          have hEq :
              (∑ i : Fin r, K (eRow r0) i • ((∑ l : Fin m, Ctail i l • eTail l) + v i)) =
              (∑ l : Fin m, (K * Ctail) (eRow r0) l • eTail l) +
                ∑ i : Fin r, K (eRow r0) i • v i := by
            simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
              Matrix.mul_apply, finset_sum_smul]
            congr 1
            rw [Finset.sum_comm]
          rw [← hEq] at hj
          simpa only [K, strict1, Equiv.symm_apply_apply] using hj
        obtain ⟨t, ht⟩ := (fm_one_step_mixed a strict
          (fun i => (∑ l : Fin m, Ctail i l • eTail l) + v i)).mpr hproj
        refine ⟨Fin.cons t eTail, fun i => ?_⟩
        have hi := ht i
        rw [Fin.sum_univ_succ, add_assoc]
        simpa [Fin.cons_zero, Fin.cons_succ] using hi
    rw [hstep1, hIH V (fun j => ∑ i : Fin r, K j i • v i)]
    refine forall_congr' fun j => ?_
    have hEq : (∑ s : Fin r1, T' j s • ∑ i : Fin r, K s i • v i) =
        ∑ i : Fin r, (T' * K) j i • v i := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, finset_sum_smul]
      rw [Finset.sum_comm]
    rw [hEq]

end Papers.arxiv_2511_05323
