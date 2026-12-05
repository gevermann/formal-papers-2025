module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Minimal
public import Mathlib.Order.PiLex

import TauCeti.Algebra.Group.Submonoid.Finiteness

/-!
# Multi-Objective Lexicographic Minimization and General Hilbert Bases of Rational Polyhedral Cones

This module formalizes in Lean with standard axioms Sections 3 and 4 of Béla Vizvári, Gergely
Kovács, Benedek Nagy, and Neşet Deniz Turgay, *Hilbert basis in the face-centered cubic grid*
(`arXiv:2507.16464v1`).

## Main declarations

* Section 3 (Notations and multi-objective lexicographic minimization):
  - `argminSet`, `argminSet_def`, `mem_argminSet_iff`, `mem_argminSet_iff_isMinOn`:
    single-objective minimization solution set.
  - `lexStageSet`, `lexStageSet_def`, `lexStageSet_zero`, `lexStageSet_succ`,
    `lexStageSet_antitone`, `lexMinSet`, `lexMinSet_def`, `lexMinSet_subset`,
    `mem_lexMinSet_iff_toLex_le`, `mem_lexMinSet_two_iff`: iterative multi-objective lexicographic
    minimization and equivalence with `Pi.Lex`.
  - `onesVec`, `onesVec_def`, `onesVec_apply`, `onesVec_eq_one`, `posSupport`, `posSupport_def`,
    `mem_posSupport_iff`, `posSupport_zero`, `posSupport_eq_empty_iff_of_nonneg`,
    `posSupport_nonempty_iff_of_nonneg`, `posSupport_mono_of_le`, `posSupport_add_of_nonneg`.
* Section 4 (Polyhedral cones, lattice points, and Hilbert bases in general):
  - `polyhedralCone`, `polyhedralCone_def`, `mem_polyhedralCone_iff`, `zero_mem_polyhedralCone`,
    `add_mem_polyhedralCone`, `smul_mem_polyhedralCone`, `pos_smul_mem_polyhedralCone`,
    `convex_polyhedralCone`, `ratPolyhedralCone`, `ratPolyhedralCone_def`,
    `mem_ratPolyhedralCone_iff`, `exists_int_matrix_ratPolyhedralCone`.
  - `coneIntPoints`, `coneIntPoints_def`, `mem_coneIntPoints_iff`, `nonnegIntSpan`,
    `nonnegIntSpan_def`, `mem_nonnegIntSpan_iff`, `mem_nonnegIntSpan_finset_iff`,
    `IsHilbertBasis`, `isHilbertBasis_def`, `isHilbertBasis_iff`, `IsHilbertBasis.insert`.
  - `exists_hilbertBasis_ratPolyhedralCone`, `exists_isHilbertBasis_ratPolyhedralCone`: Gordan's
    lemma / existence of finite Hilbert bases for rational polyhedral cones.
  - `eq_zero_of_mem_extremePoints_polyhedralCone`, `zero_mem_extremePoints_polyhedralCone_iff`,
    `exists_supporting_linearMap_of_zero_mem_extremePoints`,
    `exists_pos_addMonoidHom_of_zero_mem_extremePoints`.
  - `subset_of_nonnegIntSpan_eq_coneIntPoints`,
    `isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints`, `existsUnique_minimal_isHilbertBasis`,
    `not_isHilbertBasis_hilbertBasis_diff_singleton`.
  - `unitVecFin1`, `unitVecFin1_def`, `unitVecFin1_apply`, `minimal_isHilbertBasis_line_pm_one`,
    `minimal_isHilbertBasis_line_coprime`, `minimal_isHilbertBasis_nonnegHalfLine`,
    `one_ne_sum_nsmul_of_one_lt`.
  - `argminSet_coneIntPoints_diff_eq_singleton_zero`, `mem_hilbertBasis_of_support_argmin`,
    `mem_hilbertBasis_of_lexMin_support_sum`.
  - `kernelNonnegCone`, `kernelNonnegCone_def`, `mem_kernelNonnegCone_iff`,
    `mem_coneIntPoints_kernelNonnegCone_iff`,
    `exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone`,
    `zero_mem_extremePoints_kernelNonnegCone`, `isHilbertBasis_hilbertBasis_kernelNonnegCone`,
    `notMem_hilbertBasis_kernelNonnegCone_of_support_subset`.

## Source correspondence

Source file: `FCCHilbert250514_arxiv.tex`, Sections 3–4 (lines
130–339):
- –, Section 3 notations, line 248 (`supp(x)`): `argminSet`,
  `lexStageSet`, `lexMinSet`, `mem_lexMinSet_iff_toLex_le`, `mem_lexMinSet_two_iff`, `onesVec`,
  `posSupport`.
- –,  (Theorem 1): `polyhedralCone`,
  `ratPolyhedralCone`, `exists_int_matrix_ratPolyhedralCone`, `coneIntPoints`, `nonnegIntSpan`,
  `IsHilbertBasis`, `IsHilbertBasis.insert`, `exists_hilbertBasis_ratPolyhedralCone`,
  `exists_isHilbertBasis_ratPolyhedralCone`.
- Lines 218–227, 235–244,  (Theorem 2):
  `eq_zero_of_mem_extremePoints_polyhedralCone`, `zero_mem_extremePoints_polyhedralCone_iff`,
  `exists_supporting_linearMap_of_zero_mem_extremePoints`,
  `exists_pos_addMonoidHom_of_zero_mem_extremePoints`, `subset_of_nonnegIntSpan_eq_coneIntPoints`,
  `isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints`, `existsUnique_minimal_isHilbertBasis`,
  `not_isHilbertBasis_hilbertBasis_diff_singleton`, `minimal_isHilbertBasis_line_pm_one`,
  `minimal_isHilbertBasis_line_coprime`, `minimal_isHilbertBasis_nonnegHalfLine`,
  `one_ne_sum_nsmul_of_one_lt`.
-  (Theorem 3),  (Theorem 4):
  `argminSet_coneIntPoints_diff_eq_singleton_zero`, `mem_hilbertBasis_of_support_argmin`,
  `mem_hilbertBasis_of_lexMin_support_sum`.
- –,  (Theorem 5): `kernelNonnegCone`,
  `exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone`,
  `zero_mem_extremePoints_kernelNonnegCone`, `isHilbertBasis_hilbertBasis_kernelNonnegCone`,
  `notMem_hilbertBasis_kernelNonnegCone_of_support_subset`.

## Formalization Notes

* In Section 4, line 220, for coprime positive integers `p` and `q`, the 1D line example is written
  `H_{p,q} = {p, q, -p, -q}`, whereas `{p, -q}` (for `1 < p`, `1 < q`, `p ≠ q`, `Nat.Coprime p q`)
  is minimal by Bézout's identity (`{p, q, -p, -q}` properly contains `{p, -q}`). We formalize
  `{p • unitVecFin1, -(q • unitVecFin1)}` in `minimal_isHilbertBasis_line_coprime`.
* In  and , writing the feasible
  set literally as `K \ L` includes `0 ∈ K \ L` (`0 ∉ H` and `L ⊆ H`), making `0` the unique
  minimizer of support size (`argminSet_coneIntPoints_diff_eq_singleton_zero`) and contradicting
  `0 ≠ x*` in  and . Puncturing `0` via `(coneIntPoints C \ {0}) \ L`
  captures the intended nonzero optimization domain.
* In  (Theorem 5, line 319), the statement omits `u ≠ v`; for `u = v ∈ H` with
  `v ≤ e`, `supp(v) ⊆ supp(v)` holds trivially. Line 334 of the proof explicitly uses `v ≠ u`, so
  `notMem_hilbertBasis_kernelNonnegCone_of_support_subset` includes the hypothesis `u ≠ v`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2507_16464

/-! ### Section 3: Notations and Multi-Objective Lexicographic Minimization -/

/-- The set of global minimizers of an objective function `f : α → β` over `X : Set α`. -/
def argminSet {α β : Type*} [Preorder β] (X : Set α) (f : α → β) : Set α :=
  {x ∈ X | ∀ y ∈ X, f x ≤ f y}

/-- Definitional equality for `argminSet`. -/
lemma argminSet_def {α β : Type*} [Preorder β] (X : Set α) (f : α → β) :
    argminSet X f = {x ∈ X | ∀ y ∈ X, f x ≤ f y} := rfl

/-- Membership in `argminSet X f` holds iff `x ∈ X` and `f x ≤ f y` for all `y ∈ X`. -/
@[simp, grind =]
lemma mem_argminSet_iff {α β : Type*} [Preorder β] {X : Set α} {f : α → β} {x : α} :
    x ∈ argminSet X f ↔ x ∈ X ∧ ∀ y ∈ X, f x ≤ f y := Iff.rfl

/-- Characterization of `argminSet` via `IsMinOn`. -/
lemma mem_argminSet_iff_isMinOn {α β : Type*} [Preorder β] {X : Set α} {f : α → β} {x : α} :
    x ∈ argminSet X f ↔ x ∈ X ∧ IsMinOn f X x := Iff.rfl

/-- Iterative stage sets of multi-objective lexicographic minimization: stage `0` is `T` and
stage `k.succ` minimizes `f k` over stage `k.castSucc`. -/
def lexStageSet {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    Fin (m + 1) → Set α :=
  Fin.induction (motive := fun _ ↦ Set α) T (fun k S ↦ argminSet S (f k))

/-- Definitional equality for `lexStageSet`. -/
lemma lexStageSet_def {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    lexStageSet T f =
      Fin.induction (motive := fun _ ↦ Set α) T (fun k S ↦ argminSet S (f k)) := rfl

/-- Stage `0` of lexicographic minimization is the feasible set `T`. -/
@[simp, grind =]
lemma lexStageSet_zero {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    lexStageSet T f 0 = T :=
  Fin.induction_zero (motive := fun _ ↦ Set α) T (fun k S ↦ argminSet S (f k))

/-- Stage `k.succ` of lexicographic minimization is `argminSet` of `f k` on stage `k.castSucc`. -/
@[simp, grind =]
lemma lexStageSet_succ {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β)
    (k : Fin m) :
    lexStageSet T f k.succ = argminSet (lexStageSet T f k.castSucc) (f k) :=
  Fin.induction_succ (motive := fun _ ↦ Set α) T (fun j S ↦ argminSet S (f j)) k

/-- The stage sets of lexicographic minimization form a decreasing chain of subsets. -/
lemma lexStageSet_antitone {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    Antitone (lexStageSet T f) := by
  refine Fin.antitone_iff_succ_le.mpr fun k x hx ↦ ?_
  rw [lexStageSet_succ] at hx
  exact hx.1

/-- The multi-objective lexicographic minimum set, defined as the final stage `Fin.last m` of
`lexStageSet T f`. -/
def lexMinSet {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) : Set α :=
  lexStageSet T f (Fin.last m)

/-- Definitional equality for `lexMinSet`. -/
lemma lexMinSet_def {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    lexMinSet T f = lexStageSet T f (Fin.last m) := rfl

/-- Every lexicographically optimal solution belongs to the initial feasible set `T`. -/
lemma lexMinSet_subset {α β : Type*} [Preorder β] (T : Set α) {m : ℕ} (f : Fin m → α → β) :
    lexMinSet T f ⊆ T := by
  intro x hx
  have hle : (0 : Fin (m + 1)) ≤ Fin.last m := Fin.zero_le _
  simpa [lexStageSet_zero] using lexStageSet_antitone T f hle hx

private lemma mem_lexStageSet_iff_forall_lt {α β : Type*} [LinearOrder β] {T : Set α} {m : ℕ}
    {f : Fin m → α → β} (s : Fin (m + 1)) :
    ∀ {x : α}, x ∈ lexStageSet T f s ↔
      x ∈ T ∧ ∀ y ∈ T, (∀ j : Fin m, (j : ℕ) < s → f j x = f j y) ∨
        ∃ k : Fin m, (k : ℕ) < s ∧ (∀ j : Fin m, (j : ℕ) < k → f j x = f j y) ∧ f k x < f k y := by
  induction s using Fin.induction with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [lexStageSet_succ, mem_argminSet_iff]
    constructor
    · rintro ⟨hx_cast, hmin⟩
      obtain ⟨hxT, hxprev⟩ := ih.mp hx_cast
      refine ⟨hxT, fun y hyT ↦ ?_⟩
      rcases hxprev y hyT with heq | ⟨j, hj, hjeq, hjlt⟩
      · have hy_stage : y ∈ lexStageSet T f k.castSucc := ih.mpr ⟨hyT, fun z hzT ↦ by
          rcases hxprev z hzT with hzeq | ⟨j, hj, hjeq, hjlt⟩
          · exact Or.inl fun j hj' ↦ (heq j hj').symm.trans (hzeq j hj')
          · exact Or.inr ⟨j, hj, fun i hi ↦ (heq i (hi.trans hj)).symm.trans (hjeq i hi),
              by simpa [heq j hj] using hjlt⟩⟩
        rcases (hmin y hy_stage).eq_or_lt with hfkeq | hfklt
        · refine Or.inl fun j hj ↦ ?_
          rw [Fin.val_succ] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
          · exact heq j (by simpa [Fin.val_castSucc] using hjlt)
          · exact Fin.ext hjeq ▸ hfkeq
        · exact Or.inr ⟨k, by simp [Fin.val_succ],
            fun j hj ↦ heq j (by simpa [Fin.val_castSucc] using hj), hfklt⟩
      · refine Or.inr ⟨j, ?_, hjeq, hjlt⟩
        rw [Fin.val_succ]; rw [Fin.val_castSucc] at hj; exact Nat.lt_succ_of_lt hj
    · rintro ⟨hxT, hlex⟩
      have hx_cast : x ∈ lexStageSet T f k.castSucc := ih.mpr ⟨hxT, fun y hyT ↦ by
        rcases hlex y hyT with heq | ⟨j, hj, hjeq, hjlt⟩
        · refine Or.inl fun j hj' ↦ ?_
          rw [Fin.val_castSucc] at hj'
          exact heq j (by rw [Fin.val_succ]; exact Nat.lt_succ_of_lt hj')
        · rw [Fin.val_succ] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjeq'
          · exact Or.inr ⟨j, by simpa [Fin.val_castSucc] using hj', hjeq, hjlt⟩
          · refine Or.inl fun i hi ↦ ?_
            rw [Fin.val_castSucc, ← hjeq'] at hi
            exact hjeq i hi⟩
      refine ⟨hx_cast, fun y hy_cast ↦ ?_⟩
      obtain ⟨hyT, hyprev⟩ := ih.mp hy_cast
      rcases hlex y hyT with heq | ⟨j, hj, hjeq, hjlt⟩
      · exact (heq k (by simp [Fin.val_succ])).le
      · rw [Fin.val_succ] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjeq'
        · exfalso
          rcases hyprev x hxT with hyxeq | ⟨i, hi, hieq, hilt⟩
          · exact hjlt.ne (hyxeq j (by simpa [Fin.val_castSucc] using hj')).symm
          · rw [Fin.val_castSucc] at hi
            rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
            · exact hilt.ne (hjeq i hij).symm
            · exact lt_asymm hjlt (Fin.ext hij ▸ hilt)
            · exact hjlt.ne (hieq j hij).symm
        · exact (Fin.ext hjeq' ▸ hjlt).le

/-- Over a linearly ordered target `β`, iterative multi-objective minimization `lexMinSet T f`
coincides with minimizing `toLex (fun i ↦ f i x)` in Mathlib's `Pi.Lex` order. -/
theorem mem_lexMinSet_iff_toLex_le {α β : Type*} [LinearOrder β] {T : Set α} {m : ℕ}
    {f : Fin m → α → β} {x : α} :
    x ∈ lexMinSet T f ↔ x ∈ T ∧ ∀ y ∈ T, toLex (fun i ↦ f i x) ≤ toLex (fun i ↦ f i y) := by
  rw [lexMinSet_def, mem_lexStageSet_iff_forall_lt]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [le_iff_eq_or_lt, ← ofLex_inj, funext_iff]
  simp only [Fin.val_last, Fin.is_lt, true_imp_iff, true_and, ofLex_toLex]
  exact or_congr Iff.rfl ⟨fun ⟨k, hkeq, hklt⟩ ↦ ⟨k, fun j hj ↦ hkeq j hj, hklt⟩,
    fun ⟨k, hkeq, hklt⟩ ↦ ⟨k, fun j hj ↦ hkeq j hj, hklt⟩⟩

/-- Two-objective characterization of `lexMinSet T ![f₁, f₂]`. -/
theorem mem_lexMinSet_two_iff {α β : Type*} [LinearOrder β] {T : Set α} {f₁ f₂ : α → β} {x : α} :
    x ∈ lexMinSet T ![f₁, f₂] ↔
      x ∈ T ∧ (∀ y ∈ T, f₁ x ≤ f₁ y) ∧ (∀ y ∈ T, f₁ y = f₁ x → f₂ x ≤ f₂ y) := by
  rw [mem_lexMinSet_iff_toLex_le]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun y hy h1 ↦ ?_⟩,
    fun ⟨h1, h2⟩ y hy ↦ ?_⟩
  · exact Pi.apply_le_of_toLex (i := (0 : Fin 2)) (h y hy)
      (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
  · refine Pi.apply_le_of_toLex (i := (1 : Fin 2)) (h y hy) (fun j hj ↦ ?_)
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    subst hj0; exact h1.symm
  · rcases (h1 y hy).eq_or_lt with heq1 | hlt1
    · rcases (h2 y hy heq1.symm).eq_or_lt with heq2 | hlt2
      · refine le_of_eq (congrArg toLex (funext fun i ↦ ?_))
        fin_cases i
        · exact heq1
        · exact heq2
      · refine le_of_lt ⟨1, fun j hj ↦ ?_, hlt2⟩
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0; exact heq1
    · exact le_of_lt ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hlt1⟩

/-- The all-ones integer vector `e = (1, …, 1) ∈ ℤ^n`. -/
def onesVec (n : ℕ) : Fin n → ℤ := fun _ ↦ 1

/-- Definitional equality for `onesVec`. -/
lemma onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- `onesVec n` is equal to `1` in the Pi algebra `Fin n → ℤ`. -/
lemma onesVec_eq_one (n : ℕ) : onesVec n = 1 := rfl

/-- The positive support `{i | 0 < x i}` of an integer vector `x : Fin n → ℤ`. -/
def posSupport {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 0 < x i)

/-- Definitional equality for `posSupport`. -/
lemma posSupport_def {n : ℕ} (x : Fin n → ℤ) :
    posSupport x = Finset.univ.filter (fun i ↦ 0 < x i) := rfl

/-- Membership in `posSupport x` holds iff `0 < x i`. -/
@[simp, grind =]
lemma mem_posSupport_iff {n : ℕ} {x : Fin n → ℤ} {i : Fin n} :
    i ∈ posSupport x ↔ 0 < x i := by simp [posSupport]

/-- The positive support of the zero vector is empty. -/
@[simp]
lemma posSupport_zero {n : ℕ} : posSupport (0 : Fin n → ℤ) = ∅ := by ext i; simp

/-- For a nonnegative integer vector `x`, `posSupport x = ∅` iff `x = 0`. -/
lemma posSupport_eq_empty_iff_of_nonneg {n : ℕ} {x : Fin n → ℤ} (hx : 0 ≤ x) :
    posSupport x = ∅ ↔ x = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun i ↦ le_antisymm (not_lt.mp (by simpa using h i)) (hx i),
    fun h ↦ by subst h; simp⟩

/-- For a nonnegative integer vector `x`, `(posSupport x).Nonempty` iff `x ≠ 0`. -/
lemma posSupport_nonempty_iff_of_nonneg {n : ℕ} {x : Fin n → ℤ} (hx : 0 ≤ x) :
    (posSupport x).Nonempty ↔ x ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, posSupport_eq_empty_iff_of_nonneg hx]

/-- Componentwise inequality `x ≤ y` implies `posSupport x ⊆ posSupport y`. -/
lemma posSupport_mono_of_le {n : ℕ} {x y : Fin n → ℤ} (hxy : x ≤ y) :
    posSupport x ⊆ posSupport y := fun _ hi ↦
  mem_posSupport_iff.mpr (lt_of_lt_of_le (mem_posSupport_iff.mp hi) (hxy _))

/-- For nonnegative integer vectors `x, y`, `posSupport (x + y) = posSupport x ∪ posSupport y`. -/
lemma posSupport_add_of_nonneg {n : ℕ} {x y : Fin n → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    posSupport (x + y) = posSupport x ∪ posSupport y := by
  ext i
  simp only [mem_posSupport_iff, Finset.mem_union, Pi.add_apply]
  have hxi : 0 ≤ x i := hx i
  have hyi : 0 ≤ y i := hy i
  omega

/-! ### Section 4: Polyhedral Cones, Lattice Points, and Hilbert Bases in General -/

/-- A homogeneous polyhedral cone `{x : Fin n → ℝ | 0 ≤ G *ᵥ x}` cut out by finitely many
real homogeneous linear inequalities. -/
def polyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | 0 ≤ G *ᵥ x}

/-- Definitional equality for `polyhedralCone`. -/
lemma polyhedralCone_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    polyhedralCone G = {x | 0 ≤ G *ᵥ x} := rfl

/-- Membership in `polyhedralCone G` holds iff `0 ≤ G *ᵥ x`. -/
@[simp, grind =]
lemma mem_polyhedralCone_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ polyhedralCone G ↔ 0 ≤ G *ᵥ x := Iff.rfl

/-- The origin belongs to every `polyhedralCone G`. -/
lemma zero_mem_polyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ polyhedralCone G := by simp [polyhedralCone]

/-- `polyhedralCone G` is closed under vector addition. -/
lemma add_mem_polyhedralCone {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {u w : Fin n → ℝ}
    (hu : u ∈ polyhedralCone G) (hw : w ∈ polyhedralCone G) :
    u + w ∈ polyhedralCone G := by
  rw [mem_polyhedralCone_iff, Matrix.mulVec_add]; exact add_nonneg hu hw

/-- `polyhedralCone G` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_polyhedralCone {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    {u : Fin n → ℝ} (hu : u ∈ polyhedralCone G) :
    c • u ∈ polyhedralCone G := by
  rw [mem_polyhedralCone_iff, Matrix.mulVec_smul]; exact fun i ↦ mul_nonneg hc (hu i)

/-- `polyhedralCone G` is closed under positive scalar multiplication. -/
lemma pos_smul_mem_polyhedralCone {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    {u : Fin n → ℝ} (hu : u ∈ polyhedralCone G) :
    c • u ∈ polyhedralCone G :=
  smul_mem_polyhedralCone hc.le hu

/-- Every `polyhedralCone G` is a convex subset of `Fin n → ℝ`. -/
lemma convex_polyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (polyhedralCone G) := fun _ hx _ hy _ _ ha hb _ ↦
  add_mem_polyhedralCone (smul_mem_polyhedralCone ha hx) (smul_mem_polyhedralCone hb hy)

/-- A rational polyhedral cone `{x : Fin n → ℝ | 0 ≤ (G.map Rat.cast) *ᵥ x}` cut out by a rational
matrix `G : Matrix (Fin m) (Fin n) ℚ`. -/
def ratPolyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  polyhedralCone (G.map Rat.cast)

/-- Definitional equality for `ratPolyhedralCone`. -/
lemma ratPolyhedralCone_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) :
    ratPolyhedralCone G = polyhedralCone (G.map Rat.cast) := rfl

/-- Membership in `ratPolyhedralCone G` holds iff `0 ≤ (G.map Rat.cast) *ᵥ x`. -/
@[simp, grind =]
lemma mem_ratPolyhedralCone_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ} {x : Fin n → ℝ} :
    x ∈ ratPolyhedralCone G ↔ 0 ≤ (G.map Rat.cast) *ᵥ x := Iff.rfl

private def clearRowIntMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (G i j).num * (((∏ k : Fin n, (G i k).den) / (G i j).den : ℕ) : ℤ)

private lemma clearRowIntMatrix_cast_rat {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) :
    ((clearRowIntMatrix G i j : ℤ) : ℚ) = ((∏ k : Fin n, (G i k).den : ℕ) : ℚ) * G i j := by
  let D : ℕ := ∏ k : Fin n, (G i k).den
  change (((G i j).num * ((D / (G i j).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * G i j
  have hdvd : (G i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hmul : (G i j).den * (D / (G i j).den) = D := Nat.mul_div_cancel' hdvd
  have hden_ne : ((G i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (G i j).den_ne_zero
  have hq : ((G i j).num : ℚ) = G i j * ((G i j).den : ℚ) := by
    rw [← div_mul_cancel₀ ((G i j).num : ℚ) hden_ne, Rat.num_div_den]
  calc
    (((G i j).num * ((D / (G i j).den : ℕ) : ℤ) : ℤ) : ℚ)
      = ((G i j).num : ℚ) * ((D / (G i j).den : ℕ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast]
    _ = G i j * (((G i j).den * (D / (G i j).den) : ℕ) : ℚ) := by
      rw [hq, Nat.cast_mul, mul_assoc]
    _ = (D : ℚ) * G i j := by rw [hmul, mul_comm]

/-- Equivalence of rational and integer homogeneous inequality coefficients: every
`ratPolyhedralCone G` is cut out by an integer matrix `G_int : Matrix (Fin m) (Fin n) ℤ`. -/
theorem exists_int_matrix_ratPolyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) :
    ∃ G_int : Matrix (Fin m) (Fin n) ℤ,
      ratPolyhedralCone G = polyhedralCone (G_int.map Int.cast) := by
  refine ⟨clearRowIntMatrix G, ?_⟩
  ext x
  simp only [mem_ratPolyhedralCone_iff, mem_polyhedralCone_iff, Pi.le_def, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine forall_congr' fun i ↦ ?_
  let d : ℕ := ∏ k : Fin n, (G i k).den
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun k _ ↦ (G i k).den_pos)
  have hrow : ∑ j : Fin n, (clearRowIntMatrix G i j : ℝ) * x j =
      (d : ℝ) * ∑ j : Fin n, (G i j : ℝ) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : ((clearRowIntMatrix G i j : ℤ) : ℝ) = (((d : ℚ) * G i j : ℚ) : ℝ) := by
      exact_mod_cast clearRowIntMatrix_cast_rat G i j
    rw [hcj, Rat.cast_mul, Rat.cast_natCast, mul_assoc]
  rw [hrow, mul_nonneg_iff_of_pos_left hd_pos]

/-- The set `K = C ∩ ℤ^n` of integer lattice points lying in a subset `C ⊆ (Fin n → ℝ)`. -/
def coneIntPoints {n : ℕ} (C : Set (Fin n → ℝ)) : Set (Fin n → ℤ) :=
  {z | (fun i ↦ (z i : ℝ)) ∈ C}

/-- Definitional equality for `coneIntPoints`. -/
lemma coneIntPoints_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    coneIntPoints C = {z | (fun i ↦ (z i : ℝ)) ∈ C} := rfl

/-- Membership in `coneIntPoints C` holds iff `(fun i ↦ (z i : ℝ)) ∈ C`. -/
@[simp, grind =]
lemma mem_coneIntPoints_iff {n : ℕ} {C : Set (Fin n → ℝ)} {z : Fin n → ℤ} :
    z ∈ coneIntPoints C ↔ (fun i ↦ (z i : ℝ)) ∈ C := Iff.rfl

/-- The set of nonnegative integer linear combinations generated by `H ⊆ (Fin n → ℤ)`. -/
def nonnegIntSpan {n : ℕ} (H : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  (AddSubmonoid.closure H : Set (Fin n → ℤ))

/-- Definitional equality for `nonnegIntSpan`. -/
lemma nonnegIntSpan_def {n : ℕ} (H : Set (Fin n → ℤ)) :
    nonnegIntSpan H = (AddSubmonoid.closure H : Set (Fin n → ℤ)) := rfl

/-- Membership in `nonnegIntSpan H` holds iff `z ∈ AddSubmonoid.closure H`. -/
@[simp, grind =]
lemma mem_nonnegIntSpan_iff {n : ℕ} {H : Set (Fin n → ℤ)} {z : Fin n → ℤ} :
    z ∈ nonnegIntSpan H ↔ z ∈ AddSubmonoid.closure H := Iff.rfl

/-- For a finite generating set `H : Finset (Fin n → ℤ)`, `z ∈ nonnegIntSpan H` iff `z` is a
nonnegative integer combination `∑ h ∈ H, (c h : ℤ) • h`. -/
theorem mem_nonnegIntSpan_finset_iff {n : ℕ} {H : Finset (Fin n → ℤ)} {z : Fin n → ℤ} :
    z ∈ nonnegIntSpan (H : Set (Fin n → ℤ)) ↔
      ∃ c : (Fin n → ℤ) → ℕ, z = ∑ h ∈ H, (c h : ℤ) • h := by
  classical
  rw [mem_nonnegIntSpan_iff]
  constructor
  · intro hz
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hz
    · intro x hx
      have hxH : x ∈ H := Finset.mem_coe.mp hx
      refine ⟨fun h ↦ if h = x then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne]) (fun hnot ↦ (hnot hxH).elim)]
      simp
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨fun h ↦ c₁ h + c₂ h, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      push_cast; rw [add_smul]
  · rintro ⟨c, rfl⟩
    refine AddSubmonoid.sum_mem _ fun h hh ↦ ?_
    rw [natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hh)) (c h)

/-- A subset `H ⊆ (Fin n → ℤ)` is a finite Hilbert basis of `C ⊆ (Fin n → ℝ)` if `H` is finite,
contained in `coneIntPoints C`, and generates `coneIntPoints C` over `ℕ`. -/
def IsHilbertBasis {n : ℕ} (C : Set (Fin n → ℝ)) (H : Set (Fin n → ℤ)) : Prop :=
  H.Finite ∧ H ⊆ coneIntPoints C ∧ nonnegIntSpan H = coneIntPoints C

/-- Definitional equality for `IsHilbertBasis`. -/
lemma isHilbertBasis_def {n : ℕ} (C : Set (Fin n → ℝ)) (H : Set (Fin n → ℤ)) :
    IsHilbertBasis C H = (H.Finite ∧ H ⊆ coneIntPoints C ∧ nonnegIntSpan H = coneIntPoints C) := rfl

/-- Equivalence unfolding `IsHilbertBasis`. -/
@[simp, grind =]
lemma isHilbertBasis_iff {n : ℕ} {C : Set (Fin n → ℝ)} {H : Set (Fin n → ℤ)} :
    IsHilbertBasis C H ↔ H.Finite ∧ H ⊆ coneIntPoints C ∧ nonnegIntSpan H = coneIntPoints C :=
  Iff.rfl

/-- Adjoining any lattice point `u ∈ coneIntPoints C` to a Hilbert basis `H` yields another
Hilbert basis `insert u H`. -/
theorem IsHilbertBasis.insert {n : ℕ} {C : Set (Fin n → ℝ)} {H : Set (Fin n → ℤ)}
    {u : Fin n → ℤ} (hH : IsHilbertBasis C H) (hu : u ∈ coneIntPoints C) :
    IsHilbertBasis C (insert u H) := by
  rcases hH with ⟨hfin, hsub, hspan⟩
  refine ⟨hfin.insert u, Set.insert_subset hu hsub, Set.Subset.antisymm ?_ ?_⟩
  · rw [← hspan]
    intro z hz
    rw [mem_nonnegIntSpan_iff] at hz ⊢
    refine AddSubmonoid.closure_induction ?_ (AddSubmonoid.zero_mem _)
      (fun _ _ _ _ ↦ AddSubmonoid.add_mem _) hz
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxH
    · rw [← mem_nonnegIntSpan_iff, hspan]
      exact hu
    · exact AddSubmonoid.subset_closure hxH
  · rw [← hspan]
    exact AddSubmonoid.closure_mono (Set.subset_insert u H)

private lemma addMonoid_fg_fin_int (n : ℕ) : AddMonoid.FG (Fin n → ℤ) := by
  classical
  let ePos : Fin n → (Fin n → ℤ) := fun i ↦ Pi.single i (1 : ℤ)
  let eNeg : Fin n → (Fin n → ℤ) := fun i ↦ -ePos i
  let S : Set (Fin n → ℤ) := Set.range ePos ∪ Set.range eNeg
  refine AddMonoid.fg_iff.mpr ⟨S, ?_, (Set.finite_range _).union (Set.finite_range _)⟩
  rw [eq_top_iff]
  intro z _
  rw [pi_eq_sum_univ' z]
  refine AddSubmonoid.sum_mem _ fun i _ ↦ ?_
  change z i • ePos i ∈ AddSubmonoid.closure S
  rcases le_or_gt 0 (z i) with hzi | hzi
  · have h_eq : z i • ePos i = (z i).toNat • ePos i := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hzi]
    rw [h_eq]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)) _
  · have hneg : 0 ≤ -z i := by omega
    have h_eq : z i • ePos i = (-z i).toNat • eNeg i := by
      change z i • ePos i = (-z i).toNat • (-ePos i)
      rw [← natCast_zsmul, Int.toNat_of_nonneg hneg, smul_neg, neg_smul, neg_neg]
    rw [h_eq]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inr ⟨i, rfl⟩)) _

/-- **Gordan's lemma / Jeroslow's theorem** for rational polyhedral cones: there exists a finite
subset `H : Finset (Fin n → ℤ)` of `coneIntPoints (ratPolyhedralCone G)` whose nonnegative integer
combinations equal `coneIntPoints (ratPolyhedralCone G)`. -/
theorem exists_hilbertBasis_ratPolyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) :
    ∃ H : Finset (Fin n → ℤ),
      (H : Set (Fin n → ℤ)) ⊆ coneIntPoints (ratPolyhedralCone G) ∧
      coneIntPoints (ratPolyhedralCone G) =
        {z | ∃ c : (Fin n → ℤ) → ℕ, z = ∑ h ∈ H, (c h : ℤ) • h} := by
  obtain ⟨G_int, hG_int⟩ := exists_int_matrix_ratPolyhedralCone G
  let φ : (Fin n → ℤ) →+ (Fin m → ℤ) :=
    { toFun := fun z ↦ G_int *ᵥ z
      map_zero' := Matrix.mulVec_zero G_int
      map_add' := Matrix.mulVec_add G_int }
  let P : AddSubmonoid (Fin m → ℤ) :=
    AddMonoidHom.mrange ((Nat.castAddMonoidHom ℤ).compLeft (Fin m))
  have hP_fg : P.FG :=
    AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mpr
      ⟨m, (Nat.castAddMonoidHom ℤ).compLeft (Fin m), rfl⟩
  have hfg : AddMonoid.FG (Fin n → ℤ) := addMonoid_fg_fin_int n
  have hcomap_fg : (P.comap φ).FG := AddSubmonoid.FG.comap hP_fg φ
  obtain ⟨H, hH_closure⟩ := AddSubmonoid.isAddFG_iff.mp hcomap_fg
  have hK_eq : coneIntPoints (ratPolyhedralCone G) = (P.comap φ : Set (Fin n → ℤ)) := by
    rw [hG_int]
    ext z
    simp only [mem_coneIntPoints_iff, mem_polyhedralCone_iff, SetLike.mem_coe,
      AddSubmonoid.mem_comap, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, P, AddMonoidHom.mem_mrange]
    constructor
    · intro hz
      refine ⟨fun i ↦ ((G_int *ᵥ z) i).toNat, ?_⟩
      ext i
      have hzi_real : (0 : ℝ) ≤ ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i := hz i
      have hzi : 0 ≤ (G_int *ᵥ z) i := by
        have hcast : (((G_int *ᵥ z) i : ℤ) : ℝ) =
            ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i := by
          simp [Matrix.mulVec, dotProduct]
        exact_mod_cast (hcast ▸ hzi_real)
      simp [Int.toNat_of_nonneg hzi]
    · rintro ⟨w, hw⟩ i
      have hcast : ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i =
          (((G_int *ᵥ z) i : ℤ) : ℝ) := by simp [Matrix.mulVec, dotProduct]
      change (0 : ℝ) ≤ ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i
      rw [hcast, ← hw]
      exact Nat.cast_nonneg (w i)
  refine ⟨H, ?_, ?_⟩
  · rw [hK_eq, ← hH_closure]
    exact AddSubmonoid.subset_closure
  · ext z
    have hmem1 : z ∈ coneIntPoints (ratPolyhedralCone G) ↔ z ∈ AddSubmonoid.closure (H : Set _) :=
      by rw [hK_eq, ← hH_closure]; rfl
    rw [hmem1, ← mem_nonnegIntSpan_iff, mem_nonnegIntSpan_finset_iff]
    rfl

/-- Every rational polyhedral cone admits a finite Hilbert basis satisfying `IsHilbertBasis`. -/
theorem exists_isHilbertBasis_ratPolyhedralCone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) :
    ∃ H : Set (Fin n → ℤ), IsHilbertBasis (ratPolyhedralCone G) H := by
  obtain ⟨H, hsub, heq⟩ := exists_hilbertBasis_ratPolyhedralCone G
  refine ⟨(H : Set (Fin n → ℤ)), H.finite_toSet, hsub, ?_⟩
  ext z; rw [mem_nonnegIntSpan_finset_iff, heq]; rfl

/-! ### Pointedness, Extreme Points, and Supporting Hyperplanes -/

/-- Any extreme point (vertex) of a homogeneous polyhedral cone `polyhedralCone G` is the origin. -/
theorem eq_zero_of_mem_extremePoints_polyhedralCone {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ∈ (polyhedralCone G).extremePoints ℝ) : x = 0 := by
  rcases hx with ⟨hxC, hextr⟩
  have h1 : (1 / 2 : ℝ) • x ∈ polyhedralCone G := smul_mem_polyhedralCone (by norm_num) hxC
  have h2 : (3 / 2 : ℝ) • x ∈ polyhedralCone G := smul_mem_polyhedralCone (by norm_num) hxC
  have hseg : x ∈ openSegment ℝ ((1 / 2 : ℝ) • x) ((3 / 2 : ℝ) • x) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq : (1 / 2 : ℝ) • x = x := hextr h1 h2 hseg
  ext i
  have hi := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  linarith

/-- The origin is an extreme point of `polyhedralCone G` iff `polyhedralCone G` contains no
nontrivial line (`x ∈ C` and `-x ∈ C` imply `x = 0`, i.e., `0` is not an interior point of a
nontrivial segment in `C`). -/
theorem zero_mem_extremePoints_polyhedralCone_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} :
    (0 : Fin n → ℝ) ∈ (polyhedralCone G).extremePoints ℝ ↔
      ∀ x ∈ polyhedralCone G, -x ∈ polyhedralCone G → x = 0 := by
  rw [mem_extremePoints_iff_left]
  refine ⟨fun ⟨_, hextr⟩ x hx hnegx ↦ ?_, fun hsal ↦ ⟨zero_mem_polyhedralCone G, ?_⟩⟩
  · refine @hextr x hx (-x) hnegx ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hcomb⟩
    have hx₂_eq : x₂ = -(a / b) • x₁ := by
      ext i
      have hi := congrFun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp [hb_ne]
      linarith
    have hneg_x₁ : -x₁ ∈ polyhedralCone G := by
      have hscale : (b / a) • x₂ = -x₁ := by
        rw [hx₂_eq, smul_smul]
        ext i
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have ha_ne : a ≠ 0 := ha.ne'
        have hb_ne : b ≠ 0 := hb.ne'
        field_simp [ha_ne, hb_ne]
      rw [← hscale]
      exact pos_smul_mem_polyhedralCone (div_pos hb ha) hx₂
    exact hsal x₁ hx₁ hneg_x₁

/-- Supporting hyperplane characterization of a pointed rational polyhedral cone: if `0` is an
extreme point of `ratPolyhedralCone G`, there exists a supporting linear functional
`φ : (Fin n → ℝ) →ₗ[ℝ] ℝ` nonnegative on `ratPolyhedralCone G` whose zero locus in the cone is
`{0}`. -/
theorem exists_supporting_linearMap_of_zero_mem_extremePoints {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) ℚ} (h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ) :
    ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ x ∈ ratPolyhedralCone G, 0 ≤ φ x) ∧
      {x ∈ ratPolyhedralCone G | φ x = 0} = {0} := by
  have hsal : ∀ x ∈ ratPolyhedralCone G, -x ∈ ratPolyhedralCone G → x = 0 :=
    (zero_mem_extremePoints_polyhedralCone_iff (G := G.map Rat.cast)).mp h0
  let GR : Matrix (Fin m) (Fin n) ℝ := G.map Rat.cast
  have hker : ∀ x : Fin n → ℝ, GR *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    refine hsal x ?_ ?_
    · rw [mem_ratPolyhedralCone_iff]; change 0 ≤ GR *ᵥ x; rw [hx]
    · rw [mem_ratPolyhedralCone_iff, Matrix.mulVec_neg]
      change 0 ≤ -(GR *ᵥ x); rw [hx, neg_zero]
  let c : Fin n → ℝ := fun j ↦ ∑ i : Fin m, GR i j
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin n, c j • LinearMap.proj j
  have hφ_apply : ∀ x : Fin n → ℝ, φ x = ∑ i : Fin m, (GR *ᵥ x) i := fun x ↦ by
    simp only [φ, c, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine ⟨φ, fun x hx ↦ ?_, ?_⟩
  · rw [hφ_apply]
    exact Finset.sum_nonneg fun i _ ↦ hx i
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hφ0⟩ ↦ ?_,
      fun hx0 ↦ by subst hx0; exact ⟨zero_mem_polyhedralCone _, map_zero φ⟩⟩
    rw [hφ_apply] at hφ0
    exact hker x (funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k).mp hφ0 i (Finset.mem_univ i))

/-- Positive integral additive grading on `coneIntPoints (ratPolyhedralCone G)` when `0` is an
extreme point: there exists `δ : (Fin n → ℤ) →+ ℤ` strictly positive on every nonzero integer point
in `ratPolyhedralCone G`. -/
theorem exists_pos_addMonoidHom_of_zero_mem_extremePoints {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) ℚ} (h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ) :
    ∃ δ : (Fin n → ℤ) →+ ℤ,
      ∀ z ∈ coneIntPoints (ratPolyhedralCone G), z ≠ 0 → 0 < δ z := by
  have hsal : ∀ x ∈ ratPolyhedralCone G, -x ∈ ratPolyhedralCone G → x = 0 :=
    (zero_mem_extremePoints_polyhedralCone_iff (G := G.map Rat.cast)).mp h0
  obtain ⟨G_int, hG_int⟩ := exists_int_matrix_ratPolyhedralCone G
  have hker : ∀ z : Fin n → ℤ, G_int *ᵥ z = 0 → z = 0 := fun z hz ↦ by
    have hz_real : (fun j ↦ (z j : ℝ)) = 0 := by
      refine hsal (fun j ↦ (z j : ℝ)) ?_ ?_
      · rw [hG_int, mem_polyhedralCone_iff]
        intro i
        have hcast : ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i =
            (((G_int *ᵥ z) i : ℤ) : ℝ) := by simp [Matrix.mulVec, dotProduct]
        have hzi0 : (G_int *ᵥ z) i = 0 := congrFun hz i
        change (0 : ℝ) ≤ ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i
        rw [hcast, hzi0, Int.cast_zero]
      · rw [hG_int, mem_polyhedralCone_iff]
        intro i
        have hcast : ((G_int.map Int.cast) *ᵥ -(fun j ↦ (z j : ℝ))) i =
            (-((G_int *ᵥ z) i : ℤ) : ℝ) := by simp [Matrix.mulVec, dotProduct]
        have hzi0 : (G_int *ᵥ z) i = 0 := congrFun hz i
        change (0 : ℝ) ≤ ((G_int.map Int.cast) *ᵥ -(fun j ↦ (z j : ℝ))) i
        rw [hcast, hzi0, Int.cast_zero, neg_zero]
    ext j
    have hj : (z j : ℝ) = (0 : ℝ) := congrFun hz_real j
    exact_mod_cast hj
  let δ : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun z ↦ ∑ i : Fin m, (G_int *ᵥ z) i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib] }
  refine ⟨δ, fun z hz hzne ↦ ?_⟩
  have hz_nonneg : ∀ i : Fin m, 0 ≤ (G_int *ᵥ z) i := fun i ↦ by
    rw [mem_coneIntPoints_iff, hG_int, mem_polyhedralCone_iff] at hz
    have hzi_real : (0 : ℝ) ≤ ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i := hz i
    have hcast : (((G_int *ᵥ z) i : ℤ) : ℝ) =
        ((G_int.map Int.cast) *ᵥ fun j ↦ (z j : ℝ)) i := by
      simp [Matrix.mulVec, dotProduct]
    exact_mod_cast (hcast ▸ hzi_real)
  have hexists : ∃ i : Fin m, 0 < (G_int *ᵥ z) i := by
    by_contra! hall
    exact hzne (hker z (funext fun i ↦ le_antisymm (hall i) (hz_nonneg i)))
  obtain ⟨i₀, hi₀⟩ := hexists
  exact Finset.sum_pos' (fun i _ ↦ hz_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-! ### Theorem 2: Unique Minimal Hilbert Basis of a Pointed Rational Polyhedral Cone -/

private lemma cast_zero_vec (n : ℕ) : (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) = 0 := by
  ext i; simp

private lemma cast_add_vec {n : ℕ} (x y : Fin n → ℤ) :
    (fun i ↦ ((x + y) i : ℝ)) = (fun i ↦ (x i : ℝ)) + (fun i ↦ (y i : ℝ)) := by
  ext i; simp

/-- Every generating subset `H ⊆ coneIntPoints C` satisfying `nonnegIntSpan H = coneIntPoints C`
for an additively closed cone `C` with `0 ∈ C` contains the indecomposable set
`Matrix.hilbertBasis C`. -/
theorem subset_of_nonnegIntSpan_eq_coneIntPoints {n : ℕ} {C : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ C)
    (hadd : ∀ u w, u ∈ C → w ∈ C → u + w ∈ C)
    {H : Set (Fin n → ℤ)} (hH_sub : H ⊆ coneIntPoints C)
    (hspan : nonnegIntSpan H = coneIntPoints C) :
    Matrix.hilbertBasis C ⊆ H := by
  intro z hz
  obtain ⟨hz_ne, hzC, hindec⟩ := (Matrix.mem_hilbertBasis_iff C z).mp hz
  have hz_span : z ∈ AddSubmonoid.closure H := by
    rw [← mem_nonnegIntSpan_iff, hspan, mem_coneIntPoints_iff]; exact hzC
  let P : (Fin n → ℤ) → Prop := fun x ↦
    x ∈ coneIntPoints C ∧ (x = 0 ∨ x ∈ H ∨ ∃ u v : Fin n → ℤ,
      u ∈ coneIntPoints C ∧ v ∈ coneIntPoints C ∧ u ≠ 0 ∧ v ≠ 0 ∧ x = u + v)
  have hP : P z := by
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hz_span
    · exact fun x hx ↦ ⟨hH_sub hx, Or.inr (Or.inl hx)⟩
    · refine ⟨?_, Or.inl rfl⟩
      rw [mem_coneIntPoints_iff, cast_zero_vec]; exact h0
    · rintro x y _ _ ⟨hxK, hx_cases⟩ ⟨hyK, hy_cases⟩
      have hxyK : x + y ∈ coneIntPoints C := by
        rw [mem_coneIntPoints_iff, cast_add_vec]; exact hadd _ _ hxK hyK
      refine ⟨hxyK, ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa using hy_cases
      by_cases hy0 : y = 0
      · subst hy0; simpa using hx_cases
      exact Or.inr (Or.inr ⟨x, y, hxK, hyK, hx0, hy0, rfl⟩)
  rcases hP.2 with rfl | hzH | ⟨u, v, huK, hvK, hu_ne, hv_ne, rfl⟩
  · exact False.elim (hz_ne rfl)
  · exact hzH
  · rcases hindec u v huK hvK rfl with rfl | rfl
    · exact False.elim (hu_ne rfl)
    · exact False.elim (hv_ne rfl)

/-- **Jeroslow–Schrijver theorem (existence and containment of minimal Hilbert basis)**: if `0` is
an extreme point of `ratPolyhedralCone G`, then `Matrix.hilbertBasis (ratPolyhedralCone G)` is a
Hilbert basis of `ratPolyhedralCone G` and is contained in every Hilbert basis of
`ratPolyhedralCone G`. -/
theorem isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) ℚ}
    (h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ) :
    IsHilbertBasis (ratPolyhedralCone G) (Matrix.hilbertBasis (ratPolyhedralCone G)) ∧
      ∀ H : Set (Fin n → ℤ), IsHilbertBasis (ratPolyhedralCone G) H →
        Matrix.hilbertBasis (ratPolyhedralCone G) ⊆ H := by
  have hcont : ∀ H : Set (Fin n → ℤ),
      H ⊆ coneIntPoints (ratPolyhedralCone G) →
      nonnegIntSpan H = coneIntPoints (ratPolyhedralCone G) →
      Matrix.hilbertBasis (ratPolyhedralCone G) ⊆ H :=
    fun H hsub hspan ↦ subset_of_nonnegIntSpan_eq_coneIntPoints
      (zero_mem_polyhedralCone _) (fun _ _ ↦ add_mem_polyhedralCone) hsub hspan
  obtain ⟨H₀, hH₀_fin, hH₀_sub, hH₀_span⟩ := exists_isHilbertBasis_ratPolyhedralCone G
  have hHB_fin : (Matrix.hilbertBasis (ratPolyhedralCone G)).Finite :=
    hH₀_fin.subset (hcont H₀ hH₀_sub hH₀_span)
  have hHB_sub_K : Matrix.hilbertBasis (ratPolyhedralCone G) ⊆
      coneIntPoints (ratPolyhedralCone G) :=
    fun z hz ↦ ((Matrix.mem_hilbertBasis_iff _ z).mp hz).2.1
  obtain ⟨δ, hδ_pos⟩ := exists_pos_addMonoidHom_of_zero_mem_extremePoints h0
  have hHB_span : nonnegIntSpan (Matrix.hilbertBasis (ratPolyhedralCone G)) =
      coneIntPoints (ratPolyhedralCone G) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      rw [mem_nonnegIntSpan_iff] at hz
      refine AddSubmonoid.closure_induction (fun x hx ↦ hHB_sub_K hx) ?_ ?_ hz
      · rw [mem_coneIntPoints_iff, cast_zero_vec]
        exact zero_mem_polyhedralCone (G.map Rat.cast)
      · intro x y _ _ hx hy
        rw [mem_coneIntPoints_iff, cast_add_vec]
        exact add_mem_polyhedralCone hx hy
    · intro z hz
      have hmain : ∀ k : ℕ, ∀ w ∈ coneIntPoints (ratPolyhedralCone G),
          (δ w).toNat = k → w ∈ nonnegIntSpan (Matrix.hilbertBasis (ratPolyhedralCone G)) := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro w hw hwk
          by_cases hw0 : w = 0
          · subst hw0; exact AddSubmonoid.zero_mem _
          · by_cases hw_hb : w ∈ Matrix.hilbertBasis (ratPolyhedralCone G)
            · exact AddSubmonoid.subset_closure hw_hb
            · rw [Matrix.mem_hilbertBasis_iff] at hw_hb
              push Not at hw_hb
              obtain ⟨u, v, huC, hvC, hw_eq, hu_ne, hv_ne⟩ := hw_hb hw0 hw
              have hu_pos : 0 < δ u := hδ_pos u huC hu_ne
              have hv_pos : 0 < δ v := hδ_pos v hvC hv_ne
              have hδw : δ w = δ u + δ v := by rw [hw_eq, map_add]
              rw [hw_eq]
              exact AddSubmonoid.add_mem _
                (ih (δ u).toNat (by omega) u huC rfl)
                (ih (δ v).toNat (by omega) v hvC rfl)
      exact hmain (δ z).toNat z hz rfl
  exact ⟨⟨hHB_fin, hHB_sub_K, hHB_span⟩, fun H hH ↦ hcont H hH.2.1 hH.2.2⟩

/-- **Uniqueness of minimal Hilbert basis**: if `0` is an extreme point of `ratPolyhedralCone G`,
then `Matrix.hilbertBasis (ratPolyhedralCone G)` is the unique minimal element (with respect to `⊆`)
satisfying `IsHilbertBasis (ratPolyhedralCone G)`. -/
theorem existsUnique_minimal_isHilbertBasis {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ}
    (h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ) :
    ∃! H : Set (Fin n → ℤ), Minimal (IsHilbertBasis (ratPolyhedralCone G)) H := by
  obtain ⟨hHB, hleast⟩ := isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints h0
  refine ⟨Matrix.hilbertBasis (ratPolyhedralCone G),
    ⟨hHB, fun H hH _ ↦ hleast H hH⟩, ?_⟩
  intro H ⟨hH, hH_min⟩
  exact Set.Subset.antisymm (hH_min hHB (hleast H hH)) (hleast H hH)

/-- Deleting any element from the minimal Hilbert basis `Matrix.hilbertBasis (ratPolyhedralCone G)`
destroys the Hilbert basis property. -/
theorem not_isHilbertBasis_hilbertBasis_diff_singleton {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ}
    (h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ)
    {h : Fin n → ℤ} (hh : h ∈ Matrix.hilbertBasis (ratPolyhedralCone G)) :
    ¬ IsHilbertBasis (ratPolyhedralCone G) (Matrix.hilbertBasis (ratPolyhedralCone G) \ {h}) := by
  intro hdiff
  exact ((isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints h0).2 _ hdiff hh).2 rfl

/-! ### 1D Benchmark Examples: Line and Half-Line -/

/-- Standard basis vector `e₀ = (1) ∈ ℤ¹` on `Fin 1`. -/
def unitVecFin1 : Fin 1 → ℤ := fun _ ↦ 1

/-- Definitional equality for `unitVecFin1`. -/
lemma unitVecFin1_def : unitVecFin1 = fun _ ↦ 1 := rfl

/-- Evaluation of `unitVecFin1`. -/
@[simp, grind =]
lemma unitVecFin1_apply (i : Fin 1) : unitVecFin1 i = 1 := rfl

private lemma minimal_pair_pos_neg_line {u v : Fin 1 → ℤ} (hu : 0 < u 0) (hv : v 0 < 0)
    (hHB : IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ)) {u, v}) :
    Minimal (IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ))) ({u, v} : Set (Fin 1 → ℤ)) := by
  refine ⟨hHB, fun H hH hsub x hx ↦ ?_⟩
  rcases hx with rfl | rfl
  · by_contra hnot
    have hsub' : H ⊆ {v} := fun y hy ↦ (hsub hy).resolve_left fun hyx ↦ hnot (hyx ▸ hy)
    have h1_mem : unitVecFin1 ∈ AddSubmonoid.closure H := by
      rw [← mem_nonnegIntSpan_iff, hH.2.2]; trivial
    have h1_nonpos : unitVecFin1 0 ≤ 0 := by
      refine AddSubmonoid.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ add_nonpos ha hb) h1_mem
      intro y hy; rw [Set.mem_singleton_iff.mp (hsub' hy)]; exact hv.le
    simp at h1_nonpos
  · by_contra hnot
    have hsub' : H ⊆ {u} := fun y hy ↦ by
      rcases hsub hy with rfl | hyv
      · exact rfl
      · exact False.elim (hnot (Set.mem_singleton_iff.mp hyv ▸ hy))
    have hm1_mem : -unitVecFin1 ∈ AddSubmonoid.closure H := by
      rw [← mem_nonnegIntSpan_iff, hH.2.2]; trivial
    have hm1_nonneg : 0 ≤ (-unitVecFin1) 0 := by
      refine AddSubmonoid.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ add_nonneg ha hb) hm1_mem
      intro y hy; rw [Set.mem_singleton_iff.mp (hsub' hy)]; exact hu.le
    simp at hm1_nonneg

/-- On the 1D line `Set.univ : Set (Fin 1 → ℝ)`, `{unitVecFin1, -unitVecFin1}` is a minimal
Hilbert basis. -/
theorem minimal_isHilbertBasis_line_pm_one :
    Minimal (IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ)))
      ({unitVecFin1, -unitVecFin1} : Set (Fin 1 → ℤ)) := by
  refine minimal_pair_pos_neg_line (by simp) (by simp)
    ⟨(Set.finite_singleton _).insert _, fun _ _ ↦ trivial, ?_⟩
  ext z
  simp only [mem_nonnegIntSpan_iff, mem_coneIntPoints_iff, Set.mem_univ, iff_true]
  rcases le_or_gt 0 (z 0) with hz0 | hz0
  · have hz_eq : z = (z 0).toNat • unitVecFin1 := by
      ext i; fin_cases i; simp [Int.toNat_of_nonneg hz0]
    rw [hz_eq]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inl rfl)) _
  · have hneg : 0 ≤ -z 0 := by omega
    have hz_eq : z = (-z 0).toNat • (-unitVecFin1) := by
      ext i; fin_cases i; simp [Int.toNat_of_nonneg hneg]
    rw [hz_eq]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inr rfl)) _

/-- On the 1D line `Set.univ : Set (Fin 1 → ℝ)`, for coprime integers `1 < p` and `1 < q`,
`{p • unitVecFin1, -(q • unitVecFin1)}` is another minimal Hilbert basis distinct from
`{unitVecFin1, -unitVecFin1}`. -/
theorem minimal_isHilbertBasis_line_coprime {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) :
    Minimal (IsHilbertBasis (Set.univ : Set (Fin 1 → ℝ)))
      ({(p : ℤ) • unitVecFin1, -((q : ℤ) • unitVecFin1)} : Set (Fin 1 → ℤ)) ∧
    ({(p : ℤ) • unitVecFin1, -((q : ℤ) • unitVecFin1)} : Set (Fin 1 → ℤ)) ≠
      {unitVecFin1, -unitVecFin1} := by
  have hspan_one : ∀ k : ℤ, k • unitVecFin1 ∈ AddSubmonoid.closure
      ({(p : ℤ) • unitVecFin1, -((q : ℤ) • unitVecFin1)} : Set (Fin 1 → ℤ)) := by
    intro k
    have hbez : (Nat.gcd p q : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let a : ℤ := k * Nat.gcdA p q
    let b : ℤ := -(k * Nat.gcdB p q)
    let M : ℕ := a.natAbs + b.natAbs
    let c₁ : ℕ := (a + (M : ℤ) * (q : ℤ)).toNat
    let c₂ : ℕ := (b + (M : ℤ) * (p : ℤ)).toNat
    have hc₁_nonneg : 0 ≤ a + (M : ℤ) * (q : ℤ) := by
      have h1 : -a ≤ (a.natAbs : ℤ) := by omega
      have h2 : (a.natAbs : ℤ) ≤ (M : ℤ) * (q : ℤ) := by
        calc
          (a.natAbs : ℤ) ≤ (M : ℤ) * 1 := by rw [mul_one]; dsimp only [M]; omega
          _ ≤ (M : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg M)
      linarith
    have hc₂_nonneg : 0 ≤ b + (M : ℤ) * (p : ℤ) := by
      have h1 : -b ≤ (b.natAbs : ℤ) := by omega
      have h2 : (b.natAbs : ℤ) ≤ (M : ℤ) * (p : ℤ) := by
        calc
          (b.natAbs : ℤ) ≤ (M : ℤ) * 1 := by rw [mul_one]; dsimp only [M]; omega
          _ ≤ (M : ℤ) * (p : ℤ) := mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg M)
      linarith
    have hk_eq : k • unitVecFin1 =
        c₁ • ((p : ℤ) • unitVecFin1) + c₂ • (-((q : ℤ) • unitVecFin1)) := by
      ext i; fin_cases i
      have h1 : (c₁ : ℤ) = a + (M : ℤ) * (q : ℤ) := Int.toNat_of_nonneg hc₁_nonneg
      have h2 : (c₂ : ℤ) = b + (M : ℤ) * (p : ℤ) := Int.toNat_of_nonneg hc₂_nonneg
      change k * 1 = (c₁ : ℤ) * ((p : ℤ) * 1) + (c₂ : ℤ) * -((q : ℤ) * 1)
      rw [h1, h2]; dsimp only [a, b]
      calc
        k * 1 = k * ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by rw [← hbez]
        _ = (k * Nat.gcdA p q + (M : ℤ) * (q : ℤ)) * ((p : ℤ) * 1) +
            (-(k * Nat.gcdB p q) + (M : ℤ) * (p : ℤ)) * -((q : ℤ) * 1) := by ring
    rw [hk_eq]
    exact AddSubmonoid.add_mem _
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inl rfl)) c₁)
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Or.inr rfl)) c₂)
  refine ⟨minimal_pair_pos_neg_line (by simp; omega) (by simp; omega)
    ⟨(Set.finite_singleton _).insert _, fun _ _ ↦ trivial, ?_⟩, ?_⟩
  · ext z
    simp only [mem_nonnegIntSpan_iff, mem_coneIntPoints_iff, Set.mem_univ, iff_true]
    have hz : z = (z 0) • unitVecFin1 := by ext i; fin_cases i; simp
    rw [hz]; exact hspan_one (z 0)
  · intro heq
    have hmem : (p : ℤ) • unitVecFin1 ∈ ({unitVecFin1, -unitVecFin1} : Set (Fin 1 → ℤ)) :=
      heq ▸ Or.inl rfl
    rcases hmem with h1 | hm1
    · have hp1 : (p : ℤ) = 1 := by simpa using congrFun h1 0
      omega
    · have hpm1 : (p : ℤ) = -1 := by simpa using congrFun hm1 0
      omega

/-- `1` cannot be written as a nonnegative integer combination `∑ i, (c i : ℤ) * g i` of integers
strictly greater than `1`. -/
theorem one_ne_sum_nsmul_of_one_lt {l : ℕ} (g : Fin l → ℤ) (hg : ∀ i, 1 < g i)
    (c : Fin l → ℕ) : ∑ i : Fin l, (c i : ℤ) * g i ≠ 1 := by
  intro hsum
  by_cases hall : ∀ i : Fin l, c i = 0
  · simp [hall] at hsum
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hge : 2 ≤ ∑ i : Fin l, (c i : ℤ) * g i := by
      calc
        (2 : ℤ) ≤ (c i₀ : ℤ) * g i₀ := by
          have hc : 1 ≤ (c i₀ : ℤ) := by omega
          have hgi : 2 ≤ g i₀ := hg i₀
          nlinarith
        _ ≤ ∑ i : Fin l, (c i : ℤ) * g i :=
          Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (c i)) (by linarith [hg i]))
            (Finset.mem_univ i₀)
    omega

/-- On the nonnegative half-line `{x : Fin 1 → ℝ | 0 ≤ x 0}`, `{unitVecFin1}` is the unique
minimal Hilbert basis. -/
theorem minimal_isHilbertBasis_nonnegHalfLine :
    Minimal (IsHilbertBasis ({x : Fin 1 → ℝ | 0 ≤ x 0})) ({unitVecFin1} : Set (Fin 1 → ℤ)) ∧
      ∀ H : Set (Fin 1 → ℤ), IsHilbertBasis ({x : Fin 1 → ℝ | 0 ≤ x 0}) H →
        ({unitVecFin1} : Set (Fin 1 → ℤ)) ⊆ H := by
  let G1 : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
  have hcone_eq : ({x : Fin 1 → ℝ | 0 ≤ x 0}) = ratPolyhedralCone G1 := by
    ext x; simp [ratPolyhedralCone, polyhedralCone, G1, Pi.le_def, Matrix.mulVec, dotProduct]
  have h0_extr : (0 : Fin 1 → ℝ) ∈ (ratPolyhedralCone G1).extremePoints ℝ := by
    rw [ratPolyhedralCone_def, zero_mem_extremePoints_polyhedralCone_iff, ← ratPolyhedralCone_def]
    intro x hx hnegx
    rw [← hcone_eq] at hx hnegx
    ext i; fin_cases i
    have h1 : 0 ≤ x 0 := hx
    have h2 : 0 ≤ -x 0 := hnegx
    change x 0 = 0
    linarith
  have hHB_eq : Matrix.hilbertBasis (ratPolyhedralCone G1) = {unitVecFin1} := by
    ext z
    rw [Matrix.mem_hilbertBasis_iff, Set.mem_singleton_iff, ← hcone_eq]
    constructor
    · rintro ⟨hz_ne, hz_nonneg, hindec⟩
      have hz_real : (0 : ℝ) ≤ (z 0 : ℝ) := hz_nonneg
      have hz0_nonneg : 0 ≤ z 0 := by exact_mod_cast hz_real
      have hz0_pos : 0 < z 0 := by
        rcases hz0_nonneg.eq_or_lt with h0 | hpos
        · exfalso; apply hz_ne; ext i; fin_cases i; change z 0 = 0; exact h0.symm
        · exact hpos
      by_cases hz1 : z 0 = 1
      · ext i; fin_cases i; exact hz1
      · let v : Fin 1 → ℤ := fun _ ↦ z 0 - 1
        have huC : (fun j ↦ (unitVecFin1 j : ℝ)) ∈ {x : Fin 1 → ℝ | 0 ≤ x 0} := by simp
        have hvC : (fun j ↦ (v j : ℝ)) ∈ {x : Fin 1 → ℝ | 0 ≤ x 0} := by
          change (0 : ℝ) ≤ ((z 0 - 1 : ℤ) : ℝ)
          exact_mod_cast (by omega : 0 ≤ z 0 - 1)
        have hsum : z = unitVecFin1 + v := by ext i; fin_cases i; simp [v]
        rcases hindec unitVecFin1 v huC hvC hsum with hu0 | hv0
        · have := congrFun hu0 0; simp at this
        · have hv0' : z 0 - 1 = 0 := congrFun hv0 0
          omega
    · rintro rfl
      refine ⟨by intro h; have := congrFun h 0; simp at this, by simp, ?_⟩
      intro u v huC hvC hsum
      have hu_real : (0 : ℝ) ≤ (u 0 : ℝ) := huC
      have hv_real : (0 : ℝ) ≤ (v 0 : ℝ) := hvC
      have hu0 : 0 ≤ u 0 := by exact_mod_cast hu_real
      have hv0 : 0 ≤ v 0 := by exact_mod_cast hv_real
      have h1 : 1 = u 0 + v 0 := congrFun hsum 0
      rcases (by omega : u 0 = 0 ∨ v 0 = 0) with hu_eq | hv_eq
      · left; ext i; fin_cases i; exact hu_eq
      · right; ext i; fin_cases i; exact hv_eq
  obtain ⟨hHB, hleast⟩ := isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints h0_extr
  rw [hHB_eq, ← hcone_eq] at hHB hleast
  exact ⟨⟨hHB, fun H hH _ ↦ hleast H hH⟩, hleast⟩

/-! ### Theorems 3 and 4: Support and Lexicographic Minimization Criteria -/

private lemma coneIntPoints_nonneg_of_nonneg {n : ℕ} {C : Set (Fin n → ℝ)}
    (hnonneg : ∀ x ∈ C, 0 ≤ x) {z : Fin n → ℤ} (hz : z ∈ coneIntPoints C) : 0 ≤ z := fun i ↦ by
  have hi : (0 : ℝ) ≤ (z i : ℝ) := hnonneg _ hz i
  exact_mod_cast hi

private lemma zero_mem_extremePoints_of_nonneg {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ}
    (hnonneg : ∀ x ∈ ratPolyhedralCone G, 0 ≤ x) :
    (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ := by
  rw [ratPolyhedralCone_def, zero_mem_extremePoints_polyhedralCone_iff, ← ratPolyhedralCone_def]
  intro x hx hnegx
  ext i
  exact le_antisymm (neg_nonneg.mp (hnonneg (-x) hnegx i)) (hnonneg x hx i)

/-- If `0 ∈ C`, `∀ x ∈ C, 0 ≤ x`, and `L ⊆ Matrix.hilbertBasis C`, then minimizing support size
over the unpunctured difference `coneIntPoints C \ L` uniquely selects `{0}`, showing why
`(coneIntPoints C \ {0}) \ L` is the nonzero feasible domain for support minimization. -/
theorem argminSet_coneIntPoints_diff_eq_singleton_zero {n : ℕ} {C : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ C) (hnonneg : ∀ x ∈ C, 0 ≤ x)
    {L : Set (Fin n → ℤ)} (hL : L ⊆ Matrix.hilbertBasis C) :
    argminSet (coneIntPoints C \ L) (fun x ↦ (posSupport x).card) = {0} := by
  have h0_mem : (0 : Fin n → ℤ) ∈ coneIntPoints C \ L := by
    refine ⟨by rw [mem_coneIntPoints_iff, cast_zero_vec]; exact h0, fun h0L ↦ ?_⟩
    exact ((Matrix.mem_hilbertBasis_iff C 0).mp (hL h0L)).1 rfl
  ext x
  simp only [mem_argminSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxC, _⟩, hmin⟩
    have hx_nonneg : 0 ≤ x := coneIntPoints_nonneg_of_nonneg hnonneg hxC
    have hcard0 : (posSupport x).card ≤ 0 := by simpa using hmin 0 h0_mem
    exact (posSupport_eq_empty_iff_of_nonneg hx_nonneg).mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0))
  · rintro rfl
    exact ⟨h0_mem, fun y _ ↦ by simp⟩

private lemma exists_outside_summand_of_notMem_hilbertBasis {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) ℚ} (hnonneg : ∀ x ∈ ratPolyhedralCone G, 0 ≤ x)
    {L : Set (Fin n → ℤ)} (hL : L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G))
    {xStar : Fin n → ℤ} (hxC : xStar ∈ coneIntPoints (ratPolyhedralCone G))
    (hne : xStar ≠ 0) (hsupp : ∀ x ∈ L, ¬ posSupport x ⊆ posSupport xStar) :
    ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℕ) (v : Fin n → ℤ),
      xStar = ∑ h ∈ S, (c h : ℤ) • h ∧
      (∀ h ∈ S, 0 < c h ∧ h ∈ Matrix.hilbertBasis (ratPolyhedralCone G) ∧
        0 ≤ h ∧ h ≠ 0 ∧ h ≤ xStar) ∧
      v ∈ S ∧ v ∈ (coneIntPoints (ratPolyhedralCone G) \ {0}) \ L := by
  classical
  let C := ratPolyhedralCone G
  obtain ⟨⟨hHB_fin, hHB_sub, hHB_span⟩, _⟩ :=
    isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints (zero_mem_extremePoints_of_nonneg hnonneg)
  have hL_fin : L.Finite := hHB_fin.subset hL
  let Hfin : Finset (Fin n → ℤ) := hHB_fin.toFinset
  have hx_span : xStar ∈ nonnegIntSpan (Hfin : Set (Fin n → ℤ)) := by
    simpa [Hfin, hHB_span] using hxC
  obtain ⟨c, hc_eq⟩ := mem_nonnegIntSpan_finset_iff.mp hx_span
  let S : Finset (Fin n → ℤ) := Hfin.filter (fun h ↦ 0 < c h)
  have hsum_S : xStar = ∑ h ∈ S, (c h : ℤ) • h := by
    rw [hc_eq, ← Finset.sum_subset (Finset.filter_subset (fun h ↦ 0 < c h) Hfin)]
    intro h hh hnot
    have hc0 : c h = 0 := by
      simp only [Finset.mem_filter, hh, true_and, not_lt, Nat.le_zero] at hnot
      exact hnot
    simp [hc0]
  have hS_props : ∀ h ∈ S, 0 < c h ∧ h ∈ Matrix.hilbertBasis C ∧ 0 ≤ h ∧ h ≠ 0 ∧ h ≤ xStar := by
    intro h hh
    have hc_pos : 0 < c h := (Finset.mem_filter.mp hh).2
    have hh_HB : h ∈ Matrix.hilbertBasis C :=
      hHB_fin.mem_toFinset.mp (Finset.filter_subset (fun w ↦ 0 < c w) Hfin hh)
    have hh_nonneg : 0 ≤ h := coneIntPoints_nonneg_of_nonneg hnonneg (hHB_sub hh_HB)
    have hh_ne : h ≠ 0 := ((Matrix.mem_hilbertBasis_iff C h).mp hh_HB).1
    refine ⟨hc_pos, hh_HB, hh_nonneg, hh_ne, fun i ↦ ?_⟩
    have hch : 1 ≤ (c h : ℤ) := by omega
    rw [hsum_S]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      h i = 1 * h i := (one_mul _).symm
      _ ≤ (c h : ℤ) * h i := mul_le_mul_of_nonneg_right hch (hh_nonneg i)
      _ ≤ ∑ w ∈ S, (c w : ℤ) * w i :=
        Finset.single_le_sum
          (fun w hw ↦ mul_nonneg (Nat.cast_nonneg _)
            ((coneIntPoints_nonneg_of_nonneg hnonneg (hHB_sub
              (hHB_fin.mem_toFinset.mp (Finset.filter_subset _ Hfin hw)))) i)) hh
  have hdiff_nonempty : (S \ hL_fin.toFinset).Nonempty := by
    by_contra hempty
    have hsubL : S ⊆ hL_fin.toFinset :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hS_nonempty : S.Nonempty := by
      by_contra hS0
      rw [Finset.not_nonempty_iff_eq_empty.mp hS0, Finset.sum_empty] at hsum_S
      exact hne hsum_S
    obtain ⟨u, huS⟩ := hS_nonempty
    exact hsupp u (hL_fin.mem_toFinset.mp (hsubL huS))
      (posSupport_mono_of_le (hS_props u huS).2.2.2.2)
  obtain ⟨v, hv_diff⟩ := hdiff_nonempty
  obtain ⟨hvS, hv_not_toFinset⟩ := Finset.mem_sdiff.mp hv_diff
  have hv_not_L : v ∉ L := fun hvL ↦ hv_not_toFinset (hL_fin.mem_toFinset.mpr hvL)
  exact ⟨S, c, v, hsum_S, hS_props, hvS,
    ⟨⟨hHB_sub (hS_props v hvS).2.1, (hS_props v hvS).2.2.2.1⟩, hv_not_L⟩⟩

/-- For a rational polyhedral cone of nonnegative vectors and any known subset
`L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G)`, a nonzero binary vector `xStar ≤ onesVec n` that
minimizes `(posSupport x).card` over `(coneIntPoints (ratPolyhedralCone G) \ {0}) \ L` and avoids
containing `posSupport x` for all `x ∈ L` belongs to `Matrix.hilbertBasis (ratPolyhedralCone G)`. -/
theorem mem_hilbertBasis_of_support_argmin {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ}
    (hnonneg : ∀ x ∈ ratPolyhedralCone G, 0 ≤ x)
    {L : Set (Fin n → ℤ)} (hL : L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G))
    {xStar : Fin n → ℤ}
    (hmin : xStar ∈ argminSet ((coneIntPoints (ratPolyhedralCone G) \ {0}) \ L)
      (fun x ↦ (posSupport x).card))
    (hsupp : ∀ x ∈ L, ¬ posSupport x ⊆ posSupport xStar)
    (hne : xStar ≠ 0) (hle : xStar ≤ onesVec n) :
    xStar ∈ Matrix.hilbertBasis (ratPolyhedralCone G) := by
  classical
  obtain ⟨⟨⟨hxC, _⟩, _⟩, hx_min⟩ := mem_argminSet_iff.mp hmin
  by_contra hx_not_HB
  obtain ⟨S, c, v, hsum_S, hS, hvS, hv_feas⟩ :=
    exists_outside_summand_of_notMem_hilbertBasis hnonneg hL hxC hne hsupp
  have hcv_one : c v = 1 := by
    have hcv_pos : 0 < c v := (hS v hvS).1
    obtain ⟨i₀, hi₀⟩ :=
      (posSupport_nonempty_iff_of_nonneg (hS v hvS).2.2.1).mpr (hS v hvS).2.2.2.1
    rw [mem_posSupport_iff] at hi₀
    have hv_le : (c v : ℤ) * v i₀ ≤ 1 := by
      calc
        (c v : ℤ) * v i₀ ≤ ∑ w ∈ S, (c w : ℤ) * w i₀ :=
          Finset.single_le_sum
            (fun w hw ↦ mul_nonneg (Nat.cast_nonneg _) ((hS w hw).2.2.1 i₀)) hvS
        _ = xStar i₀ := by rw [hsum_S]; simp [Finset.sum_apply]
        _ ≤ 1 := hle i₀
    nlinarith
  have hex_other : ∃ u ∈ S, u ≠ v := by
    by_contra! hall
    have hS_eq : S = {v} := by
      ext u
      exact ⟨fun hu ↦ Finset.mem_singleton.mpr (hall u hu),
        fun hu ↦ Finset.mem_singleton.mp hu ▸ hvS⟩
    rw [hS_eq, Finset.sum_singleton, hcv_one, Nat.cast_one, one_smul] at hsum_S
    exact hx_not_HB (hsum_S ▸ (hS v hvS).2.1)
  obtain ⟨u, huS, huv⟩ := hex_other
  obtain ⟨j₀, hj₀⟩ :=
    (posSupport_nonempty_iff_of_nonneg (hS u huS).2.2.1).mpr (hS u huS).2.2.2.1
  have hj₀_xStar : j₀ ∈ posSupport xStar := posSupport_mono_of_le (hS u huS).2.2.2.2 hj₀
  have hj₀_not_v : j₀ ∉ posSupport v := by
    intro hj₀_v
    rw [mem_posSupport_iff] at hj₀ hj₀_v
    have hsum_two : 2 ≤ xStar j₀ := by
      have hcu : 1 ≤ (c u : ℤ) := by have := (hS u huS).1; omega
      have hcv : 1 ≤ (c v : ℤ) := by omega
      have hpair : ({u, v} : Finset (Fin n → ℤ)) ⊆ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact huS
        · exact Finset.mem_singleton.mp hw' ▸ hvS
      have hpair_sum : ∑ w ∈ ({u, v} : Finset (Fin n → ℤ)), (c w : ℤ) * w j₀ =
          (c u : ℤ) * u j₀ + (c v : ℤ) * v j₀ :=
        Finset.sum_pair (f := fun w ↦ (c w : ℤ) * w j₀) huv
      calc
        (2 : ℤ) ≤ (c u : ℤ) * u j₀ + (c v : ℤ) * v j₀ := by nlinarith
        _ = ∑ w ∈ ({u, v} : Finset (Fin n → ℤ)), (c w : ℤ) * w j₀ := hpair_sum.symm
        _ ≤ ∑ w ∈ S, (c w : ℤ) * w j₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair
            (fun w hw _ ↦ mul_nonneg (Nat.cast_nonneg _) ((hS w hw).2.2.1 j₀))
        _ = xStar j₀ := by rw [hsum_S]; simp [Finset.sum_apply]
    have hx1 : xStar j₀ ≤ 1 := hle j₀
    omega
  have hv_ssub : posSupport v ⊂ posSupport xStar :=
    Finset.ssubset_iff_of_subset (posSupport_mono_of_le (hS v hvS).2.2.2.2) |>.mpr
      ⟨j₀, hj₀_xStar, hj₀_not_v⟩
  exact not_lt_of_ge (hx_min v hv_feas) (Finset.card_lt_card hv_ssub)

/-- For a rational polyhedral cone of nonnegative vectors and any known subset
`L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G)`, a nonzero vector `xStar ≤ 2 • onesVec n` that
lexicographically minimizes `(posSupport x).card` then `∑ i, x i` over
`(coneIntPoints (ratPolyhedralCone G) \ {0}) \ L` and avoids containing `posSupport x` for all
`x ∈ L` belongs to `Matrix.hilbertBasis (ratPolyhedralCone G)`. -/
theorem mem_hilbertBasis_of_lexMin_support_sum {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℚ}
    (hnonneg : ∀ x ∈ ratPolyhedralCone G, 0 ≤ x)
    {L : Set (Fin n → ℤ)} (hL : L ⊆ Matrix.hilbertBasis (ratPolyhedralCone G))
    {xStar : Fin n → ℤ}
    (hlex : xStar ∈ lexMinSet ((coneIntPoints (ratPolyhedralCone G) \ {0}) \ L)
      ![fun x ↦ ((posSupport x).card : ℤ), fun x ↦ ∑ i : Fin n, x i])
    (hsupp : ∀ x ∈ L, ¬ posSupport x ⊆ posSupport xStar)
    (hne : xStar ≠ 0) (hle : xStar ≤ 2 • onesVec n) :
    xStar ∈ Matrix.hilbertBasis (ratPolyhedralCone G) := by
  classical
  let C := ratPolyhedralCone G
  obtain ⟨⟨⟨hxC, _⟩, _⟩, hmin_supp, hmin_sum⟩ := mem_lexMinSet_two_iff.mp hlex
  have hno_double : ∀ y ∈ coneIntPoints C, xStar ≠ 2 • y := by
    intro y hyC hxy
    have hy_nonneg : 0 ≤ y := coneIntPoints_nonneg_of_nonneg hnonneg hyC
    have hy_coord : ∀ i : Fin n, xStar i = 2 * y i := fun i ↦ by
      simpa [two_smul] using congrFun hxy i
    have hy_ne : y ≠ 0 := fun hy0 ↦ hne (by simp [hxy, hy0])
    have hsupp_eq : posSupport y = posSupport xStar := by
      ext i
      rw [mem_posSupport_iff, mem_posSupport_iff, hy_coord i]
      omega
    by_cases hyL : y ∈ L
    · exact hsupp y hyL hsupp_eq.le
    · have hy_feas : y ∈ (coneIntPoints C \ {0}) \ L := ⟨⟨hyC, hy_ne⟩, hyL⟩
      have hsum_le : ∑ i : Fin n, xStar i ≤ ∑ i : Fin n, y i :=
        hmin_sum y hy_feas (by simp [hsupp_eq])
      obtain ⟨i₀, hi₀⟩ := (posSupport_nonempty_iff_of_nonneg hy_nonneg).mpr hy_ne
      rw [mem_posSupport_iff] at hi₀
      have hsum_lt : ∑ i : Fin n, y i < ∑ i : Fin n, xStar i :=
        Finset.sum_lt_sum (fun i _ ↦ by have h0i : 0 ≤ y i := hy_nonneg i; rw [hy_coord i]; omega)
          ⟨i₀, Finset.mem_univ i₀, by rw [hy_coord i₀]; omega⟩
      omega
  by_contra hx_not_HB
  obtain ⟨S, c, v, hsum_S, hS, hvS, hv_feas⟩ :=
    exists_outside_summand_of_notMem_hilbertBasis hnonneg hL hxC hne hsupp
  have hcv_le_two : c v ≤ 2 := by
    obtain ⟨i₀, hi₀⟩ :=
      (posSupport_nonempty_iff_of_nonneg (hS v hvS).2.2.1).mpr (hS v hvS).2.2.2.1
    rw [mem_posSupport_iff] at hi₀
    have hval_le : (c v : ℤ) * v i₀ ≤ 2 := by
      calc
        (c v : ℤ) * v i₀ ≤ ∑ w ∈ S, (c w : ℤ) * w i₀ :=
          Finset.single_le_sum
            (fun w hw ↦ mul_nonneg (Nat.cast_nonneg _) ((hS w hw).2.2.1 i₀)) hvS
        _ = xStar i₀ := by rw [hsum_S]; simp [Finset.sum_apply]
        _ ≤ 2 := by simpa [onesVec] using hle i₀
    nlinarith
  have hex_other : ∃ u ∈ S, u ≠ v := by
    by_contra! hall
    have hS_eq : S = {v} := by
      ext u
      exact ⟨fun hu ↦ Finset.mem_singleton.mpr (hall u hu),
        fun hu ↦ Finset.mem_singleton.mp hu ▸ hvS⟩
    have hcv_pos : 0 < c v := (hS v hvS).1
    rcases (by omega : c v = 1 ∨ c v = 2) with hcv1 | hcv2
    · rw [hS_eq, Finset.sum_singleton, hcv1, Nat.cast_one, one_smul] at hsum_S
      exact hx_not_HB (hsum_S ▸ (hS v hvS).2.1)
    · rw [hS_eq, Finset.sum_singleton, hcv2] at hsum_S
      exact hno_double v hv_feas.1.1 (by simpa [two_smul] using hsum_S)
  obtain ⟨u, huS, huv⟩ := hex_other
  have hv_supp_sub : posSupport v ⊆ posSupport xStar := posSupport_mono_of_le (hS v hvS).2.2.2.2
  have hcard_le : ((posSupport xStar).card : ℤ) ≤ ((posSupport v).card : ℤ) := hmin_supp v hv_feas
  have hcard_eq_nat : (posSupport v).card = (posSupport xStar).card :=
    le_antisymm (Finset.card_le_card hv_supp_sub) (by omega)
  have hv_sum_ge : ∑ i : Fin n, xStar i ≤ ∑ i : Fin n, v i :=
    hmin_sum v hv_feas (by exact_mod_cast hcard_eq_nat)
  obtain ⟨j₀, hj₀⟩ :=
    (posSupport_nonempty_iff_of_nonneg (hS u huS).2.2.1).mpr (hS u huS).2.2.2.1
  rw [mem_posSupport_iff] at hj₀
  have hstrict_at_j₀ : v j₀ < xStar j₀ := by
    have hcu : 1 ≤ (c u : ℤ) := by have := (hS u huS).1; omega
    have hcv : 1 ≤ (c v : ℤ) := by have := (hS v hvS).1; omega
    have hpair : ({u, v} : Finset (Fin n → ℤ)) ⊆ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact huS
      · exact Finset.mem_singleton.mp hw' ▸ hvS
    have hpair_sum : ∑ w ∈ ({u, v} : Finset (Fin n → ℤ)), (c w : ℤ) * w j₀ =
        (c u : ℤ) * u j₀ + (c v : ℤ) * v j₀ :=
      Finset.sum_pair (f := fun w ↦ (c w : ℤ) * w j₀) huv
    have hv_nonneg : 0 ≤ v j₀ := (hS v hvS).2.2.1 j₀
    calc
      v j₀ < (c u : ℤ) * u j₀ + (c v : ℤ) * v j₀ := by nlinarith
      _ = ∑ w ∈ ({u, v} : Finset (Fin n → ℤ)), (c w : ℤ) * w j₀ := hpair_sum.symm
      _ ≤ ∑ w ∈ S, (c w : ℤ) * w j₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun w hw _ ↦ mul_nonneg (Nat.cast_nonneg _) ((hS w hw).2.2.1 j₀))
      _ = xStar j₀ := by rw [hsum_S]; simp [Finset.sum_apply]
  have hsum_lt : ∑ j : Fin n, v j < ∑ j : Fin n, xStar j :=
    Finset.sum_lt_sum (fun j _ ↦ (hS v hvS).2.2.2.2 j) ⟨j₀, Finset.mem_univ j₀, hstrict_at_j₀⟩
  omega

/-! ### Kernel-Orthant Cone and Support Dominance -/

/-- The nonnegative kernel cone `C = {x : Fin n → ℝ | 0 ≤ x ∧ (A'.map Rat.cast) *ᵥ x = 0}`
associated with a rational matrix `A' : Matrix (Fin m) (Fin n) ℚ`. -/
def kernelNonnegCone {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  {x | 0 ≤ x ∧ (A'.map Rat.cast) *ᵥ x = 0}

/-- Definitional equality for `kernelNonnegCone`. -/
lemma kernelNonnegCone_def {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℚ) :
    kernelNonnegCone A' = {x | 0 ≤ x ∧ (A'.map Rat.cast) *ᵥ x = 0} := rfl

/-- Membership in `kernelNonnegCone A'` holds iff `0 ≤ x` and `(A'.map Rat.cast) *ᵥ x = 0`. -/
@[simp, grind =]
lemma mem_kernelNonnegCone_iff {m n : ℕ} {A' : Matrix (Fin m) (Fin n) ℚ} {x : Fin n → ℝ} :
    x ∈ kernelNonnegCone A' ↔ 0 ≤ x ∧ (A'.map Rat.cast) *ᵥ x = 0 := Iff.rfl

/-- Characterization of integer points in `kernelNonnegCone A'`: `0 ≤ z` and
`A' *ᵥ (fun i ↦ (z i : ℚ)) = 0`. -/
lemma mem_coneIntPoints_kernelNonnegCone_iff {m n : ℕ} {A' : Matrix (Fin m) (Fin n) ℚ}
    {z : Fin n → ℤ} :
    z ∈ coneIntPoints (kernelNonnegCone A') ↔
      0 ≤ z ∧ A' *ᵥ (fun i ↦ (z i : ℚ)) = 0 := by
  rw [mem_coneIntPoints_iff, mem_kernelNonnegCone_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h i
      have hi : (0 : ℝ) ≤ (z i : ℝ) := h i
      exact_mod_cast hi
    · intro h i
      have hi : (0 : ℤ) ≤ z i := h i
      change (0 : ℝ) ≤ (z i : ℝ)
      exact_mod_cast hi
  · constructor
    · intro h
      ext i
      have hi : ((A'.map Rat.cast) *ᵥ fun j ↦ (z j : ℝ)) i = 0 := congrFun h i
      have hcast : (((A' *ᵥ fun j ↦ (z j : ℚ)) i : ℚ) : ℝ) =
          ((A'.map Rat.cast) *ᵥ fun j ↦ (z j : ℝ)) i := by
        simp [Matrix.mulVec, dotProduct]
      have hq : (((A' *ᵥ fun j ↦ (z j : ℚ)) i : ℚ) : ℝ) = (0 : ℝ) := hcast.trans hi
      exact_mod_cast hq
    · intro h
      ext i
      have hi := congrArg (Rat.cast : ℚ → ℝ) (congrFun h i)
      simpa [Matrix.mulVec, dotProduct] using hi

/-- Every `kernelNonnegCone A'` is a rational polyhedral cone `ratPolyhedralCone G` for an explicit
`(n + 2 * m) × n` rational matrix `G`. -/
theorem exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone {m n : ℕ}
    (A' : Matrix (Fin m) (Fin n) ℚ) :
    ∃ G : Matrix (Fin (n + (m + m))) (Fin n) ℚ,
      kernelNonnegCone A' = ratPolyhedralCone G := by
  let e : Fin (n + (m + m)) ≃ Fin n ⊕ (Fin m ⊕ Fin m) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let G : Matrix (Fin (n + (m + m))) (Fin n) ℚ :=
    Matrix.of fun r j ↦
      match e r with
      | Sum.inl k => if k = j then 1 else 0
      | Sum.inr (Sum.inl i) => A' i j
      | Sum.inr (Sum.inr i) => -A' i j
  refine ⟨G, ?_⟩
  ext x
  rw [mem_kernelNonnegCone_iff, mem_ratPolyhedralCone_iff]
  constructor
  · rintro ⟨hx0, hAx⟩ r
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, G, Matrix.map_apply, Matrix.of_apply]
    rcases hr : e r with k | (i | i)
    · rw [Finset.sum_eq_single k]
      · simpa using hx0 k
      · intro j _ hjk
        have hne : k ≠ j := Ne.symm hjk
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
    · have hi : ((A'.map Rat.cast) *ᵥ x) i = 0 := congrFun hAx i
      simpa [Matrix.mulVec, dotProduct] using hi.ge
    · have hi : ((A'.map Rat.cast) *ᵥ x) i = 0 := congrFun hAx i
      have hneg : ∑ j : Fin n, ((-A' i j : ℚ) : ℝ) * x j = -(((A'.map Rat.cast) *ᵥ x) i) := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      dsimp only
      rw [hneg, hi, neg_zero]
  · intro hG
    refine ⟨fun k ↦ ?_, funext fun i ↦ ?_⟩
    · have hr := hG (e.symm (Sum.inl k))
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, G, Matrix.map_apply, Matrix.of_apply,
        Equiv.apply_symm_apply] at hr
      rw [Finset.sum_eq_single k] at hr
      · simpa using hr
      · intro j _ hjk
        have hne : k ≠ j := Ne.symm hjk
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
    · have hpos := hG (e.symm (Sum.inr (Sum.inl i)))
      have hneg := hG (e.symm (Sum.inr (Sum.inr i)))
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, G, Matrix.map_apply, Matrix.of_apply,
        Equiv.apply_symm_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
        at hpos hneg
      exact le_antisymm hneg hpos

/-- The origin is an extreme point of `kernelNonnegCone A'`. -/
theorem zero_mem_extremePoints_kernelNonnegCone {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℚ) :
    (0 : Fin n → ℝ) ∈ (kernelNonnegCone A').extremePoints ℝ := by
  obtain ⟨G, hG⟩ := exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone A'
  rw [hG]
  exact zero_mem_extremePoints_of_nonneg fun x hx ↦ by rw [← hG] at hx; exact hx.1

/-- `Matrix.hilbertBasis (kernelNonnegCone A')` is the unique minimal Hilbert basis of
`kernelNonnegCone A'`. -/
theorem isHilbertBasis_hilbertBasis_kernelNonnegCone {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℚ) :
    IsHilbertBasis (kernelNonnegCone A') (Matrix.hilbertBasis (kernelNonnegCone A')) ∧
      ∀ H : Set (Fin n → ℤ), IsHilbertBasis (kernelNonnegCone A') H →
        Matrix.hilbertBasis (kernelNonnegCone A') ⊆ H := by
  obtain ⟨G, hG⟩ := exists_rat_matrix_kernelNonnegCone_eq_ratPolyhedralCone A'
  have h0 : (0 : Fin n → ℝ) ∈ (ratPolyhedralCone G).extremePoints ℝ := by
    rw [← hG]; exact zero_mem_extremePoints_kernelNonnegCone A'
  simpa [← hG] using isHilbertBasis_hilbertBasis_of_zero_mem_extremePoints h0

/-- If `v ≤ onesVec n` belongs to the minimal Hilbert basis
`Matrix.hilbertBasis (kernelNonnegCone A')`, then no vector `u ≠ v` with
`posSupport v ⊆ posSupport u` can belong to `Matrix.hilbertBasis (kernelNonnegCone A')`. -/
theorem notMem_hilbertBasis_kernelNonnegCone_of_support_subset {m n : ℕ}
    (A' : Matrix (Fin m) (Fin n) ℚ) {v u : Fin n → ℤ}
    (hv : v ∈ Matrix.hilbertBasis (kernelNonnegCone A'))
    (hv_le : v ≤ onesVec n) (hne : u ≠ v) (hsupp : posSupport v ⊆ posSupport u) :
    u ∉ Matrix.hilbertBasis (kernelNonnegCone A') := by
  intro hu
  obtain ⟨hv_ne, hvC, _⟩ := (Matrix.mem_hilbertBasis_iff _ v).mp hv
  obtain ⟨_, huC, hu_indec⟩ := (Matrix.mem_hilbertBasis_iff _ u).mp hu
  obtain ⟨hv_nonneg, hv_ker⟩ := mem_coneIntPoints_kernelNonnegCone_iff.mp hvC
  obtain ⟨hu_nonneg, hu_ker⟩ := mem_coneIntPoints_kernelNonnegCone_iff.mp huC
  let w : Fin n → ℤ := u - v
  have hw_nonneg : 0 ≤ w := fun i ↦ by
    change 0 ≤ u i - v i
    by_cases hvi : 0 < v i
    · have hui : 0 < u i := mem_posSupport_iff.mp (hsupp (mem_posSupport_iff.mpr hvi))
      have hv1 : v i ≤ 1 := hv_le i
      omega
    · have hv0 : v i = 0 := le_antisymm (not_lt.mp hvi) (hv_nonneg i)
      have hu0 : 0 ≤ u i := hu_nonneg i
      omega
  have hwC : (fun i ↦ (w i : ℝ)) ∈ kernelNonnegCone A' := by
    rw [← mem_coneIntPoints_iff, mem_coneIntPoints_kernelNonnegCone_iff]
    refine ⟨hw_nonneg, ?_⟩
    have hsub : (fun i ↦ (w i : ℚ)) = (fun i ↦ (u i : ℚ)) - (fun i ↦ (v i : ℚ)) := by
      ext i; simp [w]
    rw [hsub, Matrix.mulVec_sub, hu_ker, hv_ker, sub_zero]
  have hu_eq : u = v + w := by ext i; simp [w]
  rcases hu_indec v w hvC hwC hu_eq with hv0 | hw0
  · exact hv_ne hv0
  · refine hne ?_
    ext i
    have hi : u i - v i = 0 := congrFun hw0 i
    omega

end Papers.arxiv_2507_16464
