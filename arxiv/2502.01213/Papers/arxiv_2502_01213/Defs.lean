module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Fadaee, Hoger Ghahramani, Ayyoub
   Majidi, "Characterization of Lie centralizable mappings on B(X)", arXiv:2502.01213,
   https://arxiv.org/abs/2502.01213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lie Centralizers, Commuting Maps, and Central-Unit Commutativity on Banach Algebras

This module formalizes the foundational ring-theoretic and complex Banach-algebraic definitions and
lemmas from Behrooz Fadaee, Hoger Ghahramani, and Ayyoub Majidi, *Characterization of Lie
centralizable mappings on $\mathcal{B}(\mathcal{X})$* (`arXiv:2502.01213`), in Lean with standard
axioms.

Given an associative ring `U` equipped with the ring commutator `⁅a, b⁆ = a * b - b * a`, we define
Lie centralizers, additive maps Lie centralizable at a fixed product element `w` (condition
$(\mathbf{L}_w)$), non-trivial idempotents, and commuting maps. Over $\mathbb{C}$, we establish the
bidirectional bridge between condition $(\mathbf{L}_w)$ and maps of the form
`φ a = c • a + μ a` with `μ` valued in the scalar multiples of `1 : U`, as well as the complex
Banach-algebra unit decomposition and the result that any additive map Lie centralizable at an
invertible central element of a unital complex Banach algebra is a commuting map.

## Main declarations

* `Papers.arxiv_2502_01213.IsLieCentralizer`: additive maps `φ : U →+ U` satisfying
  `φ ⁅a, b⁆ = ⁅φ a, b⁆` for all `a, b : U`.
* `Papers.arxiv_2502_01213.IsLieCentralizableAt`: condition $(\mathbf{L}_w)$ requiring
  `φ ⁅a, b⁆ = ⁅φ a, b⁆` and `⁅φ a, b⁆ = ⁅a, φ b⁆` whenever `a * b = w`.
* `Papers.arxiv_2502_01213.IsNontrivialIdempotent`: idempotent elements `P` with `P ≠ 0` and
  `P ≠ 1`.
* `Papers.arxiv_2502_01213.IsCommutingFun`: maps `θ : U → U` satisfying `⁅θ a, a⁆ = 0` for all
  `a : U`, together with polarization (`IsCommutingFun.lie_left_eq_right`) for additive maps.
* `Papers.arxiv_2502_01213.lie_mem_span_singleton_one_left`,
  `Papers.arxiv_2502_01213.lie_mem_span_singleton_one_right`: vanishing of commutators with
  elements of `Submodule.span ℂ {(1 : U)}`.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_of_eq_smul_add_central`,
  `Papers.arxiv_2502_01213.central_apply_lie_eq_zero_of_isLieCentralizableAt`: equivalence steps
  between condition $(\mathbf{L}_w)$ and standard scalar-plus-central decompositions.
* `Papers.arxiv_2502_01213.isUnit_natCast_sub_of_norm_lt`,
  `Papers.arxiv_2502_01213.exists_isUnit_add_isUnit`: invertibility of `(n : U) - a` when
  `‖a‖ < n` and decomposition of every element of a unital complex Banach algebra as a sum of two
  units.
* `Papers.arxiv_2502_01213.isCommutingFun_of_forall_isUnit`: an additive map on a unital complex
  Banach algebra that commutes with every unit is a commuting map.
* `Papers.arxiv_2502_01213.map_mul_self_of_isLieCentralizableAt_center_isUnit`: unit
  commutativity `φ a * a = a * φ a` when `φ` satisfies $(\mathbf{L}_w)$ at a central unit `w`.
* `Papers.arxiv_2502_01213.isCommutingFun_of_isLieCentralizableAt_center_isUnit`: every additive
  map on a unital complex Banach algebra satisfying $(\mathbf{L}_w)$ at an invertible central
  element `w` is a commuting map.

## Source correspondence

* Section 1 (`main.tex`, lines 86–88): `IsLieCentralizer`, `isLieCentralizer_iff_right`,
  `IsLieCentralizableAt`, and `IsNontrivialIdempotent` (also recalled at line 459).
* Section 2 & Section 3 (`main.tex`, lines 437–445 and 497–505):
  `lie_mem_span_singleton_one_left`, `lie_mem_span_singleton_one_right`,
  `isLieCentralizableAt_of_eq_smul_add_central`, and
  `central_apply_lie_eq_zero_of_isLieCentralizableAt`.
* Section 3 (`main.tex`, line 475): `IsCommutingFun`, `isCommutingFun_iff_mul_eq`,
  `IsCommutingFun.lie_left_eq_right`, and `IsLieCentralizer.isCommutingFun`.
* Lemma `\label{banach}` (`main.tex`, lines 478–491):
  `isCommutingFun_of_isLieCentralizableAt_center_isUnit`, together with the Banach-algebra unit
  helpers `isUnit_natCast_sub_of_norm_lt` and `exists_isUnit_add_isUnit`.
* Equation `\label{inverse}` (`main.tex`, lines 485–487):
  `map_mul_self_of_isLieCentralizableAt_center_isUnit`.
* Post-lemma remark (`main.tex`, line 492): `isCommutingFun_of_forall_isUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01213

/-! ### Associative commutator helpers -/

private lemma lie_swap {U : Type*} [Ring U] (a b : U) : ⁅b, a⁆ = -⁅a, b⁆ := by
  simp only [Ring.lie_def, neg_sub]

private lemma lie_add_left {U : Type*} [Ring U] (a b c : U) :
    ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private lemma lie_add_right {U : Type*} [Ring U] (a b c : U) :
    ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private lemma lie_smul_left {U : Type*} [Ring U] [Algebra ℂ U] (c : ℂ) (a b : U) :
    ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_smul_right {U : Type*} [Ring U] [Algebra ℂ U] (c : ℂ) (a b : U) :
    ⁅a, c • b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

/-! ### Lie centralizers and condition `(L_w)` -/

/-- An additive map `φ : U →+ U` on an associative ring `U` is a Lie centralizer if
`φ ⁅a, b⁆ = ⁅φ a, b⁆` for all `a, b : U`, where `⁅a, b⁆ = a * b - b * a` is the ring
commutator. -/
def IsLieCentralizer {U : Type*} [Ring U] (φ : U →+ U) : Prop :=
  ∀ a b : U, φ ⁅a, b⁆ = ⁅φ a, b⁆

/-- Definitional unfolding of `IsLieCentralizer`. -/
theorem isLieCentralizer_def {U : Type*} [Ring U] (φ : U →+ U) :
    IsLieCentralizer φ = ∀ a b : U, φ ⁅a, b⁆ = ⁅φ a, b⁆ := by
  rfl

@[simp, grind =]
theorem isLieCentralizer_iff {U : Type*} [Ring U] {φ : U →+ U} :
    IsLieCentralizer φ ↔ ∀ a b : U, φ ⁅a, b⁆ = ⁅φ a, b⁆ := by
  rfl

/-- An additive map `φ : U →+ U` on an associative ring `U` is a Lie centralizer if and only if
`φ ⁅a, b⁆ = ⁅a, φ b⁆` for all `a, b : U`. -/
theorem isLieCentralizer_iff_right {U : Type*} [Ring U] {φ : U →+ U} :
    IsLieCentralizer φ ↔ ∀ a b : U, φ ⁅a, b⁆ = ⁅a, φ b⁆ := by
  constructor
  · intro h a b
    have hba := h b a
    rw [lie_swap a b, map_neg, lie_swap a (φ b)] at hba
    exact neg_inj.mp hba
  · intro h a b
    have hba := h b a
    rw [lie_swap a b, map_neg, lie_swap (φ a) b] at hba
    exact neg_inj.mp hba

/-- An additive map `φ : U →+ U` on an associative ring `U` is Lie centralizable at `w : U` if
`φ ⁅a, b⁆ = ⁅φ a, b⁆` and `⁅φ a, b⁆ = ⁅a, φ b⁆` for all `a, b : U` satisfying `a * b = w`. -/
def IsLieCentralizableAt {U : Type*} [Ring U] (w : U) (φ : U →+ U) : Prop :=
  ∀ a b : U, a * b = w → φ ⁅a, b⁆ = ⁅φ a, b⁆ ∧ ⁅φ a, b⁆ = ⁅a, φ b⁆

/-- Definitional unfolding of `IsLieCentralizableAt`. -/
theorem isLieCentralizableAt_def {U : Type*} [Ring U] (w : U) (φ : U →+ U) :
    IsLieCentralizableAt w φ =
      ∀ a b : U, a * b = w → φ ⁅a, b⁆ = ⁅φ a, b⁆ ∧ ⁅φ a, b⁆ = ⁅a, φ b⁆ := by
  rfl

@[simp, grind =]
theorem isLieCentralizableAt_iff {U : Type*} [Ring U] {w : U} {φ : U →+ U} :
    IsLieCentralizableAt w φ ↔
      ∀ a b : U, a * b = w → φ ⁅a, b⁆ = ⁅φ a, b⁆ ∧ ⁅φ a, b⁆ = ⁅a, φ b⁆ := by
  rfl

/-- Left Lie-centralizer identity `φ ⁅a, b⁆ = ⁅φ a, b⁆` from `IsLieCentralizableAt w φ` when
`a * b = w`. -/
theorem IsLieCentralizableAt.map_lie_left {U : Type*} [Ring U] {w : U} {φ : U →+ U}
    (h : IsLieCentralizableAt w φ) {a b : U} (hab : a * b = w) :
    φ ⁅a, b⁆ = ⁅φ a, b⁆ :=
  (h a b hab).1

/-- Right Lie-centralizer identity `φ ⁅a, b⁆ = ⁅a, φ b⁆` from `IsLieCentralizableAt w φ` when
`a * b = w`. -/
theorem IsLieCentralizableAt.map_lie_right {U : Type*} [Ring U] {w : U} {φ : U →+ U}
    (h : IsLieCentralizableAt w φ) {a b : U} (hab : a * b = w) :
    φ ⁅a, b⁆ = ⁅a, φ b⁆ :=
  (h a b hab).1.trans (h a b hab).2

/-- Balanced commutator identity `⁅φ a, b⁆ = ⁅a, φ b⁆` from `IsLieCentralizableAt w φ` when
`a * b = w`. -/
theorem IsLieCentralizableAt.lie_left_eq_right {U : Type*} [Ring U] {w : U} {φ : U →+ U}
    (h : IsLieCentralizableAt w φ) {a b : U} (hab : a * b = w) :
    ⁅φ a, b⁆ = ⁅a, φ b⁆ :=
  (h a b hab).2

/-- Every Lie centralizer on a ring `U` is Lie centralizable at every element `w : U`. -/
theorem IsLieCentralizer.isLieCentralizableAt {U : Type*} [Ring U] {φ : U →+ U}
    (h : IsLieCentralizer φ) (w : U) :
    IsLieCentralizableAt w φ :=
  fun a b _ ↦ ⟨h a b, (h a b).symm.trans (isLieCentralizer_iff_right.mp h a b)⟩

/-! ### Non-trivial idempotents -/

/-- An element `P` of a semiring `U` is a non-trivial idempotent if `P * P = P`, `P ≠ 0`, and
`P ≠ 1`. -/
def IsNontrivialIdempotent {U : Type*} [Semiring U] (P : U) : Prop :=
  IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1

/-- Definitional unfolding of `IsNontrivialIdempotent`. -/
theorem isNontrivialIdempotent_def {U : Type*} [Semiring U] (P : U) :
    IsNontrivialIdempotent P = (IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1) := by
  rfl

@[simp, grind =]
theorem isNontrivialIdempotent_iff {U : Type*} [Semiring U] {P : U} :
    IsNontrivialIdempotent P ↔ IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1 := by
  rfl

/-! ### Commuting maps -/

/-- A map `θ : U → U` on an associative ring `U` is a commuting map if `⁅θ a, a⁆ = 0` for all
`a : U`. -/
def IsCommutingFun {U : Type*} [Ring U] (θ : U → U) : Prop :=
  ∀ a : U, ⁅θ a, a⁆ = 0

/-- Definitional unfolding of `IsCommutingFun`. -/
theorem isCommutingFun_def {U : Type*} [Ring U] (θ : U → U) :
    IsCommutingFun θ = ∀ a : U, ⁅θ a, a⁆ = 0 := by
  rfl

@[simp, grind =]
theorem isCommutingFun_iff {U : Type*} [Ring U] {θ : U → U} :
    IsCommutingFun θ ↔ ∀ a : U, ⁅θ a, a⁆ = 0 := by
  rfl

/-- Characterization of commuting maps via multiplicative commutativity `θ a * a = a * θ a`. -/
theorem isCommutingFun_iff_mul_eq {U : Type*} [Ring U] {θ : U → U} :
    IsCommutingFun θ ↔ ∀ a : U, θ a * a = a * θ a := by
  simp only [isCommutingFun_iff, Ring.lie_def, sub_eq_zero]

/-- Linearization (polarization) of an additive commuting map: if `φ : U →+ U` satisfies
`⁅φ x, x⁆ = 0` for all `x : U`, then `⁅φ a, b⁆ = ⁅a, φ b⁆` for all `a, b : U`. -/
theorem IsCommutingFun.lie_left_eq_right {U : Type*} [Ring U] {φ : U →+ U}
    (hφ : IsCommutingFun φ) (a b : U) :
    ⁅φ a, b⁆ = ⁅a, φ b⁆ := by
  have key : ⁅φ a, b⁆ - ⁅a, φ b⁆ = ⁅φ (a + b), a + b⁆ - ⁅φ a, a⁆ - ⁅φ b, b⁆ := by
    rw [map_add]
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  rw [hφ (a + b), hφ a, hφ b, sub_zero, sub_zero] at key
  exact sub_eq_zero.mp key

/-- Every Lie centralizer on an associative ring `U` is a commuting map. -/
theorem IsLieCentralizer.isCommutingFun {U : Type*} [Ring U] {φ : U →+ U}
    (hφ : IsLieCentralizer φ) :
    IsCommutingFun φ := by
  intro a
  have ha : ⁅a, a⁆ = 0 := by simp [Ring.lie_def]
  rw [← hφ a a, ha, map_zero]

/-! ### Scalar-identity submodule bridges -/

/-- Elements in the complex span of `(1 : U)` have zero left commutator with every element of
`U`. -/
theorem lie_mem_span_singleton_one_left {U : Type*} [Ring U] [Algebra ℂ U] {z : U}
    (hz : z ∈ Submodule.span ℂ {(1 : U)}) (b : U) :
    ⁅z, b⁆ = 0 := by
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  simp [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Elements in the complex span of `(1 : U)` have zero right commutator with every element of
`U`. -/
theorem lie_mem_span_singleton_one_right {U : Type*} [Ring U] [Algebra ℂ U] (a : U) {z : U}
    (hz : z ∈ Submodule.span ℂ {(1 : U)}) :
    ⁅a, z⁆ = 0 := by
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  simp [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Any additive map of the form `φ a = c • a + μ a` with `μ` valued in the scalar multiples of
`1 : U` and `μ ⁅a, b⁆ = 0` whenever `a * b = w` is Lie centralizable at `w`. -/
theorem isLieCentralizableAt_of_eq_smul_add_central {U : Type*} [Ring U] [Algebra ℂ U] {w : U}
    {φ : U →+ U} (c : ℂ) (μ : U →+ Submodule.span ℂ {(1 : U)})
    (hφ : ∀ a : U, φ a = c • a + (μ a : U))
    (hμ : ∀ a b : U, a * b = w → μ ⁅a, b⁆ = 0) :
    IsLieCentralizableAt w φ := by
  intro a b hab
  have hφ_lie : φ ⁅a, b⁆ = c • ⁅a, b⁆ := by
    rw [hφ ⁅a, b⁆, hμ a b hab, ZeroMemClass.coe_zero, add_zero]
  have hleft : ⁅φ a, b⁆ = c • ⁅a, b⁆ := by
    rw [hφ a, lie_add_left, lie_smul_left, lie_mem_span_singleton_one_left (μ a).2 b, add_zero]
  have hright : ⁅a, φ b⁆ = c • ⁅a, b⁆ := by
    rw [hφ b, lie_add_right, lie_smul_right, lie_mem_span_singleton_one_right a (μ b).2, add_zero]
  exact ⟨hφ_lie.trans hleft.symm, hleft.trans hright.symm⟩

/-- If `φ : U →+ U` is Lie centralizable at `w` and decomposes as `φ a = c • a + μ a` with `μ`
valued in `Submodule.span ℂ {(1 : U)}`, then `μ ⁅a, b⁆ = 0` whenever `a * b = w`. -/
theorem central_apply_lie_eq_zero_of_isLieCentralizableAt {U : Type*} [Ring U] [Algebra ℂ U]
    {w : U} {φ : U →+ U} (hL : IsLieCentralizableAt w φ) (c : ℂ)
    (μ : U →+ Submodule.span ℂ {(1 : U)}) (hφ : ∀ a : U, φ a = c • a + (μ a : U))
    {a b : U} (hab : a * b = w) :
    μ ⁅a, b⁆ = 0 := by
  apply Subtype.ext
  change (μ ⁅a, b⁆ : U) = 0
  have h1 : c • ⁅a, b⁆ + (μ ⁅a, b⁆ : U) = ⁅φ a, b⁆ := by
    rw [← hφ ⁅a, b⁆, hL.map_lie_left hab]
  rw [hφ a, lie_add_left, lie_smul_left,
    lie_mem_span_singleton_one_left (μ a).2 b, add_zero] at h1
  exact add_left_cancel (h1.trans (add_zero (c • ⁅a, b⁆)).symm)

/-! ### Complex Banach-algebra unit decomposition and central-unit commutativity -/

/-- In a complete normed complex algebra `U`, if `‖a‖ < n` for `n : ℕ`, then `(n : U) - a` is a
unit. -/
theorem isUnit_natCast_sub_of_norm_lt {U : Type*} [NormedRing U] [NormedAlgebra ℂ U]
    [CompleteSpace U] {a : U} {n : ℕ} (hn : ‖a‖ < (n : ℝ)) :
    IsUnit ((n : U) - a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (norm_nonneg a).trans_lt hn
  have hn_ne : (n : ℂ) ≠ 0 := by
    exact_mod_cast hn_pos.ne'
  have hnorm : ‖(n : ℂ)⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact (inv_mul_lt_iff₀ hn_pos).mpr (by simpa only [mul_one] using hn)
  have hu1 : IsUnit (1 - (n : ℂ)⁻¹ • a) := (Units.oneSub ((n : ℂ)⁻¹ • a) hnorm).isUnit
  have hun : IsUnit (algebraMap ℂ U (n : ℂ)) :=
    (IsUnit.mk0 (n : ℂ) hn_ne).map (algebraMap ℂ U)
  have hprod : algebraMap ℂ U (n : ℂ) * (1 - (n : ℂ)⁻¹ • a) = (n : U) - a := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ hn_ne, one_smul, ← Algebra.algebraMap_eq_smul_one, map_natCast]
  exact hprod ▸ hun.mul hu1

/-- Every element of a complete normed complex algebra `U` is a sum of two units in `U`. -/
theorem exists_isUnit_add_isUnit {U : Type*} [NormedRing U] [NormedAlgebra ℂ U]
    [CompleteSpace U] (a : U) :
    ∃ u v : U, IsUnit u ∧ IsUnit v ∧ a = u + v := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
  have hn0 : ‖(0 : U)‖ < (n : ℝ) := by
    simpa only [norm_zero] using (norm_nonneg a).trans_lt hn
  have hu : IsUnit (n : U) := by
    simpa only [sub_zero] using isUnit_natCast_sub_of_norm_lt hn0
  have hv : IsUnit (-((n : U) - a)) := (isUnit_natCast_sub_of_norm_lt hn).neg
  exact ⟨(n : U), -((n : U) - a), hu, hv, by abel⟩

private lemma lie_map_natCast_sub {U : Type*} [Ring U] [Algebra ℂ U] (φ : U →+ U) (b : U)
    (n : ℕ) :
    ⁅φ ((n : U) - b), (n : U) - b⁆ = ⁅φ b, b⁆ - (n : ℂ) • ⁅φ 1, b⁆ := by
  have hcast : (n : U) = (n : ℂ) • (1 : U) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  have hmap : φ ((n : U) - b) = (n : ℂ) • φ 1 - φ b := by
    rw [map_sub, ← nsmul_one n, map_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hmap, hcast]
  simp only [Ring.lie_def, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, smul_sub]
  abel

/-- An additive map on a complete normed complex algebra `U` that commutes with every unit is a
commuting map on all of `U`. -/
theorem isCommutingFun_of_forall_isUnit {U : Type*} [NormedRing U] [NormedAlgebra ℂ U]
    [CompleteSpace U] {φ : U →+ U} (hφ : ∀ u : U, IsUnit u → ⁅φ u, u⁆ = 0) :
    IsCommutingFun φ := by
  have hφ1_unit : ∀ u : U, IsUnit u → ⁅φ 1, u⁆ = 0 := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_nat_gt ‖u‖
    have hn_pos : (0 : ℝ) < (n : ℝ) := (norm_nonneg u).trans_lt hn
    have hn_ne : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn_pos.ne'
    have hnu := hφ ((n : U) - u) (isUnit_natCast_sub_of_norm_lt hn)
    rw [lie_map_natCast_sub, hφ u hu, zero_sub, neg_eq_zero, smul_eq_zero] at hnu
    exact hnu.resolve_left hn_ne
  have hφ1 : ∀ x : U, ⁅φ 1, x⁆ = 0 := by
    intro x
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_isUnit_add_isUnit x
    rw [lie_add_right, hφ1_unit u hu, hφ1_unit v hv, add_zero]
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
  have hna := hφ ((n : U) - a) (isUnit_natCast_sub_of_norm_lt hn)
  rw [lie_map_natCast_sub, hφ1 a, smul_zero, sub_zero] at hna
  exact hna

/-- If `w` is an invertible central element of a complex algebra `U` and `φ : U →+ U` is Lie
centralizable at `w`, then `φ a * a = a * φ a` for every unit `a : U`. -/
theorem map_mul_self_of_isLieCentralizableAt_center_isUnit {U : Type*} [Ring U] [Algebra ℂ U]
    {w : U} (hw_center : w ∈ Subalgebra.center ℂ U) (hw_unit : IsUnit w) {φ : U →+ U}
    (hφ : IsLieCentralizableAt w φ) {a : U} (ha : IsUnit a) :
    φ a * a = a * φ a := by
  rcases ha with ⟨u, rfl⟩
  rcases hw_unit with ⟨wu, rfl⟩
  have hw_comm : ∀ x : U, x * (wu : U) = (wu : U) * x :=
    Subalgebra.mem_center_iff.mp hw_center
  let b : U := ↑u⁻¹ * (wu : U)
  have hab : (u : U) * b = (wu : U) := by
    simp only [b, ← mul_assoc, Units.mul_inv, one_mul]
  have hba : b * (u : U) = (wu : U) := by
    calc
      b * (u : U) = ↑u⁻¹ * ((wu : U) * (u : U)) := by simp only [b, mul_assoc]
      _ = ↑u⁻¹ * ((u : U) * (wu : U)) := by rw [← hw_comm (u : U)]
      _ = (↑u⁻¹ * (u : U)) * (wu : U) := by rw [mul_assoc]
      _ = (wu : U) := by rw [Units.inv_mul, one_mul]
  have hlie_ub : ⁅(u : U), b⁆ = 0 := by
    rw [Ring.lie_def, hab, hba, sub_self]
  have hφ_ub : ⁅φ (u : U), b⁆ = 0 := by
    rw [← hφ.map_lie_left hab, hlie_ub, map_zero]
  have hmul_b : (φ (u : U) * ↑u⁻¹) * (wu : U) = (↑u⁻¹ * φ (u : U)) * (wu : U) := by
    have h0 : φ (u : U) * b = b * φ (u : U) := sub_eq_zero.mp (Ring.lie_def (φ u) b ▸ hφ_ub)
    calc
      (φ (u : U) * ↑u⁻¹) * (wu : U) = φ (u : U) * b := by simp only [b, mul_assoc]
      _ = b * φ (u : U) := h0
      _ = ↑u⁻¹ * ((wu : U) * φ (u : U)) := by simp only [b, mul_assoc]
      _ = ↑u⁻¹ * (φ (u : U) * (wu : U)) := by rw [← hw_comm (φ (u : U))]
      _ = (↑u⁻¹ * φ (u : U)) * (wu : U) := by rw [mul_assoc]
  have hmul_uinv : φ (u : U) * ↑u⁻¹ = ↑u⁻¹ * φ (u : U) := by
    have hcancel := congrArg (· * (↑wu⁻¹ : U)) hmul_b
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hcancel
  calc
    φ (u : U) * (u : U) = (u : U) * (↑u⁻¹ * φ (u : U)) * (u : U) := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = (u : U) * (φ (u : U) * ↑u⁻¹) * (u : U) := by rw [hmul_uinv]
    _ = (u : U) * φ (u : U) := by
      rw [← mul_assoc (u : U) (φ u) ↑u⁻¹, mul_assoc ((u : U) * φ u) ↑u⁻¹ (u : U),
        Units.inv_mul, mul_one]

/-- In a complete normed complex algebra `U`, if `w` is an invertible element of the center of `U`
and `φ : U →+ U` is Lie centralizable at `w`, then `φ` is a commuting map. -/
theorem isCommutingFun_of_isLieCentralizableAt_center_isUnit {U : Type*} [NormedRing U]
    [NormedAlgebra ℂ U] [CompleteSpace U] {w : U} (hw_center : w ∈ Subalgebra.center ℂ U)
    (hw_unit : IsUnit w) {φ : U →+ U} (hφ : IsLieCentralizableAt w φ) :
    IsCommutingFun φ := by
  apply isCommutingFun_of_forall_isUnit
  intro u hu
  rw [Ring.lie_def, sub_eq_zero]
  exact map_mul_self_of_isLieCentralizableAt_center_isUnit hw_center hw_unit hφ hu

end Papers.arxiv_2502_01213
