module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2512_12093.AbstractFramework
public import Papers.arxiv_2512_12093.Defs
public import Papers.arxiv_2512_12093.HomogeneousOperators

/-!
# Non-Resonant Regime ($q \neq k'$): Sound `k = 0` Classification and Refutations

Analysis of homogeneous weight-zero Lie Rota--Baxter operators of degree $(k, k')$ on `BlockWitt`
in the non-resonant regime $q \neq k'$, separating sound results (the $k = 0$ classification on
`BlockWitt` and generalized Block-type Lie algebras, plus inadmissibility of `g(i) = i`, general
non-constant polynomials `deg ≥ 1`, and exponentials `b^i` for `IsLineRBEq` / `b ≠ 0, 1`) from
explicit counterexamples to the $k \neq 0$ classification claims and canonical profile table.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_12093.lineOp_zero_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.lineProfile_zero_isPaperRBEq`,
  `Papers.arxiv_2512_12093.eq_lineProfile_zero_of_isShiftedRBEq`,
  `Papers.arxiv_2512_12093.eq_lineProfile_zero_of_isPaperRBEq`,
  `Papers.arxiv_2512_12093.isLieRotaBaxterOp_zero_k_zero_iff`,
  `Papers.arxiv_2512_12093.isPaperRBEq_k_zero_iff`,
  `Papers.arxiv_2512_12093.abstract_nonresonant_k_zero_iff`: complete classification for
  $k = 0$ and $q \neq k'$ on `BlockWitt` and abstract generalized Block-type Lie algebras.
- `Papers.arxiv_2512_12093.not_isPaperNonresEq_id`,
  `Papers.arxiv_2512_12093.not_isLineRBEq_id`,
  `Papers.arxiv_2512_12093.not_isPaperNonresEq_poly`,
  `Papers.arxiv_2512_12093.not_isLineRBEq_poly`,
  `Papers.arxiv_2512_12093.not_isLieRotaBaxterOp_zero_lineOp_poly`,
  `Papers.arxiv_2512_12093.zpow_one_isPaperNonresEq`,
  `Papers.arxiv_2512_12093.not_isPaperNonresEq_zpow`,
  `Papers.arxiv_2512_12093.not_isLineRBEq_zpow`,
  `Papers.arxiv_2512_12093.not_isLieRotaBaxterOp_zero_lineOp_zpow`: polynomial (`deg ≥ 1`)
  and exponential (`b^i`) admissibility results.
- `Papers.arxiv_2512_12093.exists_nonresonant_offline_rb`,
  `Papers.arxiv_2512_12093.exists_nonresonant_infinite_support_rb`,
  `Papers.arxiv_2512_12093.const_one_isPaperNonresEq_and_not_rb`: counterexamples refuting the
  $k \neq 0$, $q \neq k'$ classification in both directions.
- `Papers.arxiv_2512_12093.not_kronecker_isPaperNonresEq`,
  `Papers.arxiv_2512_12093.not_finite_support_isPaperNonresEq`,
  `Papers.arxiv_2512_12093.periodic_even_isPaperNonresEq`: counterexamples refuting the
  Kronecker-delta, finite-support, and non-constant periodic claims for the non-resonant 1D
  equation.

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Section 4.1 (`\label{prop:nonresonant}`(2)), Section 5 (`\label{thm:complete}`(1b)),
    Section 2 (`\label{thm:abstract_dichotomy}`(1b)): `lineOp_zero_isLieRotaBaxterOp`,
    `lineProfile_zero_isPaperRBEq`, `eq_lineProfile_zero_of_isShiftedRBEq`,
    `eq_lineProfile_zero_of_isPaperRBEq`, `isLieRotaBaxterOp_zero_k_zero_iff`,
    `isPaperRBEq_k_zero_iff`, `abstract_nonresonant_k_zero_iff`.
  - Section 4.1,
    Section 5 (`\label{tab:profiles}` Rows 4–5): `not_isPaperNonresEq_id`, `not_isLineRBEq_id`,
    `not_isPaperNonresEq_poly`, `not_isLineRBEq_poly`, `not_isLieRotaBaxterOp_zero_lineOp_poly`,
    `not_isPaperNonresEq_zpow`, `not_isLineRBEq_zpow`, `not_isLieRotaBaxterOp_zero_lineOp_zpow`.

## Formalization Notes

- Section 4.1 (`\label{prop:nonresonant}`(1)), Section 5 (`\label{thm:complete}`(1a)), Section 2
  (`\label{thm:abstract_dichotomy}`(1a)): refuted in both directions by
  `exists_nonresonant_offline_rb`, `exists_nonresonant_infinite_support_rb`, and
  `const_one_isPaperNonresEq_and_not_rb`.
- Section 4.1, Section 5: refuted for Kronecker deltas, general finite-support profiles,
  non-constant periodic profiles, and the `b = 1` exponential edge case by
  `not_kronecker_isPaperNonresEq`, `not_finite_support_isPaperNonresEq`,
  `periodic_even_isPaperNonresEq`, and `zpow_one_isPaperNonresEq`.
-/

namespace Papers.arxiv_2512_12093

public section

/-! ### 1. Sound Classification for `k = 0` and `q ≠ k'` -/

section DegreeZeroClassification

/-- For any parameter `q`, integer `k'`, and profile `g : ℤ → R`, the degree-`(0, k')` critical-line
operator `BlockWitt.lineOp 0 k' g` is a weight-zero Lie Rota--Baxter operator on `BlockWitt R q`. -/
theorem lineOp_zero_isLieRotaBaxterOp {R : Type*} [CommRing R] {q : R} {k' : ℤ} (g : ℤ → R) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (BlockWitt.lineOp (R := R) (q := q) 0 k' g) := by
  rw [BlockWitt.lineOp_def, BlockWitt.isLieRotaBaxterOp_zero_homOp_iff, BlockWitt.isShiftedRBEq_iff]
  intro m i n j
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn
    simp [BlockWitt.lineProfile_apply]
  · subst hm
    simp [BlockWitt.lineProfile_apply, hn]
  · subst hn
    simp [BlockWitt.lineProfile_apply, hm]
  · simp [BlockWitt.lineProfile_apply, hm, hn]

/-- For any parameter `q`, integer `k'`, and profile `g : ℤ → R`, the critical-line profile
`BlockWitt.lineProfile 0 g` satisfies `BlockWitt.IsPaperRBEq q 0 k'`. -/
theorem lineProfile_zero_isPaperRBEq {R : Type*} [CommRing R] {q : R} {k' : ℤ} (g : ℤ → R) :
    BlockWitt.IsPaperRBEq q 0 k' (BlockWitt.lineProfile 0 g) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro m i n j
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn
    simp [BlockWitt.lineProfile_apply]
  · subst hm
    simp [BlockWitt.lineProfile_apply, hn]
  · subst hn
    simp [BlockWitt.lineProfile_apply, hm]
  · simp [BlockWitt.lineProfile_apply, hm, hn]

/-- Over a characteristic-zero integral domain, if `q ≠ k'` then every solution of the exact
shifted Rota--Baxter equation at `k = 0` is supported on the line `m = 0`. -/
theorem eq_lineProfile_zero_of_isShiftedRBEq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k' : ℤ} (hq : q ≠ (k' : R)) {f : ℤ × ℤ → R}
    (hf : BlockWitt.IsShiftedRBEq q 0 k' f) :
    ∃ g : ℤ → R, f = BlockWitt.lineProfile 0 g := by
  rw [BlockWitt.isShiftedRBEq_iff] at hf
  refine ⟨fun i ↦ f (0, i), ?_⟩
  ext ⟨m, i⟩
  rw [BlockWitt.lineProfile_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [neg_zero, hm, ↓reduceIte]
    have h := hf m i 0 (-k')
    simp only [add_zero, show i + -k' + k' = i by omega, show (-k' + k' : ℤ) = 0 by omega,
      Int.cast_zero, zero_mul, zero_add, zero_sub, Int.cast_neg] at h
    have hsq : ((m : R) * (q - (k' : R))) * (f (m, i) * f (m, i)) = 0 := by
      linear_combination h
    have hcoeff : (m : R) * (q - (k' : R)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) (sub_ne_zero.mpr hq)
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hcoeff)

/-- In `BlockWitt.IsPaperRBEq`, antisymmetry of the left-hand side and symmetry of the right-hand
side force both sides to vanish identically over any characteristic-zero integral domain. -/
private lemma isPaperRBEq_sides_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k k' : ℤ} {f : ℤ × ℤ → R} (hf : BlockWitt.IsPaperRBEq q k k' f) (m i n j : ℤ) :
    f (m, i) * f (n, j) * ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) = 0 ∧
      f (m + n + k, i + j + k') *
        (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) -
          f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q))) =
        0 := by
  rw [BlockWitt.isPaperRBEq_iff] at hf
  have h1 := hf m i n j
  have h2 := hf n j m i
  rw [show n + m + k = m + n + k by omega, show j + i + k' = i + j + k' by omega] at h2
  have h2lhs : (2 : R) * (f (m, i) * f (n, j) *
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q))) = 0 := by
    linear_combination h1 - h2
  have hlhs : f (m, i) * f (n, j) *
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) = 0 :=
    (mul_eq_zero.mp h2lhs).resolve_left two_ne_zero
  exact ⟨hlhs, h1.symm.trans hlhs⟩

/-- Over a characteristic-zero integral domain, if `q ≠ k'` then every solution of the literal
source functional equation `BlockWitt.IsPaperRBEq q 0 k'` is supported on the line `m = 0`. -/
theorem eq_lineProfile_zero_of_isPaperRBEq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k' : ℤ} (hq : q ≠ (k' : R)) {f : ℤ × ℤ → R}
    (hf : BlockWitt.IsPaperRBEq q 0 k' f) :
    ∃ g : ℤ → R, f = BlockWitt.lineProfile 0 g := by
  refine ⟨fun i ↦ f (0, i), ?_⟩
  ext ⟨m, i⟩
  rw [BlockWitt.lineProfile_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [neg_zero, hm, ↓reduceIte]
    obtain ⟨hlhs, hrhs⟩ := isPaperRBEq_sides_eq_zero hf m i 0 (-k')
    simp only [add_zero, show i + -k' + k' = i by omega, show (-k' + k' : ℤ) = 0 by omega,
      Int.cast_zero, zero_mul, zero_add, zero_sub, Int.cast_neg] at hlhs hrhs
    have hcoeff : (m : R) * (q - (k' : R)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) (sub_ne_zero.mpr hq)
    have hprod : ((m : R) * (q - (k' : R))) * (f (m, i) * f (0, -k')) = 0 := by
      linear_combination -hlhs
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcoeff) with hmi | h0
    · exact hmi
    · rw [h0] at hrhs
      have hsq : ((m : R) * (q - (k' : R))) * (f (m, i) * f (m, i)) = 0 := by
        linear_combination -hrhs
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hcoeff)

/-- Complete classification for `k = 0` and `q ≠ k'`: over a characteristic-zero integral domain,
a linear endomorphism `P` of `BlockWitt R q` is a homogeneous weight-zero Lie Rota--Baxter
operator of degree `(0, k')` if and only if `P = BlockWitt.lineOp 0 k' g` for some profile `g`. -/
theorem isLieRotaBaxterOp_zero_k_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k' : ℤ} (hq : q ≠ (k' : R)) (P : BlockWitt R q →ₗ[R] BlockWitt R q) :
    (BlockWitt.IsHomogeneousOfDegree 0 k' P ∧ RotaBaxter.IsLieRotaBaxterOp (0 : R) P) ↔
      ∃ g : ℤ → R, P = BlockWitt.lineOp (R := R) (q := q) 0 k' g := by
  constructor
  · rintro ⟨hHom, hRB⟩
    obtain ⟨f, rfl, _⟩ := BlockWitt.isHomogeneousOfDegree_iff_existsUnique_homOp.mp hHom
    have hS : BlockWitt.IsShiftedRBEq q 0 k' f :=
      BlockWitt.isLieRotaBaxterOp_zero_homOp_iff.mp hRB
    obtain ⟨g, rfl⟩ := eq_lineProfile_zero_of_isShiftedRBEq hq hS
    exact ⟨g, (BlockWitt.lineOp_def 0 k' g).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨?_, lineOp_zero_isLieRotaBaxterOp g⟩
    rw [BlockWitt.lineOp_def]
    exact BlockWitt.isHomogeneousOfDegree_homOp 0 k' (BlockWitt.lineProfile 0 g)

/-- Complete profile classification for the literal source equation at `k = 0` and `q ≠ k'` over a
characteristic-zero integral domain. -/
theorem isPaperRBEq_k_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k' : ℤ} (hq : q ≠ (k' : R)) (f : ℤ × ℤ → R) :
    BlockWitt.IsPaperRBEq q 0 k' f ↔ ∃ g : ℤ → R, f = BlockWitt.lineProfile 0 g :=
  ⟨eq_lineProfile_zero_of_isPaperRBEq hq, fun ⟨g, hg⟩ ↦ hg ▸ lineProfile_zero_isPaperRBEq g⟩

/-- Sound `k = 0` case of `Thm. 2.1(1b)`: for any `ℂ`-Lie
algebra `L` with a basis `x : ℤ → ℤ → L` satisfying the generalized Block bracket relations
with `β ≠ k'`, `α = β` holds and a degree-`(0, k')` homogeneous linear map `P` on `L` is a
weight-zero Lie Rota--Baxter operator iff it is supported on `{m = 0}` with arbitrary profile
`g : ℤ → ℂ`. -/
theorem abstract_nonresonant_k_zero_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (x : ℤ → ℤ → L) (hlin : LinearIndependent ℂ (Function.uncurry x))
    (hspan : Submodule.span ℂ (Set.range (Function.uncurry x)) = ⊤)
    (α β : ℂ) (k' : ℤ) (hβ : β ≠ (k' : ℂ))
    (hbr : ∀ m i n j, ⁅x m i, x n j⁆ =
      ((n : ℂ) * ((i : ℂ) + α) - (m : ℂ) * ((j : ℂ) + β)) • x (m + n) (i + j))
    (P : L →ₗ[ℂ] L) (f : ℤ × ℤ → ℂ)
    (hP : ∀ m i : ℤ, P (x m i) = f (m, i) • x m (i + k')) :
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) P ↔ ∃ g : ℤ → ℂ, f = BlockWitt.lineProfile 0 g := by
  have hxne : ∀ m i, x m i ≠ 0 := fun m i ↦ by
    simpa [Function.uncurry] using hlin.ne_zero (m, i)
  have hαβ : α = β := eq_of_lie_basis_genBlockBracket x hxne α β hbr
  subst hαβ
  let e : BlockWitt ℂ α ≃ₗ⁅ℂ⁆ L := blockWittLieEquivOfBasis x hlin hspan α hbr
  have heL : ∀ m i : ℤ, e (BlockWitt.L ℂ α m i) = x m i := fun m i ↦ by
    simp only [e, blockWittLieEquivOfBasis_apply_L]
  let Q : BlockWitt ℂ α →ₗ[ℂ] BlockWitt ℂ α :=
    e.symm.toLinearMap.comp (P.comp e.toLinearMap)
  have hQ : Q = BlockWitt.homOp (R := ℂ) (q := α) 0 k' f :=
    BlockWitt.linearMap_ext_L fun m i ↦ by
      have hm0 : m + 0 = m := add_zero m
      calc
        Q (BlockWitt.L ℂ α m i) = e.symm (P (e (BlockWitt.L ℂ α m i))) := rfl
        _ = e.symm (P (x m i)) := by rw [heL]
        _ = f (m, i) • e.symm (x m (i + k')) := by rw [hP, map_smul]
        _ = f (m, i) • BlockWitt.L ℂ α (m + 0) (i + k') := by
          rw [hm0, ← heL m (i + k'), LieEquiv.symm_apply_apply]
        _ = BlockWitt.homOp (R := ℂ) (q := α) 0 k' f (BlockWitt.L ℂ α m i) := by
          simp [BlockWitt.homOp_L]
  have hRB_iff : RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) P ↔
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) Q := by
    rw [RotaBaxter.isLieRotaBaxterOp_iff, RotaBaxter.isLieRotaBaxterOp_iff]
    simp only [zero_smul, add_zero]
    constructor
    · intro h u v
      have huv := h (e u) (e v)
      calc
        ⁅Q u, Q v⁆ = e.symm ⁅P (e u), P (e v)⁆ := by simp [Q, LieEquiv.map_lie]
        _ = e.symm (P (⁅P (e u), e v⁆ + ⁅e u, P (e v)⁆)) := by rw [huv]
        _ = Q (⁅Q u, v⁆ + ⁅u, Q v⁆) := by simp [Q, map_add, LieEquiv.map_lie]
    · intro h u v
      have huv := h (e.symm u) (e.symm v)
      have hu : e (Q (e.symm u)) = P u := by simp [Q]
      have hv : e (Q (e.symm v)) = P v := by simp [Q]
      calc
        ⁅P u, P v⁆ = e ⁅Q (e.symm u), Q (e.symm v)⁆ := by
          rw [← hu, ← hv, LieEquiv.map_lie]
        _ = e (Q (⁅Q (e.symm u), e.symm v⁆ + ⁅e.symm u, Q (e.symm v)⁆)) := by rw [huv]
        _ = P (⁅P u, v⁆ + ⁅u, P v⁆) := by simp [Q, map_add, LieEquiv.map_lie]
  rw [hRB_iff, hQ]
  constructor
  · intro hQRB
    exact eq_lineProfile_zero_of_isShiftedRBEq hβ
      (BlockWitt.isLieRotaBaxterOp_zero_homOp_iff.mp hQRB)
  · rintro ⟨g, rfl⟩
    rw [← BlockWitt.lineOp_def]
    exact lineOp_zero_isLieRotaBaxterOp g

end DegreeZeroClassification

/-! ### 2. Inadmissibility of `g(i) = i`, Non-Constant Polynomials, and Exponentials -/

section LinearProfileInadmissibility

/-- Pigeonhole impossibility: in a characteristic-zero integral domain, three distinct integer
shifts `a + 1`, `a - 1`, `a + 2` cannot satisfy `(a + c) * (a + c + q) = 0` simultaneously. -/
private lemma not_three_quadratic_shifts_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a q : R) (h1 : (a + 1) * (a + 1 + q) = 0) (hm1 : (a - 1) * (a - 1 + q) = 0)
    (h2 : (a + 2) * (a + 2 + q) = 0) : False := by
  rcases mul_eq_zero.mp h1 with ha1 | hq1 <;>
    rcases mul_eq_zero.mp hm1 with ham1 | hqm1 <;>
    rcases mul_eq_zero.mp h2 with ha2 | hq2
  · have h : (2 : R) = 0 := by linear_combination ha1 - ham1
    exact two_ne_zero h
  · have h : (2 : R) = 0 := by linear_combination ha1 - ham1
    exact two_ne_zero h
  · have h : (1 : R) = 0 := by linear_combination ha2 - ha1
    exact one_ne_zero h
  · have h : (3 : R) = 0 := by linear_combination hq2 - hqm1
    exact (by norm_num : (3 : R) ≠ 0) h
  · have h : (3 : R) = 0 := by linear_combination ha2 - ham1
    exact (by norm_num : (3 : R) ≠ 0) h
  · have h : (1 : R) = 0 := by linear_combination hq2 - hq1
    exact one_ne_zero h
  · have h : (2 : R) = 0 := by linear_combination hq1 - hqm1
    exact two_ne_zero h
  · have h : (2 : R) = 0 := by linear_combination hq1 - hqm1
    exact two_ne_zero h

/-- The linear profile `g(i) = i` never satisfies `BlockWitt.IsPaperNonresEq q k'` over a
characteristic-zero integral domain, for any parameters `q` and `k'`. -/
theorem not_isPaperNonresEq_id {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : R) (k' : ℤ) : ¬ BlockWitt.IsPaperNonresEq q k' (fun i : ℤ ↦ (i : R)) := by
  rw [BlockWitt.isPaperNonresEq_iff]
  intro h
  have h1 := h 1 0
  have hm1 := h (-1) 0
  have h2 := h 2 0
  push_cast at h1 hm1 h2
  have eq1 : ((k' : R) + 1) * ((k' : R) + 1 + q) = 0 := by linear_combination -h1
  have eqm1 : ((k' : R) - 1) * ((k' : R) - 1 + q) = 0 := by linear_combination hm1
  have eq2' : (2 : R) * (((k' : R) + 2) * ((k' : R) + 2 + q)) = 0 := by linear_combination -h2
  have eq2 : ((k' : R) + 2) * ((k' : R) + 2 + q) = 0 :=
    (mul_eq_zero.mp eq2').resolve_left two_ne_zero
  exact not_three_quadratic_shifts_eq_zero (k' : R) q eq1 eqm1 eq2

/-- The linear profile `g(i) = i` never satisfies the exact critical-line Rota--Baxter equation
`BlockWitt.IsLineRBEq q k'` over a characteristic-zero integral domain, for any `q` and `k'`. -/
theorem not_isLineRBEq_id {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : R) (k' : ℤ) : ¬ BlockWitt.IsLineRBEq q k' (fun i : ℤ ↦ (i : R)) := by
  rw [BlockWitt.isLineRBEq_iff]
  intro h
  have h1 := h 1 0
  have hm1 := h (-1) 0
  have h2 := h 2 0
  push_cast at h1 hm1 h2
  have eq1 : ((k' : R) + 1) * ((k' : R) + 1 + q) = 0 := by linear_combination h1
  have eqm1 : ((k' : R) - 1) * ((k' : R) - 1 + q) = 0 := by linear_combination -hm1
  have eq2' : (2 : R) * (((k' : R) + 2) * ((k' : R) + 2 + q)) = 0 := by linear_combination h2
  have eq2 : ((k' : R) + 2) * ((k' : R) + 2 + q) = 0 :=
    (mul_eq_zero.mp eq2').resolve_left two_ne_zero
  exact not_three_quadratic_shifts_eq_zero (k' : R) q eq1 eqm1 eq2

/-- For any nonzero degree `k` and any parameters `(q, k')`, the critical-line operator with linear
profile `g(i) = i` is never a weight-zero Lie Rota--Baxter operator on `BlockWitt R q`. -/
theorem not_isLieRotaBaxterOp_zero_lineOp_id {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k k' : ℤ} (hk : k ≠ 0) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : R)
        (BlockWitt.lineOp (R := R) (q := q) k k' (fun i : ℤ ↦ (i : R))) := by
  rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff hk]
  exact not_isLineRBEq_id q k'

private lemma poly_factor_deg_aux {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) (q : R) (k' j : ℤ) :
    ((Polynomial.X + Polynomial.C ((k' : R) + q)) * P -
        Polynomial.C ((((j + k' : ℤ) : R) + q) * P.eval (j : R))).natDegree = 1 + P.natDegree ∧
      (P.comp (Polynomial.X + Polynomial.C ((j : R) + (k' : R)))).natDegree = P.natDegree := by
  let a : R := (j : R) + (k' : R)
  let c : R := ((j + k' : ℤ) : R) + q
  let s : R := P.eval (j : R)
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hXadd_deg : (Polynomial.X + Polynomial.C ((k' : R) + q)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C ((k' : R) + q)
  have hxp_deg : ((Polynomial.X + Polynomial.C ((k' : R) + q)) * P).natDegree =
      1 + P.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero _) hP0, hXadd_deg]
  have hC_deg : (Polynomial.C (c * s)).natDegree <
      ((Polynomial.X + Polynomial.C ((k' : R) + q)) * P).natDegree := by
    rw [Polynomial.natDegree_C, hxp_deg]; omega
  have hinner_deg : ((Polynomial.X + Polynomial.C ((k' : R) + q)) * P -
      Polynomial.C (c * s)).natDegree = 1 + P.natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC_deg, hxp_deg]
  have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C a)).natDegree = P.natDegree := by
    have hlead :
        P.leadingCoeff * (Polynomial.X + Polynomial.C a).leadingCoeff ^ P.natDegree ≠ 0 := by
      rw [(Polynomial.monic_X_add_C a).leadingCoeff, one_pow, mul_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hlead, Polynomial.natDegree_X_add_C, mul_one]
  exact ⟨hinner_deg, hcomp_deg⟩

private lemma not_poly_deg_ge_one_identity {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) (q : R) (k' : ℤ) (j : ℤ)
    (hj : P.eval (j : R) ≠ 0)
    (hid : ∀ i : ℤ,
      ((i : R) - (j : R)) * P.eval (i : R) * P.eval (j : R) =
        P.eval ((i + j + k' : ℤ) : R) *
          ((((i + k' : ℤ) : R) + q) * P.eval (i : R) -
            (((j + k' : ℤ) : R) + q) * P.eval (j : R))) : False := by
  let a : R := (j : R) + (k' : R)
  let c : R := ((j + k' : ℤ) : R) + q
  let s : R := P.eval (j : R)
  let lhsP : Polynomial R := Polynomial.C s * (Polynomial.X - Polynomial.C (j : R)) * P
  let innerP : Polynomial R :=
    (Polynomial.X + Polynomial.C ((k' : R) + q)) * P - Polynomial.C (c * s)
  let rhsP : Polynomial R := (P.comp (Polynomial.X + Polynomial.C a)) * innerP
  have heq_int : ∀ i : ℤ, lhsP.eval (i : R) = rhsP.eval (i : R) := fun i ↦ by
    have h := hid i
    have harg : (i : R) + a = ((i + j + k' : ℤ) : R) := by simp [a]; ring
    simp only [lhsP, rhsP, innerP, s, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp, harg]
    simp only [c]
    push_cast at h ⊢
    linear_combination h
  have hpoly_eq : lhsP = rhsP := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hsub : Set.range (fun i : ℤ ↦ (i : R)) ⊆ { x : R | lhsP.eval x = rhsP.eval x } := by
      rintro _ ⟨i, rfl⟩
      exact heq_int i
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hXsub_deg : (Polynomial.X - Polynomial.C (j : R)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C (j : R)
  have hlhs_deg : lhsP.natDegree = 1 + P.natDegree := by
    have hCs : Polynomial.C s ≠ 0 := Polynomial.C_ne_zero.mpr hj
    have hXj : Polynomial.X - Polynomial.C (j : R) ≠ 0 := Polynomial.X_sub_C_ne_zero (j : R)
    have hmul1 : (Polynomial.C s * (Polynomial.X - Polynomial.C (j : R))).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hj, hXsub_deg]
    have hmul1_ne : Polynomial.C s * (Polynomial.X - Polynomial.C (j : R)) ≠ 0 :=
      mul_ne_zero hCs hXj
    rw [show lhsP = (Polynomial.C s * (Polynomial.X - Polynomial.C (j : R))) * P from rfl,
      Polynomial.natDegree_mul hmul1_ne hP0, hmul1]
  obtain ⟨hinner_deg, hcomp_deg⟩ := poly_factor_deg_aux P hdeg q k' j
  have hinner_pos : 0 < innerP.natDegree := by rw [hinner_deg]; omega
  have hcomp_pos : 0 < (P.comp (Polynomial.X + Polynomial.C a)).natDegree := by
    rw [hcomp_deg]; omega
  have hinner_ne : innerP ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hinner_pos
  have hcomp_ne : P.comp (Polynomial.X + Polynomial.C a) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt hcomp_pos
  have hrhs_deg : rhsP.natDegree = P.natDegree + (1 + P.natDegree) := by
    rw [show rhsP = (P.comp (Polynomial.X + Polynomial.C a)) * innerP from rfl,
      Polynomial.natDegree_mul hcomp_ne hinner_ne, hcomp_deg, hinner_deg]
  rw [hpoly_eq, hrhs_deg] at hlhs_deg
  omega

/-- General non-constant polynomials (`1 ≤ P.natDegree`) never satisfy
`BlockWitt.IsPaperNonresEq q k'` over a characteristic-zero integral domain (`Tab. 1` Row 5,
`Rem. 4.3`, `Rem. 5.2`, `Rem. 5.3`). -/
theorem not_isPaperNonresEq_poly {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : R) (k' : ℤ) (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) :
    ¬ BlockWitt.IsPaperNonresEq q k' (fun i : ℤ ↦ P.eval (i : R)) := by
  intro h
  rw [BlockWitt.isPaperNonresEq_iff] at h
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hinf : Set.Infinite (Set.range (fun i : ℤ ↦ (i : R))) :=
    Set.infinite_range_of_injective Int.cast_injective
  have hfin : Set.Finite { x : R | P.IsRoot x } := Polynomial.finite_setOfPred_isRoot hP0
  obtain ⟨_, ⟨j, rfl⟩, hj_not_root⟩ := (hinf.sdiff hfin).nonempty
  have hj : P.eval (j : R) ≠ 0 := hj_not_root
  exact not_poly_deg_ge_one_identity P hdeg q k' j hj fun i ↦ h i j

/-- General non-constant polynomials (`1 ≤ P.natDegree`) never satisfy the exact critical-line
equation `BlockWitt.IsLineRBEq q k'` over a characteristic-zero integral domain. -/
theorem not_isLineRBEq_poly {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : R) (k' : ℤ) (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) :
    ¬ BlockWitt.IsLineRBEq q k' (fun i : ℤ ↦ P.eval (i : R)) := by
  intro h
  rw [BlockWitt.isLineRBEq_iff] at h
  have hinf : Set.Infinite (Set.range (fun i : ℤ ↦ (i : R))) :=
    Set.infinite_range_of_injective Int.cast_injective
  let j : ℤ := 0
  let a : R := (j : R) + (k' : R)
  let c : R := ((j + k' : ℤ) : R) + q
  let s : R := P.eval (j : R)
  let innerP : Polynomial R :=
    (Polynomial.X + Polynomial.C ((k' : R) + q)) * P - Polynomial.C (c * s)
  let rhsP : Polynomial R := (P.comp (Polynomial.X + Polynomial.C a)) * innerP
  have heq_int : ∀ i : ℤ, rhsP.eval (i : R) = (0 : Polynomial R).eval (i : R) := fun i ↦ by
    have hi := h i j
    have harg : (i : R) + a = ((i + j + k' : ℤ) : R) := by simp [a]; ring
    simp only [rhsP, innerP, s, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_zero, harg]
    simp only [c]
    push_cast at hi ⊢
    linear_combination hi
  have hrhs0 : rhsP = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hsub :
        Set.range (fun i : ℤ ↦ (i : R)) ⊆ { x : R | rhsP.eval x = (0 : Polynomial R).eval x } := by
      rintro _ ⟨i, rfl⟩
      exact heq_int i
    exact hinf.mono hsub
  obtain ⟨hinner_deg, hcomp_deg⟩ := poly_factor_deg_aux P hdeg q k' j
  have hinner_pos : 0 < innerP.natDegree := by rw [hinner_deg]; omega
  have hcomp_pos : 0 < (P.comp (Polynomial.X + Polynomial.C a)).natDegree := by
    rw [hcomp_deg]; omega
  have hinner_ne : innerP ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hinner_pos
  have hcomp_ne : P.comp (Polynomial.X + Polynomial.C a) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt hcomp_pos
  exact mul_ne_zero hcomp_ne hinner_ne hrhs0

/-- For any nonzero degree `k`, any parameter `q` (non-resonant or resonant), and any non-constant
polynomial `P` (`1 ≤ P.natDegree`), the critical-line operator with profile `i ↦ P.eval (i : R)`
is never a weight-zero Lie Rota--Baxter operator on `BlockWitt R q`. -/
theorem not_isLieRotaBaxterOp_zero_lineOp_poly {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k k' : ℤ} (hk : k ≠ 0) (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : R)
        (BlockWitt.lineOp (R := R) (q := q) k k' (fun i : ℤ ↦ P.eval (i : R))) := by
  rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff hk]
  exact not_isLineRBEq_poly q k' P hdeg

/-- Exception to the literal `Tab. 1` Row 4 exponential claim (`b ≠ 0` `✗`): when `b = 1`, the
exponential profile `g(i) = (1 : R) ^ i` is identically `1`, hence satisfies
`BlockWitt.IsPaperNonresEq q k'` for all parameters `(q, k')`. -/
theorem zpow_one_isPaperNonresEq {R : Type*} [Field R] (q : R) (k' : ℤ) :
    BlockWitt.IsPaperNonresEq q k' (fun i : ℤ ↦ (1 : R) ^ i) := by
  simpa only [one_zpow] using BlockWitt.isPaperNonresEq_iff.mpr fun i j ↦ by push_cast; ring

/-- For any `b : ℂ` with `b ≠ 0` and `b ≠ 1`, the exponential profile `g(i) = b ^ i` fails the
literal non-resonant functional equation `BlockWitt.IsPaperNonresEq q k'` for all `(q, k')`. -/
theorem not_isPaperNonresEq_zpow (q : ℂ) (k' : ℤ) {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ¬ BlockWitt.IsPaperNonresEq q k' (fun i : ℤ ↦ b ^ i) := by
  intro h
  rw [BlockWitt.isPaperNonresEq_iff] at h
  have h10 := h 1 0
  have h1m1 := h 1 (-1)
  have h20 := h 2 0
  have hz : b ^ (0 : ℤ) = 1 := zpow_zero b
  have h1p : b ^ (1 : ℤ) = b := zpow_one b
  have hbp2 : b ^ (2 : ℤ) = b * b := by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq]
  have h1add : b ^ (1 + 0 + k') = b * b ^ k' := by
    rw [add_zero, add_comm 1 k', zpow_add₀ hb0, zpow_one, mul_comm]
  have h2add : b ^ (2 + 0 + k') = b * b * b ^ k' := by
    rw [add_zero, show (2 : ℤ) + k' = k' + 1 + 1 by omega, zpow_add₀ hb0, zpow_add₀ hb0,
      zpow_one]; ring
  have h1m1add : b ^ (1 + -1 + k') = b ^ k' := by simp
  have hm1_inv : b ^ (-1 : ℤ) = b⁻¹ := zpow_neg_one b
  have hk_ne : b ^ k' ≠ 0 := zpow_ne_zero k' hb0
  set A : ℂ := (k' : ℂ) + q
  have h1_rel : b ^ k' * ((A + 1) * b - A) = 1 := by
    rw [hz, h1p, h1add] at h10
    push_cast at h10
    have hsymm : b * (b ^ k' * ((A + 1) * b - A)) = b * 1 := by
      simp only [A]
      linear_combination -h10
    exact mul_left_cancel₀ hb0 hsymm
  have h2_rel : b ^ k' * ((A + 2) * (b * b) - A) = 2 := by
    rw [h2add, hbp2, hz] at h20
    push_cast at h20
    have h2m : (b * b) * (b ^ k' * ((A + 2) * (b * b) - A)) = (b * b) * 2 := by
      simp only [A]
      linear_combination -h20
    exact mul_left_cancel₀ (mul_ne_zero hb0 hb0) h2m
  have hm1_rel : b ^ k' * ((A + 1) * (b * b) - (A - 1)) = 2 * b := by
    rw [h1m1add, h1p, hm1_inv] at h1m1
    push_cast at h1m1
    have hbm : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hinv_eq : b ^ k' * ((A + 1) * b - (A - 1) * b⁻¹) = 2 := by
      simp only [A]
      linear_combination -h1m1 + 2 * hbm
    calc
      b ^ k' * ((A + 1) * (b * b) - (A - 1))
        = b * (b ^ k' * ((A + 1) * b - (A - 1) * b⁻¹)) -
            b ^ k' * (A - 1) * (1 - b * b⁻¹) := by ring
      _ = 2 * b := by rw [hinv_eq, hbm, sub_self, mul_zero, sub_zero]; ring
  have eqA : 2 * ((A + 1) * b - A) = (A + 2) * (b * b) - A := by
    apply mul_left_cancel₀ hk_ne
    linear_combination 2 * h1_rel - h2_rel
  have eqB : 2 * b * ((A + 1) * b - A) = (A + 1) * (b * b) - (A - 1) := by
    apply mul_left_cancel₀ hk_ne
    linear_combination 2 * b * h1_rel - hm1_rel
  have eqA' : (b - 1) * ((b - 1) * A + 2 * b) = 0 := by linear_combination -eqA
  have eqB' : (b - 1) * ((b - 1) * A + (b + 1)) = 0 := by linear_combination eqB
  have hsub1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have rA : (b - 1) * A + 2 * b = 0 := (mul_eq_zero.mp eqA').resolve_left hsub1
  have rB : (b - 1) * A + (b + 1) = 0 := (mul_eq_zero.mp eqB').resolve_left hsub1
  have hsub_eq : b - 1 = 0 := by linear_combination rA - rB
  exact hsub1 hsub_eq

/-- For **every** nonzero `b : ℂ` (including `b = 1`), the exponential profile `g(i) = b ^ i` fails
the exact critical-line equation `BlockWitt.IsLineRBEq q k'` for all `(q, k')`. -/
theorem not_isLineRBEq_zpow (q : ℂ) (k' : ℤ) {b : ℂ} (hb0 : b ≠ 0) :
    ¬ BlockWitt.IsLineRBEq q k' (fun i : ℤ ↦ b ^ i) := by
  intro h
  rw [BlockWitt.isLineRBEq_iff] at h
  have h10 := h 1 0
  have hm1 := h (-1) 0
  have hz : b ^ (0 : ℤ) = 1 := zpow_zero b
  have h1p : b ^ (1 : ℤ) = b := zpow_one b
  have hm1p : b ^ (-1 : ℤ) = b⁻¹ := zpow_neg_one b
  set A : ℂ := (k' : ℂ) + q
  have h10' : b ^ (1 + 0 + k') * ((A + 1) * b - A) = 0 := by
    have hA1 : (((1 + k' : ℤ) : ℂ) + q) = A + 1 := by simp [A]; ring
    have hA0 : (((0 + k' : ℤ) : ℂ) + q) = A := by simp [A]
    rw [hz, h1p, hA1, hA0, mul_one] at h10
    exact h10
  have hm1' : b ^ (-1 + 0 + k') * ((A - 1) * b⁻¹ - A) = 0 := by
    have hAm1 : (((-1 + k' : ℤ) : ℂ) + q) = A - 1 := by simp [A]; ring
    have hA0 : (((0 + k' : ℤ) : ℂ) + q) = A := by simp [A]
    rw [hz, hm1p, hAm1, hA0, mul_one] at hm1
    exact hm1
  have e1 : (A + 1) * b - A = 0 :=
    (mul_eq_zero.mp h10').resolve_left (zpow_ne_zero _ hb0)
  have em1 : (A - 1) * b⁻¹ - A = 0 :=
    (mul_eq_zero.mp hm1').resolve_left (zpow_ne_zero _ hb0)
  have em1_b : (A - 1) - A * b = 0 := by
    have this := congrArg (· * b) em1
    rw [zero_mul, sub_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one] at this
    exact this
  have hb1 : b = 1 := eq_of_sub_eq_zero (by linear_combination e1 + em1_b)
  subst hb1
  have e1_1 : (1 : ℂ) = 0 := by linear_combination e1
  exact one_ne_zero e1_1

/-- For any nonzero degree `k`, any parameter `q` (non-resonant or resonant), and any `b : ℂ` with
`b ≠ 0`, the critical-line operator `BlockWitt.lineOp k k' (fun i ↦ b ^ i)` is never a weight-zero
Lie Rota--Baxter operator on `BlockWitt ℂ q`. -/
theorem not_isLieRotaBaxterOp_zero_lineOp_zpow (q : ℂ) {k k' : ℤ} (hk : k ≠ 0) {b : ℂ}
    (hb0 : b ≠ 0) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : ℂ)
        (BlockWitt.lineOp (R := ℂ) (q := q) k k' (fun i : ℤ ↦ b ^ i)) := by
  rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff hk]
  exact not_isLineRBEq_zpow q k' hb0

end LinearProfileInadmissibility

/-! ### 3. Refutations of the Non-Resonant `k ≠ 0` Classification -/

section NonResonantClassificationRefutations

/-- At `q = 1`, `k = 1`, `k' = 0`, the single-point delta profile supported at `(m₀, -m₀ - 2)`
satisfies the exact shifted Rota--Baxter equation `BlockWitt.IsShiftedRBEq 1 1 0` for every
`m₀ : ℤ` (hence gives a weight-zero Lie Rota--Baxter operator on any horizontal line `m = m₀`). -/
theorem offlineDelta_isShiftedRBEq (m₀ : ℤ) :
    BlockWitt.IsShiftedRBEq (1 : ℂ) 1 0
      (fun p : ℤ × ℤ ↦ if p = (m₀, -m₀ - 2) then (1 : ℂ) else 0) := by
  rw [BlockWitt.isShiftedRBEq_iff]
  intro m i n j
  by_cases hm : (m, i) = (m₀, -m₀ - 2) <;> by_cases hn : (n, j) = (m₀, -m₀ - 2)
  · rcases Prod.mk.inj hm with ⟨hm1, hi1⟩
    rcases Prod.mk.inj hn with ⟨hn1, hj1⟩
    rw [hm1, hi1, hn1, hj1]
    simp
  · rcases Prod.mk.inj hm with ⟨hm1, hi1⟩
    rw [hm1, hi1]
    by_cases hsum : (m₀ + n + 1, -m₀ - 2 + j + 0) = (m₀, -m₀ - 2)
    · rcases Prod.mk.inj hsum with ⟨hn1, hj0⟩
      have hn' : n = -1 := by omega
      have hj' : j = 0 := by omega
      rw [hn', hj']
      have hne : ((-1 : ℤ), (0 : ℤ)) ≠ (m₀, -m₀ - 2) := fun heq ↦ hn (by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (hn'.trans h1) (hj'.trans h2))
      simp only [↓reduceIte, hne, mul_zero, zero_mul, add_zero, one_mul]
      push_cast; ring
    · have hn' : (n, j) ≠ (m₀, -m₀ - 2) := hn
      simp only [↓reduceIte, hn', hsum, mul_zero, zero_mul]
  · rcases Prod.mk.inj hn with ⟨hn1, hj1⟩
    rw [hn1, hj1]
    by_cases hsum : (m + m₀ + 1, i + (-m₀ - 2) + 0) = (m₀, -m₀ - 2)
    · rcases Prod.mk.inj hsum with ⟨hm1, hi0⟩
      have hm' : m = -1 := by omega
      have hi' : i = 0 := by omega
      rw [hm', hi']
      have hne : ((-1 : ℤ), (0 : ℤ)) ≠ (m₀, -m₀ - 2) := fun heq ↦ hm (by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (hm'.trans h1) (hi'.trans h2))
      simp only [hne, ↓reduceIte, zero_mul, zero_add, one_mul]
      push_cast; ring
    · simp only [hm, ↓reduceIte, hsum, zero_mul]
  · simp [hm, hn]

/-- At `q = 1`, `k = 1`, `k' = 0`, the single-point delta profile supported at `(m₀, -m₀ - 2)` also
satisfies the literal source equation `BlockWitt.IsPaperRBEq 1 1 0` for every `m₀ : ℤ`. -/
theorem offlineDelta_isPaperRBEq (m₀ : ℤ) :
    BlockWitt.IsPaperRBEq (1 : ℂ) 1 0
      (fun p : ℤ × ℤ ↦ if p = (m₀, -m₀ - 2) then (1 : ℂ) else 0) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro m i n j
  by_cases hm : (m, i) = (m₀, -m₀ - 2) <;> by_cases hn : (n, j) = (m₀, -m₀ - 2)
  · rcases Prod.mk.inj hm with ⟨hm1, hi1⟩
    rcases Prod.mk.inj hn with ⟨hn1, hj1⟩
    rw [hm1, hi1, hn1, hj1]
    have hne : (m₀ + m₀ + 1, -m₀ - 2 + (-m₀ - 2) + 0) ≠ (m₀, -m₀ - 2) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      omega
    simp only [↓reduceIte, hne, sub_self, mul_zero, zero_mul]
  · rcases Prod.mk.inj hm with ⟨hm1, hi1⟩
    rw [hm1, hi1]
    by_cases hsum : (m₀ + n + 1, -m₀ - 2 + j + 0) = (m₀, -m₀ - 2)
    · rcases Prod.mk.inj hsum with ⟨hn1, hj0⟩
      have hn' : n = -1 := by omega
      have hj' : j = 0 := by omega
      rw [hn', hj']
      have hne : ((-1 : ℤ), (0 : ℤ)) ≠ (m₀, -m₀ - 2) := fun heq ↦ hn (by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (hn'.trans h1) (hj'.trans h2))
      simp only [↓reduceIte, hne, mul_zero, zero_mul, sub_zero, one_mul]
      push_cast; ring
    · simp only [↓reduceIte, hn, hsum, mul_zero, zero_mul]
  · rcases Prod.mk.inj hn with ⟨hn1, hj1⟩
    rw [hn1, hj1]
    by_cases hsum : (m + m₀ + 1, i + (-m₀ - 2) + 0) = (m₀, -m₀ - 2)
    · rcases Prod.mk.inj hsum with ⟨hm1, hi0⟩
      have hm' : m = -1 := by omega
      have hi' : i = 0 := by omega
      rw [hm', hi']
      have hne : ((-1 : ℤ), (0 : ℤ)) ≠ (m₀, -m₀ - 2) := fun heq ↦ hm (by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (hm'.trans h1) (hi'.trans h2))
      simp only [hne, ↓reduceIte, zero_mul, zero_sub, one_mul]
      push_cast; ring
    · simp only [hm, ↓reduceIte, hsum, zero_mul]
  · simp [hm, hn]

/-- Refutation of critical-line support localization in the non-resonant `k ≠ 0` regime: at
`q = 1, k = 1, k' = 0`, the off-line delta profile `f(m, i) = δ_{(m, i), (0, -2)}` yields a
weight-zero Lie Rota--Baxter operator and satisfies `BlockWitt.IsPaperRBEq 1 1 0`, yet is nonzero
at `m = 0 ≠ -1 = -k`. -/
theorem exists_nonresonant_offline_rb :
    ∃ (q : ℂ) (k k' : ℤ) (f : ℤ × ℤ → ℂ),
      q ≠ (k' : ℂ) ∧ k ≠ 0 ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.homOp (R := ℂ) (q := q) k k' f) ∧
      BlockWitt.IsPaperRBEq q k k' f ∧
      ¬ ∀ m i : ℤ, m ≠ -k → f (m, i) = 0 := by
  let f : ℤ × ℤ → ℂ := fun p ↦ if p = (0, -2) then 1 else 0
  refine ⟨1, 1, 0, f, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [BlockWitt.isLieRotaBaxterOp_zero_homOp_iff]
    simpa [f] using offlineDelta_isShiftedRBEq 0
  · simpa [f] using offlineDelta_isPaperRBEq 0
  · intro hall
    have h0 := hall 0 (-2) (by omega)
    simp [f] at h0

/-- Refutation of finite-support/triviality expectations on the critical line in the non-resonant
`k ≠ 0` regime: at `q = 1/2, k = 1, k' = 0`, the everywhere-nonzero profile `g(i) = 1 / (i + 1/2)`
yields a weight-zero Lie Rota--Baxter operator `BlockWitt.lineOp 1 0 g` with infinite support. -/
theorem exists_nonresonant_infinite_support_rb :
    ∃ (q : ℂ) (k k' : ℤ) (g : ℤ → ℂ),
      q ≠ (k' : ℂ) ∧ k ≠ 0 ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.lineOp (R := ℂ) (q := q) k k' g) ∧
      Set.Infinite (Function.support g) := by
  let g : ℤ → ℂ := fun i ↦ 1 / ((i : ℂ) + (1 / 2 : ℂ))
  have hden : ∀ i : ℤ, (i : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
    intro i hi
    have h2 : ((2 * i + 1 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination (2 : ℂ) * hi
    have hz : 2 * i + 1 = 0 := Int.cast_eq_zero.mp h2
    omega
  refine ⟨1 / 2, 1, 0, g, by norm_num, by norm_num, ?_, ?_⟩
  · rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff (by norm_num : (1 : ℤ) ≠ 0),
      BlockWitt.isLineRBEq_iff]
    intro i j
    simp only [g, add_zero, mul_one_div_cancel (hden i), mul_one_div_cancel (hden j), sub_self,
      mul_zero]
  · have hsupp : Function.support g = Set.univ := by
      ext i
      simp only [Function.mem_support, Set.mem_univ, iff_true, g]
      exact one_div_ne_zero (hden i)
    rw [hsupp]
    exact Set.infinite_univ

/-- Every constant profile `g(i) ≡ c` satisfies the literal non-resonant 1D equation
`BlockWitt.IsPaperNonresEq q k'` over any commutative ring `R`. -/
theorem const_isPaperNonresEq {R : Type*} [CommRing R] (q : R) (k' : ℤ) (c : R) :
    BlockWitt.IsPaperNonresEq q k' (fun _ ↦ c) := by
  rw [BlockWitt.isPaperNonresEq_iff]
  intro i j
  push_cast; ring

/-- No nonzero constant profile `g(i) ≡ c` satisfies the exact critical-line Rota--Baxter equation
`BlockWitt.IsLineRBEq q k'` over any integral domain. -/
theorem not_isLineRBEq_const {R : Type*} [CommRing R] [IsDomain R]
    (q : R) (k' : ℤ) {c : R} (hc : c ≠ 0) :
    ¬ BlockWitt.IsLineRBEq q k' (fun _ ↦ c) := by
  rw [BlockWitt.isLineRBEq_iff]
  intro h
  have h10 := h 1 0
  push_cast at h10
  have hsq : c * c = 0 := by linear_combination h10
  exact hc (mul_self_eq_zero.mp hsq)

/-- Refutation of sufficiency in the non-resonant `k ≠ 0` classification: the constant profile
`g(i) ≡ 1` satisfies `BlockWitt.IsPaperNonresEq 1 0`, yet `BlockWitt.lineOp 1 0 (fun _ ↦ 1)` is
not a weight-zero Lie Rota--Baxter operator and `BlockWitt.lineProfile 1 (fun _ ↦ 1)` fails
`BlockWitt.IsPaperRBEq 1 1 0`. -/
theorem const_one_isPaperNonresEq_and_not_rb :
    BlockWitt.IsPaperNonresEq (1 : ℂ) 0 (fun _ ↦ 1) ∧
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : ℂ)
        (BlockWitt.lineOp (R := ℂ) (q := 1) 1 0 (fun _ ↦ 1)) ∧
    ¬ BlockWitt.IsPaperRBEq (1 : ℂ) 1 0 (BlockWitt.lineProfile 1 (fun _ ↦ 1)) := by
  refine ⟨const_isPaperNonresEq (1 : ℂ) 0 1, ?_, ?_⟩
  · rw [BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff (by norm_num : (1 : ℤ) ≠ 0)]
    exact not_isLineRBEq_const (1 : ℂ) 0 one_ne_zero
  · rw [BlockWitt.isPaperRBEq_iff]
    intro h
    have hval := h (-1) 0 (-1) 1
    simp only [BlockWitt.lineProfile_apply, show (-1 : ℤ) + -1 + 1 = -1 by omega,
      ↓reduceIte] at hval
    norm_num at hval

end NonResonantClassificationRefutations

/-! ### 4. Refutations of the Canonical Profile Admissibility Claims -/

section CanonicalProfileRefutations

/-- Refutation of universal Kronecker-delta admissibility: at `q = 1, k' = 0, i₀ = 1`, the
Kronecker delta `g(i) = δ_{i, 1}` violates both `BlockWitt.IsPaperNonresEq 1 0` and
`BlockWitt.IsLineRBEq 1 0` at `(i, j) = (1, 0)`. -/
theorem not_kronecker_isPaperNonresEq :
    ∃ (q : ℂ) (k' i₀ : ℤ),
      q ≠ (k' : ℂ) ∧
      ¬ BlockWitt.IsPaperNonresEq q k' (fun i : ℤ ↦ if i = i₀ then (1 : ℂ) else 0) ∧
      ¬ BlockWitt.IsLineRBEq q k' (fun i : ℤ ↦ if i = i₀ then (1 : ℂ) else 0) := by
  refine ⟨1, 0, 1, by norm_num, ?_, ?_⟩
  · rw [BlockWitt.isPaperNonresEq_iff]
    intro h
    have h10 := h 1 0
    norm_num at h10
  · rw [BlockWitt.isLineRBEq_iff]
    intro h
    have h10 := h 1 0
    norm_num at h10

/-- Refutation of universal finite-support admissibility: at `q = 1, k' = 0`, the two-point profile
supported on `{0, 1}` with `g(0) = 2` and `g(1) = 1` violates both `BlockWitt.IsPaperNonresEq 1 0`
(at `(1, 0)`) and `BlockWitt.IsLineRBEq 1 0` (at `(1, -1)`). -/
theorem not_finite_support_isPaperNonresEq :
    ∃ (q : ℂ) (k' : ℤ) (g : ℤ → ℂ),
      q ≠ (k' : ℂ) ∧ Set.Finite (Function.support g) ∧
      ¬ BlockWitt.IsPaperNonresEq q k' g ∧ ¬ BlockWitt.IsLineRBEq q k' g := by
  let g : ℤ → ℂ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 0
  have hfin : Set.Finite (Function.support g) := by
    have hsub : Function.support g ⊆ ({0, 1} : Set ℤ) := by
      intro i hi
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hi (by simp [g, hmem.1, hmem.2])
    exact (Set.toFinite ({0, 1} : Set ℤ)).subset hsub
  refine ⟨1, 0, g, by norm_num, hfin, ?_, ?_⟩
  · rw [BlockWitt.isPaperNonresEq_iff]
    intro h
    have h10 := h 1 0
    norm_num [g] at h10
  · rw [BlockWitt.isLineRBEq_iff]
    intro h
    have h1m1 := h 1 (-1)
    norm_num [g] at h1m1

/-- Refutation of universal exclusion of non-constant periodic profiles: at `q = 1, k' = 0`, the
period-2 indicator `g(i) = 1` for even `i` and `0` for odd `i` is non-constant (`g 0 ≠ g 1`) yet
satisfies `BlockWitt.IsPaperNonresEq 1 0 g` identically for all `i, j : ℤ`. -/
theorem periodic_even_isPaperNonresEq :
    ∃ (q : ℂ) (k' : ℤ) (g : ℤ → ℂ),
      q ≠ (k' : ℂ) ∧ (∀ i : ℤ, g (i + 2) = g i) ∧ g 0 ≠ g 1 ∧
      BlockWitt.IsPaperNonresEq q k' g := by
  let g : ℤ → ℂ := fun i ↦ if i % 2 = 0 then 1 else 0
  refine ⟨1, 0, g, by norm_num, ?_, by norm_num [g], ?_⟩
  · intro i
    simp [g]
  · rw [BlockWitt.isPaperNonresEq_iff]
    intro i j
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
    · have hij : (i + j) % 2 = 0 := by omega
      simp only [g, add_zero, hi, hj, hij, ↓reduceIte, mul_one, one_mul]
      ring
    · have hij : (i + j) % 2 ≠ 0 := by omega
      simp only [g, add_zero, hi, hj, hij, ↓reduceIte, mul_zero, zero_mul]
    · have hij : (i + j) % 2 ≠ 0 := by omega
      simp only [g, add_zero, hi, hj, hij, ↓reduceIte, mul_zero, zero_mul]
    · simp only [g, add_zero, hi, hj, ↓reduceIte, mul_zero, sub_self]

end CanonicalProfileRefutations

end

end Papers.arxiv_2512_12093
