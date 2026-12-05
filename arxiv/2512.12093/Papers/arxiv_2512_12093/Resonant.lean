module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2512_12093.Defs
public import Papers.arxiv_2512_12093.HomogeneousOperators
public import Papers.arxiv_2512_12093.NonResonant

/-!
# Resonant Regime ($q = k'$): Sound Families and Refutations of Single-Line Rigidity

Analysis of homogeneous weight-zero Lie Rota--Baxter operators of degree $(k, k')$ on `BlockWitt`
in the resonant regime $q = k'$, establishing sound operator families (arbitrary critical-line
profiles when $k = 0$, the exact 1D equation when $k \neq 0$, and arbitrary horizontal-line
profiles along $i = -2k'$ for every $(k, k')$) and proving explicit counterexamples refuting the
source claims of unrestricted critical-line profiles for $k \neq 0$ (constants, exponentials, and
non-constant polynomials), no-two-line superposition, and single-line rigidity.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_12093.lineOp_zero_resonant_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.lineProfile_zero_resonant_isPaperRBEq`,
  `Papers.arxiv_2512_12093.lineOp_resonant_isLieRotaBaxterOp_iff`: sound critical-line
  characterizations for $k = 0$ and $k \neq 0$ at resonance $q = k'$.
- `Papers.arxiv_2512_12093.horizLineProfile`,
  `Papers.arxiv_2512_12093.horizLineOp`,
  `Papers.arxiv_2512_12093.horizLineProfile_resonant_isShiftedRBEq`,
  `Papers.arxiv_2512_12093.horizLineOp_resonant_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.horizLineProfile_zero_isPaperRBEq`: sound horizontal-line
  families along $i = -2k'$ for every degree $(k, k')$.
- `Papers.arxiv_2512_12093.not_lineOp_resonant_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.not_lineProfile_resonant_isPaperRBEq`,
  `Papers.arxiv_2512_12093.not_lineOp_resonant_zpow_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.not_lineProfile_resonant_zpow_isPaperRBEq`,
  `Papers.arxiv_2512_12093.not_lineOp_resonant_poly_isLieRotaBaxterOp`,
  `Papers.arxiv_2512_12093.not_lineProfile_resonant_poly_isPaperRBEq`,
  `Papers.arxiv_2512_12093.forall_lineOp_isLieRotaBaxterOp_iff`: refutations of universal
  critical-line profile admissibility at resonance when $k \neq 0$.
- `Papers.arxiv_2512_12093.twoLineResonantProfile`,
  `Papers.arxiv_2512_12093.not_no_two_line_superposition`,
  `Papers.arxiv_2512_12093.not_resonant_supported_on_neg_k`,
  `Papers.arxiv_2512_12093.exists_resonant_all_vertical_lines_rb`: refutations of
  no-two-line superposition and single-line rigidity at resonance.

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Section 4.2, Section 5 (`\label{thm:complete}`(2)), and
    Section 2 (`\label{thm:abstract_dichotomy}`(2)): sound $k = 0$ cases of
    `lineOp_zero_resonant_isLieRotaBaxterOp` and `lineProfile_zero_resonant_isPaperRBEq`.

## Formalization Notes

- Section 4.2, Section 5 (`\label{thm:complete}`(2) $\Leftarrow$,
  `\label{rem:regimes}`(1), `\label{tab:profiles}` Rows 4–5), and Section 2
  (`\label{thm:abstract_dichotomy}`(2) $\Leftarrow$): when $k \neq 0$ and $q = k'$, arbitrary
  critical-line profiles (constants, exponentials, non-constant polynomials) are refuted by
  `not_lineOp_resonant_isLieRotaBaxterOp`, `not_lineProfile_resonant_isPaperRBEq`,
  `not_lineOp_resonant_zpow_isLieRotaBaxterOp`, `not_lineProfile_resonant_zpow_isPaperRBEq`,
  `not_lineOp_resonant_poly_isLieRotaBaxterOp`, and `not_lineProfile_resonant_poly_isPaperRBEq`
  (the source proof at `main.tex:316` erroneously replaces $g(j)$ by $g(i)$ and omits the nonzero
  left-hand bracket in `\label{eq:RB}`).
- Section 4.2, Section 5
  (`\label{thm:complete}`(2) $\Rightarrow$), and Section 2
  (`\label{thm:abstract_dichotomy}`(2) $\Rightarrow$): refuted by `not_no_two_line_superposition`,
  `not_resonant_supported_on_neg_k`, and `exists_resonant_all_vertical_lines_rb`.
-/

namespace Papers.arxiv_2512_12093

public section

/-! ### 1. Sound Resonant Characterizations and Horizontal-Line Families -/

section ResonantSoundFamilies

/-- For any parameter `q : R`, integer `k' : ℤ`, and profile `g : ℤ → R`, the degree-`(0, k')`
critical-line operator `BlockWitt.lineOp 0 k' g` is a weight-zero Lie Rota--Baxter operator on
`BlockWitt R q`. -/
theorem lineOp_zero_resonant_isLieRotaBaxterOp {R : Type*} [CommRing R] {q : R} {k' : ℤ}
    (g : ℤ → R) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (BlockWitt.lineOp (R := R) (q := q) 0 k' g) :=
  lineOp_zero_isLieRotaBaxterOp g

/-- For any parameter `q : R`, integer `k' : ℤ`, and profile `g : ℤ → R`, the degree-`(0, k')`
critical-line profile `BlockWitt.lineProfile 0 g` satisfies `BlockWitt.IsPaperRBEq q 0 k'`. -/
theorem lineProfile_zero_resonant_isPaperRBEq {R : Type*} [CommRing R] {q : R} {k' : ℤ}
    (g : ℤ → R) : BlockWitt.IsPaperRBEq q 0 k' (BlockWitt.lineProfile 0 g) :=
  lineProfile_zero_isPaperRBEq g

/-- Over a characteristic-zero integral domain at resonance `q = (k' : R)`, a nonzero-shift
critical-line operator `BlockWitt.lineOp k k' g` (`k ≠ 0`) is a weight-zero Lie Rota--Baxter
operator if and only if `g` satisfies `BlockWitt.IsLineRBEq (k' : R) k' g`. -/
theorem lineOp_resonant_isLieRotaBaxterOp_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {k k' : ℤ} (hk : k ≠ 0) (g : ℤ → R) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (BlockWitt.lineOp (R := R) (q := (k' : R)) k k' g) ↔
      BlockWitt.IsLineRBEq (k' : R) k' g :=
  BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff hk

/-- Scalar profile supported on the horizontal line `i = a` with 1D profile `h : ℤ → R`. -/
@[expose] def horizLineProfile {R : Type*} [Zero R] (a : ℤ) (h : ℤ → R) : ℤ × ℤ → R :=
  fun p ↦ if p.2 = a then h p.1 else 0

/-- Definitional unfolding of `horizLineProfile`. -/
theorem horizLineProfile_def {R : Type*} [Zero R] (a : ℤ) (h : ℤ → R) :
    horizLineProfile a h = fun p ↦ if p.2 = a then h p.1 else 0 := rfl

@[simp, grind =] theorem horizLineProfile_apply {R : Type*} [Zero R] (a : ℤ) (h : ℤ → R)
    (p : ℤ × ℤ) : horizLineProfile a h p = if p.2 = a then h p.1 else 0 := rfl

/-- Homogeneous operator of degree `(k, k')` supported on the horizontal line `i = a`. -/
@[expose] noncomputable def horizLineOp {R : Type*} [Semiring R] {q : R} (k k' a : ℤ)
    (h : ℤ → R) : BlockWitt R q →ₗ[R] BlockWitt R q :=
  BlockWitt.homOp k k' (horizLineProfile a h)

/-- Definitional unfolding of `horizLineOp`. -/
theorem horizLineOp_def {R : Type*} [Semiring R] {q : R} (k k' a : ℤ) (h : ℤ → R) :
    horizLineOp (R := R) (q := q) k k' a h = BlockWitt.homOp k k' (horizLineProfile a h) := rfl

@[simp, grind =] theorem horizLineOp_L {R : Type*} [Semiring R] {q : R} (k k' a : ℤ) (h : ℤ → R)
    (m i : ℤ) : horizLineOp (R := R) (q := q) k k' a h (BlockWitt.L R q m i) =
      if i = a then h m • BlockWitt.L R q (m + k) (a + k') else 0 := by
  rw [horizLineOp_def, BlockWitt.homOp_L, horizLineProfile_apply]
  split_ifs with hi
  · subst hi; rfl
  · simp

/-- Every horizontal-line operator `horizLineOp k k' a h` is homogeneous of degree `(k, k')`. -/
theorem isHomogeneousOfDegree_horizLineOp {R : Type*} [Semiring R] {q : R} (k k' a : ℤ)
    (h : ℤ → R) : BlockWitt.IsHomogeneousOfDegree k k' (horizLineOp (R := R) (q := q) k k' a h) :=
  BlockWitt.isHomogeneousOfDegree_homOp k k' (horizLineProfile a h)

/-- At resonance `q = (k' : R)`, every horizontal-line profile along `i = -2 * k'` satisfies the
exact shifted Rota--Baxter equation `BlockWitt.IsShiftedRBEq (k' : R) k k'` for arbitrary
`k k' : ℤ` and arbitrary `h : ℤ → R`. -/
theorem horizLineProfile_resonant_isShiftedRBEq {R : Type*} [CommRing R] (k k' : ℤ) (h : ℤ → R) :
    BlockWitt.IsShiftedRBEq (k' : R) k k' (horizLineProfile (-2 * k') h) := by
  rw [BlockWitt.isShiftedRBEq_iff]
  intro m i n j
  by_cases hi : i = -2 * k' <;> by_cases hj : j = -2 * k'
  · by_cases hij : i + j + k' = -2 * k'
    · simp only [horizLineProfile_apply, eq_true hi, eq_true hj, eq_true hij, ↓reduceIte]
      have hk0 : k' = 0 := by omega
      subst hk0 hi hj
      push_cast; ring
    · simp only [horizLineProfile_apply, eq_true hi, eq_true hj, eq_false hij, ↓reduceIte]
      subst hi hj
      push_cast; ring
  · by_cases hij : i + j + k' = -2 * k'
    · simp only [horizLineProfile_apply, eq_true hi, eq_false hj, eq_true hij, ↓reduceIte]
      have hj' : j = -k' := by omega
      subst hi hj'
      push_cast; ring
    · simp only [horizLineProfile_apply, eq_true hi, eq_false hj, eq_false hij, ↓reduceIte]
      ring
  · by_cases hij : i + j + k' = -2 * k'
    · simp only [horizLineProfile_apply, eq_false hi, eq_true hj, eq_true hij, ↓reduceIte]
      have hi' : i = -k' := by omega
      subst hi' hj
      push_cast; ring
    · simp only [horizLineProfile_apply, eq_false hi, eq_true hj, eq_false hij, ↓reduceIte]
      ring
  · simp only [horizLineProfile_apply, eq_false hi, eq_false hj, ↓reduceIte]
    ring

/-- At resonance `q = (k' : R)`, every horizontal-line operator `horizLineOp k k' (-2 * k') h` is
a weight-zero Lie Rota--Baxter operator on `BlockWitt R (k' : R)` for arbitrary `k, k' : ℤ` and
arbitrary `h : ℤ → R`. -/
theorem horizLineOp_resonant_isLieRotaBaxterOp {R : Type*} [CommRing R] (k k' : ℤ) (h : ℤ → R) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R)
      (horizLineOp (R := R) (q := (k' : R)) k k' (-2 * k') h) := by
  rw [horizLineOp_def, BlockWitt.isLieRotaBaxterOp_zero_homOp_iff]
  exact horizLineProfile_resonant_isShiftedRBEq k k' h

/-- At `q = 0` and `k' = 0`, every horizontal-line profile along `i = 0` also satisfies the literal
source equation `BlockWitt.IsPaperRBEq (0 : R) k 0` for arbitrary `k : ℤ` and `h : ℤ → R`. -/
theorem horizLineProfile_zero_isPaperRBEq {R : Type*} [CommRing R] (k : ℤ) (h : ℤ → R) :
    BlockWitt.IsPaperRBEq (0 : R) k 0 (horizLineProfile 0 h) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro m i n j
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · have hij : i + j + 0 = 0 := by omega
    simp only [horizLineProfile_apply, eq_true hi, eq_true hj, eq_true hij, ↓reduceIte]
    subst hi hj
    push_cast; ring
  · have hij : i + j + 0 ≠ 0 := by omega
    simp only [horizLineProfile_apply, eq_true hi, eq_false hj, eq_false hij, ↓reduceIte]
    ring
  · have hij : i + j + 0 ≠ 0 := by omega
    simp only [horizLineProfile_apply, eq_false hi, eq_true hj, eq_false hij, ↓reduceIte]
    ring
  · simp only [horizLineProfile_apply, eq_false hi, eq_false hj, ↓reduceIte]
    ring

end ResonantSoundFamilies

/-! ### 2. Refutations of Arbitrary Critical-Line Profile Claims at Resonance -/

section ResonantCriticalLineRefutations

/-- Over any integral domain, no nonzero constant profile `g(i) ≡ c` satisfies
`BlockWitt.IsLineRBEq q k'` for any parameters `q : R` and `k' : ℤ`. -/
theorem not_isLineRBEq_const_resonant {R : Type*} [CommRing R] [IsDomain R]
    (q : R) (k' : ℤ) {c : R} (hc : c ≠ 0) : ¬ BlockWitt.IsLineRBEq q k' (fun _ ↦ c) :=
  not_isLineRBEq_const q k' hc

/-- Over any characteristic-zero integral domain, for every `k ≠ 0`, `k' : ℤ`, and `c ≠ 0`, the
resonant critical-line operator `BlockWitt.lineOp (q := (k' : R)) k k' (fun _ ↦ c)` is not a
weight-zero Lie Rota--Baxter operator. -/
theorem not_lineOp_resonant_const_isLieRotaBaxterOp {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k k' : ℤ} (hk : k ≠ 0) {c : R} (hc : c ≠ 0) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : R)
        (BlockWitt.lineOp (R := R) (q := (k' : R)) k k' (fun _ ↦ c)) := by
  rw [lineOp_resonant_isLieRotaBaxterOp_iff hk]
  exact not_isLineRBEq_const_resonant (k' : R) k' hc

/-- Over any characteristic-zero integral domain, for every `k ≠ 0`, `k' : ℤ`, and `c ≠ 0`, the
constant critical-line profile fails `BlockWitt.IsPaperRBEq (k' : R) k k'`. -/
theorem not_lineProfile_resonant_const_isPaperRBEq {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k k' : ℤ} (hk : k ≠ 0) {c : R} (hc : c ≠ 0) :
    ¬ BlockWitt.IsPaperRBEq (k' : R) k k' (BlockWitt.lineProfile k (fun _ ↦ c)) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro h
  have hval := h (-k) 0 (-k) 1
  simp only [BlockWitt.lineProfile_apply, show (-k : ℤ) + -k + k = -k by omega,
    ↓reduceIte] at hval
  push_cast at hval
  have hzero : ((2 * k * (2 * k' + 1) : ℤ) : R) * (c * c) = 0 := by
    push_cast
    linear_combination hval
  have hint : (2 * k * (2 * k' + 1) : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) hk) (by omega)
  rcases mul_eq_zero.mp hzero with hcoeff | hcc
  · exact (Int.cast_ne_zero.mpr hint) hcoeff
  · exact hc (mul_self_eq_zero.mp hcc)

/-- Concrete refutation of `Prop. 4.4`, `Thm. 4.6` ($\Leftarrow$), `Thm. 5.1(2)` ($\Leftarrow$),
`Rem. 5.2(1)`, and `Thm. 2.1(2)` ($\Leftarrow$) for genuine weight-zero Lie Rota--Baxter
operators: at `q = 0, k = 1, k' = 0` (`q = k'`), the constant critical-line operator
`BlockWitt.lineOp 1 0 (fun _ ↦ 1)` is not a weight-zero Lie Rota--Baxter operator. -/
theorem not_lineOp_resonant_isLieRotaBaxterOp :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.lineOp (R := ℂ) (q := 0) 1 0 (fun _ ↦ 1)) :=
  by
    have h := not_lineOp_resonant_const_isLieRotaBaxterOp (R := ℂ) (k := 1) (k' := 0)
      (by norm_num) (c := 1) one_ne_zero
    rwa [Int.cast_zero] at h

/-- Concrete refutation of `Prop. 4.4`, `Thm. 4.6` ($\Leftarrow$), `Thm. 5.1(2)` ($\Leftarrow$),
and `Rem. 5.2(1)` for the literal source equation: at `q = 0, k = 1, k' = 0` (`q = k'`),
`BlockWitt.lineProfile 1 (fun _ ↦ 1)` fails `BlockWitt.IsPaperRBEq 0 1 0`. -/
theorem not_lineProfile_resonant_isPaperRBEq :
    ¬ BlockWitt.IsPaperRBEq (0 : ℂ) 1 0 (BlockWitt.lineProfile 1 (fun _ ↦ 1)) := by
  have h := not_lineProfile_resonant_const_isPaperRBEq (R := ℂ) (k := 1) (k' := 0)
    (by norm_num) (c := 1) one_ne_zero
  rwa [Int.cast_zero] at h

/-- Refutation of `Tab. 1` Row 4 in Regime I (`q = k', k ≠ 0`): for every nonzero `b : ℂ` and
every `k ≠ 0`, `BlockWitt.lineOp k k' (fun i ↦ b ^ i)` fails to be a weight-zero Lie Rota--Baxter
operator on `BlockWitt ℂ (k' : ℂ)`. -/
theorem not_lineOp_resonant_zpow_isLieRotaBaxterOp {k k' : ℤ} (hk : k ≠ 0) {b : ℂ}
    (hb0 : b ≠ 0) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : ℂ)
        (BlockWitt.lineOp (R := ℂ) (q := (k' : ℂ)) k k' (fun i : ℤ ↦ b ^ i)) :=
  not_isLieRotaBaxterOp_zero_lineOp_zpow (k' : ℂ) hk hb0

/-- Refutation of `Tab. 1` Row 4 in Regime I (`q = k', k ≠ 0`) for the literal source equation: at
`k ≠ 0` and `b ≠ 0`, `BlockWitt.lineProfile k (fun i ↦ b ^ i)` fails
`BlockWitt.IsPaperRBEq (k' : ℂ) k k'`. -/
theorem not_lineProfile_resonant_zpow_isPaperRBEq {k k' : ℤ} (hk : k ≠ 0) {b : ℂ} (hb0 : b ≠ 0) :
    ¬ BlockWitt.IsPaperRBEq (k' : ℂ) k k' (BlockWitt.lineProfile k (fun i ↦ b ^ i)) := by
  rw [BlockWitt.isPaperRBEq_iff]
  intro h
  have hd := h (-k) 1 (-k) 1
  simp only [BlockWitt.lineProfile_apply, show (-k : ℤ) + -k + k = -k by omega, ↓reduceIte,
    zpow_one, sub_self, mul_zero, show (-k + k : ℤ) = 0 by omega, Int.cast_zero, zero_mul,
    sub_zero, zero_sub, Int.cast_neg, neg_mul, Int.cast_one] at hd
  have hprod : ((2 * k * (2 * k' + 1) : ℤ) : ℂ) * b ^ (1 + 1 + k') * b = 0 := by
    have hpow_eq : b ^ (1 + 1 + k') = b ^ (2 + k') := rfl
    push_cast at hd ⊢
    linear_combination hd
  have hint : (2 * k * (2 * k' + 1) : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) hk) (by omega)
  have hpow : b ^ (1 + 1 + k') ≠ 0 := zpow_ne_zero _ hb0
  exact absurd hprod (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hint) hpow) hb0)

/-- Refutation of `Tab. 1` Row 5 in Regime I (`q = k', k ≠ 0`): for every `k ≠ 0` and every
non-constant polynomial `P` (`1 ≤ P.natDegree`), `BlockWitt.lineOp k k' (fun i ↦ P.eval (i : R))`
fails to be a weight-zero Lie Rota--Baxter operator on `BlockWitt R (k' : R)`. -/
theorem not_lineOp_resonant_poly_isLieRotaBaxterOp {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k k' : ℤ} (hk : k ≠ 0) (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) :
    ¬ RotaBaxter.IsLieRotaBaxterOp (0 : R)
        (BlockWitt.lineOp (R := R) (q := (k' : R)) k k' (fun i : ℤ ↦ P.eval (i : R))) :=
  not_isLieRotaBaxterOp_zero_lineOp_poly hk P hdeg

/-- Refutation of `Tab. 1` Row 5 in Regime I (`q = k', k ≠ 0`) for the literal source equation: at
`k ≠ 0` and `1 ≤ P.natDegree`, `BlockWitt.lineProfile k (fun i ↦ P.eval (i : R))` fails
`BlockWitt.IsPaperRBEq (k' : R) k k'`. -/
theorem not_lineProfile_resonant_poly_isPaperRBEq {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k k' : ℤ} (hk : k ≠ 0) (P : Polynomial R) (hdeg : 1 ≤ P.natDegree) :
    ¬ BlockWitt.IsPaperRBEq (k' : R) k k'
        (BlockWitt.lineProfile k (fun i ↦ P.eval (i : R))) := by
  intro h
  rw [BlockWitt.isPaperRBEq_iff] at h
  have hinf : Set.Infinite (Set.range (fun i : ℤ ↦ (i : R))) :=
    Set.infinite_range_of_injective Int.cast_injective
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hfin : Set.Finite { x : R | P.IsRoot x } := Polynomial.finite_setOfPred_isRoot hP0
  obtain ⟨_, ⟨j, rfl⟩, hj_not_root⟩ := (hinf.sdiff hfin).nonempty
  have hj : P.eval (j : R) ≠ 0 := hj_not_root
  let s : R := P.eval (j : R)
  let a : R := (j : R) + (k' : R)
  let lhsP : Polynomial R :=
    Polynomial.C s * (Polynomial.X - Polynomial.C (j : R)) * P
  let innerP : Polynomial R :=
    (Polynomial.X + Polynomial.C (2 * (k' : R))) * P +
      Polynomial.C ((((j + k' : ℤ) : R) + (k' : R)) * s)
  let rhsP : Polynomial R :=
    (P.comp (Polynomial.X + Polynomial.C a)) * innerP
  have heq_int : ∀ i : ℤ, lhsP.eval (i : R) = rhsP.eval (i : R) := fun i ↦ by
    have hv := h (-k) i (-k) j
    have harg : (i : R) + a = ((i + j + k' : ℤ) : R) := by simp [a]; ring
    simp only [BlockWitt.lineProfile_apply, show (-k : ℤ) + -k + k = -k by omega,
      ↓reduceIte] at hv
    have hk_eq : (k : R) * (lhsP.eval (i : R) - rhsP.eval (i : R)) = 0 := by
      simp only [lhsP, rhsP, innerP, s, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp, harg]
      push_cast at hv ⊢
      linear_combination -hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk_eq).resolve_left (Int.cast_ne_zero.mpr hk))
  have hpoly_eq : lhsP = rhsP := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hsub : Set.range (fun i : ℤ ↦ (i : R)) ⊆ { x : R | lhsP.eval x = rhsP.eval x } := by
      rintro _ ⟨i, rfl⟩
      exact heq_int i
    exact hinf.mono hsub
  have hlhs_deg : lhsP.natDegree = 1 + P.natDegree := by
    have hCs : Polynomial.C s ≠ 0 := Polynomial.C_ne_zero.mpr hj
    have hXj : Polynomial.X - Polynomial.C (j : R) ≠ 0 := Polynomial.X_sub_C_ne_zero (j : R)
    have hmul1 : (Polynomial.C s * (Polynomial.X - Polynomial.C (j : R))).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hj, Polynomial.natDegree_X_sub_C]
    rw [show lhsP = (Polynomial.C s * (Polynomial.X - Polynomial.C (j : R))) * P from rfl,
      Polynomial.natDegree_mul (mul_ne_zero hCs hXj) hP0, hmul1]
  have hxp_deg : ((Polynomial.X + Polynomial.C (2 * (k' : R))) * P).natDegree =
      1 + P.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero _) hP0, Polynomial.natDegree_X_add_C]
  have hC_deg : (Polynomial.C ((((j + k' : ℤ) : R) + (k' : R)) * s)).natDegree <
      ((Polynomial.X + Polynomial.C (2 * (k' : R))) * P).natDegree := by
    rw [Polynomial.natDegree_C, hxp_deg]; omega
  have hinner_deg : innerP.natDegree = 1 + P.natDegree := by
    rw [show innerP = (Polynomial.X + Polynomial.C (2 * (k' : R))) * P +
          Polynomial.C ((((j + k' : ℤ) : R) + (k' : R)) * s) from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hC_deg, hxp_deg]
  have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C a)).natDegree = P.natDegree := by
    have hlead : P.leadingCoeff *
        (Polynomial.X + Polynomial.C a).leadingCoeff ^ P.natDegree ≠ 0 := by
      rw [(Polynomial.monic_X_add_C a).leadingCoeff, one_pow, mul_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hlead, Polynomial.natDegree_X_add_C, mul_one]
  have hinner_pos : 0 < innerP.natDegree := by omega
  have hcomp_pos : 0 < (P.comp (Polynomial.X + Polynomial.C a)).natDegree := by
    omega
  have hrhs_deg : rhsP.natDegree = P.natDegree + (1 + P.natDegree) := by
    rw [show rhsP = (P.comp (Polynomial.X + Polynomial.C a)) * innerP from rfl,
      Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hcomp_pos)
        (Polynomial.ne_zero_of_natDegree_gt hinner_pos), hcomp_deg, hinner_deg]
  rw [hpoly_eq, hrhs_deg] at hlhs_deg
  omega

/-- Exact characterization correcting `Rem. 5.2`: over a characteristic-zero integral domain, an
arbitrary critical-line profile `g : ℤ → R` produces a weight-zero Lie Rota--Baxter operator
`BlockWitt.lineOp k k' g` for all `g` if and only if `k = 0` (regardless of resonance `q = k'`). -/
theorem forall_lineOp_isLieRotaBaxterOp_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : R) (k k' : ℤ) :
    (∀ g : ℤ → R,
      RotaBaxter.IsLieRotaBaxterOp (0 : R) (BlockWitt.lineOp (R := R) (q := q) k k' g)) ↔
      k = 0 := by
  constructor
  · intro h
    by_contra hk
    have h1 := (BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff hk).mp (h (fun _ ↦ 1))
    exact not_isLineRBEq_const_resonant q k' one_ne_zero h1
  · rintro rfl g
    exact lineOp_zero_resonant_isLieRotaBaxterOp g

/-- Exact characterization correcting `Rem. 5.2` for the literal source equation: over a
characteristic-zero commutative ring, `BlockWitt.lineProfile k g` satisfies `BlockWitt.IsPaperRBEq`
for all `g : ℤ → R` if and only if `k = 0`. -/
theorem forall_lineProfile_isPaperRBEq_iff {R : Type*} [CommRing R] [CharZero R]
    (q : R) (k k' : ℤ) :
    (∀ g : ℤ → R, BlockWitt.IsPaperRBEq q k k' (BlockWitt.lineProfile k g)) ↔ k = 0 := by
  constructor
  · intro h
    have h1 := h (fun _ ↦ 1)
    rw [BlockWitt.isPaperRBEq_iff] at h1
    have hv1 := h1 (-k) 0 (-k) 1
    have hv2 := h1 (-k) 0 (-k) 2
    simp only [BlockWitt.lineProfile_apply, show (-k : ℤ) + -k + k = -k by omega,
      ↓reduceIte] at hv1 hv2
    push_cast at hv1 hv2
    have h2k : ((2 * k : ℤ) : R) = 0 := by
      push_cast
      linear_combination hv2 - hv1
    have hk2 : 2 * k = 0 := Int.cast_eq_zero.mp h2k
    omega
  · rintro rfl g
    exact lineProfile_zero_resonant_isPaperRBEq g

end ResonantCriticalLineRefutations

/-! ### 3. Refutations of No-Two-Line Superposition and Single-Line Rigidity -/

section ResonantSupportRefutations

/-- Explicit two-line resonant profile supported at `(0, 0)` and `(1, 0)` on the vertical lines
`m = 0` and `m = 1` (both lying on the horizontal line `i = 0`). -/
@[expose] def twoLineResonantProfile : ℤ × ℤ → ℂ :=
  fun p ↦ if (p.1 = 0 ∨ p.1 = 1) ∧ p.2 = 0 then 1 else 0

/-- Definitional unfolding of `twoLineResonantProfile`. -/
theorem twoLineResonantProfile_def :
    twoLineResonantProfile = fun p ↦ if (p.1 = 0 ∨ p.1 = 1) ∧ p.2 = 0 then 1 else 0 := rfl

@[simp, grind =] theorem twoLineResonantProfile_apply (p : ℤ × ℤ) :
    twoLineResonantProfile p = if (p.1 = 0 ∨ p.1 = 1) ∧ p.2 = 0 then 1 else 0 := rfl

private lemma twoLineResonantProfile_eq_horizLineProfile :
    twoLineResonantProfile =
      horizLineProfile 0 (fun m : ℤ ↦ if m = 0 ∨ m = 1 then (1 : ℂ) else 0) := by
  ext ⟨m, i⟩
  rw [twoLineResonantProfile_apply, horizLineProfile_apply]
  by_cases hi : i = 0 <;> simp [hi]

/-- At `q = 0, k = 1, k' = 0` (`q = k'`), `twoLineResonantProfile` induces a genuine weight-zero
Lie Rota--Baxter operator on `BlockWitt ℂ 0`. -/
theorem twoLineResonantProfile_isLieRotaBaxterOp :
    RotaBaxter.IsLieRotaBaxterOp (0 : ℂ)
      (BlockWitt.homOp (R := ℂ) (q := 0) 1 0 twoLineResonantProfile) := by
  rw [twoLineResonantProfile_eq_horizLineProfile, ← horizLineOp_def]
  have h := horizLineOp_resonant_isLieRotaBaxterOp (R := ℂ) 1 0
    (fun m : ℤ ↦ if m = 0 ∨ m = 1 then (1 : ℂ) else 0)
  rw [show (-2 * (0 : ℤ)) = 0 by omega, Int.cast_zero] at h
  exact h

/-- At `q = 0, k = 1, k' = 0` (`q = k'`), `twoLineResonantProfile` satisfies the literal source
equation `BlockWitt.IsPaperRBEq 0 1 0`. -/
theorem twoLineResonantProfile_isPaperRBEq :
    BlockWitt.IsPaperRBEq (0 : ℂ) 1 0 twoLineResonantProfile := by
  rw [twoLineResonantProfile_eq_horizLineProfile]
  exact horizLineProfile_zero_isPaperRBEq 1 _

/-- Refutation of `Thm. 4.5` (`thm:no_two_line`): at `q = 0, k = 1, k' = 0` (`q = k'`),
`twoLineResonantProfile` is supported on `{m = 0} ∪ {m = 1}`, is nonzero on both distinct
vertical lines, induces a genuine weight-zero Lie Rota--Baxter operator, and satisfies the literal
source equation `BlockWitt.IsPaperRBEq`. -/
theorem not_no_two_line_superposition :
    ∃ (q : ℂ) (k k' a b : ℤ) (f : ℤ × ℤ → ℂ),
      q = (k' : ℂ) ∧ a ≠ b ∧ (∀ m i : ℤ, f (m, i) ≠ 0 → m = a ∨ m = b) ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.homOp (R := ℂ) (q := q) k k' f) ∧
      BlockWitt.IsPaperRBEq q k k' f ∧ (∃ i : ℤ, f (a, i) ≠ 0) ∧ (∃ j : ℤ, f (b, j) ≠ 0) := by
  refine ⟨0, 1, 0, 0, 1, twoLineResonantProfile, by norm_num, by omega, ?_,
    twoLineResonantProfile_isLieRotaBaxterOp, twoLineResonantProfile_isPaperRBEq,
    ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  intro m i hne
  by_cases hm : (m = 0 ∨ m = 1) ∧ i = 0
  · exact hm.1
  · simp [hm] at hne

/-- Refutation of `Thm. 4.6` (`thm:rigidity_resonance`), `Thm. 5.1(2)` ($\Rightarrow$), and
`Thm. 2.1(2)` ($\Rightarrow$): at `q = 0, k = 1, k' = 0` (`q = k'`), there exists a nonzero
homogeneous weight-zero Lie Rota--Baxter operator `P` of degree `(1, 0)` that is not of the
critical-line form `BlockWitt.lineOp 1 0 g` for any `g : ℤ → ℂ`. -/
theorem not_resonant_supported_on_neg_k :
    ∃ (q : ℂ) (k k' : ℤ) (P : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q),
      q = (k' : ℂ) ∧ P ≠ 0 ∧ BlockWitt.IsHomogeneousOfDegree k k' P ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) P ∧
      ¬ (∃ g : ℤ → ℂ, P = BlockWitt.lineOp (R := ℂ) (q := q) k k' g) := by
  refine ⟨0, 1, 0, BlockWitt.homOp (R := ℂ) (q := 0) 1 0 twoLineResonantProfile, by norm_num, ?_,
    BlockWitt.isHomogeneousOfDegree_homOp 1 0 twoLineResonantProfile,
    twoLineResonantProfile_isLieRotaBaxterOp, ?_⟩
  · intro h0
    have hval :=
      congrArg (fun φ : BlockWitt ℂ 0 →ₗ[ℂ] BlockWitt ℂ 0 ↦ φ (BlockWitt.L ℂ 0 0 0)) h0
    simp only [BlockWitt.homOp_L, twoLineResonantProfile_apply, true_or, and_self, ↓reduceIte,
      one_smul, LinearMap.zero_apply] at hval
    exact BlockWitt.L_ne_zero 1 0 hval
  · rintro ⟨g, hg⟩
    have hval := DFunLike.congr_fun hg (BlockWitt.L ℂ 0 0 0)
    simp only [BlockWitt.homOp_L, twoLineResonantProfile_apply, true_or, and_self, ↓reduceIte,
      one_smul, BlockWitt.lineOp_L, show (0 : ℤ) ≠ -1 by omega] at hval
    exact BlockWitt.L_ne_zero 1 0 hval

/-- Refutation of single-line support for arbitrary vertical lines: `twoLineResonantProfile` at
`q = 0, k = 1, k' = 0` cannot be represented on any single vertical line `m = a` (`vertLineOp`),
because it acts nontrivially on both `L(0, 0)` and `L(1, 0)`. -/
theorem not_resonant_single_vertical_line :
    ¬ (∃ (a : ℤ) (g : ℤ → ℂ),
      BlockWitt.homOp (R := ℂ) (q := 0) 1 0 twoLineResonantProfile =
        BlockWitt.vertLineOp (R := ℂ) (q := 0) 1 0 a g) := by
  rintro ⟨a, g, hg⟩
  have h0 := DFunLike.congr_fun hg (BlockWitt.L ℂ 0 0 0)
  have h1 := DFunLike.congr_fun hg (BlockWitt.L ℂ 0 1 0)
  simp only [BlockWitt.homOp_L, twoLineResonantProfile_apply, true_or, or_true, and_self,
    ↓reduceIte, one_smul, BlockWitt.vertLineOp_L] at h0 h1
  by_cases ha0 : (0 : ℤ) = a
  · subst ha0
    simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceIte] at h1
    exact BlockWitt.L_ne_zero (1 + 1) (0 + 0) h1
  · simp only [ha0, ↓reduceIte] at h0
    exact BlockWitt.L_ne_zero (0 + 1) (0 + 0) h0

/-- Extreme failure of vertical-line localization at resonance: at `q = 0, k = 1, k' = 0`, the
constant horizontal-line profile `horizLineProfile 0 (fun _ ↦ 1)` yields a genuine weight-zero
Lie Rota--Baxter operator and satisfies `BlockWitt.IsPaperRBEq 0 1 0`, yet is nonzero on every
vertical line `m : ℤ`. -/
theorem exists_resonant_all_vertical_lines_rb :
    ∃ (q : ℂ) (k k' : ℤ) (f : ℤ × ℤ → ℂ),
      q = (k' : ℂ) ∧ k ≠ 0 ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) (BlockWitt.homOp (R := ℂ) (q := q) k k' f) ∧
      BlockWitt.IsPaperRBEq q k k' f ∧ (∀ m : ℤ, ∃ i : ℤ, f (m, i) ≠ 0) := by
  refine ⟨0, 1, 0, horizLineProfile 0 (fun _ ↦ (1 : ℂ)), by norm_num, by omega, ?_,
    horizLineProfile_zero_isPaperRBEq 1 _, fun m ↦ ⟨0, by simp [horizLineProfile_apply]⟩⟩
  rw [← horizLineOp_def]
  have h := horizLineOp_resonant_isLieRotaBaxterOp (R := ℂ) 1 0 (fun _ ↦ (1 : ℂ))
  rw [show (-2 * (0 : ℤ)) = 0 by omega, Int.cast_zero] at h
  exact h

end ResonantSupportRefutations

end

end Papers.arxiv_2512_12093
