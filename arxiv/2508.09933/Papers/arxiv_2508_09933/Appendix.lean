module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09933.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Appendix: Field Extensions, Cyclotomic Fields, and Wigner D-Matrices

Formalization of Appendix A of *Quantum recurrences and the arithmetic of Floquet dynamics*
(`arXiv:2508.09933v3`), covering:

* Appendix A.1: Tower law for field extensions (`intermediateField_tower_law`,
  `intermediateField_tower_law_finite`, `intermediateField_relfinrank_tower_law`,
  `intermediateField_relfinrank_mul_finrank`).
* Appendix A.2: Base and finite extensions are algebraic (`isAlgebraic_algebraMap_self`,
  `isAlgebraic_of_finiteDimensional`); infinite algebraic extension `allRootsOfUnityField`
  (`allRootsOfUnityField_isAlgebraic`, `allRootsOfUnityField_not_finiteDimensional`); `ℂ / ℝ`
  quadratic example (`isAlgebraic_real_I`, `complex_isRoot_quadratic_real`); simple extensions
  `K⟮α⟯` (`mem_adjoin_simple_iff_exists_aeval`, `exists_bezout_inverse_of_aeval_ne_zero`,
  `finiteDimensional_adjoin_simple_iff_isAlgebraic`, `simple_extension_finrank_eq_natDegree`).
* Appendix A.3: Primitive roots and cyclotomic polynomials (`card_complex_primitiveRoots`,
  `isPrimitiveRoot_pow_iff_coprime`, `prod_cyclotomic_eq_X_pow_sub_one'`,
  `cyclotomic_irreducible_int`, `cyclotomic_irreducible_rat`, `cyclotomic_natDegree`), examples
  `n = 4, p, 9` (`isPrimitiveRoot_I_four`, `cyclotomic_four`, `cyclotomic_prime_eq`,
  `cyclotomic_nine`), and `[ℚ(ζₙ) : ℚ] = φ(n)` (`cyclotomic_field_finrank_eq_totient`).
* Appendix A.4: Wigner small-`d` and `D`-matrices (`wignerEta`, `wignerSmallDEntry`,
  `wignerSmallDMatrix`, `wignerDMatrix`, `wignerDMatrix_zero_angles`), algebraicity at rational
  multiples of `π` (`isAlgebraic_cos_sin_rat_mul_pi`,
  `wignerSmallDMatrix_isAlgebraic_of_rat_mul_pi`, `wignerDMatrix_isAlgebraic_of_rat_mul_pi`), and
  `main.tex:422` discrepancy witnesses (`wignerSmallDErratumEntry`).

## Source correspondence

* `main.tex` lines 340–424 (Appendix A). See `README.md#formalization-notes` for details of
  recorded manuscript discrepancies.
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2508_09933

/-! ### Appendix A.1: Degree of a Field Extension and the Tower Law -/

section TowerLaw

/-- Tower law for an intermediate field `K ≤ M ≤ L`. -/
theorem intermediateField_tower_law {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : IntermediateField K L) :
    Module.finrank K M * Module.finrank M L = Module.finrank K L :=
  Module.finrank_mul_finrank K M L

/-- Tower law in the finite-dimensional case: if `L / K` is finite, then so are `M / K` and
`L / M`, and `[L : K] = [M : K] * [L : M]`. -/
theorem intermediateField_tower_law_finite {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (M : IntermediateField K L) :
    FiniteDimensional K M ∧ FiniteDimensional M L ∧
      Module.finrank K M * Module.finrank M L = Module.finrank K L :=
  ⟨inferInstance, inferInstance, Module.finrank_mul_finrank K M L⟩

/-- Relative-degree tower law for intermediate fields `K ≤ M ≤ L` inside `E / F`. -/
theorem intermediateField_relfinrank_tower_law {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K M L : IntermediateField F E} (hKM : K ≤ M) (hML : M ≤ L) :
    K.relfinrank M * M.relfinrank L = K.relfinrank L :=
  IntermediateField.relfinrank_mul_relfinrank hKM hML

/-- Multiplicativity of `[M : F] = [K : F] * [M : K]` for intermediate fields `K ≤ M` of `E / F`.
-/
theorem intermediateField_relfinrank_mul_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K M : IntermediateField F E} (hKM : K ≤ M) :
    Module.finrank F K * K.relfinrank M = Module.finrank F M :=
  IntermediateField.finrank_bot_mul_relfinrank hKM

end TowerLaw

/-! ### Appendix A.2: Algebraic Extensions, Simple Extensions, and Primitive Elements -/

section AlgebraicExtensions

/-- Every element of the base field `K` is algebraic over `K` (as a root of `X - C a`). -/
theorem isAlgebraic_algebraMap_self {K L : Type*} [Field K] [Field L] [Algebra K L] (a : K) :
    IsAlgebraic K (algebraMap K L a) :=
  ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp⟩

/-- Every finite field extension `L / K` is algebraic. -/
theorem isAlgebraic_of_finiteDimensional (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Algebra.IsAlgebraic K L :=
  Algebra.IsAlgebraic.of_finite K L

/-- The set `S` of all complex roots of unity `z ^ n = 1` with `n ≥ 1`. -/
def allRootsOfUnitySet : Set ℂ :=
  {z : ℂ | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

theorem allRootsOfUnitySet_def :
    allRootsOfUnitySet = {z : ℂ | ∃ n : ℕ, 0 < n ∧ z ^ n = 1} := by
  rfl

@[simp]
theorem mem_allRootsOfUnitySet_iff {z : ℂ} :
    z ∈ allRootsOfUnitySet ↔ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  rfl

/-- The field `ℚ(S) ⊆ ℂ` generated over `ℚ` by all complex roots of unity. -/
def allRootsOfUnityField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ allRootsOfUnitySet

theorem allRootsOfUnityField_def :
    allRootsOfUnityField = IntermediateField.adjoin ℚ allRootsOfUnitySet := by
  rfl

/-- Every element of `allRootsOfUnityField` is algebraic over `ℚ`. -/
theorem allRootsOfUnityField_isAlgebraic : Algebra.IsAlgebraic ℚ allRootsOfUnityField := by
  rw [allRootsOfUnityField_def]
  refine IntermediateField.isAlgebraic_adjoin fun z hz ↦ ?_
  obtain ⟨n, hn, hpow⟩ := mem_allRootsOfUnitySet_iff.mp hz
  refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
  simp [hpow]

/-- For every `k ≥ 1`, `ℚ⟮exp (2 * π * I / 2 ^ k)⟯` embeds into `allRootsOfUnityField` and has
degree `2 ^ (k - 1)` over `ℚ`. -/
theorem pow_two_root_of_unity_finrank_and_le {k : ℕ} (hk : 0 < k) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ))
    ℚ⟮ζ⟯ ≤ allRootsOfUnityField ∧ Module.finrank ℚ ℚ⟮ζ⟯ = 2 ^ (k - 1) := by
  intro ζ
  have hpos : 0 < 2 ^ k := pow_pos zero_lt_two k
  have hprim : IsPrimitiveRoot ζ (2 ^ k) := Complex.isPrimitiveRoot_exp (2 ^ k) hpos.ne'
  have hint : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ 2 ^ k - 1, Polynomial.monic_X_pow_sub_C (1 : ℚ) hpos.ne',
      by simp [hprim.pow_eq_one]⟩
  have hmem : ζ ∈ allRootsOfUnityField := by
    rw [allRootsOfUnityField_def]
    exact IntermediateField.subset_adjoin ℚ allRootsOfUnitySet ⟨2 ^ k, hpos, hprim.pow_eq_one⟩
  refine ⟨IntermediateField.adjoin_simple_le_iff.mpr hmem, ?_⟩
  rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hprim hpos,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_two hk]
  simp

/-- `allRootsOfUnityField` is an infinite extension of `ℚ`. -/
theorem allRootsOfUnityField_not_finiteDimensional :
    ¬ FiniteDimensional ℚ allRootsOfUnityField := by
  intro hfin
  set d := Module.finrank ℚ allRootsOfUnityField
  have hk : 0 < d + 1 := Nat.succ_pos d
  obtain ⟨hle, hdim⟩ := pow_two_root_of_unity_finrank_and_le hk
  have hle_dim : Module.finrank ℚ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (2 ^ (d + 1) : ℕ))⟯ ≤
      d :=
    IntermediateField.finrank_le_of_le_right hle
  rw [hdim, Nat.add_sub_cancel] at hle_dim
  exact Nat.not_lt_of_ge hle_dim Nat.lt_two_pow_self

/-- `Complex.I` is algebraic over `ℝ` via `X ^ 2 + 1`. -/
theorem isAlgebraic_real_I : IsAlgebraic ℝ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
    simp [Polynomial.coeff_one] at hcoeff
  · simp [Complex.I_sq]

/-- Every `z : ℂ` is a root of the degree-`2` real polynomial `(X - z.re) ^ 2 + z.im ^ 2`. -/
theorem complex_isRoot_quadratic_real (z : ℂ) :
    ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) : ℝ[X]).natDegree = 2 ∧
      Polynomial.aeval z
        ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) : ℝ[X]) = 0 := by
  constructor
  · have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : ℝ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have h2 : (Polynomial.C (z.im ^ 2) : ℝ[X]).natDegree <
        ((Polynomial.X - Polynomial.C z.re) ^ 2 : ℝ[X]).natDegree := by
      rw [h1, Polynomial.natDegree_C]
      exact zero_lt_two
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  · simp only [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    apply Complex.ext <;> simp [sq]

/-- Every complex number is algebraic over `ℝ`. -/
theorem isAlgebraic_real_complex (z : ℂ) : IsAlgebraic ℝ z := by
  refine ⟨(Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2), ?_,
    (complex_isRoot_quadratic_real z).2⟩
  intro h0
  have hdeg := (complex_isRoot_quadratic_real z).1
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact absurd hdeg (by decide)

/-- When `α` is algebraic over `K`, `K⟮α⟯` consists precisely of polynomial evaluations `f(α)`. -/
theorem mem_adjoin_simple_iff_exists_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α : L} (hα : IsAlgebraic K α) (x : L) :
    x ∈ K⟮α⟯ ↔ ∃ f : K[X], Polynomial.aeval α f = x := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα,
    Algebra.adjoin_singleton_eq_range_aeval]
  rfl

/-- Bézout inverse in `K[α]`: if `α` is algebraic over `K` and `f(α) ≠ 0`, then `f` and
`minpoly K α` are coprime, yielding `g, h : K[X]` with `f * g + h * minpoly K α = 1` and
`f(α) * g(α) = 1`. -/
theorem exists_bezout_inverse_of_aeval_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α : L} (hα : IsAlgebraic K α) {f : K[X]} (hf : Polynomial.aeval α f ≠ 0) :
    ∃ g h : K[X], f * g + h * minpoly K α = 1 ∧
      Polynomial.aeval α f * Polynomial.aeval α g = 1 := by
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible hα.isIntegral
  have hndvd : ¬ minpoly K α ∣ f := fun h ↦ hf (minpoly.dvd_iff.mp h)
  obtain ⟨g, h, hgh⟩ := (hirr.coprime_iff_not_dvd.mpr hndvd).symm
  refine ⟨g, h, ?_, ?_⟩
  · rw [mul_comm f g]
    exact hgh
  · have heval := congrArg (Polynomial.aeval α) hgh
    simp only [map_add, map_mul, minpoly.aeval, mul_zero, add_zero, map_one] at heval
    rw [mul_comm, heval]

/-- `K⟮α⟯ / K` is finite-dimensional if and only if `α` is algebraic over `K`. -/
theorem finiteDimensional_adjoin_simple_iff_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] {α : L} :
    FiniteDimensional K K⟮α⟯ ↔ IsAlgebraic K α := by
  constructor
  · intro _
    have hgen : IsAlgebraic K (IntermediateField.AdjoinSimple.gen K α) :=
      Algebra.IsAlgebraic.isAlgebraic _
    simpa [IntermediateField.isAlgebraic_iff, IntermediateField.AdjoinSimple.algebraMap_gen]
      using hgen
  · intro hα
    exact IntermediateField.adjoin.finiteDimensional hα.isIntegral

/-- For an algebraic element `α`, `[K(α) : K] = deg(minpoly K α)`. -/
theorem simple_extension_finrank_eq_natDegree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α : L} (hα : IsAlgebraic K α) :
    Module.finrank K K⟮α⟯ = (minpoly K α).natDegree :=
  IntermediateField.adjoin.finrank hα.isIntegral

end AlgebraicExtensions

/-! ### Appendix A.3: Roots of Unity and Cyclotomic Fields -/

section CyclotomicFields

/-- There are exactly `φ(n)` primitive `n`-th roots of unity in `ℂ`. -/
theorem card_complex_primitiveRoots (n : ℕ) : (primitiveRoots n ℂ).card = n.totient :=
  Complex.card_primitiveRoots n

/-- For a primitive `n`-th root of unity `ζ` (`n > 0`), `ζ ^ k` is primitive iff `gcd(k, n) = 1`.
-/
theorem isPrimitiveRoot_pow_iff_coprime {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (k : ℕ) :
    IsPrimitiveRoot (ζ ^ k) n ↔ k.Coprime n :=
  hζ.pow_iff_coprime hn k

/-- Product decomposition `X ^ n - 1 = ∏ d ∈ n.divisors, Φ_d(X)` for `n > 0`. -/
theorem prod_cyclotomic_eq_X_pow_sub_one' (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d R = Polynomial.X ^ n - 1 :=
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R

/-- The `n`-th cyclotomic polynomial is irreducible over `ℤ` for `n > 0`. -/
theorem cyclotomic_irreducible_int {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.cyclotomic n ℤ) :=
  Polynomial.cyclotomic.irreducible hn

/-- The `n`-th cyclotomic polynomial is irreducible over `ℚ` for `n > 0`. -/
theorem cyclotomic_irreducible_rat {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.cyclotomic n ℚ) :=
  Polynomial.cyclotomic.irreducible_rat hn

/-- Over any nontrivial ring `R`, `deg(Φ_n) = φ(n)`. -/
theorem cyclotomic_natDegree (R : Type*) [Ring R] [Nontrivial R] (n : ℕ) :
    (Polynomial.cyclotomic n R).natDegree = n.totient :=
  Polynomial.natDegree_cyclotomic n R

/-- Example 1: `i` is a primitive `4`-th root of unity. -/
theorem isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 :=
  Complex.isPrimitiveRoot_I

/-- Example 1: `Φ_4(X) = X ^ 2 + 1`. -/
theorem cyclotomic_four (R : Type*) [CommRing R] :
    Polynomial.cyclotomic 4 R = Polynomial.X ^ 2 + 1 := by
  symm
  rw [Polynomial.eq_cyclotomic_iff (by decide : 0 < 4)]
  have hdiv : Nat.properDivisors 4 = {1, 2} := by decide
  rw [hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.cyclotomic_one,
    Polynomial.cyclotomic_two]
  ring

/-- Example 2: for a prime `p`, `Φ_p(X) = ∑ i < p, X ^ i`. -/
theorem cyclotomic_prime_eq (R : Type*) [Ring R] {p : ℕ} (hp : p.Prime) :
    Polynomial.cyclotomic p R = ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
  have hfact : Fact p.Prime := ⟨hp⟩
  exact Polynomial.cyclotomic_prime R p

/-- Example 3: `Φ_9(X) = X ^ 6 + X ^ 3 + 1`. -/
theorem cyclotomic_nine (R : Type*) [CommRing R] :
    Polynomial.cyclotomic 9 R = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
  have h9 : (9 : ℕ) = 3 ^ (1 + 1) := by norm_num
  rw [h9, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ← pow_mul]
  ring

/-- Cyclotomic degree formula: for any primitive `n`-th root of unity `ζ ∈ ℂ` with `n > 0`,
`[ℚ(ζ) : ℚ] = φ(n)`. -/
theorem cyclotomic_field_finrank_eq_totient {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ ℚ⟮ζ⟯ = n.totient := by
  have hint : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C (1 : ℚ) hn.ne',
      by simp [hζ.pow_eq_one]⟩
  rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
    Polynomial.natDegree_cyclotomic]

end CyclotomicFields

/-! ### Appendix A.4: Wigner D-Matrix, Algebraicity, and Discrepancy Witness -/

section WignerDMatrix

/-- Normalization factor `η(j, m, m') = (j + m')!(j - m')!(j + m)!(j - m)!` indexed by
`twoJ = 2 * j` and `i', i : Fin (twoJ + 1)` with `m = j - i`, `m' = j - i'`. -/
def wignerEta (twoJ : ℕ) (i' i : Fin (twoJ + 1)) : ℕ :=
  Nat.factorial (twoJ - i'.val) * Nat.factorial i'.val *
    Nat.factorial (twoJ - i.val) * Nat.factorial i.val

theorem wignerEta_def (twoJ : ℕ) (i' i : Fin (twoJ + 1)) :
    wignerEta twoJ i' i =
      Nat.factorial (twoJ - i'.val) * Nat.factorial i'.val *
        Nat.factorial (twoJ - i.val) * Nat.factorial i.val := by
  rfl

/-- Repaired Wigner small-`d` matrix entry `d^j_{m' m}(α)` with `s_max = min(j + m, j - m')`. -/
def wignerSmallDEntry (twoJ : ℕ) (i' i : Fin (twoJ + 1)) (α : ℝ) : ℝ :=
  Real.sqrt (wignerEta twoJ i' i) *
    ∑ s ∈ Finset.Icc (i'.val - i.val) (min (twoJ - i.val) i'.val),
      ((-1 : ℝ) ^ (i.val + s - i'.val) *
        (Real.cos (α / 2)) ^ (twoJ - i.val + i'.val - 2 * s) *
        (Real.sin (α / 2)) ^ (i.val + 2 * s - i'.val)) /
      ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ)

theorem wignerSmallDEntry_def (twoJ : ℕ) (i' i : Fin (twoJ + 1)) (α : ℝ) :
    wignerSmallDEntry twoJ i' i α =
      Real.sqrt (wignerEta twoJ i' i) *
        ∑ s ∈ Finset.Icc (i'.val - i.val) (min (twoJ - i.val) i'.val),
          ((-1 : ℝ) ^ (i.val + s - i'.val) *
            (Real.cos (α / 2)) ^ (twoJ - i.val + i'.val - 2 * s) *
            (Real.sin (α / 2)) ^ (i.val + 2 * s - i'.val)) /
          ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
            Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ) := by
  rfl

/-- Wigner small-`d` matrix `d^j(α)` of size `(2j + 1) × (2j + 1)` in the Dicke basis. -/
def wignerSmallDMatrix (twoJ : ℕ) (α : ℝ) :
    Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  Matrix.of fun i' i ↦ wignerSmallDEntry twoJ i' i α

theorem wignerSmallDMatrix_def (twoJ : ℕ) (α : ℝ) :
    wignerSmallDMatrix twoJ α = Matrix.of fun i' i ↦ wignerSmallDEntry twoJ i' i α := by
  rfl

@[simp]
theorem wignerSmallDMatrix_apply (twoJ : ℕ) (α : ℝ) (i' i : Fin (twoJ + 1)) :
    wignerSmallDMatrix twoJ α i' i = wignerSmallDEntry twoJ i' i α := by
  rfl

/-- Full Wigner `D`-matrix `D^j(θ, α, φ)` with `D^j_{m' m} = exp(-i m' θ) d^j_{m' m}(α)
exp(-i m φ)` where `m = twoJ / 2 - i`. -/
def wignerDMatrix (twoJ : ℕ) (θ α φ : ℝ) :
    Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  Matrix.of fun i' i ↦
    Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i'.val : ℝ)) : ℂ) * (θ : ℂ)) *
      (wignerSmallDMatrix twoJ α i' i : ℂ) *
      Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i.val : ℝ)) : ℂ) * (φ : ℂ))

theorem wignerDMatrix_def (twoJ : ℕ) (θ α φ : ℝ) :
    wignerDMatrix twoJ θ α φ =
      Matrix.of fun i' i ↦
        Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i'.val : ℝ)) : ℂ) * (θ : ℂ)) *
          (wignerSmallDMatrix twoJ α i' i : ℂ) *
          Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i.val : ℝ)) : ℂ) * (φ : ℂ)) := by
  rfl

@[simp]
theorem wignerDMatrix_apply (twoJ : ℕ) (θ α φ : ℝ) (i' i : Fin (twoJ + 1)) :
    wignerDMatrix twoJ θ α φ i' i =
      Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i'.val : ℝ)) : ℂ) * (θ : ℂ)) *
        (wignerSmallDMatrix twoJ α i' i : ℂ) *
        Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (i.val : ℝ)) : ℂ) * (φ : ℂ)) := by
  rfl

/-- For `θ = φ = 0`, the Wigner `D`-matrix reduces to the real Wigner small-`d` matrix. -/
theorem wignerDMatrix_zero_angles (twoJ : ℕ) (α : ℝ) :
    wignerDMatrix twoJ 0 α 0 = (wignerSmallDMatrix twoJ α).map Complex.ofReal := by
  ext i' i
  simp [wignerDMatrix_apply]

/-- For every rational `q : ℚ`, `exp(q π i)` is a root of unity and hence algebraic over `ℚ`. -/
theorem isAlgebraic_exp_rat_mul_pi_mul_I (q : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((q : ℂ) * Real.pi * Complex.I)) := by
  set z : ℂ := Complex.exp ((q : ℂ) * Real.pi * Complex.I)
  have hz_pow : z ^ (2 * q.den) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (↑(2 * q.den) : ℂ) * ((q : ℂ) * Real.pi * Complex.I) =
        (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
      have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      calc (↑(2 * q.den) : ℂ) * ((q : ℂ) * Real.pi * Complex.I)
          = ((q : ℂ) * (q.den : ℂ)) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
        _ = (q.num : ℂ) * (2 * Real.pi * Complex.I) := by rw [hq]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hpos : 0 < 2 * q.den := mul_pos zero_lt_two q.den_pos
  exact ⟨Polynomial.X ^ (2 * q.den) - 1,
    (Polynomial.monic_X_pow_sub_C (1 : ℚ) hpos.ne').ne_zero, by simp [hz_pow]⟩

/-- For any rational `q : ℚ`, both `cos(q π)` and `sin(q π)` are algebraic over `ℚ`. -/
theorem isAlgebraic_cos_sin_rat_mul_pi (q : ℚ) :
    IsAlgebraic ℚ (Real.cos ((q : ℝ) * Real.pi)) ∧
      IsAlgebraic ℚ (Real.sin ((q : ℝ) * Real.pi)) := by
  have hz : IsAlgebraic ℚ (Complex.exp ((q : ℂ) * Real.pi * Complex.I)) :=
    isAlgebraic_exp_rat_mul_pi_mul_I q
  have hzi : IsAlgebraic ℚ (Complex.exp (-((q : ℂ) * Real.pi) * Complex.I)) := by
    have hneg : Complex.exp (-((q : ℂ) * Real.pi) * Complex.I) =
        (Complex.exp ((q : ℂ) * Real.pi * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [hneg]
    exact hz.inv
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h
      simp [Polynomial.coeff_one] at hc
    · simp [Complex.I_sq]
  have h2 : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_natCast 2
  have hcos_c : IsAlgebraic ℚ (Complex.cos ((q : ℂ) * Real.pi)) := by
    have hform : Complex.cos ((q : ℂ) * Real.pi) =
        (Complex.exp ((q : ℂ) * Real.pi * Complex.I) +
          Complex.exp (-((q : ℂ) * Real.pi) * Complex.I)) / 2 := by
      have harg : -((q : ℂ) * Real.pi) * Complex.I = (-((q : ℂ) * Real.pi)) * Complex.I := by
        ring
      rw [Complex.exp_mul_I, harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hform, div_eq_mul_inv]
    exact (hz.add hzi).mul h2.inv
  have hsin_c : IsAlgebraic ℚ (Complex.sin ((q : ℂ) * Real.pi)) := by
    have hform : Complex.sin ((q : ℂ) * Real.pi) =
        (Complex.exp ((q : ℂ) * Real.pi * Complex.I) -
          Complex.exp (-((q : ℂ) * Real.pi) * Complex.I)) / (2 * Complex.I) := by
      have harg : -((q : ℂ) * Real.pi) * Complex.I = (-((q : ℂ) * Real.pi)) * Complex.I := by
        ring
      rw [Complex.exp_mul_I, harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      field_simp [Complex.I_ne_zero]
      ring
    rw [hform, div_eq_mul_inv]
    exact (hz.sub hzi).mul (h2.mul hI).inv
  have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  have hcos_eq : (algebraMap ℝ ℂ) (Real.cos ((q : ℝ) * Real.pi)) =
      Complex.cos ((q : ℂ) * Real.pi) := by
    change ((Real.cos ((q : ℝ) * Real.pi) : ℝ) : ℂ) = Complex.cos ((q : ℂ) * Real.pi)
    rw [Complex.ofReal_cos]
    push_cast
    rfl
  have hsin_eq : (algebraMap ℝ ℂ) (Real.sin ((q : ℝ) * Real.pi)) =
      Complex.sin ((q : ℂ) * Real.pi) := by
    change ((Real.sin ((q : ℝ) * Real.pi) : ℝ) : ℂ) = Complex.sin ((q : ℂ) * Real.pi)
    rw [Complex.ofReal_sin]
    push_cast
    rfl
  exact ⟨(isAlgebraic_algebraMap_iff hinj).mp (hcos_eq ▸ hcos_c),
    (isAlgebraic_algebraMap_iff hinj).mp (hsin_eq ▸ hsin_c)⟩

private theorem isAlgebraic_real_sqrt {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  by_cases h0 : 0 ≤ x
  · exact IsAlgebraic.of_pow zero_lt_two (by rw [Real.sq_sqrt h0]; exact hx)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]
    exact isAlgebraic_zero

/-- Every entry of `wignerSmallDMatrix twoJ (q * π)` is algebraic over `ℚ` (as a real number). -/
theorem wignerSmallDMatrix_isAlgebraic_real_of_rat_mul_pi (twoJ : ℕ) (q : ℚ)
    (i' i : Fin (twoJ + 1)) :
    IsAlgebraic ℚ (wignerSmallDMatrix twoJ ((q : ℝ) * Real.pi) i' i) := by
  have htrig := isAlgebraic_cos_sin_rat_mul_pi (q / 2)
  have hhalf : ((q : ℝ) * Real.pi) / 2 = ((q / 2 : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def, hhalf]
  refine (isAlgebraic_real_sqrt (isAlgebraic_natCast _)).mul ?_
  refine (Subalgebra.algebraicClosure ℚ ℝ).sum_mem fun s _ ↦ ?_
  change IsAlgebraic ℚ _
  have hm1 : IsAlgebraic ℚ (-1 : ℝ) := isAlgebraic_one.neg
  have hnum : IsAlgebraic ℚ ((-1 : ℝ) ^ (i.val + s - i'.val) *
      Real.cos (((q / 2 : ℚ) : ℝ) * Real.pi) ^ (twoJ - i.val + i'.val - 2 * s) *
      Real.sin (((q / 2 : ℚ) : ℝ) * Real.pi) ^ (i.val + 2 * s - i'.val)) :=
    ((hm1.pow _).mul (htrig.1.pow _)).mul (htrig.2.pow _)
  rw [div_eq_mul_inv]
  exact hnum.mul (isAlgebraic_natCast _).inv

/-- Every entry of `wignerSmallDMatrix twoJ (q * π)` viewed in `ℂ` is algebraic over `ℚ`. -/
theorem wignerSmallDMatrix_isAlgebraic_of_rat_mul_pi (twoJ : ℕ) (q : ℚ)
    (i' i : Fin (twoJ + 1)) :
    IsAlgebraic ℚ (wignerSmallDMatrix twoJ ((q : ℝ) * Real.pi) i' i : ℂ) :=
  (wignerSmallDMatrix_isAlgebraic_real_of_rat_mul_pi twoJ q i' i).algebraMap

/-- Every entry of the full Wigner `D`-matrix `D^j(q_θ π, q_α π, q_φ π)` is algebraic over `ℚ`.
-/
theorem wignerDMatrix_isAlgebraic_of_rat_mul_pi (twoJ : ℕ) (qθ qα qφ : ℚ)
    (i' i : Fin (twoJ + 1)) :
    IsAlgebraic ℚ
      (wignerDMatrix twoJ ((qθ : ℝ) * Real.pi) ((qα : ℝ) * Real.pi) ((qφ : ℝ) * Real.pi) i' i) := by
  rw [wignerDMatrix_apply]
  have hphase : ∀ (k : Fin (twoJ + 1)) (r : ℚ),
      IsAlgebraic ℚ
        (Complex.exp (-Complex.I * (((twoJ : ℝ) / 2 - (k.val : ℝ)) : ℂ) *
          (((r : ℚ) : ℝ) * Real.pi : ℝ))) := by
    intro k r
    let q' : ℚ := -(((twoJ : ℚ) / 2 - (k.val : ℚ)) * r)
    have heq : -Complex.I * (((twoJ : ℝ) / 2 - (k.val : ℝ)) : ℂ) *
        ((((r : ℚ) : ℝ) * Real.pi : ℝ) : ℂ) = (q' : ℂ) * Real.pi * Complex.I := by
      simp only [q']
      push_cast
      ring
    rw [heq]
    exact isAlgebraic_exp_rat_mul_pi_mul_I q'
  exact ((hphase i' qθ).mul (wignerSmallDMatrix_isAlgebraic_of_rat_mul_pi twoJ qα i' i)).mul
    (hphase i qφ)

/-- At `α = π / 2`, every `d^j_{m' m}(π / 2)` equals `√η * (1 / √2) ^ (2j) * q` for `q : ℚ`. -/
theorem wignerSmallDMatrix_pi_div_two_factorization (twoJ : ℕ) (i' i : Fin (twoJ + 1)) :
    ∃ q : ℚ, wignerSmallDMatrix twoJ (Real.pi / 2) i' i =
      Real.sqrt (wignerEta twoJ i' i) * (1 / Real.sqrt 2) ^ twoJ * (q : ℝ) := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hcs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let termQ : ℕ → ℚ := fun s ↦
    ((-1 : ℚ) ^ (i.val + s - i'.val)) /
      ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℚ)
  refine ⟨∑ s ∈ Finset.Icc (i'.val - i.val) (min (twoJ - i.val) i'.val), termQ s, ?_⟩
  rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def, harg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hcs, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hle_twoJ : i.val ≤ twoJ := Nat.lt_succ_iff.mp i.isLt
  have hsum_exp : (twoJ - i.val + i'.val - 2 * s) + (i.val + 2 * s - i'.val) = twoJ := by
    omega
  have hpow : (1 / Real.sqrt 2) ^ (twoJ - i.val + i'.val - 2 * s) *
      (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val) = (1 / Real.sqrt 2) ^ twoJ := by
    rw [← pow_add, hsum_exp]
  have htermQ : (termQ s : ℝ) = (-1 : ℝ) ^ (i.val + s - i'.val) /
      ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ) := by
    simp only [termQ]
    push_cast
    rfl
  rw [htermQ]
  calc Real.sqrt (wignerEta twoJ i' i) *
        (((-1 : ℝ) ^ (i.val + s - i'.val) *
            (1 / Real.sqrt 2) ^ (twoJ - i.val + i'.val - 2 * s) *
            (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val)) /
          ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
            Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ))
      = Real.sqrt (wignerEta twoJ i' i) *
          (((1 / Real.sqrt 2) ^ (twoJ - i.val + i'.val - 2 * s) *
              (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val)) *
            ((-1 : ℝ) ^ (i.val + s - i'.val) /
              ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
                Nat.factorial (i.val + s - i'.val) *
                Nat.factorial (i'.val - s) : ℕ) : ℝ))) := by
        ring
    _ = Real.sqrt (wignerEta twoJ i' i) * (1 / Real.sqrt 2) ^ twoJ *
          ((-1 : ℝ) ^ (i.val + s - i'.val) /
            ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
              Nat.factorial (i.val + s - i'.val) *
              Nat.factorial (i'.val - s) : ℕ) : ℝ)) := by
        rw [hpow, ← mul_assoc]

/-- For integer spin `j` (`twoJ = 2 * j`), `d^j_{m' m}(π / 2) = √η * q` for some `q : ℚ`. -/
theorem wignerSmallDMatrix_pi_div_two_even_eq_sqrt_mul_rat (j : ℕ) (i' i : Fin (2 * j + 1)) :
    ∃ q : ℚ, wignerSmallDMatrix (2 * j) (Real.pi / 2) i' i =
      Real.sqrt (wignerEta (2 * j) i' i) * (q : ℝ) := by
  obtain ⟨q, hq⟩ := wignerSmallDMatrix_pi_div_two_factorization (2 * j) i' i
  refine ⟨((1 / 2 : ℚ) ^ j) * q, ?_⟩
  have hpow : (1 / Real.sqrt 2) ^ (2 * j) = (((1 / 2 : ℚ) ^ j : ℚ) : ℝ) := by
    rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  rw [hq, hpow]
  push_cast
  ring

/-! #### Discrepancy Witness for `main.tex:422` -/

/-- Literal `η` formula printed in `main.tex:422`, duplicating `(j + m)!` in place of `(j - m)!`.
-/
def wignerEtaErratum (twoJ : ℕ) (i' i : Fin (twoJ + 1)) : ℕ :=
  Nat.factorial (twoJ - i'.val) * Nat.factorial i'.val *
    Nat.factorial (twoJ - i.val) * Nat.factorial (twoJ - i.val)

theorem wignerEtaErratum_def (twoJ : ℕ) (i' i : Fin (twoJ + 1)) :
    wignerEtaErratum twoJ i' i =
      Nat.factorial (twoJ - i'.val) * Nat.factorial i'.val *
        Nat.factorial (twoJ - i.val) * Nat.factorial (twoJ - i.val) := by
  rfl

/-- Literal Wigner small-`d` formula printed in `main.tex:420–422` using `wignerEtaErratum` and
`s_max = min(j + m, j - m)`. -/
def wignerSmallDErratumEntry (twoJ : ℕ) (i' i : Fin (twoJ + 1)) (α : ℝ) : ℝ :=
  Real.sqrt (wignerEtaErratum twoJ i' i) *
    ∑ s ∈ Finset.Icc (i'.val - i.val) (min (twoJ - i.val) i.val),
      ((-1 : ℝ) ^ (i.val + s - i'.val) *
        (Real.cos (α / 2)) ^ (twoJ - i.val + i'.val - 2 * s) *
        (Real.sin (α / 2)) ^ (i.val + 2 * s - i'.val)) /
      ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ)

theorem wignerSmallDErratumEntry_def (twoJ : ℕ) (i' i : Fin (twoJ + 1)) (α : ℝ) :
    wignerSmallDErratumEntry twoJ i' i α =
      Real.sqrt (wignerEtaErratum twoJ i' i) *
        ∑ s ∈ Finset.Icc (i'.val - i.val) (min (twoJ - i.val) i.val),
          ((-1 : ℝ) ^ (i.val + s - i'.val) *
            (Real.cos (α / 2)) ^ (twoJ - i.val + i'.val - 2 * s) *
            (Real.sin (α / 2)) ^ (i.val + 2 * s - i'.val)) /
          ((Nat.factorial (twoJ - i.val - s) * Nat.factorial s *
            Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ) := by
  rfl

private theorem sqrt_216_eq : Real.sqrt (216 : ℝ) = 6 * Real.sqrt 6 := by
  rw [show (216 : ℝ) = 6 ^ 2 * 6 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6 ^ 2), Real.sqrt_sq (by norm_num)]

private theorem sqrt_36_eq : Real.sqrt (36 : ℝ) = 6 := by
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_two_div_two_cube : (Real.sqrt 2 / 2) ^ 3 = Real.sqrt 2 / 4 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 / 2) ^ 3 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 / 8 := by ring
    _ = 2 * Real.sqrt 2 / 8 := by rw [hsq2]
    _ = Real.sqrt 2 / 4 := by ring

/-- Discrepancy witness 1 (`α = 0`, `j = 3/2`, `m' = m = 3/2`): the printed formula evaluates to
`√6 > 1`, whereas the true small-`d` entry is `1`. -/
theorem wignerSmallDErratumEntry_three_zero_zero_zero :
    wignerSmallDErratumEntry 3 0 0 0 = Real.sqrt 6 ∧
      1 < wignerSmallDErratumEntry 3 0 0 0 ∧
      wignerSmallDMatrix 3 0 0 0 = 1 := by
  have heta_err : wignerEtaErratum 3 0 0 = 216 := by rw [wignerEtaErratum_def]; decide
  have heta : wignerEta 3 0 0 = 36 := by rw [wignerEta_def]; decide
  have hIcc : Finset.Icc ((0 : Fin 4).val - (0 : Fin 4).val)
      (min (3 - (0 : Fin 4).val) (0 : Fin 4).val) = {0} := by decide
  have hval_err : wignerSmallDErratumEntry 3 0 0 0 = Real.sqrt 6 := by
    rw [wignerSmallDErratumEntry_def, heta_err, hIcc, Finset.sum_singleton]
    simp only [Fin.val_zero, zero_div, Real.cos_zero, Real.sin_zero, Nat.sub_zero,
      Nat.add_zero, mul_zero, pow_zero, one_pow, mul_one]
    norm_num [Nat.factorial]; rw [sqrt_216_eq]; ring
  have hgt : 1 < Real.sqrt 6 := by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval_true : wignerSmallDMatrix 3 0 0 0 = 1 := by
    rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def, heta, hIcc, Finset.sum_singleton]
    simp only [Fin.val_zero, zero_div, Real.cos_zero, Real.sin_zero, Nat.sub_zero,
      Nat.add_zero, mul_zero, pow_zero, one_pow, mul_one]
    norm_num [Nat.factorial]; rw [sqrt_36_eq]; ring
  exact ⟨hval_err, hval_err ▸ hgt, hval_true⟩

/-- Discrepancy witness 2 (`α = π / 2`, `j = 3/2`, `m' = m = 3/2`): the printed formula evaluates to
`√3 / 2`, whereas the true small-`d` entry is `1 / (2 * √2)`. -/
theorem wignerSmallDErratumEntry_three_zero_zero_pi_div_two :
    wignerSmallDErratumEntry 3 0 0 (Real.pi / 2) = Real.sqrt 3 / 2 ∧
      wignerSmallDMatrix 3 (Real.pi / 2) 0 0 = 1 / (2 * Real.sqrt 2) ∧
      wignerSmallDErratumEntry 3 0 0 (Real.pi / 2) ≠
        wignerSmallDMatrix 3 (Real.pi / 2) 0 0 := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have heta_err : wignerEtaErratum 3 0 0 = 216 := by rw [wignerEtaErratum_def]; decide
  have heta : wignerEta 3 0 0 = 36 := by rw [wignerEta_def]; decide
  have hIcc : Finset.Icc ((0 : Fin 4).val - (0 : Fin 4).val)
      (min (3 - (0 : Fin 4).val) (0 : Fin 4).val) = {0} := by decide
  have hsqrt6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hval_err : wignerSmallDErratumEntry 3 0 0 (Real.pi / 2) = Real.sqrt 3 / 2 := by
    rw [wignerSmallDErratumEntry_def, heta_err, hIcc, Finset.sum_singleton, harg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero, mul_zero, pow_zero, mul_one]
    norm_num [Nat.factorial]
    rw [sqrt_216_eq, hsqrt6, sqrt_two_div_two_cube]
    calc 6 * (Real.sqrt 3 * Real.sqrt 2) * (Real.sqrt 2 / 4 / 6)
        = Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
      _ = Real.sqrt 3 / 2 := by rw [hsq2]; ring
  have hval_true : wignerSmallDMatrix 3 (Real.pi / 2) 0 0 = 1 / (2 * Real.sqrt 2) := by
    rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def, heta, hIcc, Finset.sum_singleton,
      harg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero, mul_zero, pow_zero, mul_one]
    norm_num [Nat.factorial]; rw [sqrt_36_eq, sqrt_two_div_two_cube]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hne : Real.sqrt 3 / 2 ≠ 1 / (2 * Real.sqrt 2) := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    ring_nf at hsq
    rw [Real.sq_sqrt (by norm_num), inv_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hval_err, hval_true, by rw [hval_err, hval_true]; exact hne⟩

/-- Discrepancy witness 3 (`α = π / 2`, `j = 3/2`, `m' = -1/2`, `m = 3/2`): the printed summation
bound `s_max = min(j + m, j - m) = 0 < 2 = s_min` yields `0`, whereas the true small-`d` entry is
`√(3/2) / 2 ≠ 0`. -/
theorem wignerSmallDErratumEntry_three_two_zero_pi_div_two :
    wignerSmallDErratumEntry 3 2 0 (Real.pi / 2) = 0 ∧
      wignerSmallDMatrix 3 (Real.pi / 2) 2 0 = Real.sqrt (3 / 2) / 2 ∧
      wignerSmallDErratumEntry 3 2 0 (Real.pi / 2) ≠
        wignerSmallDMatrix 3 (Real.pi / 2) 2 0 := by
  have hval_err : wignerSmallDErratumEntry 3 2 0 (Real.pi / 2) = 0 := by
    rw [wignerSmallDErratumEntry_def]
    have hIcc : Finset.Icc ((2 : Fin 4).val - (0 : Fin 4).val)
        (min (3 - (0 : Fin 4).val) (0 : Fin 4).val) = ∅ := by decide
    rw [hIcc, Finset.sum_empty, mul_zero]
  have hval_true : wignerSmallDMatrix 3 (Real.pi / 2) 2 0 = Real.sqrt (3 / 2) / 2 := by
    rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def]
    have heta : wignerEta 3 2 0 = 12 := by rw [wignerEta_def]; decide
    have hIcc : Finset.Icc ((2 : Fin 4).val - (0 : Fin 4).val)
        (min (3 - (0 : Fin 4).val) (2 : Fin 4).val) = {2} := by decide
    have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    rw [heta, hIcc, Finset.sum_singleton, harg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Fin.val_two, Fin.val_zero]
    have hsq12 : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
    norm_num [Nat.factorial]
    rw [hsq12, show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 3 by ring,
      sqrt_two_div_two_cube]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (0 : ℝ) ≠ Real.sqrt (3 / 2) / 2 :=
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two).ne
  exact ⟨hval_err, hval_true, by rw [hval_err, hval_true]; exact hne⟩

end WignerDMatrix

end Papers.arxiv_2508_09933

end
