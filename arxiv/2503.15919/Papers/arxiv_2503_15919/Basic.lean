module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiheap.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cube Roots of Unity, Ternary $\omega$-Associators, and Ternary $\omega$-Commutators

Foundational definitions and algebraic identities from Sections 1–2 of Viktor Abramov,
*Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity*
(`arXiv:2503.15919`):

1. **Primitive cube roots of unity in $\mathbb{C}$**: identities $1 + \omega + \bar\omega = 0$,
   $\omega^2 = \bar\omega$, $\omega^3 = \bar\omega^3 = 1$, $\omega \bar\omega = 1$, and an
   explicit canonical witness $\omega_0 = (-1 + i\sqrt{3})/2$.
2. **Complex ternary algebras and ternary associativity**: $\mathbb{C}$-trilinear brackets on
   `Ternar 𝒜`, associativity of the first kind (`IsAssocFirstKind`), and associativity of the
   second kind (`Semiheap 𝒜`).
3. **Ternary $\omega$-associators (Section 1)**: linear combinations of the three bracketings with
   coefficients $1, \omega, \bar\omega$, vanishing under first- or second-kind associativity, and
   the reflection identity under $\omega \leftrightarrow \bar\omega$.
4. **Ternary $\omega$-commutator (Section 2)**: $[a, b, c]$ and its reflected counterpart
   $[a, b, c]_{\omega \leftrightarrow \bar\omega}$, reversal symmetry $[c, b, a] =
   [a, b, c]_{\omega \leftrightarrow \bar\omega}$, cyclic $\omega$-symmetry $[a, b, c] =
   \omega [b, c, a]$, diagonal vanishing $[a, a, a] = 0$, the two-equal-arguments identity
   $[a, b, a] = 2(a\cdot b\cdot a) - b\cdot a\cdot a - a\cdot a\cdot b$, and vanishing
   $[e, a, e] = 0$ at any biunit $e$.

## Main declarations

- `IsPrimitiveCubeRoot`, `omegaCubeRoot`, `isPrimitiveCubeRoot_omegaCubeRoot`: primitive cube
  roots of unity in $\mathbb{C}$ and an explicit witness.
- `TernaryAlgebra`, `IsAssocFirstKind`: $\mathbb{C}$-trilinear ternary algebras and first-kind
  associativity.
- `ternaryAssocFirst`, `ternaryAssocSecond`: canonical ternary $\omega$-associators of the first
  and second kinds, vanishing under associativity, and reflection sums.
- `altTernaryComm`, `ternaryComm`, `ternaryCommRefl`, `IsAlgebraBiunit`: alternating ternary
  commutator, ternary $\omega$-commutator, reflected ternary $\omega$-commutator, symmetries,
  two-equal-argument identity, and biunit vanishing.

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 1 (`abramov.tex`, lines 86–160, Eqs. (1), (5)–(6), Definition 1):
  `IsPrimitiveCubeRoot`, `TernaryAlgebra`, `IsAssocFirstKind`, `ternaryAssocFirst`,
  `ternaryAssocSecond`, `ternaryAssocFirst_eq_zero`, `ternaryAssocSecond_eq_zero`,
  `ternaryAssocFirst_add_reflected`, `ternaryAssocSecond_add_reflected`.
- Section 2 (`abramov.tex`, lines 173–227, Eqs. (7)–(17), Definition 2):
  `altTernaryComm`, `altTernaryComm_eq_pairwise`, `ternaryComm`, `ternaryCommRefl`,
  `ternaryComm_rev`, `ternaryComm_cyclic`, `ternaryComm_cyclic_twice`, `ternaryComm_self`,
  `ternaryComm_left_right_eq`, `IsAlgebraBiunit`, `ternaryComm_biunit`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar

/-! ### 1. Primitive Cube Roots of Unity in $\mathbb{C}$ -/

/-- A complex number `ω : ℂ` is a primitive cube root of unity when `IsPrimitiveRoot ω 3`. -/
def IsPrimitiveCubeRoot (ω : ℂ) : Prop := IsPrimitiveRoot ω 3

/-- Characterization of `IsPrimitiveCubeRoot` in terms of `IsPrimitiveRoot`. -/
@[simp] theorem isPrimitiveCubeRoot_iff (ω : ℂ) :
    IsPrimitiveCubeRoot ω ↔ IsPrimitiveRoot ω 3 := Iff.rfl

namespace IsPrimitiveCubeRoot

/-- Fundamental cube identity `ω ^ 3 = 1`. -/
theorem cube {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω ^ 3 = 1 :=
  IsPrimitiveRoot.pow_eq_one hω

/-- `ω ≠ 0`. -/
theorem ne_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω ≠ 0 :=
  IsPrimitiveRoot.ne_zero hω (by decide)

/-- `ω ≠ 1`. -/
theorem ne_one {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω ≠ 1 :=
  IsPrimitiveRoot.ne_one hω (by decide)

/-- `ω ^ 2 ≠ 1`. -/
theorem sq_ne_one {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω ^ 2 ≠ 1 := fun h ↦ by
  have hdvd : 3 ∣ 2 := IsPrimitiveRoot.dvd_of_pow_eq_one hω 2 h
  omega

/-- Cyclotomic relation `1 + ω + ω ^ 2 = 0`. -/
theorem one_add_add_sq {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : 1 + ω + ω ^ 2 = 0 := by
  have hmul : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hω.cube]
      _ = 0 := sub_self 1
  exact mul_left_cancel₀ (sub_ne_zero.mpr hω.ne_one) (hmul.trans (mul_zero (ω - 1)).symm)

/-- `ω ^ 2 = star ω` (complex conjugate of a primitive cube root of unity). -/
theorem sq_eq_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω ^ 2 = star ω := by
  have hnorm : Complex.normSq ω = 1 := by
    have h1 : Complex.normSq (ω ^ 3) = 1 := by rw [hω.cube, Complex.normSq_one]
    rw [map_pow] at h1
    have hnonneg : 0 ≤ Complex.normSq ω := Complex.normSq_nonneg ω
    nlinarith [sq_nonneg (Complex.normSq ω - 1)]
  have hmul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj]
    exact hnorm
  have hcube : ω * ω ^ 2 = 1 := by linear_combination hω.cube
  exact mul_left_cancel₀ hω.ne_zero (hmul.trans hcube.symm).symm

/-- `1 + ω + star ω = 0`. -/
theorem one_add_add_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : 1 + ω + star ω = 0 := by
  rw [← hω.sq_eq_star]
  exact hω.one_add_add_sq

/-- `star ω ^ 2 = ω`. -/
theorem star_sq {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω ^ 2 = ω := by
  rw [← hω.sq_eq_star]
  linear_combination ω * hω.cube

/-- `star ω ^ 3 = 1`. -/
theorem star_cube {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω ^ 3 = 1 := by
  rw [← hω.sq_eq_star]
  linear_combination (ω ^ 3 + 1) * hω.cube

/-- `ω * star ω = 1`. -/
theorem mul_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω * star ω = 1 := by
  rw [← hω.sq_eq_star]
  linear_combination hω.cube

/-- `star ω * ω = 1`. -/
theorem star_mul {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω * ω = 1 := by
  rw [mul_comm, hω.mul_star]

/-- `1 + ω = -star ω`. -/
theorem one_add {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : 1 + ω = -star ω := by
  linear_combination hω.one_add_add_star

/-- `1 + star ω = -ω`. -/
theorem one_add_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : 1 + star ω = -ω := by
  linear_combination hω.one_add_add_star

/-- `ω + star ω = -1`. -/
theorem add_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : ω + star ω = -1 := by
  linear_combination hω.one_add_add_star

/-- `star ω ≠ 0`. -/
theorem star_ne_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω ≠ 0 := by simp [hω.ne_zero]

/-- `star ω ≠ 1`. -/
theorem star_ne_one {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω ≠ 1 := by
  rw [← hω.sq_eq_star]
  exact hω.sq_ne_one

/-- `star ω ≠ ω`. -/
theorem star_ne {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) : star ω ≠ ω := by
  intro h
  have h1 := hω.one_add_add_star
  rw [h] at h1
  have h2 : ω = -(1 / 2 : ℂ) := by linear_combination h1 / 2
  have h3 := hω.cube
  rw [h2] at h3
  norm_num at h3

/-- `star ω` is also a primitive cube root of unity. -/
theorem star_isPrimitiveCubeRoot {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    IsPrimitiveCubeRoot (star ω) := by
  rw [isPrimitiveCubeRoot_iff, IsPrimitiveRoot.iff_def]
  refine ⟨hω.star_cube, fun l hl ↦ ?_⟩
  rw [← hω.sq_eq_star, ← pow_mul] at hl
  have hdvd : 3 ∣ 2 * l := IsPrimitiveRoot.dvd_of_pow_eq_one hω (2 * l) hl
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) hdvd

end IsPrimitiveCubeRoot

/-- Canonical primitive cube root of unity `ω₀ = (-1 + i√3) / 2` in `ℂ`. -/
noncomputable def omegaCubeRoot : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

/-- `omegaCubeRoot` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveCubeRoot_omegaCubeRoot : IsPrimitiveCubeRoot omegaCubeRoot := by
  have hcube : omegaCubeRoot ^ 3 = 1 := by
    unfold omegaCubeRoot
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 3
        = (-1 + 3 * Complex.I * Real.sqrt 3 - 3 * (Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) +
            Complex.I ^ 3 * (Real.sqrt 3 : ℂ) ^ 3) / 8 := by ring
      _ = 1 := by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
          have h3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by
            linear_combination (Real.sqrt 3 : ℂ) * hsq
          rw [hsq, hI2, hI3, h3]
          ring
  rw [isPrimitiveCubeRoot_iff, IsPrimitiveRoot.iff_def]
  refine ⟨hcube, fun l hl ↦ ?_⟩
  have hmod : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have hpow : omegaCubeRoot ^ l = omegaCubeRoot := by
      have hdiv : l = 3 * (l / 3) + 1 := by omega
      rw [hdiv, pow_add, pow_mul, hcube, one_pow, one_mul, pow_one]
    rw [hpow] at hl
    unfold omegaCubeRoot at hl
    have hre := congrArg Complex.re hl
    simp at hre
    linarith
  · exfalso
    have hpow : omegaCubeRoot ^ l = omegaCubeRoot ^ 2 := by
      have hdiv : l = 3 * (l / 3) + 2 := by omega
      rw [hdiv, pow_add, pow_mul, hcube, one_pow, one_mul]
    rw [hpow] at hl
    have hcube' : omegaCubeRoot * omegaCubeRoot ^ 2 = 1 := by linear_combination hcube
    rw [hl, mul_one] at hcube'
    unfold omegaCubeRoot at hcube'
    have hre := congrArg Complex.re hcube'
    simp at hre
    linarith

/-! ### 2. Complex Ternary Algebras and Ternary Associativity -/

/-- A complex ternary algebra is a `ℂ`-vector space equipped with a `ℂ`-trilinear ternary
multiplication `⁅a, b, c⁆` (`Ternar.br`). -/
class TernaryAlgebra (𝒜 : Type*) [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] : Prop where
  /-- Additivity in the first argument. -/
  protected add_br : ∀ a₁ a₂ b c : 𝒜, ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆
  /-- Additivity in the second argument. -/
  protected br_add_mid : ∀ a b₁ b₂ c : 𝒜, ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆
  /-- Additivity in the third argument. -/
  protected br_add : ∀ a b c₁ c₂ : 𝒜, ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆
  /-- `ℂ`-linearity in the first argument. -/
  protected smul_br : ∀ (z : ℂ) (a b c : 𝒜), ⁅z • a, b, c⁆ = z • ⁅a, b, c⁆
  /-- `ℂ`-linearity in the second argument. -/
  protected br_smul_mid : ∀ (z : ℂ) (a b c : 𝒜), ⁅a, z • b, c⁆ = z • ⁅a, b, c⁆
  /-- `ℂ`-linearity in the third argument. -/
  protected br_smul : ∀ (z : ℂ) (a b c : 𝒜), ⁅a, b, z • c⁆ = z • ⁅a, b, c⁆

section TernaryAlgebraCalculus

variable {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] [TernaryAlgebra 𝒜]

@[simp, grind =] theorem add_br (a₁ a₂ b c : 𝒜) : ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆ :=
  TernaryAlgebra.add_br a₁ a₂ b c
@[simp, grind =] theorem br_add_mid (a b₁ b₂ c : 𝒜) : ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆ :=
  TernaryAlgebra.br_add_mid a b₁ b₂ c
@[simp, grind =] theorem br_add (a b c₁ c₂ : 𝒜) : ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆ :=
  TernaryAlgebra.br_add a b c₁ c₂
@[simp, grind =] theorem smul_br (z : ℂ) (a b c : 𝒜) : ⁅z • a, b, c⁆ = z • ⁅a, b, c⁆ :=
  TernaryAlgebra.smul_br z a b c
@[simp, grind =] theorem br_smul_mid (z : ℂ) (a b c : 𝒜) : ⁅a, z • b, c⁆ = z • ⁅a, b, c⁆ :=
  TernaryAlgebra.br_smul_mid z a b c
@[simp, grind =] theorem br_smul (z : ℂ) (a b c : 𝒜) : ⁅a, b, z • c⁆ = z • ⁅a, b, c⁆ :=
  TernaryAlgebra.br_smul z a b c

@[simp, grind =] theorem zero_br (b c : 𝒜) : ⁅(0 : 𝒜), b, c⁆ = 0 := by
  simpa using smul_br (0 : ℂ) (0 : 𝒜) b c

@[simp, grind =] theorem br_zero_mid (a c : 𝒜) : ⁅a, (0 : 𝒜), c⁆ = 0 := by
  simpa using br_smul_mid (0 : ℂ) a (0 : 𝒜) c

@[simp, grind =] theorem br_zero (a b : 𝒜) : ⁅a, b, (0 : 𝒜)⁆ = 0 := by
  simpa using br_smul (0 : ℂ) a b (0 : 𝒜)

@[simp, grind =] theorem neg_br (a b c : 𝒜) : ⁅-a, b, c⁆ = -⁅a, b, c⁆ := by
  simpa using smul_br (-1 : ℂ) a b c

@[simp, grind =] theorem br_neg_mid (a b c : 𝒜) : ⁅a, -b, c⁆ = -⁅a, b, c⁆ := by
  simpa using br_smul_mid (-1 : ℂ) a b c

@[simp, grind =] theorem br_neg (a b c : 𝒜) : ⁅a, b, -c⁆ = -⁅a, b, c⁆ := by
  simpa using br_smul (-1 : ℂ) a b c

@[simp, grind =] theorem sub_br (a₁ a₂ b c : 𝒜) : ⁅a₁ - a₂, b, c⁆ = ⁅a₁, b, c⁆ - ⁅a₂, b, c⁆ := by
  rw [sub_eq_add_neg, add_br, neg_br, ← sub_eq_add_neg]

@[simp, grind =] theorem br_sub_mid (a b₁ b₂ c : 𝒜) :
    ⁅a, b₁ - b₂, c⁆ = ⁅a, b₁, c⁆ - ⁅a, b₂, c⁆ := by
  rw [sub_eq_add_neg, br_add_mid, br_neg_mid, ← sub_eq_add_neg]

@[simp, grind =] theorem br_sub (a b c₁ c₂ : 𝒜) : ⁅a, b, c₁ - c₂⁆ = ⁅a, b, c₁⁆ - ⁅a, b, c₂⁆ := by
  rw [sub_eq_add_neg, br_add, br_neg, ← sub_eq_add_neg]

/-- Finite sums distribute through the first slot of `⁅·, b, c⁆`. -/
theorem sum_br {ι : Type*} (s : Finset ι) (f : ι → 𝒜) (b c : 𝒜) :
    ⁅∑ i ∈ s, f i, b, c⁆ = ∑ i ∈ s, ⁅f i, b, c⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Finite sums distribute through the middle slot of `⁅a, ·, c⁆`. -/
theorem br_sum_mid {ι : Type*} (s : Finset ι) (f : ι → 𝒜) (a c : 𝒜) :
    ⁅a, ∑ i ∈ s, f i, c⁆ = ∑ i ∈ s, ⁅a, f i, c⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Finite sums distribute through the third slot of `⁅a, b, ·⁆`. -/
theorem br_sum {ι : Type*} (s : Finset ι) (f : ι → 𝒜) (a b : 𝒜) :
    ⁅a, b, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, b, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end TernaryAlgebraCalculus

/-- Associativity of the first kind (Eq. (5) of Abramov):
`⁅⁅a, b, c⁆, g, h⁆ = ⁅a, ⁅b, c, g⁆, h⁆ = ⁅a, b, ⁅c, g, h⁆⁆`. -/
class IsAssocFirstKind (𝒜 : Type*) [Ternar 𝒜] : Prop where
  /-- Left-to-middle associativity of the first kind. -/
  protected assoc_left_mid : ∀ a b c g h : 𝒜, ⁅⁅a, b, c⁆, g, h⁆ = ⁅a, ⁅b, c, g⁆, h⁆
  /-- Left-to-right associativity of the first kind. -/
  protected assoc_left_right : ∀ a b c g h : 𝒜, ⁅⁅a, b, c⁆, g, h⁆ = ⁅a, b, ⁅c, g, h⁆⁆

/-- Middle-to-right associativity of the first kind. -/
theorem IsAssocFirstKind.assoc_mid_right {𝒜 : Type*} [Ternar 𝒜] [IsAssocFirstKind 𝒜]
    (a b c g h : 𝒜) : ⁅a, ⁅b, c, g⁆, h⁆ = ⁅a, b, ⁅c, g, h⁆⁆ :=
  (IsAssocFirstKind.assoc_left_mid a b c g h).symm.trans
    (IsAssocFirstKind.assoc_left_right a b c g h)

/-! ### 3. Ternary $\omega$-Associators of the First and Second Kinds (Section 1) -/

section TernaryAssociator

variable {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]

/-- Canonical ternary `ω`-associator of the first kind:
`⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅b, c, g⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆`. -/
def ternaryAssocFirst (ω : ℂ) (a b c g h : 𝒜) : 𝒜 :=
  ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅b, c, g⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆

/-- Canonical ternary `ω`-associator of the second kind:
`⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅g, c, b⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆`. -/
def ternaryAssocSecond (ω : ℂ) (a b c g h : 𝒜) : 𝒜 :=
  ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅g, c, b⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆

/-- Definitional expansion of `ternaryAssocFirst`. -/
theorem ternaryAssocFirst_def (ω : ℂ) (a b c g h : 𝒜) :
    ternaryAssocFirst ω a b c g h =
      ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅b, c, g⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆ := rfl

/-- Definitional expansion of `ternaryAssocSecond`. -/
theorem ternaryAssocSecond_def (ω : ℂ) (a b c g h : 𝒜) :
    ternaryAssocSecond ω a b c g h =
      ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅g, c, b⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆ := rfl

/-- Any ternary `ω`-associator of the first kind vanishes identically when `IsAssocFirstKind 𝒜`
holds and `ω` is a primitive cube root of unity. -/
theorem ternaryAssocFirst_eq_zero [IsAssocFirstKind 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (a b c g h : 𝒜) : ternaryAssocFirst ω a b c g h = 0 := by
  unfold ternaryAssocFirst
  rw [← IsAssocFirstKind.assoc_left_mid a b c g h, ← IsAssocFirstKind.assoc_left_right a b c g h]
  calc ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅⁅a, b, c⁆, g, h⁆ + ω • ⁅⁅a, b, c⁆, g, h⁆
      = (1 + star ω + ω) • ⁅⁅a, b, c⁆, g, h⁆ := by module
    _ = (1 + ω + star ω) • ⁅⁅a, b, c⁆, g, h⁆ := by ring_nf
    _ = (0 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ := by rw [hω.one_add_add_star]
    _ = 0 := zero_smul ℂ _

end TernaryAssociator

/-- Any ternary `ω`-associator of the second kind vanishes identically when `Semiheap 𝒜` holds
and `ω` is a primitive cube root of unity. -/
theorem ternaryAssocSecond_eq_zero {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Semiheap 𝒜]
    {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c g h : 𝒜) :
    ternaryAssocSecond ω a b c g h = 0 := by
  unfold ternaryAssocSecond
  rw [← Semiheap.br_assoc_left a b c g h, ← Semiheap.br_assoc_right a b c g h]
  calc ⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅⁅a, b, c⁆, g, h⁆ + ω • ⁅⁅a, b, c⁆, g, h⁆
      = (1 + star ω + ω) • ⁅⁅a, b, c⁆, g, h⁆ := by module
    _ = (1 + ω + star ω) • ⁅⁅a, b, c⁆, g, h⁆ := by ring_nf
    _ = (0 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ := by rw [hω.one_add_add_star]
    _ = 0 := zero_smul ℂ _

section TernaryAssociator

variable {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]

/-- Adding a ternary `ω`-associator of the first kind and its reflected counterpart (`ω ↔ star ω`)
measures the integer-coefficient partial associativity defects (Section 1, p. 4). -/
theorem ternaryAssocFirst_add_reflected {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c g h : 𝒜) :
    ternaryAssocFirst ω a b c g h + ternaryAssocFirst (star ω) a b c g h =
      (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, ⁅b, c, g⁆, h⁆) +
        (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, b, ⁅c, g, h⁆⁆) := by
  unfold ternaryAssocFirst
  rw [star_star]
  have hsum : ω + star ω = -1 := hω.add_star
  calc (⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅b, c, g⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆) +
        (⁅⁅a, b, c⁆, g, h⁆ + ω • ⁅a, ⁅b, c, g⁆, h⁆ + star ω • ⁅a, b, ⁅c, g, h⁆⁆)
      = (2 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ + (ω + star ω) • ⁅a, ⁅b, c, g⁆, h⁆ +
          (ω + star ω) • ⁅a, b, ⁅c, g, h⁆⁆ := by module
    _ = (2 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ + (-1 : ℂ) • ⁅a, ⁅b, c, g⁆, h⁆ +
          (-1 : ℂ) • ⁅a, b, ⁅c, g, h⁆⁆ := by rw [hsum]
    _ = (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, ⁅b, c, g⁆, h⁆) +
          (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, b, ⁅c, g, h⁆⁆) := by module

/-- Adding a ternary `ω`-associator of the second kind and its reflected counterpart (`ω ↔ star ω`)
yields the second-kind integer-coefficient partial associativity defect. -/
theorem ternaryAssocSecond_add_reflected {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c g h : 𝒜) :
    ternaryAssocSecond ω a b c g h + ternaryAssocSecond (star ω) a b c g h =
      (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, ⁅g, c, b⁆, h⁆) +
        (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, b, ⁅c, g, h⁆⁆) := by
  unfold ternaryAssocSecond
  rw [star_star]
  have hsum : ω + star ω = -1 := hω.add_star
  calc (⁅⁅a, b, c⁆, g, h⁆ + star ω • ⁅a, ⁅g, c, b⁆, h⁆ + ω • ⁅a, b, ⁅c, g, h⁆⁆) +
        (⁅⁅a, b, c⁆, g, h⁆ + ω • ⁅a, ⁅g, c, b⁆, h⁆ + star ω • ⁅a, b, ⁅c, g, h⁆⁆)
      = (2 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ + (ω + star ω) • ⁅a, ⁅g, c, b⁆, h⁆ +
          (ω + star ω) • ⁅a, b, ⁅c, g, h⁆⁆ := by module
    _ = (2 : ℂ) • ⁅⁅a, b, c⁆, g, h⁆ + (-1 : ℂ) • ⁅a, ⁅g, c, b⁆, h⁆ +
          (-1 : ℂ) • ⁅a, b, ⁅c, g, h⁆⁆ := by rw [hsum]
    _ = (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, ⁅g, c, b⁆, h⁆) +
          (⁅⁅a, b, c⁆, g, h⁆ - ⁅a, b, ⁅c, g, h⁆⁆) := by module

end TernaryAssociator

/-! ### 4. Ternary $\omega$-Commutator and Its Symmetries (Section 2) -/

section TernaryCommutator

variable {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]

/-- Alternating ternary commutator (Eq. (7) of Abramov):
`a·b·c + b·c·a + c·a·b - c·b·a - b·a·c - a·c·b`. -/
def altTernaryComm (a b c : 𝒜) : 𝒜 :=
  ⁅a, b, c⁆ + ⁅b, c, a⁆ + ⁅c, a, b⁆ - ⁅c, b, a⁆ - ⁅b, a, c⁆ - ⁅a, c, b⁆

omit [Module ℂ 𝒜] in
/-- Pairwise-commutator decomposition of the alternating ternary commutator (Eq. (8) of Abramov).
-/
theorem altTernaryComm_eq_pairwise (a b c : 𝒜) :
    altTernaryComm a b c =
      (⁅a, b, c⁆ - ⁅b, a, c⁆) + (⁅b, c, a⁆ - ⁅a, c, b⁆) + (⁅c, a, b⁆ - ⁅c, b, a⁆) := by
  unfold altTernaryComm
  module

/-- Ternary `ω`-commutator (Definition 2, Eq. (10) of Abramov):
`[a, b, c] = a·b·c + ω b·c·a + star ω c·a·b + c·b·a + star ω b·a·c + ω a·c·b`. -/
def ternaryComm (ω : ℂ) (a b c : 𝒜) : 𝒜 :=
  ⁅a, b, c⁆ + ω • ⁅b, c, a⁆ + star ω • ⁅c, a, b⁆ +
    ⁅c, b, a⁆ + star ω • ⁅b, a, c⁆ + ω • ⁅a, c, b⁆

/-- Definitional expansion of `ternaryComm`. -/
theorem ternaryComm_def (ω : ℂ) (a b c : 𝒜) :
    ternaryComm ω a b c =
      ⁅a, b, c⁆ + ω • ⁅b, c, a⁆ + star ω • ⁅c, a, b⁆ +
        ⁅c, b, a⁆ + star ω • ⁅b, a, c⁆ + ω • ⁅a, c, b⁆ := rfl

/-- Reflected ternary `ω`-commutator (Eq. (11) of Abramov), obtained by replacing `ω` with `star ω`.
-/
def ternaryCommRefl (ω : ℂ) (a b c : 𝒜) : 𝒜 :=
  ternaryComm (star ω) a b c

/-- Definitional expansion of `ternaryCommRefl`. -/
theorem ternaryCommRefl_eq (ω : ℂ) (a b c : 𝒜) :
    ternaryCommRefl ω a b c =
      ⁅a, b, c⁆ + star ω • ⁅b, c, a⁆ + ω • ⁅c, a, b⁆ +
        ⁅c, b, a⁆ + ω • ⁅b, a, c⁆ + star ω • ⁅a, c, b⁆ := by
  unfold ternaryCommRefl ternaryComm
  rw [star_star]

/-- Reversal symmetry (Eq. (12) of Abramov): `[c, b, a] = [a, b, c]_{ω ↔ star ω}`. -/
theorem ternaryComm_rev (ω : ℂ) (a b c : 𝒜) :
    ternaryComm ω c b a = ternaryCommRefl ω a b c := by
  unfold ternaryComm
  rw [ternaryCommRefl_eq]
  module

/-- Cyclic `ω`-symmetry of the ternary `ω`-commutator (Eq. (13) of Abramov):
`[a, b, c] = ω • [b, c, a]`. -/
theorem ternaryComm_cyclic {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c : 𝒜) :
    ternaryComm ω a b c = ω • ternaryComm ω b c a := by
  unfold ternaryComm
  have h1 : ω * ω = star ω := by rw [← sq, hω.sq_eq_star]
  have h2 : ω * star ω = 1 := hω.mul_star
  calc ⁅a, b, c⁆ + ω • ⁅b, c, a⁆ + star ω • ⁅c, a, b⁆ +
        ⁅c, b, a⁆ + star ω • ⁅b, a, c⁆ + ω • ⁅a, c, b⁆
      = (ω * star ω) • ⁅a, b, c⁆ + ω • ⁅b, c, a⁆ + (ω * ω) • ⁅c, a, b⁆ +
          (ω * star ω) • ⁅c, b, a⁆ + (ω * ω) • ⁅b, a, c⁆ + ω • ⁅a, c, b⁆ := by
          rw [h1, h2]
          module
    _ = ω • (⁅b, c, a⁆ + ω • ⁅c, a, b⁆ + star ω • ⁅a, b, c⁆ +
          ⁅a, c, b⁆ + star ω • ⁅c, b, a⁆ + ω • ⁅b, a, c⁆) := by module

/-- Double cyclic `ω`-symmetry: `[a, b, c] = star ω • [c, a, b]`. -/
theorem ternaryComm_cyclic_twice {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c : 𝒜) :
    ternaryComm ω a b c = star ω • ternaryComm ω c a b := by
  rw [ternaryComm_cyclic hω a b c, ternaryComm_cyclic hω b c a, ← mul_smul, ← sq, hω.sq_eq_star]

/-- Cyclic `star ω`-symmetry of the reflected ternary `ω`-commutator (Eq. (14) of Abramov):
`[a, b, c]_{ω ↔ star ω} = star ω • [b, c, a]_{ω ↔ star ω}`. -/
theorem ternaryCommRefl_cyclic {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b c : 𝒜) :
    ternaryCommRefl ω a b c = star ω • ternaryCommRefl ω b c a :=
  ternaryComm_cyclic hω.star_isPrimitiveCubeRoot a b c

/-- Diagonal vanishing of the ternary `ω`-commutator (Section 2, p. 5): `[a, a, a] = 0`. -/
theorem ternaryComm_self {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : 𝒜) :
    ternaryComm ω a a a = 0 := by
  unfold ternaryComm
  calc ⁅a, a, a⁆ + ω • ⁅a, a, a⁆ + star ω • ⁅a, a, a⁆ +
        ⁅a, a, a⁆ + star ω • ⁅a, a, a⁆ + ω • ⁅a, a, a⁆
      = (2 : ℂ) • ((1 + ω + star ω) • ⁅a, a, a⁆) := by module
    _ = (2 : ℂ) • ((0 : ℂ) • ⁅a, a, a⁆) := by rw [hω.one_add_add_star]
    _ = 0 := by simp

/-- Two-equal-arguments identity (Eqs. (15)–(17) of Abramov):
`[a, b, a] = 2 • ⁅a, b, a⁆ - ⁅b, a, a⁆ - ⁅a, a, b⁆`. -/
theorem ternaryComm_left_right_eq {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a b : 𝒜) :
    ternaryComm ω a b a = (2 : ℂ) • ⁅a, b, a⁆ - ⁅b, a, a⁆ - ⁅a, a, b⁆ := by
  unfold ternaryComm
  have hsum : ω + star ω = -1 := hω.add_star
  calc ⁅a, b, a⁆ + ω • ⁅b, a, a⁆ + star ω • ⁅a, a, b⁆ +
        ⁅a, b, a⁆ + star ω • ⁅b, a, a⁆ + ω • ⁅a, a, b⁆
      = (2 : ℂ) • ⁅a, b, a⁆ + (ω + star ω) • ⁅b, a, a⁆ + (ω + star ω) • ⁅a, a, b⁆ := by module
    _ = (2 : ℂ) • ⁅a, b, a⁆ + (-1 : ℂ) • ⁅b, a, a⁆ + (-1 : ℂ) • ⁅a, a, b⁆ := by rw [hsum]
    _ = (2 : ℂ) • ⁅a, b, a⁆ - ⁅b, a, a⁆ - ⁅a, a, b⁆ := by module

/-- A biunit `e` of a ternary algebra (Section 2, p. 5) is a left and right biunit
(`Semiheap.IsBiunit e`) additionally satisfying `⁅e, a, e⁆ = a` for all `a`. -/
def IsAlgebraBiunit (e : 𝒜) : Prop :=
  Semiheap.IsBiunit e ∧ ∀ a : 𝒜, ⁅e, a, e⁆ = a

/-- At any biunit `e` of a ternary algebra, `[e, a, e] = 0` for every `a` (Section 2). -/
theorem ternaryComm_biunit {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {e : 𝒜}
    (he : IsAlgebraBiunit e) (a : 𝒜) : ternaryComm ω e a e = 0 := by
  rw [ternaryComm_left_right_eq hω, he.2 a, he.1.1 a, he.1.2 a]
  module

section TrilinearComm

variable [TernaryAlgebra 𝒜]

/-- Additivity of `ternaryComm ω` in the first slot. -/
theorem add_ternaryComm (ω : ℂ) (a₁ a₂ b c : 𝒜) :
    ternaryComm ω (a₁ + a₂) b c = ternaryComm ω a₁ b c + ternaryComm ω a₂ b c := by
  unfold ternaryComm
  simp only [add_br, br_add_mid, br_add, smul_add]
  module

/-- Additivity of `ternaryComm ω` in the second slot. -/
theorem ternaryComm_add_mid (ω : ℂ) (a b₁ b₂ c : 𝒜) :
    ternaryComm ω a (b₁ + b₂) c = ternaryComm ω a b₁ c + ternaryComm ω a b₂ c := by
  unfold ternaryComm
  simp only [add_br, br_add_mid, br_add, smul_add]
  module

/-- Additivity of `ternaryComm ω` in the third slot. -/
theorem ternaryComm_add (ω : ℂ) (a b c₁ c₂ : 𝒜) :
    ternaryComm ω a b (c₁ + c₂) = ternaryComm ω a b c₁ + ternaryComm ω a b c₂ := by
  unfold ternaryComm
  simp only [add_br, br_add_mid, br_add, smul_add]
  module

/-- `ℂ`-linearity of `ternaryComm ω` in the first slot. -/
theorem smul_ternaryComm (ω z : ℂ) (a b c : 𝒜) :
    ternaryComm ω (z • a) b c = z • ternaryComm ω a b c := by
  unfold ternaryComm
  simp only [smul_br, br_smul_mid, br_smul, smul_smul]
  module

/-- `ℂ`-linearity of `ternaryComm ω` in the second slot. -/
theorem ternaryComm_smul_mid (ω z : ℂ) (a b c : 𝒜) :
    ternaryComm ω a (z • b) c = z • ternaryComm ω a b c := by
  unfold ternaryComm
  simp only [smul_br, br_smul_mid, br_smul, smul_smul]
  module

/-- `ℂ`-linearity of `ternaryComm ω` in the third slot. -/
theorem ternaryComm_smul (ω z : ℂ) (a b c : 𝒜) :
    ternaryComm ω a b (z • c) = z • ternaryComm ω a b c := by
  unfold ternaryComm
  simp only [smul_br, br_smul_mid, br_smul, smul_smul]
  module

end TrilinearComm

end TernaryCommutator

end Papers.arxiv_2503_15919
