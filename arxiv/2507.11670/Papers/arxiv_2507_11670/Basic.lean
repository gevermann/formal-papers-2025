module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.RingDerivation.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing

/-!
# Foundations for Noncommutative NLS and Integrable Discretisations

Core algebraic identities, matrix differentiation on canonical `RingDerivation`s, lattice shift
operators on $\mathbb{Z} \times \mathbb{Z}$, and the general continuous and discrete Lax pair,
Darboux transformation, and Bäcklund transformation frameworks of Section 2 of
`Noncommutative_NLS.tex` (`arXiv:2507.11670v1`).

## Main declarations

- **Center & Commutator API (Section 2.1)**: `mem_center_comm`, `lie_of_mem_center_left`,
  `lie_of_mem_center_right`, `lie_eq_zero_iff` using Mathlib's `LieRing.ofAssociativeRing`
  bracket `⁅x, y⁆ = x * y - y * x` and `Subring.center R`.
- **Woodall Resolvent Identities (Section 4.2)**: `one_add_mul_comm_self`,
  `one_add_mul_eq_zero_iff`, `one_add_mul_ne_zero_iff`, `mul_one_add_mul_inv`,
  `mul_add_one_inv`, `one_sub_one_add_mul_inv_mul`, `one_sub_mul_one_add_mul_inv`.
- **$2 \times 2$ Matrix & Derivation Helpers**: `mat2_ext`, `mat2_mul_apply_00`,
  `mat2_mul_apply_01`, `mat2_mul_apply_10`, `mat2_mul_apply_11`, `mapMatrix`, `mapMatrix_mul`,
  `derivation_map_inv` built on canonical `RingDerivation` from
  `PaperLib.RingTheory.Derivation.RingDerivation.Basic`.
- **Lattice Shifts & Differences (Section 2.1)**: `shiftS`, `shiftT`, `shiftS_shiftT_comm`,
  `diffS`, `diffT`, `diffT_eq_zero_iff_exists`, `diffS_eq_zero_iff_exists`.
- **Continuous & Discrete Lax, Darboux, and Bäcklund Frameworks (Definitions 1–4,
  Sections 2.2–2.3)**:
  - `IsContLaxSolution`, `zeroCurvature`, `IsZeroCurvature`, `IsContDarbouxPair`,
    `isContLaxSolution_mul_of_isContDarbouxPair`, `isContLaxSolution_mul_iff_of_isContDarbouxPair`,
    `zeroCurvature_mul_of_isContDarbouxPair`, `isZeroCurvature_iff_of_isContDarbouxPair`,
    `IsContBaecklund`, `IsContAutoBaecklund`.
  - `IsDiscreteLaxSolution`, `IsDiscreteLaxCompatible`, `IsDiscreteDarboux`,
    `isDiscreteLaxSolution_mul_of_isDiscreteDarboux`,
    `isDiscreteLaxSolution_mul_iff_of_isDiscreteDarboux`,
    `discreteLaxDefect_mul_of_isDiscreteDarboux`,
    `isDiscreteLaxCompatible_iff_of_isDiscreteDarboux`,
    `IsDiscreteBaecklund`, `IsDiscreteAutoBaecklund`.

## Source correspondence

- Section 2.1: center/commutator lemmas, `shiftS`, `shiftT`, `diffS`,
  `diffT`, `diffT_eq_zero_iff_exists`, `diffS_eq_zero_iff_exists`.
- Section 2.2 (`\label{eq:gen-Lax}`, Definition 1
  `\label{def-Darboux}` / `\label{Def-Darboux-M}` / `\label{Def-Darboux-BT}`, Definition 2
  `\label{BT-c}`): continuous Lax, Darboux, and Bäcklund definitions and covariance theorems.
- Section 2.2–2.3 (`\label{eq:def-dis-Lax-pair}`, Definition 3
  `\label{Darboux-transform}` / `\label{Def-disc-Darboux-B}` / `\label{Def-disc-Darboux-BT}`,
  Definition 4 `\label{BT}`): discrete Lax, Darboux, and Bäcklund definitions
  and covariance theorems.
- Section 4.2 (line 658): Woodall resolvent identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Ring Commutator and Center API -/

section RingComm

variable {R : Type*} [Ring R]

/-- An element $a$ in the center $C(R)$ commutes with every element $x \in R$: $ax = xa$. -/
theorem mem_center_comm {a : R} (ha : a ∈ Subring.center R) (x : R) : a * x = x * a :=
  (Subring.mem_center_iff.mp ha x).symm

/-- Two elements of an associative ring commute iff their ring commutator $[x, y]$ vanishes. -/
theorem lie_eq_zero_iff (x y : R) : ⁅x, y⁆ = 0 ↔ x * y = y * x := by
  rw [Ring.lie_def, sub_eq_zero]

/-- The commutator $[a, x]$ vanishes whenever $a$ belongs to the center $C(R)$. -/
theorem lie_of_mem_center_left {a : R} (ha : a ∈ Subring.center R) (x : R) : ⁅a, x⁆ = 0 :=
  (lie_eq_zero_iff a x).mpr (mem_center_comm ha x)

/-- The commutator $[x, a]$ vanishes whenever $a$ belongs to the center $C(R)$. -/
theorem lie_of_mem_center_right {a : R} (ha : a ∈ Subring.center R) (x : R) : ⁅x, a⁆ = 0 :=
  (lie_eq_zero_iff x a).mpr (mem_center_comm ha x).symm

end RingComm

/-! ### 2. Woodall Resolvent Identities over Division Rings -/

section Woodall

/-- In any ring $R$, $(1 + xy)x = x(1 + yx)$. -/
theorem one_add_mul_comm_self {R : Type*} [Ring R] (x y : R) :
    (1 + x * y) * x = x * (1 + y * x) := by
  noncomm_ring

variable {R : Type*} [DivisionRing R]

private lemma one_add_mul_eq_zero_imp (x y : R) (h : 1 + x * y = 0) : 1 + y * x = 0 := by
  have hy : (1 + y * x) * y = 0 := by
    rw [one_add_mul_comm_self y x, h, mul_zero]
  rcases mul_eq_zero.mp hy with h1 | rfl
  · exact h1
  · simp at h

/-- Over a division ring $R$, $1 + xy = 0$ if and only if $1 + yx = 0$. -/
theorem one_add_mul_eq_zero_iff (x y : R) : 1 + x * y = 0 ↔ 1 + y * x = 0 :=
  ⟨one_add_mul_eq_zero_imp x y, one_add_mul_eq_zero_imp y x⟩

/-- Over a division ring $R$, $1 + xy \ne 0$ if and only if $1 + yx \ne 0$. -/
theorem one_add_mul_ne_zero_iff (x y : R) : 1 + x * y ≠ 0 ↔ 1 + y * x ≠ 0 :=
  not_iff_not.mpr (one_add_mul_eq_zero_iff x y)

/-- Woodall's noncommutative resolvent identity $x(1 + yx)^{-1} = (1 + xy)^{-1}x$ in a division
ring $R$ (valid for all $x, y \in R$, using $0^{-1} = 0$ in the singular case). -/
theorem mul_one_add_mul_inv (x y : R) : x * (1 + y * x)⁻¹ = (1 + x * y)⁻¹ * x := by
  by_cases h : 1 + x * y = 0
  · have h' : 1 + y * x = 0 := (one_add_mul_eq_zero_iff x y).mp h
    rw [h, h', inv_zero, mul_zero, zero_mul]
  · have h' : 1 + y * x ≠ 0 := (one_add_mul_ne_zero_iff x y).mp h
    calc
      x * (1 + y * x)⁻¹ = (1 + x * y)⁻¹ * (1 + x * y) * x * (1 + y * x)⁻¹ := by
        rw [inv_mul_cancel₀ h, one_mul]
      _ = (1 + x * y)⁻¹ * ((1 + x * y) * x) * (1 + y * x)⁻¹ := by
        rw [mul_assoc (1 + x * y)⁻¹]
      _ = (1 + x * y)⁻¹ * (x * (1 + y * x)) * (1 + y * x)⁻¹ := by
        rw [one_add_mul_comm_self]
      _ = (1 + x * y)⁻¹ * x * ((1 + y * x) * (1 + y * x)⁻¹) := by
        simp only [mul_assoc]
      _ = (1 + x * y)⁻¹ * x := by
        rw [mul_inv_cancel₀ h', mul_one]

/-- Commuted addition variant $x(yx + 1)^{-1} = (xy + 1)^{-1}x$ of the Woodall resolvent identity
over a division ring $R$. -/
theorem mul_add_one_inv (x y : R) : x * (y * x + 1)⁻¹ = (x * y + 1)⁻¹ * x := by
  simpa only [add_comm] using mul_one_add_mul_inv x y

/-- Complementary resolvent identity $1 - (1 + xy)^{-1}xy = (1 + xy)^{-1}$ for $1 + xy \ne 0$
in a division ring $R$. -/
theorem one_sub_one_add_mul_inv_mul (x y : R) (h : 1 + x * y ≠ 0) :
    1 - (1 + x * y)⁻¹ * x * y = (1 + x * y)⁻¹ := by
  have h1 : (1 + x * y)⁻¹ * (1 + x * y) = 1 := inv_mul_cancel₀ h
  rw [mul_add, mul_one, ← mul_assoc] at h1
  exact sub_eq_of_eq_add h1.symm

/-- Complementary Woodall resolvent identity $1 - x(1 + yx)^{-1}y = (1 + xy)^{-1}$ for
$1 + xy \ne 0$ in a division ring $R$. -/
theorem one_sub_mul_one_add_mul_inv (x y : R) (h : 1 + x * y ≠ 0) :
    1 - x * (1 + y * x)⁻¹ * y = (1 + x * y)⁻¹ := by
  rw [mul_one_add_mul_inv, one_sub_one_add_mul_inv_mul x y h]

end Woodall

/-! ### 3. 2x2 Matrix Helpers and Entrywise Differentiation -/

section Mat2AndDerivations

/-- Two $2 \times 2$ matrices are equal if and only if their four entries coincide. -/
theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

variable {R : Type*} [Ring R]

/-- The $(0, 0)$ entry of a product of $2 \times 2$ matrices over a ring $R$. -/
theorem mat2_mul_apply_00 (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $(0, 1)$ entry of a product of $2 \times 2$ matrices over a ring $R$. -/
theorem mat2_mul_apply_01 (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $(1, 0)$ entry of a product of $2 \times 2$ matrices over a ring $R$. -/
theorem mat2_mul_apply_10 (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $(1, 1)$ entry of a product of $2 \times 2$ matrices over a ring $R$. -/
theorem mat2_mul_apply_11 (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise action of a canonical `RingDerivation` on a $2 \times 2$ matrix over $R$. -/
def mapMatrix (D : RingDerivation R) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ D (A i j)

theorem mapMatrix_def (D : RingDerivation R) (A : Matrix (Fin 2) (Fin 2) R) :
    mapMatrix D A = Matrix.of fun i j ↦ D (A i j) := by rfl

@[simp]
theorem mapMatrix_apply (D : RingDerivation R) (A : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : mapMatrix D A i j = D (A i j) := by rfl

@[simp]
theorem mapMatrix_add (D : RingDerivation R) (A B : Matrix (Fin 2) (Fin 2) R) :
    mapMatrix D (A + B) = mapMatrix D A + mapMatrix D B := by
  ext i j
  simp

@[simp]
theorem mapMatrix_sub (D : RingDerivation R) (A B : Matrix (Fin 2) (Fin 2) R) :
    mapMatrix D (A - B) = mapMatrix D A - mapMatrix D B := by
  ext i j
  simp

@[simp]
theorem mapMatrix_zero (D : RingDerivation R) :
    mapMatrix D (0 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  simp

@[simp]
theorem mapMatrix_one (D : RingDerivation R) :
    mapMatrix D (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [RingDerivation.map_one]

/-- Matrix Leibniz rule $D(AB) = D(A)B + A D(B)$ for $2 \times 2$ matrices over a ring $R$. -/
theorem mapMatrix_mul (D : RingDerivation R) (A B : Matrix (Fin 2) (Fin 2) R) :
    mapMatrix D (A * B) = mapMatrix D A * B + A * mapMatrix D B := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [mapMatrix_apply, Matrix.add_apply, mat2_mul_apply_00, map_add,
      RingDerivation.leibniz]
    abel
  · simp only [mapMatrix_apply, Matrix.add_apply, mat2_mul_apply_01, map_add,
      RingDerivation.leibniz]
    abel
  · simp only [mapMatrix_apply, Matrix.add_apply, mat2_mul_apply_10, map_add,
      RingDerivation.leibniz]
    abel
  · simp only [mapMatrix_apply, Matrix.add_apply, mat2_mul_apply_11, map_add,
      RingDerivation.leibniz]
    abel

/-- Derivative of a multiplicative inverse under a `RingDerivation` in a division ring:
$D(a^{-1}) = -a^{-1} D(a) a^{-1}$ for $a \ne 0$. -/
theorem derivation_map_inv {D : Type*} [DivisionRing D] (d : RingDerivation D)
    {a : D} (ha : a ≠ 0) : d a⁻¹ = -a⁻¹ * d a * a⁻¹ := by
  simpa using d.map_units_inv (Units.mk0 a ha)

end Mat2AndDerivations

/-! ### 4. Discrete Lattice Shifts on $\mathbb{Z} \times \mathbb{Z}$ -/

section LatticeShifts

/-- The horizontal lattice shift operator $(\mathcal{S}u)(n, m) = u(n + 1, m)$. -/
def shiftS {α : Type*} (u : ℤ → ℤ → α) : ℤ → ℤ → α :=
  fun n m ↦ u (n + 1) m

/-- The vertical lattice shift operator $(\mathcal{T}u)(n, m) = u(n, m + 1)$. -/
def shiftT {α : Type*} (u : ℤ → ℤ → α) : ℤ → ℤ → α :=
  fun n m ↦ u n (m + 1)

theorem shiftS_def {α : Type*} (u : ℤ → ℤ → α) : shiftS u = fun n m ↦ u (n + 1) m := by rfl

theorem shiftT_def {α : Type*} (u : ℤ → ℤ → α) : shiftT u = fun n m ↦ u n (m + 1) := by rfl

@[simp]
theorem shiftS_apply {α : Type*} (u : ℤ → ℤ → α) (n m : ℤ) :
    shiftS u n m = u (n + 1) m := by rfl

@[simp]
theorem shiftT_apply {α : Type*} (u : ℤ → ℤ → α) (n m : ℤ) :
    shiftT u n m = u n (m + 1) := by rfl

/-- The lattice shift operators $\mathcal{S}$ and $\mathcal{T}$ commute. -/
theorem shiftS_shiftT_comm {α : Type*} (u : ℤ → ℤ → α) :
    shiftS (shiftT u) = shiftT (shiftS u) := by rfl

variable {R : Type*} [Ring R]

/-- The horizontal forward difference operator
$((\mathcal{S} - 1)u)(n, m) = u(n + 1, m) - u(n, m)$. -/
def diffS (u : ℤ → ℤ → R) : ℤ → ℤ → R :=
  fun n m ↦ shiftS u n m - u n m

/-- The vertical forward difference operator
$((\mathcal{T} - 1)u)(n, m) = u(n, m + 1) - u(n, m)$. -/
def diffT (u : ℤ → ℤ → R) : ℤ → ℤ → R :=
  fun n m ↦ shiftT u n m - u n m

theorem diffS_def (u : ℤ → ℤ → R) : diffS u = fun n m ↦ shiftS u n m - u n m := by rfl

theorem diffT_def (u : ℤ → ℤ → R) : diffT u = fun n m ↦ shiftT u n m - u n m := by rfl

@[simp]
theorem diffS_apply (u : ℤ → ℤ → R) (n m : ℤ) :
    diffS u n m = u (n + 1) m - u n m := by rfl

@[simp]
theorem diffT_apply (u : ℤ → ℤ → R) (n m : ℤ) :
    diffT u n m = u n (m + 1) - u n m := by rfl

/-- A lattice field satisfies $(\mathcal{T} - 1)u = 0$ everywhere iff $u(n, m) = a(n)$ is
independent of $m$. -/
theorem diffT_eq_zero_iff_exists (u : ℤ → ℤ → R) :
    (∀ n m, diffT u n m = 0) ↔ ∃ a : ℤ → R, ∀ n m, u n m = a n := by
  constructor
  · intro h
    have hstep : ∀ n m, u n (m + 1) = u n m := fun n m ↦ sub_eq_zero.mp (h n m)
    refine ⟨fun n ↦ u n 0, fun n m ↦ ?_⟩
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hstep n k, ih]
    | pred k ih =>
      have hk := hstep n (-↑k - 1)
      rw [sub_add_cancel] at hk
      rw [← hk, ih]
  · rintro ⟨a, ha⟩ n m
    simp [ha]

/-- A lattice field satisfies $(\mathcal{S} - 1)u = 0$ everywhere iff $u(n, m) = b(m)$ is
independent of $n$. -/
theorem diffS_eq_zero_iff_exists (u : ℤ → ℤ → R) :
    (∀ n m, diffS u n m = 0) ↔ ∃ b : ℤ → R, ∀ n m, u n m = b m := by
  constructor
  · intro h
    have hstep : ∀ n m, u (n + 1) m = u n m := fun n m ↦ sub_eq_zero.mp (h n m)
    refine ⟨fun m ↦ u 0 m, fun n m ↦ ?_⟩
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hstep k m, ih]
    | pred k ih =>
      have hk := hstep (-↑k - 1) m
      rw [sub_add_cancel] at hk
      rw [← hk, ih]
  · rintro ⟨b, hb⟩ n m
    simp [hb]

end LatticeShifts

/-! ### 5. Continuous & Discrete Lax, Darboux, and Bäcklund Frameworks (Definitions 1–4) -/

section LaxDarbouxBaecklund

variable {R : Type*} [Ring R]

/-- A $2 \times 2$ fundamental wave-function matrix $\Psi$ solves the continuous Lax pair
$\partial_x \Psi = U \Psi$, $\partial_t \Psi = V \Psi$ (`eq:gen-Lax`). -/
def IsContLaxSolution (dx dt : RingDerivation R) (U V Psi : Matrix (Fin 2) (Fin 2) R) : Prop :=
  mapMatrix dx Psi = U * Psi ∧ mapMatrix dt Psi = V * Psi

theorem isContLaxSolution_iff (dx dt : RingDerivation R) (U V Psi : Matrix (Fin 2) (Fin 2) R) :
    IsContLaxSolution dx dt U V Psi ↔
      mapMatrix dx Psi = U * Psi ∧ mapMatrix dt Psi = V * Psi := by rfl

/-- The continuous zero-curvature matrix $\partial_t U - \partial_x V + UV - VU$
(`eq:cont-Lax-comb-cond`). -/
def zeroCurvature (dx dt : RingDerivation R) (U V : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  mapMatrix dt U - mapMatrix dx V + U * V - V * U

theorem zeroCurvature_def (dx dt : RingDerivation R) (U V : Matrix (Fin 2) (Fin 2) R) :
    zeroCurvature dx dt U V = mapMatrix dt U - mapMatrix dx V + U * V - V * U := by rfl

/-- The continuous zero-curvature compatibility condition
$\partial_t U - \partial_x V + UV - VU = 0$ (`eq:cont-Lax-comb-cond`). -/
def IsZeroCurvature (dx dt : RingDerivation R) (U V : Matrix (Fin 2) (Fin 2) R) : Prop :=
  zeroCurvature dx dt U V = 0

theorem isZeroCurvature_iff (dx dt : RingDerivation R) (U V : Matrix (Fin 2) (Fin 2) R) :
    IsZeroCurvature dx dt U V ↔ zeroCurvature dx dt U V = 0 := by rfl

/-- Under commuting derivations, every solution $\Psi$ of the continuous Lax pair satisfies
$(\partial_t U - \partial_x V + UV - VU) \Psi = 0$; when $\Psi$ is invertible this implies
zero curvature (`eq:cont-Lax-comb-cond`). -/
theorem zeroCurvature_mul_eq_zero_of_isContLaxSolution {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {U V Psi : Matrix (Fin 2) (Fin 2) R}
    (hPsi : IsContLaxSolution dx dt U V Psi) :
    zeroCurvature dx dt U V * Psi = 0 := by
  rcases hPsi with ⟨hx, ht⟩
  have hPcomm : mapMatrix dx (mapMatrix dt Psi) = mapMatrix dt (mapMatrix dx Psi) := by
    ext i j
    exact hcomm (Psi i j)
  have h1 := congrArg (mapMatrix dt) hx
  have h2 := congrArg (mapMatrix dx) ht
  rw [mapMatrix_mul, ht] at h1
  rw [mapMatrix_mul, hx, hPcomm] at h2
  rw [zeroCurvature_def]
  have h3 : mapMatrix dt U * Psi + U * (V * Psi) = mapMatrix dx V * Psi + V * (U * Psi) :=
    h1.symm.trans h2
  calc
    (mapMatrix dt U - mapMatrix dx V + U * V - V * U) * Psi
      = (mapMatrix dt U * Psi + U * (V * Psi)) - (mapMatrix dx V * Psi + V * (U * Psi)) := by
        noncomm_ring
    _ = 0 := sub_eq_zero.mpr h3

/-- A matrix $M$ intertwines the continuous Lax pairs $(U, V)$ and $(\tilde{U}, \tilde{V})$ via
$\partial_x M + M U = \tilde{U} M$ and $\partial_t M + M V = \tilde{V} M$
(Definition 1, `Def-Darboux-BT`, `M-equation`). -/
def IsContDarbouxPair (dx dt : RingDerivation R)
    (U V Utilde Vtilde M : Matrix (Fin 2) (Fin 2) R) : Prop :=
  mapMatrix dx M + M * U = Utilde * M ∧ mapMatrix dt M + M * V = Vtilde * M

theorem isContDarbouxPair_iff (dx dt : RingDerivation R)
    (U V Utilde Vtilde M : Matrix (Fin 2) (Fin 2) R) :
    IsContDarbouxPair dx dt U V Utilde Vtilde M ↔
      mapMatrix dx M + M * U = Utilde * M ∧ mapMatrix dt M + M * V = Vtilde * M := by rfl

/-- Wave-function transformation $\tilde{\Psi} = M \Psi$ (Definition 1, `Def-Darboux-M`):
if $M$ satisfies `IsContDarbouxPair` and $\Psi$ solves $(U, V)$, then $M \Psi$ solves
$(\tilde{U}, \tilde{V})$. -/
theorem isContLaxSolution_mul_of_isContDarbouxPair {dx dt : RingDerivation R}
    {U V Utilde Vtilde M Psi : Matrix (Fin 2) (Fin 2) R}
    (hD : IsContDarbouxPair dx dt U V Utilde Vtilde M)
    (hPsi : IsContLaxSolution dx dt U V Psi) :
    IsContLaxSolution dx dt Utilde Vtilde (M * Psi) := by
  rcases hD with ⟨hU, hV⟩
  rcases hPsi with ⟨hx, ht⟩
  refine ⟨?_, ?_⟩
  · rw [mapMatrix_mul, hx, ← mul_assoc, ← add_mul, hU, mul_assoc]
  · rw [mapMatrix_mul, ht, ← mul_assoc, ← add_mul, hV, mul_assoc]

/-- When $M$ is invertible, $\Psi$ solves $(U, V)$ if and only if $\tilde{\Psi} = M \Psi$ solves
$(\tilde{U}, \tilde{V})$ (Definition 1, `def-Darboux`). -/
theorem isContLaxSolution_mul_iff_of_isContDarbouxPair {dx dt : RingDerivation R}
    {U V Utilde Vtilde M Psi : Matrix (Fin 2) (Fin 2) R}
    (hD : IsContDarbouxPair dx dt U V Utilde Vtilde M) (hM : IsUnit M) :
    IsContLaxSolution dx dt U V Psi ↔ IsContLaxSolution dx dt Utilde Vtilde (M * Psi) := by
  refine ⟨isContLaxSolution_mul_of_isContDarbouxPair hD, ?_⟩
  rintro ⟨hx, ht⟩
  rcases hD with ⟨hU, hV⟩
  rw [mapMatrix_mul] at hx ht
  have hx' : M * mapMatrix dx Psi = M * (U * Psi) := by
    apply add_left_cancel (a := mapMatrix dx M * Psi)
    rw [hx, ← mul_assoc, ← hU, add_mul, mul_assoc]
  have ht' : M * mapMatrix dt Psi = M * (V * Psi) := by
    apply add_left_cancel (a := mapMatrix dt M * Psi)
    rw [ht, ← mul_assoc, ← hV, add_mul, mul_assoc]
  exact ⟨hM.mul_left_cancel hx', hM.mul_left_cancel ht'⟩

/-- Under commuting derivations $\partial_x \partial_t = \partial_t \partial_x$, any continuous
Darboux matrix $M$ intertwines the zero-curvature tensors. -/
theorem zeroCurvature_mul_of_isContDarbouxPair {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {U V Utilde Vtilde M : Matrix (Fin 2) (Fin 2) R}
    (hD : IsContDarbouxPair dx dt U V Utilde Vtilde M) :
    zeroCurvature dx dt Utilde Vtilde * M = M * zeroCurvature dx dt U V := by
  rcases hD with ⟨hU, hV⟩
  have hMcomm : mapMatrix dx (mapMatrix dt M) = mapMatrix dt (mapMatrix dx M) := by
    ext i j
    exact hcomm (M i j)
  have hdtU := congrArg (mapMatrix dt) hU
  rw [mapMatrix_add, mapMatrix_mul, mapMatrix_mul] at hdtU
  have hdxV := congrArg (mapMatrix dx) hV
  rw [mapMatrix_add, mapMatrix_mul, mapMatrix_mul, hMcomm] at hdxV
  have hdtM : mapMatrix dt M = Vtilde * M - M * V := eq_sub_of_add_eq hV
  have hdxM : mapMatrix dx M = Utilde * M - M * U := eq_sub_of_add_eq hU
  have hdtU' : mapMatrix dt Utilde * M =
      mapMatrix dt (mapMatrix dx M) + (Vtilde * M - M * V) * U + M * mapMatrix dt U -
        Utilde * (Vtilde * M - M * V) := by
    rw [← hdtM, eq_sub_of_add_eq hdtU.symm]
    noncomm_ring
  have hdxV' : mapMatrix dx Vtilde * M =
      mapMatrix dt (mapMatrix dx M) + (Utilde * M - M * U) * V + M * mapMatrix dx V -
        Vtilde * (Utilde * M - M * U) := by
    rw [← hdxM, eq_sub_of_add_eq hdxV.symm]
    noncomm_ring
  have hUVM : Utilde * Vtilde * M = Utilde * (Vtilde * M) := by noncomm_ring
  have hVUM : Vtilde * Utilde * M = Vtilde * (Utilde * M) := by noncomm_ring
  rw [zeroCurvature_def, zeroCurvature_def]
  calc
    (mapMatrix dt Utilde - mapMatrix dx Vtilde + Utilde * Vtilde - Vtilde * Utilde) * M
      = mapMatrix dt Utilde * M - mapMatrix dx Vtilde * M +
          Utilde * Vtilde * M - Vtilde * Utilde * M := by noncomm_ring
    _ = M * (mapMatrix dt U - mapMatrix dx V + U * V - V * U) := by
      rw [hdtU', hdxV', hUVM, hVUM]
      noncomm_ring

/-- Under commuting derivations, an invertible continuous Darboux matrix $M$ preserves the
zero-curvature condition (Definition 1, `Def-Darboux`). -/
theorem isZeroCurvature_iff_of_isContDarbouxPair {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {U V Utilde Vtilde M : Matrix (Fin 2) (Fin 2) R}
    (hD : IsContDarbouxPair dx dt U V Utilde Vtilde M) (hM : IsUnit M) :
    IsZeroCurvature dx dt U V ↔ IsZeroCurvature dx dt Utilde Vtilde := by
  rcases hM with ⟨u, rfl⟩
  rw [isZeroCurvature_iff, isZeroCurvature_iff]
  have hcov := zeroCurvature_mul_of_isContDarbouxPair hcomm hD
  constructor
  · intro h
    calc
      zeroCurvature dx dt Utilde Vtilde
        = zeroCurvature dx dt Utilde Vtilde * ↑u * ↑u⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑u * zeroCurvature dx dt U V * ↑u⁻¹ := by rw [hcov]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · intro h
    calc
      zeroCurvature dx dt U V
        = ↑u⁻¹ * (↑u * zeroCurvature dx dt U V) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (zeroCurvature dx dt Utilde Vtilde * ↑u) := by rw [← hcov]
      _ = 0 := by rw [h, zero_mul, mul_zero]

/-- Definition 2 (Section 2.2, `BT-c`): a relation `B u v` between field configurations `u : α` and
`v : β` is a Bäcklund transformation between PDE systems `F` and `G` when every related pair
satisfies `F u ↔ G v`. -/
def IsContBaecklund {α β : Type*} (F : α → Prop) (G : β → Prop) (B : α → β → Prop) : Prop :=
  ∀ u v, B u v → (F u ↔ G v)

theorem isContBaecklund_iff {α β : Type*} (F : α → Prop) (G : β → Prop) (B : α → β → Prop) :
    IsContBaecklund F G B ↔ ∀ u v, B u v → (F u ↔ G v) := by rfl

/-- Definition 2 (Section 2.2): an auto-Bäcklund transformation for a PDE system `F` is a Bäcklund
transformation with `G = F`. -/
def IsContAutoBaecklund {α : Type*} (F : α → Prop) (B : α → α → Prop) : Prop :=
  IsContBaecklund F F B

theorem isContAutoBaecklund_iff {α : Type*} (F : α → Prop) (B : α → α → Prop) :
    IsContAutoBaecklund F B ↔ ∀ u v, B u v → (F u ↔ F v) := by rfl

/-- A lattice wave-function matrix $\Psi : \mathbb{Z} \to \mathbb{Z} \to M_2(R)$ solves the
discrete Lax pair $\mathcal{S}(\Psi) = M \Psi$, $\mathcal{T}(\Psi) = L \Psi$
(`eq:def-dis-Lax-pair`). -/
def IsDiscreteLaxSolution (M L Psi : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ n m : ℤ, shiftS Psi n m = M n m * Psi n m ∧ shiftT Psi n m = L n m * Psi n m

theorem isDiscreteLaxSolution_iff (M L Psi : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) :
    IsDiscreteLaxSolution M L Psi ↔
      ∀ n m : ℤ, shiftS Psi n m = M n m * Psi n m ∧ shiftT Psi n m = L n m * Psi n m := by rfl

/-- Discrete Lax compatibility $\mathcal{T}(M) L = \mathcal{S}(L) M$ on
$\mathbb{Z} \times \mathbb{Z}$ (`Lax-rep`, `bianchi`). -/
def IsDiscreteLaxCompatible (M L : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ n m : ℤ, shiftT M n m * L n m = shiftS L n m * M n m

theorem isDiscreteLaxCompatible_iff (M L : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) :
    IsDiscreteLaxCompatible M L ↔ ∀ n m : ℤ, shiftT M n m * L n m = shiftS L n m * M n m := by
  rfl

/-- Discrete Darboux intertwining relations $\mathcal{S}(B) M = \tilde{M} B$ and
$\mathcal{T}(B) L = \tilde{L} B$ on $\mathbb{Z} \times \mathbb{Z}$
(Definition 3, `Def-disc-Darboux-BT`). -/
def IsDiscreteDarboux (M L Mtilde Ltilde B : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) : Prop :=
  (∀ n m : ℤ, shiftS B n m * M n m = Mtilde n m * B n m) ∧
    (∀ n m : ℤ, shiftT B n m * L n m = Ltilde n m * B n m)

theorem isDiscreteDarboux_iff (M L Mtilde Ltilde B : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R) :
    IsDiscreteDarboux M L Mtilde Ltilde B ↔
      (∀ n m : ℤ, shiftS B n m * M n m = Mtilde n m * B n m) ∧
        (∀ n m : ℤ, shiftT B n m * L n m = Ltilde n m * B n m) := by rfl

/-- Discrete wave-function transformation $\tilde{\Psi}_{n,m} = B_{n,m} \Psi_{n,m}$
(Definition 3, `Def-disc-Darboux-B`). -/
theorem isDiscreteLaxSolution_mul_of_isDiscreteDarboux
    {M L Mtilde Ltilde B Psi : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R}
    (hB : IsDiscreteDarboux M L Mtilde Ltilde B)
    (hPsi : IsDiscreteLaxSolution M L Psi) :
    IsDiscreteLaxSolution Mtilde Ltilde (fun n m ↦ B n m * Psi n m) := by
  intro n m
  rcases hB with ⟨hS, hT⟩
  rcases hPsi n m with ⟨hPsiS, hPsiT⟩
  refine ⟨?_, ?_⟩
  · change shiftS B n m * shiftS Psi n m = Mtilde n m * (B n m * Psi n m)
    rw [hPsiS, ← mul_assoc, hS n m, mul_assoc]
  · change shiftT B n m * shiftT Psi n m = Ltilde n m * (B n m * Psi n m)
    rw [hPsiT, ← mul_assoc, hT n m, mul_assoc]

/-- When $B$ is pointwise invertible, $\Psi$ solves the discrete Lax pair $(M, L)$ iff
$\tilde{\Psi} = B \Psi$ solves $(\tilde{M}, \tilde{L})$ (Definition 3, `Darboux-transform`). -/
theorem isDiscreteLaxSolution_mul_iff_of_isDiscreteDarboux
    {M L Mtilde Ltilde B Psi : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R}
    (hB : IsDiscreteDarboux M L Mtilde Ltilde B)
    (hUnit : ∀ n m : ℤ, IsUnit (B n m)) :
    IsDiscreteLaxSolution M L Psi ↔
      IsDiscreteLaxSolution Mtilde Ltilde (fun n m ↦ B n m * Psi n m) := by
  refine ⟨isDiscreteLaxSolution_mul_of_isDiscreteDarboux hB, ?_⟩
  intro htilde n m
  rcases hB with ⟨hS, hT⟩
  rcases htilde n m with ⟨hS', hT'⟩
  change shiftS B n m * shiftS Psi n m = Mtilde n m * (B n m * Psi n m) at hS'
  change shiftT B n m * shiftT Psi n m = Ltilde n m * (B n m * Psi n m) at hT'
  have hS1 : shiftS B n m * shiftS Psi n m = shiftS B n m * (M n m * Psi n m) := by
    rw [hS', ← mul_assoc, ← hS n m, mul_assoc]
  have hT1 : shiftT B n m * shiftT Psi n m = shiftT B n m * (L n m * Psi n m) := by
    rw [hT', ← mul_assoc, ← hT n m, mul_assoc]
  exact ⟨(hUnit (n + 1) m).mul_left_cancel hS1, (hUnit n (m + 1)).mul_left_cancel hT1⟩

/-- A discrete Darboux matrix $B$ intertwines the discrete Lax compatibility defects:
$B_{11} (M_{01} L - L_{10} M) = (\tilde{M}_{01} \tilde{L} - \tilde{L}_{10} \tilde{M}) B$. -/
theorem discreteLaxDefect_mul_of_isDiscreteDarboux
    {M L Mtilde Ltilde B : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R}
    (hB : IsDiscreteDarboux M L Mtilde Ltilde B) (n m : ℤ) :
    B (n + 1) (m + 1) * (shiftT M n m * L n m - shiftS L n m * M n m) =
      (shiftT Mtilde n m * Ltilde n m - shiftS Ltilde n m * Mtilde n m) * B n m := by
  rcases hB with ⟨hS, hT⟩
  have hS01 := hS n (m + 1)
  have hT10 := hT (n + 1) m
  have hS00 := hS n m
  have hT00 := hT n m
  simp only [shiftS_apply, shiftT_apply] at hS01 hT10 hS00 hT00 ⊢
  calc
    B (n + 1) (m + 1) * (M n (m + 1) * L n m - L (n + 1) m * M n m)
      = (B (n + 1) (m + 1) * M n (m + 1)) * L n m -
          (B (n + 1) (m + 1) * L (n + 1) m) * M n m := by noncomm_ring
    _ = Mtilde n (m + 1) * (B n (m + 1) * L n m) -
          Ltilde (n + 1) m * (B (n + 1) m * M n m) := by
      rw [hS01, hT10]
      noncomm_ring
    _ = (Mtilde n (m + 1) * Ltilde n m - Ltilde (n + 1) m * Mtilde n m) * B n m := by
      rw [hT00, hS00]
      noncomm_ring

/-- A pointwise invertible discrete Darboux matrix $B$ preserves discrete Lax compatibility
(Definition 3, `Darboux-transform`). -/
theorem isDiscreteLaxCompatible_iff_of_isDiscreteDarboux
    {M L Mtilde Ltilde B : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R}
    (hB : IsDiscreteDarboux M L Mtilde Ltilde B)
    (hUnit : ∀ n m : ℤ, IsUnit (B n m)) :
    IsDiscreteLaxCompatible M L ↔ IsDiscreteLaxCompatible Mtilde Ltilde := by
  rw [isDiscreteLaxCompatible_iff, isDiscreteLaxCompatible_iff]
  constructor
  · intro h n m
    rcases hUnit n m with ⟨u00, hu00⟩
    have hdef := discreteLaxDefect_mul_of_isDiscreteDarboux hB n m
    rw [h n m, sub_self, mul_zero, ← hu00] at hdef
    have hzero : shiftT Mtilde n m * Ltilde n m - shiftS Ltilde n m * Mtilde n m = 0 := by
      calc
        shiftT Mtilde n m * Ltilde n m - shiftS Ltilde n m * Mtilde n m
          = (shiftT Mtilde n m * Ltilde n m - shiftS Ltilde n m * Mtilde n m) *
              ↑u00 * ↑u00⁻¹ := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [← hdef, zero_mul]
    exact sub_eq_zero.mp hzero
  · intro h n m
    rcases hUnit (n + 1) (m + 1) with ⟨u11, hu11⟩
    have hdef := discreteLaxDefect_mul_of_isDiscreteDarboux hB n m
    rw [h n m, sub_self, zero_mul, ← hu11] at hdef
    have hzero : shiftT M n m * L n m - shiftS L n m * M n m = 0 := by
      calc
        shiftT M n m * L n m - shiftS L n m * M n m
          = ↑u11⁻¹ * (↑u11 * (shiftT M n m * L n m - shiftS L n m * M n m)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hdef, mul_zero]
    exact sub_eq_zero.mp hzero

/-- Definition 4 (Section 2.2, `BT`): a relation `B u v` between discrete lattice fields is a
Bäcklund transformation between PΔE systems `Q` and `P` when every related pair satisfies
`Q u ↔ P v`. -/
def IsDiscreteBaecklund {α β : Type*} (Q : α → Prop) (P : β → Prop) (B : α → β → Prop) : Prop :=
  ∀ u v, B u v → (Q u ↔ P v)

theorem isDiscreteBaecklund_iff {α β : Type*} (Q : α → Prop) (P : β → Prop)
    (B : α → β → Prop) : IsDiscreteBaecklund Q P B ↔ ∀ u v, B u v → (Q u ↔ P v) := by rfl

/-- Definition 4 (Section 2.2): an auto-Bäcklund transformation for a PΔE system `Q` is a discrete
Bäcklund transformation with `P = Q`. -/
def IsDiscreteAutoBaecklund {α : Type*} (Q : α → Prop) (B : α → α → Prop) : Prop :=
  IsDiscreteBaecklund Q Q B

theorem isDiscreteAutoBaecklund_iff {α : Type*} (Q : α → Prop) (B : α → α → Prop) :
    IsDiscreteAutoBaecklund Q B ↔ ∀ u v, B u v → (Q u ↔ Q v) := by rfl

end LaxDarbouxBaecklund

end Papers.arxiv_2507_11670
