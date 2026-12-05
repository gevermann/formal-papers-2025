module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

/-!
# Semi-Infinite Block Decompositions and Graded-Lexicographic Monomials

Formalization under standard Lean axioms of the fixed-size and growing block decompositions of
semi-infinite matrices, triangular numbers, the graded-lexicographic index sequence $s$ and its
bijection with $\mathbb{N}_0$, the floor-root functions $\mathcal{F}$ and $\mathcal{F}_k^\pm$, and
the semi-infinite bivariate monomial matrices $X_{[r]}(\boldsymbol{x})$ for mixed-type multiple
orthogonal polynomials on the step-line. Variable indices $k \in \{1, 2\}$ are represented by
`k : Fin 2` (`0` for $x_1$, `1` for $x_2$).

## Main declarations

- **Block decompositions**: `blockEntry`, `triNum`, `growingBlock`,
  `growingBlock_finsum_mul_eq_mul`, `growingBlock_subblock_eq_blockEntry`.
- **Graded-lexicographic sequence and $\mathcal{F}$-functions**: `GrlexPair`, `specialF`,
  `specialF1Plus`, `specialF2Plus`, `specialF1Minus`, `specialF2Minus`, `specialFPlus`,
  `specialFMinus`, `monotone_specialF`, `specialF_nonneg`, `specialF_nonneg_iff`,
  `specialF_neg_erratum_example`, `specialF_eq_natCast_iff`, `image_specialF_Ico`,
  `mem_Ico_triNum_toNat_specialF`, `triNum_mul_le_and_lt_of_pos`, `specialF_div_natCast`,
  `grlexPosOfPair`, `grlexPairOfPos`, `grlexEquiv`, `GrlexRel`.
- **Monomial matrices**: `monomialMatrix`, `monomialMatrixEval`, `monomialMatrix_block`,
  `monomialMatrixEval_block`.

## Source correspondence

- Section 2 (`arXiv:2507.17694v2`, lines 238–379): `\label{Def: Decomposition1}`, Remark 2.3,
  Proposition 2.6, Definition 2.7,
  Definition 2.9.
- Section 4 (`arXiv:2507.17694v2`, Proposition 4.8 `\label{Prop: Properties F}`, lines 1055–1064):
  `specialF_nonneg`, `specialF_nonneg_iff`, `specialF_neg_erratum_example`,
  `specialF_eq_natCast_iff`, `image_specialF_Ico`.

## Formalization Notes

- **Proposition 4.8 (`\label{Prop: Properties F}`, lines 1056–1058 of `arXiv:2507.17694v2`)**:
  Lines 1056–1058 write "Let $x \in \mathbb{R}$: $\mathcal{F}(x)$ takes values in $\mathbb{N}_0$".
  On the real square-root domain $1 + 8x \ge 0$ (equivalently $x \ge -1/8$),
  $\mathcal{F}(x) \ge 0$ holds if and only if $x \ge 0$ (`specialF_nonneg_iff`,
  `specialF_nonneg`). For $-1/8 \le x < 0$ one has $\mathcal{F}(x) = -1 < 0$; in particular, at
  $x = -1/16$ one has $1 + 8x = 1/2 > 0$ and $\mathcal{F}(-1/16) = -1 < 0$
  (`specialF_neg_erratum_example`).
-/

public section

namespace Papers.arxiv_2507_17694

open scoped Matrix Real

/-! ### 1. Block Decompositions of Semi-Infinite Matrices -/

/-- Fixed-size $r_1 \times r_2$ block $M_{(i, j)}$ extracted from a semi-infinite matrix $M$. -/
def blockEntry {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    Matrix (Fin r₁) (Fin r₂) R :=
  Matrix.of fun a b ↦ M (i * r₁ + a) (j * r₂ + b)

theorem blockEntry_def {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    blockEntry r₁ r₂ M i j =
      Matrix.of fun (a : Fin r₁) (b : Fin r₂) ↦ M (i * r₁ + a) (j * r₂ + b) := by rfl

@[simp, grind =] theorem blockEntry_apply {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ)
    (a : Fin r₁) (b : Fin r₂) :
    blockEntry r₁ r₂ M i j a b = M (i * r₁ + a) (j * r₂ + b) := by rfl

@[simp] theorem blockEntry_transpose {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    (blockEntry r₁ r₂ M i j)ᵀ = blockEntry r₂ r₁ Mᵀ j i := by ext; rfl

/-- The $i$-th triangular number $i(i + 1)/2$. -/
@[expose] def triNum (i : ℕ) : ℕ := i * (i + 1) / 2

theorem triNum_def (i : ℕ) : triNum i = i * (i + 1) / 2 := by rfl

@[simp, grind =] theorem triNum_zero : triNum 0 = 0 := by rfl

@[grind =] theorem triNum_one : triNum 1 = 1 := by rfl

/-- Twice the $i$-th triangular number equals $i(i + 1)$. -/
theorem two_mul_triNum (i : ℕ) : 2 * triNum i = i * (i + 1) := by
  rw [triNum_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))

@[simp, grind =] theorem triNum_succ (i : ℕ) : triNum (i + 1) = triNum i + (i + 1) := by
  nlinarith [two_mul_triNum (i + 1), two_mul_triNum i]

/-- Formula `triNum (i - 1) = i * (i - 1) / 2` for $i \ge 1$. -/
theorem triNum_pred_eq {i : ℕ} (hi : 1 ≤ i) : triNum (i - 1) = i * (i - 1) / 2 := by
  rw [triNum_def, Nat.sub_add_cancel hi, Nat.mul_comm]

/-- Predecessor recurrence `triNum i = triNum (i - 1) + i` for $i \ge 1$. -/
theorem triNum_eq_triNum_pred_add {i : ℕ} (hi : 1 ≤ i) : triNum i = triNum (i - 1) + i := by
  have h := triNum_succ (i - 1)
  rwa [Nat.sub_add_cancel hi] at h

/-- Strict monotonicity of `triNum`. -/
theorem strictMono_triNum : StrictMono triNum :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [triNum_succ]; omega

/-- Monotonicity of `triNum`. -/
theorem monotone_triNum : Monotone triNum := strictMono_triNum.monotone

/-- Real-cast formula `(triNum i : ℝ) = i * (i + 1) / 2`. -/
theorem cast_triNum_real (i : ℕ) : (triNum i : ℝ) = (i : ℝ) * ((i : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (triNum i : ℝ) = (i : ℝ) * ((i : ℝ) + 1) := by
    exact_mod_cast two_mul_triNum i
  linarith

/-- Integer-cast formula `(triNum i : ℤ) = i * (i + 1) / 2`. -/
theorem cast_triNum_int (i : ℕ) : (triNum i : ℤ) = (i : ℤ) * ((i : ℤ) + 1) / 2 := by
  have h : (2 : ℤ) * (triNum i : ℤ) = (i : ℤ) * ((i : ℤ) + 1) := by
    exact_mod_cast two_mul_triNum i
  omega

/-- Growing block $M_{[i, j]}$ of size $(i + 1)r_1 \times (j + 1)r_2$, starting at row
`triNum i * r₁` and column `triNum j * r₂`. -/
def growingBlock {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    Matrix (Fin ((i + 1) * r₁)) (Fin ((j + 1) * r₂)) R :=
  Matrix.of fun a b ↦ M (triNum i * r₁ + a) (triNum j * r₂ + b)

theorem growingBlock_def {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    growingBlock r₁ r₂ M i j =
      Matrix.of fun (a : Fin ((i + 1) * r₁)) (b : Fin ((j + 1) * r₂)) ↦
        M (triNum i * r₁ + a) (triNum j * r₂ + b) := by rfl

@[simp, grind =] theorem growingBlock_apply {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ)
    (a : Fin ((i + 1) * r₁)) (b : Fin ((j + 1) * r₂)) :
    growingBlock r₁ r₂ M i j a b = M (triNum i * r₁ + a) (triNum j * r₂ + b) := by rfl

@[simp] theorem growingBlock_transpose {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R) (i j : ℕ) :
    (growingBlock r₁ r₂ M i j)ᵀ = growingBlock r₂ r₁ Mᵀ j i := by ext; rfl

/-- Compatibility of the growing-block decomposition with semi-infinite matrix multiplication when
intermediate products are supported within growing-block index $k$. -/
theorem growingBlock_finsum_mul_eq_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (r : ℕ) (M N : Matrix ℕ ℕ R) (i k j : ℕ)
    (hsupp : ∀ (a : Fin ((i + 1) * r)) (b : Fin ((j + 1) * r)) (l : ℕ),
      (l < triNum k * r ∨ triNum (k + 1) * r ≤ l) →
        M (triNum i * r + a) l * N l (triNum j * r + b) = 0) :
    growingBlock r r (Matrix.of fun m n ↦ ∑ᶠ l : ℕ, M m l * N l n) i j =
      growingBlock r r M i k * growingBlock r r N k j := by
  ext a b
  simp only [growingBlock_apply, Matrix.of_apply, Matrix.mul_apply]
  have hsub : Function.support (fun l : ℕ ↦ M (triNum i * r + a) l * N l (triNum j * r + b)) ⊆
      ↑(Finset.Ico (triNum k * r) (triNum (k + 1) * r)) := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.coe_Ico, Set.mem_Ico]
    by_contra hnot
    exact hl (hsupp a b l (by omega))
  rw [finsum_eq_sum_of_support_subset _ hsub,
    show triNum (k + 1) * r = triNum k * r + (k + 1) * r by rw [triNum_succ, Nat.add_mul]]
  refine Finset.sum_bij (fun l hl ↦ ⟨l - triNum k * r, by rw [Finset.mem_Ico] at hl; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun l₁ hl₁ l₂ hl₂ heq ↦ ?_) (fun c _ ↦ ?_) (fun l hl ↦ ?_)
  · rw [Finset.mem_Ico] at hl₁ hl₂
    have hval := congr_arg Fin.val heq
    dsimp only at hval
    omega
  · refine ⟨triNum k * r + c, Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left c.isLt _⟩, by ext; dsimp only; omega⟩
  · rw [Finset.mem_Ico] at hl
    simp only [show triNum k * r + (l - triNum k * r) = l by omega]

/-! ### 2. Graded-Lexicographic Sequence and $\mathcal{F}$-Functions -/

/-- Elements $(i, j) \in \mathbb{N}_0^2$ with $0 \le j \le i$ forming sequence $s$. -/
@[expose] def GrlexPair : Type := {p : ℕ × ℕ // p.2 ≤ p.1}

/-- Decidable equality on `GrlexPair`. -/
instance instDecidableEqGrlexPair : DecidableEq GrlexPair :=
  inferInstanceAs (DecidableEq {p : ℕ × ℕ // p.2 ≤ p.1})

/-- Default base element `(0, 0)` of `GrlexPair`. -/
instance instInhabitedGrlexPair : Inhabited GrlexPair := ⟨⟨(0, 0), le_rfl⟩⟩

/-- Extensionality for `GrlexPair` via the underlying pair in `ℕ × ℕ`. -/
@[ext] theorem GrlexPair.ext {p q : GrlexPair} (h : p.1 = q.1) : p = q := Subtype.ext h

/-- Floor-root function $\mathcal{F}(x) = \lfloor -\frac{1}{2} + \frac{1}{2}\sqrt{1 + 8x} \rfloor$.
-/
noncomputable def specialF (x : ℝ) : ℤ := ⌊-(1 / 2 : ℝ) + (1 / 2 : ℝ) * √(1 + 8 * x)⌋

theorem specialF_def (x : ℝ) :
    specialF x = ⌊-(1 / 2 : ℝ) + (1 / 2 : ℝ) * √(1 + 8 * x)⌋ := by rfl

/-- Shifted floor function $\mathcal{F}_1^+(x) = \mathcal{F}(x) + 1$. -/
noncomputable def specialF1Plus (x : ℝ) : ℤ := specialF x + 1

theorem specialF1Plus_def (x : ℝ) : specialF1Plus x = specialF x + 1 := by rfl

/-- Shifted floor function $\mathcal{F}_2^+(x) = \mathcal{F}(x) + 2$. -/
noncomputable def specialF2Plus (x : ℝ) : ℤ := specialF x + 2

theorem specialF2Plus_def (x : ℝ) : specialF2Plus x = specialF x + 2 := by rfl

/-- Floor function $\mathcal{F}_1^-(x) = \mathcal{F}(x)$. -/
noncomputable def specialF1Minus (x : ℝ) : ℤ := specialF x

theorem specialF1Minus_def (x : ℝ) : specialF1Minus x = specialF x := by rfl

/-- Shifted floor function $\mathcal{F}_2^-(x) = \mathcal{F}(x - 1) + 1$. -/
noncomputable def specialF2Minus (x : ℝ) : ℤ := specialF (x - 1) + 1

theorem specialF2Minus_def (x : ℝ) : specialF2Minus x = specialF (x - 1) + 1 := by rfl

/-- Unified family $\mathcal{F}_k^+(x) = \mathcal{F}(x) + ((k : \mathbb{N}) + 1)$ (`k : Fin 2`). -/
noncomputable def specialFPlus (k : Fin 2) (x : ℝ) : ℤ := specialF x + ((k : ℕ) + 1 : ℤ)

theorem specialFPlus_def (k : Fin 2) (x : ℝ) :
    specialFPlus k x = specialF x + ((k : ℕ) + 1 : ℤ) := by rfl

@[simp, grind =] theorem specialFPlus_zero (x : ℝ) : specialFPlus 0 x = specialF1Plus x := by
  simp [specialFPlus_def, specialF1Plus_def]

@[simp, grind =] theorem specialFPlus_one (x : ℝ) : specialFPlus 1 x = specialF2Plus x := by
  rw [specialFPlus_def, specialF2Plus_def]; norm_num

/-- Unified family $\mathcal{F}_k^-(x) = \mathcal{F}(x - k) + k$ for `k : Fin 2`. -/
noncomputable def specialFMinus (k : Fin 2) (x : ℝ) : ℤ := specialF (x - (k : ℕ)) + (k : ℕ)

theorem specialFMinus_def (k : Fin 2) (x : ℝ) :
    specialFMinus k x = specialF (x - (k : ℕ)) + (k : ℕ) := by rfl

@[simp, grind =] theorem specialFMinus_zero (x : ℝ) : specialFMinus 0 x = specialF1Minus x := by
  simp [specialFMinus_def, specialF1Minus_def]

@[simp, grind =] theorem specialFMinus_one (x : ℝ) : specialFMinus 1 x = specialF2Minus x := by
  simp [specialFMinus_def, specialF2Minus_def]

/-- Monotonicity of `specialF` on `ℝ`. -/
theorem monotone_specialF : Monotone specialF := fun x y hxy ↦
  Int.floor_mono (by linarith [Real.sqrt_le_sqrt (show 1 + 8 * x ≤ 1 + 8 * y by linarith)])

/-- For every nonnegative real number $x \ge 0$, $\mathcal{F}(x) \ge 0$. -/
theorem specialF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ specialF x := by
  rw [specialF_def, Int.le_floor, Int.cast_zero]
  linarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 1 + 8 * x by linarith)]

/-- On the real square-root domain $x \ge -1/8$, $\mathcal{F}(x) \ge 0$ holds if and only if
$x \ge 0$. -/
theorem specialF_nonneg_iff {x : ℝ} (hx : -1 / 8 ≤ x) : 0 ≤ specialF x ↔ 0 ≤ x := by
  refine ⟨fun h ↦ ?_, specialF_nonneg⟩
  rw [specialF_def, Int.le_floor, Int.cast_zero] at h
  have hrad : 0 ≤ 1 + 8 * x := by linarith
  nlinarith [Real.sq_sqrt hrad]

/-- Concrete counterexample on the strict square-root domain: at $x = -1/16$, $1 + 8x = 1/2 > 0$
while $\mathcal{F}(-1/16) = -1 < 0$. -/
theorem specialF_neg_erratum_example :
    0 < 1 + 8 * (-1 / 16 : ℝ) ∧
      specialF (-1 / 16 : ℝ) = -1 ∧ specialF (-1 / 16 : ℝ) < 0 := by
  have hval : specialF (-1 / 16 : ℝ) = -1 := by
    rw [specialF_def, show (1 : ℝ) + 8 * (-1 / 16 : ℝ) = 1 / 2 by norm_num, Int.floor_eq_iff]
    have hlt : √(1 / 2 : ℝ) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    push_cast
    exact ⟨by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)], by linarith⟩
  exact ⟨by norm_num, hval, by omega⟩

/-- Level-set characterization: $\mathcal{F}(x) = i$ iff
$\mathrm{triNum}(i) \le x < \mathrm{triNum}(i + 1)$. -/
@[simp, grind =] theorem specialF_eq_natCast_iff {x : ℝ} {i : ℕ} :
    specialF x = (i : ℤ) ↔ (triNum i : ℝ) ≤ x ∧ x < (triNum (i + 1) : ℝ) := by
  rw [specialF_def, Int.floor_eq_iff, Int.cast_natCast, cast_triNum_real, cast_triNum_real,
    Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h18_nonneg : 0 ≤ 1 + 8 * x := by
      by_contra hneg
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith [Real.sqrt_eq_zero_of_nonpos (show 1 + 8 * x ≤ 0 by linarith)]
    constructor <;> nlinarith [Real.sq_sqrt h18_nonneg, Real.sqrt_nonneg (1 + 8 * x)]
  · rintro ⟨hlo, hhi⟩
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hsqrt_lo : 2 * (i : ℝ) + 1 ≤ √(1 + 8 * x) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hsqrt_hi : √(1 + 8 * x) < 2 * (i : ℝ) + 3 :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    constructor <;> linarith

/-- Evaluation $\mathcal{F}(0) = 0$. -/
@[simp, grind =] theorem specialF_zero : specialF 0 = 0 := by
  exact_mod_cast specialF_eq_natCast_iff (x := 0) (i := 0) |>.mpr (by simp [triNum_zero])

/-- On $[\frac{1}{2}i(i+1), \frac{1}{2}(i+1)(i+2))$, the image of $\mathcal{F}$ is $\{i\}$. -/
theorem image_specialF_Ico (i : ℕ) :
    specialF '' Set.Ico ((i : ℝ) * ((i : ℝ) + 1) / 2) (((i : ℝ) + 1) * ((i : ℝ) + 2) / 2) =
      {(i : ℤ)} := by
  rw [(cast_triNum_real i).symm,
    show ((i : ℝ) + 1) * ((i : ℝ) + 2) / 2 = (triNum (i + 1) : ℝ) by
      rw [cast_triNum_real, Nat.cast_add, Nat.cast_one]; ring]
  ext z
  simp only [Set.mem_image, Set.mem_Ico, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ hz ▸ specialF_eq_natCast_iff.mpr hx, ?_⟩
  rintro rfl
  refine ⟨(triNum i : ℝ), ⟨le_rfl, ?_⟩, specialF_eq_natCast_iff.mpr ⟨le_rfl, ?_⟩⟩ <;>
    exact_mod_cast strictMono_triNum (Nat.lt_succ_self i)

/-- For $x \ge 0$, `x` lies in `[triNum (specialF x).toNat, triNum ((specialF x).toNat + 1))`. -/
theorem mem_Ico_triNum_toNat_specialF {x : ℝ} (hx : 0 ≤ x) :
    (triNum (specialF x).toNat : ℝ) ≤ x ∧ x < (triNum ((specialF x).toNat + 1) : ℝ) :=
  specialF_eq_natCast_iff.mp (Int.toNat_of_nonneg (specialF_nonneg hx)).symm

/-- Growing-block bounds `triNum i * r ≤ n < triNum (i + 1) * r` for `i = (specialF (n / r)).toNat`
when $r > 0$. -/
theorem triNum_mul_le_and_lt_of_pos {r : ℕ} (hr : 0 < r) (n : ℕ) :
    triNum (specialF (n / r : ℕ)).toNat * r ≤ n ∧
      n < triNum ((specialF (n / r : ℕ)).toNat + 1) * r := by
  have ⟨hlo, hhi⟩ := mem_Ico_triNum_toNat_specialF (Nat.cast_nonneg (α := ℝ) (n / r))
  have hlo' : triNum (specialF (n / r : ℕ)).toNat ≤ n / r := by exact_mod_cast hlo
  have hhi' : n / r + 1 ≤ triNum ((specialF (n / r : ℕ)).toNat + 1) := by
    have hlt : n / r < triNum ((specialF (n / r : ℕ)).toNat + 1) := by exact_mod_cast hhi
    omega
  have hdm : (n / r) * r + n % r = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  refine ⟨le_trans (Nat.mul_le_mul_right r hlo') (by omega), ?_⟩
  calc n = (n / r) * r + n % r := hdm.symm
    _ < (n / r + 1) * r := by linarith [Nat.mod_lt n hr]
    _ ≤ triNum ((specialF (n / r : ℕ)).toNat + 1) * r := Nat.mul_le_mul_right r hhi'

/-- For positive integer `r`, `specialF ((n : ℝ) / r) = specialF (n / r : ℕ)`. -/
theorem specialF_div_natCast (r : ℕ) [NeZero r] (n : ℕ) :
    specialF ((n : ℝ) / (r : ℝ)) = specialF (n / r : ℕ) := by
  have hr : 0 < r := NeZero.pos r
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ⟨hlo, hhi⟩ := triNum_mul_le_and_lt_of_pos hr n
  rw [(Int.toNat_of_nonneg (specialF_nonneg (Nat.cast_nonneg (n / r)))).symm]
  exact specialF_eq_natCast_iff.mpr ⟨(le_div_iff₀ hr_real).mpr (by exact_mod_cast hlo),
    (div_lt_iff₀ hr_real).mpr (by exact_mod_cast hhi)⟩

/-- Position $I = \frac{i(i+1)}{2} + j \in \mathbb{N}_0$ of $(i, j) \in s$. -/
def grlexPosOfPair (p : GrlexPair) : ℕ := triNum p.1.1 + p.1.2

theorem grlexPosOfPair_def (p : GrlexPair) : grlexPosOfPair p = triNum p.1.1 + p.1.2 := by rfl

/-- Inverse map assigning to $I \in \mathbb{N}_0$ its graded-lexicographic pair $(i, j) \in s$. -/
noncomputable def grlexPairOfPos (I : ℕ) : GrlexPair :=
  ⟨((specialF I).toNat, I - triNum (specialF I).toNat), by
    have ⟨hlo, hhi⟩ := triNum_mul_le_and_lt_of_pos Nat.one_pos I
    simp only [Nat.div_one, mul_one, triNum_succ] at hlo hhi
    omega⟩

@[simp] theorem grlexPosOfPair_grlexPairOfPos (I : ℕ) :
    grlexPosOfPair (grlexPairOfPos I) = I := by
  have hlo : triNum (specialF I).toNat ≤ I := by
    exact_mod_cast (mem_Ico_triNum_toNat_specialF (Nat.cast_nonneg (α := ℝ) I)).1
  change triNum (specialF I).toNat + (I - triNum (specialF I).toNat) = I
  omega

@[simp] theorem grlexPairOfPos_grlexPosOfPair (p : GrlexPair) :
    grlexPairOfPos (grlexPosOfPair p) = p := by
  have hij : p.1.2 ≤ p.1.1 := p.2
  have hI : specialF ((grlexPosOfPair p : ℕ) : ℝ) = (p.1.1 : ℤ) := by
    rw [grlexPosOfPair_def]
    exact specialF_eq_natCast_iff.mpr ⟨by exact_mod_cast Nat.le_add_right _ _,
      by exact_mod_cast (by rw [triNum_succ]; omega : triNum p.1.1 + p.1.2 < triNum (p.1.1 + 1))⟩
  apply GrlexPair.ext
  apply Prod.ext
  · change (specialF ↑(grlexPosOfPair p)).toNat = p.1.1
    rw [hI, Int.toNat_natCast]
  · change grlexPosOfPair p - triNum (specialF ↑(grlexPosOfPair p)).toNat = p.1.2
    rw [hI, Int.toNat_natCast, grlexPosOfPair_def]
    omega

/-- Bijection between the graded-lexicographic sequence $s$ (`GrlexPair`) and $\mathbb{N}_0$. -/
noncomputable def grlexEquiv : GrlexPair ≃ ℕ where
  toFun := grlexPosOfPair
  invFun := grlexPairOfPos
  left_inv := grlexPairOfPos_grlexPosOfPair
  right_inv := grlexPosOfPair_grlexPairOfPos

@[simp, grind =] theorem grlexEquiv_apply (p : GrlexPair) :
    grlexEquiv p = triNum p.1.1 + p.1.2 := by rfl

@[simp, grind =] theorem grlexEquiv_symm_fst (I : ℕ) :
    (grlexEquiv.symm I).1.1 = (specialF I).toNat := by rfl

@[simp, grind =] theorem grlexEquiv_symm_snd (I : ℕ) :
    (grlexEquiv.symm I).1.2 = I - triNum (specialF I).toNat := by rfl

/-- Exact integer formula $i = \mathcal{F}(I)$ for the first component of `grlexEquiv.symm`. -/
@[grind =] theorem grlexEquiv_symm_fst_int (I : ℕ) :
    (((grlexEquiv.symm I).1.1 : ℕ) : ℤ) = specialF I :=
  Int.toNat_of_nonneg (specialF_nonneg (Nat.cast_nonneg I))

/-- Exact integer formula $j = I - i(i + 1)/2$ for the second component of `grlexEquiv.symm`. -/
theorem grlexEquiv_symm_snd_int (I : ℕ) :
    (((grlexEquiv.symm I).1.2 : ℕ) : ℤ) =
      (I : ℤ) - ((grlexEquiv.symm I).1.1 : ℤ) * (((grlexEquiv.symm I).1.1 : ℤ) + 1) / 2 := by
  have hlo : triNum (specialF I).toNat ≤ I := by
    exact_mod_cast (mem_Ico_triNum_toNat_specialF (Nat.cast_nonneg (α := ℝ) I)).1
  rw [grlexEquiv_symm_snd, grlexEquiv_symm_fst, Nat.cast_sub hlo, cast_triNum_int]

/-- Graded-lexicographic correspondence $I \sim (i, j)$ (`j ≤ i` and `I = triNum i + j`). -/
@[expose] def GrlexRel (I i j : ℕ) : Prop := j ≤ i ∧ I = triNum i + j

theorem grlexRel_def (I i j : ℕ) : GrlexRel I i j ↔ j ≤ i ∧ I = triNum i + j := Iff.rfl

@[simp, grind =] theorem grlexRel_iff (I i j : ℕ) :
    GrlexRel I i j ↔ j ≤ i ∧ I = triNum i + j := Iff.rfl

/-- Characterization of `GrlexRel` via `grlexEquiv.symm`. -/
theorem grlexRel_iff_grlexEquiv_symm (I i j : ℕ) :
    GrlexRel I i j ↔ (grlexEquiv.symm I).1 = (i, j) := by
  refine ⟨fun ⟨hij, hI⟩ ↦ hI ▸ congr_arg Subtype.val (grlexEquiv.symm_apply_apply ⟨(i, j), hij⟩),
    fun h ↦ ⟨by simpa [h] using (grlexEquiv.symm I).2, ?_⟩⟩
  have hI := grlexEquiv.apply_symm_apply I
  rw [grlexEquiv_apply, h] at hI
  exact hI.symm

/-- Position `triNum i` corresponds to `(i, 0)` under `GrlexRel`. -/
theorem grlexRel_triNum_zero (i : ℕ) : GrlexRel (triNum i) i 0 :=
  ⟨Nat.zero_le i, (Nat.add_zero _).symm⟩

/-- Equivalence between growing and fixed blocks: for $I \sim (i, 0)$ and $J \sim (j, 0)$, the
$(a, b)$-th $r_1 \times r_2$ subblock of $M_{[i, j]}$ equals $M_{(I + a, J + b)}$. -/
theorem growingBlock_subblock_eq_blockEntry {R : Type*} (r₁ r₂ : ℕ) (M : Matrix ℕ ℕ R)
    {I i J j : ℕ} (hI : GrlexRel I i 0) (hJ : GrlexRel J j 0)
    (a : Fin (i + 1)) (u : Fin r₁) (b : Fin (j + 1)) (v : Fin r₂) :
    growingBlock r₁ r₂ M i j
        ⟨(a : ℕ) * r₁ + u, lt_of_lt_of_le (by linarith [u.isLt])
          (Nat.mul_le_mul_right r₁ (Nat.succ_le_of_lt a.isLt))⟩
        ⟨(b : ℕ) * r₂ + v, lt_of_lt_of_le (by linarith [v.isLt])
          (Nat.mul_le_mul_right r₂ (Nat.succ_le_of_lt b.isLt))⟩ =
      blockEntry r₁ r₂ M (I + a) (J + b) u v := by
  rcases hI with ⟨_, rfl⟩
  rcases hJ with ⟨_, rfl⟩
  simp only [growingBlock_apply, blockEntry_apply]
  congr 1 <;> ring

/-! ### 3. Semi-Infinite Bivariate Monomial Matrix $X_{[r]}(\boldsymbol{x})$ -/

/-- Semi-infinite $\infty \times r$ bivariate monomial matrix $X_{[r]}(\boldsymbol{x})$, whose
$I$-th $r \times r$ block ($I \sim (i, j)$) equals $(x_1^{i - j} x_2^j) I_r$. -/
noncomputable def monomialMatrix (r : ℕ) : Matrix ℕ (Fin r) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun n b ↦ if n % r = (b : ℕ) then
    let p := grlexEquiv.symm (n / r)
    MvPolynomial.X 0 ^ (p.1.1 - p.1.2) * MvPolynomial.X 1 ^ p.1.2
  else 0

theorem monomialMatrix_def (r : ℕ) : monomialMatrix r = Matrix.of fun n (b : Fin r) ↦
    if n % r = (b : ℕ) then
      MvPolynomial.X 0 ^ ((grlexEquiv.symm (n / r)).1.1 - (grlexEquiv.symm (n / r)).1.2) *
        MvPolynomial.X 1 ^ (grlexEquiv.symm (n / r)).1.2 else 0 := by rfl

@[simp, grind =] theorem monomialMatrix_apply (r : ℕ) (n : ℕ) (b : Fin r) :
    monomialMatrix r n b = if n % r = (b : ℕ) then
      MvPolynomial.X 0 ^ ((grlexEquiv.symm (n / r)).1.1 - (grlexEquiv.symm (n / r)).1.2) *
        MvPolynomial.X 1 ^ (grlexEquiv.symm (n / r)).1.2 else 0 := by rfl

/-- Evaluation of $X_{[r]}(\boldsymbol{x})$ at $\boldsymbol{x} = (x_1, x_2) \in \mathbb{R}^2$. -/
noncomputable def monomialMatrixEval (r : ℕ) (x : ℝ × ℝ) : Matrix ℕ (Fin r) ℝ :=
  Matrix.of fun n b ↦ MvPolynomial.eval ![x.1, x.2] (monomialMatrix r n b)

theorem monomialMatrixEval_def (r : ℕ) (x : ℝ × ℝ) :
    monomialMatrixEval r x = Matrix.of fun n (b : Fin r) ↦
      MvPolynomial.eval ![x.1, x.2] (monomialMatrix r n b) := by rfl

@[simp, grind =] theorem monomialMatrixEval_apply (r : ℕ) (x : ℝ × ℝ) (n : ℕ) (b : Fin r) :
    monomialMatrixEval r x n b = MvPolynomial.eval ![x.1, x.2] (monomialMatrix r n b) := by rfl

/-- For $I \sim (i, j)$, the $I$-th $r \times r$ block of `monomialMatrix r` equals
$(x_1^{i - j} x_2^j) \cdot I_r$. -/
theorem monomialMatrix_block {r I i j : ℕ} (hI : GrlexRel I i j) :
    Matrix.of (fun a b : Fin r ↦ monomialMatrix r (I * r + a) b) =
      ((MvPolynomial.X 0 ^ (i - j) * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) ℝ)) •
        (1 : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) ℝ)) := by
  refine Matrix.ext fun a b ↦ ?_
  have hdiv : (I * r + a) / r = I := by
    rw [Nat.mul_comm, Nat.mul_add_div a.pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (I * r + a) % r = a := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hp : (grlexEquiv.symm I).1 = (i, j) := (grlexRel_iff_grlexEquiv_symm I i j).mp hI
  simp only [Matrix.of_apply, monomialMatrix_apply, hdiv, hmod, hp, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
  by_cases hab : (a : ℕ) = (b : ℕ) <;> simp [hab]

/-- For $I \sim (i, j)$, the $I$-th $r \times r$ block of `monomialMatrixEval r x` equals
$(x_1^{i - j} x_2^j) \cdot I_r$. -/
theorem monomialMatrixEval_block {r I i j : ℕ} (x : ℝ × ℝ) (hI : GrlexRel I i j) :
    Matrix.of (fun a b : Fin r ↦ monomialMatrixEval r x (I * r + a) b) =
      (x.1 ^ (i - j) * x.2 ^ j) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext a b
  have h := congr_fun₂ (monomialMatrix_block (r := r) hI) a b
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  rw [monomialMatrixEval_apply, h]
  by_cases hab : a = b <;> simp [hab]

end Papers.arxiv_2507_17694
