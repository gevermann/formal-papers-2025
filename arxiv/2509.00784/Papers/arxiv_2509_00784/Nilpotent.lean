module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjali, Akhil Prakash, Amita, and
Neeraj Kumar Tomar, "Idempotent & Nilpotent Operators and Matrices in Bicomplex Space",
arXiv:2509.00784 (v1, 2025-08-31), The Mathematics Education, Vol. LIX, No. 2, June 2025,
doi:10.5281/zenodo.17051736, https://arxiv.org/abs/2509.00784.
Original paper copyright (c) 2025 Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2509_00784.OperatorSpace

/-!
# Bicomplex Nilpotent Operators and Matrices

This module formalizes Section 3 ("Bicomplex nilpotent operator and nilpotent matrices") of
Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar, *"Idempotent & Nilpotent Operators and
Matrices in Bicomplex Space"* (`arXiv:2509.00784v1`).

We define $\mathbb{C}_2$-nilpotent operators in the idempotent product subalgebra
$L_1^n \times_e L_1^n$, $\mathbb{C}_2$-nilpotent matrices in $\mathbb{C}_2^{n \times n}$, and the
nilpotency index predicate `Papers.arxiv_2509_00784.HasNilpotencyIndex` together with the
explicit-witness index function `Papers.arxiv_2509_00784.nilpotencyIndex`. We establish the
componentwise nilpotency criteria for operators and matrices, the basis-matrix correspondence,
singularity of nilpotent operators on nonzero bicomplex spaces along with the counterexample
refuting its converse on $\mathbb{C}^3$, and the exact formula $\max(k_1, k_2)$ for the nilpotency
index and Mathlib `nilpotencyClass` of an idempotent product operator or bicomplex matrix together
with its consequence that at least one component attains the overall index.

## Main declarations

- `Papers.arxiv_2509_00784.IsBicomplexNilpotentOp`,
  `Papers.arxiv_2509_00784.IsBicomplexNilpotentMatrix`:
  $\mathbb{C}_2$-nilpotent operators in $L_1^n \times_e L_1^n$ and $\mathbb{C}_2$-nilpotent square
  bicomplex matrices.
- `Papers.arxiv_2509_00784.HasNilpotencyIndex`, `Papers.arxiv_2509_00784.nilpotencyIndex`,
  `Papers.arxiv_2509_00784.nilpotencyIndex_eq_nilpotencyClass`:
  relational nilpotency index $k > 0$ (least positive vanishing exponent), explicit-witness
  nilpotency index function, and agreement with Mathlib's `nilpotencyClass`.
- `Papers.arxiv_2509_00784.isBicomplexNilpotentOp_idemMap_iff`,
  `Papers.arxiv_2509_00784.isBicomplexNilpotentMatrix_iff`,
  `Papers.arxiv_2509_00784.isBicomplexNilpotentMatrix_idemMatrix_iff`:
  componentwise nilpotency characterizations for operators and matrices.
- `Papers.arxiv_2509_00784.isBicomplexNilpotentMatrix_idemMapToMatrix_iff`,
  `Papers.arxiv_2509_00784.isBicomplexNilpotentOp_iff_isBicomplexNilpotentMatrix`:
  equivalence between $\mathbb{C}_2$-nilpotency of $e_1 T_1 + e_2 T_2$ and of its basis matrix
  $A = e_1 A^- + e_2 A^+$.
- `Papers.arxiv_2509_00784.isSingularEnd_of_isBicomplexNilpotentOp`,
  `Papers.arxiv_2509_00784.IsBicomplexNilpotentOp.isSingularEnd`:
  singularity of components and of the full operator for $\mathbb{C}_2$-nilpotent operators in
  positive dimension.
- `Papers.arxiv_2509_00784.exampleNilpOp₁`, `Papers.arxiv_2509_00784.exampleSingOp₂`,
  `Papers.arxiv_2509_00784.not_isBicomplexNilpotentOp_example`,
  `Papers.arxiv_2509_00784.exists_singular_components_not_isBicomplexNilpotentOp`:
  concrete operators on $\mathbb{C}^3$ with singular components whose idempotent product is not
  $\mathbb{C}_2$-nilpotent.
- `Papers.arxiv_2509_00784.hasNilpotencyIndex_idemMap_of_components`,
  `Papers.arxiv_2509_00784.exists_components_hasNilpotencyIndex_of_idemMap`,
  `Papers.arxiv_2509_00784.hasNilpotencyIndex_idemMap_iff`,
  `Papers.arxiv_2509_00784.nilpotencyIndex_idemMap`,
  `Papers.arxiv_2509_00784.nilpotencyClass_idemMap`,
  `Papers.arxiv_2509_00784.hasNilpotencyIndex_bicomplexMatrix_iff`,
  `Papers.arxiv_2509_00784.exists_component_hasNilpotencyIndex_of_idemMap`,
  `Papers.arxiv_2509_00784.nilpotencyClass_idemMap_eq_left_or_right`:
  the $\max(k_1, k_2)$ nilpotency index formula and attainment by at least one component.
- `Papers.arxiv_2509_00784.exampleNilpOp₂`,
  `Papers.arxiv_2509_00784.bicomplex_nilpotent_witness`:
  intended-domain non-vacuity witness on $\mathbb{C}_2^3$.

## Source correspondence

- `\label{section13}` (unlabelled $\mathbb{C}_2$-nilpotent operator definition):
  `IsBicomplexNilpotentOp`, `isBicomplexNilpotentOp_iff_mem_and_isNilpotent`,
  `isBicomplexNilpotentOp_idemMap_iff_isNilpotent`, `HasNilpotencyIndex`,
  `nilpotencyIndex`, `nilpotencyIndex_eq_nilpotencyClass`.
- `\label{nilpotent matrix}`: `IsBicomplexNilpotentMatrix`,
  `isBicomplexNilpotentMatrix_iff_isNilpotent`, `HasNilpotencyIndex`, `nilpotencyIndex`.
- `\label{t7}`: `isBicomplexNilpotentOp_idemMap_iff`, `isBicomplexNilpotentMatrix_iff`,
  `isBicomplexNilpotentMatrix_idemMatrix_iff`.
- `\label{t'7}`: `isBicomplexNilpotentMatrix_idemMapToMatrix_iff`,
  `isBicomplexNilpotentOp_iff_isBicomplexNilpotentMatrix`.
- `\label{t8}`: `isSingularEnd_of_isBicomplexNilpotentOp`, `IsBicomplexNilpotentOp.isSingularEnd`.
- `\label{section13}` (unlabelled example refuting the converse of singularity):
  `exampleNilpOp₁`, `exampleSingOp₂`, `isSingularEnd_exampleNilpOp₁`,
  `isSingularEnd_exampleSingOp₂`, `hasNilpotencyIndex_exampleNilpOp₁`,
  `not_isNilpotent_exampleSingOp₂`, `not_isBicomplexNilpotentOp_example`,
  `exists_singular_components_not_isBicomplexNilpotentOp`.
- `\label{t9}`: `hasNilpotencyIndex_idemMap_of_components`,
  `exists_components_hasNilpotencyIndex_of_idemMap`, `hasNilpotencyIndex_idemMap_iff`,
  `nilpotencyIndex_idemMap`, `nilpotencyClass_idemMap`, `hasNilpotencyIndex_bicomplexMatrix_iff`.
- `\label{t10}`: `exists_component_hasNilpotencyIndex_of_idemMap`,
  `nilpotencyClass_idemMap_eq_left_or_right`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_00784

open scoped Papers.arxiv_2509_00784

/-! ### 1. Bicomplex nilpotent operators, nilpotent matrices, and nilpotency index -/

/-- A linear operator $T$ on $\mathbb{C}_2^n$ is a $\mathbb{C}_2$-nilpotent operator if it belongs
to the idempotent product subalgebra $L_1^n \times_e L_1^n$ and $T^k = 0$ for some positive integer
$k$. -/
def IsBicomplexNilpotentOp {n : ℕ} (T : Module.End ℂ (Fin n → Multicomplex ℝ 2)) : Prop :=
  T ∈ idemEndSubalgebra n ∧ ∃ k : ℕ, 0 < k ∧ T ^ k = 0

/-- Unfolding characterization of `IsBicomplexNilpotentOp`. -/
theorem isBicomplexNilpotentOp_def {n : ℕ} (T : Module.End ℂ (Fin n → Multicomplex ℝ 2)) :
    IsBicomplexNilpotentOp T ↔ T ∈ idemEndSubalgebra n ∧ ∃ k : ℕ, 0 < k ∧ T ^ k = 0 := by rfl

private lemma exists_pos_pow_eq_zero_iff_isNilpotent {M : Type*} [MonoidWithZero M] {x : M} :
    (∃ k : ℕ, 0 < k ∧ x ^ k = 0) ↔ IsNilpotent x := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases k.eq_zero_or_pos with rfl | hpos
  · rw [pow_zero] at hk
    exact ⟨1, Nat.one_pos, by rw [pow_one, ← one_mul x, hk, zero_mul]⟩
  · exact ⟨k, hpos, hk⟩

/-- An operator $T$ on $\mathbb{C}_2^n$ is $\mathbb{C}_2$-nilpotent if and only if
$T \in L_1^n \times_e L_1^n$ and `IsNilpotent T` holds. -/
theorem isBicomplexNilpotentOp_iff_mem_and_isNilpotent {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} :
    IsBicomplexNilpotentOp T ↔ T ∈ idemEndSubalgebra n ∧ IsNilpotent T := by
  rw [isBicomplexNilpotentOp_def, exists_pos_pow_eq_zero_iff_isNilpotent]

/-- An idempotent product operator $e_1 T_1 + e_2 T_2$ is $\mathbb{C}_2$-nilpotent if and only if
it is nilpotent in `Module.End ℂ (Fin n → Multicomplex ℝ 2)`. -/
@[simp, grind =]
theorem isBicomplexNilpotentOp_idemMap_iff_isNilpotent {n : ℕ}
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexNilpotentOp (idemMap T₁ T₂) ↔ IsNilpotent (idemMap T₁ T₂) := by
  rw [isBicomplexNilpotentOp_iff_mem_and_isNilpotent,
    and_iff_right (idemMap_mem_idemEndSubalgebra T₁ T₂)]

/-- A square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$ is a $\mathbb{C}_2$-nilpotent
matrix if $A^k = 0$ for some positive integer $k$. -/
def IsBicomplexNilpotentMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ A ^ k = 0

/-- Unfolding characterization of `IsBicomplexNilpotentMatrix`. -/
theorem isBicomplexNilpotentMatrix_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) :
    IsBicomplexNilpotentMatrix A ↔ ∃ k : ℕ, 0 < k ∧ A ^ k = 0 := by rfl

/-- A square bicomplex matrix $A$ is $\mathbb{C}_2$-nilpotent if and only if `IsNilpotent A`
holds. -/
@[simp, grind =]
theorem isBicomplexNilpotentMatrix_iff_isNilpotent {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexNilpotentMatrix A ↔ IsNilpotent A :=
  exists_pos_pow_eq_zero_iff_isNilpotent

section NilpotencyIndex

variable {M : Type*} [MonoidWithZero M]

/-- An element $x$ in a monoid with zero has nilpotency index $k$ if $k$ is the smallest positive
integer such that $x^k = 0$. -/
def HasNilpotencyIndex (x : M) (k : ℕ) : Prop :=
  0 < k ∧ x ^ k = 0 ∧ ∀ m : ℕ, 0 < m → m < k → x ^ m ≠ 0

/-- Unfolding characterization of `HasNilpotencyIndex`. -/
theorem hasNilpotencyIndex_def (x : M) (k : ℕ) :
    HasNilpotencyIndex x k ↔ 0 < k ∧ x ^ k = 0 ∧ ∀ m : ℕ, 0 < m → m < k → x ^ m ≠ 0 := by rfl

/-- Any nilpotency index $k$ is strictly positive. -/
theorem HasNilpotencyIndex.pos {x : M} {k : ℕ} (h : HasNilpotencyIndex x k) : 0 < k := h.1

/-- Raising $x$ to its nilpotency index $k$ yields $0$. -/
theorem HasNilpotencyIndex.pow_eq_zero {x : M} {k : ℕ} (h : HasNilpotencyIndex x k) :
    x ^ k = 0 := h.2.1

/-- Every positive power strictly below the nilpotency index is nonzero. -/
theorem HasNilpotencyIndex.pow_ne_zero {x : M} {k m : ℕ} (h : HasNilpotencyIndex x k)
    (hm₀ : 0 < m) (hmk : m < k) : x ^ m ≠ 0 := h.2.2 m hm₀ hmk

/-- Any element admitting a nilpotency index is nilpotent. -/
theorem HasNilpotencyIndex.isNilpotent {x : M} {k : ℕ} (h : HasNilpotencyIndex x k) :
    IsNilpotent x := ⟨k, h.pow_eq_zero⟩

/-- Uniqueness of the nilpotency index of an element. -/
theorem HasNilpotencyIndex.unique {x : M} {k₁ k₂ : ℕ}
    (h₁ : HasNilpotencyIndex x k₁) (h₂ : HasNilpotencyIndex x k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (h₂.pow_ne_zero h₁.pos hlt h₁.pow_eq_zero)
  · rfl
  · exact False.elim (h₁.pow_ne_zero h₂.pos hgt h₂.pow_eq_zero)

/-- In a nontrivial monoid with zero, $x$ has nilpotency index $k$ if and only if $0 < k$,
$x^k = 0$, and $x^{k - 1} \ne 0$. -/
theorem hasNilpotencyIndex_iff_pow_sub_one_ne_zero [Nontrivial M] {x : M} {k : ℕ} :
    HasNilpotencyIndex x k ↔ 0 < k ∧ x ^ k = 0 ∧ x ^ (k - 1) ≠ 0 := by
  rw [hasNilpotencyIndex_def]
  refine ⟨fun ⟨hk, hpow, hmin⟩ ↦ ⟨hk, hpow, ?_⟩, fun ⟨hk, hpow, hsub⟩ ↦ ⟨hk, hpow, ?_⟩⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk₂
    · simp only [Nat.sub_self, pow_zero, ne_eq, one_ne_zero, not_false_eq_true]
    · exact hmin (k - 1) (Nat.sub_pos_of_lt hk₂) (Nat.sub_lt hk Nat.one_pos)
  · intro m _ hmk hm
    have hle : m ≤ k - 1 := Nat.le_sub_one_of_lt hmk
    exact hsub (pow_eq_zero_of_le hle hm)

/-- The nilpotency index of a nilpotent element $x$, defined as the least positive integer $k$
satisfying $x^k = 0$. -/
noncomputable def nilpotencyIndex (x : M) (hx : IsNilpotent x) : ℕ := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ x ^ k = 0 := by
    obtain ⟨k, hk⟩ := hx
    rcases k.eq_zero_or_pos with rfl | hpos
    · rw [pow_zero] at hk
      exact ⟨1, Nat.one_pos, by rw [pow_one, ← one_mul x, hk, zero_mul]⟩
    · exact ⟨k, hpos, hk⟩
  exact Nat.find hex

/-- `nilpotencyIndex x hx` is the unique nilpotency index of $x$. -/
theorem hasNilpotencyIndex_nilpotencyIndex {x : M} (hx : IsNilpotent x) :
    HasNilpotencyIndex x (nilpotencyIndex x hx) := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ x ^ k = 0 := exists_pos_pow_eq_zero_iff_isNilpotent.mpr hx
  have heq : nilpotencyIndex x hx = Nat.find hex := by
    unfold nilpotencyIndex
    rw [Nat.find_eq_iff]
    exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  rw [heq]
  have hspec : 0 < Nat.find hex ∧ x ^ Nat.find hex = 0 := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun m hm₀ hmk hm ↦ ?_⟩
  exact Nat.find_min hex hmk ⟨hm₀, hm⟩

/-- Characterization of `nilpotencyIndex x hx = k` via `HasNilpotencyIndex x k`. -/
theorem nilpotencyIndex_eq_iff {x : M} (hx : IsNilpotent x) {k : ℕ} :
    nilpotencyIndex x hx = k ↔ HasNilpotencyIndex x k :=
  ⟨fun h ↦ h ▸ hasNilpotencyIndex_nilpotencyIndex hx,
    fun hk ↦ (hasNilpotencyIndex_nilpotencyIndex hx).unique hk⟩

/-- Explicit `Nat.find` formula for `nilpotencyIndex x hx`. -/
theorem nilpotencyIndex_def (x : M) [DecidablePred fun k : ℕ ↦ 0 < k ∧ x ^ k = 0]
    (hx : IsNilpotent x) (hex : ∃ k : ℕ, 0 < k ∧ x ^ k = 0) :
    nilpotencyIndex x hx = Nat.find hex := by
  rw [nilpotencyIndex_eq_iff]
  have hspec := Nat.find_spec hex
  exact ⟨hspec.1, hspec.2, fun m hm₀ hmk hm ↦ Nat.find_min hex hmk ⟨hm₀, hm⟩⟩

/-- In a nontrivial monoid with zero, `nilpotencyIndex x hx` coincides with `nilpotencyClass x`. -/
theorem nilpotencyIndex_eq_nilpotencyClass [Nontrivial M] {x : M} (hx : IsNilpotent x) :
    nilpotencyIndex x hx = nilpotencyClass x := by
  rw [nilpotencyIndex_eq_iff, hasNilpotencyIndex_iff_pow_sub_one_ne_zero]
  exact ⟨pos_nilpotencyClass_iff.mpr hx, pow_nilpotencyClass hx, pow_pred_nilpotencyClass hx⟩

/-- An element $x$ admits a nilpotency index if and only if $x$ is nilpotent. -/
theorem exists_hasNilpotencyIndex_iff_isNilpotent {x : M} :
    (∃ k : ℕ, HasNilpotencyIndex x k) ↔ IsNilpotent x :=
  ⟨fun ⟨_, hk⟩ ↦ hk.isNilpotent,
    fun hx ↦ ⟨nilpotencyIndex x hx, hasNilpotencyIndex_nilpotencyIndex hx⟩⟩

end NilpotencyIndex

/-! ### 2. Componentwise characterization and basis-matrix correspondence -/

/-- An idempotent product operator $T = e_1 T_1 + e_2 T_2 \in L_1^n \times_e L_1^n$ is a
$\mathbb{C}_2$-nilpotent operator if and only if both complex component operators $T_1$ and $T_2$
are nilpotent. -/
theorem isBicomplexNilpotentOp_idemMap_iff {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexNilpotentOp (idemMap T₁ T₂) ↔ IsNilpotent T₁ ∧ IsNilpotent T₂ := by
  rw [isBicomplexNilpotentOp_idemMap_iff_isNilpotent]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ?_⟩
  · rw [idemMap_pow_eq_zero_iff] at hk
    exact ⟨⟨k, hk.1⟩, ⟨k, hk.2⟩⟩
  · refine ⟨max k₁ k₂, idemMap_pow_eq_zero_iff.mpr ⟨?_, ?_⟩⟩
    · exact pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁
    · exact pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂

/-- `idemMatrix A₁ A₂` is nilpotent in the matrix ring if and only if both complex component
matrices $A_1$ and $A_2$ are nilpotent. -/
@[simp, grind =]
theorem isNilpotent_idemMatrix_iff {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} :
    IsNilpotent (idemMatrix A₁ A₂) ↔ IsNilpotent A₁ ∧ IsNilpotent A₂ := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ?_⟩
  · rw [idemMatrix_pow, idemMatrix_eq_zero_iff] at hk
    exact ⟨⟨k, hk.1⟩, ⟨k, hk.2⟩⟩
  · refine ⟨max k₁ k₂, ?_⟩
    rw [idemMatrix_pow, idemMatrix_eq_zero_iff]
    exact ⟨pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁,
      pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂⟩

/-- A bicomplex matrix $A = e_1 A_1 + e_2 A_2$ is $\mathbb{C}_2$-nilpotent if and only if both
complex component matrices $A_1$ and $A_2$ are nilpotent. -/
theorem isBicomplexNilpotentMatrix_idemMatrix_iff {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} :
    IsBicomplexNilpotentMatrix (idemMatrix A₁ A₂) ↔ IsNilpotent A₁ ∧ IsNilpotent A₂ := by
  rw [isBicomplexNilpotentMatrix_iff_isNilpotent, isNilpotent_idemMatrix_iff]

/-- A square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$ is $\mathbb{C}_2$-nilpotent if and
only if its idempotent component matrices $A^-$ and $A^+$ are both nilpotent. -/
theorem isBicomplexNilpotentMatrix_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexNilpotentMatrix A ↔
      IsNilpotent (matrixMinus A) ∧ IsNilpotent (matrixPlus A) := by
  conv_lhs => rw [← idemMatrix_matrixMinus_matrixPlus A]
  exact isBicomplexNilpotentMatrix_idemMatrix_iff

/-- With respect to any ordered basis `b₁` of $\mathbb{C}^n$, the matrix representation
$[e_1 T_1 + e_2 T_2]_{\mathcal{B}_1}$ is $\mathbb{C}_2$-nilpotent if and only if
$e_1 T_1 + e_2 T_2$ is a $\mathbb{C}_2$-nilpotent operator. -/
theorem isBicomplexNilpotentMatrix_idemMapToMatrix_iff {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    IsBicomplexNilpotentMatrix (idemMapToMatrix b₁ b₁ T₁ T₂) ↔
      IsBicomplexNilpotentOp (idemMap T₁ T₂) := by
  have heq : idemMapToMatrix b₁ b₁ T₁ T₂ =
      idemEndToMatrixAlgEquiv b₁ ⟨idemMap T₁ T₂, idemMap_mem_idemEndSubalgebra T₁ T₂⟩ :=
    (idemEndToMatrixAlgEquiv_idemMap b₁ T₁ T₂).symm
  rw [heq, isBicomplexNilpotentMatrix_iff_isNilpotent,
    IsNilpotent.map_iff (idemEndToMatrixAlgEquiv b₁).injective,
    isBicomplexNilpotentOp_idemMap_iff_isNilpotent]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

/-- Let `b₁` be an ordered basis of $\mathbb{C}^n$ and $A \in \mathbb{C}_2^{n \times n}$ a bicomplex
matrix satisfying $[T_1]_{\mathcal{B}_1} = A^-$ and $[T_2]_{\mathcal{B}_1} = A^+$. Then
$e_1 T_1 + e_2 T_2$ is a $\mathbb{C}_2$-nilpotent operator if and only if $A$ is a
$\mathbb{C}_2$-nilpotent matrix. -/
theorem isBicomplexNilpotentOp_iff_isBicomplexNilpotentMatrix {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) {T₁ T₂ : Module.End ℂ (Fin n → ℂ)}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)}
    (h₁ : LinearMap.toMatrix b₁ b₁ T₁ = matrixMinus A)
    (h₂ : LinearMap.toMatrix b₁ b₁ T₂ = matrixPlus A) :
    IsBicomplexNilpotentOp (idemMap T₁ T₂) ↔ IsBicomplexNilpotentMatrix A := by
  have hmat : idemMapToMatrix b₁ b₁ T₁ T₂ = A := by
    rw [idemMapToMatrix_def, h₁, h₂, idemMatrix_matrixMinus_matrixPlus]
  rw [← isBicomplexNilpotentMatrix_idemMapToMatrix_iff b₁ T₁ T₂, hmat]

/-! ### 3. Singularity of nilpotent operators and counterexample to the converse -/

/-- On a nonzero finite-dimensional space $\mathbb{C}_2^n$ (`[NeZero n]`), if
$T = e_1 T_1 + e_2 T_2$ is a $\mathbb{C}_2$-nilpotent operator, then both complex component
operators $T_1$ and $T_2$ are singular. -/
theorem isSingularEnd_of_isBicomplexNilpotentOp {n : ℕ} [NeZero n]
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} (h : IsBicomplexNilpotentOp (idemMap T₁ T₂)) :
    IsSingularEnd T₁ ∧ IsSingularEnd T₂ := by
  obtain ⟨h₁, h₂⟩ := isBicomplexNilpotentOp_idemMap_iff.mp h
  rw [isSingularEnd_iff_not_isUnit, isSingularEnd_iff_not_isUnit]
  exact ⟨h₁.not_isUnit, h₂.not_isUnit⟩

/-- Every $\mathbb{C}_2$-nilpotent operator $T$ on a nonzero space $\mathbb{C}_2^n$ (`[NeZero n]`)
is singular. -/
theorem IsBicomplexNilpotentOp.isSingularEnd {n : ℕ} [NeZero n]
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} (h : IsBicomplexNilpotentOp T) :
    IsSingularEnd T := by
  rw [isBicomplexNilpotentOp_iff_mem_and_isNilpotent] at h
  obtain ⟨T₁, T₂, rfl⟩ := mem_idemEndSubalgebra_iff.mp h.1
  have hsing := isSingularEnd_of_isBicomplexNilpotentOp
    ((isBicomplexNilpotentOp_idemMap_iff_isNilpotent).mpr h.2)
  exact (isSingularEnd_idemMap_iff T₁ T₂).mpr (Or.inl hsing.1)

/-- First example operator $T_1(z_0, z_1, z_2) = (z_2 + z_1, z_2, 0)$ on $\mathbb{C}^3$, nilpotent
of index $3$ and singular. -/
def exampleNilpOp₁ : Module.End ℂ (Fin 3 → ℂ) where
  toFun z := ![z 2 + z 1, z 2, 0]
  map_add' z w := by
    ext i; fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' c z := by
    ext i; fin_cases i <;> simp [mul_add]

/-- Second example operator $T_2(w_0, w_1, w_2) = (w_0, 0, w_2)$ on $\mathbb{C}^3$, idempotent and
singular but not nilpotent. -/
def exampleSingOp₂ : Module.End ℂ (Fin 3 → ℂ) where
  toFun w := ![w 0, 0, w 2]
  map_add' z w := by
    ext i; fin_cases i <;> simp
  map_smul' c w := by
    ext i; fin_cases i <;> simp

@[simp, grind =]
theorem exampleNilpOp₁_apply (z : Fin 3 → ℂ) :
    exampleNilpOp₁ z = ![z 2 + z 1, z 2, 0] := by rfl

@[simp, grind =]
theorem exampleSingOp₂_apply (w : Fin 3 → ℂ) :
    exampleSingOp₂ w = ![w 0, 0, w 2] := by rfl

/-- The operator `exampleNilpOp₁` on $\mathbb{C}^3$ is singular. -/
theorem isSingularEnd_exampleNilpOp₁ : IsSingularEnd exampleNilpOp₁ := by
  rw [isSingularEnd_iff_not_injective]
  intro hinj
  have h0 : exampleNilpOp₁ ![1, 0, 0] = exampleNilpOp₁ 0 := by
    ext i; fin_cases i <;> simp
  have hv := congrFun (hinj h0) 0
  simp at hv

/-- The operator `exampleSingOp₂` on $\mathbb{C}^3$ is singular. -/
theorem isSingularEnd_exampleSingOp₂ : IsSingularEnd exampleSingOp₂ := by
  rw [isSingularEnd_iff_not_injective]
  intro hinj
  have h0 : exampleSingOp₂ ![0, 1, 0] = exampleSingOp₂ 0 := by
    ext i; fin_cases i <;> simp
  have hv := congrFun (hinj h0) 1
  simp at hv

/-- The idempotent product `idemMap exampleNilpOp₁ exampleSingOp₂` is singular on
$\mathbb{C}_2^3$. -/
theorem isSingularEnd_idemMap_example :
    IsSingularEnd (idemMap exampleNilpOp₁ exampleSingOp₂) :=
  (isSingularEnd_idemMap_iff _ _).mpr (Or.inl isSingularEnd_exampleNilpOp₁)

/-- Explicit action of `exampleNilpOp₁ ^ 2`: $T_1^2(z_0, z_1, z_2) = (z_2, 0, 0)$. -/
theorem exampleNilpOp₁_sq_apply (z : Fin 3 → ℂ) :
    (exampleNilpOp₁ ^ 2) z = ![z 2, 0, 0] := by
  rw [sq, mul_apply_eq_comp, exampleNilpOp₁_apply, exampleNilpOp₁_apply]
  ext i; fin_cases i <;> simp

/-- `exampleNilpOp₁ ^ 2` is nonzero. -/
theorem exampleNilpOp₁_sq_ne_zero : exampleNilpOp₁ ^ 2 ≠ 0 := by
  intro h
  have hv : (exampleNilpOp₁ ^ 2) ![0, 0, 1] 0 = 0 := by rw [h]; rfl
  rw [exampleNilpOp₁_sq_apply] at hv
  simp at hv

/-- `exampleNilpOp₁ ^ 3` vanishes identically on $\mathbb{C}^3$. -/
theorem exampleNilpOp₁_cube_eq_zero : exampleNilpOp₁ ^ 3 = 0 := by
  refine LinearMap.ext fun z ↦ funext fun i ↦ ?_
  have hcube : (exampleNilpOp₁ ^ 3) z = (exampleNilpOp₁ ^ 2) (exampleNilpOp₁ z) := by
    rw [pow_succ, mul_apply_eq_comp]
  rw [hcube, exampleNilpOp₁_sq_apply, exampleNilpOp₁_apply]
  fin_cases i <;> simp

/-- `exampleNilpOp₁` is nilpotent of nilpotency index $3$. -/
theorem hasNilpotencyIndex_exampleNilpOp₁ : HasNilpotencyIndex exampleNilpOp₁ 3 := by
  rw [hasNilpotencyIndex_iff_pow_sub_one_ne_zero]
  exact ⟨by decide, exampleNilpOp₁_cube_eq_zero, exampleNilpOp₁_sq_ne_zero⟩

/-- Every positive integer power of `exampleSingOp₂` equals `exampleSingOp₂`. -/
theorem exampleSingOp₂_pow {m : ℕ} (hm : 1 ≤ m) :
    exampleSingOp₂ ^ m = exampleSingOp₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ, ih]
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    rw [mul_apply_eq_comp, exampleSingOp₂_apply, exampleSingOp₂_apply]
    fin_cases i <;> simp

/-- `exampleSingOp₂` is nonzero. -/
theorem exampleSingOp₂_ne_zero : exampleSingOp₂ ≠ 0 := by
  intro h
  have hv : exampleSingOp₂ ![1, 0, 0] 0 = 0 := by rw [h]; rfl
  simp at hv

/-- `exampleSingOp₂` is not nilpotent. -/
theorem not_isNilpotent_exampleSingOp₂ : ¬ IsNilpotent exampleSingOp₂ := by
  rintro ⟨m, hm⟩
  rcases m.eq_zero_or_pos with rfl | hpos
  · rw [pow_zero] at hm
    exact one_ne_zero hm
  · rw [exampleSingOp₂_pow hpos] at hm
    exact exampleSingOp₂_ne_zero hm

/-- The operator `idemMap exampleNilpOp₁ exampleSingOp₂` is not $\mathbb{C}_2$-nilpotent despite
both complex components being singular. -/
theorem not_isBicomplexNilpotentOp_example :
    ¬ IsBicomplexNilpotentOp (idemMap exampleNilpOp₁ exampleSingOp₂) := by
  rw [isBicomplexNilpotentOp_idemMap_iff]
  exact fun ⟨_, h₂⟩ ↦ not_isNilpotent_exampleSingOp₂ h₂

/-- Refutation of the converse of component singularity: there exist singular operators
$T_1, T_2 \in \mathrm{End}_{\mathbb{C}}(\mathbb{C}^3)$ whose idempotent product $e_1 T_1 + e_2 T_2$
is not $\mathbb{C}_2$-nilpotent. -/
theorem exists_singular_components_not_isBicomplexNilpotentOp :
    ∃ T₁ T₂ : Module.End ℂ (Fin 3 → ℂ),
      IsSingularEnd T₁ ∧ IsSingularEnd T₂ ∧ ¬ IsBicomplexNilpotentOp (idemMap T₁ T₂) :=
  ⟨exampleNilpOp₁, exampleSingOp₂, isSingularEnd_exampleNilpOp₁, isSingularEnd_exampleSingOp₂,
    not_isBicomplexNilpotentOp_example⟩

/-! ### 4. Nilpotency index of bicomplex operators and matrices -/

/-- If $T_1$ and $T_2$ are nilpotent operators on $\mathbb{C}^n$ of nilpotency indices $k_1$ and
$k_2$, respectively, then $e_1 T_1 + e_2 T_2$ has nilpotency index $\max(k_1, k_2)$. -/
theorem hasNilpotencyIndex_idemMap_of_components {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)}
    {k₁ k₂ : ℕ} (h₁ : HasNilpotencyIndex T₁ k₁) (h₂ : HasNilpotencyIndex T₂ k₂) :
    HasNilpotencyIndex (idemMap T₁ T₂) (max k₁ k₂) := by
  refine ⟨lt_of_lt_of_le h₁.pos (le_max_left k₁ k₂), ?_, fun m hm₀ hlt ↦ ?_⟩
  · rw [idemMap_pow_eq_zero_iff]
    exact ⟨pow_eq_zero_of_le (le_max_left k₁ k₂) h₁.pow_eq_zero,
      pow_eq_zero_of_le (le_max_right k₁ k₂) h₂.pow_eq_zero⟩
  · rw [ne_eq, idemMap_pow_eq_zero_iff, not_and_or]
    rcases lt_max_iff.mp hlt with hlt₁ | hlt₂
    · exact Or.inl (h₁.pow_ne_zero hm₀ hlt₁)
    · exact Or.inr (h₂.pow_ne_zero hm₀ hlt₂)

/-- Conversely, if $T = e_1 T_1 + e_2 T_2$ has nilpotency index $k$, then $T_1$ and $T_2$ admit
nilpotency indices $k_1$ and $k_2$ satisfying $k = \max(k_1, k_2)$. -/
theorem exists_components_hasNilpotencyIndex_of_idemMap {n : ℕ}
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} {k : ℕ}
    (h : HasNilpotencyIndex (idemMap T₁ T₂) k) :
    ∃ k₁ k₂ : ℕ, HasNilpotencyIndex T₁ k₁ ∧ HasNilpotencyIndex T₂ k₂ ∧ k = max k₁ k₂ := by
  have hnilp : IsBicomplexNilpotentOp (idemMap T₁ T₂) :=
    (isBicomplexNilpotentOp_idemMap_iff_isNilpotent).mpr h.isNilpotent
  obtain ⟨hn₁, hn₂⟩ := isBicomplexNilpotentOp_idemMap_iff.mp hnilp
  refine ⟨nilpotencyIndex T₁ hn₁, nilpotencyIndex T₂ hn₂,
    hasNilpotencyIndex_nilpotencyIndex hn₁, hasNilpotencyIndex_nilpotencyIndex hn₂, ?_⟩
  exact h.unique (hasNilpotencyIndex_idemMap_of_components
    (hasNilpotencyIndex_nilpotencyIndex hn₁) (hasNilpotencyIndex_nilpotencyIndex hn₂))

/-- Bidirectional characterization of the nilpotency index of $e_1 T_1 + e_2 T_2$: it equals $k$
if and only if $T_1$ and $T_2$ have nilpotency indices $k_1$ and $k_2$ with $k = \max(k_1, k_2)$. -/
theorem hasNilpotencyIndex_idemMap_iff {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} {k : ℕ} :
    HasNilpotencyIndex (idemMap T₁ T₂) k ↔
      ∃ k₁ k₂ : ℕ, HasNilpotencyIndex T₁ k₁ ∧ HasNilpotencyIndex T₂ k₂ ∧ k = max k₁ k₂ :=
  ⟨exists_components_hasNilpotencyIndex_of_idemMap,
    fun ⟨_, _, h₁, h₂, hk⟩ ↦ hk ▸ hasNilpotencyIndex_idemMap_of_components h₁ h₂⟩

/-- Explicit index formula `nilpotencyIndex (idemMap T₁ T₂) _ = max (nilpotencyIndex T₁ h₁)
(nilpotencyIndex T₂ h₂)` for nilpotent component operators $T_1, T_2$. -/
theorem nilpotencyIndex_idemMap {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)}
    (h₁ : IsNilpotent T₁) (h₂ : IsNilpotent T₂) :
    nilpotencyIndex (idemMap T₁ T₂)
        ((isBicomplexNilpotentOp_idemMap_iff_isNilpotent).mp
          (isBicomplexNilpotentOp_idemMap_iff.mpr ⟨h₁, h₂⟩)) =
      max (nilpotencyIndex T₁ h₁) (nilpotencyIndex T₂ h₂) := by
  rw [nilpotencyIndex_eq_iff]
  exact hasNilpotencyIndex_idemMap_of_components
    (hasNilpotencyIndex_nilpotencyIndex h₁) (hasNilpotencyIndex_nilpotencyIndex h₂)

/-- For $n \ge 1$ (`[NeZero n]`), Mathlib's `nilpotencyClass` of $e_1 T_1 + e_2 T_2$ equals
$\max(\mathrm{nilpotencyClass}(T_1), \mathrm{nilpotencyClass}(T_2))$ for nilpotent component
operators $T_1, T_2 \in \mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$. -/
theorem nilpotencyClass_idemMap {n : ℕ} [NeZero n] {T₁ T₂ : Module.End ℂ (Fin n → ℂ)}
    (h₁ : IsNilpotent T₁) (h₂ : IsNilpotent T₂) :
    nilpotencyClass (idemMap T₁ T₂) = max (nilpotencyClass T₁) (nilpotencyClass T₂) := by
  have hnilp : IsNilpotent (idemMap T₁ T₂) :=
    (isBicomplexNilpotentOp_idemMap_iff_isNilpotent).mp
      (isBicomplexNilpotentOp_idemMap_iff.mpr ⟨h₁, h₂⟩)
  rw [← nilpotencyIndex_eq_nilpotencyClass hnilp, ← nilpotencyIndex_eq_nilpotencyClass h₁,
    ← nilpotencyIndex_eq_nilpotencyClass h₂]
  exact nilpotencyIndex_idemMap h₁ h₂

private lemma hasNilpotencyIndex_bicomplexMatrix_of_components {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} {k₁ k₂ : ℕ}
    (hk₁ : HasNilpotencyIndex (matrixMinus A) k₁)
    (hk₂ : HasNilpotencyIndex (matrixPlus A) k₂) :
    HasNilpotencyIndex A (max k₁ k₂) := by
  have hpow (m : ℕ) : A ^ m = 0 ↔ matrixMinus A ^ m = 0 ∧ matrixPlus A ^ m = 0 := by
    conv_lhs => rw [← idemMatrix_matrixMinus_matrixPlus A]
    rw [idemMatrix_pow, idemMatrix_eq_zero_iff]
  refine ⟨lt_of_lt_of_le hk₁.pos (le_max_left k₁ k₂), (hpow _).mpr
    ⟨pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁.pow_eq_zero,
      pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂.pow_eq_zero⟩, fun m hm₀ hlt ↦ ?_⟩
  rw [ne_eq, hpow m, not_and_or]
  rcases lt_max_iff.mp hlt with hlt₁ | hlt₂
  · exact Or.inl (hk₁.pow_ne_zero hm₀ hlt₁)
  · exact Or.inr (hk₂.pow_ne_zero hm₀ hlt₂)

/-- A square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$ has nilpotency index $k$ if and only
if its idempotent components $A^-$ and $A^+$ have nilpotency indices $k_1$ and $k_2$ with
$k = \max(k_1, k_2)$. -/
theorem hasNilpotencyIndex_bicomplexMatrix_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} {k : ℕ} :
    HasNilpotencyIndex A k ↔
      ∃ k₁ k₂ : ℕ,
        HasNilpotencyIndex (matrixMinus A) k₁ ∧
          HasNilpotencyIndex (matrixPlus A) k₂ ∧ k = max k₁ k₂ := by
  constructor
  · intro h
    have hnilp : IsBicomplexNilpotentMatrix A :=
      isBicomplexNilpotentMatrix_iff_isNilpotent.mpr h.isNilpotent
    obtain ⟨hn₁, hn₂⟩ := isBicomplexNilpotentMatrix_iff.mp hnilp
    have hk₁ := hasNilpotencyIndex_nilpotencyIndex hn₁
    have hk₂ := hasNilpotencyIndex_nilpotencyIndex hn₂
    exact ⟨nilpotencyIndex (matrixMinus A) hn₁, nilpotencyIndex (matrixPlus A) hn₂,
      hk₁, hk₂, h.unique (hasNilpotencyIndex_bicomplexMatrix_of_components hk₁ hk₂)⟩
  · rintro ⟨k₁, k₂, hk₁, hk₂, rfl⟩
    exact hasNilpotencyIndex_bicomplexMatrix_of_components hk₁ hk₂

/-- If $T = e_1 T_1 + e_2 T_2 \in L_1^n \times_e L_1^n$ is a $\mathbb{C}_2$-nilpotent operator of
nilpotency index $m$, then at least one of the component nilpotent operators $T_1$ or $T_2$ has
nilpotency index $m$. -/
theorem exists_component_hasNilpotencyIndex_of_idemMap {n : ℕ}
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} {m : ℕ}
    (h : HasNilpotencyIndex (idemMap T₁ T₂) m) :
    HasNilpotencyIndex T₁ m ∨ HasNilpotencyIndex T₂ m := by
  obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := exists_components_hasNilpotencyIndex_of_idemMap h
  rcases max_choice k₁ k₂ with hmax | hmax
  · exact Or.inl (hmax.symm ▸ hk₁)
  · exact Or.inr (hmax.symm ▸ hk₂)

/-- For $n \ge 1$ (`[NeZero n]`), Mathlib's `nilpotencyClass` of $e_1 T_1 + e_2 T_2$ coincides with
that of at least one of the nilpotent component operators $T_1$ or $T_2$. -/
theorem nilpotencyClass_idemMap_eq_left_or_right {n : ℕ} [NeZero n]
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} (h₁ : IsNilpotent T₁) (h₂ : IsNilpotent T₂) :
    nilpotencyClass (idemMap T₁ T₂) = nilpotencyClass T₁ ∨
      nilpotencyClass (idemMap T₁ T₂) = nilpotencyClass T₂ := by
  rw [nilpotencyClass_idemMap h₁ h₂]
  exact max_choice (nilpotencyClass T₁) (nilpotencyClass T₂)

/-! ### 5. Intended-domain non-vacuity witness -/

/-- Auxiliary nilpotent operator $S(z_0, z_1, z_2) = (z_1, 0, 0)$ of nilpotency index $2$ on
$\mathbb{C}^3$. -/
def exampleNilpOp₂ : Module.End ℂ (Fin 3 → ℂ) where
  toFun z := ![z 1, 0, 0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem exampleNilpOp₂_apply (z : Fin 3 → ℂ) :
    exampleNilpOp₂ z = ![z 1, 0, 0] := by rfl

/-- `exampleNilpOp₂` has nilpotency index $2$ on $\mathbb{C}^3$. -/
theorem hasNilpotencyIndex_exampleNilpOp₂ : HasNilpotencyIndex exampleNilpOp₂ 2 := by
  rw [hasNilpotencyIndex_iff_pow_sub_one_ne_zero]
  refine ⟨by decide, ?_, ?_⟩
  · refine LinearMap.ext fun z ↦ funext fun i ↦ ?_
    rw [sq, mul_apply_eq_comp, exampleNilpOp₂_apply, exampleNilpOp₂_apply]
    fin_cases i <;> simp
  · intro h
    have hv : (exampleNilpOp₂ ^ 1) ![0, 1, 0] 0 = 0 := by rw [h]; rfl
    simp at hv

private lemma hasNilpotencyIndex_map_of_injective {M N : Type*} [MonoidWithZero M]
    [MonoidWithZero N] {F : Type*} [FunLike F M N] [MonoidWithZeroHomClass F M N]
    (φ : F) (hinj : Function.Injective φ) {x : M} {k : ℕ} (h : HasNilpotencyIndex x k) :
    HasNilpotencyIndex (φ x) k := by
  refine ⟨h.pos, by rw [← map_pow, h.pow_eq_zero, map_zero], fun m hm₀ hmk hm ↦ ?_⟩
  rw [← map_pow] at hm
  exact h.pow_ne_zero hm₀ hmk (hinj (hm.trans (map_zero φ).symm))

/-- Concrete non-degenerate witness on $\mathbb{C}_2^3$: combining `exampleNilpOp₁` (index $3$) and
`exampleNilpOp₂` (index $2$) yields a singular $\mathbb{C}_2$-nilpotent operator of nilpotency index
$3 = \max(3, 2)$ whose standard-basis matrix is $\mathbb{C}_2$-nilpotent of index $3$. -/
theorem bicomplex_nilpotent_witness :
    let T := idemMap exampleNilpOp₁ exampleNilpOp₂
    let b := Pi.basisFun ℂ (Fin 3)
    IsBicomplexNilpotentOp T ∧
      HasNilpotencyIndex T 3 ∧
      IsSingularEnd T ∧
      IsBicomplexNilpotentMatrix (idemMapToMatrix b b exampleNilpOp₁ exampleNilpOp₂) ∧
      HasNilpotencyIndex (idemMapToMatrix b b exampleNilpOp₁ exampleNilpOp₂) 3 := by
  dsimp only
  have hidx : HasNilpotencyIndex (idemMap exampleNilpOp₁ exampleNilpOp₂) 3 :=
    hasNilpotencyIndex_idemMap_of_components
      hasNilpotencyIndex_exampleNilpOp₁ hasNilpotencyIndex_exampleNilpOp₂
  have hnilp : IsBicomplexNilpotentOp (idemMap exampleNilpOp₁ exampleNilpOp₂) :=
    (isBicomplexNilpotentOp_idemMap_iff_isNilpotent).mpr hidx.isNilpotent
  let b := Pi.basisFun ℂ (Fin 3)
  have hmatNilp :
      IsBicomplexNilpotentMatrix (idemMapToMatrix b b exampleNilpOp₁ exampleNilpOp₂) :=
    (isBicomplexNilpotentMatrix_idemMapToMatrix_iff b exampleNilpOp₁ exampleNilpOp₂).mpr hnilp
  have hmatIdx :
      HasNilpotencyIndex (idemMapToMatrix b b exampleNilpOp₁ exampleNilpOp₂) 3 := by
    rw [hasNilpotencyIndex_bicomplexMatrix_iff]
    refine ⟨3, 2, ?_, ?_, rfl⟩
    · rw [matrixMinus_idemMapToMatrix]
      exact hasNilpotencyIndex_map_of_injective (LinearMap.toMatrixAlgEquiv b)
        (LinearMap.toMatrixAlgEquiv b).injective hasNilpotencyIndex_exampleNilpOp₁
    · rw [matrixPlus_idemMapToMatrix]
      exact hasNilpotencyIndex_map_of_injective (LinearMap.toMatrixAlgEquiv b)
        (LinearMap.toMatrixAlgEquiv b).injective hasNilpotencyIndex_exampleNilpOp₂
  exact ⟨hnilp, hidx, hnilp.isSingularEnd, hmatNilp, hmatIdx⟩

end Papers.arxiv_2509_00784
