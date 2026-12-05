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
# Bicomplex Idempotent Operators and Matrices

This module formalizes Section 4 ("Bicomplex Idempotent operator and Idempotent matrices") of
Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar, *"Idempotent & Nilpotent Operators and
Matrices in Bicomplex Space"* (`arXiv:2509.00784v1`), together with counterexamples, universal
refutations, and sharp bidirectional characterizations for the converse claims in Theorem 4.6,
Corollary 4.7, and Theorem 4.8.

We define $\mathbb{C}_2$-idempotent operators $T \in L_1^n \times_e L_1^n$ (`T ^ 2 = T`) and
$\mathbb{C}_2$-idempotent matrices $A \in \mathbb{C}_2^{n \times n}$ (`A ^ 2 = A`), establish
their componentwise characterizations via $T = e_1 T_1 + e_2 T_2$ and $A = e_1 A^- + e_2 A^+$,
develop their algebraic closure properties (complements, compositions, and orthogonal sums),
prove basis-matrix equivalence, analyze the $e_1$- and $e_2$-projected matrix operations, and
provide concrete non-degenerate $2 \times 2$ witnesses, universal-quantifier refutations, and
general `[NeZero n]` counterexample families.

## Main declarations

- `Papers.arxiv_2509_00784.IsBicomplexIdempotentOp`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix`: $\mathbb{C}_2$-idempotent operators in
  `idemEndSubalgebra n` and $\mathbb{C}_2$-idempotent matrices in
  `Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)`.
- `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_idemMap_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_idemMatrix_iff`: componentwise
  characterizations via `IsIdempotentElem`.
- `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_one_sub_iff`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentOp.one_sub`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_comp_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_mul_of_comm`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_add_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_add_of_ortho`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_add_iff_ortho`: closure under complements,
  compositions, commuting products, and orthogonal sums.
- `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_idemMapToMatrix_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentOp_iff_isBicomplexIdempotentMatrix`:
  matrix-representation equivalence with respect to an ordered basis of $\mathbb{C}^n$.
- `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix.idem₁_smul`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix.idem₂_smul`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix.idem₁_smul_add_idem₂_smul`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix.idem₁_smul_one_sub`,
  `Papers.arxiv_2509_00784.IsBicomplexIdempotentMatrix.idem₂_smul_one_sub`: forward closure
  properties under multiplication by $e_1$, $e_2$, and complementation.
- `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_idem₁_smul_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_idem₂_smul_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_iff_idem₁_smul_and_idem₂_smul`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff`,
  `Papers.arxiv_2509_00784.isBicomplexIdempotentMatrix_and_iff_idem_combs`: sharp component
  characterizations and bidirectional characterizations for `idem₁ • A`, `idem₂ • A`, and
  `idem₁ • A + idem₂ • B`.
- `Papers.arxiv_2509_00784.erratum_thm4_6_idem₁_smul_not_converse`,
  `Papers.arxiv_2509_00784.erratum_cor4_7_idem₂_smul_not_converse`,
  `Papers.arxiv_2509_00784.erratum_thm4_8_idem_comb_not_converse`,
  `Papers.arxiv_2509_00784.not_isBicomplexIdempotentMatrix_iff_idem₁_smul`,
  `Papers.arxiv_2509_00784.not_isBicomplexIdempotentMatrix_iff_idem₂_smul`,
  `Papers.arxiv_2509_00784.not_isBicomplexIdempotentMatrix_and_iff_idem_comb`,
  `Papers.arxiv_2509_00784.bicomplex_idempotent_witness`: $2 \times 2$ and `[NeZero n]`
  counterexamples, universal refutations, and non-degenerate $2 \times 2$ witness.

## Source correspondence

- `\label{section14}`, `\label{d1}`, `\label{d2}`: `IsBicomplexIdempotentOp`,
  `IsBicomplexIdempotentMatrix`.
- `\label{t1}`, `\label{properties ID}`: `isBicomplexIdempotentOp_idemMap_iff`,
  `isBicomplexIdempotentOp_one_sub_iff`, `IsBicomplexIdempotentOp.one_sub`,
  `isBicomplexIdempotentOp_comp_iff`, `isBicomplexIdempotentOp_mul_of_comm`,
  `isBicomplexIdempotentOp_add_iff`, `isBicomplexIdempotentOp_add_of_ortho`,
  `isBicomplexIdempotentOp_add_iff_ortho`.
- `\label{t2}`, `\label{t3}`: `isBicomplexIdempotentMatrix_iff`,
  `isBicomplexIdempotentMatrix_idemMatrix_iff`, `IsBicomplexIdempotentMatrix.one_sub`,
  `isBicomplexIdempotentMatrix_idemMapToMatrix_iff`,
  `isBicomplexIdempotentOp_iff_isBicomplexIdempotentMatrix`.
- `\label{t4}`, `\label{c1}`, `\label{t5}`: `IsBicomplexIdempotentMatrix.idem₁_smul`,
  `isBicomplexIdempotentMatrix_idem₁_smul_iff`,
  `isBicomplexIdempotentMatrix_iff_idem₁_smul_and_idem₂_smul`,
  `erratum_thm4_6_idem₁_smul_not_converse`, `not_isBicomplexIdempotentMatrix_iff_idem₁_smul`,
  `IsBicomplexIdempotentMatrix.idem₂_smul`, `isBicomplexIdempotentMatrix_idem₂_smul_iff`,
  `erratum_cor4_7_idem₂_smul_not_converse`, `not_isBicomplexIdempotentMatrix_iff_idem₂_smul`,
  `IsBicomplexIdempotentMatrix.idem₁_smul_add_idem₂_smul`,
  `isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff`,
  `isBicomplexIdempotentMatrix_and_iff_idem_combs`,
  `erratum_thm4_8_idem_comb_not_converse`, `not_isBicomplexIdempotentMatrix_and_iff_idem_comb`.
- `\label{t6}`, `\label{c2}`: `IsBicomplexIdempotentMatrix.idem₁_smul_one_sub`,
  `IsBicomplexIdempotentMatrix.idem₂_smul_one_sub`.

## Formalization notes

1. **`\label{t4}` (`e_1 A`)**: `e_1 A = e_1 A^- + e_2 \cdot 0` characterizes $(A^-)^2 = A^-$ alone
   (`isBicomplexIdempotentMatrix_idem₁_smul_iff`), refuting the stated converse
   (`erratum_thm4_6_idem₁_smul_not_converse`, `not_isBicomplexIdempotentMatrix_iff_idem₁_smul`);
   the exact repair requires both $e_1 A$ and $e_2 A$ idempotent
   (`isBicomplexIdempotentMatrix_iff_idem₁_smul_and_idem₂_smul`).
2. **`\label{c1}` (`e_2 A`)**: Symmetrically, $e_2 A = e_1 \cdot 0 + e_2 A^+$ characterizes
   $(A^+)^2 = A^+$ alone (`isBicomplexIdempotentMatrix_idem₂_smul_iff`), refuting the stated
   converse (`erratum_cor4_7_idem₂_smul_not_converse`,
   `not_isBicomplexIdempotentMatrix_iff_idem₂_smul`).
3. **`\label{t5}` (`e_1 A + e_2 B`)**: Since $e_1 A + e_2 B = e_1 A^- + e_2 B^+$, idempotency
   depends only on $A^-$ and $B^+$ (`isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff`),
   refuting the stated converse (`erratum_thm4_8_idem_comb_not_converse`,
   `not_isBicomplexIdempotentMatrix_and_iff_idem_comb`); the exact repair requires both
   $e_1 A + e_2 B$ and $e_1 B + e_2 A$ idempotent
   (`isBicomplexIdempotentMatrix_and_iff_idem_combs`).
-/

public section

namespace Papers.arxiv_2509_00784

open scoped Papers.arxiv_2509_00784

/-! ### 1. Definitions of $\mathbb{C}_2$-idempotent operators and matrices -/

/-- A $\mathbb{C}$-linear endomorphism $T$ on $\mathbb{C}_2^n$ is a $\mathbb{C}_2$-idempotent
operator if it belongs to the idempotent product subalgebra $L_1^n \times_e L_1^n$ and satisfies
$T^2 = T$. -/
def IsBicomplexIdempotentOp {n : ℕ} (T : Module.End ℂ (Fin n → Multicomplex ℝ 2)) : Prop :=
  T ∈ idemEndSubalgebra n ∧ T ^ 2 = T

/-- Defining equivalence for `IsBicomplexIdempotentOp`. -/
theorem isBicomplexIdempotentOp_def {n : ℕ} (T : Module.End ℂ (Fin n → Multicomplex ℝ 2)) :
    IsBicomplexIdempotentOp T ↔ T ∈ idemEndSubalgebra n ∧ T ^ 2 = T := by
  rfl

/-- Characterization of `IsBicomplexIdempotentOp` via `idemEndSubalgebra` membership and
`IsIdempotentElem`. -/
theorem isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} :
    IsBicomplexIdempotentOp T ↔ T ∈ idemEndSubalgebra n ∧ IsIdempotentElem T := by
  rw [isBicomplexIdempotentOp_def, IsIdempotentElem, sq]

/-- Every $\mathbb{C}_2$-idempotent operator belongs to `idemEndSubalgebra n`. -/
theorem IsBicomplexIdempotentOp.mem_idemEndSubalgebra {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} (hT : IsBicomplexIdempotentOp T) :
    T ∈ idemEndSubalgebra n :=
  hT.1

/-- Every $\mathbb{C}_2$-idempotent operator satisfies $T^2 = T$. -/
theorem IsBicomplexIdempotentOp.sq_eq {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} (hT : IsBicomplexIdempotentOp T) :
    T ^ 2 = T :=
  hT.2

/-- Every $\mathbb{C}_2$-idempotent operator is an idempotent element of
`Module.End ℂ (Fin n → Multicomplex ℝ 2)`. -/
theorem IsBicomplexIdempotentOp.isIdempotentElem {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} (hT : IsBicomplexIdempotentOp T) :
    IsIdempotentElem T :=
  (isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem.mp hT).2

/-- On `idemMap T₁ T₂`, `IsBicomplexIdempotentOp` coincides with `IsIdempotentElem`. -/
@[simp]
theorem isBicomplexIdempotentOp_idemMap_iff_isIdempotentElem {n : ℕ}
    {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexIdempotentOp (idemMap T₁ T₂) ↔ IsIdempotentElem (idemMap T₁ T₂) := by
  rw [isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem,
    and_iff_right (idemMap_mem_idemEndSubalgebra T₁ T₂)]

/-- A square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$ is a $\mathbb{C}_2$-idempotent
matrix if $A^2 = A$. -/
def IsBicomplexIdempotentMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) : Prop :=
  A ^ 2 = A

/-- Defining equivalence for `IsBicomplexIdempotentMatrix`. -/
theorem isBicomplexIdempotentMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) :
    IsBicomplexIdempotentMatrix A ↔ A ^ 2 = A := by
  rfl

/-- `IsBicomplexIdempotentMatrix` is equivalent to `IsIdempotentElem` in the matrix ring. -/
@[simp]
theorem isBicomplexIdempotentMatrix_iff_isIdempotentElem {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix A ↔ IsIdempotentElem A := by
  rw [isBicomplexIdempotentMatrix_def, IsIdempotentElem, sq]

/-- The zero bicomplex matrix is $\mathbb{C}_2$-idempotent. -/
theorem IsBicomplexIdempotentMatrix.zero {n : ℕ} :
    IsBicomplexIdempotentMatrix (0 : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) :=
  isBicomplexIdempotentMatrix_iff_isIdempotentElem.mpr IsIdempotentElem.zero

/-- The identity bicomplex matrix is $\mathbb{C}_2$-idempotent. -/
theorem IsBicomplexIdempotentMatrix.one {n : ℕ} :
    IsBicomplexIdempotentMatrix (1 : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) :=
  isBicomplexIdempotentMatrix_iff_isIdempotentElem.mpr IsIdempotentElem.one

/-! ### 2. Componentwise characterization and algebraic properties of $\mathbb{C}_2$-idempotent
operators -/

/-- An idempotent-product operator $T = e_1 T_1 + e_2 T_2$ is $\mathbb{C}_2$-idempotent if and only
if both complex component operators $T_1$ and $T_2$ are idempotent. -/
theorem isBicomplexIdempotentOp_idemMap_iff {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexIdempotentOp (idemMap T₁ T₂) ↔ IsIdempotentElem T₁ ∧ IsIdempotentElem T₂ := by
  rw [isBicomplexIdempotentOp_idemMap_iff_isIdempotentElem, IsIdempotentElem, idemMap_mul,
    idemMap_eq_iff, IsIdempotentElem, IsIdempotentElem]

/-- The zero operator on $\mathbb{C}_2^n$ is $\mathbb{C}_2$-idempotent. -/
theorem isBicomplexIdempotentOp_zero {n : ℕ} :
    IsBicomplexIdempotentOp (0 : Module.End ℂ (Fin n → Multicomplex ℝ 2)) :=
  isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem.mpr ⟨Subalgebra.zero_mem _, .zero⟩

/-- The identity operator on $\mathbb{C}_2^n$ is $\mathbb{C}_2$-idempotent. -/
theorem isBicomplexIdempotentOp_one {n : ℕ} :
    IsBicomplexIdempotentOp (1 : Module.End ℂ (Fin n → Multicomplex ℝ 2)) :=
  isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem.mpr ⟨Subalgebra.one_mem _, .one⟩

/-- For any $T_1, T_2 \in \mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$, the complement
$1 - (e_1 T_1 + e_2 T_2)$ is $\mathbb{C}_2$-idempotent if and only if $1 - T_1$ and $1 - T_2$ are
idempotent. -/
theorem isBicomplexIdempotentOp_one_sub_iff {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexIdempotentOp (1 - idemMap T₁ T₂) ↔
      IsIdempotentElem (1 - T₁) ∧ IsIdempotentElem (1 - T₂) := by
  rw [← idemMap_one_one, idemMap_sub, isBicomplexIdempotentOp_idemMap_iff]

/-- If $T$ is a $\mathbb{C}_2$-idempotent operator, then its complement $1 - T$ is also a
$\mathbb{C}_2$-idempotent operator. -/
theorem IsBicomplexIdempotentOp.one_sub {n : ℕ}
    {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} (hT : IsBicomplexIdempotentOp T) :
    IsBicomplexIdempotentOp (1 - T) := by
  rw [isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem] at hT ⊢
  exact ⟨Subalgebra.sub_mem _ (Subalgebra.one_mem _) hT.1, hT.2.one_sub⟩

/-- The composition $(e_1 S_1 + e_2 S_2) \circ (e_1 T_1 + e_2 T_2)$ is $\mathbb{C}_2$-idempotent if
and only if $S_1 \circ T_1$ and $S_2 \circ T_2$ are idempotent. -/
theorem isBicomplexIdempotentOp_comp_iff {n : ℕ} {S₁ S₂ T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexIdempotentOp ((idemMap S₁ S₂).comp (idemMap T₁ T₂)) ↔
      IsIdempotentElem (S₁.comp T₁) ∧ IsIdempotentElem (S₂.comp T₂) := by
  rw [idemMap_comp, isBicomplexIdempotentOp_idemMap_iff]

/-- The product of two commuting $\mathbb{C}_2$-idempotent operators is
$\mathbb{C}_2$-idempotent. -/
theorem isBicomplexIdempotentOp_mul_of_comm {n : ℕ}
    {S T : Module.End ℂ (Fin n → Multicomplex ℝ 2)}
    (hS : IsBicomplexIdempotentOp S) (hT : IsBicomplexIdempotentOp T) (hcomm : S * T = T * S) :
    IsBicomplexIdempotentOp (S * T) := by
  rw [isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem] at hS hT ⊢
  refine ⟨Subalgebra.mul_mem _ hS.1 hT.1, ?_⟩
  rw [IsIdempotentElem]
  calc
    (S * T) * (S * T) = S * (T * S) * T := by rw [mul_assoc, mul_assoc, mul_assoc]
    _ = S * (S * T) * T := by rw [← hcomm]
    _ = (S * S) * (T * T) := by rw [mul_assoc, mul_assoc, mul_assoc]
    _ = S * T := by rw [hS.2.eq, hT.2.eq]

/-- The sum $(e_1 S_1 + e_2 S_2) + (e_1 T_1 + e_2 T_2)$ is $\mathbb{C}_2$-idempotent if and only if
$S_1 + T_1$ and $S_2 + T_2$ are idempotent. -/
theorem isBicomplexIdempotentOp_add_iff {n : ℕ} {S₁ S₂ T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    IsBicomplexIdempotentOp (idemMap S₁ S₂ + idemMap T₁ T₂) ↔
      IsIdempotentElem (S₁ + T₁) ∧ IsIdempotentElem (S₂ + T₂) := by
  rw [idemMap_add, isBicomplexIdempotentOp_idemMap_iff]

/-- If $S$ and $T$ are mutually orthogonal $\mathbb{C}_2$-idempotent operators ($S T = 0$ and
$T S = 0$), then $S + T$ is $\mathbb{C}_2$-idempotent. -/
theorem isBicomplexIdempotentOp_add_of_ortho {n : ℕ}
    {S T : Module.End ℂ (Fin n → Multicomplex ℝ 2)}
    (hS : IsBicomplexIdempotentOp S) (hT : IsBicomplexIdempotentOp T)
    (hST : S * T = 0) (hTS : T * S = 0) :
    IsBicomplexIdempotentOp (S + T) := by
  rw [isBicomplexIdempotentOp_iff_mem_and_isIdempotentElem] at hS hT ⊢
  refine ⟨Subalgebra.add_mem _ hS.1 hT.1, ?_⟩
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, hS.2.eq, hT.2.eq, hST, hTS, add_zero, zero_add]

/-- Over $\mathbb{C}_2^n$, the sum $S + T$ of two $\mathbb{C}_2$-idempotent operators $S$ and $T$
is $\mathbb{C}_2$-idempotent if and only if $S$ and $T$ are mutually orthogonal ($S T = 0$ and
$T S = 0$). -/
theorem isBicomplexIdempotentOp_add_iff_ortho {n : ℕ}
    {S T : Module.End ℂ (Fin n → Multicomplex ℝ 2)}
    (hS : IsBicomplexIdempotentOp S) (hT : IsBicomplexIdempotentOp T) :
    IsBicomplexIdempotentOp (S + T) ↔ S * T = 0 ∧ T * S = 0 := by
  refine ⟨fun hST_idem ↦ ?_, fun ⟨hST, hTS⟩ ↦ isBicomplexIdempotentOp_add_of_ortho hS hT hST hTS⟩
  have hsum_idem : (S + T) * (S + T) = S + T := hST_idem.isIdempotentElem.eq
  have hanti : S * T + T * S = 0 := by
    have hexp : S + (S * T + T * S) + T = S + T := by
      calc
        S + (S * T + T * S) + T = S * S + S * T + (T * S + T * T) := by
          rw [hS.isIdempotentElem.eq, hT.isIdempotentElem.eq]
          abel
        _ = (S + T) * (S + T) := by rw [add_mul, mul_add, mul_add]
        _ = S + T := hsum_idem
    have hmid : (S + T) + (S * T + T * S) = (S + T) + 0 := by
      calc
        (S + T) + (S * T + T * S) = S + (S * T + T * S) + T := by abel
        _ = S + T := hexp
        _ = (S + T) + 0 := (add_zero _).symm
    exact add_left_cancel hmid
  have hleft : S * T + S * T * S = 0 := by
    calc
      S * T + S * T * S = S * S * T + S * (T * S) := by
        rw [hS.isIdempotentElem.eq, mul_assoc]
      _ = S * (S * T + T * S) := by rw [mul_assoc, ← mul_add]
      _ = 0 := by rw [hanti, mul_zero]
  have hright : S * T * S + T * S = 0 := by
    calc
      S * T * S + T * S = (S * T) * S + T * (S * S) := by
        rw [hS.isIdempotentElem.eq]
      _ = (S * T + T * S) * S := by rw [← mul_assoc, ← add_mul]
      _ = 0 := by rw [hanti, zero_mul]
  have hcomm : S * T = T * S := by
    calc
      S * T = S * T + (S * T * S + T * S) := by rw [hright, add_zero]
      _ = (S * T + S * T * S) + T * S := by abel
      _ = T * S := by rw [hleft, zero_add]
  have htwo : (2 : ℂ) • (S * T) = 0 := by
    rw [two_smul, ← hanti, hcomm]
  have hST : S * T = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact ⟨hST, hcomm.symm.trans hST⟩

/-! ### 3. Componentwise characterization and basis correspondence for $\mathbb{C}_2$-idempotent
matrices -/

/-- A square bicomplex matrix $A = e_1 A^- + e_2 A^+$ is $\mathbb{C}_2$-idempotent if and only if
both complex component matrices $A^-$ and $A^+$ are idempotent. -/
theorem isBicomplexIdempotentMatrix_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix A ↔
      IsIdempotentElem (matrixMinus A) ∧ IsIdempotentElem (matrixPlus A) := by
  rw [isBicomplexIdempotentMatrix_iff_isIdempotentElem, IsIdempotentElem, matrix_eq_iff,
    matrixMinus_mul, matrixPlus_mul, IsIdempotentElem, IsIdempotentElem]

/-- `idemMatrix A₁ A₂` is an idempotent element in the matrix ring if and only if both $A_1$ and
$A_2$ are idempotent complex matrices. -/
@[simp]
theorem isIdempotentElem_idemMatrix_iff {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} :
    IsIdempotentElem (idemMatrix A₁ A₂) ↔ IsIdempotentElem A₁ ∧ IsIdempotentElem A₂ := by
  rw [← isBicomplexIdempotentMatrix_iff_isIdempotentElem, isBicomplexIdempotentMatrix_iff,
    matrixMinus_idemMatrix, matrixPlus_idemMatrix]

/-- A matrix `idemMatrix A₁ A₂` is $\mathbb{C}_2$-idempotent if and only if both $A_1$ and $A_2$
are idempotent complex matrices. -/
theorem isBicomplexIdempotentMatrix_idemMatrix_iff {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} :
    IsBicomplexIdempotentMatrix (idemMatrix A₁ A₂) ↔ IsIdempotentElem A₁ ∧ IsIdempotentElem A₂ := by
  rw [isBicomplexIdempotentMatrix_iff_isIdempotentElem, isIdempotentElem_idemMatrix_iff]

/-- If $A$ is a $\mathbb{C}_2$-idempotent matrix, then $1 - A$ is also a $\mathbb{C}_2$-idempotent
matrix. -/
theorem IsBicomplexIdempotentMatrix.one_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} (hA : IsBicomplexIdempotentMatrix A) :
    IsBicomplexIdempotentMatrix (1 - A) := by
  rw [isBicomplexIdempotentMatrix_iff_isIdempotentElem] at hA ⊢
  exact hA.one_sub

/-- With respect to any ordered basis `b₁` of $\mathbb{C}^n$, the bicomplex matrix representation
`idemMapToMatrix b₁ b₁ T₁ T₂` is $\mathbb{C}_2$-idempotent if and only if `idemMap T₁ T₂` is a
$\mathbb{C}_2$-idempotent operator. -/
theorem isBicomplexIdempotentMatrix_idemMapToMatrix_iff {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    IsBicomplexIdempotentMatrix (idemMapToMatrix b₁ b₁ T₁ T₂) ↔
      IsBicomplexIdempotentOp (idemMap T₁ T₂) := by
  rw [idemMapToMatrix_def, isBicomplexIdempotentMatrix_idemMatrix_iff,
    isBicomplexIdempotentOp_idemMap_iff]
  let e := LinearMap.toMatrixAlgEquiv b₁
  have h (S : Module.End ℂ (Fin n → ℂ)) :
      IsIdempotentElem (LinearMap.toMatrix b₁ b₁ S) ↔ IsIdempotentElem S := by
    change IsIdempotentElem (e S) ↔ IsIdempotentElem S
    exact ⟨fun hs ↦ by simpa only [AlgEquiv.symm_apply_apply] using hs.map e.symm,
      fun hs ↦ hs.map e⟩
  rw [h T₁, h T₂]

/-- Given an ordered basis `b₁` of $\mathbb{C}^n$ such that `[T₁]_{b₁} = A⁻` and `[T₂]_{b₁} = A⁺`,
the operator `idemMap T₁ T₂` is $\mathbb{C}_2$-idempotent if and only if $A$ is a
$\mathbb{C}_2$-idempotent matrix. -/
theorem isBicomplexIdempotentOp_iff_isBicomplexIdempotentMatrix {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) {T₁ T₂ : Module.End ℂ (Fin n → ℂ)}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)}
    (h₁ : LinearMap.toMatrix b₁ b₁ T₁ = matrixMinus A)
    (h₂ : LinearMap.toMatrix b₁ b₁ T₂ = matrixPlus A) :
    IsBicomplexIdempotentOp (idemMap T₁ T₂) ↔ IsBicomplexIdempotentMatrix A := by
  have hA : idemMapToMatrix b₁ b₁ T₁ T₂ = A := by
    rw [idemMapToMatrix_def, h₁, h₂, idemMatrix_matrixMinus_matrixPlus]
  rw [← isBicomplexIdempotentMatrix_idemMapToMatrix_iff b₁ T₁ T₂, hA]

/-! ### 4. Scalar projections $e_1 A$, $e_2 A$, $e_1 A + e_2 B$: forward implications, sharp
characterizations, and refutations of the converse claims -/

/-- Multiplying a $\mathbb{C}_2$-idempotent matrix $A$ by $e_1$ yields a $\mathbb{C}_2$-idempotent
matrix $e_1 A$. -/
theorem IsBicomplexIdempotentMatrix.idem₁_smul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} (hA : IsBicomplexIdempotentMatrix A) :
    IsBicomplexIdempotentMatrix (idem₁ • A) := by
  rw [idem₁_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff]
  exact ⟨(isBicomplexIdempotentMatrix_iff.mp hA).1, IsIdempotentElem.zero⟩

/-- For any bicomplex matrix $A$, $e_1 A$ is $\mathbb{C}_2$-idempotent if and only if its first
complex component $A^-$ is idempotent. -/
theorem isBicomplexIdempotentMatrix_idem₁_smul_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix (idem₁ • A) ↔ IsIdempotentElem (matrixMinus A) := by
  rw [idem₁_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff,
    and_iff_left IsIdempotentElem.zero]

/-- Multiplying a $\mathbb{C}_2$-idempotent matrix $A$ by $e_2$ yields a $\mathbb{C}_2$-idempotent
matrix $e_2 A$. -/
theorem IsBicomplexIdempotentMatrix.idem₂_smul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} (hA : IsBicomplexIdempotentMatrix A) :
    IsBicomplexIdempotentMatrix (idem₂ • A) := by
  rw [idem₂_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff]
  exact ⟨IsIdempotentElem.zero, (isBicomplexIdempotentMatrix_iff.mp hA).2⟩

/-- For any bicomplex matrix $A$, $e_2 A$ is $\mathbb{C}_2$-idempotent if and only if its second
complex component $A^+$ is idempotent. -/
theorem isBicomplexIdempotentMatrix_idem₂_smul_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix (idem₂ • A) ↔ IsIdempotentElem (matrixPlus A) := by
  rw [idem₂_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff,
    and_iff_right IsIdempotentElem.zero]

/-- Sharp bidirectional repair for the scalar-projection characterizations: a bicomplex matrix $A$
is $\mathbb{C}_2$-idempotent if and only if both $e_1 A$ and $e_2 A$ are $\mathbb{C}_2$-idempotent.
-/
theorem isBicomplexIdempotentMatrix_iff_idem₁_smul_and_idem₂_smul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix A ↔
      IsBicomplexIdempotentMatrix (idem₁ • A) ∧ IsBicomplexIdempotentMatrix (idem₂ • A) := by
  rw [isBicomplexIdempotentMatrix_iff, isBicomplexIdempotentMatrix_idem₁_smul_iff,
    isBicomplexIdempotentMatrix_idem₂_smul_iff]

/-- If $A$ and $B$ are $\mathbb{C}_2$-idempotent matrices, then $e_1 A + e_2 B$ is a
$\mathbb{C}_2$-idempotent matrix. -/
theorem IsBicomplexIdempotentMatrix.idem₁_smul_add_idem₂_smul {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)}
    (hA : IsBicomplexIdempotentMatrix A) (hB : IsBicomplexIdempotentMatrix B) :
    IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B) := by
  rw [idem₁_smul_add_idem₂_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff]
  exact ⟨(isBicomplexIdempotentMatrix_iff.mp hA).1, (isBicomplexIdempotentMatrix_iff.mp hB).2⟩

/-- For any bicomplex matrices $A$ and $B$, the combination $e_1 A + e_2 B$ is
$\mathbb{C}_2$-idempotent if and only if $A^-$ and $B^+$ are idempotent complex matrices. -/
theorem isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B) ↔
      IsIdempotentElem (matrixMinus A) ∧ IsIdempotentElem (matrixPlus B) := by
  rw [idem₁_smul_add_idem₂_smul_matrix, isBicomplexIdempotentMatrix_idemMatrix_iff]

/-- Sharp bidirectional repair for combinations $e_1 A + e_2 B$: both $A$ and $B$ are
$\mathbb{C}_2$-idempotent if and only if both $e_1 A + e_2 B$ and $e_1 B + e_2 A$ are
$\mathbb{C}_2$-idempotent. -/
theorem isBicomplexIdempotentMatrix_and_iff_idem_combs {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} :
    IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B ↔
      IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B) ∧
        IsBicomplexIdempotentMatrix (idem₁ • B + idem₂ • A) := by
  rw [isBicomplexIdempotentMatrix_iff, isBicomplexIdempotentMatrix_iff,
    isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff,
    isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff]
  tauto

/-- Rank-1 coordinate projection $E_{00}$ on $\mathbb{C}^2$. -/
private def projMat₀₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1

/-- Rank-1 coordinate projection $E_{11}$ on $\mathbb{C}^2$. -/
private def projMat₁₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 1 1 1

/-- Strict upper-triangular matrix unit $E_{01}$ on $\mathbb{C}^2$. -/
private def nilpMat₀₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 1

private lemma isIdempotentElem_projMat₀₀ : IsIdempotentElem projMat₀₀ := by
  rw [IsIdempotentElem, projMat₀₀, Matrix.single_mul_single_same, mul_one]

private lemma isIdempotentElem_projMat₁₁ : IsIdempotentElem projMat₁₁ := by
  rw [IsIdempotentElem, projMat₁₁, Matrix.single_mul_single_same, mul_one]

private lemma projMat₀₀_ne_zero : projMat₀₀ ≠ 0 := by
  intro h
  have h00 : projMat₀₀ 0 0 = 0 := by rw [h, Matrix.zero_apply]
  simp [projMat₀₀] at h00

private lemma projMat₀₀_ne_one : projMat₀₀ ≠ 1 := by
  intro h
  have h11 : projMat₀₀ 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := congrFun (congrFun h 1) 1
  simp [projMat₀₀] at h11

private lemma projMat₁₁_ne_zero : projMat₁₁ ≠ 0 := by
  intro h
  have h11 : projMat₁₁ 1 1 = 0 := by rw [h, Matrix.zero_apply]
  simp [projMat₁₁] at h11

private lemma projMat₁₁_ne_one : projMat₁₁ ≠ 1 := by
  intro h
  have h00 : projMat₁₁ 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := congrFun (congrFun h 0) 0
  simp [projMat₁₁] at h00

private lemma projMat₀₀_mul_projMat₁₁ : projMat₀₀ * projMat₁₁ = 0 := by
  rw [projMat₀₀, projMat₁₁, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]

private lemma projMat₁₁_mul_projMat₀₀ : projMat₁₁ * projMat₀₀ = 0 := by
  rw [projMat₁₁, projMat₀₀, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]

private lemma not_isIdempotentElem_nilpMat₀₁ : ¬ IsIdempotentElem nilpMat₀₁ := by
  rw [IsIdempotentElem, nilpMat₀₁, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  intro h
  have h01 : (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1 :=
    congrFun (congrFun h 0) 1
  simp at h01

private lemma not_isIdempotentElem_two_mat {n : ℕ} [NeZero n] :
    ¬ IsIdempotentElem ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [IsIdempotentElem, smul_mul_smul_comm, one_mul]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- Concrete non-degenerate $2 \times 2$ counterexample to the converse of the $e_1 A$
idempotency claim: there exists $A \in \mathbb{C}_2^{2 \times 2}$ with $A \ne 0$, $A \ne 1$, and
$e_1 A \ne 0$ such that $e_1 A$ is $\mathbb{C}_2$-idempotent while $A$ is not
$\mathbb{C}_2$-idempotent. -/
theorem erratum_thm4_6_idem₁_smul_not_converse :
    ∃ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      A ≠ 0 ∧ A ≠ 1 ∧ idem₁ • A ≠ 0 ∧
        IsBicomplexIdempotentMatrix (idem₁ • A) ∧ ¬ IsBicomplexIdempotentMatrix A := by
  refine ⟨idemMatrix projMat₀₀ nilpMat₀₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ne_eq, idemMatrix_eq_zero_iff, not_and_or]
    exact Or.inl projMat₀₀_ne_zero
  · rw [ne_eq, ← idemMatrix_one_one, idemMatrix_eq_iff, not_and_or]
    exact Or.inl projMat₀₀_ne_one
  · rw [ne_eq, idem₁_smul_matrix, matrixMinus_idemMatrix, idemMatrix_eq_zero_iff, not_and_or]
    exact Or.inl projMat₀₀_ne_zero
  · rw [isBicomplexIdempotentMatrix_idem₁_smul_iff, matrixMinus_idemMatrix]
    exact isIdempotentElem_projMat₀₀
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inr not_isIdempotentElem_nilpMat₀₁

/-- For every positive dimension $n$, there exists $A \in \mathbb{C}_2^{n \times n}$ such that
$e_1 A$ is $\mathbb{C}_2$-idempotent while $A$ is not $\mathbb{C}_2$-idempotent. -/
theorem exists_idem₁_smul_idempotent_not_idempotent {n : ℕ} [NeZero n] :
    ∃ A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix (idem₁ • A) ∧ ¬ IsBicomplexIdempotentMatrix A := by
  refine ⟨idemMatrix 1 ((2 : ℂ) • 1), ?_, ?_⟩
  · rw [isBicomplexIdempotentMatrix_idem₁_smul_iff, matrixMinus_idemMatrix]
    exact IsIdempotentElem.one
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inr not_isIdempotentElem_two_mat

/-- Refutation of the converse claim in Theorem 4.6 on $\mathbb{C}_2^{2 \times 2}$: the universal
equivalence `IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₁ • A)` is false. -/
theorem not_isBicomplexIdempotentMatrix_iff_idem₁_smul :
    ¬ (∀ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₁ • A)) := by
  intro h
  obtain ⟨A, _, _, _, h₁, hA⟩ := erratum_thm4_6_idem₁_smul_not_converse
  exact hA ((h A).mpr h₁)

/-- Alias for `not_isBicomplexIdempotentMatrix_iff_idem₁_smul` using ASCII numbering. -/
theorem not_isBicomplexIdempotentMatrix_iff_idem1_smul :
    ¬ (∀ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₁ • A)) :=
  not_isBicomplexIdempotentMatrix_iff_idem₁_smul

/-- Refutation of the converse claim in Theorem 4.6 in every positive dimension $n$: the universal
equivalence `IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₁ • A)` is false. -/
theorem not_forall_isBicomplexIdempotentMatrix_iff_idem₁_smul {n : ℕ} [NeZero n] :
    ¬ (∀ A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₁ • A)) := by
  intro h
  obtain ⟨A, h₁, hA⟩ := exists_idem₁_smul_idempotent_not_idempotent (n := n)
  exact hA ((h A).mpr h₁)

/-- Concrete non-degenerate $2 \times 2$ counterexample to the converse of the $e_2 A$
idempotency claim: there exists $A \in \mathbb{C}_2^{2 \times 2}$ with $A \ne 0$, $A \ne 1$, and
$e_2 A \ne 0$ such that $e_2 A$ is $\mathbb{C}_2$-idempotent while $A$ is not
$\mathbb{C}_2$-idempotent. -/
theorem erratum_cor4_7_idem₂_smul_not_converse :
    ∃ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      A ≠ 0 ∧ A ≠ 1 ∧ idem₂ • A ≠ 0 ∧
        IsBicomplexIdempotentMatrix (idem₂ • A) ∧ ¬ IsBicomplexIdempotentMatrix A := by
  refine ⟨idemMatrix nilpMat₀₁ projMat₀₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ne_eq, idemMatrix_eq_zero_iff, not_and_or]
    exact Or.inr projMat₀₀_ne_zero
  · rw [ne_eq, ← idemMatrix_one_one, idemMatrix_eq_iff, not_and_or]
    exact Or.inr projMat₀₀_ne_one
  · rw [ne_eq, idem₂_smul_matrix, matrixPlus_idemMatrix, idemMatrix_eq_zero_iff, not_and_or]
    exact Or.inr projMat₀₀_ne_zero
  · rw [isBicomplexIdempotentMatrix_idem₂_smul_iff, matrixPlus_idemMatrix]
    exact isIdempotentElem_projMat₀₀
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inl not_isIdempotentElem_nilpMat₀₁

/-- For every positive dimension $n$, there exists $A \in \mathbb{C}_2^{n \times n}$ such that
$e_2 A$ is $\mathbb{C}_2$-idempotent while $A$ is not $\mathbb{C}_2$-idempotent. -/
theorem exists_idem₂_smul_idempotent_not_idempotent {n : ℕ} [NeZero n] :
    ∃ A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix (idem₂ • A) ∧ ¬ IsBicomplexIdempotentMatrix A := by
  refine ⟨idemMatrix ((2 : ℂ) • 1) 1, ?_, ?_⟩
  · rw [isBicomplexIdempotentMatrix_idem₂_smul_iff, matrixPlus_idemMatrix]
    exact IsIdempotentElem.one
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inl not_isIdempotentElem_two_mat

/-- Refutation of the converse claim in Corollary 4.7 on $\mathbb{C}_2^{2 \times 2}$: the universal
equivalence `IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₂ • A)` is false. -/
theorem not_isBicomplexIdempotentMatrix_iff_idem₂_smul :
    ¬ (∀ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₂ • A)) := by
  intro h
  obtain ⟨A, _, _, _, h₂, hA⟩ := erratum_cor4_7_idem₂_smul_not_converse
  exact hA ((h A).mpr h₂)

/-- Alias for `not_isBicomplexIdempotentMatrix_iff_idem₂_smul` using ASCII numbering. -/
theorem not_isBicomplexIdempotentMatrix_iff_idem2_smul :
    ¬ (∀ A : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₂ • A)) :=
  not_isBicomplexIdempotentMatrix_iff_idem₂_smul

/-- Refutation of the converse claim in Corollary 4.7 in every positive dimension $n$: the universal
equivalence `IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₂ • A)` is false. -/
theorem not_forall_isBicomplexIdempotentMatrix_iff_idem₂_smul {n : ℕ} [NeZero n] :
    ¬ (∀ A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix A ↔ IsBicomplexIdempotentMatrix (idem₂ • A)) := by
  intro h
  obtain ⟨A, h₂, hA⟩ := exists_idem₂_smul_idempotent_not_idempotent (n := n)
  exact hA ((h A).mpr h₂)

/-- Concrete non-degenerate $2 \times 2$ counterexample to the converse of the $e_1 A + e_2 B$
idempotency claim: there exist $A, B \in \mathbb{C}_2^{2 \times 2}$ such that $e_1 A + e_2 B$ is
$\mathbb{C}_2$-idempotent while neither $A$ nor $B$ is $\mathbb{C}_2$-idempotent. -/
theorem erratum_thm4_8_idem_comb_not_converse :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B) ∧
        ¬ IsBicomplexIdempotentMatrix A ∧ ¬ IsBicomplexIdempotentMatrix B := by
  refine ⟨idemMatrix projMat₀₀ nilpMat₀₁, idemMatrix nilpMat₀₁ projMat₁₁, ?_, ?_, ?_⟩
  · rw [isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff, matrixMinus_idemMatrix,
      matrixPlus_idemMatrix]
    exact ⟨isIdempotentElem_projMat₀₀, isIdempotentElem_projMat₁₁⟩
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inr not_isIdempotentElem_nilpMat₀₁
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inl not_isIdempotentElem_nilpMat₀₁

/-- For every positive dimension $n$, there exist $A, B \in \mathbb{C}_2^{n \times n}$ such that
$e_1 A + e_2 B$ is $\mathbb{C}_2$-idempotent while neither $A$ nor $B$ is
$\mathbb{C}_2$-idempotent. -/
theorem exists_idem_comb_idempotent_neither_idempotent {n : ℕ} [NeZero n] :
    ∃ A B : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B) ∧
        ¬ IsBicomplexIdempotentMatrix A ∧ ¬ IsBicomplexIdempotentMatrix B := by
  refine ⟨idemMatrix 1 ((2 : ℂ) • 1), idemMatrix ((2 : ℂ) • 1) 1, ?_, ?_, ?_⟩
  · rw [isBicomplexIdempotentMatrix_idem₁_smul_add_idem₂_smul_iff, matrixMinus_idemMatrix,
      matrixPlus_idemMatrix]
    exact ⟨IsIdempotentElem.one, IsIdempotentElem.one⟩
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inr not_isIdempotentElem_two_mat
  · rw [isBicomplexIdempotentMatrix_idemMatrix_iff, not_and_or]
    exact Or.inl not_isIdempotentElem_two_mat

/-- Refutation of the converse claim in Theorem 4.8 on $\mathbb{C}_2^{2 \times 2}$: the universal
equivalence `(IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B) ↔
IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B)` is false. -/
theorem not_isBicomplexIdempotentMatrix_and_iff_idem_comb :
    ¬ (∀ A B : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      (IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B) ↔
        IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B)) := by
  intro h
  obtain ⟨A, B, hcomb, hA, _⟩ := erratum_thm4_8_idem_comb_not_converse
  exact hA ((h A B).mpr hcomb).1

/-- Refutation of the converse claim in Theorem 4.8 in every positive dimension $n$: the universal
equivalence `(IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B) ↔
IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B)` is false. -/
theorem not_forall_isBicomplexIdempotentMatrix_and_iff_idem_comb {n : ℕ} [NeZero n] :
    ¬ (∀ A B : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2),
      (IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B) ↔
        IsBicomplexIdempotentMatrix (idem₁ • A + idem₂ • B)) := by
  intro h
  obtain ⟨A, B, hcomb, hA, _⟩ := exists_idem_comb_idempotent_neither_idempotent (n := n)
  exact hA ((h A B).mpr hcomb).1

/-! ### 5. Projected complements $e_1(I - A)$ and $e_2(I - A)$ -/

/-- If $A$ is a $\mathbb{C}_2$-idempotent matrix, then $e_1 (1 - A)$ is also a
$\mathbb{C}_2$-idempotent matrix. -/
theorem IsBicomplexIdempotentMatrix.idem₁_smul_one_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} (hA : IsBicomplexIdempotentMatrix A) :
    IsBicomplexIdempotentMatrix (idem₁ • (1 - A)) :=
  hA.one_sub.idem₁_smul

/-- If $A$ is a $\mathbb{C}_2$-idempotent matrix, then $e_2 (1 - A)$ is also a
$\mathbb{C}_2$-idempotent matrix. -/
theorem IsBicomplexIdempotentMatrix.idem₂_smul_one_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)} (hA : IsBicomplexIdempotentMatrix A) :
    IsBicomplexIdempotentMatrix (idem₂ • (1 - A)) :=
  hA.one_sub.idem₂_smul

/-! ### 6. Intended-domain non-vacuity witness on $\mathbb{C}_2^2$ and
$\mathbb{C}_2^{2 \times 2}$ -/

/-- Non-degenerate $2 \times 2$ witness on $\mathbb{C}_2^2$: there exist nontrivial
($\ne 0, \ne 1$) mutually orthogonal $\mathbb{C}_2$-idempotent operators $S, T$ with distinct
non-scalar $\mathbb{C}$-projections whose sum $S + T$ and complement $1 - S$ are
$\mathbb{C}_2$-idempotent, and whose standard-basis $2 \times 2$ bicomplex matrices satisfy
`IsBicomplexIdempotentMatrix`, `idem₁_smul_one_sub`, and `idem₂_smul_one_sub`. -/
theorem bicomplex_idempotent_witness :
    ∃ (S T : Module.End ℂ (Fin 2 → Multicomplex ℝ 2))
      (A B : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2)),
      S ≠ 0 ∧ S ≠ 1 ∧ T ≠ 0 ∧ T ≠ 1 ∧ S ≠ T ∧
      S * T = 0 ∧ T * S = 0 ∧
      IsBicomplexIdempotentOp S ∧ IsBicomplexIdempotentOp T ∧
      IsBicomplexIdempotentOp (S + T) ∧ IsBicomplexIdempotentOp (1 - S) ∧
      IsBicomplexIdempotentMatrix A ∧ IsBicomplexIdempotentMatrix B ∧
      IsBicomplexIdempotentMatrix (idem₁ • (1 - A)) ∧
      IsBicomplexIdempotentMatrix (idem₂ • (1 - A)) := by
  let b := Pi.basisFun ℂ (Fin 2)
  let e := LinearMap.toMatrixAlgEquiv b
  let S₁ : Module.End ℂ (Fin 2 → ℂ) := e.symm projMat₀₀
  let S₂ : Module.End ℂ (Fin 2 → ℂ) := e.symm projMat₁₁
  let S := idemMap S₁ S₂
  let T := idemMap S₂ S₁
  let A := idemMapToMatrix b b S₁ S₂
  let B := idemMapToMatrix b b S₂ S₁
  have hS₁_idem : IsIdempotentElem S₁ := isIdempotentElem_projMat₀₀.map e.symm
  have hS₂_idem : IsIdempotentElem S₂ := isIdempotentElem_projMat₁₁.map e.symm
  have hS₁_ne_zero : S₁ ≠ 0 := fun h ↦ projMat₀₀_ne_zero <| by
    simpa [S₁] using congrArg e h
  have hS₁_ne_one : S₁ ≠ 1 := fun h ↦ projMat₀₀_ne_one <| by
    simpa [S₁] using congrArg e h
  have hS₂_ne_zero : S₂ ≠ 0 := fun h ↦ projMat₁₁_ne_zero <| by
    simpa [S₂] using congrArg e h
  have hS₂_ne_one : S₂ ≠ 1 := fun h ↦ projMat₁₁_ne_one <| by
    simpa [S₂] using congrArg e h
  have hS₁_ne_S₂ : S₁ ≠ S₂ := fun h ↦ by
    have hm : projMat₀₀ = projMat₁₁ := by simpa [S₁, S₂] using congrArg e h
    have h00 := congrFun (congrFun hm 0) 0
    simp [projMat₀₀, projMat₁₁] at h00
  have hS₁S₂ : S₁ * S₂ = 0 := by
    dsimp [S₁, S₂]
    rw [← map_mul, projMat₀₀_mul_projMat₁₁, map_zero]
  have hS₂S₁ : S₂ * S₁ = 0 := by
    dsimp [S₁, S₂]
    rw [← map_mul, projMat₁₁_mul_projMat₀₀, map_zero]
  have hS : IsBicomplexIdempotentOp S :=
    isBicomplexIdempotentOp_idemMap_iff.mpr ⟨hS₁_idem, hS₂_idem⟩
  have hT : IsBicomplexIdempotentOp T :=
    isBicomplexIdempotentOp_idemMap_iff.mpr ⟨hS₂_idem, hS₁_idem⟩
  have hST : S * T = 0 := by
    dsimp [S, T]
    rw [idemMap_mul, hS₁S₂, hS₂S₁, idemMap_zero_zero]
  have hTS : T * S = 0 := by
    dsimp [S, T]
    rw [idemMap_mul, hS₂S₁, hS₁S₂, idemMap_zero_zero]
  have hA : IsBicomplexIdempotentMatrix A :=
    (isBicomplexIdempotentMatrix_idemMapToMatrix_iff b S₁ S₂).mpr hS
  have hB : IsBicomplexIdempotentMatrix B :=
    (isBicomplexIdempotentMatrix_idemMapToMatrix_iff b S₂ S₁).mpr hT
  refine ⟨S, T, A, B, ?_, ?_, ?_, ?_, ?_, hST, hTS, hS, hT,
    isBicomplexIdempotentOp_add_of_ortho hS hT hST hTS, hS.one_sub, hA, hB,
    hA.idem₁_smul_one_sub, hA.idem₂_smul_one_sub⟩
  · dsimp [S]; rw [idemMap_eq_zero_iff, not_and_or]; exact Or.inl hS₁_ne_zero
  · dsimp [S]; rw [← idemMap_one_one, idemMap_eq_iff, not_and_or]; exact Or.inl hS₁_ne_one
  · dsimp [T]; rw [idemMap_eq_zero_iff, not_and_or]; exact Or.inl hS₂_ne_zero
  · dsimp [T]; rw [← idemMap_one_one, idemMap_eq_iff, not_and_or]; exact Or.inl hS₂_ne_one
  · dsimp [S, T]; rw [idemMap_eq_iff, not_and_or]; exact Or.inl hS₁_ne_S₂

end Papers.arxiv_2509_00784
