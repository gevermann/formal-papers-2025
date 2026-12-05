module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Lasha Ephremidze, Ronaldo
   García Reyes, Pedro Valdes-Sosa, "Exponential Speedup of the Janashia-Lagvilava Matrix
   Spectral Factorization Algorithm", arXiv:2503.02553v1, https://arxiv.org/abs/2503.02553.
   Original paper copyright © 2025 Ying Wang, Lasha Ephremidze, Ronaldo García Reyes,
   Pedro Valdes-Sosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02553.Defs

/-!
# Laurent Adjoint, Para-Unitary Matrices, and Lemma 1 (`arXiv:2503.02553`)

This module formalizes:
- The Laurent matrix polynomial adjoint $\widetilde{P}(z) = \sum_{n=-n_1}^{n_2} A_n^H z^{-n}$
  (`main.tex:109-123`, Eq. `\label{1.3}`), its ring/involution properties, and its agreement with
  the Hermitian conjugate on the unit circle $|z| = 1$.
- Para-unitary matrix functions (`main.tex:124-128`).
- The block Janashia-Lagvilava system (2.1)–(2.2) (`main.tex:192-213`).
- **Lemma 1** (`main.tex:215-264`, Eqs. `\label{S5}`, `\label{3.3}`, `\label{3.4}`), proving that
  for any two solutions $\mathbf{u}, \mathbf{v}$ of system (2.2),
  $\sum_{i=1}^{m-1} \widetilde{u_i}(z) \cdot v_i(z) + u_m(z) \cdot \widetilde{v_m}(z)$ is a
  constant matrix in $\mathbb{C}^{M \times M}$.
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix LaurentPolynomial Complex

/-! ## Section 2: The Laurent Adjoint $\widetilde{P}$ and Evaluation on $\mathbb{C}$ -/

/-- The scalar Laurent polynomial adjoint mapping
$\sum_n c_n z^n \mapsto \sum_n \overline{c_n} z^{-n}$, constructed as a ring endomorphism of
`LaurentPolynomial ℂ` (`main.tex:110-112`). -/
noncomputable def laurentScalarAdjoint : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (starRingEnd ℂ))
    (unitOfInvertible (LaurentPolynomial.T (-1)))

@[simp]
theorem laurentScalarAdjoint_C (c : ℂ) :
    laurentScalarAdjoint (LaurentPolynomial.C c) = LaurentPolynomial.C (star c) := by
  simp [laurentScalarAdjoint]

private theorem unitOfInvertible_T_neg_one_zpow (n : ℤ) :
    ((unitOfInvertible (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ^ n :
        (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) = LaurentPolynomial.T (-n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-((k : ℤ) + 1))
    rw [← LaurentPolynomial.T_add]
    ring_nf
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul, ih]
    let u : (LaurentPolynomial ℂ)ˣ :=
      unitOfInvertible (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ)
    have hinv : ((u⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
        LaurentPolynomial.T 1 := by
      change ⅟(LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) = LaurentPolynomial.T 1
      simp
    rw [hinv, ← LaurentPolynomial.T_add]
    ring_nf

@[simp]
theorem laurentScalarAdjoint_T (n : ℤ) :
    laurentScalarAdjoint (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  rw [laurentScalarAdjoint, LaurentPolynomial.eval₂_T, unitOfInvertible_T_neg_one_zpow]

@[simp]
theorem coeff_laurentScalarAdjoint (p : LaurentPolynomial ℂ) (n : ℤ) :
    (laurentScalarAdjoint p).coeff n = star (p.coeff (-n)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp [ihp, ihq]
  | C_mul_T k a =>
    rw [map_mul, laurentScalarAdjoint_C, laurentScalarAdjoint_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : -k = n
    · have hk : k = -n := by omega
      simp [hk]
    · have hk : k ≠ -n := by omega
      simp [h, hk]

@[simp]
theorem laurentScalarAdjoint_laurentScalarAdjoint (p : LaurentPolynomial ℂ) :
    laurentScalarAdjoint (laurentScalarAdjoint p) = p := by
  ext n
  simp

/-- The Laurent matrix polynomial adjoint $\widetilde{P}(z) = \sum_n A_n^H z^{-n}$
(`main.tex:109-112`, Eq. `\label{1.3}`). -/
noncomputable def laurentAdjoint {m k : Type*}
    (P : Matrix m k (LaurentPolynomial ℂ)) : Matrix k m (LaurentPolynomial ℂ) :=
  (P.map laurentScalarAdjoint)ᵀ

@[simp]
theorem laurentAdjoint_apply {m k : Type*} (P : Matrix m k (LaurentPolynomial ℂ))
    (i : k) (j : m) :
    laurentAdjoint P i j = laurentScalarAdjoint (P j i) := by
  rfl

@[simp]
theorem laurentCoeff_laurentAdjoint {m k : Type*} (n : ℤ)
    (P : Matrix m k (LaurentPolynomial ℂ)) :
    laurentCoeff n (laurentAdjoint P) = (laurentCoeff (-n) P)ᴴ := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_zero {m k : Type*} :
    laurentAdjoint (0 : Matrix m k (LaurentPolynomial ℂ)) = 0 := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_one {m : Type*} [DecidableEq m] :
    laurentAdjoint (1 : Matrix m m (LaurentPolynomial ℂ)) = 1 := by
  ext i j
  simp only [laurentAdjoint_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

/-- Adjoint additivity $\widetilde{P_1 + P_2} = \widetilde{P_1} + \widetilde{P_2}$
(`main.tex:113`). -/
@[simp]
theorem laurentAdjoint_add {m k : Type*}
    (P₁ P₂ : Matrix m k (LaurentPolynomial ℂ)) :
    laurentAdjoint (P₁ + P₂) = laurentAdjoint P₁ + laurentAdjoint P₂ := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_sub {m k : Type*}
    (P₁ P₂ : Matrix m k (LaurentPolynomial ℂ)) :
    laurentAdjoint (P₁ - P₂) = laurentAdjoint P₁ - laurentAdjoint P₂ := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_sum {ι m k : Type*} (s : Finset ι)
    (f : ι → Matrix m k (LaurentPolynomial ℂ)) :
    laurentAdjoint (∑ x ∈ s, f x) = ∑ x ∈ s, laurentAdjoint (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Adjoint anti-multiplicativity $\widetilde{P_1 P_2} = \widetilde{P_2} \widetilde{P_1}$
(`main.tex:113-114`). -/
@[simp]
theorem laurentAdjoint_mul {m l k : Type*} [Fintype l]
    (P₁ : Matrix m l (LaurentPolynomial ℂ)) (P₂ : Matrix l k (LaurentPolynomial ℂ)) :
    laurentAdjoint (P₁ * P₂) = laurentAdjoint P₂ * laurentAdjoint P₁ := by
  ext i j
  simp [laurentAdjoint, Matrix.mul_apply, mul_comm]

/-- Adjoint involution $\widetilde{\widetilde{P}} = P$ (`main.tex:114`). -/
@[simp]
theorem laurentAdjoint_laurentAdjoint {m k : Type*}
    (P : Matrix m k (LaurentPolynomial ℂ)) :
    laurentAdjoint (laurentAdjoint P) = P := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_laurentMonomial {m k : Type*} (n : ℤ) (A : Matrix m k ℂ) :
    laurentAdjoint (laurentMonomial n A) = laurentMonomial (-n) Aᴴ := by
  ext i j
  simp

@[simp]
theorem laurentAdjoint_laurentConst {m k : Type*} (A : Matrix m k ℂ) :
    laurentAdjoint (laurentConst A) = laurentConst Aᴴ := by
  ext i j
  simp

/-- For a block matrix function $P(z) = [p_{ij}(z)]$, $\widetilde{P}(z) = [\widetilde{p_{ji}}(z)]$
(`main.tex:117-120`). -/
theorem laurentAdjoint_flattenBlock {m n p q : Type*}
    (P : Matrix m n (Matrix p q (LaurentPolynomial ℂ))) :
    laurentAdjoint (flattenBlock P) =
      flattenBlock (Matrix.of fun i j => laurentAdjoint (P j i)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

/-- Equivalence $P \in \mathcal{P}^+(M) \Leftrightarrow \widetilde{P} \in \mathcal{P}^-(M)$
(`main.tex:121`). -/
theorem mem_laurentMinus_laurentAdjoint_iff {M : ℕ} {P : LaurentMatrix M} :
    laurentAdjoint P ∈ laurentMinus M ↔ P ∈ laurentPlus M := by
  simp only [mem_laurentMinus_iff, mem_laurentPlus_iff, laurentCoeff_laurentAdjoint]
  constructor
  · intro h n hn
    have hpos : 0 < -n := by omega
    have h0 := congr_arg Matrix.conjTranspose (h (-n) hpos)
    simpa using h0
  · intro h n hn
    have hneg : -n < 0 := by omega
    simp [h (-n) hneg]

theorem mem_laurentPlus_laurentAdjoint_iff {M : ℕ} {P : LaurentMatrix M} :
    laurentAdjoint P ∈ laurentPlus M ↔ P ∈ laurentMinus M := by
  rw [← mem_laurentMinus_laurentAdjoint_iff, laurentAdjoint_laurentAdjoint]

theorem mem_laurentMinusN_laurentAdjoint_iff {M N : ℕ} {P : LaurentMatrix M} :
    laurentAdjoint P ∈ laurentMinusN M N ↔ P ∈ laurentPlusN M N := by
  simp only [mem_laurentMinusN_iff, mem_laurentPlusN_iff, laurentCoeff_laurentAdjoint]
  constructor
  · intro h n hn
    have hn' : -n < -(N : ℤ) ∨ 0 < -n := by
      rcases hn with h1 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have h0 := congr_arg Matrix.conjTranspose (h (-n) hn')
    simpa using h0
  · intro h n hn
    have hn' : -n < 0 ∨ (N : ℤ) < -n := by
      rcases hn with h1 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    simp [h (-n) hn']

theorem mem_laurentPlusN_laurentAdjoint_iff {M N : ℕ} {P : LaurentMatrix M} :
    laurentAdjoint P ∈ laurentPlusN M N ↔ P ∈ laurentMinusN M N := by
  rw [← mem_laurentMinusN_laurentAdjoint_iff, laurentAdjoint_laurentAdjoint]

/-- Equivalence $P \in \mathcal{P}^+(M) \cap \mathcal{P}^-(M) \Leftrightarrow
P \in \mathbb{C}^{M \times M}$ (`main.tex:121-122`). -/
theorem mem_laurentPlus_inter_laurentMinus_iff {M : ℕ} {P : LaurentMatrix M} :
    P ∈ laurentPlus M ∩ laurentMinus M ↔
      ∃ A : Matrix (Fin M) (Fin M) ℂ, P = laurentConst A := by
  rw [Set.mem_inter_iff, mem_laurentPlus_iff, mem_laurentMinus_iff]
  constructor
  · rintro ⟨hplus, hminus⟩
    refine ⟨laurentCoeff 0 P, ?_⟩
    apply laurentMatrix_ext
    intro n
    rw [laurentCoeff_laurentConst]
    split_ifs with hn
    · subst hn; rfl
    · rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · exact hplus n hlt
      · exact False.elim (hn rfl)
      · exact hminus n hgt
  · rintro ⟨A, rfl⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [laurentCoeff_laurentConst]
      have hne : n ≠ 0 := ne_of_lt hn
      simp [hne]
    · rw [laurentCoeff_laurentConst]
      have hne : n ≠ 0 := ne_of_gt hn
      simp [hne]

/-- For $z \neq 0$, evaluation at $z$ is a ring homomorphism `LaurentPolynomial ℂ →+* ℂ`. -/
noncomputable def laurentScalarEvalRingHom (z : ℂ) (hz : z ≠ 0) :
    LaurentPolynomial ℂ →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)

/-- Evaluates a scalar Laurent polynomial $p(z) = \sum_n c_n z^n$ at $z \in \mathbb{C}$
(returning the constant term $c_0$ at $z = 0$). -/
noncomputable def laurentScalarEval (p : LaurentPolynomial ℂ) (z : ℂ) : ℂ :=
  if hz : z = 0 then p.coeff 0 else laurentScalarEvalRingHom z hz p

theorem laurentScalarEval_eq_eval₂ (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    laurentScalarEval p z = laurentScalarEvalRingHom z hz p := by
  simp [laurentScalarEval, hz]

/-- Evaluates a Laurent matrix polynomial $P(z)$ at $z \in \mathbb{C}$. -/
noncomputable def laurentEval {m k : Type*}
    (P : Matrix m k (LaurentPolynomial ℂ)) (z : ℂ) : Matrix m k ℂ :=
  P.map fun p => laurentScalarEval p z

@[simp]
theorem laurentEval_apply {m k : Type*} (P : Matrix m k (LaurentPolynomial ℂ))
    (z : ℂ) (i : m) (j : k) :
    laurentEval P z i j = laurentScalarEval (P i j) z := by
  rfl

theorem laurentEval_eq_map_ringHom {m k : Type*}
    (P : Matrix m k (LaurentPolynomial ℂ)) {z : ℂ} (hz : z ≠ 0) :
    laurentEval P z = P.map (laurentScalarEvalRingHom z hz) := by
  ext i j
  exact laurentScalarEval_eq_eval₂ (P i j) hz

@[simp]
theorem laurentEval_zero {m k : Type*} (z : ℂ) :
    laurentEval (0 : Matrix m k (LaurentPolynomial ℂ)) z = 0 := by
  ext i j
  by_cases hz : z = 0 <;> simp [laurentEval, laurentScalarEval, hz]

@[simp]
theorem laurentEval_one {m : Type*} [DecidableEq m] {z : ℂ} (hz : z ≠ 0) :
    laurentEval (1 : Matrix m m (LaurentPolynomial ℂ)) z = 1 := by
  rw [laurentEval_eq_map_ringHom 1 hz]
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem laurentEval_add {m k : Type*}
    (P Q : Matrix m k (LaurentPolynomial ℂ)) {z : ℂ} (hz : z ≠ 0) :
    laurentEval (P + Q) z = laurentEval P z + laurentEval Q z := by
  rw [laurentEval_eq_map_ringHom _ hz, laurentEval_eq_map_ringHom P hz,
    laurentEval_eq_map_ringHom Q hz]
  ext i j
  simp

@[simp]
theorem laurentEval_sum {ι m k : Type*} (s : Finset ι)
    (f : ι → Matrix m k (LaurentPolynomial ℂ)) {z : ℂ} (hz : z ≠ 0) :
    laurentEval (∑ x ∈ s, f x) z = ∑ x ∈ s, laurentEval (f x) z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [laurentEval_add _ _ hz, ih]

@[simp]
theorem laurentEval_mul {m l k : Type*} [Fintype l]
    (P : Matrix m l (LaurentPolynomial ℂ)) (Q : Matrix l k (LaurentPolynomial ℂ))
    {z : ℂ} (hz : z ≠ 0) :
    laurentEval (P * Q) z = laurentEval P z * laurentEval Q z := by
  rw [laurentEval_eq_map_ringHom _ hz, laurentEval_eq_map_ringHom P hz,
    laurentEval_eq_map_ringHom Q hz, Matrix.map_mul]

@[simp]
theorem laurentEval_laurentConst {m k : Type*} (A : Matrix m k ℂ) (z : ℂ) :
    laurentEval (laurentConst A) z = A := by
  ext i j
  by_cases hz : z = 0
  · simp [laurentEval, laurentScalarEval, hz]
  · simp [laurentEval, laurentScalarEval, hz, laurentScalarEvalRingHom]

theorem laurentEval_laurentMonomial {m k : Type*} (n : ℤ) (A : Matrix m k ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    laurentEval (laurentMonomial n A) z = (z ^ n) • A := by
  ext a b
  rw [laurentEval_eq_map_ringHom _ hz, Matrix.map_apply, laurentMonomial_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [laurentScalarEvalRingHom, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact mul_comm _ _

theorem det_laurentEval {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m (LaurentPolynomial ℂ)) {z : ℂ} (hz : z ≠ 0) :
    (laurentEval U z).det = laurentScalarEval U.det z := by
  rw [laurentEval_eq_map_ringHom U hz, laurentScalarEval_eq_eval₂ U.det hz]
  exact ((laurentScalarEvalRingHom z hz).map_det U).symm

/-- On the unit circle $|z| = 1$, $\widetilde{P}(z) = (P(z))^H$ (`main.tex:117`). -/
theorem laurentEval_laurentAdjoint_of_norm_eq_one {m k : Type*}
    (P : Matrix m k (LaurentPolynomial ℂ)) {z : ℂ} (hz : ‖z‖ = 1) :
    laurentEval (laurentAdjoint P) z = (laurentEval P z)ᴴ := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hstar_z : star z = z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [inv_mul_cancel₀ hz0]
    change (starRingEnd ℂ) z * z = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  ext i j
  simp only [laurentEval_apply, laurentAdjoint_apply, Matrix.conjTranspose_apply]
  rw [laurentScalarEval_eq_eval₂ _ hz0, laurentScalarEval_eq_eval₂ _ hz0]
  generalize P j i = p
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp [ihp, ihq]
  | C_mul_T n a =>
    simp only [laurentScalarEvalRingHom, map_mul, laurentScalarAdjoint_C,
      laurentScalarAdjoint_T, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      star_mul']
    rw [_root_.zpow_neg, ← _root_.inv_zpow, ← hstar_z]
    simp

/-! ## Section 2: Para-Unitary Matrix Functions -/

/-- A Laurent matrix polynomial $U$ is para-unitary if
$U(z) \widetilde{U}(z) = \widetilde{U}(z) U(z) = I$ for each $z \in \mathbb{C} \setminus \{0\}$
(`main.tex:124-127`). -/
def IsParaUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n (LaurentPolynomial ℂ)) : Prop :=
  ∀ z : ℂ, z ≠ 0 →
    laurentEval U z * laurentEval (laurentAdjoint U) z = 1 ∧
      laurentEval (laurentAdjoint U) z * laurentEval U z = 1

/-- Algebraic ring-level para-unitarity $U \widetilde{U} = \widetilde{U} U = I$ implies
pointwise para-unitarity on $\mathbb{C} \setminus \{0\}$. -/
theorem isParaUnitary_of_mul_laurentAdjoint_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n (LaurentPolynomial ℂ)}
    (h1 : U * laurentAdjoint U = 1) (h2 : laurentAdjoint U * U = 1) :
    IsParaUnitary U := by
  intro z hz
  constructor
  · rw [← laurentEval_mul U (laurentAdjoint U) hz, h1, laurentEval_one hz]
  · rw [← laurentEval_mul (laurentAdjoint U) U hz, h2, laurentEval_one hz]

/-- Every para-unitary matrix function $U(z)$ is a unitary matrix at every point $z$ on the unit
circle $|z| = 1$ (`main.tex:128`). -/
theorem isParaUnitary_unitary_on_circle {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n (LaurentPolynomial ℂ)} (hU : IsParaUnitary U)
    {z : ℂ} (hz : ‖z‖ = 1) :
    laurentEval U z * (laurentEval U z)ᴴ = 1 ∧
      (laurentEval U z)ᴴ * laurentEval U z = 1 := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  rw [← laurentEval_laurentAdjoint_of_norm_eq_one U hz]
  exact hU z hz0

/-! ## Section 4: The Block Janashia-Lagvilava System and Lemma 1 -/

/-- A tuple of $m = k + 1$ block polynomial functions $(u_0, \dots, u_{k-1}, u_{\mathrm{last}})$
with entries in $\mathcal{P}^+_N(M)$ is a solution of the block Janashia-Lagvilava system (2.2)
for given coefficients $\zeta_0, \dots, \zeta_{k-1} \in \mathcal{P}^-_N(M)$ (`main.tex:192-213`,
Eqs. `\label{2.1}`, `\label{2.2}`). -/
structure IsJLSolution (M N k : ℕ)
    (ζ : Fin k → LaurentMatrix M)
    (u : Fin k → LaurentMatrix M)
    (uLast : LaurentMatrix M) : Prop where
  mem_plusN : ∀ i : Fin k, u i ∈ laurentPlusN M N
  last_mem_plusN : uLast ∈ laurentPlusN M N
  first_conds : ∀ i : Fin k, uLast * ζ i - laurentAdjoint (u i) ∈ laurentPlus M
  last_cond : (∑ i : Fin k, ζ i * u i) + laurentAdjoint uLast ∈ laurentPlus M

/-- The bilinear pairing $\sum_{i=1}^{m-1} \widetilde{u_i}(z) \cdot v_i(z) +
u_m(z) \cdot \widetilde{v_m}(z)$ appearing in Equation (S5) of Lemma 1 (`main.tex:226-229`). -/
noncomputable def jlPairing {M k : ℕ}
    (u : Fin k → LaurentMatrix M) (uLast : LaurentMatrix M)
    (v : Fin k → LaurentMatrix M) (vLast : LaurentMatrix M) : LaurentMatrix M :=
  (∑ i : Fin k, laurentAdjoint (u i) * v i) + uLast * laurentAdjoint vLast

/-- The algebraic cancellation identity from the proof of Lemma 1 (`main.tex:233-250`):
$\sum_{i=1}^{m-1} \widetilde{u_i} v_i + u_m \widetilde{v_m} =
u_m (\sum_{i=1}^{m-1} \zeta_i v_i + \widetilde{v_m}) -
\sum_{i=1}^{m-1} (u_m \zeta_i - \widetilde{u_i}) v_i$. -/
theorem jlPairing_eq_sub_sum {M k : ℕ}
    (ζ u v : Fin k → LaurentMatrix M) (uLast vLast : LaurentMatrix M) :
    jlPairing u uLast v vLast =
      uLast * ((∑ i : Fin k, ζ i * v i) + laurentAdjoint vLast) -
        ∑ i : Fin k, (uLast * ζ i - laurentAdjoint (u i)) * v i := by
  have hsum :
      (∑ i : Fin k, (uLast * ζ i - laurentAdjoint (u i)) * v i) =
        (∑ i : Fin k, uLast * (ζ i * v i)) - ∑ i : Fin k, laurentAdjoint (u i) * v i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_mul, mul_assoc]
  rw [mul_add, Finset.mul_sum, hsum, jlPairing]
  abel

/-- Under condition (2.1) ($\zeta_j \in \mathcal{P}^-_N(M)$), the first $m-1$ expressions in (2.2)
for a solution $\mathbf{u}$ actually lie in $\mathcal{P}^+_N(M)$. -/
theorem IsJLSolution.first_conds_mem_plusN {M N k : ℕ}
    {ζ u : Fin k → LaurentMatrix M} {uLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) (i : Fin k) :
    uLast * ζ i - laurentAdjoint (u i) ∈ laurentPlusN M N := by
  refine mem_laurentPlusN_of_mem_laurentPolySet_of_mem_laurentPlus (n₁ := N) ?_ (hu.first_conds i)
  refine sub_mem_laurentPolySet ?_ ?_
  · have h1 : uLast ∈ laurentPolySet M 0 N := by
      rw [mem_laurentPolySet_iff]
      exact mem_laurentPlusN_iff.mp hu.last_mem_plusN
    have h2 : ζ i ∈ laurentPolySet M N 0 := by
      rw [mem_laurentPolySet_iff]
      exact mem_laurentMinusN_iff.mp (hζ i)
    simpa using mul_mem_laurentPolySet h1 h2
  · have hadj : laurentAdjoint (u i) ∈ laurentMinusN M N :=
      mem_laurentMinusN_laurentAdjoint_iff.mpr (hu.mem_plusN i)
    rw [mem_laurentPolySet_iff]
    intro n hn
    apply mem_laurentMinusN_iff.mp hadj n
    rcases hn with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)

/-- Under condition (2.1) ($\zeta_j \in \mathcal{P}^-_N(M)$), the last expression in (2.2)
for a solution $\mathbf{u}$ actually lies in $\mathcal{P}^+_N(M)$. -/
theorem IsJLSolution.last_cond_mem_plusN {M N k : ℕ}
    {ζ u : Fin k → LaurentMatrix M} {uLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) :
    (∑ i : Fin k, ζ i * u i) + laurentAdjoint uLast ∈ laurentPlusN M N := by
  refine mem_laurentPlusN_of_mem_laurentPolySet_of_mem_laurentPlus (n₁ := N) ?_ hu.last_cond
  refine add_mem_laurentPolySet ?_ ?_
  · refine sum_mem_laurentPolySet Finset.univ fun i _ => ?_
    have h1 : ζ i ∈ laurentPolySet M N 0 := by
      rw [mem_laurentPolySet_iff]
      exact mem_laurentMinusN_iff.mp (hζ i)
    have h2 : u i ∈ laurentPolySet M 0 N := by
      rw [mem_laurentPolySet_iff]
      exact mem_laurentPlusN_iff.mp (hu.mem_plusN i)
    simpa using mul_mem_laurentPolySet h1 h2
  · have hadj : laurentAdjoint uLast ∈ laurentMinusN M N :=
      mem_laurentMinusN_laurentAdjoint_iff.mpr hu.last_mem_plusN
    rw [mem_laurentPolySet_iff]
    intro n hn
    apply mem_laurentMinusN_iff.mp hadj n
    rcases hn with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)

/-- Equation (3.3) in the proof of Lemma 1 (`main.tex:248-251`, Eq. `\label{3.3}`):
for any two solutions $\mathbf{u}, \mathbf{v}$ of system (2.2),
$\sum_{i=1}^{m-1} \widetilde{u_i} \cdot v_i + u_m \cdot \widetilde{v_m} \in \mathcal{P}^+(M)$. -/
theorem lemma1_mem_laurentPlus {M N k : ℕ}
    {ζ u v : Fin k → LaurentMatrix M} {uLast vLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) (hv : IsJLSolution M N k ζ v vLast) :
    jlPairing u uLast v vLast ∈ laurentPlus M := by
  rw [jlPairing_eq_sub_sum ζ u v uLast vLast]
  refine sub_mem_laurentPlus ?_ ?_
  · exact mul_mem_laurentPlus
      (laurentPlusN_subset_laurentPlus M N hu.last_mem_plusN)
      (laurentPlusN_subset_laurentPlus M N (hv.last_cond_mem_plusN hζ))
  · refine sum_mem_laurentPlus Finset.univ fun i _ => ?_
    exact mul_mem_laurentPlus
      (laurentPlusN_subset_laurentPlus M N (hu.first_conds_mem_plusN hζ i))
      (laurentPlusN_subset_laurentPlus M N (hv.mem_plusN i))

/-- Adjoint symmetry of the Lemma 1 pairing (`main.tex:252-262`):
$\widetilde{\sum_{i=1}^{m-1} \widetilde{v_i} u_i + v_m \widetilde{u_m}} =
\sum_{i=1}^{m-1} \widetilde{u_i} v_i + u_m \widetilde{v_m}$. -/
@[simp]
theorem laurentAdjoint_jlPairing {M k : ℕ}
    (u : Fin k → LaurentMatrix M) (uLast : LaurentMatrix M)
    (v : Fin k → LaurentMatrix M) (vLast : LaurentMatrix M) :
    laurentAdjoint (jlPairing v vLast u uLast) = jlPairing u uLast v vLast := by
  simp [jlPairing]

/-- Equation (3.4) in the proof of Lemma 1 (`main.tex:259-262`, Eq. `\label{3.4}`):
for any two solutions $\mathbf{u}, \mathbf{v}$ of system (2.2),
$\sum_{i=1}^{m-1} \widetilde{u_i} \cdot v_i + u_m \cdot \widetilde{v_m} \in \mathcal{P}^-(M)$. -/
theorem lemma1_mem_laurentMinus {M N k : ℕ}
    {ζ u v : Fin k → LaurentMatrix M} {uLast vLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) (hv : IsJLSolution M N k ζ v vLast) :
    jlPairing u uLast v vLast ∈ laurentMinus M := by
  rw [← laurentAdjoint_jlPairing u uLast v vLast, mem_laurentMinus_laurentAdjoint_iff]
  exact lemma1_mem_laurentPlus hζ hv hu

/-- **Lemma 1** (`main.tex:215-230`, Eq. `\label{S5}`):
Let $\zeta_j \in \mathcal{P}^-_N(M)$ ($j = 1, \dots, m-1$) and let $\mathbf{u}, \mathbf{v}$ be two
(possibly identical) solutions of system (2.2). Then
$\sum_{i=1}^{m-1} \widetilde{u_i}(z) \cdot v_i(z) + u_m(z) \cdot \widetilde{v_m}(z)$ is a constant
matrix in $\mathbb{C}^{M \times M}$ (equal to its degree-0 coefficient). -/
theorem lemma1_eq_laurentConst {M N k : ℕ}
    {ζ u v : Fin k → LaurentMatrix M} {uLast vLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) (hv : IsJLSolution M N k ζ v vLast) :
    jlPairing u uLast v vLast =
      laurentConst (laurentCoeff 0 (jlPairing u uLast v vLast)) := by
  have hplus := lemma1_mem_laurentPlus hζ hu hv
  have hminus := lemma1_mem_laurentMinus hζ hu hv
  rcases mem_laurentPlus_inter_laurentMinus_iff.mp ⟨hplus, hminus⟩ with ⟨C, hC⟩
  have hC0 : laurentCoeff 0 (jlPairing u uLast v vLast) = C := by
    rw [hC, laurentCoeff_laurentConst]
    simp
  rw [hC0, hC]

/-- **Lemma 1** (existential constant-matrix formulation, `main.tex:215-230`, Eq. `\label{S5}`):
for any two solutions $\mathbf{u}, \mathbf{v}$ of system (2.2) with
$\zeta_j \in \mathcal{P}^-_N(M)$, there exists a constant matrix
$C \in \mathbb{C}^{M \times M}$ such that
$\sum_{i=1}^{m-1} \widetilde{u_i}(z) \cdot v_i(z) + u_m(z) \cdot \widetilde{v_m}(z) = C$
both as a Laurent matrix polynomial and pointwise at every $z \in \mathbb{C} \setminus \{0\}$. -/
theorem lemma1_exists_const {M N k : ℕ}
    {ζ u v : Fin k → LaurentMatrix M} {uLast vLast : LaurentMatrix M}
    (hζ : ∀ j : Fin k, ζ j ∈ laurentMinusN M N)
    (hu : IsJLSolution M N k ζ u uLast) (hv : IsJLSolution M N k ζ v vLast) :
    ∃ C : Matrix (Fin M) (Fin M) ℂ,
      jlPairing u uLast v vLast = laurentConst C ∧
        ∀ z : ℂ, z ≠ 0 →
          (∑ i : Fin k, laurentEval (laurentAdjoint (u i)) z * laurentEval (v i) z) +
              laurentEval uLast z * laurentEval (laurentAdjoint vLast) z = C := by
  refine ⟨laurentCoeff 0 (jlPairing u uLast v vLast),
    lemma1_eq_laurentConst hζ hu hv, fun z hz => ?_⟩
  have heval := congr_arg (fun P => laurentEval P z) (lemma1_eq_laurentConst hζ hu hv)
  rw [laurentEval_laurentConst] at heval
  rw [← heval, jlPairing, laurentEval_add _ _ hz, laurentEval_sum _ _ hz,
    laurentEval_mul _ _ hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laurentEval_mul _ _ hz]

/-- Explicit degree-0 constant-term formula for the Lemma 1 pairing:
$C_0\{\sum_{i=1}^{m-1} \widetilde{u_i} v_i + u_m \widetilde{v_m}\} =
C_0\{u_m\} C_0\{\sum_{i=1}^{m-1} \zeta_i v_i + \widetilde{v_m}\} -
\sum_{i=1}^{m-1} C_0\{u_m \zeta_i - \widetilde{u_i}\} C_0\{v_i\}$. -/
theorem laurentCoeff_zero_jlPairing {M N k : ℕ}
    {ζ u v : Fin k → LaurentMatrix M} {uLast vLast : LaurentMatrix M}
    (hu : IsJLSolution M N k ζ u uLast) (hv : IsJLSolution M N k ζ v vLast) :
    laurentCoeff 0 (jlPairing u uLast v vLast) =
      laurentCoeff 0 uLast *
          laurentCoeff 0 ((∑ i : Fin k, ζ i * v i) + laurentAdjoint vLast) -
        ∑ i : Fin k,
          laurentCoeff 0 (uLast * ζ i - laurentAdjoint (u i)) * laurentCoeff 0 (v i) := by
  rw [jlPairing_eq_sub_sum ζ u v uLast vLast, laurentCoeff_sub, laurentCoeff_sum,
    laurentCoeff_zero_mul_of_mem_laurentPlus
      (laurentPlusN_subset_laurentPlus M N hu.last_mem_plusN) hv.last_cond]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact laurentCoeff_zero_mul_of_mem_laurentPlus (hu.first_conds i)
    (laurentPlusN_subset_laurentPlus M N (hv.mem_plusN i))

/-! ## Section 4: Block Matrix Forms $F(z)$ and $U(z)$ for Theorem 1 -/

/-- The $(k+1) \times (k+1)$ block matrix function $F(z)$ of Equation (S8) (`main.tex:270-277`),
with $I_M$ on the first $k$ diagonal blocks, $\zeta_1(z), \dots, \zeta_k(z)$ in the bottom row,
and $f(z)$ in the bottom-right corner ($m = k + 1$). -/
noncomputable def jlInputBlockMatrix {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) (f : LaurentMatrix M) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (LaurentMatrix M) :=
  Matrix.of fun i j =>
    if _ : i.val < k then
      if i = j then 1 else 0
    else
      if hj : j.val < k then
        ζ ⟨j.val, hj⟩
      else
        f

/-- The $(k+1) \times (k+1)$ block matrix function $U(z)$ of Equation (4.2) (`main.tex:284-294`),
whose first $k$ block rows have entries $u_{ij}(z) \in \mathcal{P}^+_N(M)$ and whose last block
row has entries $\widetilde{u_{mj}}(z)$ ($m = k + 1$). -/
noncomputable def jlParaUnitaryBlockMatrix {M k : ℕ}
    (u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (LaurentMatrix M) :=
  Matrix.of fun i j =>
    if i.val < k then
      u i j
    else
      laurentAdjoint (u i j)

@[simp]
theorem jlParaUnitaryBlockMatrix_castSucc {M k : ℕ}
    (u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M)
    (i : Fin k) (j : Fin (k + 1)) :
    jlParaUnitaryBlockMatrix u i.castSucc j = u i.castSucc j := by
  simp [jlParaUnitaryBlockMatrix, i.isLt]

@[simp]
theorem jlParaUnitaryBlockMatrix_last {M k : ℕ}
    (u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M)
    (j : Fin (k + 1)) :
    jlParaUnitaryBlockMatrix u (Fin.last k) j = laurentAdjoint (u (Fin.last k) j) := by
  simp [jlParaUnitaryBlockMatrix]

/-- Block-level adjoint $\widetilde{B}$ of a block matrix of Laurent polynomials. -/
noncomputable def blockLaurentAdjoint {m n M : ℕ}
    (B : Matrix (Fin m) (Fin n) (LaurentMatrix M)) :
    Matrix (Fin n) (Fin m) (LaurentMatrix M) :=
  Matrix.of fun i j => laurentAdjoint (B j i)

@[simp]
theorem blockLaurentAdjoint_apply {m n M : ℕ}
    (B : Matrix (Fin m) (Fin n) (LaurentMatrix M)) (i : Fin n) (j : Fin m) :
    blockLaurentAdjoint B i j = laurentAdjoint (B j i) := by
  rfl

@[simp]
theorem flattenBlock_blockLaurentAdjoint {m n M : ℕ}
    (B : Matrix (Fin m) (Fin n) (LaurentMatrix M)) :
    flattenBlock (blockLaurentAdjoint B) = laurentAdjoint (flattenBlock B) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

/-- The $(i, j)$ block entry of $\widetilde{U}(z) U(z)$ for $U(z)$ of the form (4.2) is the
Lemma 1 pairing `jlPairing` of columns $i$ and $j$. -/
theorem blockLaurentAdjoint_mul_jlParaUnitaryBlockMatrix_apply {M k : ℕ}
    (u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M)
    (i j : Fin (k + 1)) :
    (blockLaurentAdjoint (jlParaUnitaryBlockMatrix u) * jlParaUnitaryBlockMatrix u) i j =
      jlPairing (fun r : Fin k => u r.castSucc i) (u (Fin.last k) i)
        (fun r : Fin k => u r.castSucc j) (u (Fin.last k) j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blockLaurentAdjoint,
    Matrix.of_apply, jlParaUnitaryBlockMatrix_castSucc, jlParaUnitaryBlockMatrix_last,
    laurentAdjoint_laurentAdjoint, jlPairing]

/-- Top $k$ block rows of $F(z) U(z)$ equal the top $k$ block rows of $U(z)$. -/
theorem jlInputBlockMatrix_mul_castSucc {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) (f : LaurentMatrix M)
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) (LaurentMatrix M))
    (i : Fin k) (j : Fin (k + 1)) :
    (jlInputBlockMatrix ζ f * B) i.castSucc j = B i.castSucc j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · simp [jlInputBlockMatrix, i.isLt]
  · intro r _ hri
    have hne : i.castSucc ≠ r := Ne.symm hri
    simp [jlInputBlockMatrix, i.isLt, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Bottom block row of $F(z) U(z)$ equals
$\sum_{r=1}^{m-1} \zeta_r u_{rj} + f \widetilde{u_{mj}}$. -/
theorem jlInputBlockMatrix_mul_last {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) (f : LaurentMatrix M)
    (u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M)
    (j : Fin (k + 1)) :
    (jlInputBlockMatrix ζ f * jlParaUnitaryBlockMatrix u) (Fin.last k) j =
      (∑ r : Fin k, ζ r * u r.castSucc j) + f * laurentAdjoint (u (Fin.last k) j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [jlInputBlockMatrix, r.isLt]
  · simp [jlInputBlockMatrix]

end Papers.arxiv_2503_02553
