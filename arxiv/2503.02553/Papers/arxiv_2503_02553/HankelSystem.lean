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

public import Papers.arxiv_2503_02553.Lemma1

/-!
# Block-Hankel Linear System and Raw Solutions for Theorem 1 (`arXiv:2503.02553`)

This module formalizes the block-Hankel matrix construction and the linear algebraic system
from the proof of Theorem 1 (`main.tex:342-398`):
- The $(N+1) \times (N+1)$ block-Hankel matrices $\Gamma_j$ (`main.tex:347-354`).
- The correspondence between block-row/column vectors $X_i = (a_{i0}, \dots, a_{iN})$ and
  causal matrix polynomials $x_i^+(z) = \sum_{n=0}^N a_{in} z^n \in \mathcal{P}^+_N(M)$
  (`main.tex:356-367`).
- The block linear algebraic system (`main.tex:368-396`), its unique solvability via the
  Hermitian positive-definite matrix $H = I_{M(N+1)} + \sum_{j=1}^{m-1} \Gamma_j \Gamma_j^H$,
  the resulting $m$ independent solutions $U_{\mathrm{raw}}(z)$ of system (2.2), and the
  positive definiteness of the constant Gram matrix
  $C_{\mathrm{raw}} = \widetilde{U_{\mathrm{raw}}}(z) U_{\mathrm{raw}}(z)$.
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix LaurentPolynomial Complex
open scoped ComplexOrder

/-! ## Section 4: Polynomial Construction from Degree-$N$ Coefficient Tuples -/

/-- Constructs the causal Laurent matrix polynomial $\sum_{n=0}^N a_n z^n \in \mathcal{P}^+_N(M)$
from an $(N+1)$-tuple of $M \times M$ coefficient matrices (`main.tex:356-358`). -/
noncomputable def polyOfCoeffs {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) : LaurentMatrix M :=
  ∑ n : Fin (N + 1), laurentMonomial (n.val : ℤ) (a n)

theorem polyOfCoeffs_mem_laurentPlusN {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) :
    polyOfCoeffs a ∈ laurentPlusN M N := by
  rw [mem_laurentPlusN_iff]
  intro n hn
  rw [polyOfCoeffs, laurentCoeff_sum, Finset.sum_eq_zero]
  intro p _
  rw [laurentCoeff_laurentMonomial]
  have hne : (p.val : ℤ) ≠ n := by
    have hp := p.isLt
    rcases hn with hlt | hgt <;> omega
  simp [hne]

@[simp]
theorem laurentCoeff_polyOfCoeffs_of_lt {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) (l : Fin (N + 1)) :
    laurentCoeff (l.val : ℤ) (polyOfCoeffs a) = a l := by
  rw [polyOfCoeffs, laurentCoeff_sum, Finset.sum_eq_single l]
  · simp
  · intro p _ hpl
    have hne : (p.val : ℤ) ≠ (l.val : ℤ) := by
      intro h
      apply hpl
      ext
      omega
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ l))

@[simp]
theorem laurentCoeff_zero_polyOfCoeffs {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) :
    laurentCoeff 0 (polyOfCoeffs a) = a 0 := by
  have h0 : ((0 : Fin (N + 1)).val : ℤ) = 0 := rfl
  rw [← h0, laurentCoeff_polyOfCoeffs_of_lt]

theorem laurentCoeff_neg_laurentAdjoint_polyOfCoeffs {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) (l : Fin (N + 1)) :
    laurentCoeff (-(l.val : ℤ)) (laurentAdjoint (polyOfCoeffs a)) = (a l)ᴴ := by
  rw [laurentCoeff_laurentAdjoint, neg_neg, laurentCoeff_polyOfCoeffs_of_lt]

/-! ## Section 4: Block-Hankel Matrices $\Gamma_j$ and Negative-Power Convolution -/

/-- The $(N+1) \times (N+1)$ block-Hankel matrix $\Gamma_j$ associated with
$\zeta_j(z) = \sum_{n=0}^N \gamma_{jn} z^{-n} \in \mathcal{P}^-_N(M)$, with $(p, l)$ block entry
$\gamma_{j, p+l}$ when $p + l \le N$ and $0_M$ when $p + l > N$ (`main.tex:344-354`). -/
def blockHankel {M : ℕ} (N : ℕ) (ζ : LaurentMatrix M) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix (Fin M) (Fin M) ℂ) :=
  Matrix.of fun p l =>
    if p.val + l.val ≤ N then
      laurentCoeff (-((p.val + l.val : ℕ) : ℤ)) ζ
    else
      0

@[simp]
theorem blockHankel_apply {M : ℕ} (N : ℕ) (ζ : LaurentMatrix M)
    (p l : Fin (N + 1)) :
    blockHankel N ζ p l =
      if p.val + l.val ≤ N then
        laurentCoeff (-((p.val + l.val : ℕ) : ℤ)) ζ
      else
        0 := by
  rfl

theorem blockHankel_symm {M : ℕ} (N : ℕ) (ζ : LaurentMatrix M)
    (p l : Fin (N + 1)) :
    blockHankel N ζ p l = blockHankel N ζ l p := by
  simp only [blockHankel_apply, add_comm p.val l.val]

/-- The flattened $M(N+1) \times M(N+1)$ matrix representation of $\Gamma_j$. -/
def flatBlockHankel {M : ℕ} (N : ℕ) (ζ : LaurentMatrix M) :
    Matrix (Fin (N + 1) × Fin M) (Fin (N + 1) × Fin M) ℂ :=
  flattenBlock (blockHankel N ζ)

/-- For $\zeta \in \mathcal{P}^-_N(M)$ and $p, l \in \{0, \dots, N\}$, the $(l, p)$ block of
$\Gamma$ equals $C_{-l-p}\{\zeta\}$. -/
theorem blockHankel_eq_laurentCoeff_of_mem_laurentMinusN {M N : ℕ}
    {ζ : LaurentMatrix M} (hζ : ζ ∈ laurentMinusN M N)
    (l p : Fin (N + 1)) :
    blockHankel N ζ l p = laurentCoeff (-(l.val : ℤ) - (p.val : ℤ)) ζ := by
  rw [blockHankel_apply]
  have hcast : (-((l.val + p.val : ℕ) : ℤ)) = -(l.val : ℤ) - (p.val : ℤ) := by
    push_cast
    ring
  split_ifs with hle
  · rw [hcast]
  · symm
    apply mem_laurentMinusN_iff.mp hζ
    exact Or.inl (by omega)

/-- For $\zeta \in \mathcal{P}^-_N(M)$ and $x(z) = \sum_{p=0}^N a_p z^p$, the coefficient of
$z^{-l}$ ($0 \le l \le N$) in $\zeta(z) x(z)$ equals $\sum_{p=0}^N (\Gamma)_{l,p} a_p$
(`main.tex:376-377`). -/
theorem laurentCoeff_neg_mul_polyOfCoeffs {M N : ℕ}
    {ζ : LaurentMatrix M} (hζ : ζ ∈ laurentMinusN M N)
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) (l : Fin (N + 1)) :
    laurentCoeff (-(l.val : ℤ)) (ζ * polyOfCoeffs a) =
      ∑ p : Fin (N + 1), blockHankel N ζ l p * a p := by
  rw [polyOfCoeffs, Finset.mul_sum, laurentCoeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [laurentCoeff_mul_laurentMonomial,
    blockHankel_eq_laurentCoeff_of_mem_laurentMinusN hζ l p]

/-- For $\zeta \in \mathcal{P}^-_N(M)$ and $x_m(z) = \sum_{p=0}^N a_p z^p$, the coefficient of
$z^{-l}$ ($0 \le l \le N$) in $x_m(z) \zeta(z)$ equals $\sum_{p=0}^N a_p (\Gamma)_{p,l}$
(`main.tex:371-375`). -/
theorem laurentCoeff_neg_polyOfCoeffs_mul {M N : ℕ}
    {ζ : LaurentMatrix M} (hζ : ζ ∈ laurentMinusN M N)
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) (l : Fin (N + 1)) :
    laurentCoeff (-(l.val : ℤ)) (polyOfCoeffs a * ζ) =
      ∑ p : Fin (N + 1), a p * blockHankel N ζ p l := by
  rw [polyOfCoeffs, Finset.sum_mul, laurentCoeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [laurentCoeff_laurentMonomial_mul, blockHankel_symm N ζ p l,
    blockHankel_eq_laurentCoeff_of_mem_laurentMinusN hζ l p]

/-! ## Section 4: Block-Column Vector Representation $X_i^{T_b}$ and $X_m^H$ -/

/-- Packs an $(N+1)$-tuple of $M \times M$ matrices into a flattened $M(N+1) \times M$
block-column matrix (`main.tex:359-367`). -/
def mkBlockCol {M N : ℕ} (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  Matrix.of fun pr s => a pr.1 pr.2 s

/-- Extracts the $p$-th $M \times M$ block from an $M(N+1) \times M$ block-column matrix. -/
def blockColEntry {M N : ℕ} (Y : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ)
    (p : Fin (N + 1)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun r s => Y (p, r) s

@[simp]
theorem blockColEntry_mkBlockCol {M N : ℕ}
    (a : Fin (N + 1) → Matrix (Fin M) (Fin M) ℂ) (p : Fin (N + 1)) :
    blockColEntry (mkBlockCol a) p = a p := by
  rfl

@[simp]
theorem mkBlockCol_blockColEntry {M N : ℕ}
    (Y : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) :
    mkBlockCol (blockColEntry Y) = Y := by
  rfl

@[simp]
theorem blockColEntry_zero {M N : ℕ} (p : Fin (N + 1)) :
    blockColEntry (0 : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) p = 0 := by
  rfl

@[simp]
theorem blockColEntry_add {M N : ℕ}
    (Y Z : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) (p : Fin (N + 1)) :
    blockColEntry (Y + Z) p = blockColEntry Y p + blockColEntry Z p := by
  rfl

@[simp]
theorem blockColEntry_sub {M N : ℕ}
    (Y Z : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) (p : Fin (N + 1)) :
    blockColEntry (Y - Z) p = blockColEntry Y p - blockColEntry Z p := by
  rfl

@[simp]
theorem blockColEntry_neg {M N : ℕ}
    (Y : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) (p : Fin (N + 1)) :
    blockColEntry (-Y) p = -blockColEntry Y p := by
  rfl

@[simp]
theorem blockColEntry_sum {ι : Type*} {M N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) (p : Fin (N + 1)) :
    blockColEntry (∑ x ∈ s, f x) p = ∑ x ∈ s, blockColEntry (f x) p := by
  ext r c
  simp [blockColEntry, Matrix.sum_apply]

/-- Block-column multiplication identity for $\Gamma \cdot X^{T_b}$. -/
theorem blockColEntry_flatBlockHankel_mul {M N : ℕ}
    (ζ : LaurentMatrix M) (Y : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ)
    (l : Fin (N + 1)) :
    blockColEntry (flatBlockHankel N ζ * Y) l =
      ∑ p : Fin (N + 1), blockHankel N ζ l p * blockColEntry Y p := by
  ext r s
  simp only [blockColEntry, flatBlockHankel, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, flattenBlock_apply, Matrix.sum_apply]

/-- Block-column multiplication identity for $\Gamma^H \cdot X_m^H = (X_m \cdot \Gamma)^H$. -/
theorem blockColEntry_conjTranspose_flatBlockHankel_mul {M N : ℕ}
    (ζ : LaurentMatrix M) (Z : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ)
    (l : Fin (N + 1)) :
    blockColEntry ((flatBlockHankel N ζ)ᴴ * Z) l =
      (∑ p : Fin (N + 1), (blockColEntry Z p)ᴴ * blockHankel N ζ p l)ᴴ := by
  ext r s
  simp only [blockColEntry, flatBlockHankel, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, flattenBlock_apply,
    Matrix.sum_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- The $p$-th block embedding matrix $E_p \in \mathbb{C}^{M(N+1) \times M}$, whose $p$-th block
is $I_M$ and all other blocks are $0_M$. For $p = 0$, this is $\mathbb{I}^{T_b}$
(`main.tex:383`). -/
def blockEmbed (M N : ℕ) (p : Fin (N + 1)) :
    Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  mkBlockCol fun q => if q = p then 1 else 0

/-- The special block-column matrix $\mathbb{I}^{T_b} = (I_M, 0_M, \dots, 0_M)^{T_b}$
(`main.tex:383`). -/
def blockColI (M N : ℕ) : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  blockEmbed M N 0

@[simp]
theorem blockColEntry_blockEmbed (M N : ℕ) (p q : Fin (N + 1)) :
    blockColEntry (blockEmbed M N p) q = if q = p then 1 else 0 := by
  rfl

@[simp]
theorem blockColEntry_blockColI (M N : ℕ) (q : Fin (N + 1)) :
    blockColEntry (blockColI M N) q = if q = 0 then 1 else 0 := by
  rfl

@[simp]
theorem conjTranspose_blockEmbed_mul (M N : ℕ) (p : Fin (N + 1))
    (Y : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ) :
    (blockEmbed M N p)ᴴ * Y = blockColEntry Y p := by
  ext r s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    blockEmbed, mkBlockCol, Matrix.of_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single r]
    · simp [blockColEntry]
    · intro a _ har
      simp [har]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  · intro q _ hqp
    simp [hqp]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ p))

/-- Resolution of the identity $\sum_{p=0}^N E_p E_p^H = I_{M(N+1)}$. -/
theorem sum_blockEmbed_mul_conjTranspose (M N : ℕ) :
    (∑ p : Fin (N + 1), blockEmbed M N p * (blockEmbed M N p)ᴴ) = 1 := by
  ext ⟨q₁, r₁⟩ ⟨q₂, r₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    blockEmbed, mkBlockCol, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hq : q₁ = q₂
  · subst hq
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single r₁]
      · by_cases hr : r₁ = r₂
        · subst hr; simp
        · have hr' : r₂ ≠ r₁ := Ne.symm hr
          simp [hr, hr']
      · intro a _ har
        have hne : r₁ ≠ a := Ne.symm har
        simp [Matrix.one_apply, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ r₁))
    · intro p _ hpq
      have hne : q₁ ≠ p := Ne.symm hpq
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q₁))
  · have hnot : ¬(q₁ = q₂ ∧ r₁ = r₂) := fun h => hq h.1
    simp only [hnot, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hp1 : q₁ = p
    · subst hp1
      have hp2 : q₂ ≠ q₁ := Ne.symm hq
      simp [hp2]
    · simp [hp1]

/-! ## Section 4: Positive-Definite System Matrix $H$ and Raw Solution Matrix $U_{\mathrm{raw}}$ -/

/-- The Hermitian system matrix $H = I_{M(N+1)} + \sum_{i=1}^{m-1} \Gamma_i \Gamma_i^H$
obtained by eliminating $X_1^{T_b}, \dots, X_{m-1}^{T_b}$ from system (387–395)
(`main.tex:386-396`). -/
def jlSystemMatrix {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    Matrix (Fin (N + 1) × Fin M) (Fin (N + 1) × Fin M) ℂ :=
  1 + ∑ i : Fin k, flatBlockHankel N (ζ i) * (flatBlockHankel N (ζ i))ᴴ

theorem jlSystemMatrix_posDef {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    (jlSystemMatrix N ζ).PosDef := by
  refine Matrix.PosDef.one.add_posSemidef ?_
  refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
  exact Matrix.posSemidef_self_mul_conjTranspose (flatBlockHankel N (ζ i))

theorem jlSystemMatrix_isUnit {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    IsUnit (jlSystemMatrix N ζ) :=
  (jlSystemMatrix_posDef N ζ).isUnit

/-- Right-hand side of the $i$-th equation ($1 \le i \le m-1$) for the $j$-th solution column. -/
def jlRhsFirst (M N k : ℕ) (j : Fin (k + 1)) (i : Fin k) :
    Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  if i.castSucc = j then blockColI M N else 0

/-- Right-hand side of the $m$-th equation for the $j$-th solution column. -/
def jlRhsLast (M N k : ℕ) (j : Fin (k + 1)) :
    Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  if Fin.last k = j then blockColI M N else 0

/-- The solved block-column
$X_{m,j}^H = H^{-1} (\mathrm{rhsLast}_j - \sum_i \Gamma_i \mathrm{rhsFirst}_{j,i})$. -/
noncomputable def jlSolLast {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  (jlSystemMatrix N ζ)⁻¹ *
    (jlRhsLast M N k j - ∑ i : Fin k, flatBlockHankel N (ζ i) * jlRhsFirst M N k j i)

/-- The solved block-column $X_{i,j}^{T_b} = \Gamma_i^H X_{m,j}^H + \mathrm{rhsFirst}_{j,i}$
($1 \le i \le m-1$). -/
noncomputable def jlSolFirst {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) (i : Fin k) : Matrix (Fin (N + 1) × Fin M) (Fin M) ℂ :=
  (flatBlockHankel N (ζ i))ᴴ * jlSolLast N ζ j + jlRhsFirst M N k j i

theorem jlSolFirst_eq_sub {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) (i : Fin k) :
    (flatBlockHankel N (ζ i))ᴴ * jlSolLast N ζ j - jlSolFirst N ζ j i =
      -jlRhsFirst M N k j i := by
  simp [jlSolFirst]

theorem jlSolLast_system_eq {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) :
    (∑ i : Fin k, flatBlockHankel N (ζ i) * jlSolFirst N ζ j i) + jlSolLast N ζ j =
      jlRhsLast M N k j := by
  have hsum :
      (∑ i : Fin k, flatBlockHankel N (ζ i) * jlSolFirst N ζ j i) + jlSolLast N ζ j =
        jlSystemMatrix N ζ * jlSolLast N ζ j +
          ∑ i : Fin k, flatBlockHankel N (ζ i) * jlRhsFirst M N k j i := by
    simp only [jlSolFirst, Matrix.mul_add, Finset.sum_add_distrib, jlSystemMatrix,
      Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.mul_assoc]
    abel
  rw [hsum, jlSolLast, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (jlSystemMatrix_isUnit N ζ)),
    Matrix.one_mul, sub_add_cancel]

/-- The raw $(k+1) \times (k+1)$ array of polynomial entries $u_{ij}(z) \in \mathcal{P}^+_N(M)$
constructed from the block-Hankel linear system (`main.tex:356-396`). -/
noncomputable def jlRawPolys {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (i j : Fin (k + 1)) : LaurentMatrix M :=
  if hi : i.val < k then
    polyOfCoeffs (blockColEntry (jlSolFirst N ζ j ⟨i.val, hi⟩))
  else
    polyOfCoeffs fun p => (blockColEntry (jlSolLast N ζ j) p)ᴴ

@[simp]
theorem jlRawPolys_castSucc {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (i : Fin k) (j : Fin (k + 1)) :
    jlRawPolys N ζ i.castSucc j =
      polyOfCoeffs (blockColEntry (jlSolFirst N ζ j i)) := by
  simp [jlRawPolys, i.isLt]

@[simp]
theorem jlRawPolys_last {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) :
    jlRawPolys N ζ (Fin.last k) j =
      polyOfCoeffs fun p => (blockColEntry (jlSolLast N ζ j) p)ᴴ := by
  simp [jlRawPolys]

theorem jlRawPolys_mem_laurentPlusN {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (i j : Fin (k + 1)) :
    jlRawPolys N ζ i j ∈ laurentPlusN M N := by
  dsimp [jlRawPolys]
  split_ifs <;> exact polyOfCoeffs_mem_laurentPlusN _

/-- For each $i \in \{1, \dots, m-1\}$, the negative- and zero-power coefficients of
$u_{mj} \zeta_i - \widetilde{u_{ij}}$ are given by $-\mathrm{rhsFirst}_{j,i}$. -/
theorem laurentCoeff_neg_jlRawPolys_first {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (j : Fin (k + 1)) (i : Fin k) (l : Fin (N + 1)) :
    laurentCoeff (-(l.val : ℤ))
        (jlRawPolys N ζ (Fin.last k) j * ζ i -
          laurentAdjoint (jlRawPolys N ζ i.castSucc j)) =
      if l = 0 then (if i.castSucc = j then -1 else 0) else 0 := by
  rw [laurentCoeff_sub, jlRawPolys_last, jlRawPolys_castSucc,
    laurentCoeff_neg_polyOfCoeffs_mul (hζ i),
    laurentCoeff_neg_laurentAdjoint_polyOfCoeffs]
  have h1 :
      (∑ p : Fin (N + 1), (blockColEntry (jlSolLast N ζ j) p)ᴴ * blockHankel N (ζ i) p l) -
          (blockColEntry (jlSolFirst N ζ j i) l)ᴴ =
        (blockColEntry
          ((flatBlockHankel N (ζ i))ᴴ * jlSolLast N ζ j - jlSolFirst N ζ j i) l)ᴴ := by
    rw [blockColEntry_sub, Matrix.conjTranspose_sub,
      blockColEntry_conjTranspose_flatBlockHankel_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [h1, jlSolFirst_eq_sub, blockColEntry_neg, jlRhsFirst]
  by_cases hij : i.castSucc = j
  · simp only [hij, ↓reduceIte, blockColEntry_blockColI]
    by_cases hl : l = 0 <;> simp [hl]
  · simp [hij]

/-- The negative- and zero-power coefficients of
$\sum_{i=1}^{m-1} \zeta_i u_{ij} + \widetilde{u_{mj}}$ are given by $\mathrm{rhsLast}_j$. -/
theorem laurentCoeff_neg_jlRawPolys_last {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (j : Fin (k + 1)) (l : Fin (N + 1)) :
    laurentCoeff (-(l.val : ℤ))
        ((∑ i : Fin k, ζ i * jlRawPolys N ζ i.castSucc j) +
          laurentAdjoint (jlRawPolys N ζ (Fin.last k) j)) =
      if l = 0 then (if Fin.last k = j then 1 else 0) else 0 := by
  rw [laurentCoeff_add, laurentCoeff_sum, jlRawPolys_last,
    laurentCoeff_neg_laurentAdjoint_polyOfCoeffs, Matrix.conjTranspose_conjTranspose]
  have hsum :
      (∑ i : Fin k, laurentCoeff (-(l.val : ℤ)) (ζ i * jlRawPolys N ζ i.castSucc j)) +
          blockColEntry (jlSolLast N ζ j) l =
        blockColEntry
          ((∑ i : Fin k, flatBlockHankel N (ζ i) * jlSolFirst N ζ j i) +
            jlSolLast N ζ j) l := by
    rw [blockColEntry_add, blockColEntry_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jlRawPolys_castSucc, laurentCoeff_neg_mul_polyOfCoeffs (hζ i),
      blockColEntry_flatBlockHankel_mul]
  rw [hsum, jlSolLast_system_eq, jlRhsLast]
  by_cases hj : Fin.last k = j
  · simp [hj]
  · simp [hj]

/-- Every column $j \in \{1, \dots, m\}$ of the raw polynomial array `jlRawPolys N ζ` is a
solution of the block Janashia-Lagvilava system (2.2) (`main.tex:342-396`). -/
theorem jlRawPolys_isJLSolution {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (j : Fin (k + 1)) :
    IsJLSolution M N k ζ (fun i => jlRawPolys N ζ i.castSucc j)
      (jlRawPolys N ζ (Fin.last k) j) where
  mem_plusN := fun i => jlRawPolys_mem_laurentPlusN N ζ i.castSucc j
  last_mem_plusN := jlRawPolys_mem_laurentPlusN N ζ (Fin.last k) j
  first_conds := by
    intro i
    rw [mem_laurentPlus_iff]
    intro n hn
    by_cases hle : -(N : ℤ) ≤ n
    · have hl_lt : (-n).toNat < N + 1 := by omega
      let l : Fin (N + 1) := ⟨(-n).toNat, hl_lt⟩
      have hnl : n = -(l.val : ℤ) := by
        dsimp [l]
        omega
      have hl0 : l ≠ 0 := by
        intro h0
        have : l.val = 0 := congr_arg Fin.val h0
        dsimp [l] at this
        omega
      rw [hnl, laurentCoeff_neg_jlRawPolys_first N hζ j i l]
      simp [hl0]
    · have hpoly :
          jlRawPolys N ζ (Fin.last k) j * ζ i -
            laurentAdjoint (jlRawPolys N ζ i.castSucc j) ∈ laurentPolySet M N N := by
        refine sub_mem_laurentPolySet ?_ ?_
        · have h1 : jlRawPolys N ζ (Fin.last k) j ∈ laurentPolySet M 0 N := by
            rw [mem_laurentPolySet_iff]
            exact mem_laurentPlusN_iff.mp (jlRawPolys_mem_laurentPlusN N ζ (Fin.last k) j)
          have h2 : ζ i ∈ laurentPolySet M N 0 := by
            rw [mem_laurentPolySet_iff]
            exact mem_laurentMinusN_iff.mp (hζ i)
          simpa using mul_mem_laurentPolySet h1 h2
        · have hadj : laurentAdjoint (jlRawPolys N ζ i.castSucc j) ∈ laurentMinusN M N :=
            mem_laurentMinusN_laurentAdjoint_iff.mpr
              (jlRawPolys_mem_laurentPlusN N ζ i.castSucc j)
          rw [mem_laurentPolySet_iff]
          intro m hm
          apply mem_laurentMinusN_iff.mp hadj m
          rcases hm with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by omega)
      exact mem_laurentPolySet_iff.mp hpoly n (Or.inl (by omega))
  last_cond := by
    rw [mem_laurentPlus_iff]
    intro n hn
    by_cases hle : -(N : ℤ) ≤ n
    · have hl_lt : (-n).toNat < N + 1 := by omega
      let l : Fin (N + 1) := ⟨(-n).toNat, hl_lt⟩
      have hnl : n = -(l.val : ℤ) := by
        dsimp [l]
        omega
      have hl0 : l ≠ 0 := by
        intro h0
        have : l.val = 0 := congr_arg Fin.val h0
        dsimp [l] at this
        omega
      rw [hnl, laurentCoeff_neg_jlRawPolys_last N hζ j l]
      simp [hl0]
    · have hpoly :
          (∑ i : Fin k, ζ i * jlRawPolys N ζ i.castSucc j) +
            laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) ∈ laurentPolySet M N N := by
        refine add_mem_laurentPolySet ?_ ?_
        · refine sum_mem_laurentPolySet Finset.univ fun i _ => ?_
          have h1 : ζ i ∈ laurentPolySet M N 0 := by
            rw [mem_laurentPolySet_iff]
            exact mem_laurentMinusN_iff.mp (hζ i)
          have h2 : jlRawPolys N ζ i.castSucc j ∈ laurentPolySet M 0 N := by
            rw [mem_laurentPolySet_iff]
            exact mem_laurentPlusN_iff.mp (jlRawPolys_mem_laurentPlusN N ζ i.castSucc j)
          simpa using mul_mem_laurentPolySet h1 h2
        · have hadj : laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) ∈ laurentMinusN M N :=
            mem_laurentMinusN_laurentAdjoint_iff.mpr
              (jlRawPolys_mem_laurentPlusN N ζ (Fin.last k) j)
          rw [mem_laurentPolySet_iff]
          intro m hm
          apply mem_laurentMinusN_iff.mp hadj m
          rcases hm with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by omega)
      exact mem_laurentPolySet_iff.mp hpoly n (Or.inl (by omega))

/-! ## Section 4: The Constant Gram Matrix $C_{\mathrm{raw}}$ -/

/-- The unnormalized $(k+1) \times (k+1)$ block matrix $U_{\mathrm{raw}}(z)$ of shape (4.2)
formed by the $m = k + 1$ independent solutions of system (387–395). -/
noncomputable def jlRawBlockMatrix {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (LaurentMatrix M) :=
  jlParaUnitaryBlockMatrix (jlRawPolys N ζ)

@[simp]
theorem jlRawBlockMatrix_castSucc {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (i : Fin k) (j : Fin (k + 1)) :
    jlRawBlockMatrix N ζ i.castSucc j = jlRawPolys N ζ i.castSucc j := by
  simp [jlRawBlockMatrix]

@[simp]
theorem jlRawBlockMatrix_last {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (j : Fin (k + 1)) :
    jlRawBlockMatrix N ζ (Fin.last k) j =
      laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) := by
  simp [jlRawBlockMatrix]

/-- The constant block matrix
$C_{\mathrm{raw}} = C_0\{\widetilde{U_{\mathrm{raw}}} U_{\mathrm{raw}}\}$
guaranteed to equal $\widetilde{U_{\mathrm{raw}}}(z) U_{\mathrm{raw}}(z)$ by Lemma 1. -/
noncomputable def jlRawGram {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Matrix (Fin M) (Fin M) ℂ) :=
  Matrix.of fun r j =>
    laurentCoeff 0
      (jlPairing (fun i => jlRawPolys N ζ i.castSucc r) (jlRawPolys N ζ (Fin.last k) r)
        (fun i => jlRawPolys N ζ i.castSucc j) (jlRawPolys N ζ (Fin.last k) j))

/-- By Lemma 1, the $(r, j)$ block of $\widetilde{U_{\mathrm{raw}}}(z) U_{\mathrm{raw}}(z)$ equals
the constant matrix `jlRawGram N ζ r j`. -/
theorem blockLaurentAdjoint_mul_jlRawBlockMatrix_apply {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (r j : Fin (k + 1)) :
    (blockLaurentAdjoint (jlRawBlockMatrix N ζ) * jlRawBlockMatrix N ζ) r j =
      laurentConst (jlRawGram N ζ r j) := by
  rw [jlRawBlockMatrix, blockLaurentAdjoint_mul_jlParaUnitaryBlockMatrix_apply,
    lemma1_eq_laurentConst hζ (jlRawPolys_isJLSolution N hζ r) (jlRawPolys_isJLSolution N hζ j)]
  rfl

theorem sum_laurentAdjoint_jlRawBlockMatrix_mul {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (r j : Fin (k + 1)) :
    (∑ i : Fin (k + 1),
        laurentAdjoint (jlRawBlockMatrix N ζ i r) * jlRawBlockMatrix N ζ i j) =
      laurentConst (jlRawGram N ζ r j) := by
  have h := blockLaurentAdjoint_mul_jlRawBlockMatrix_apply N hζ r j
  simpa only [Matrix.mul_apply, blockLaurentAdjoint_apply] using h

/-- Hermitian symmetry of the block entries of `jlRawGram N ζ`:
$(C_{\mathrm{raw}})_{j,r}^H = (C_{\mathrm{raw}})_{r,j}$. -/
theorem conjTranspose_jlRawGram_apply {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M)
    (r j : Fin (k + 1)) :
    (jlRawGram N ζ j r)ᴴ = jlRawGram N ζ r j := by
  dsimp [jlRawGram]
  have h := laurentCoeff_laurentAdjoint 0
    (jlPairing (fun i => jlRawPolys N ζ i.castSucc j) (jlRawPolys N ζ (Fin.last k) j)
      (fun i => jlRawPolys N ζ i.castSucc r) (jlRawPolys N ζ (Fin.last k) r))
  simp only [neg_zero, laurentAdjoint_jlPairing] at h
  exact h.symm

/-- Explicit evaluation of `jlRawGram N ζ r j` via the degree-0 pairing formula. -/
theorem jlRawGram_apply_eq {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (r j : Fin (k + 1)) :
    jlRawGram N ζ r j =
      laurentCoeff 0 (jlRawPolys N ζ (Fin.last k) r) *
          (if Fin.last k = j then 1 else 0) -
        ∑ i : Fin k,
          (if i.castSucc = r then -1 else 0) *
            laurentCoeff 0 (jlRawPolys N ζ i.castSucc j) := by
  dsimp [jlRawGram]
  rw [laurentCoeff_zero_jlPairing (jlRawPolys_isJLSolution N hζ r)
    (jlRawPolys_isJLSolution N hζ j)]
  have h0 : -((0 : Fin (N + 1)).val : ℤ) = 0 := rfl
  congr 1
  · congr 1
    rw [← h0, laurentCoeff_neg_jlRawPolys_last N hζ j 0]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← h0, laurentCoeff_neg_jlRawPolys_first N hζ r i 0]
    simp

/-- Top-left $k \times k$ blocks of `jlRawGram N ζ` equal the constant terms
$C_0\{u_{i,j}\}$ ($1 \le i, j \le m-1$). -/
@[simp]
theorem jlRawGram_castSucc_castSucc {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i j : Fin k) :
    jlRawGram N ζ i.castSucc j.castSucc =
      laurentCoeff 0 (jlRawPolys N ζ i.castSucc j.castSucc) := by
  rw [jlRawGram_apply_eq N hζ]
  have hlast : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp only [hlast, ↓reduceIte, mul_zero, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro s _ hsi
    have hne : s.castSucc ≠ i.castSucc := fun h => hsi (Fin.castSucc_inj.mp h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- Bottom-left off-diagonal blocks of `jlRawGram N ζ` vanish:
$(C_{\mathrm{raw}})_{m, j} = 0_M$ for $1 \le j \le m-1$. -/
@[simp]
theorem jlRawGram_last_castSucc {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (j : Fin k) :
    jlRawGram N ζ (Fin.last k) j.castSucc = 0 := by
  rw [jlRawGram_apply_eq N hζ]
  have hlast : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp only [hlast, ↓reduceIte, mul_zero, sub_eq_zero]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
  simp [hne]

/-- Top-right off-diagonal blocks of `jlRawGram N ζ` vanish by Hermitian symmetry:
$(C_{\mathrm{raw}})_{i, m} = 0_M$ for $1 \le i \le m-1$. -/
@[simp]
theorem jlRawGram_castSucc_last {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i : Fin k) :
    jlRawGram N ζ i.castSucc (Fin.last k) = 0 := by
  rw [← conjTranspose_jlRawGram_apply, jlRawGram_last_castSucc N hζ,
    Matrix.conjTranspose_zero]

/-- Bottom-right block of `jlRawGram N ζ` equals $C_0\{u_{m,m}\}$. -/
@[simp]
theorem jlRawGram_last_last {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    jlRawGram N ζ (Fin.last k) (Fin.last k) =
      laurentCoeff 0 (jlRawPolys N ζ (Fin.last k) (Fin.last k)) := by
  rw [jlRawGram_apply_eq N hζ]
  simp only [↓reduceIte, mul_one]
  have hsum :
      (∑ i : Fin k,
        (if i.castSucc = Fin.last k then (-1 : Matrix (Fin M) (Fin M) ℂ) else 0) *
          laurentCoeff 0 (jlRawPolys N ζ i.castSucc (Fin.last k))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
    simp [hne]
  rw [hsum, sub_zero]

end Papers.arxiv_2503_02553
