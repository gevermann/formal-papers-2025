module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25948.SpectralTheorem

/-!
# Tridiagonal Self-Adjoint Matrix-Module Operators

Formalization of Proposition `\label{pr:3TR-selfadjoint}` in Section 3
(*Algebraic interpretation for MVOPs*) of Labriet–Morey–Vinet,
*Algebraic interpretation of discrete families of matrix valued orthogonal polynomials*
(`arXiv:2510.25948v2`):

1. Finite-rank and countable-rank tridiagonal forms (`IsMatTridiagonalFin`,
   `IsMatTridiagonalNat`, `IsRawTridiagonalFin`, `IsRawTridiagonalNat`).
2. Forward and converse characterization of self-adjoint tridiagonal operators on orthonormal
   $M_n(\mathbb{C})$-bases (`isMatSelfAdjoint_of_tridiagonalFin`,
   `isMatSelfAdjoint_of_tridiagonalNat`, `tridiagonalFin_of_isMatSelfAdjoint`,
   `tridiagonalNat_of_isMatSelfAdjoint`).
3. Concrete $2 \times 2$ counterexample `exists_isMatOrthogonal_tridiagonal_counterexample` showing
   that both directions fail as stated when $(e_k)$ is merely orthogonal rather than orthonormal.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

section TridiagonalOperators

/-- Tridiagonal action of `P` on a finite family `e : Fin (N + 1) → M` in the form
`P (e k) = A_{k+1}^ᴴ • e_{k+1} + B_k • e_k + A_k • e_{k-1}`. -/
def IsMatTridiagonalFin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) (e : Fin (N + 1) → M)
    (A B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : Fin (N + 1),
    P (e k) =
      (if hk : k.1 + 1 ≤ N then (A ⟨k.1 + 1, by omega⟩)ᴴ • e ⟨k.1 + 1, by omega⟩ else 0) +
      B k • e k +
      (if hk0 : 0 < k.1 then A k • e ⟨k.1 - 1, by omega⟩ else 0)

/-- Tridiagonal action of `P` on a countable family `e : ℕ → M` in the form
`P (e k) = A_{k+1}^ᴴ • e_{k+1} + B_k • e_k + A_k • e_{k-1}`. -/
def IsMatTridiagonalNat {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) (e : ℕ → M)
    (A B : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : ℕ,
    P (e k) =
      (A (k + 1))ᴴ • e (k + 1) + B k • e k +
      (if 0 < k then A k • e (k - 1) else 0)

/-- Raw finite-rank tridiagonal action `P (e k) = C₊ k • e_{k+1} + D k • e_k + C₋ k • e_{k-1}`
without adjoint constraints on the coefficients. -/
def IsRawTridiagonalFin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) (e : Fin (N + 1) → M)
    (Cplus D Cminus : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : Fin (N + 1),
    P (e k) =
      (if hk : k.1 + 1 ≤ N then Cplus k • e ⟨k.1 + 1, by omega⟩ else 0) +
      D k • e k +
      (if hk0 : 0 < k.1 then Cminus k • e ⟨k.1 - 1, by omega⟩ else 0)

/-- Raw countable-rank tridiagonal action `P (e k) = C₊ k • e_{k+1} + D k • e_k + C₋ k • e_{k-1}`
without adjoint constraints on the coefficients. -/
def IsRawTridiagonalNat {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) (e : ℕ → M)
    (Cplus D Cminus : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : ℕ,
    P (e k) = Cplus k • e (k + 1) + D k • e k + (if 0 < k then Cminus k • e (k - 1) else 0)

private theorem isMatSelfAdjoint_of_basis_eq {n : ℕ} {M ι : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) M)
    (P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M)
    (hbasis : ∀ k l : ι,
      matInner (n := n) (P (e k)) (e l) = matInner (n := n) (e k) (P (e l))) :
    IsMatSelfAdjoint (n := n) P := by
  classical
  intro x y
  have hx := e.linearCombination_repr x
  have hy := e.linearCombination_repr y
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx hy
  rw [← hx, ← hy]
  simp only [map_sum, LinearMap.map_smul, matInner_sum_left, matInner_sum_right,
    smul_matInner, matInner_smul_right]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * _) ?_
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hbasis k l]

/-- Forward direction of Proposition `\label{pr:3TR-selfadjoint}` (finite rank): if `e` is an
orthonormal $M_n(\mathbb{C})$-basis and `P` has the form `IsMatTridiagonalFin P e A B` with
`B k = (B k)^ᴴ`, then `P` is self-adjoint. -/
theorem isMatSelfAdjoint_of_tridiagonalFin {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) M)
    (he : IsMatOrthonormal (n := n) e)
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M}
    {A B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ}
    (htrid : IsMatTridiagonalFin P e A B) (hB : ∀ k, B k = (B k)ᴴ) :
    IsMatSelfAdjoint (n := n) P := by
  have he' := (isMatOrthonormal_iff (n := n) e).mp he
  refine isMatSelfAdjoint_of_basis_eq e P fun k l ↦ ?_
  rw [htrid k, htrid l]
  simp only [add_matInner, matInner_add_right]
  have h1 : matInner (n := n) (if hk : k.1 + 1 ≤ N then (A ⟨k.1 + 1, by omega⟩)ᴴ •
      e ⟨k.1 + 1, by omega⟩ else 0) (e l) =
      if hk : k.1 + 1 ≤ N then if k.1 + 1 = l.1 then (A l)ᴴ else 0 else 0 := by
    split_ifs with hk hkl
    · have heq : (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) = l := Fin.ext hkl
      rw [smul_matInner, heq, he' l l]; simp
    · have hne : (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) ≠ l :=
        fun h ↦ hkl (congrArg Fin.val h)
      rw [smul_matInner, he' _ l]
      simp [hne]
    · simp
  have h2 : matInner (n := n) (B k • e k) (e l) = if k = l then B k else 0 := by
    rw [smul_matInner, he' k l]
    split_ifs <;> simp
  have h3 : matInner (n := n) (if hk0 : 0 < k.1 then A k • e ⟨k.1 - 1, by omega⟩ else 0) (e l) =
      if hk0 : 0 < k.1 then if k.1 - 1 = l.1 then A k else 0 else 0 := by
    split_ifs with hk0 hkl
    · have heq : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) = l := Fin.ext hkl
      rw [smul_matInner, heq, he' l l]; simp
    · have hne : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) ≠ l :=
        fun h ↦ hkl (congrArg Fin.val h)
      rw [smul_matInner, he' _ l]
      simp [hne]
    · simp
  have r1 : matInner (n := n) (e k) (if hl : l.1 + 1 ≤ N then (A ⟨l.1 + 1, by omega⟩)ᴴ •
      e ⟨l.1 + 1, by omega⟩ else 0) =
      if hl : l.1 + 1 ≤ N then if k.1 = l.1 + 1 then A k else 0 else 0 := by
    split_ifs with hl hkl
    · have heq : (⟨l.1 + 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext hkl.symm
      rw [matInner_smul_right, heq, he' k k]; simp
    · have hne : k ≠ (⟨l.1 + 1, by omega⟩ : Fin (N + 1)) :=
        fun h ↦ hkl (congrArg Fin.val h)
      rw [matInner_smul_right, he' k _]
      simp [hne]
    · simp
  have r2 : matInner (n := n) (e k) (B l • e l) = if k = l then B k else 0 := by
    rw [matInner_smul_right, he' k l]
    split_ifs with hkl
    · subst hkl; simp [← hB k]
    · simp
  have r3 : matInner (n := n) (e k) (if hl0 : 0 < l.1 then A l • e ⟨l.1 - 1, by omega⟩ else 0) =
      if hl0 : 0 < l.1 then if k.1 = l.1 - 1 then (A l)ᴴ else 0 else 0 := by
    split_ifs with hl0 hkl
    · have heq : (⟨l.1 - 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext hkl.symm
      rw [matInner_smul_right, heq, he' k k]; simp
    · have hne : k ≠ (⟨l.1 - 1, by omega⟩ : Fin (N + 1)) :=
        fun h ↦ hkl (congrArg Fin.val h)
      rw [matInner_smul_right, he' k _]
      simp [hne]
    · simp
  rw [h1, h2, h3, r1, r2, r3]
  by_cases hkl1 : k.1 + 1 = l.1 <;> by_cases hkl2 : k = l <;> by_cases hlk1 : l.1 + 1 = k.1
  all_goals try exfalso; omega
  all_goals
    simp only [hkl1, hkl2, hlk1, ↓reduceIte]
    split_ifs with c1 c2 c3 c4 c5 c6
    all_goals try (exfalso; omega)
    all_goals simp

/-- Forward direction of Proposition `\label{pr:3TR-selfadjoint}` (countable rank). -/
theorem isMatSelfAdjoint_of_tridiagonalNat {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) M)
    (he : IsMatOrthonormal (n := n) e)
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M}
    {A B : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (htrid : IsMatTridiagonalNat P e A B) (hB : ∀ k, B k = (B k)ᴴ) :
    IsMatSelfAdjoint (n := n) P := by
  have he' := (isMatOrthonormal_iff (n := n) e).mp he
  refine isMatSelfAdjoint_of_basis_eq e P fun k l ↦ ?_
  rw [htrid k, htrid l]
  simp only [add_matInner, matInner_add_right, smul_matInner, matInner_smul_right]
  have ha1 : matInner (n := n) (if 0 < k then A k • e (k - 1) else 0) (e l) =
      if 0 < k then if k - 1 = l then A k else 0 else 0 := by
    split_ifs with hk hkl
    · rw [smul_matInner, hkl, he' l l]; simp
    · rw [smul_matInner, he' _ l]; simp [hkl]
    · simp
  have ha2 : matInner (n := n) (e k) (if 0 < l then A l • e (l - 1) else 0) =
      if 0 < l then if k = l - 1 then (A l)ᴴ else 0 else 0 := by
    split_ifs with hl hkl
    · rw [matInner_smul_right, ← hkl, he' k k]; simp
    · rw [matInner_smul_right, he' k _]; simp [hkl]
    · simp
  rw [ha1, ha2, he' (k + 1) l, he' k l, he' k (l + 1)]
  by_cases h1 : k + 1 = l <;> by_cases h2 : k = l <;> by_cases h3 : k = l + 1
  all_goals try exfalso; omega
  all_goals
    simp only [h1, h2, h3, ↓reduceIte]
    split_ifs
    all_goals first
      | (exfalso; omega)
      | (simp only [mul_zero, mul_one, zero_add, add_zero, conjTranspose_conjTranspose,
          zero_mul, one_mul]; done)
      | (simp only [mul_zero, mul_one, zero_add, add_zero, conjTranspose_conjTranspose,
          zero_mul, one_mul]; exact hB l)

/-- Converse direction of Proposition `\label{pr:3TR-selfadjoint}` (finite rank). -/
theorem tridiagonalFin_of_isMatSelfAdjoint {n N : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e : Fin (N + 1) → M) (he : IsMatOrthonormal (n := n) e)
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {Cplus D Cminus : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hraw : IsRawTridiagonalFin P e Cplus D Cminus) :
    IsMatTridiagonalFin P e Cminus D ∧ ∀ k, D k = (D k)ᴴ := by
  have he' := (isMatOrthonormal_iff (n := n) e).mp he
  have hD : ∀ k, D k = (D k)ᴴ := by
    intro k
    have hkk := hP (e k) (e k)
    rw [hraw k] at hkk
    simp only [add_matInner, matInner_add_right, smul_matInner, matInner_smul_right] at hkk
    have hkill1 : matInner (n := n) (if hk : k.1 + 1 ≤ N then Cplus k • e ⟨k.1 + 1, by omega⟩
        else 0) (e k) = 0 := by
      split_ifs with hk
      · rw [smul_matInner, he' _ k]
        simp [show (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) ≠ k by simp [Fin.ext_iff]]
      · simp
    have hkill2 : matInner (n := n) (if hk0 : 0 < k.1 then Cminus k • e ⟨k.1 - 1, by omega⟩
        else 0) (e k) = 0 := by
      split_ifs with hk0
      · have hne : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [smul_matInner, he' _ k]
        simp [hne]
      · simp
    have hr1 : matInner (n := n) (e k) (if hk : k.1 + 1 ≤ N then Cplus k • e ⟨k.1 + 1, by omega⟩
        else 0) = 0 := by
      have := congrArg conjTranspose hkill1
      rw [← matInner_conjTranspose] at this
      simpa using this
    have hr2 : matInner (n := n) (e k) (if hk0 : 0 < k.1 then Cminus k • e ⟨k.1 - 1, by omega⟩
        else 0) = 0 := by
      have := congrArg conjTranspose hkill2
      rw [← matInner_conjTranspose] at this
      simpa using this
    rw [hkill1, hkill2, hr1, hr2, he' k k] at hkk
    simpa using hkk
  refine ⟨fun k ↦ ?_, hD⟩
  rw [hraw k]
  congr 2
  split_ifs with hk
  · congr 1
    let k1 : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
    have hadj := hP (e k) (e k1)
    have hl : matInner (n := n) (P (e k)) (e k1) = Cplus k := by
      rw [hraw k]
      simp only [add_matInner]
      have ha : matInner (n := n) (if hk' : k.1 + 1 ≤ N then Cplus k • e ⟨k.1 + 1, by omega⟩
          else 0) (e k1) = Cplus k := by
        simp only [hk, ↓reduceDIte, smul_matInner]
        change Cplus k * matInner (n := n) (e k1) (e k1) = Cplus k
        rw [he' k1 k1]; simp
      have hb : matInner (n := n) (D k • e k) (e k1) = 0 := by
        rw [smul_matInner, he' k k1]
        simp [show k ≠ k1 by simp [Fin.ext_iff, k1]]
      have hc : matInner (n := n) (if hk0 : 0 < k.1 then Cminus k • e ⟨k.1 - 1, by omega⟩
          else 0) (e k1) = 0 := by
        split_ifs with hk0
        · have hne : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) ≠ k1 := by
            intro h; have := congrArg Fin.val h; simp [k1] at this
          rw [smul_matInner, he' _ k1]
          simp [hne]
        · simp
      rw [ha, hb, hc, add_zero, add_zero]
    have hr : matInner (n := n) (e k) (P (e k1)) = (Cminus k1)ᴴ := by
      rw [hraw k1]
      simp only [matInner_add_right]
      have ha : matInner (n := n) (e k) (if h' : k1.1 + 1 ≤ N then
          Cplus k1 • e ⟨k1.1 + 1, by omega⟩ else 0) = 0 := by
        split_ifs with h'
        · have hne : k ≠ (⟨k1.1 + 1, by omega⟩ : Fin (N + 1)) := by
            intro h; have := congrArg Fin.val h; simp [k1] at this; omega
          rw [matInner_smul_right, he' k _]
          simp [hne]
        · simp
      have hb : matInner (n := n) (e k) (D k1 • e k1) = 0 := by
        rw [matInner_smul_right, he' k k1]
        simp [show k ≠ k1 by simp [Fin.ext_iff, k1]]
      have hc : matInner (n := n) (e k) (if h0 : 0 < k1.1 then
          Cminus k1 • e ⟨k1.1 - 1, by omega⟩ else 0) = (Cminus k1)ᴴ := by
        have h0 : 0 < k1.1 := by simp [k1]
        have heq : (⟨k1.1 - 1, by omega⟩ : Fin (N + 1)) = k := by ext; simp [k1]
        simp only [h0, ↓reduceDIte, matInner_smul_right]
        rw [heq, he' k k]; simp
      rw [ha, hb, hc, zero_add, zero_add]
    rw [hl, hr] at hadj
    exact hadj
  · rfl

/-- Converse direction of Proposition `\label{pr:3TR-selfadjoint}` (countable rank). -/
theorem tridiagonalNat_of_isMatSelfAdjoint {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    (e : ℕ → M) (he : IsMatOrthonormal (n := n) e)
    {P : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hP : IsMatSelfAdjoint (n := n) P)
    {Cplus D Cminus : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hraw : IsRawTridiagonalNat P e Cplus D Cminus) :
    IsMatTridiagonalNat P e Cminus D ∧ ∀ k, D k = (D k)ᴴ := by
  have he' := (isMatOrthonormal_iff (n := n) e).mp he
  have hD : ∀ k, D k = (D k)ᴴ := by
    intro k
    have hkk := hP (e k) (e k)
    rw [hraw k] at hkk
    simp only [add_matInner, matInner_add_right, smul_matInner, matInner_smul_right,
      he' (k + 1) k, he' k k, he' k (k + 1)] at hkk
    have hk1 : ¬ (k + 1 = k) := by omega
    have hk2 : ¬ (k = k + 1) := by omega
    have hkill : matInner (n := n) (if 0 < k then Cminus k • e (k - 1) else 0) (e k) = 0 := by
      split_ifs with h
      · rw [smul_matInner, he' (k - 1) k]
        simp [show k - 1 ≠ k by omega]
      · simp
    have hrkill : matInner (n := n) (e k) (if 0 < k then Cminus k • e (k - 1) else 0) = 0 := by
      have := congrArg conjTranspose hkill
      rw [← matInner_conjTranspose] at this
      simpa using this
    simp only [hk1, hk2, ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero, hkill, hrkill] at hkk
    simpa using hkk
  refine ⟨fun k ↦ ?_, hD⟩
  rw [hraw k]
  have hC : Cplus k = (Cminus (k + 1))ᴴ := by
    have hadj := hP (e k) (e (k + 1))
    rw [hraw k, hraw (k + 1)] at hadj
    simp only [add_matInner, matInner_add_right, smul_matInner, matInner_smul_right] at hadj
    have hc1 : matInner (n := n) (if 0 < k then Cminus k • e (k - 1) else 0) (e (k + 1)) = 0 := by
      split_ifs with h
      · rw [smul_matInner, he' (k - 1) (k + 1)]
        simp [show k - 1 ≠ k + 1 by omega]
      · simp
    have h0k1 : 0 < k + 1 := Nat.succ_pos k
    have hc2 : matInner (n := n) (e k) (if 0 < k + 1 then Cminus (k + 1) • e (k + 1 - 1)
        else 0) = (Cminus (k + 1))ᴴ := by
      simp only [h0k1, ↓reduceIte, Nat.add_sub_cancel, matInner_smul_right, he' k k, one_mul]
    rw [hc1, hc2, he' (k + 1) (k + 1), he' k (k + 1), he' k (k + 2)] at hadj
    simpa [show ¬ (k = k + 1) by omega, show ¬ (k = k + 2) by omega] using hadj
  rw [hC]

private noncomputable def mkMatEndOfBasis1 {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (e : Module.Basis (Fin 1) (Matrix (Fin n) (Fin n) ℂ) M)
    (B : Matrix (Fin n) (Fin n) ℂ) : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M where
  toFun x := (e.repr x 0 * B) • e 0
  map_add' x y := by simp [add_mul, add_smul]
  map_smul' A x := by simp [mul_assoc, smul_smul]

private theorem mkMatEndOfBasis1_apply_zero {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (e : Module.Basis (Fin 1) (Matrix (Fin n) (Fin n) ℂ) M)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    mkMatEndOfBasis1 e B (e 0) = B • e 0 := by
  simp [mkMatEndOfBasis1]

/-- Erratum counterexample for Proposition `\label{pr:3TR-selfadjoint}` when `(e_k)` is only
orthogonal rather than orthonormal: on `Fin 2 → EuclideanSpace ℂ (Fin 2)` with the orthogonal
basis `e 0 = (|0⟩, 2|1⟩)` satisfying `(e 0, e 0) = diag(1, 4)`:
1. `B₀ = Matrix.of ![![0, 1], ![1, 0]]` is Hermitian yet `P (e 0) = B₀ • e 0` is not self-adjoint.
2. `B₀ = Matrix.of ![![0, 1], ![4, 0]]` is non-Hermitian yet `P (e 0) = B₀ • e 0` is
   self-adjoint. -/
theorem exists_isMatOrthogonal_tridiagonal_counterexample :
    ∃ (e : Module.Basis (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → EuclideanSpace ℂ (Fin 2))),
      IsMatOrthogonal (n := 2) e ∧
      (∃ (B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
        (P : (Fin 2 → EuclideanSpace ℂ (Fin 2)) →ₗ[Matrix (Fin 2) (Fin 2) ℂ]
          (Fin 2 → EuclideanSpace ℂ (Fin 2))),
        (∀ k, B k = (B k)ᴴ) ∧ IsMatTridiagonalFin P e (fun _ ↦ 0) B ∧
          ¬ IsMatSelfAdjoint (n := 2) P) ∧
      (∃ (B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
        (P : (Fin 2 → EuclideanSpace ℂ (Fin 2)) →ₗ[Matrix (Fin 2) (Fin 2) ℂ]
          (Fin 2 → EuclideanSpace ℂ (Fin 2))),
        IsMatTridiagonalFin P e (fun _ ↦ 0) B ∧ IsMatSelfAdjoint (n := 2) P ∧
          B 0 ≠ (B 0)ᴴ) := by
  let u₀ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
  let u₁ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 2]
  have hli : LinearIndependent ℂ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 = 0 := by simpa [u₀, u₁] using congr_fun (congrArg WithLp.ofLp hc) 0
    have h1 : c 1 * 2 = 0 := by simpa [u₀, u₁] using congr_fun (congrArg WithLp.ofLp hc) 1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right (by norm_num)
    fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![u₀, u₁]) := by
    intro x _
    let y := WithLp.ofLp x
    have hx : y 0 • u₀ + (y 1 / 2) • u₁ = x := by
      ext i
      fin_cases i <;> simp [u₀, u₁, y]
    rw [← hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let v : Module.Basis (Fin 1 × Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Module.Basis.mk hli hspan).reindex (finProdFinEquiv (m := 1) (n := 2)).symm
  let e := complexBasisToModuleBasis v
  have horth : IsMatOrthogonal (n := 2) e := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have he00 : e 0 0 = u₀ := by
    rw [complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
      Equiv.symm_symm, Module.Basis.coe_mk]; rfl
  have he01 : e 0 1 = u₁ := by
    rw [complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
      Equiv.symm_symm, Module.Basis.coe_mk]; rfl
  have hGram : matInner (n := 2) (e 0) (e 0) = Matrix.of ![![1, 0], ![0, 4]] := by
    ext i j
    rw [matInner_fun_apply, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp [he00, he01, u₀, u₁, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let P₁ := mkMatEndOfBasis1 e B₁
  let B₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![4, 0]]
  let P₂ := mkMatEndOfBasis1 e B₂
  refine ⟨e, horth, ⟨fun _ ↦ B₁, P₁, fun k ↦ ?_, fun k ↦ ?_, ?_⟩,
      ⟨fun _ ↦ B₂, P₂, fun k ↦ ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B₁]
  · fin_cases k
    dsimp only [P₁]
    simp [mkMatEndOfBasis1_apply_zero e B₁]
  · intro hself
    have h00 := hself (e 0) (e 0)
    dsimp only [P₁] at h00
    rw [mkMatEndOfBasis1_apply_zero, smul_matInner, matInner_smul_right, hGram] at h00
    have h01 := congr_fun (congr_fun h00 0) 1
    simp [B₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · fin_cases k
    dsimp only [P₂]
    simp [mkMatEndOfBasis1_apply_zero e B₂]
  · refine isMatSelfAdjoint_of_basis_eq e P₂ fun k l ↦ ?_
    fin_cases k; fin_cases l
    dsimp only [P₂]
    change matInner (n := 2) (mkMatEndOfBasis1 e B₂ (e 0)) (e 0) =
      matInner (n := 2) (e 0) (mkMatEndOfBasis1 e B₂ (e 0))
    rw [mkMatEndOfBasis1_apply_zero, smul_matInner, matInner_smul_right, hGram]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₂, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [B₂] at h01

end TridiagonalOperators

end Papers.arxiv_2510_25948
