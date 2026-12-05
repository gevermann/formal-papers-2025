module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.NilpotentInvariants

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Completeness of the Classification of Complex Nilpotent Evolution Algebras up to Dimension Four

Completeness of Table 1 (`\label{table:clas_nilp}`, `[HA_15, Theorems 5.1, 5.2, 5.3 & 6.1]`,
`[EL_16, Theorem 5.1]`) in Section 2 of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`), proving
directly under standard Lean axioms that every nilpotent complex evolution algebra of dimension
$n \in \{1, 2, 3, 4\}$ is isomorphic to a unique canonical algebra $\mu_{n,k}$ from Table 1.

## Main declarations

- `Papers.arxiv_2512_07002.exists_iso_mu1`
- `Papers.arxiv_2512_07002.exists_iso_mu2`,
  `Papers.arxiv_2512_07002.exists_unique_iso_mu2`
- `Papers.arxiv_2512_07002.exists_iso_mu3`,
  `Papers.arxiv_2512_07002.exists_unique_iso_mu3`
- `Papers.arxiv_2512_07002.exists_iso_mu4`,
  `Papers.arxiv_2512_07002.exists_unique_iso_mu4`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Section 2 and Table 1 (`\label{table:clas_nilp}`, lines 223–260): completeness of the
    classification $\mathcal{N}_n(\mathbb{C})$ for $n = 1, 2, 3, 4$.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Complex square roots and elementary natural basis transformations -/

section MatrixMoves

private theorem exists_sqrt_complex (c : ℂ) : ∃ z : ℂ, z ^ 2 = c := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hdeg
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

private theorem sqrt_ne_zero_of_ne_zero {c z : ℂ} (hc : c ≠ 0) (hz : z ^ 2 = c) : z ≠ 0 := by
  intro h0
  rw [h0, sq, zero_mul] at hz
  exact hc hz.symm

private theorem iso_trans {A B C : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [NonUnitalNonAssocRing B] [Module ℂ B] [NonUnitalNonAssocRing C] [Module ℂ C]
    (h1 : Nonempty (A ≃ₙₐ[ℂ] B)) (h2 : Nonempty (B ≃ₙₐ[ℂ] C)) :
    Nonempty (A ≃ₙₐ[ℂ] C) :=
  let ⟨e1⟩ := h1; let ⟨e2⟩ := h2; ⟨e1.trans e2⟩

private theorem exists_strictlyUpper_of_isNilpotentEvoAlg {n : ℕ} {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : IsNilpotentEvoAlg ℂ n A) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ,
      Nonempty (A ≃ₙₐ[ℂ] OfMatrix M) ∧ (∀ i j : Fin n, M i j ≠ 0 → i < j) := by
  have hA' := (isNilpotentEvoAlg_iff ℂ n A).mp hA
  obtain ⟨s, b₀, hb₀⟩ := hA'.1
  have : FiniteDimensional ℂ A := hA'.2.1
  have : Finite s := Module.Finite.finite_basis b₀
  let _ : Fintype s := Fintype.ofFinite s
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₀ hb₀).mp hA'.2.2.2
  have hcard : Fintype.card s = n := by rw [← Module.finrank_eq_card_basis b₀, hA'.2.2.1]
  let e' : s ≃ Fin n := e.trans (finCongr hcard)
  let b : Module.Basis (Fin n) ℂ A := b₀.reindex e'
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simpa [b, Module.Basis.reindex_apply] using hb₀ _ _ fun h ↦ hij (e'.symm.injective h)
  refine ⟨structureMatrix b, ⟨equivOfMatrix b hb⟩, fun i j hij ↦ ?_⟩
  have hij' : structureMatrix b₀ (e'.symm i) (e'.symm j) ≠ 0 := by
    rw [structureMatrix_apply] at hij
    simpa [b, structureMatrix_apply, Module.Basis.reindex_apply, Finsupp.equivFunOnFinite] using
      hij
  have hlt := he (e'.symm i) (e'.symm j) hij'
  simpa [e'] using hlt

private noncomputable def diagScaleGL {n : ℕ} (r : Fin n → ℂ) (hr : ∀ i, r i ≠ 0) :
    GL (Fin n) ℂ where
  val := Matrix.diagonal fun i ↦ (r i)⁻¹
  inv := Matrix.diagonal r
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [hr i]
    · simp [hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [hr i]
    · simp [hij]

private theorem iso_diagScale {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℂ} (r : Fin n → ℂ)
    (hr : ∀ i, r i ≠ 0) (hL : ∀ i j, r i ^ 2 * (r j)⁻¹ * M i j = L i j) :
    Nonempty (OfMatrix M ≃ₙₐ[ℂ] OfMatrix L) := by
  let g := diagScaleGL r hr
  have hnat : IsNaturalBasisChange M g := by
    rw [isNaturalBasisChange_iff]; intro i j hij m
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change M k m * (Matrix.diagonal r k i * Matrix.diagonal r k j) = 0
    by_cases hki : k = i
    · subst hki; rw [Matrix.diagonal_apply_ne _ hij, mul_zero, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hki, zero_mul, mul_zero]
  have hmat : basisChangeMatrix M g = L := by
    ext i j; rw [basisChangeMatrix_apply, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · change Matrix.diagonal (fun k ↦ (r k)⁻¹) j j * M i j *
            (Matrix.diagonal r i i * Matrix.diagonal r i i) = L i j
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← hL i j]; ring
      · intro m _ hmj
        change Matrix.diagonal (fun k ↦ (r k)⁻¹) j m * M i m * _ = 0
        rw [Matrix.diagonal_apply_ne _ hmj.symm, zero_mul, zero_mul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      change _ * M k _ * (Matrix.diagonal r k i * _) = 0
      rw [Matrix.diagonal_apply_ne _ hki, zero_mul, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact ⟨hmat ▸ basisChangeAlgEquiv M g hnat⟩

private theorem annShift_mul_entry {n : ℕ} (p r : Fin n) (hpr : p ≠ r) (a b : ℂ)
    (hab : a + b = 0) (i j : Fin n) :
    (∑ k : Fin n,
      ((if i = k then (1 : ℂ) else 0) + (if i = r ∧ k = p then a else 0)) *
      ((if k = j then 1 else 0) + (if k = r ∧ j = p then b else 0))) =
      if i = j then 1 else 0 := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * if k = j then 1 else 0) =
      if i = j then 1 else 0 := by rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have h2 : (∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * (if k = r ∧ j = p then b else 0)) =
      if i = r ∧ j = p then b else 0 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have h3 : (∑ k : Fin n, (if i = r ∧ k = p then a else 0) * if k = j then 1 else 0) =
      if i = r ∧ j = p then a else 0 := by
    rw [Finset.sum_eq_single p]
    · by_cases hpj : p = j <;> simp [hpj, eq_comm]
    · intro k _ hkp; simp [hkp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have h4 : (∑ k : Fin n, (if i = r ∧ k = p then a else 0) *
      (if k = r ∧ j = p then b else 0)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hkp : k = p
    · subst hkp; simp [hpr]
    · simp [hkp]
  rw [h1, h2, h3, h4, add_zero]
  by_cases h : i = r ∧ j = p
  · simp [h]; linear_combination hab
  · simp [h]

private theorem sub_ite_eq_add_ite_neg (p : Prop) [Decidable p] (x c : ℂ) :
    x - (if p then c else 0) = x + (if p then -c else 0) := by split_ifs <;> ring

private noncomputable def annShiftGL {n : ℕ} (p r : Fin n) (hpr : p ≠ r) (c : ℂ) :
    GL (Fin n) ℂ where
  val := Matrix.of fun i j ↦ (if i = j then 1 else 0) - if i = r ∧ j = p then c else 0
  inv := Matrix.of fun i j ↦ (if i = j then 1 else 0) + if i = r ∧ j = p then c else 0
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [sub_ite_eq_add_ite_neg] using annShift_mul_entry p r hpr (-c) c (neg_add_cancel c) i j
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [sub_ite_eq_add_ite_neg] using annShift_mul_entry p r hpr c (-c) (add_neg_cancel c) i j

private theorem annShiftGL_val_apply {n : ℕ} (p r : Fin n) (hpr : p ≠ r) (c : ℂ) (k i : Fin n) :
    (annShiftGL p r hpr c : Matrix (Fin n) (Fin n) ℂ) k i =
      (if k = i then 1 else 0) - if k = r ∧ i = p then c else 0 := rfl

private theorem annShiftGL_inv_apply {n : ℕ} (p r : Fin n) (hpr : p ≠ r) (c : ℂ) (k i : Fin n) :
    (↑((annShiftGL p r hpr c)⁻¹) : Matrix (Fin n) (Fin n) ℂ) k i =
      (if k = i then 1 else 0) + if k = r ∧ i = p then c else 0 := rfl

private theorem iso_annShift {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p r : Fin n)
    (hpr : p ≠ r) (hMr : ∀ m : Fin n, M r m = 0) (c : ℂ) :
    Nonempty (OfMatrix M ≃ₙₐ[ℂ]
      OfMatrix (Matrix.of fun i j ↦ M i j - if j = r then c * M i p else 0)) := by
  let g := annShiftGL p r hpr c
  have hnat : IsNaturalBasisChange M g := by
    rw [isNaturalBasisChange_iff]; intro i j hij m
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkr : k = r
    · subst hkr; simp [hMr m]
    · simp only [g, annShiftGL_inv_apply, hkr, false_and, ↓reduceIte, add_zero]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  have hmat : basisChangeMatrix M g =
      Matrix.of fun i j ↦ M i j - if j = r then c * M i p else 0 := by
    ext i j; rw [basisChangeMatrix_apply, Matrix.of_apply]
    by_cases hir : i = r
    · subst hir
      have hz : ∑ k : Fin n, ∑ m : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) j m * M k m *
          ((↑(g⁻¹) : Matrix (Fin n) (Fin n) ℂ) k i *
            (↑(g⁻¹) : Matrix (Fin n) (Fin n) ℂ) k i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ by
          by_cases hki : k = i
          · subst hki; simp [hMr m]
          · simp [g, annShiftGL_inv_apply, hki, hpr.symm]
      rw [hz, hMr j, hMr p]; simp
    · rw [Finset.sum_eq_single i]
      · have hinv : (↑(g⁻¹) : Matrix (Fin n) (Fin n) ℂ) i i = 1 := by
          simp [g, annShiftGL_inv_apply, hir]
        simp_rw [hinv, mul_one, g, annShiftGL_val_apply, sub_mul, Finset.sum_sub_distrib]
        have ha : (∑ m : Fin n, (if j = m then (1 : ℂ) else 0) * M i m) = M i j := by
          rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
        have hb : (∑ m : Fin n, (if j = r ∧ m = p then c else 0) * M i m) =
            if j = r then c * M i p else 0 := by
          rw [Finset.sum_eq_single p]
          · by_cases hjr : j = r <;> simp [hjr]
          · intro m _ hmp; simp [hmp]
          · intro hp; exact (hp (Finset.mem_univ p)).elim
        rw [ha, hb]
      · intro k _ hki; refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hkr : k = r
        · subst hkr; simp [hMr m]
        · simp [g, annShiftGL_inv_apply, hki, hkr]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact ⟨hmat ▸ basisChangeAlgEquiv M g hnat⟩

private theorem iso_reindex_eq {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℂ}
    (σ : Equiv.Perm (Fin n)) (hL : M.submatrix σ.symm σ.symm = L) :
    Nonempty (OfMatrix M ≃ₙₐ[ℂ] OfMatrix L) := ⟨hL ▸ ofMatrixReindexEquiv M σ⟩

private theorem iso_reindex_diagScale {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℂ}
    (σ : Equiv.Perm (Fin n)) (r : Fin n → ℂ) (hr : ∀ i, r i ≠ 0)
    (hL : ∀ i j, r i ^ 2 * (r j)⁻¹ * M (σ.symm i) (σ.symm j) = L i j) :
    Nonempty (OfMatrix M ≃ₙₐ[ℂ] OfMatrix L) :=
  iso_trans ⟨ofMatrixReindexEquiv M σ⟩ (iso_diagScale r hr hL)

private def perm4 (p q : Fin 4 → Fin 4)
    (hpq : ∀ i : Fin 4, q (p i) = i := by decide)
    (hqp : ∀ i : Fin 4, p (q i) = i := by decide) : Equiv.Perm (Fin 4) :=
  ⟨p, q, hpq, hqp⟩

@[simp] private theorem perm4_apply (p q : Fin 4 → Fin 4)
    (hpq : ∀ i : Fin 4, q (p i) = i) (hqp : ∀ i : Fin 4, p (q i) = i) (i : Fin 4) :
    perm4 p q hpq hqp i = p i := rfl

@[simp] private theorem perm4_symm_apply (p q : Fin 4 → Fin 4)
    (hpq : ∀ i : Fin 4, q (p i) = i) (hqp : ∀ i : Fin 4, p (q i) = i) (i : Fin 4) :
    (perm4 p q hpq hqp).symm i = q i := rfl

end MatrixMoves

/-! ### 2. Classification in dimensions one, two, and three -/

section Dim1To3

/-- Completeness of Table 1 in dimension 1: every algebra in $\mathcal{N}_1(\mathbb{C})$ is
isomorphic to $\mu_{1,1}$. -/
theorem exists_iso_mu1 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 1 A) :
    Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu1_1 ℂ)) := by
  obtain ⟨M, hM, hup⟩ := exists_strictlyUpper_of_isNilpotentEvoAlg hA
  have h0 : M = mu1_1 ℂ := by
    ext i j; fin_cases i; fin_cases j; by_contra hne; exact absurd (hup 0 0 hne) (lt_irrefl 0)
  exact h0 ▸ hM

/-- Completeness of Table 1 in dimension 2: every algebra in $\mathcal{N}_2(\mathbb{C})$ is
isomorphic to either $\mu_{2,1}$ or $\mu_{2,2}$. -/
theorem exists_iso_mu2 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 2 A) :
    Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_1 ℂ)) ∨
      Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_2 ℂ)) := by
  obtain ⟨M, hM, hup⟩ := exists_strictlyUpper_of_isNilpotentEvoAlg hA
  have hdiag : ∀ i j : Fin 2, ¬ i < j → M i j = 0 := fun i j hle ↦ by
    by_contra hne; exact hle (hup i j hne)
  by_cases ha : M 0 1 = 0
  · have h0 : M = mu2_1 ℂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hdiag]
    exact Or.inl (h0 ▸ hM)
  · refine Or.inr (iso_trans hM (iso_diagScale ![1, M 0 1] ?_ ?_))
    · intro i; fin_cases i <;> simp [ha]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hdiag, ha]

/-- Uniqueness and completeness of Table 1 in dimension 2: every algebra in
$\mathcal{N}_2(\mathbb{C})$ is isomorphic to exactly one of $\mu_{2,1}, \mu_{2,2}$. -/
theorem exists_unique_iso_mu2 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 2 A) :
    (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_1 ℂ)) ∧
        IsEmpty (A ≃ₙₐ[ℂ] OfMatrix (mu2_2 ℂ))) ∨
      (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_2 ℂ)) ∧
        IsEmpty (A ≃ₙₐ[ℂ] OfMatrix (mu2_1 ℂ))) := by
  rcases exists_iso_mu2 hA with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨⟨e⟩, ⟨fun f ↦ not_nonempty_algEquiv_mu2_1_mu2_2.false (e.symm.trans f)⟩⟩
  · obtain ⟨e⟩ := h
    exact Or.inr ⟨⟨e⟩, ⟨fun f ↦ not_nonempty_algEquiv_mu2_1_mu2_2.false (f.symm.trans e)⟩⟩

private theorem strictlyUpper3_iso_mu3 (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hup : ∀ i j : Fin 3, M i j ≠ 0 → i < j) :
    ∃ k : Fin 4, Nonempty (OfMatrix M ≃ₙₐ[ℂ] OfMatrix (mu3 ℂ k)) := by
  have hdiag : ∀ i j : Fin 3, ¬ i < j → M i j = 0 := fun i j hle ↦ by
    by_contra hne; exact hle (hup i j hne)
  have hz2 : ∀ m : Fin 3, M 2 m = 0 := fun m ↦ hdiag 2 m (by fin_cases m <;> decide)
  set a := M 0 1; set b := M 0 2; set c := M 1 2
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · by_cases hb : b = 0
      · refine ⟨0, ⟨?_⟩⟩
        rw [show M = mu3 ℂ 0 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hdiag, show M 0 1 = 0 from ha,
            show M 0 2 = 0 from hb, show M 1 2 = 0 from hc]]
      · refine ⟨1, iso_trans (iso_reindex_eq (Equiv.swap 1 2) rfl)
          (iso_diagScale ![1, b, 1] ?_ ?_)⟩
        · intro i; fin_cases i <;> simp [hb]
        · intro i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hdiag,
            show M 0 1 = 0 from ha, show M 1 2 = 0 from hc, b, hb]
    · by_cases hb : b = 0
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := ![2, 0, 1], invFun := ![1, 2, 0]
            left_inv := fun i ↦ by fin_cases i <;> rfl
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        refine ⟨1, iso_trans (iso_reindex_eq σ rfl) (iso_diagScale ![1, c, 1] ?_ ?_)⟩
        · intro i; fin_cases i <;> simp [hc]
        · intro i j; fin_cases i <;> fin_cases j <;> simp [σ, hdiag,
            show M 0 1 = 0 from ha, show M 0 2 = 0 from hb, c, hc]
      · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex b⁻¹
        obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex c⁻¹
        have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hb) hr₀
        have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hc) hr₁
        refine ⟨2, iso_diagScale ![r₀, r₁, 1] ?_ ?_⟩
        · intro i; fin_cases i <;> simp [hr₀0, hr₁0]
        · intro i j; fin_cases i <;> fin_cases j <;>
            simp [hdiag, show M 0 1 = 0 from ha, b, c, hr₀, hr₁, hb, hc]
  · have hsh := iso_annShift M 1 2 (by decide) hz2 (b / a)
    by_cases hc : c = 0
    · refine ⟨1, iso_trans hsh (iso_diagScale ![1, a, 1] ?_ ?_)⟩
      · intro i; fin_cases i <;> simp [ha]
      · intro i j; fin_cases i <;> fin_cases j <;>
          simp [hdiag, show M 1 2 = 0 from hc, a, b, ha]
    · refine ⟨3, iso_trans hsh (iso_diagScale ![1, a, a ^ 2 * c] ?_ ?_)⟩
      · intro i; fin_cases i <;> simp [ha, hc]
      · have ha' : M 0 1 ≠ 0 := ha; have hc' : M 1 2 ≠ 0 := hc
        intro i j; fin_cases i <;> fin_cases j <;> simp [hdiag, a, b, c, ha'];
          field_simp [ha', hc']

/-- Completeness of Table 1 in dimension 3: every algebra in $\mathcal{N}_3(\mathbb{C})$ is
isomorphic to $\mu_{3,k}$ for some `k : Fin 4` (`[HA_15, EL_16]`). -/
theorem exists_iso_mu3 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 3 A) :
    ∃ k : Fin 4, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu3 ℂ k)) := by
  obtain ⟨M, hM, hup⟩ := exists_strictlyUpper_of_isNilpotentEvoAlg hA
  obtain ⟨k, hk⟩ := strictlyUpper3_iso_mu3 M hup
  exact ⟨k, iso_trans hM hk⟩

/-- Completeness and uniqueness of Table 1 in dimension 3: every algebra in
$\mathcal{N}_3(\mathbb{C})$ is isomorphic to a unique `mu3 ℂ k` (`k : Fin 4`). -/
theorem exists_unique_iso_mu3 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 3 A) :
    ∃! k : Fin 4, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu3 ℂ k)) := by
  obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu3 hA
  refine ⟨k, ⟨ek⟩, fun j ⟨ej⟩ ↦ ?_⟩
  by_contra hne; exact (pairwise_not_algEquiv_mu3 j k hne).false (ej.symm.trans ek)

end Dim1To3

/-! ### 3. Classification in dimension four ($\mathcal{N}_4(\mathbb{C})$) -/

section Dim4

private def matSU4 (a b c d f g : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 1 then a else if j = 2 then b else if j = 3 then c else 0)
    else if i = 1 then (if j = 2 then d else if j = 3 then f else 0)
    else if i = 2 then (if j = 3 then g else 0) else 0

@[simp] private theorem matSU4_apply (a b c d f g : ℂ) (i j : Fin 4) :
    matSU4 a b c d f g i j =
      if i = 0 then (if j = 1 then a else if j = 2 then b else if j = 3 then c else 0)
      else if i = 1 then (if j = 2 then d else if j = 3 then f else 0)
      else if i = 2 then (if j = 3 then g else 0) else 0 := rfl

private theorem eq_matSU4_of_strictlyUpper (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hup : ∀ i j : Fin 4, M i j ≠ 0 → i < j) :
    M = matSU4 (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  have hz : ∀ i j : Fin 4, ¬ i < j → M i j = 0 := fun i j hle ↦ by
    by_contra hne; exact hle (hup i j hne)
  ext i j; fin_cases i <;> fin_cases j <;> first | exact hz _ _ (by decide) | simp

private theorem matSU4_annShift (M L : Matrix (Fin 4) (Fin 4) ℂ) (p r : Fin 4) (hpr : p ≠ r)
    (hMr : ∀ m : Fin 4, M r m = 0) (c : ℂ)
    (hL : ∀ i j : Fin 4, M i j - (if j = r then c * M i p else 0) = L i j) :
    Nonempty (OfMatrix M ≃ₙₐ[ℂ] OfMatrix L) :=
  (Matrix.ext fun i j ↦ hL i j) ▸ iso_annShift M p r hpr hMr c

private theorem matSU4_annShift_12 {a b c d f : ℂ} (ha : a ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b c d f 0) ≃ₙₐ[ℂ] OfMatrix (matSU4 a 0 c d f 0)) :=
  matSU4_annShift _ _ 1 2 (by decide) (fun m ↦ by fin_cases m <;> simp) (b / a)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [ha]; ring

private theorem matSU4_annShift_13 {a b c d f g : ℂ} (ha : a ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b c d f g) ≃ₙₐ[ℂ] OfMatrix (matSU4 a b 0 d f g)) :=
  matSU4_annShift _ _ 1 3 (by decide) (fun m ↦ by fin_cases m <;> simp) (c / a)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [ha]; ring

private theorem matSU4_annShift_23_of_d0 {a b c f g : ℂ} (hb : b ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b c 0 f g) ≃ₙₐ[ℂ] OfMatrix (matSU4 a b 0 0 f g)) :=
  matSU4_annShift _ _ 2 3 (by decide) (fun m ↦ by fin_cases m <;> simp) (c / b)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [hb]; ring

private theorem matSU4_annShift_23 {a b c d f g : ℂ} (hd : d ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b c d f g) ≃ₙₐ[ℂ]
      OfMatrix (matSU4 a b (c - (f / d) * b) d 0 g)) :=
  matSU4_annShift _ _ 2 3 (by decide) (fun m ↦ by fin_cases m <;> simp) (f / d)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [hd]; ring

private theorem matSU4_annShift_21 {a b g : ℂ} (hb : b ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b 0 0 0 g) ≃ₙₐ[ℂ] OfMatrix (matSU4 0 b 0 0 0 g)) :=
  matSU4_annShift _ _ 2 1 (by decide) (fun m ↦ by fin_cases m <;> simp) (a / b)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [hb]; ring

private theorem matSU4_annShift_32 {b c d : ℂ} (hc : c ≠ 0) :
    Nonempty (OfMatrix (matSU4 0 b c d 0 0) ≃ₙₐ[ℂ] OfMatrix (matSU4 0 0 c d 0 0)) :=
  matSU4_annShift _ _ 3 2 (by decide) (fun m ↦ by fin_cases m <;> simp) (b / c)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; field_simp [hc]; ring

private noncomputable def mixP (a b f g Δ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then a * f * Δ⁻¹ else if j = 2 then b * g * Δ⁻¹ else 0)
    else if i = 2 then (if j = 1 then b * Δ⁻¹ else if j = 2 then -a * Δ⁻¹ else 0)
    else (if j = 3 then Δ⁻¹ else 0)

private noncomputable def mixQ (a b f g Δ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then a else if j = 2 then b * g else 0)
    else if i = 2 then (if j = 1 then b else if j = 2 then -a * f else 0)
    else (if j = 3 then Δ else 0)

@[simp] private theorem mixP_apply (a b f g Δ : ℂ) (i j : Fin 4) :
    mixP a b f g Δ i j = if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then a * f * Δ⁻¹ else if j = 2 then b * g * Δ⁻¹ else 0)
      else if i = 2 then (if j = 1 then b * Δ⁻¹ else if j = 2 then -a * Δ⁻¹ else 0)
      else (if j = 3 then Δ⁻¹ else 0) := rfl

@[simp] private theorem mixQ_apply (a b f g Δ : ℂ) (i j : Fin 4) :
    mixQ a b f g Δ i j = if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then a else if j = 2 then b * g else 0)
      else if i = 2 then (if j = 1 then b else if j = 2 then -a * f else 0)
      else (if j = 3 then Δ else 0) := rfl

private theorem forall_fin_four (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem mixP_mul_mixQ {a b f g Δ : ℂ} (hΔ : Δ ≠ 0) (hΔeq : Δ = f * a ^ 2 + g * b ^ 2) :
    mixP a b f g Δ * mixQ a b f g Δ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  rw [forall_fin_four]; simp_rw [forall_fin_four]
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, mixP_apply, mixQ_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero,
    add_zero, zero_add, mul_one, true_and, and_true, neg_mul]
  repeat' constructor
  all_goals first
    | exact inv_mul_cancel₀ hΔ | (rw [← mul_inv_cancel₀ hΔ, hΔeq]; ring) | ring

private theorem mixQ_mul_mixP {a b f g Δ : ℂ} (hΔ : Δ ≠ 0) (hΔeq : Δ = f * a ^ 2 + g * b ^ 2) :
    mixQ a b f g Δ * mixP a b f g Δ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  rw [forall_fin_four]; simp_rw [forall_fin_four]
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, mixP_apply, mixQ_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero,
    add_zero, zero_add, mul_one, true_and, and_true, neg_mul]
  repeat' constructor
  all_goals first
    | exact mul_inv_cancel₀ hΔ | (rw [← mul_inv_cancel₀ hΔ, hΔeq]; ring) | ring

private theorem blockMix2_mu4_6 {a b f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hΔ : f * a ^ 2 + g * b ^ 2 ≠ 0) :
    Nonempty (OfMatrix (matSU4 a b 0 0 f g) ≃ₙₐ[ℂ] OfMatrix (mu4 6)) := by
  let Δ := f * a ^ 2 + g * b ^ 2
  have hΔ' : Δ ≠ 0 := hΔ
  have hPQ : mixP a b f g Δ * mixQ a b f g Δ = 1 := mixP_mul_mixQ hΔ' rfl
  have hQP : mixQ a b f g Δ * mixP a b f g Δ = 1 := mixQ_mul_mixP hΔ' rfl
  let gl : GL (Fin 4) ℂ := ⟨mixP a b f g Δ, mixQ a b f g Δ, hPQ, hQP⟩
  have hnat : IsNaturalBasisChange (matSU4 a b 0 0 f g) gl := by
    rw [isNaturalBasisChange_iff]; intro i j hij m
    change ∑ k : Fin 4, matSU4 a b 0 0 f g k m *
        (mixQ a b f g Δ k i * mixQ a b f g Δ k j) = 0
    fin_cases m <;> fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | (simp [Fin.sum_univ_four]; done)
      | (simp [Fin.sum_univ_four]; ring)
  have hsum : ∀ (w v : Fin 4 → ℂ),
      (∑ k : Fin 4, ∑ m : Fin 4, w m * matSU4 a b 0 0 f g k m * v k) =
        (w 1 * a + w 2 * b) * v 0 + w 3 * (f * v 1 + g * v 2) := fun w v ↦ by
    simp [Fin.sum_univ_four]; ring
  have hp12 : ∀ j : Fin 4, mixP a b f g Δ j 1 * a + mixP a b f g Δ j 2 * b =
      if j = 1 then 1 else 0 := fun j ↦ by
    fin_cases j
    · simp [mixP_apply]
    · change a * f * Δ⁻¹ * a + b * g * Δ⁻¹ * b = 1
      field_simp [hΔ']; dsimp only [Δ]; ring
    · change b * Δ⁻¹ * a + -a * Δ⁻¹ * b = 0; ring
    · simp [mixP_apply]
  have hq12 : ∀ i : Fin 4, f * (mixQ a b f g Δ 1 i * mixQ a b f g Δ 1 i) +
      g * (mixQ a b f g Δ 2 i * mixQ a b f g Δ 2 i) =
      if i = 1 then Δ else if i = 2 then f * g * Δ else 0 := fun i ↦ by
    fin_cases i
    · simp [mixQ_apply]
    · change f * (a * a) + g * (b * b) = Δ; dsimp only [Δ]; ring
    · change f * (b * g * (b * g)) + g * (-a * f * (-a * f)) = f * g * Δ; dsimp only [Δ]; ring
    · simp [mixQ_apply]
  have hmat : basisChangeMatrix (matSU4 a b 0 0 f g) gl = matSU4 1 0 0 0 1 (f * g) := by
    ext i j; rw [basisChangeMatrix_apply]
    change (∑ k : Fin 4, ∑ m : Fin 4, mixP a b f g Δ j m * matSU4 a b 0 0 f g k m *
        (mixQ a b f g Δ k i * mixQ a b f g Δ k i)) = _
    rw [hsum, hp12 j, hq12 i]
    fin_cases i <;> fin_cases j <;> simp [mixP_apply, mixQ_apply] <;> field_simp [hΔ']
  obtain ⟨r₂, hr₂⟩ := exists_sqrt_complex (f * g)⁻¹
  have hr₂0 : r₂ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero (mul_ne_zero hf hg)) hr₂
  refine iso_trans ⟨hmat ▸ basisChangeAlgEquiv (matSU4 a b 0 0 f g) gl hnat⟩
    (iso_diagScale ![1, 1, r₂, 1] ?_ ?_)
  · intro i; fin_cases i <;> simp [hr₂0]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hr₂]; field_simp [hf, hg]

private theorem strictlyUpper4_caseA (a b c f : ℂ) :
    ∃ k : Fin 12, Nonempty (OfMatrix (matSU4 a b c 0 f 0) ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb; by_cases hc : c = 0
      · subst hc; by_cases hf : f = 0
        · subst hf
          refine ⟨0, ⟨?_⟩⟩
          rw [show matSU4 0 0 0 0 0 0 = mu4 0 by ext i j; fin_cases i <;> fin_cases j <;> simp]
        · refine ⟨1, iso_reindex_diagScale (perm4 ![3, 0, 2, 1] ![1, 3, 2, 0]) ![1, f, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hf])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hf])⟩
      · by_cases hf : f = 0
        · subst hf
          refine ⟨1, iso_reindex_diagScale (Equiv.swap 1 3) ![1, c, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hc])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hc])⟩
        · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex c⁻¹
          obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex f⁻¹
          have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hc) hr₀
          have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hf) hr₁
          refine ⟨2, iso_reindex_diagScale (Equiv.swap 2 3) ![r₀, r₁, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hr₀0, hr₁0])
            (fun i j ↦ by
              fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hr₀, hr₁, hc, hf])⟩
    · have hsh := matSU4_annShift_23_of_d0 (a := 0) (f := f) (g := 0) (c := c) hb
      by_cases hf : f = 0
      · subst hf
        refine ⟨1, iso_trans hsh (iso_reindex_diagScale (Equiv.swap 1 2) ![1, b, 1, 1]
          (fun i ↦ by fin_cases i <;> simp [hb])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hb]))⟩
      · refine ⟨3, iso_trans hsh (iso_diagScale ![1, 1, b, f]
          (fun i ↦ by fin_cases i <;> simp [hb, hf])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hb, hf]))⟩
  · have hsh := iso_trans (matSU4_annShift_12 (b := b) (d := 0) (c := c) (f := f) ha)
      (matSU4_annShift_13 ha)
    by_cases hf : f = 0
    · subst hf
      refine ⟨1, iso_trans hsh (iso_diagScale ![1, a, 1, 1]
        (fun i ↦ by fin_cases i <;> simp [ha])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ha]))⟩
    · have h13 : a ^ 2 * (f⁻¹ * (a ^ 2)⁻¹) * f = 1 := by field_simp [ha, hf]
      refine ⟨4, iso_trans hsh (iso_diagScale ![1, a, 1, a ^ 2 * f]
        (fun i ↦ by fin_cases i <;> simp [ha, hf])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ha, h13]))⟩

private theorem strictlyUpper4_caseB (a b c f g : ℂ) (hg : g ≠ 0) :
    ∃ k : Fin 12, Nonempty (OfMatrix (matSU4 a b c 0 f g) ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb; by_cases hc : c = 0
      · subst hc; by_cases hf : f = 0
        · subst hf
          refine ⟨1, iso_reindex_diagScale (perm4 ![2, 3, 0, 1] ![2, 3, 0, 1]) ![1, g, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hg])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg])⟩
        · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex f⁻¹
          obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex g⁻¹
          have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hf) hr₀
          have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hg) hr₁
          refine ⟨2, iso_reindex_diagScale (perm4 ![3, 0, 1, 2] ![1, 2, 3, 0]) ![r₀, r₁, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hr₀0, hr₁0])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hr₀, hr₁, hf, hg])⟩
      · by_cases hf : f = 0
        · subst hf
          obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex c⁻¹
          obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex g⁻¹
          have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hc) hr₀
          have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hg) hr₁
          refine ⟨2, iso_reindex_diagScale (perm4 ![0, 3, 1, 2] ![0, 2, 3, 1]) ![r₀, r₁, 1, 1]
            (fun i ↦ by fin_cases i <;> simp [hr₀0, hr₁0])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hr₀, hr₁, hc, hg])⟩
        · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex c⁻¹
          obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex f⁻¹
          obtain ⟨r₂, hr₂⟩ := exists_sqrt_complex g⁻¹
          have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hc) hr₀
          have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hf) hr₁
          have hr₂0 : r₂ ≠ 0 := sqrt_ne_zero_of_ne_zero (inv_ne_zero hg) hr₂
          refine ⟨5, iso_diagScale ![r₀, r₁, r₂, 1]
            (fun i ↦ by fin_cases i <;> simp [hr₀0, hr₁0, hr₂0])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hr₀, hr₁, hr₂, hc, hf, hg])⟩
    · have hsh := matSU4_annShift_23_of_d0 (a := 0) (c := c) (f := f) (g := g) hb
      by_cases hf : f = 0
      · subst hf
        refine ⟨4, iso_trans hsh (iso_reindex_diagScale (Equiv.swap 1 2) ![1, b, 1, b ^ 2 * g]
          (fun i ↦ by fin_cases i <;> simp [hb, hg])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hb];
              field_simp [hb, hg]))⟩
      · obtain ⟨r₂, hr₂⟩ := exists_sqrt_complex (b ^ 2 * g * f⁻¹)
        have hr₂0 : r₂ ≠ 0 := sqrt_ne_zero_of_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hg) (inv_ne_zero hf)) hr₂
        refine ⟨6, iso_trans hsh (iso_reindex_diagScale (Equiv.swap 1 2) ![1, b, r₂, b ^ 2 * g]
          (fun i ↦ by fin_cases i <;> simp [hb, hr₂0, hg])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hr₂, hb] <;>
              field_simp [hb, hf, hg]))⟩
  · have hsh := matSU4_annShift_13 (b := b) (c := c) (d := 0) (f := f) (g := g) ha
    by_cases hb : b = 0
    · subst hb; by_cases hf : f = 0
      · subst hf
        refine ⟨3, iso_trans hsh (iso_reindex_diagScale (Equiv.swap 1 2) ![1, 1, a, g]
          (fun i ↦ by fin_cases i <;> simp [ha, hg])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, ha, hg]))⟩
      · obtain ⟨r₂, hr₂⟩ := exists_sqrt_complex (a ^ 2 * f * g⁻¹)
        have hr₂0 : r₂ ≠ 0 := sqrt_ne_zero_of_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hf) (inv_ne_zero hg)) hr₂
        refine ⟨6, iso_trans hsh (iso_diagScale ![1, a, r₂, a ^ 2 * f]
          (fun i ↦ by fin_cases i <;> simp [ha, hr₂0, hf])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [hr₂, ha] <;> field_simp [ha, hf, hg]))⟩
    · by_cases hf : f = 0
      · subst hf
        refine ⟨4, iso_trans (iso_trans hsh (matSU4_annShift_21 hb))
          (iso_reindex_diagScale (Equiv.swap 1 2) ![1, b, 1, b ^ 2 * g]
            (fun i ↦ by fin_cases i <;> simp [hb, hg])
            (fun i j ↦ by
              fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hb];
                field_simp [hb, hg]))⟩
      · by_cases hΔ : f * a ^ 2 + g * b ^ 2 = 0
        · have h02 : b⁻¹ * Complex.I * b = Complex.I := by field_simp [hb]
          have h13 : a ^ 2 * (f⁻¹ * (a ^ 2)⁻¹) * f = 1 := by field_simp [ha, hf]
          have h23 : (Complex.I * b) ^ 2 * (f⁻¹ * (a ^ 2)⁻¹) * g = 1 := by
            have hgb : g * b ^ 2 = -(f * a ^ 2) := eq_neg_of_add_eq_zero_right hΔ
            rw [mul_pow, Complex.I_sq]; field_simp [ha, hf]; linear_combination -hgb
          refine ⟨7, iso_trans hsh (iso_diagScale ![1, a, -(Complex.I * b), a ^ 2 * f]
            (fun i ↦ by fin_cases i <;> simp [ha, hb, hf, Complex.I_ne_zero])
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ha, h02, h13, h23]))⟩
        · exact ⟨6, iso_trans hsh (blockMix2_mu4_6 hf hg hΔ)⟩

private theorem strictlyUpper4_caseC (a b c d f : ℂ) (hd : d ≠ 0) :
    ∃ k : Fin 12, Nonempty (OfMatrix (matSU4 a b c d f 0) ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  have hsh0 := matSU4_annShift_23 (a := a) (b := b) (c := c) (f := f) (g := 0) hd
  set c' := c - (f / d) * b
  by_cases ha : a = 0
  · subst ha; by_cases hc' : c' = 0
    · rw [hc'] at hsh0; by_cases hb : b = 0
      · subst hb
        refine ⟨1, iso_trans hsh0 (iso_reindex_diagScale (perm4 ![2, 0, 1, 3] ![1, 2, 0, 3])
          ![1, d, 1, 1] (fun i ↦ by fin_cases i <;> simp [hd])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hd]))⟩
      · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex (d * b⁻¹)
        have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (mul_ne_zero hd (inv_ne_zero hb)) hr₀
        have h02 : r₀ ^ 2 * d⁻¹ * b = 1 := by rw [hr₀]; field_simp [hb, hd]
        refine ⟨2, iso_trans hsh0 (iso_diagScale ![r₀, 1, d, 1]
          (fun i ↦ by fin_cases i <;> simp [hr₀0, hd])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hd, h02]))⟩
    · have hsh1 := matSU4_annShift_32 (b := b) (d := d) hc'
      refine ⟨3, iso_trans hsh0 (iso_trans hsh1
        (iso_reindex_diagScale (Equiv.swap 2 3) ![1, 1, c', d]
          (fun i ↦ by fin_cases i <;> simp [hc', hd])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;>
              field_simp [hc', hd])))⟩
  · have hsh := iso_trans hsh0 (iso_trans (matSU4_annShift_12 (b := b) (d := d) (c := c') ha)
      (matSU4_annShift_13 ha))
    refine ⟨4, iso_trans hsh (iso_reindex_diagScale (Equiv.swap 2 3) ![1, a, 1, a ^ 2 * d]
      (fun i ↦ by fin_cases i <;> simp [ha, hd])
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;> field_simp [ha, hd]))⟩

private theorem strictlyUpper4_caseD (a b c d f g : ℂ) (hd : d ≠ 0) (hg : g ≠ 0) :
    ∃ k : Fin 12, Nonempty (OfMatrix (matSU4 a b c d f g) ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  have hsh0 := matSU4_annShift_23 (a := a) (b := b) (c := c) (f := f) (g := g) hd
  set c' := c - (f / d) * b
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      by_cases hc' : c' = 0
      · rw [hc'] at hsh0
        refine ⟨4, iso_trans hsh0 (iso_reindex_diagScale (perm4 ![2, 0, 1, 3] ![1, 2, 0, 3])
          ![1, d, 1, d ^ 2 * g] (fun i ↦ by fin_cases i <;> simp [hd, hg])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd, hg]))⟩
      · obtain ⟨r₂, hr₂⟩ := exists_sqrt_complex (d ^ 2 * g * c'⁻¹)
        have hr₂0 : r₂ ≠ 0 := sqrt_ne_zero_of_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd) hg) (inv_ne_zero hc')) hr₂
        refine ⟨6, iso_trans hsh0 (iso_reindex_diagScale (perm4 ![2, 0, 1, 3] ![1, 2, 0, 3])
          ![1, d, r₂, d ^ 2 * g] (fun i ↦ by fin_cases i <;> simp [hd, hr₂0, hg])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [hr₂] <;> field_simp [hd, hc', hg]))⟩
    · by_cases hc' : c' = 0
      · rw [hc'] at hsh0
        obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex (d * b⁻¹)
        have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (mul_ne_zero hd (inv_ne_zero hb)) hr₀
        refine ⟨8, iso_trans hsh0 (iso_diagScale ![r₀, 1, d, d ^ 2 * g]
          (fun i ↦ by fin_cases i <;> simp [hr₀0, hd, hg])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [hr₀] <;> field_simp [hb, hd, hg]))⟩
      · let r₂ : ℂ := c' / (b * g)
        have hr₂0 : r₂ ≠ 0 := div_ne_zero hc' (mul_ne_zero hb hg)
        let r₃ : ℂ := r₂ ^ 2 * g
        have hr₃0 : r₃ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr₂0) hg
        obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex (r₂ * d⁻¹)
        obtain ⟨r₁, hr₁⟩ := exists_sqrt_complex (r₂ * b⁻¹)
        have hr₀0 : r₀ ≠ 0 := sqrt_ne_zero_of_ne_zero (mul_ne_zero hr₂0 (inv_ne_zero hd)) hr₀
        have hr₁0 : r₁ ≠ 0 := sqrt_ne_zero_of_ne_zero (mul_ne_zero hr₂0 (inv_ne_zero hb)) hr₁
        refine ⟨9, iso_trans hsh0 (iso_reindex_diagScale (Equiv.swap 0 1) ![r₀, r₁, r₂, r₃]
          (fun i ↦ by fin_cases i <;> simp [hr₀0, hr₁0, hr₂0, hr₃0])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hr₀, hr₁] <;>
              simp only [r₃, r₂] <;> field_simp [hb, hc', hd, hg]))⟩
  · have hsh1 := iso_trans hsh0 (matSU4_annShift_13 ha)
    by_cases hb : b = 0
    · subst hb
      refine ⟨10, iso_trans hsh1 (iso_diagScale ![1, a, a ^ 2 * d, a ^ 4 * d ^ 2 * g]
        (fun i ↦ by fin_cases i <;> simp [ha, hd, hg])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha, hd, hg]))⟩
    · obtain ⟨r₀, hr₀⟩ := exists_sqrt_complex (b / (a ^ 2 * d))
      have hr₀0 : r₀ ≠ 0 :=
        sqrt_ne_zero_of_ne_zero (div_ne_zero hb (mul_ne_zero (pow_ne_zero 2 ha) hd)) hr₀
      let r₁ : ℂ := r₀ ^ 2 * a
      let r₂ : ℂ := r₁ ^ 2 * d
      let r₃ : ℂ := r₂ ^ 2 * g
      have hr₁0 : r₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr₀0) ha
      have hr₂0 : r₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr₁0) hd
      have hr₃0 : r₃ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr₂0) hg
      refine ⟨11, iso_trans hsh1 (iso_diagScale ![r₀, r₁, r₂, r₃] ?_ ?_)⟩
      · intro i; fin_cases i <;> simp [hr₀0, hr₁0, hr₂0, hr₃0]
      · intro i j; fin_cases i <;> fin_cases j <;> simp
        · dsimp only [r₁]; field_simp [hr₀0, ha]
        · dsimp only [r₂, r₁]; field_simp [hr₀0, ha, hd]; rw [hr₀]; field_simp [ha, hd]
        · dsimp only [r₂]; field_simp [hr₁0, hd]
        · dsimp only [r₃]; field_simp [hr₂0, hg]

/-- Completeness of Table 1 in dimension 4: every algebra in $\mathcal{N}_4(\mathbb{C})$ is
isomorphic to $\mu_{4,k}$ for some `k : Fin 12` (`[HA_15, EL_16]`). -/
theorem exists_iso_mu4 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 4 A) :
    ∃ k : Fin 12, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  obtain ⟨M, hM, hup⟩ := exists_strictlyUpper_of_isNilpotentEvoAlg hA
  rw [eq_matSU4_of_strictlyUpper M hup] at hM
  set a := M 0 1; set b := M 0 2; set c := M 0 3; set d := M 1 2; set f := M 1 3; set g := M 2 3
  obtain ⟨k, hk⟩ : ∃ k : Fin 12,
      Nonempty (OfMatrix (matSU4 a b c d f g) ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
    by_cases hd : d = 0
    · by_cases hg : g = 0
      · obtain ⟨k, hk⟩ := strictlyUpper4_caseA a b c f
        exact ⟨k, by rwa [hd, hg]⟩
      · obtain ⟨k, hk⟩ := strictlyUpper4_caseB a b c f g hg
        exact ⟨k, by rwa [hd]⟩
    · by_cases hg : g = 0
      · obtain ⟨k, hk⟩ := strictlyUpper4_caseC a b c d f hd
        exact ⟨k, by rwa [hg]⟩
      · exact strictlyUpper4_caseD a b c d f g hd hg
  exact ⟨k, iso_trans hM hk⟩

/-- Completeness and uniqueness of Table 1 in dimension 4: every algebra in
$\mathcal{N}_4(\mathbb{C})$ is isomorphic to a unique `mu4 k` (`k : Fin 12`). -/
theorem exists_unique_iso_mu4 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 4 A) :
    ∃! k : Fin 12, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu4 k)) := by
  obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu4 hA
  refine ⟨k, ⟨ek⟩, fun j ⟨ej⟩ ↦ ?_⟩
  by_contra hne
  exact (pairwise_not_algEquiv_mu4 j k hne).false (ej.symm.trans ek)

end Dim4

end Papers.arxiv_2512_07002
