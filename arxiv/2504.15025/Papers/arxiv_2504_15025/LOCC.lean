module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.EntanglementBellBounds

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef

/-!
# LOCC Maps and Information-Theoretic Monotonicity (`arXiv:2504.15025`, Def. 2.1)

This module formalizes finite-round local operations and classical communication (LOCC) maps
(Definition 2.1, `main.tex:230–237`) as an inductive type of interactive two-party quantum
instrument protocols, proves every LOCC map admits a separable Kraus representation, and
establishes density-matrix preservation, separability preservation, monotonicity of the relative
entropy of entanglement `E_R`, trace-distance contraction, and the maximally-entangled conversion
bound `F(Γ(Φ_α), Φ_β) ≤ |α| / |β|`.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section KroneckerHelpers

theorem kronecker_conjTranspose {α α' β β' : Type*}
    (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [conjTranspose_apply, kroneckerMap_apply, star_mul']

theorem kronecker_mul {α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Fintype α₂] [Fintype β₂]
    (A₁ : Matrix α₁ α₂ ℂ) (A₂ : Matrix α₂ α₃ ℂ)
    (B₁ : Matrix β₁ β₂ ℂ) (B₂ : Matrix β₂ β₃ ℂ) :
    (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) = (A₁ * A₂) ⊗ₖ (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₃, j₃⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i₂ _ => by ring

theorem kronecker_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [kroneckerMap_apply, Matrix.one_apply, ha, hb]

private theorem kronecker_sum_left {α α' β β' ι : Type*} (s : Finset ι)
    (A : ι → Matrix α' α ℂ) (B : Matrix β' β ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum_right {α α' β β' ι : Type*} (s : Finset ι)
    (A : Matrix α' α ℂ) (B : ι → Matrix β' β ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem trace_kronecker {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

end KroneckerHelpers

universe u

section LOCCMap

/-! ### Definition 2.1: Finite-round LOCC maps (`main.tex:230–237`) -/

/-- **LOCC map** (Definition 2.1, `main.tex:230–237`): a finite-round two-party interactive protocol
mapping bipartite states on `α × β` to bipartite states on `α' × β'`.
* `localOp`: Alice applies a local CPTP channel `{A_i}` and Bob applies `{B_j}`.
* `aliceMsg`: Alice applies a finite local quantum instrument `{K_x}` (`∑ x, K_xᴴ K_x = 1`),
  sends classical outcome `x` to Bob, and both continue with protocol `cont x`.
* `bobMsg`: Bob applies a finite local quantum instrument `{L_y}` (`∑ y, L_yᴴ L_y = 1`),
  sends classical outcome `y` to Alice, and both continue with protocol `cont y`. -/
inductive LOCCMap :
    ∀ (α β α' β' : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'], Type (u + 1)
  | localOp {α β α' β' : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
      (kA kB : ℕ) (A : Fin kA → Matrix α' α ℂ) (B : Fin kB → Matrix β' β ℂ)
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
      LOCCMap α β α' β'
  | aliceMsg {α β α' β' : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
      (m : ℕ) (γ : Type u) [Fintype γ] [DecidableEq γ]
      (K : Fin m → Matrix γ α ℂ) (hK : ∑ x, (K x)ᴴ * K x = 1)
      (cont : Fin m → LOCCMap γ β α' β') :
      LOCCMap α β α' β'
  | bobMsg {α β α' β' : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
      (m : ℕ) (δ : Type u) [Fintype δ] [DecidableEq δ]
      (L : Fin m → Matrix δ β ℂ) (hL : ∑ y, (L y)ᴴ * L y = 1)
      (cont : Fin m → LOCCMap α δ α' β') :
      LOCCMap α β α' β'

/-- Action of an LOCC map on a bipartite operator `ρ` on `α × β`. -/
def LOCCMap.apply {α β α' β' : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] :
    LOCCMap α β α' β' → Matrix (α × β) (α × β) ℂ → Matrix (α' × β') (α' × β') ℂ
  | @LOCCMap.localOp _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B _ _, ρ =>
      ∑ i, ∑ j, (A i ⊗ₖ B j) * ρ * (A i ⊗ₖ B j)ᴴ
  | @LOCCMap.aliceMsg _ β _ _ _ _ _ _ _ _ _ _ _ _ _ _ K _ cont, ρ =>
      ∑ x, (cont x).apply ((K x ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (K x ⊗ₖ (1 : Matrix β β ℂ))ᴴ)
  | @LOCCMap.bobMsg α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ cont, ρ =>
      ∑ y, (cont y).apply (((1 : Matrix α α ℂ) ⊗ₖ L y) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ L y)ᴴ)

theorem LOCCMap.apply_localOp {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (kA kB : ℕ) (A : Fin kA → Matrix α' α ℂ) (B : Fin kB → Matrix β' β ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    (LOCCMap.localOp kA kB A B hA hB).apply ρ =
      ∑ i, ∑ j, (A i ⊗ₖ B j) * ρ * (A i ⊗ₖ B j)ᴴ := by
  rfl

theorem LOCCMap.apply_aliceMsg {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (m : ℕ) (γ : Type u) [Fintype γ] [DecidableEq γ]
    (K : Fin m → Matrix γ α ℂ) (hK : ∑ x, (K x)ᴴ * K x = 1)
    (cont : Fin m → LOCCMap γ β α' β') (ρ : Matrix (α × β) (α × β) ℂ) :
    (LOCCMap.aliceMsg m γ K hK cont).apply ρ =
      ∑ x, (cont x).apply ((K x ⊗ₖ 1) * ρ * (K x ⊗ₖ 1)ᴴ) := by
  rfl

theorem LOCCMap.apply_bobMsg {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (m : ℕ) (δ : Type u) [Fintype δ] [DecidableEq δ]
    (L : Fin m → Matrix δ β ℂ) (hL : ∑ y, (L y)ᴴ * L y = 1)
    (cont : Fin m → LOCCMap α δ α' β') (ρ : Matrix (α × β) (α × β) ℂ) :
    (LOCCMap.bobMsg m δ L hL cont).apply ρ =
      ∑ y, (cont y).apply ((1 ⊗ₖ L y) * ρ * (1 ⊗ₖ L y)ᴴ) := by
  rfl

theorem LOCCMap.apply_add {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') (ρ σ : Matrix (α × β) (α × β) ℂ) :
    Γ.apply (ρ + σ) = Γ.apply ρ + Γ.apply σ := by
  induction Γ with
  | localOp kA kB A B hA hB =>
    simp only [LOCCMap.apply_localOp, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  | aliceMsg m γ K hK cont ih =>
    simp only [LOCCMap.apply_aliceMsg, Matrix.mul_add, Matrix.add_mul, ih, Finset.sum_add_distrib]
  | bobMsg m δ L hL cont ih =>
    simp only [LOCCMap.apply_bobMsg, Matrix.mul_add, Matrix.add_mul, ih, Finset.sum_add_distrib]

theorem LOCCMap.apply_zero {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') : Γ.apply 0 = 0 := by
  induction Γ with
  | localOp kA kB A B hA hB =>
    simp [LOCCMap.apply_localOp]
  | aliceMsg m γ K hK cont ih =>
    simp [LOCCMap.apply_aliceMsg, ih]
  | bobMsg m δ L hL cont ih =>
    simp [LOCCMap.apply_bobMsg, ih]

theorem LOCCMap.apply_smul {α β α' β' : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') (c : ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Γ.apply (c • ρ) = c • Γ.apply ρ := by
  induction Γ with
  | localOp kA kB A B hA hB =>
    simp only [LOCCMap.apply_localOp, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  | aliceMsg m γ K hK cont ih =>
    simp only [LOCCMap.apply_aliceMsg, Matrix.mul_smul, Matrix.smul_mul, ih, Finset.smul_sum]
  | bobMsg m δ L hL cont ih =>
    simp only [LOCCMap.apply_bobMsg, Matrix.mul_smul, Matrix.smul_mul, ih, Finset.smul_sum]

theorem LOCCMap.apply_sum {α β α' β' : Type u} {ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') (s : Finset ι) (f : ι → Matrix (α × β) (α × β) ℂ) :
    Γ.apply (∑ i ∈ s, f i) = ∑ i ∈ s, Γ.apply (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Γ.apply_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Γ.apply_add, ih, Finset.sum_insert ha]

/-- The identity LOCC map on `α × β`. -/
def LOCCMap.id (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    LOCCMap α β α β :=
  .localOp 1 1 (fun _ => 1) (fun _ => 1) (by simp) (by simp)

theorem LOCCMap.id_apply {α β : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : (LOCCMap.id α β).apply ρ = ρ := by
  simp [LOCCMap.id, LOCCMap.apply_localOp]

/-- Sequential composition `Γ₂ ∘ Γ₁` of two LOCC maps. -/
def LOCCMap.comp {α β α' β' α'' β'' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    [Fintype α''] [DecidableEq α''] [Fintype β''] [DecidableEq β'']
    (Γ₂ : LOCCMap α' β' α'' β'') : LOCCMap α β α' β' → LOCCMap α β α'' β''
  | @LOCCMap.localOp _ _ α' β' _ _ _ _ _ _ _ _ kA kB A B hA hB =>
      .aliceMsg kA α' A hA fun _ => .bobMsg kB β' B hB fun _ => Γ₂
  | @LOCCMap.aliceMsg _ _ _ _ _ _ _ _ _ _ _ _ m γ _ _ K hK cont =>
      .aliceMsg m γ K hK fun x => Γ₂.comp (cont x)
  | @LOCCMap.bobMsg _ _ _ _ _ _ _ _ _ _ _ _ m δ _ _ L hL cont =>
      .bobMsg m δ L hL fun y => Γ₂.comp (cont y)

theorem LOCCMap.comp_apply {α β α' β' α'' β'' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    [Fintype α''] [DecidableEq α''] [Fintype β''] [DecidableEq β'']
    (Γ₂ : LOCCMap α' β' α'' β'') (Γ₁ : LOCCMap α β α' β')
    (ρ : Matrix (α × β) (α × β) ℂ) :
    (Γ₂.comp Γ₁).apply ρ = Γ₂.apply (Γ₁.apply ρ) := by
  induction Γ₁ with
  | localOp kA kB A B hA hB =>
    simp only [LOCCMap.comp, LOCCMap.apply_aliceMsg, LOCCMap.apply_bobMsg, LOCCMap.apply_localOp]
    rw [Γ₂.apply_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Γ₂.apply_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, kronecker_conjTranspose, kronecker_conjTranspose, kronecker_conjTranspose,
      conjTranspose_one, kronecker_mul, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | aliceMsg m γ K hK cont ih =>
    simp only [LOCCMap.comp, LOCCMap.apply_aliceMsg, ih, Γ₂.apply_sum]
  | bobMsg m δ L hL cont ih =>
    simp only [LOCCMap.comp, LOCCMap.apply_bobMsg, ih, Γ₂.apply_sum]

/-- Local basis reindexing `eA × eB` implemented as an LOCC map. -/
def LOCCMap.reindex {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') : LOCCMap α β α' β' :=
  let UA : Matrix α' α ℂ := Matrix.of fun a' a => if eA a = a' then 1 else 0
  let UB : Matrix β' β ℂ := Matrix.of fun b' b => if eB b = b' then 1 else 0
  .localOp 1 1 (fun _ => UA) (fun _ => UB)
    (by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      ext a₁ a₂
      simp only [Matrix.mul_apply, conjTranspose_apply, UA, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eA a₁)]
      · by_cases h : a₁ = a₂
        · subst h; simp
        · have hne : eA a₂ ≠ eA a₁ := fun h' => h (eA.injective h'.symm)
          simp [h, hne]
      · intro a' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      ext b₁ b₂
      simp only [Matrix.mul_apply, conjTranspose_apply, UB, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eB b₁)]
      · by_cases h : b₁ = b₂
        · subst h; simp
        · have hne : eB b₂ ≠ eB b₁ := fun h' => h (eB.injective h'.symm)
          simp [h, hne]
      · intro b' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h)

theorem LOCCMap.reindex_apply {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') (ρ : Matrix (α × β) (α × β) ℂ) :
    (LOCCMap.reindex eA eB).apply ρ =
      Matrix.reindex (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) ρ := by
  ext ⟨a₁', b₁'⟩ ⟨a₂', b₂'⟩
  simp only [LOCCMap.reindex, LOCCMap.apply_localOp, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map_apply]
  rw [Finset.sum_eq_single (eA.symm a₂', eB.symm b₂')]
  · rw [Finset.sum_eq_single (eA.symm a₁', eB.symm b₁')]
    · simp
    · rintro ⟨a, b⟩ _ hne
      have : ¬(eA a = a₁' ∧ eB b = b₁') := by
        rintro ⟨rfl, rfl⟩; exact hne (by simp)
      by_cases ha : eA a = a₁'
      · have hb : eB b ≠ b₁' := fun hb => this ⟨ha, hb⟩
        simp [ha, hb]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨a, b⟩ _ hne
    have : ¬(eA a = a₂' ∧ eB b = b₂') := by
      rintro ⟨rfl, rfl⟩; exact hne (by simp)
    by_cases ha : eA a = a₂'
    · have hb : eB b ≠ b₂' := fun hb => this ⟨ha, hb⟩
      simp [ha, hb]
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convex mixture of a finite family of LOCC maps (Alice samples a classical index and broadcasts
it to Bob). -/
noncomputable def LOCCMap.mix {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (k : ℕ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (Γ : Fin k → LOCCMap α β α' β') : LOCCMap α β α' β' :=
  .aliceMsg k α (fun i => ((Real.sqrt (p i) : ℝ) : ℂ) • (1 : Matrix α α ℂ))
    (by
      have h1 : ∀ i : Fin k,
          (((Real.sqrt (p i) : ℝ) : ℂ) • (1 : Matrix α α ℂ))ᴴ *
            (((Real.sqrt (p i) : ℝ) : ℂ) • (1 : Matrix α α ℂ)) =
          ((p i : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
        intro i
        rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hp i)]
      simp_rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul])
    Γ

theorem LOCCMap.mix_apply {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (k : ℕ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (Γ : Fin k → LOCCMap α β α' β') (ρ : Matrix (α × β) (α × β) ℂ) :
    (LOCCMap.mix k p hp hsum Γ).apply ρ = ∑ i, (p i : ℂ) • (Γ i).apply ρ := by
  simp only [LOCCMap.mix, LOCCMap.apply_aliceMsg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hK : (((Real.sqrt (p i) : ℝ) : ℂ) • (1 : Matrix α α ℂ)) ⊗ₖ (1 : Matrix β β ℂ) =
      ((Real.sqrt (p i) : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) := by
    rw [Matrix.smul_kronecker, kronecker_one_one]
  rw [hK, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp i), (Γ i).apply_smul]

/-- Constant local preparation of a fixed product state `ρA ⊗ₖ ρB`. -/
private theorem exists_localKraus_const {α α' : Type u}
    [Fintype α] [DecidableEq α] [Fintype α']
    {ρA : Matrix α' α' ℂ} (hA : IsDensityMatrix ρA) :
    ∃ (k : ℕ) (K : Fin k → Matrix α' α ℂ),
      (∑ i, (K i)ᴴ * K i = 1) ∧
      (∀ M : Matrix α α ℂ, ∑ i, K i * M * (K i)ᴴ = M.trace • ρA) := by
  classical
  let hH := hA.posSemidef.isHermitian
  let U : Matrix α' α' ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hspec : ρA = U * diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hlam_sum : ∑ j : α', (lam j : ℂ) = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    simpa only [hA.trace_eq_one, RCLike.ofReal_eq_complex_ofReal] using htr.symm
  let e : α' × α ≃ Fin (Fintype.card (α' × α)) := Fintype.equivFin (α' × α)
  let K : Fin (Fintype.card (α' × α)) → Matrix α' α ℂ := fun idx =>
    let p := e.symm idx
    Matrix.of fun r c => if c = p.2 then (Real.sqrt (lam p.1) : ℂ) * U r p.1 else 0
  refine ⟨Fintype.card (α' × α), K, ?_, ?_⟩
  · ext c₁ c₂
    rw [Matrix.sum_apply]
    have hreidx : ∑ idx : Fin (Fintype.card (α' × α)), ((K idx)ᴴ * K idx) c₁ c₂ =
        ∑ p : α' × α, ((K (e p))ᴴ * K (e p)) c₁ c₂ :=
      Fintype.sum_equiv e.symm (fun idx => ((K idx)ᴴ * K idx) c₁ c₂)
        (fun p => ((K (e p))ᴴ * K (e p)) c₁ c₂) fun idx => by simp
    rw [hreidx, Fintype.sum_prod_type]
    have hterm : ∀ j : α', ∀ a : α,
        ((K (e (j, a)))ᴴ * K (e (j, a))) c₁ c₂ =
          if c₁ = a ∧ c₂ = a then (lam j : ℂ) else 0 := by
      intro j a
      simp only [K, Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
      by_cases h1 : c₁ = a <;> by_cases h2 : c₂ = a
      · simp only [h1, h2, ↓reduceIte, and_self, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hcol : ∑ r : α', (starRingEnd ℂ) (U r j) * U r j = 1 := by
          have hmul : (Uᴴ * U) j j = 1 := by
            have hU : Uᴴ * U = 1 := by
              simpa only [Unitary.coe_star, star_eq_conjTranspose] using
                Unitary.coe_star_mul_self hH.eigenvectorUnitary
            rw [hU, Matrix.one_apply_eq]
          simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def] using hmul
        have hsq : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.posSemidef.eigenvalues_nonneg j)]
        calc
          ∑ r : α', (Real.sqrt (lam j) : ℂ) * (starRingEnd ℂ) (U r j) *
              ((Real.sqrt (lam j) : ℂ) * U r j)
            = ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) *
                ∑ r : α', (starRingEnd ℂ) (U r j) * U r j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = (lam j : ℂ) := by rw [hsq, hcol, mul_one]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    by_cases h12 : c₁ = c₂
    · subst h12
      simp only [and_self, Matrix.one_apply_eq]
      have hinner : ∀ j : α', (∑ a : α, if c₁ = a then (lam j : ℂ) else 0) = (lam j : ℂ) := by
        intro j
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, hlam_sum]
    · simp only [Matrix.one_apply_ne h12]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
      have : ¬(c₁ = a ∧ c₂ = a) := fun ⟨h1, h2⟩ => h12 (h1.trans h2.symm)
      simp [this]
  · intro M
    ext r₁ r₂
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hreidx : ∑ idx : Fin (Fintype.card (α' × α)), (K idx * M * (K idx)ᴴ) r₁ r₂ =
        ∑ p : α' × α, (K (e p) * M * (K (e p))ᴴ) r₁ r₂ :=
      Fintype.sum_equiv e.symm (fun idx => (K idx * M * (K idx)ᴴ) r₁ r₂)
        (fun p => (K (e p) * M * (K (e p))ᴴ) r₁ r₂) fun idx => by simp
    rw [hreidx, Fintype.sum_prod_type]
    have hterm : ∀ j : α', ∀ a : α,
        (K (e (j, a)) * M * (K (e (j, a)))ᴴ) r₁ r₂ =
          M a a * (U r₁ j * (lam j : ℂ) * star (U r₂ j)) := by
      intro j a
      simp only [K, Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
          have hsq : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.posSemidef.eigenvalues_nonneg j)]
          calc
            (Real.sqrt (lam j) : ℂ) * U r₁ j * M a a *
                ((Real.sqrt (lam j) : ℂ) * (starRingEnd ℂ) (U r₂ j))
              = M a a * (U r₁ j * ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) *
                  (starRingEnd ℂ) (U r₂ j)) := by ring
            _ = M a a * (U r₁ j * (lam j : ℂ) * (starRingEnd ℂ) (U r₂ j)) := by rw [hsq]
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    have hspec_ent : ∑ j : α', U r₁ j * (lam j : ℂ) * star (U r₂ j) = ρA r₁ r₂ := by
      rw [hspec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, conjTranspose_apply]
    rw [hspec_ent]
    rfl

/-- Every separable bipartite state `σ` can be prepared from any input density matrix by an LOCC
map (with zero initial entanglement). -/
theorem exists_loccMap_const_of_isSeparable {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    {σ : Matrix (α' × β') (α' × β') ℂ} (hσ : IsSeparable σ) :
    ∃ Γ : LOCCMap α β α' β', ∀ ρ, IsDensityMatrix ρ → Γ.apply ρ = σ := by
  classical
  have hmem : σ ∈ convexHull ℝ {M : Matrix (α' × β') (α' × β') ℂ | IsProductState M} := by
    rw [← separableStates_eq_convexHull]
    exact isSeparable_iff_mem_separableStates.mp hσ
  rw [_root_.convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hmem
  let e : t ≃ Fin t.card := (Fintype.equivFin t).trans (finCongr (Fintype.card_coe t))
  have hprod : ∀ i : Fin t.card, ∃ Γ : LOCCMap α β α' β',
      ∀ ρ, IsDensityMatrix ρ → Γ.apply ρ = z (e.symm i).1 := by
    intro i
    obtain ⟨ρA, ρB, hA, hB, hEq⟩ := isProductState_iff.mp (hz (e.symm i).1 (e.symm i).2)
    obtain ⟨kA, KA, hKA, hKA_eval⟩ := exists_localKraus_const (α := α) hA
    obtain ⟨kB, KB, hKB, hKB_eval⟩ := exists_localKraus_const (α := β) hB
    refine ⟨.localOp kA kB KA KB hKA hKB, fun ρ hρ => ?_⟩
    rw [hEq]
    have hKA_sum : ∀ M : Matrix α α ℂ, ∑ a : Fin kA, KA a * M * (KA a)ᴴ = M.trace • ρA := hKA_eval
    have hKB_sum : ∀ N : Matrix β β ℂ, ∑ b : Fin kB, KB b * N * (KB b)ᴴ = N.trace • ρB := hKB_eval
    have hbasis : ∀ (a₁ a₂ : α) (b₁ b₂ : β),
        ∑ iA, ∑ iB, (KA iA ⊗ₖ KB iB) *
            (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) *
            (KA iA ⊗ₖ KB iB)ᴴ =
          (if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) • (ρA ⊗ₖ ρB) := by
      intro a₁ a₂ b₁ b₂
      have hterm : ∀ iA iB,
          (KA iA ⊗ₖ KB iB) *
              (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) *
              (KA iA ⊗ₖ KB iB)ᴴ =
            (KA iA * Matrix.single a₁ a₂ (1 : ℂ) * (KA iA)ᴴ) ⊗ₖ
              (KB iB * Matrix.single b₁ b₂ (1 : ℂ) * (KB iB)ᴴ) := by
        intro iA iB
        rw [kronecker_conjTranspose, kronecker_mul, kronecker_mul]
      simp_rw [hterm, ← kronecker_sum_right, ← kronecker_sum_left, hKA_sum, hKB_sum,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      congr 1
      have htrA : (Matrix.single a₁ a₂ (1 : ℂ)).trace = if a₁ = a₂ then 1 else 0 := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single a₁]
        · simp [eq_comm]
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htrB : (Matrix.single b₁ b₂ (1 : ℂ)).trace = if b₁ = b₂ then 1 else 0 := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b₁]
        · simp [eq_comm]
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htrA, htrB]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    have hρ_expand : ρ = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
        ρ (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single b₂]
            · simp
            · intro b' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlin : (LOCCMap.localOp kA kB KA KB hKA hKB).apply ρ =
        ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
          ρ (a₁, b₁) (a₂, b₂) •
            ((if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) • (ρA ⊗ₖ ρB)) := by
      conv_lhs => rw [hρ_expand]
      let Γ₀ := LOCCMap.localOp kA kB KA KB hKA hKB
      change Γ₀.apply _ = _
      simp_rw [Γ₀.apply_sum, Γ₀.apply_smul]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [LOCCMap.apply_localOp, hbasis]
    rw [hlin]
    have hsimp : ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
          ρ (a₁, b₁) (a₂, b₂) •
            ((if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) • (ρA ⊗ₖ ρB)) =
        ρ.trace • (ρA ⊗ₖ ρB) := by
      have hdiag : ∀ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
            ρ (a₁, b₁) (a₂, b₂) •
              ((if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) • (ρA ⊗ₖ ρB)) =
          ∑ b₁ : β, ρ (a₁, b₁) (a₁, b₁) • (ρA ⊗ₖ ρB) := by
        intro a₁
        rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂ _ hne
          exact Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => by
            simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdiag, ← Finset.sum_smul]
      congr 1
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    rw [hsimp, hρ.trace_eq_one, one_smul]
  choose Γs hΓs using hprod
  let p : Fin t.card → ℝ := fun i => w (e.symm i).1
  have hp0 : ∀ i, 0 ≤ p i := fun i => hw0 _ (e.symm i).2
  have hp1 : ∑ i, p i = 1 := by
    have h1 : ∑ i : Fin t.card, w (e.symm i).1 = ∑ x : t, w x.1 :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [← hw1, ← Finset.sum_attach t w]
    exact h1
  refine ⟨LOCCMap.mix t.card p hp0 hp1 Γs, fun ρ hρ => ?_⟩
  rw [LOCCMap.mix_apply]
  have h2 : ∑ i : Fin t.card, (p i : ℂ) • (Γs i).apply ρ =
      ∑ i : Fin t.card, w (e.symm i).1 • z (e.symm i).1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΓs i ρ hρ]
    ext a b; simp [p, Complex.real_smul]
  rw [h2]
  simp only [Finset.centerMass, hw1, inv_one, one_smul]
  rw [← Finset.sum_attach t (fun x => w x • z x)]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- **Separable Kraus representation**: every finite-round LOCC map admits finitely many product
Kraus operators `A_i ⊗ₖ B_i` satisfying `∑ i, (A_i ⊗ₖ B_i)ᴴ * (A_i ⊗ₖ B_i) = 1`. -/
theorem LOCCMap.exists_sepKraus {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') :
    ∃ (k : ℕ) (A : Fin k → Matrix α' α ℂ) (B : Fin k → Matrix β' β ℂ),
      (∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = 1) ∧
      (∀ ρ, Γ.apply ρ = ∑ i, (A i ⊗ₖ B i) * ρ * (A i ⊗ₖ B i)ᴴ) := by
  classical
  induction Γ with
  | localOp kA kB A B hA hB =>
    let e : Fin kA × Fin kB ≃ Fin (kA * kB) := finProdFinEquiv
    refine ⟨kA * kB, fun idx => A (e.symm idx).1, fun idx => B (e.symm idx).2, ?_, ?_⟩
    · have hsum : ∑ idx : Fin (kA * kB),
            (A (e.symm idx).1 ⊗ₖ B (e.symm idx).2)ᴴ * (A (e.symm idx).1 ⊗ₖ B (e.symm idx).2) =
          ∑ p : Fin kA × Fin kB, (A p.1 ⊗ₖ B p.2)ᴴ * (A p.1 ⊗ₖ B p.2) :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [kronecker_conjTranspose, kronecker_mul, ← kronecker_sum_right, ← kronecker_sum_left,
        hA, hB, kronecker_one_one]
    · intro ρ
      rw [LOCCMap.apply_localOp]
      have hsum : ∑ idx : Fin (kA * kB),
            (A (e.symm idx).1 ⊗ₖ B (e.symm idx).2) * ρ *
              (A (e.symm idx).1 ⊗ₖ B (e.symm idx).2)ᴴ =
          ∑ p : Fin kA × Fin kB, (A p.1 ⊗ₖ B p.2) * ρ * (A p.1 ⊗ₖ B p.2)ᴴ :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum, Fintype.sum_prod_type]
  | aliceMsg m γ K hK cont ih =>
    choose ks As Bs htp heval using ih
    let ι := Σ x : Fin m, Fin (ks x)
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι,
      fun idx => As (e.symm idx).1 (e.symm idx).2 * K (e.symm idx).1,
      fun idx => Bs (e.symm idx).1 (e.symm idx).2, ?_, ?_⟩
    · have hsum : ∑ idx : Fin (Fintype.card ι),
            ((As (e.symm idx).1 (e.symm idx).2 * K (e.symm idx).1) ⊗ₖ
              Bs (e.symm idx).1 (e.symm idx).2)ᴴ *
            ((As (e.symm idx).1 (e.symm idx).2 * K (e.symm idx).1) ⊗ₖ
              Bs (e.symm idx).1 (e.symm idx).2) =
          ∑ x : Fin m, ∑ i : Fin (ks x),
            ((As x i * K x) ⊗ₖ Bs x i)ᴴ * ((As x i * K x) ⊗ₖ Bs x i) := by
        rw [Fintype.sum_equiv e.symm _ (fun p : ι =>
          ((As p.1 p.2 * K p.1) ⊗ₖ Bs p.1 p.2)ᴴ * ((As p.1 p.2 * K p.1) ⊗ₖ Bs p.1 p.2))
          fun _ => rfl, Fintype.sum_sigma]
      rw [hsum]
      have hinner : ∀ x : Fin m,
          ∑ i : Fin (ks x), ((As x i * K x) ⊗ₖ Bs x i)ᴴ * ((As x i * K x) ⊗ₖ Bs x i) =
            ((K x)ᴴ * K x) ⊗ₖ (1 : Matrix _ _ ℂ) := by
        intro x
        have hfac : ∀ i : Fin (ks x),
            ((As x i * K x) ⊗ₖ Bs x i)ᴴ * ((As x i * K x) ⊗ₖ Bs x i) =
              (K x ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ * ((As x i ⊗ₖ Bs x i)ᴴ * (As x i ⊗ₖ Bs x i)) *
                (K x ⊗ₖ (1 : Matrix _ _ ℂ)) := by
          intro i
          simp only [kronecker_conjTranspose, conjTranspose_mul, conjTranspose_one, kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        calc
          ∑ i : Fin (ks x), ((As x i * K x) ⊗ₖ Bs x i)ᴴ * ((As x i * K x) ⊗ₖ Bs x i)
            = ∑ i : Fin (ks x), (K x ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ *
                ((As x i ⊗ₖ Bs x i)ᴴ * (As x i ⊗ₖ Bs x i)) * (K x ⊗ₖ (1 : Matrix _ _ ℂ)) :=
              Finset.sum_congr rfl fun i _ => hfac i
          _ = (K x ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ *
                (∑ i : Fin (ks x), (As x i ⊗ₖ Bs x i)ᴴ * (As x i ⊗ₖ Bs x i)) *
                (K x ⊗ₖ (1 : Matrix _ _ ℂ)) := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum]
          _ = ((K x)ᴴ * K x) ⊗ₖ (1 : Matrix _ _ ℂ) := by
              rw [htp x, Matrix.mul_one, kronecker_conjTranspose, conjTranspose_one, kronecker_mul,
                Matrix.one_mul]
      simp_rw [hinner, ← kronecker_sum_left, hK, kronecker_one_one]
    · intro ρ
      rw [LOCCMap.apply_aliceMsg]
      have hsum : ∑ idx : Fin (Fintype.card ι),
            ((As (e.symm idx).1 (e.symm idx).2 * K (e.symm idx).1) ⊗ₖ
              Bs (e.symm idx).1 (e.symm idx).2) * ρ *
            ((As (e.symm idx).1 (e.symm idx).2 * K (e.symm idx).1) ⊗ₖ
              Bs (e.symm idx).1 (e.symm idx).2)ᴴ =
          ∑ x : Fin m, ∑ i : Fin (ks x),
            ((As x i * K x) ⊗ₖ Bs x i) * ρ * ((As x i * K x) ⊗ₖ Bs x i)ᴴ := by
        rw [Fintype.sum_equiv e.symm _ (fun p : ι =>
          ((As p.1 p.2 * K p.1) ⊗ₖ Bs p.1 p.2) * ρ * ((As p.1 p.2 * K p.1) ⊗ₖ Bs p.1 p.2)ᴴ)
          fun _ => rfl, Fintype.sum_sigma]
      rw [hsum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [heval x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : (As x i * K x) ⊗ₖ Bs x i =
          (As x i ⊗ₖ Bs x i) * (K x ⊗ₖ (1 : Matrix _ _ ℂ)) := by
        rw [kronecker_mul, Matrix.mul_one]
      rw [hprod, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  | bobMsg m δ L hL cont ih =>
    choose ks As Bs htp heval using ih
    let ι := Σ y : Fin m, Fin (ks y)
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι,
      fun idx => As (e.symm idx).1 (e.symm idx).2,
      fun idx => Bs (e.symm idx).1 (e.symm idx).2 * L (e.symm idx).1, ?_, ?_⟩
    · have hsum : ∑ idx : Fin (Fintype.card ι),
            (As (e.symm idx).1 (e.symm idx).2 ⊗ₖ
              (Bs (e.symm idx).1 (e.symm idx).2 * L (e.symm idx).1))ᴴ *
            (As (e.symm idx).1 (e.symm idx).2 ⊗ₖ
              (Bs (e.symm idx).1 (e.symm idx).2 * L (e.symm idx).1)) =
          ∑ y : Fin m, ∑ i : Fin (ks y),
            (As y i ⊗ₖ (Bs y i * L y))ᴴ * (As y i ⊗ₖ (Bs y i * L y)) := by
        rw [Fintype.sum_equiv e.symm _ (fun p : ι =>
          (As p.1 p.2 ⊗ₖ (Bs p.1 p.2 * L p.1))ᴴ * (As p.1 p.2 ⊗ₖ (Bs p.1 p.2 * L p.1)))
          fun _ => rfl, Fintype.sum_sigma]
      rw [hsum]
      have hinner : ∀ y : Fin m,
          ∑ i : Fin (ks y), (As y i ⊗ₖ (Bs y i * L y))ᴴ * (As y i ⊗ₖ (Bs y i * L y)) =
            (1 : Matrix _ _ ℂ) ⊗ₖ ((L y)ᴴ * L y) := by
        intro y
        have hfac : ∀ i : Fin (ks y),
            (As y i ⊗ₖ (Bs y i * L y))ᴴ * (As y i ⊗ₖ (Bs y i * L y)) =
              ((1 : Matrix _ _ ℂ) ⊗ₖ L y)ᴴ * ((As y i ⊗ₖ Bs y i)ᴴ * (As y i ⊗ₖ Bs y i)) *
                ((1 : Matrix _ _ ℂ) ⊗ₖ L y) := by
          intro i
          simp only [kronecker_conjTranspose, conjTranspose_mul, conjTranspose_one, kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        calc
          ∑ i : Fin (ks y), (As y i ⊗ₖ (Bs y i * L y))ᴴ * (As y i ⊗ₖ (Bs y i * L y))
            = ∑ i : Fin (ks y), ((1 : Matrix _ _ ℂ) ⊗ₖ L y)ᴴ *
                ((As y i ⊗ₖ Bs y i)ᴴ * (As y i ⊗ₖ Bs y i)) * ((1 : Matrix _ _ ℂ) ⊗ₖ L y) :=
              Finset.sum_congr rfl fun i _ => hfac i
          _ = ((1 : Matrix _ _ ℂ) ⊗ₖ L y)ᴴ *
                (∑ i : Fin (ks y), (As y i ⊗ₖ Bs y i)ᴴ * (As y i ⊗ₖ Bs y i)) *
                ((1 : Matrix _ _ ℂ) ⊗ₖ L y) := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum]
          _ = (1 : Matrix _ _ ℂ) ⊗ₖ ((L y)ᴴ * L y) := by
              rw [htp y, Matrix.mul_one, kronecker_conjTranspose, conjTranspose_one, kronecker_mul,
                Matrix.one_mul]
      simp_rw [hinner, ← kronecker_sum_right, hL, kronecker_one_one]
    · intro ρ
      rw [LOCCMap.apply_bobMsg]
      have hsum : ∑ idx : Fin (Fintype.card ι),
            (As (e.symm idx).1 (e.symm idx).2 ⊗ₖ
              (Bs (e.symm idx).1 (e.symm idx).2 * L (e.symm idx).1)) * ρ *
            (As (e.symm idx).1 (e.symm idx).2 ⊗ₖ
              (Bs (e.symm idx).1 (e.symm idx).2 * L (e.symm idx).1))ᴴ =
          ∑ y : Fin m, ∑ i : Fin (ks y),
            (As y i ⊗ₖ (Bs y i * L y)) * ρ * (As y i ⊗ₖ (Bs y i * L y))ᴴ := by
        rw [Fintype.sum_equiv e.symm _ (fun p : ι =>
          (As p.1 p.2 ⊗ₖ (Bs p.1 p.2 * L p.1)) * ρ * (As p.1 p.2 ⊗ₖ (Bs p.1 p.2 * L p.1))ᴴ)
          fun _ => rfl, Fintype.sum_sigma]
      rw [hsum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [heval y]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : As y i ⊗ₖ (Bs y i * L y) =
          (As y i ⊗ₖ Bs y i) * ((1 : Matrix _ _ ℂ) ⊗ₖ L y) := by
        rw [kronecker_mul, Matrix.mul_one]
      rw [hprod, conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ### Preservation and monotonicity properties of LOCC maps -/

theorem LOCCMap.apply_posSemidef {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (Γ.apply ρ).PosSemidef := by
  obtain ⟨k, A, B, _, heval⟩ := Γ.exists_sepKraus
  rw [heval]
  exact Finset.sum_induction _ (fun M : Matrix (α' × β') (α' × β') ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) PosSemidef.zero
    fun i _ => hρ.mul_mul_conjTranspose_same (A i ⊗ₖ B i)

private theorem posSemidef_eq_zero_of_trace_eq_zero {γ : Type*} [Fintype γ]
    {M : Matrix γ γ ℂ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  let hH := hM.isHermitian
  have hsum : ∑ i : γ, hH.eigenvalues i = 0 := by
    have hre := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simp only [htr, Complex.zero_re, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] at hre
    exact hre.symm
  have heig : ∀ i : γ, hH.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  have hspec := hH.spectral_theorem
  have hdiag : diagonal (Complex.ofReal ∘ hH.eigenvalues) = (0 : Matrix γ γ ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, heig]
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, hdiag,
    Matrix.mul_zero, Matrix.zero_mul] using hspec

theorem LOCCMap.trace_apply {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') (ρ : Matrix (α × β) (α × β) ℂ) :
    (Γ.apply ρ).trace = ρ.trace := by
  obtain ⟨k, A, B, htp, heval⟩ := Γ.exists_sepKraus
  rw [heval, trace_sum]
  have hcyc : ∀ i : Fin k, ((A i ⊗ₖ B i) * ρ * (A i ⊗ₖ B i)ᴴ).trace =
      (((A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)) * ρ).trace := fun i => Matrix.trace_mul_cycle _ _ _
  simp_rw [hcyc]
  rw [← trace_sum, ← Matrix.sum_mul, htp, Matrix.one_mul]

theorem LOCCMap.isDensityMatrix_apply {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Γ.apply ρ) :=
  ⟨Γ.apply_posSemidef hρ.posSemidef, by rw [Γ.trace_apply, hρ.trace_eq_one]⟩

/-- Every LOCC map sends separable states to separable states. -/
theorem LOCCMap.isSeparable_apply {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') {σ : Matrix (α × β) (α × β) ℂ} (hσ : IsSeparable σ) :
    IsSeparable (Γ.apply σ) := by
  classical
  obtain ⟨k, A, B, htp, heval⟩ := Γ.exists_sepKraus
  have hprod : ∀ M : Matrix (α × β) (α × β) ℂ, IsProductState M →
      Γ.apply M ∈ separableStates α' β' := by
    intro M hM
    obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hM
    rw [heval]
    have hterm_eq : ∀ i : Fin k,
        (A i ⊗ₖ B i) * (ρA ⊗ₖ ρB) * (A i ⊗ₖ B i)ᴴ =
          (A i * ρA * (A i)ᴴ) ⊗ₖ (B i * ρB * (B i)ᴴ) := fun i => by
      rw [kronecker_conjTranspose, kronecker_mul, kronecker_mul]
    simp_rw [hterm_eq]
    let pA : Fin k → ℝ := fun i => (A i * ρA * (A i)ᴴ).trace.re
    let pB : Fin k → ℝ := fun i => (B i * ρB * (B i)ᴴ).trace.re
    have hpA0 : ∀ i, 0 ≤ pA i := fun i =>
      (Complex.nonneg_iff.mp (hA.posSemidef.mul_mul_conjTranspose_same (A i)).trace_nonneg).1
    have hpB0 : ∀ i, 0 ≤ pB i := fun i =>
      (Complex.nonneg_iff.mp (hB.posSemidef.mul_mul_conjTranspose_same (B i)).trace_nonneg).1
    have htrA : ∀ i, (A i * ρA * (A i)ᴴ).trace = (pA i : ℂ) := fun i =>
      Complex.ext rfl
        (Complex.nonneg_iff.mp (hA.posSemidef.mul_mul_conjTranspose_same (A i)).trace_nonneg).2.symm
    have htrB : ∀ i, (B i * ρB * (B i)ᴴ).trace = (pB i : ℂ) := fun i =>
      Complex.ext rfl
        (Complex.nonneg_iff.mp (hB.posSemidef.mul_mul_conjTranspose_same (B i)).trace_nonneg).2.symm
    let S := Finset.univ.filter fun i : Fin k => 0 < pA i * pB i
    have hsum_eq : ∑ i : Fin k, (A i * ρA * (A i)ᴴ) ⊗ₖ (B i * ρB * (B i)ᴴ) =
        ∑ i ∈ S, (pA i * pB i) •
          (((pA i)⁻¹ • (A i * ρA * (A i)ᴴ)) ⊗ₖ ((pB i)⁻¹ • (B i * ρB * (B i)ᴴ))) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin k => 0 < pA i * pB i) Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : 0 < pA i * pB i := (Finset.mem_filter.mp hi).2
        have hpA_pos : 0 < pA i := by
          rcases (hpA0 i).eq_or_lt with h0 | hlt
          · exfalso; rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
          · exact hlt
        have hpB_pos : 0 < pB i := by
          rcases (hpB0 i).eq_or_lt with h0 | hlt
          · exfalso; rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          · exact hlt
        ext ⟨a', b'⟩ ⟨a'', b''⟩
        simp only [Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul]
        have hinv : ((pA i : ℂ) * (pB i : ℂ)) * (((pA i : ℂ)⁻¹) * ((pB i : ℂ)⁻¹)) = 1 := by
          have ha : (pA i : ℂ) ≠ 0 := by exact_mod_cast hpA_pos.ne'
          have hb : (pB i : ℂ) ≠ 0 := by exact_mod_cast hpB_pos.ne'
          field_simp
        calc
          (A i * ρA * (A i)ᴴ) a' a'' * (B i * ρB * (B i)ᴴ) b' b''
            = (((pA i : ℂ) * (pB i : ℂ)) * (((pA i : ℂ)⁻¹) * ((pB i : ℂ)⁻¹))) *
                ((A i * ρA * (A i)ᴴ) a' a'' * (B i * ρB * (B i)ᴴ) b' b'') := by
              rw [hinv, one_mul]
          _ = ((pA i * pB i : ℝ) : ℂ) *
                (((pA i)⁻¹ : ℝ) * (A i * ρA * (A i)ᴴ) a' a'' *
                  (((pB i)⁻¹ : ℝ) * (B i * ρB * (B i)ᴴ) b' b'')) := by
              push_cast; ring
      · intro i _ hni
        have hle : pA i * pB i ≤ 0 := not_lt.mp (by simpa [S] using hni)
        have hzero : pA i * pB i = 0 := le_antisymm hle (mul_nonneg (hpA0 i) (hpB0 i))
        rcases mul_eq_zero.mp hzero with hA0 | hB0
        · have hM0 : A i * ρA * (A i)ᴴ = 0 := by
            have hpsd := hA.posSemidef.mul_mul_conjTranspose_same (A i)
            have htr0 : (A i * ρA * (A i)ᴴ).trace = 0 := by rw [htrA i, hA0]; simp
            exact posSemidef_eq_zero_of_trace_eq_zero hpsd htr0
          rw [hM0]; ext ⟨a', b'⟩ ⟨a'', b''⟩; simp [kroneckerMap_apply]
        · have hM0 : B i * ρB * (B i)ᴴ = 0 := by
            have hpsd := hB.posSemidef.mul_mul_conjTranspose_same (B i)
            have htr0 : (B i * ρB * (B i)ᴴ).trace = 0 := by rw [htrB i, hB0]; simp
            exact posSemidef_eq_zero_of_trace_eq_zero hpsd htr0
          rw [hM0]; ext ⟨a', b'⟩ ⟨a'', b''⟩; simp [kroneckerMap_apply]
    have hsum_w : ∑ i ∈ S, pA i * pB i = 1 := by
      have htot : (∑ i : Fin k, pA i * pB i : ℝ) = 1 := by
        have htr := Γ.trace_apply (ρA ⊗ₖ ρB)
        rw [heval] at htr
        simp_rw [hterm_eq] at htr
        rw [trace_sum, trace_kronecker, hA.trace_eq_one, hB.trace_eq_one, mul_one] at htr
        have hre := congrArg Complex.re htr
        simp only [Complex.one_re, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [trace_kronecker, htrA i, htrB i, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← htot]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
      exact le_antisymm (not_lt.mp (by simpa [S] using hni)) (mul_nonneg (hpA0 i) (hpB0 i))
    rw [hsum_eq, separableStates_eq_convexHull]
    have hcm := (convex_convexHull ℝ {X : Matrix (α' × β') (α' × β') ℂ | IsProductState X}).sum_mem
      (t := S) (w := fun i => pA i * pB i)
      (z := fun i => ((pA i)⁻¹ • (A i * ρA * (A i)ᴴ)) ⊗ₖ ((pB i)⁻¹ • (B i * ρB * (B i)ᴴ)))
      (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2) hsum_w
      (fun i hi => subset_convexHull _ _ <| by
        have hpos : 0 < pA i * pB i := (Finset.mem_filter.mp hi).2
        have hpA_pos : 0 < pA i := by
          rcases (hpA0 i).eq_or_lt with h0 | hlt
          · exfalso; rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
          · exact hlt
        have hpB_pos : 0 < pB i := by
          rcases (hpB0 i).eq_or_lt with h0 | hlt
          · exfalso; rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          · exact hlt
        refine isProductState_iff.mpr ⟨(pA i)⁻¹ • (A i * ρA * (A i)ᴴ),
          (pB i)⁻¹ • (B i * ρB * (B i)ᴴ), ?_, ?_, rfl⟩
        · refine ⟨(hA.posSemidef.mul_mul_conjTranspose_same (A i)).smul (inv_nonneg.mpr (hpA0 i)),
            ?_⟩
          rw [trace_smul, htrA i, Complex.real_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hpA_pos.ne', Complex.ofReal_one]
        · refine ⟨(hB.posSemidef.mul_mul_conjTranspose_same (B i)).smul (inv_nonneg.mpr (hpB0 i)),
            ?_⟩
          rw [trace_smul, htrB i, Complex.real_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hpB_pos.ne', Complex.ofReal_one])
    exact hcm
  have hmem : σ ∈ convexHull ℝ {M : Matrix (α × β) (α × β) ℂ | IsProductState M} := by
    rw [← separableStates_eq_convexHull]
    exact isSeparable_iff_mem_separableStates.mp hσ
  rw [_root_.convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hmem
  simp only [Finset.centerMass, hw1, inv_one, one_smul]
  have hreal_smul : ∀ (r : ℝ) (M : Matrix (α × β) (α × β) ℂ), r • M = (r : ℂ) • M := fun r M => by
    ext a b; simp [Complex.real_smul]
  have hlin : Γ.apply (∑ i ∈ t, w i • z i) = ∑ i ∈ t, w i • Γ.apply (z i) := by
    simp_rw [hreal_smul]
    rw [Γ.apply_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Γ.apply_smul]
    ext a b; simp [Complex.real_smul]
  rw [hlin]
  exact isSeparable_iff_mem_separableStates.mpr <|
    (convex_separableStates (ι := α') (κ := β')).sum_mem hw0 hw1 fun i hi => hprod (z i) (hz i hi)

/-- **LOCC monotonicity of `E_R`**: every LOCC map is non-increasing for the relative entropy of
entanglement. -/
theorem LOCCMap.relativeEntropyOfEntanglement_apply_le {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement (Γ.apply ρ) ≤ relativeEntropyOfEntanglement ρ := by
  obtain ⟨k, A, B, htp, heval⟩ := Γ.exists_sepKraus
  conv_rhs => rw [relativeEntropyOfEntanglement_eq, relativeEntropyOfResource_eq]
  refine le_csInf (relativeEntropyOfResource_nonempty exists_posDef_separable ρ) ?_
  rintro r ⟨σ, hσ, hEq⟩
  have hσ_dens := isDensityMatrix_of_mem_separableStates hσ
  have hΓσ : IsSeparable (Γ.apply σ) :=
    Γ.isSeparable_apply (isSeparable_iff_mem_separableStates.mpr hσ)
  have hdp := relativeEntropyBits_kraus_le Finset.univ (fun i => A i ⊗ₖ B i) htp
    hρ.posSemidef hσ_dens.posSemidef
  rw [← heval ρ, ← heval σ, hEq] at hdp
  rcases eq_or_ne (relativeEntropyBits (Γ.apply ρ) (Γ.apply σ)) ⊤ with htop | hne
  · rw [htop] at hdp; exact absurd (top_le_iff.mp hdp) WithTop.coe_ne_top
  · lift relativeEntropyBits (Γ.apply ρ) (Γ.apply σ) to ℝ using hne with r' hr'
    have hle : r' ≤ r := WithTop.coe_le_coe.mp hdp
    exact (relativeEntropyOfEntanglement_le (Γ.isDensityMatrix_apply hρ) hΓσ hr'.symm).trans hle

/-- **Trace-distance contraction under LOCC**: every LOCC map contracts trace distance. -/
theorem LOCCMap.traceDistance_apply_le {α β α' β' : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    (Γ : LOCCMap α β α' β') (ρ σ : Matrix (α × β) (α × β) ℂ) :
    traceDistance (Γ.apply ρ) (Γ.apply σ) ≤ traceDistance ρ σ := by
  obtain ⟨k, A, B, htp, heval⟩ := Γ.exists_sepKraus
  rw [heval ρ, heval σ]
  exact traceDistance_kraus_le Finset.univ (fun i => A i ⊗ₖ B i) htp ρ σ

/-- **LOCC maximally-entangled conversion bound**: no LOCC map can convert `Φ_α` into `Φ_β` with
fidelity exceeding `|α| / |β|`. -/
theorem LOCCMap.fidelity_maxEntangled_apply_le {α β : Type u}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (Γ : LOCCMap α α β β) :
    fidelity (Γ.apply (pureState (maxEntangled α))) (pureState (maxEntangled β)) ≤
      (Fintype.card α : ℝ) / (Fintype.card β : ℝ) := by
  obtain ⟨k, A, B, htp, heval⟩ := Γ.exists_sepKraus
  have hΦα_norm : ‖maxEntangled α‖ = 1 := norm_maxEntangled (ι := α)
  have hΦβ_norm : ‖maxEntangled β‖ = 1 := norm_maxEntangled (ι := β)
  have hΦα_dens : IsDensityMatrix (pureState (maxEntangled α)) := isDensityMatrix_pureState hΦα_norm
  rw [fidelity_pureState_right (Γ.apply_posSemidef hΦα_dens.posSemidef) hΦβ_norm, heval,
    Finset.sum_mul, trace_sum, Complex.re_sum]
  have hdα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_le : ∀ i : Fin k,
      ((A i ⊗ₖ B i) * pureState (maxEntangled α) * (A i ⊗ₖ B i)ᴴ *
          pureState (maxEntangled β)).trace.re ≤
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          ((A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trace.re := by
    intro i
    let z : ℂ := star (maxEntangled β).ofLp ⬝ᵥ ((A i ⊗ₖ B i) *ᵥ (maxEntangled α).ofLp)
    have htr_eq : ((A i ⊗ₖ B i) * pureState (maxEntangled α) * (A i ⊗ₖ B i)ᴴ *
        pureState (maxEntangled β)).trace = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [trace_mul_pureState]
      have hvec : ((A i ⊗ₖ B i) * pureState (maxEntangled α) * (A i ⊗ₖ B i)ᴴ) *ᵥ
          (maxEntangled β).ofLp =
          (star (maxEntangled α).ofLp ⬝ᵥ ((A i ⊗ₖ B i)ᴴ *ᵥ (maxEntangled β).ofLp)) •
            ((A i ⊗ₖ B i) *ᵥ (maxEntangled α).ofLp) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        have hpure : ∀ v : α × α → ℂ,
            pureState (maxEntangled α) *ᵥ v =
              (star (maxEntangled α).ofLp ⬝ᵥ v) • (maxEntangled α).ofLp := by
          intro v; ext p
          simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
            Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hpure, mulVec_smul]
      rw [hvec, dotProduct_smul, smul_eq_mul]
      have hconj : star (maxEntangled α).ofLp ⬝ᵥ ((A i ⊗ₖ B i)ᴴ *ᵥ (maxEntangled β).ofLp) =
          star z := by
        simp only [z, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
          star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hconj, Complex.star_def]
      change (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [htr_eq, Complex.ofReal_re]
    have hz_eq : z = (((Real.sqrt (Fintype.card β) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) *
        ∑ p : β × α, A i p.1 p.2 * B i p.1 p.2 := by
      simp only [z, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, kroneckerMap_apply,
        maxEntangled_apply, Complex.ofReal_inv]
      have hinner : ∀ b₁ b₂ : β,
          (star (if b₁ = b₂ then ((Real.sqrt (Fintype.card β) : ℝ) : ℂ)⁻¹ else 0)) *
            ∑ a₁ : α, ∑ a₂ : α, A i b₁ a₁ * B i b₂ a₂ *
              (if a₁ = a₂ then ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ else 0) =
          if b₁ = b₂ then
            (((Real.sqrt (Fintype.card β) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) * ∑ a : α, A i b₁ a * B i b₁ a
          else 0 := by
        intro b₁ b₂
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single a₁]
          · simp only [↓reduceIte]; ring
          · intro a₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hb]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_congr rfl fun b₂ _ => hinner b₁ b₂]
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnorm_sq : ‖z‖ ^ 2 =
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          ‖∑ p : β × α, A i p.1 p.2 * B i p.1 p.2‖ ^ 2 := by
      rw [hz_eq, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hdβ_pos.le, Real.sq_sqrt hdα_pos.le]
      field_simp
    rw [hnorm_sq]
    have hcs : ‖∑ p : β × α, A i p.1 p.2 * B i p.1 p.2‖ ^ 2 ≤
        (∑ p : β × α, ‖A i p.1 p.2‖ ^ 2) * (∑ p : β × α, ‖B i p.1 p.2‖ ^ 2) := by
      have h1 : ‖∑ p : β × α, A i p.1 p.2 * B i p.1 p.2‖ ≤
          ∑ p : β × α, ‖A i p.1 p.2‖ * ‖B i p.1 p.2‖ := by
        simpa only [norm_mul] using
          norm_sum_le Finset.univ fun p : β × α => A i p.1 p.2 * B i p.1 p.2
      have h2 : ‖∑ p : β × α, A i p.1 p.2 * B i p.1 p.2‖ ^ 2 ≤
          (∑ p : β × α, ‖A i p.1 p.2‖ * ‖B i p.1 p.2‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ p : β × α, A i p.1 p.2 * B i p.1 p.2)]
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : β × α => ‖A i p.1 p.2‖) (fun p : β × α => ‖B i p.1 p.2‖))
    have htr_A : ((A i)ᴴ * A i).trace = ((∑ p : β × α, ‖A i p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    have htr_B : ((B i)ᴴ * B i).trace = ((∑ p : β × α, ‖B i p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    have htr_prod : ((A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trace.re =
        (∑ p : β × α, ‖A i p.1 p.2‖ ^ 2) * (∑ p : β × α, ‖B i p.1 p.2‖ ^ 2) := by
      rw [kronecker_conjTranspose, kronecker_mul, trace_kronecker, htr_A, htr_B,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [htr_prod]
    exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (mul_nonneg hdα_pos.le hdβ_pos.le))
  calc
    ∑ i : Fin k, ((A i ⊗ₖ B i) * pureState (maxEntangled α) * (A i ⊗ₖ B i)ᴴ *
        pureState (maxEntangled β)).trace.re
      ≤ ∑ i : Fin k, ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          ((A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trace.re :=
        Finset.sum_le_sum fun i _ => hterm_le i
    _ = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          (∑ i : Fin k, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trace.re := by
        rw [← Finset.mul_sum, trace_sum, Complex.re_sum]
    _ = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
          ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by
        rw [htp, trace_one, Fintype.card_prod]
        simp [Nat.cast_mul]
    _ = (Fintype.card α : ℝ) / (Fintype.card β : ℝ) := by
        field_simp

/-- Specialization of `LOCCMap.fidelity_maxEntangled_apply_le` to `c` EPR pairs mapped to `d` EPR
pairs: `F(Γ(Φ^{⊗ c}), Φ^{⊗ d}) ≤ 2^c / 2^d`. -/
theorem LOCCMap.fidelity_epr_apply_le {c d : ℕ}
    (Γ : LOCCMap (Fin c → Bool) (Fin c → Bool) (Fin d → Bool) (Fin d → Bool)) :
    fidelity (Γ.apply (pureState (maxEntangled (Fin c → Bool))))
        (pureState (maxEntangled (Fin d → Bool))) ≤
      (2 : ℝ) ^ c / (2 : ℝ) ^ d := by
  have h := Γ.fidelity_maxEntangled_apply_le
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- When `c < d`, no LOCC map can map `c` EPR pairs to `d` EPR pairs with fidelity above `1 / 2`. -/
theorem LOCCMap.fidelity_epr_apply_le_half {c d : ℕ} (hcd : c < d)
    (Γ : LOCCMap (Fin c → Bool) (Fin c → Bool) (Fin d → Bool) (Fin d → Bool)) :
    fidelity (Γ.apply (pureState (maxEntangled (Fin c → Bool))))
        (pureState (maxEntangled (Fin d → Bool))) ≤ 1 / 2 := by
  refine (Γ.fidelity_epr_apply_le).trans ?_
  have hd : c + 1 ≤ d := hcd
  have hpow : (2 : ℝ) ^ (c + 1) ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hd
  rw [pow_succ] at hpow
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end LOCCMap

end Papers.arxiv_2504_15025
