module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Matrix.Composition
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2504_04134.CayleyGraphBridge

/-!
# Coset Transversal Block Decompositions and Non-Normal Cayley Witnesses on $S_3$

Formalizes the Section 3 opening coset transversal block decomposition (`lines 120–124`) of Yang
Chen and Xuanrui Hu, *Spectra and eigenspaces of non-normal Cayley graphs*
(`main.tex`, `arXiv:2504.04134v1`), together with concrete
non-abelian normal/non-normal and non-normal-subgroup coset-block witnesses on $S_3$.

## Main declarations

- **Coset transversal block decomposition (`lines 120–124`)**:
  - `ColorGraph.cosetBlockWeight`, `ColorGraph.adjMatrix_cayley_reindex_isComplement`,
    `ColorGraph.transversalProdEquiv`, `ColorGraph.adjMatrix_cayley_reindex_ordered`,
    `ColorGraph.adjMatrix_cayley_reindex_isComplement_eq_sum_kronecker`,
    `ColorGraph.mulVec_adjMatrix_cayley_reindex_iff`,
    `ColorGraph.charpoly_adjMatrix_cayley_eq_charpoly_comp`,
    `ColorGraph.spectrum_adjMatrix_cayley_eq_spectrum_comp`.
- **Non-abelian and non-normal witnesses on $S_3$**:
  - `ColorGraph.perm_fin_three_non_normal_cayley_witness`,
    `ColorGraph.perm_fin_three_transversal_block_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Section 3 (`lines 120–124`): `ColorGraph.cosetBlockWeight`,
    `ColorGraph.adjMatrix_cayley_reindex_isComplement`, `ColorGraph.transversalProdEquiv`,
    `ColorGraph.adjMatrix_cayley_reindex_ordered`,
    `ColorGraph.adjMatrix_cayley_reindex_isComplement_eq_sum_kronecker`.
-/

public section

namespace Papers.arxiv_2504_04134

open scoped Matrix Kronecker Pointwise

namespace ColorGraph

/-! ### 1. Coset Transversal Block Decomposition -/

section CosetTransversal

variable {G : Type*} [Group G]

/-- The block color weight $\beta_{u,v}(k) = \alpha(v k u^{-1})$ on a subgroup `K ≤ G`
associated with a pair of left coset representatives `u, v : G`. -/
def cosetBlockWeight (K : Subgroup G) (α : G → ℂ) (u v : G) (k : K) : ℂ :=
  α (v * (k : G) * u⁻¹)

/-- Definitional unfolding of `ColorGraph.cosetBlockWeight`. -/
theorem cosetBlockWeight_def (K : Subgroup G) (α : G → ℂ) (u v : G) :
    cosetBlockWeight K α u v = fun k : K ↦ α (v * (k : G) * u⁻¹) :=
  (rfl)

@[simp, grind =]
theorem cosetBlockWeight_apply (K : Subgroup G) (α : G → ℂ) (u v : G) (k : K) :
    cosetBlockWeight K α u v k = α (v * (k : G) * u⁻¹) :=
  (rfl)

/-- With row representative `1`, `cosetBlockWeight K α 1 v k = α (v * k)`. -/
theorem cosetBlockWeight_one_left (K : Subgroup G) (α : G → ℂ) (v : G) (k : K) :
    cosetBlockWeight K α 1 v k = α (v * (k : G)) := by
  simp only [cosetBlockWeight_apply, inv_one, mul_one]

/-- With column representative `1`, `cosetBlockWeight K α u 1 k = α (k * u⁻¹)`. -/
theorem cosetBlockWeight_one_right (K : Subgroup G) (α : G → ℂ) (u : G) (k : K) :
    cosetBlockWeight K α u 1 k = α ((k : G) * u⁻¹) := by
  simp only [cosetBlockWeight_apply, one_mul]

/-- The `(1, 1)`-block weight restricts `α` to `K`. -/
theorem cosetBlockWeight_one_one (K : Subgroup G) (α : G → ℂ) (k : K) :
    cosetBlockWeight K α 1 1 k = α k := by
  simp only [cosetBlockWeight_one_left, one_mul]

/-- Rewriting `v * k * u⁻¹` as `(v * u⁻¹) * (u * k * u⁻¹)` inside `cosetBlockWeight`. -/
theorem cosetBlockWeight_eq_conj (K : Subgroup G) (α : G → ℂ) (u v : G) (k : K) :
    cosetBlockWeight K α u v k = α ((v * u⁻¹) * (u * (k : G) * u⁻¹)) := by
  simp only [cosetBlockWeight_apply, mul_assoc, inv_mul_cancel_left]

/-- On `T × K` mapped into `G` by `(h, k) ↦ h * k`, the pullback color of `cayley G α` at
`((h₁, k₁), (h₂, k₂))` equals `(cayley K (cosetBlockWeight K α h₁ h₂)).color k₁ k₂`. -/
theorem cayley_comap_isComplement_color (K : Subgroup G) (T : Set G) (α : G → ℂ)
    (h₁ h₂ : T) (k₁ k₂ : K) :
    ((cayley G α).comap (fun p : T × K ↦ (p.1 : G) * (p.2 : G))).color (h₁, k₁) (h₂, k₂) =
      (cayley K (cosetBlockWeight K α h₁ h₂)).color k₁ k₂ := by
  simp only [comap_color, cayley_color, cosetBlockWeight_apply, Subgroup.coe_mul,
    Subgroup.coe_inv]
  congr 1
  group

/-- **Coset transversal block decomposition (`main.tex` `lines 120–124`)**: for any subgroup
`K ≤ G` and left transversal `T : Set G` (`hT : Subgroup.IsComplement T (K : Set G)`), reindexing
`(cayley G α).adjMatrix` along `hT.equiv : G ≃ T × K` produces the block matrix
`{ adj(Γ(K; β_{h₁,h₂})) }_{h₁,h₂ ∈ T}` where `β_{h₁,h₂}(k) = α (h₂ * k * h₁⁻¹)`. -/
theorem adjMatrix_cayley_reindex_isComplement {K : Subgroup G} {T : Set G}
    (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ) :
    Matrix.reindex hT.equiv hT.equiv (cayley G α).adjMatrix =
      Matrix.comp T T K K ℂ
        (Matrix.of fun h₁ h₂ : T ↦ (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix) := by
  ext ⟨h₁, k₁⟩ ⟨h₂, k₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hT.equiv_symm_apply, adjMatrix_apply,
    Matrix.comp_apply, Matrix.of_apply]
  exact (comap_color (fun p : T × K ↦ (p.1 : G) * (p.2 : G)) (cayley G α)
    (h₁, k₁) (h₂, k₂)).symm.trans (cayley_comap_isComplement_color K T α h₁ h₂ k₁ k₂)

/-- Entrywise form of the coset transversal block decomposition. -/
theorem adjMatrix_cayley_reindex_isComplement_apply {K : Subgroup G} {T : Set G}
    (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ) (h₁ h₂ : T) (k₁ k₂ : K) :
    Matrix.reindex hT.equiv hT.equiv (cayley G α).adjMatrix (h₁, k₁) (h₂, k₂) =
      (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix k₁ k₂ := by
  rw [adjMatrix_cayley_reindex_isComplement]
  rfl

/-- Product-index vertex equivalence `G ≃ ι × κ` induced by a left transversal `hT`, a
transversal enumeration `eT : ι ≃ T`, and a subgroup enumeration `eK : κ ≃ K`, corresponding to
the ordering `h_1 k_1, ..., h_1 k_m; ...; h_l k_1, ..., h_l k_m`. -/
noncomputable def transversalProdEquiv {K : Subgroup G} {T : Set G} {ι κ : Type*}
    (hT : Subgroup.IsComplement T (K : Set G)) (eT : ι ≃ T) (eK : κ ≃ K) :
    G ≃ ι × κ :=
  hT.equiv.trans (Equiv.prodCongr eT.symm eK.symm)

@[simp]
theorem transversalProdEquiv_symm_apply {K : Subgroup G} {T : Set G} {ι κ : Type*}
    (hT : Subgroup.IsComplement T (K : Set G)) (eT : ι ≃ T) (eK : κ ≃ K) (i : ι) (j : κ) :
    (transversalProdEquiv hT eT eK).symm (i, j) = (eT i : G) * (eK j : G) :=
  (rfl)

/-- **Ordered coset transversal block decomposition**: reindexing `(cayley G α).adjMatrix` along
`transversalProdEquiv hT eT eK : G ≃ ι × κ` yields the `ι × ι` block matrix whose `(i, j)` block
is the `eK`-reindexed adjacency matrix of `Γ(K; cosetBlockWeight K α (eT i) (eT j))`. -/
theorem adjMatrix_cayley_reindex_ordered {K : Subgroup G} {T : Set G} {ι κ : Type*}
    (hT : Subgroup.IsComplement T (K : Set G)) (eT : ι ≃ T) (eK : κ ≃ K) (α : G → ℂ) :
    Matrix.reindex (transversalProdEquiv hT eT eK) (transversalProdEquiv hT eT eK)
        (cayley G α).adjMatrix =
      Matrix.comp ι ι κ κ ℂ
        (Matrix.of fun i j : ι ↦
          Matrix.reindex eK.symm eK.symm
            (cayley K (cosetBlockWeight K α (eT i) (eT j))).adjMatrix) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, transversalProdEquiv_symm_apply,
    Equiv.symm_symm, adjMatrix_apply, Matrix.comp_apply, Matrix.of_apply]
  exact (comap_color (fun p : T × K ↦ (p.1 : G) * (p.2 : G)) (cayley G α)
    (eT i₁, eK j₁) (eT i₂, eK j₂)).symm.trans
    (cayley_comap_isComplement_color K T α (eT i₁) (eT i₂) (eK j₁) (eK j₂))

private lemma comp_eq_sum_single_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → ι → Matrix κ κ ℂ) :
    Matrix.comp ι ι κ κ ℂ (Matrix.of B) =
      ∑ i : ι, ∑ j : ι, Matrix.single i j (1 : ℂ) ⊗ₖ B i j := by
  ext ⟨i', k'⟩ ⟨j', l'⟩
  simp only [Matrix.comp_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i', Finset.sum_eq_single j']
  · simp
  · intro j _ hj
    simp [hj]
  · intro hj
    exact absurd (Finset.mem_univ j') hj
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hi
    exact absurd (Finset.mem_univ i') hi

/-- **Kronecker block decomposition** of a Cayley color graph along a finite left transversal
`T` of `K`: `Matrix.reindex hT.equiv hT.equiv (cayley G α).adjMatrix` decomposes as
`∑ h₁, ∑ h₂, Matrix.single h₁ h₂ (1 : ℂ) ⊗ₖ (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix`. -/
theorem adjMatrix_cayley_reindex_isComplement_eq_sum_kronecker {K : Subgroup G} {T : Set G}
    [Fintype T] [DecidableEq T] (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ) :
    Matrix.reindex hT.equiv hT.equiv (cayley G α).adjMatrix =
      ∑ h₁ : T, ∑ h₂ : T,
        Matrix.single h₁ h₂ (1 : ℂ) ⊗ₖ (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix := by
  rw [adjMatrix_cayley_reindex_isComplement]
  exact comp_eq_sum_single_kronecker _

section FiniteSpectral

variable [Fintype G]

/-- Eigenvector transport between `(cayley G α).adjMatrix` and the `T × K` coset block matrix. -/
theorem mulVec_adjMatrix_cayley_reindex_iff {K : Subgroup G} {T : Set G}
    [Fintype T] [Fintype K] (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ)
    (μ : ℂ) (v : T × K → ℂ) :
    (Matrix.comp T T K K ℂ
        (Matrix.of fun h₁ h₂ : T ↦
          (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix)) *ᵥ v = μ • v ↔
      (cayley G α).adjMatrix *ᵥ (v ∘ hT.equiv) = μ • (v ∘ hT.equiv) := by
  rw [← adjMatrix_cayley_reindex_isComplement hT α]
  have hre : Matrix.reindex hT.equiv hT.equiv (cayley G α).adjMatrix =
      ((cayley G α).comap hT.equiv.symm).adjMatrix :=
    (adjMatrix_comap_equiv hT.equiv.symm (cayley G α)).symm
  rw [hre]
  simpa using mulVec_adjMatrix_comap_equiv_iff hT.equiv.symm (cayley G α) μ v

variable [DecidableEq G]

/-- Under a left transversal `hT` of `K`, `(cayley G α).adjMatrix` has the same characteristic
polynomial as its `T × K` coset block matrix. -/
theorem charpoly_adjMatrix_cayley_eq_charpoly_comp {K : Subgroup G} {T : Set G}
    [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ) :
    (cayley G α).adjMatrix.charpoly =
      (Matrix.comp T T K K ℂ
        (Matrix.of fun h₁ h₂ : T ↦
          (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix)).charpoly := by
  rw [← adjMatrix_cayley_reindex_isComplement hT α, Matrix.charpoly_reindex]

/-- Under a left transversal `hT` of `K`, `(cayley G α).adjMatrix` has the same spectrum as its
`T × K` coset block matrix. -/
theorem spectrum_adjMatrix_cayley_eq_spectrum_comp {K : Subgroup G} {T : Set G}
    [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (hT : Subgroup.IsComplement T (K : Set G)) (α : G → ℂ) :
    spectrum ℂ (cayley G α).adjMatrix =
      spectrum ℂ
        (Matrix.comp T T K K ℂ
          (Matrix.of fun h₁ h₂ : T ↦
            (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix)) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_adjMatrix_cayley_eq_charpoly_comp hT α]

end FiniteSpectral

end CosetTransversal

/-! ### 2. Non-Abelian and Non-Normal Witnesses on $S_3$ -/

section Witnesses

private lemma isComplement_alternatingGroup_zpowers_swap01 :
    Subgroup.IsComplement
      ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))
      ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3))) := by
  rw [Subgroup.isComplement_iff_bijective]
  have hinj : Function.Injective
      (fun x : (alternatingGroup (Fin 3)) × (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ↦
        (x.1 : Equiv.Perm (Fin 3)) * (x.2 : Equiv.Perm (Fin 3))) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨k₂, hk₂⟩⟩ h
    dsimp only at h
    have heq : a₂⁻¹ * a₁ = k₂ * k₁⁻¹ := by
      calc
        a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * k₁) * k₁⁻¹ := by group
        _ = a₂⁻¹ * (a₂ * k₂) * k₁⁻¹ := by rw [h]
        _ = k₂ * k₁⁻¹ := by group
    have hmemA : a₂⁻¹ * a₁ ∈ alternatingGroup (Fin 3) :=
      (alternatingGroup (Fin 3)).mul_mem ((alternatingGroup (Fin 3)).inv_mem ha₂) ha₁
    have hmemK : k₂ * k₁⁻¹ ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).mul_mem hk₂
        ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).inv_mem hk₁)
    have hdisj : alternatingGroup (Fin 3) ⊓ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxA : x ∈ alternatingGroup (Fin 3) := hx.1
      have hxK : x ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := hx.2
      rw [Subgroup.mem_zpowers_iff] at hxK
      obtain ⟨n, rfl⟩ := hxK
      have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by
        norm_cast
      have hsign1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
      have hsignA : Equiv.Perm.sign ((Equiv.swap (0 : Fin 3) 1) ^ n) = 1 :=
        Equiv.Perm.mem_alternatingGroup.mp hxA
      rw [map_zpow, hsign1] at hsignA
      have heven : Even n := by
        rcases Int.even_or_odd n with h | ⟨m, rfl⟩
        · exact h
        · exfalso
          have hpow : (-1 : ℤˣ) ^ (2 * m + 1) = -1 := by
            rw [zpow_add, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow, one_mul,
              zpow_one]
          rw [hpow] at hsignA
          exact absurd hsignA (by decide)
      obtain ⟨m, rfl⟩ := heven
      change (Equiv.swap (0 : Fin 3) 1) ^ (m + m) = 1
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    have hone : a₂⁻¹ * a₁ = 1 := by
      rw [← Subgroup.mem_bot, ← hdisj]
      exact ⟨hmemA, heq ▸ hmemK⟩
    have ha : a₁ = a₂ := eq_of_inv_mul_eq_one hone |>.symm
    have hk : k₁ = k₂ := by
      have hk_one : k₂ * k₁⁻¹ = 1 := heq.symm.trans hone
      exact (mul_inv_eq_one.mp hk_one).symm
    ext <;> simp [ha, hk]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  have hcardA : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by rw [sq, Equiv.swap_mul_self], fun m hm0 hm2 ↦ ?_⟩
    interval_cases m
    intro h1
    have : (Equiv.swap (0 : Fin 3) 1) 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun p ↦ p 0) h1
    simp at this
  have hcardK : Fintype.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Fintype.card_zpowers, hord]
  rw [Fintype.card_prod, hcardA, hcardK, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Concrete `[Nontrivial]` non-abelian witness on $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\; 3)$:
`S := {swap 0 1, swap 1 2}` yields a connected undirected Cayley graph `SimpleGraph.rightCayley S`
matching `ColorGraph.cayley _ (S.indicator 1)` whose indicator is not a class function (non-normal
Cayley graph), whereas `{swap 0 1, swap 0 2, swap 1 2}` gives a normal Cayley graph. -/
theorem perm_fin_three_non_normal_cayley_witness :
    let S : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 1 2}
    let SNorm : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
    S⁻¹ = S ∧ (1 : Equiv.Perm (Fin 3)) ∉ S ∧
      (SimpleGraph.rightCayley S).Connected ∧
      ofSimpleGraph (SimpleGraph.rightCayley S) =
        cayley _ (S.indicator (1 : Equiv.Perm (Fin 3) → ℂ)) ∧
      S.indicator (1 : Equiv.Perm (Fin 3) → ℂ) ∉
        TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 3)) ∧
      SNorm.indicator (1 : Equiv.Perm (Fin 3) → ℂ) ∈
        TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 3)) := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let S : Set (Equiv.Perm (Fin 3)) := {σ, τ}
  let SNorm : Set (Equiv.Perm (Fin 3)) := {σ, ρ, τ}
  have hSinv : S⁻¹ = S := by
    ext x
    simp [S, σ, τ, Equiv.swap_inv]
  have h1S : (1 : Equiv.Perm (Fin 3)) ∉ S := by
    intro h
    rcases h with h | h
    · have : σ 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun p ↦ p 0) h.symm
      simp [σ] at this
    · have : τ 1 = (1 : Equiv.Perm (Fin 3)) 1 := congrArg (fun p ↦ p 1) h.symm
      simp [τ] at this
  have hconj_eq : τ * σ * τ⁻¹ = ρ := by
    ext x
    fin_cases x <;> decide
  have hcl : Subgroup.closure S = ⊤ := by
    have hσ : (⟨σ, Subgroup.subset_closure (by simp [S])⟩ : Subgroup.closure S) ^ 2 = 1 := by
      apply Subtype.ext
      change σ ^ 2 = 1
      rw [sq, Equiv.swap_mul_self]
    have hσ_ord :
        orderOf (⟨σ, Subgroup.subset_closure (by simp [S])⟩ : Subgroup.closure S) = 2 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨hσ, fun m hm0 hm2 ↦ ?_⟩
      interval_cases m
      intro h1
      have : σ 0 = (1 : Equiv.Perm (Fin 3)) 0 := by
        simpa using congrArg (fun p : Subgroup.closure S ↦ (p : Equiv.Perm (Fin 3)) 0) h1
      simp [σ] at this
    have hστ_mem : σ * τ ∈ Subgroup.closure S :=
      (Subgroup.closure S).mul_mem (Subgroup.subset_closure (by simp [S]))
        (Subgroup.subset_closure (by simp [S]))
    have hστ_ord : orderOf (⟨σ * τ, hστ_mem⟩ : Subgroup.closure S) = 3 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨?_, fun m hm0 hm3 ↦ ?_⟩
      · apply Subtype.ext
        ext x
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        fin_cases x <;> decide
      · interval_cases m
        · intro h1
          have h' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 =
              (1 : Equiv.Perm (Fin 3)) 0 := by
            simpa only [pow_one, OneMemClass.coe_one] using
              congrArg (fun p : Subgroup.closure S ↦ (p : Equiv.Perm (Fin 3)) 0) h1
          exact absurd h' (by decide)
        · intro h2
          have h' : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) ^ 2) 0 =
              (1 : Equiv.Perm (Fin 3)) 0 := by
            simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using
              congrArg (fun p : Subgroup.closure S ↦ (p : Equiv.Perm (Fin 3)) 0) h2
          exact absurd h' (by decide)
    have hdvd2 : 2 ∣ Nat.card (Subgroup.closure S) := by
      have hdiv := orderOf_dvd_natCard
        (⟨σ, Subgroup.subset_closure (by simp [S])⟩ : Subgroup.closure S)
      rwa [hσ_ord] at hdiv
    have hdvd3 : 3 ∣ Nat.card (Subgroup.closure S) := by
      have hdiv := orderOf_dvd_natCard (⟨σ * τ, hστ_mem⟩ : Subgroup.closure S)
      rwa [hστ_ord] at hdiv
    have hdvd6 : 6 ∣ Nat.card (Subgroup.closure S) :=
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
    have hle : Nat.card (Subgroup.closure S) ≤ 6 := by
      calc Nat.card (Subgroup.closure S)
          ≤ Fintype.card (Equiv.Perm (Fin 3)) := by
            rw [Nat.card_eq_fintype_card]
            exact Fintype.card_le_of_injective (Subgroup.subtype _) Subtype.coe_injective
        _ = 6 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
    have hge : 6 ≤ Nat.card (Subgroup.closure S) :=
      Nat.le_of_dvd Nat.card_pos hdvd6
    have hcard : Nat.card (Subgroup.closure S) = 6 := le_antisymm hle hge
    exact Subgroup.eq_top_of_card_eq _ (by
      rw [hcard, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide)
  refine ⟨hSinv, h1S, (connected_rightCayley_iff S).mpr hcl,
    ofSimpleGraph_rightCayley hSinv h1S, ?_, ?_⟩
  · rw [indicator_one_mem_classFunction_iff]
    push Not
    refine ⟨τ, σ, Or.inl rfl, ?_⟩
    rw [hconj_eq]
    rintro (h | h)
    · have h' : (Equiv.swap (0 : Fin 3) 2) 1 = (Equiv.swap (0 : Fin 3) 1) 1 :=
        congrArg (fun p ↦ p 1) h
      exact absurd h' (by decide)
    · have h' : (Equiv.swap (0 : Fin 3) 2) 0 = (Equiv.swap (1 : Fin 3) 2) 0 :=
        congrArg (fun p ↦ p 0) h
      exact absurd h' (by decide)
  · rw [indicator_one_mem_classFunction_iff]
    have hswap3 : ∀ u v : Fin 3, u ≠ v →
        Equiv.swap u v = σ ∨ Equiv.swap u v = ρ ∨ Equiv.swap u v = τ := by
      intro u v huv
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Equiv.swap_comm _ _)
      · exact absurd rfl huv
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Equiv.swap_comm _ _))
      · exact Or.inr (Or.inr (Equiv.swap_comm _ _))
      · exact absurd rfl huv
    have hswap : ∀ (a b : Fin 3) (g : Equiv.Perm (Fin 3)), a ≠ b →
        g * Equiv.swap a b * g⁻¹ ∈ SNorm := by
      intro a b g hab
      rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
      exact hswap3 (g a) (g b) (g.injective.ne hab)
    intro g x hx
    rcases hx with rfl | rfl | rfl
    · exact hswap 0 1 g (by decide)
    · exact hswap 0 2 g (by decide)
    · exact hswap 1 2 g (by decide)

/-- Concrete non-normal subgroup coset-block witness on $S_3$ with $K = \langle (0\; 1) \rangle$
and left transversal $T = A_3$: the reindexed adjacency matrix equals the $3 \times 3$ block matrix
of $2 \times 2$ Cayley color blocks over $K$, with matching characteristic polynomial. -/
theorem perm_fin_three_transversal_block_witness (α : Equiv.Perm (Fin 3) → ℂ) :
    let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let T : Set (Equiv.Perm (Fin 3)) :=
      ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))
    ∃ (hT : Subgroup.IsComplement T (K : Set (Equiv.Perm (Fin 3))))
      (eT : Fin 3 ≃ T) (eK : Fin 2 ≃ K),
      Matrix.reindex (transversalProdEquiv hT eT eK) (transversalProdEquiv hT eT eK)
          (cayley _ α).adjMatrix =
        Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℂ
          (Matrix.of fun i j : Fin 3 ↦
            Matrix.reindex eK.symm eK.symm
              (cayley K (cosetBlockWeight K α (eT i) (eT j))).adjMatrix) ∧
      (cayley _ α).adjMatrix.charpoly =
        (Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℂ
          (Matrix.of fun i j : Fin 3 ↦
            Matrix.reindex eK.symm eK.symm
              (cayley K (cosetBlockWeight K α (eT i) (eT j))).adjMatrix)).charpoly := by
  classical
  let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  let T : Set (Equiv.Perm (Fin 3)) :=
    ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))
  let hT : Subgroup.IsComplement T (K : Set (Equiv.Perm (Fin 3))) :=
    isComplement_alternatingGroup_zpowers_swap01
  have hcardA : Fintype.card T = 3 := by
    have hT_eq : Fintype.card T = Fintype.card (alternatingGroup (Fin 3)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [hT_eq, card_alternatingGroup, Fintype.card_fin]
    decide
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by rw [sq, Equiv.swap_mul_self], fun m hm0 hm2 ↦ ?_⟩
    interval_cases m
    intro h1
    have : (Equiv.swap (0 : Fin 3) 1) 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun p ↦ p 0) h1
    simp at this
  have hcardK : Fintype.card K = 2 := by
    rw [Fintype.card_zpowers, hord]
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcardA).symm
  let eK : Fin 2 ≃ K := (Fintype.equivFinOfCardEq hcardK).symm
  refine ⟨hT, eT, eK, adjMatrix_cayley_reindex_ordered hT eT eK α, ?_⟩
  rw [← adjMatrix_cayley_reindex_ordered hT eT eK α, Matrix.charpoly_reindex]

end Witnesses

end ColorGraph

end Papers.arxiv_2504_04134

end
