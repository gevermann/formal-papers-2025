module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2507_02539.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import PaperLib.RepresentationTheory.SymmetricGroup.ThreeIrreducibles
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Embedding the Symmetric Group Algebra into the Immaculate Algebra

This module proves that the immaculate algebra $\mathbb{C}\mathcal{I}_n$ contains an
isomorphic copy of the symmetric group algebra $\mathbb{C}S_n$ for every $n \in \mathbb{N}$:

1. **Partitions as compositions and standard tableaux injection**: every integer partition
   $\mu \vdash n$ defines a composition $\alpha(\mu) \vDash n$ (`compositionOfPartition`) whose
   composition diagram coincides with the Young diagram of $\mu$, inducing an injection
   $\mathrm{SYT}(\mu) \hookrightarrow \mathrm{SIT}(\alpha(\mu))$ (`sytToSit`) and hence the
   inequality $f^\mu \le g^\mu$ (`standardCount_le_immaculateCount`).
2. **Frobenius--Young identity and Wedderburn decomposition**: $n! = \sum_{\mu \vdash n} (f^\mu)^2$
   (`frobenius_young_identity`), the explicit $n = 3$ verification $3! = 1^2 + 2^2 + 1^2$
   (`frobenius_young_three`), and the complex Wedderburn decomposition
   $\mathbb{C}S_n \cong \bigoplus_{\mu \vdash n} \mathcal{M}_{f^\mu}(\mathbb{C})$ indexed by
   `StandardYoungTableau` (`wedderburn_symGroupAlgebra`) and by `Fin (standardCount _)`
   (`wedderburn_symGroupAlgebra_fin`).
3. **Embeddings $\mathbb{C}S_n \hookrightarrow \mathbb{C}\mathcal{I}_n$**: both the direct
   block-corner non-unital embedding (`matrixBlockCornerEmbed`, `piMatrixSymToImmaculateEmbed`,
   `exists_injective_nonUnitalAlgHom_symGroupAlgebra`,
   `exists_nonUnitalSubalgebra_algEquiv_symGroupAlgebra`) and a unital subalgebra embedding
   obtained by padding complementary diagonal entries with the augmentation character
   (`symGroupAugmentation`, `unitalizeViaCharacter`, `exists_injective_algHom_symGroupAlgebra`,
   `exists_subalgebra_algEquiv_symGroupAlgebra`).

## Main declarations

- `Papers.arxiv_2507_02539.compositionOfPartition`,
  `Papers.arxiv_2507_02539.compositionOfPartition_blocks`,
  `Papers.arxiv_2507_02539.compositionOfPartition_injective`,
  `Papers.arxiv_2507_02539.compDiagram_compositionOfPartition`.
- `Papers.arxiv_2507_02539.sytToSit`,
  `Papers.arxiv_2507_02539.sytToSit_injective`,
  `Papers.arxiv_2507_02539.standardCount_le_immaculateCount`.
- `Papers.arxiv_2507_02539.frobenius_young_identity`,
  `Papers.arxiv_2507_02539.frobenius_young_three`,
  `Papers.arxiv_2507_02539.wedderburn_symGroupAlgebra_fin`,
  `Papers.arxiv_2507_02539.wedderburn_symGroupAlgebra`.
- `Papers.arxiv_2507_02539.matrixBlockCornerEmbed`,
  `Papers.arxiv_2507_02539.piMatrixSymToImmaculateEmbed`,
  `Papers.arxiv_2507_02539.exists_injective_nonUnitalAlgHom_symGroupAlgebra`,
  `Papers.arxiv_2507_02539.exists_nonUnitalSubalgebra_algEquiv_symGroupAlgebra`.
- `Papers.arxiv_2507_02539.symGroupAugmentation`,
  `Papers.arxiv_2507_02539.unitalizeViaCharacter`,
  `Papers.arxiv_2507_02539.exists_injective_algHom_symGroupAlgebra`,
  `Papers.arxiv_2507_02539.exists_subalgebra_algEquiv_symGroupAlgebra`.

## Source correspondence

- Source file: `ImmaculateV617.tex`.
- Frobenius--Young identity and $n = 3$ example:
  `frobenius_young_identity`, `sum_sq_standardCount_three`, `frobenius_young_three`.
- Wedderburn decomposition of $\mathbb{C}S_n$: `wedderburn_symGroupAlgebra_fin`,
  `wedderburn_symGroupAlgebra`.
- Containment of $\mathbb{C}S_n$ in $\mathbb{C}\mathcal{I}_n$:
  `sytToSit`, `standardCount_le_immaculateCount`, `matrixBlockCornerEmbed`,
  `piMatrixSymToImmaculateEmbed`, `exists_injective_nonUnitalAlgHom_symGroupAlgebra`,
  `exists_nonUnitalSubalgebra_algEquiv_symGroupAlgebra`,
  `exists_injective_algHom_symGroupAlgebra`, `exists_subalgebra_algEquiv_symGroupAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2507_02539

open Finset

/-! ### Partitions as compositions and the SYT-to-SIT injection -/

section PartitionComposition

/-- View an integer partition $\mu \vdash n$ as a composition $\alpha(\mu) \vDash n$ by listing
its parts in weakly decreasing order. -/
def compositionOfPartition {n : ℕ} (μ : n.Partition) : Composition n where
  blocks := μ.parts.sort (· ≥ ·)
  blocks_pos hi := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hi)
  blocks_sum := Nat.Partition.sum_sort_parts μ

/-- The blocks of `compositionOfPartition μ` are the decreasingly sorted parts of $\mu$. -/
@[simp, grind =]
theorem compositionOfPartition_blocks {n : ℕ} (μ : n.Partition) :
    (compositionOfPartition μ).blocks = μ.parts.sort (· ≥ ·) :=
  rfl

/-- Distinct partitions of $n$ yield distinct compositions under `compositionOfPartition`. -/
theorem compositionOfPartition_injective {n : ℕ} :
    Function.Injective (compositionOfPartition (n := n)) := fun _ _ h ↦
  Nat.Partition.sort_parts_injective (congrArg Composition.blocks h)

/-- The composition diagram of `compositionOfPartition μ` coincides with the cells of the Young
diagram of $\mu$. -/
theorem compDiagram_compositionOfPartition {n : ℕ} (μ : n.Partition) :
    (compositionOfPartition μ).compDiagram = (YoungDiagram.ofPartition μ).cells := by
  ext ⟨i, j⟩
  rw [Composition.mem_compDiagram_iff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, Composition.length, compositionOfPartition_blocks]
  refine ⟨fun h ↦ h.2, fun hj ↦ ⟨?_, hj⟩⟩
  by_contra hi
  rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hj
  exact Nat.not_lt_zero j hj

/-- Embed a standard Young tableau of partition shape $\mu \vdash n$ as a standard immaculate
tableau of the corresponding composition shape `compositionOfPartition μ`. -/
def sytToSit {n : ℕ} {μ : n.Partition}
    (T : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    StandardImmaculateTableau (compositionOfPartition μ) where
  toFun p :=
    Fin.cast (YoungDiagram.card_ofPartition μ)
      (T ⟨p.1, compDiagram_compositionOfPartition μ ▸ p.2⟩)
  bijective' := by
    refine (finCongr (YoungDiagram.card_ofPartition μ)).bijective.comp (T.bijective.comp ?_)
    refine ⟨fun p q h ↦
        Subtype.ext (congrArg (fun x : ↥(YoungDiagram.ofPartition μ).cells ↦ x.1) h),
      fun c ↦ ?_⟩
    exact ⟨⟨c.1, (compDiagram_compositionOfPartition μ).symm ▸ c.2⟩, rfl⟩
  row_strictMono' i j₁ j₂ _ h₂ hj := by
    have hcell : (i, j₂) ∈ YoungDiagram.ofPartition μ :=
      (YoungDiagram.mem_cells _).mp (compDiagram_compositionOfPartition μ ▸ h₂)
    exact Fin.lt_def.mpr (T.row_strict hj hcell)
  firstCol_strictMono' i₁ i₂ _ h₂ hi := by
    have hcell : (i₂, 0) ∈ YoungDiagram.ofPartition μ :=
      (YoungDiagram.mem_cells _).mp (compDiagram_compositionOfPartition μ ▸ h₂)
    exact Fin.lt_def.mpr (T.col_strict hi hcell)

/-- Evaluating `sytToSit T` at a diagram box returns the entry of `T` cast to `Fin n`. -/
@[simp, grind =]
theorem sytToSit_apply {n : ℕ} {μ : n.Partition}
    (T : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
    (p : (compositionOfPartition μ).compDiagram) :
    sytToSit T p =
      Fin.cast (YoungDiagram.card_ofPartition μ)
        (T ⟨p.1, compDiagram_compositionOfPartition μ ▸ p.2⟩) :=
  rfl

/-- The inclusion `sytToSit` from standard Young tableaux to standard immaculate tableaux is
injective. -/
theorem sytToSit_injective {n : ℕ} {μ : n.Partition} :
    Function.Injective (sytToSit (n := n) (μ := μ)) := by
  intro T₁ T₂ h
  ext c
  have hc : c.1 ∈ (compositionOfPartition μ).compDiagram :=
    (compDiagram_compositionOfPartition μ).symm ▸ c.2
  exact congrArg (fun T : StandardImmaculateTableau (compositionOfPartition μ) ↦
    (T ⟨c.1, hc⟩ : ℕ)) h

/-- For every partition $\mu \vdash n$, the number of standard Young tableaux does not exceed the
number of standard immaculate tableaux: $f^\mu \le g^\mu$. -/
theorem standardCount_le_immaculateCount {n : ℕ} (μ : n.Partition) :
    TauCeti.standardCount (YoungDiagram.ofPartition μ) ≤
      immaculateCount (compositionOfPartition μ) := by
  rw [TauCeti.standardCount_def, immaculateCount_def]
  exact Fintype.card_le_of_injective sytToSit sytToSit_injective

end PartitionComposition

/-! ### Frobenius--Young identity and Wedderburn decomposition of $\mathbb{C}S_n$ -/

section FrobeniusYoungWedderburn

/-- The Frobenius--Young identity: $n! = \sum_{\mu \vdash n} (f^\mu)^2$. -/
theorem frobenius_young_identity (n : ℕ) :
    Nat.factorial n =
      ∑ μ : n.Partition, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 :=
  (TauCeti.sum_sq_standardCount n).symm

/-- For the single-column partition $(1, 1, 1) \vdash 3$, $f^{(1,1,1)} = 1$. -/
theorem standardCount_ones_three_eq :
    TauCeti.standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) = 1 :=
  TauCeti.standardCount_ones_three

/-- For the hook partition $(2, 1) \vdash 3$, $f^{(2,1)} = 2$. -/
theorem standardCount_singletonSecondRow_one_eq :
    TauCeti.standardCount
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 :=
  TauCeti.standardCount_singletonSecondRow_one

/-- For the single-row partition $(3) \vdash 3$, $f^{(3)} = 1$. -/
theorem standardCount_indiscrete_three_eq :
    TauCeti.standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)) = 1 :=
  TauCeti.standardCount_indiscrete_three

/-- Explicit partition decomposition of $\sum_{\mu \vdash 3} (f^\mu)^2$ over the three partitions
$(1, 1, 1)$, $(2, 1)$, and $(3)$ of $3$. -/
theorem sum_sq_standardCount_three :
    (∑ μ : Nat.Partition 3, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2) =
      TauCeti.standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) ^ 2 +
        TauCeti.standardCount
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) ^ 2 +
        TauCeti.standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)) ^ 2 := by
  have hne := TauCeti.partition_three_pairwise_ne
  let s : Finset (Nat.Partition 3) :=
    {TauCeti.Nat.Partition.ones 3, TauCeti.Nat.Partition.singletonSecondRow 1,
      Nat.Partition.indiscrete 3}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp [s]
  rw [← huniv, Finset.sum_insert (by simp [hne.2.1.symm, hne.2.2.symm]),
    Finset.sum_insert (by simp [hne.1.symm]), Finset.sum_singleton, add_assoc]

/-- The $n = 3$ specialization of the Frobenius--Young identity: $3! = 1^2 + 2^2 + 1^2$. -/
theorem frobenius_young_three : Nat.factorial 3 = 1 ^ 2 + 2 ^ 2 + 1 ^ 2 := by
  rw [frobenius_young_identity 3, sum_sq_standardCount_three, standardCount_ones_three_eq,
    standardCount_singletonSecondRow_one_eq, standardCount_indiscrete_three_eq]

/-- Wedderburn decomposition of the complex symmetric group algebra in `Fin (f^μ)` matrix form:
$\mathbb{C}S_n \cong \bigoplus_{\mu \vdash n} \mathcal{M}_{f^\mu}(\mathbb{C})$. -/
theorem wedderburn_symGroupAlgebra_fin (n : ℕ) :
    Nonempty (MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ≃ₐ[ℂ]
      ∀ μ : n.Partition,
        Matrix (Fin (TauCeti.standardCount (YoungDiagram.ofPartition μ)))
          (Fin (TauCeti.standardCount (YoungDiagram.ofPartition μ))) ℂ) := by
  classical
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨m, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ (Equiv.Perm (Fin n))
  have (i : Fin m) : NeZero (d i) := hd i
  have (μ : n.Partition) :
      Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    (FDRep.simple_iff_isIrreducible (TauCeti.spechtModuleℂ μ)).mp inferInstance
  choose f hf using fun μ : n.Partition ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation e (TauCeti.spechtModuleℂ μ).ρ
  have hinj : Function.Injective f := by
    intro μ ν hEq
    obtain ⟨φ₁⟩ := hf μ
    obtain ⟨φ₂⟩ := hf ν
    rw [hEq] at φ₁
    exact (TauCeti.spechtModuleℂ_iso_iff μ ν).mp
      (TauCeti.nonempty_fdRepIso_iff.mpr ⟨φ₁.trans φ₂.symm⟩)
  have hcard : Fintype.card n.Partition = Fintype.card (Fin m) := by
    rw [← TauCeti.card_conjClasses_perm n]
    simpa only [Nat.card_eq_fintype_card] using e.card_eq_card_conjClasses_of_pi_matrix.symm
  let σ : n.Partition ≃ Fin m :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  have hdeg : ∀ μ : n.Partition,
      d (σ μ) = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
    intro μ
    obtain ⟨φ⟩ := hf μ
    have hrank : Module.finrank ℂ (TauCeti.spechtModuleℂ μ) =
        Module.finrank ℂ (Fin (d (σ μ)) → ℂ) := φ.toLinearEquiv.finrank_eq
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule,
      Module.finrank_fin_fun] at hrank
    exact hrank.symm
  refine ⟨(e.trans (AlgEquiv.piCongrLeft ℂ
      (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) ℂ) σ).symm).trans
    (AlgEquiv.piCongrRight fun μ ↦ Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hdeg μ)))⟩

/-- Wedderburn decomposition of the complex symmetric group algebra indexed directly by standard
Young tableaux:
$\mathbb{C}S_n \cong \bigoplus_{\mu \vdash n} \mathcal{M}_{\mathrm{SYT}(\mu)}(\mathbb{C})$. -/
theorem wedderburn_symGroupAlgebra (n : ℕ) :
    Nonempty (MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ≃ₐ[ℂ]
      ∀ μ : n.Partition,
        Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
          (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ) := by
  classical
  obtain ⟨eFin⟩ := wedderburn_symGroupAlgebra_fin n
  refine ⟨eFin.trans (AlgEquiv.piCongrRight fun μ ↦ Matrix.reindexAlgEquiv ℂ ℂ ?_)⟩
  exact (Fintype.equivFinOfCardEq (TauCeti.standardCount_def _).symm).symm

end FrobeniusYoungWedderburn

/-! ### Block-corner non-unital embedding and unital subalgebra strengthening -/

section Embeddings

/-- Embed the $f^\mu \times f^\mu$ matrix block $\mathcal{M}_{\mathrm{SYT}(\mu)}(\mathbb{C})$
into the upper-left corner of the $g^\mu \times g^\mu$ block
$\mathcal{M}_{\mathrm{SIT}(\alpha(\mu))}(\mathbb{C})$ along the inclusion `sytToSit`, placing
$M_{T_1, T_2}$ at $(\mathrm{sytToSit}(T_1), \mathrm{sytToSit}(T_2))$ and $0$ elsewhere. -/
noncomputable def matrixBlockCornerEmbed {n : ℕ} (μ : n.Partition) :
    Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ →ₙₐ[ℂ]
      Matrix (StandardImmaculateTableau (compositionOfPartition μ))
        (StandardImmaculateTableau (compositionOfPartition μ)) ℂ := by
  classical
  let fn :
      Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
          (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ →
        Matrix (StandardImmaculateTableau (compositionOfPartition μ))
          (StandardImmaculateTableau (compositionOfPartition μ)) ℂ :=
    fun M ↦ Matrix.of fun U₁ U₂ ↦
      if h₁ : ∃ T₁, sytToSit T₁ = U₁ then
        if h₂ : ∃ T₂, sytToSit T₂ = U₂ then
          M h₁.choose h₂.choose
        else 0
      else 0
  have hSyt : ∀ (M) (T₁ T₂ : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)),
      fn M (sytToSit T₁) (sytToSit T₂) = M T₁ T₂ := by
    intro M T₁ T₂
    have h₁ : ∃ T, sytToSit T = sytToSit T₁ := ⟨T₁, rfl⟩
    have h₂ : ∃ T, sytToSit T = sytToSit T₂ := ⟨T₂, rfl⟩
    dsimp only [fn, Matrix.of_apply]
    rw [dite_eq_left h₁, dite_eq_left h₂]
    congr 1
    · exact sytToSit_injective h₁.choose_spec
    · exact sytToSit_injective h₂.choose_spec
  have hLeft : ∀ (M) {U₁ U₂ : StandardImmaculateTableau (compositionOfPartition μ)},
      (¬ ∃ T₁, sytToSit T₁ = U₁) → fn M U₁ U₂ = 0 := by
    intro M U₁ U₂ h₁
    dsimp only [fn, Matrix.of_apply]
    exact dite_eq_right h₁
  have hRight : ∀ (M) {U₁ U₂ : StandardImmaculateTableau (compositionOfPartition μ)},
      (¬ ∃ T₂, sytToSit T₂ = U₂) → fn M U₁ U₂ = 0 := by
    intro M U₁ U₂ h₂
    dsimp only [fn, Matrix.of_apply]
    by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
    · rw [dite_eq_left h₁, dite_eq_right h₂]
    · exact dite_eq_right h₁
  refine
    { toFun := fn
      map_zero' := by
        ext U₁ U₂
        by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
        · obtain ⟨T₁, rfl⟩ := h₁
          by_cases h₂ : ∃ T₂, sytToSit T₂ = U₂
          · obtain ⟨T₂, rfl⟩ := h₂
            rw [hSyt]; rfl
          · rw [hRight 0 h₂]; rfl
        · rw [hLeft 0 h₁]; rfl
      map_add' M N := by
        ext U₁ U₂
        by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
        · obtain ⟨T₁, rfl⟩ := h₁
          by_cases h₂ : ∃ T₂, sytToSit T₂ = U₂
          · obtain ⟨T₂, rfl⟩ := h₂
            simp only [Matrix.add_apply, hSyt]
          · simp only [Matrix.add_apply, hRight _ h₂, add_zero]
        · simp only [Matrix.add_apply, hLeft _ h₁, add_zero]
      map_smul' c M := by
        ext U₁ U₂
        by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
        · obtain ⟨T₁, rfl⟩ := h₁
          by_cases h₂ : ∃ T₂, sytToSit T₂ = U₂
          · obtain ⟨T₂, rfl⟩ := h₂
            simp only [Matrix.smul_apply, smul_eq_mul, hSyt, MonoidHom.id_apply]
          · simp only [Matrix.smul_apply, smul_eq_mul, hRight _ h₂, mul_zero, MonoidHom.id_apply]
        · simp only [Matrix.smul_apply, smul_eq_mul, hLeft _ h₁, mul_zero, MonoidHom.id_apply]
      map_mul' M N := by
        ext U₁ U₃
        by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
        · obtain ⟨T₁, rfl⟩ := h₁
          by_cases h₃ : ∃ T₃, sytToSit T₃ = U₃
          · obtain ⟨T₃, rfl⟩ := h₃
            rw [hSyt, Matrix.mul_apply, Matrix.mul_apply]
            let s : Finset (StandardImmaculateTableau (compositionOfPartition μ)) :=
              Finset.univ.image sytToSit
            have hsub : s ⊆ Finset.univ := Finset.subset_univ s
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image (fun x _ y _ hxy ↦ sytToSit_injective hxy)]
              refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
              rw [hSyt, hSyt]
            · intro U₂ _ hU₂
              have hnot : ¬ ∃ T₂, sytToSit T₂ = U₂ := fun ⟨T₂, hT₂⟩ ↦
                hU₂ (Finset.mem_image.mpr ⟨T₂, Finset.mem_univ T₂, hT₂⟩)
              rw [hRight M hnot, zero_mul]
          · rw [hRight (M * N) h₃, Matrix.mul_apply]
            symm
            refine Finset.sum_eq_zero fun U₂ _ ↦ ?_
            rw [hRight N h₃, mul_zero]
        · rw [hLeft (M * N) h₁, Matrix.mul_apply]
          symm
          refine Finset.sum_eq_zero fun U₂ _ ↦ ?_
          rw [hLeft M h₁, zero_mul] }

/-- Evaluating `matrixBlockCornerEmbed μ M` at `(sytToSit T₁, sytToSit T₂)` recovers `M T₁ T₂`. -/
@[simp]
theorem matrixBlockCornerEmbed_apply_sytToSit {n : ℕ} (μ : n.Partition)
    (M : Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    (T₁ T₂ : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    matrixBlockCornerEmbed μ M (sytToSit T₁) (sytToSit T₂) = M T₁ T₂ := by
  classical
  have h₁ : ∃ T, sytToSit T = sytToSit T₁ := ⟨T₁, rfl⟩
  have h₂ : ∃ T, sytToSit T = sytToSit T₂ := ⟨T₂, rfl⟩
  change (if h₁' : ∃ T, sytToSit T = sytToSit T₁ then
      if h₂' : ∃ T, sytToSit T = sytToSit T₂ then
        M h₁'.choose h₂'.choose
      else 0
    else 0) = M T₁ T₂
  rw [dite_eq_left h₁, dite_eq_left h₂]
  congr 1
  · exact sytToSit_injective h₁.choose_spec
  · exact sytToSit_injective h₂.choose_spec

/-- Evaluating `matrixBlockCornerEmbed μ M` vanishes when the row index is outside the image of
`sytToSit`. -/
theorem matrixBlockCornerEmbed_apply_of_notMem_left {n : ℕ} (μ : n.Partition)
    (M : Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    {U₁ U₂ : StandardImmaculateTableau (compositionOfPartition μ)}
    (h₁ : ¬ ∃ T₁, sytToSit T₁ = U₁) :
    matrixBlockCornerEmbed μ M U₁ U₂ = 0 := by
  classical
  change (if h₁' : ∃ T, sytToSit T = U₁ then
      if h₂' : ∃ T, sytToSit T = U₂ then
        M h₁'.choose h₂'.choose
      else 0
    else 0) = 0
  exact dite_eq_right h₁

/-- Evaluating `matrixBlockCornerEmbed μ M` vanishes when the column index is outside the image of
`sytToSit`. -/
theorem matrixBlockCornerEmbed_apply_of_notMem_right {n : ℕ} (μ : n.Partition)
    (M : Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    {U₁ U₂ : StandardImmaculateTableau (compositionOfPartition μ)}
    (h₂ : ¬ ∃ T₂, sytToSit T₂ = U₂) :
    matrixBlockCornerEmbed μ M U₁ U₂ = 0 := by
  classical
  change (if h₁' : ∃ T, sytToSit T = U₁ then
      if h₂' : ∃ T, sytToSit T = U₂ then
        M h₁'.choose h₂'.choose
      else 0
    else 0) = 0
  by_cases h₁ : ∃ T₁, sytToSit T₁ = U₁
  · rw [dite_eq_left h₁, dite_eq_right h₂]
  · exact dite_eq_right h₁

/-- The block-corner embedding `matrixBlockCornerEmbed μ` is injective. -/
theorem matrixBlockCornerEmbed_injective {n : ℕ} (μ : n.Partition) :
    Function.Injective (matrixBlockCornerEmbed (n := n) μ) := by
  intro M N h
  ext T₁ T₂
  have hEntry := congrFun (congrFun h (sytToSit T₁)) (sytToSit T₂)
  simpa only [matrixBlockCornerEmbed_apply_sytToSit] using hEntry

/-- Embed $\bigoplus_{\mu \vdash n} \mathcal{M}_{\mathrm{SYT}(\mu)}(\mathbb{C})$ into the
immaculate algebra $\mathbb{C}\mathcal{I}_n$ as a non-unital $\mathbb{C}$-algebra
homomorphism by mapping each partition block $\alpha(\mu)$ via `matrixBlockCornerEmbed μ` and all
non-partition composition blocks to $0$. -/
noncomputable def piMatrixSymToImmaculateEmbed (n : ℕ) :
    (∀ μ : n.Partition,
      Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ) →ₙₐ[ℂ]
      ImmaculateAlgebra n := by
  classical
  let fn :
      (∀ μ : n.Partition,
        Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
          (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ) →
        ImmaculateAlgebra n :=
    fun M α ↦
      if h : ∃ μ : n.Partition, compositionOfPartition μ = α then
        Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg StandardImmaculateTableau h.choose_spec))
          (matrixBlockCornerEmbed h.choose (M h.choose))
      else 0
  have hPart : ∀ (M) (μ : n.Partition),
      fn M (compositionOfPartition μ) = matrixBlockCornerEmbed μ (M μ) := by
    intro M μ
    have h : ∃ ν : n.Partition, compositionOfPartition ν = compositionOfPartition μ := ⟨μ, rfl⟩
    dsimp only [fn]
    rw [dite_eq_left h]
    have aux : ∀ (ν : n.Partition)
        (hν : compositionOfPartition ν = compositionOfPartition μ),
        Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg StandardImmaculateTableau hν))
          (matrixBlockCornerEmbed ν (M ν)) = matrixBlockCornerEmbed μ (M μ) := by
      rintro ν hν
      obtain rfl : ν = μ := compositionOfPartition_injective hν
      have hrfl : hν = rfl := rfl
      rw [hrfl]
      ext U₁ U₂
      rfl
    exact aux h.choose h.choose_spec
  have hNonPart : ∀ (M) {α : Composition n},
      (¬ ∃ μ : n.Partition, compositionOfPartition μ = α) → fn M α = 0 := by
    intro M α hα
    dsimp only [fn]
    exact dite_eq_right hα
  refine
    { toFun := fn
      map_zero' := by
        funext α
        by_cases h : ∃ μ : n.Partition, compositionOfPartition μ = α
        · obtain ⟨μ, rfl⟩ := h
          rw [hPart]
          exact map_zero (matrixBlockCornerEmbed μ)
        · exact hNonPart 0 h
      map_add' M N := by
        funext α
        by_cases h : ∃ μ : n.Partition, compositionOfPartition μ = α
        · obtain ⟨μ, rfl⟩ := h
          simp only [Pi.add_apply, hPart, map_add]
        · simp only [Pi.add_apply, hNonPart _ h, add_zero]
      map_smul' c M := by
        funext α
        by_cases h : ∃ μ : n.Partition, compositionOfPartition μ = α
        · obtain ⟨μ, rfl⟩ := h
          simp only [Pi.smul_apply, hPart, map_smul, MonoidHom.id_apply]
        · simp only [Pi.smul_apply, hNonPart _ h, smul_zero, MonoidHom.id_apply]
      map_mul' M N := by
        funext α
        by_cases h : ∃ μ : n.Partition, compositionOfPartition μ = α
        · obtain ⟨μ, rfl⟩ := h
          simp only [Pi.mul_apply, hPart, map_mul]
        · simp only [Pi.mul_apply, hNonPart _ h, mul_zero] }

/-- Evaluating `piMatrixSymToImmaculateEmbed n M` on a partition-shaped composition block
`compositionOfPartition μ` returns `matrixBlockCornerEmbed μ (M μ)`. -/
@[simp]
theorem piMatrixSymToImmaculateEmbed_apply_compositionOfPartition (n : ℕ)
    (M : ∀ μ : n.Partition,
      Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    (μ : n.Partition) :
    piMatrixSymToImmaculateEmbed n M (compositionOfPartition μ) =
      matrixBlockCornerEmbed μ (M μ) := by
  classical
  have h : ∃ ν : n.Partition, compositionOfPartition ν = compositionOfPartition μ := ⟨μ, rfl⟩
  change (if h' : ∃ ν : n.Partition, compositionOfPartition ν = compositionOfPartition μ then
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg StandardImmaculateTableau h'.choose_spec))
        (matrixBlockCornerEmbed h'.choose (M h'.choose))
    else 0) = matrixBlockCornerEmbed μ (M μ)
  rw [dite_eq_left h]
  have aux : ∀ (ν : n.Partition)
      (hν : compositionOfPartition ν = compositionOfPartition μ),
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg StandardImmaculateTableau hν))
        (matrixBlockCornerEmbed ν (M ν)) = matrixBlockCornerEmbed μ (M μ) := by
    rintro ν hν
    obtain rfl : ν = μ := compositionOfPartition_injective hν
    have hrfl : hν = rfl := rfl
    rw [hrfl]
    ext U₁ U₂
    rfl
  exact aux h.choose h.choose_spec

/-- Evaluating `piMatrixSymToImmaculateEmbed n M` on a composition block not arising from any
partition yields $0$. -/
theorem piMatrixSymToImmaculateEmbed_apply_of_not_exists (n : ℕ)
    (M : ∀ μ : n.Partition,
      Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    {α : Composition n} (hα : ¬ ∃ μ : n.Partition, compositionOfPartition μ = α) :
    piMatrixSymToImmaculateEmbed n M α = 0 := by
  classical
  change (if h' : ∃ μ : n.Partition, compositionOfPartition μ = α then
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.cast (congrArg StandardImmaculateTableau h'.choose_spec))
        (matrixBlockCornerEmbed h'.choose (M h'.choose))
    else 0) = 0
  exact dite_eq_right hα

/-- The block-corner direct-sum embedding `piMatrixSymToImmaculateEmbed n` is injective. -/
theorem piMatrixSymToImmaculateEmbed_injective (n : ℕ) :
    Function.Injective (piMatrixSymToImmaculateEmbed n) := by
  intro M N h
  funext μ
  have hBlock := congrFun h (compositionOfPartition μ)
  rw [piMatrixSymToImmaculateEmbed_apply_compositionOfPartition,
    piMatrixSymToImmaculateEmbed_apply_compositionOfPartition] at hBlock
  exact matrixBlockCornerEmbed_injective μ hBlock

/-- There exists an injective non-unital $\mathbb{C}$-algebra homomorphism
$\mathbb{C}S_n \hookrightarrow \mathbb{C}\mathcal{I}_n$ realizing the block-corner
embedding. -/
theorem exists_injective_nonUnitalAlgHom_symGroupAlgebra (n : ℕ) :
    ∃ φ : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) →ₙₐ[ℂ] ImmaculateAlgebra n,
      Function.Injective φ := by
  obtain ⟨w⟩ := wedderburn_symGroupAlgebra n
  refine ⟨(piMatrixSymToImmaculateEmbed n).comp w.toAlgHom.toNonUnitalAlgHom, ?_⟩
  exact (piMatrixSymToImmaculateEmbed_injective n).comp w.injective

private noncomputable def nonUnitalAlgEquivOfInjective {R A B : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [NonUnitalSemiring B] [Module R A] [Module R B]
    (φ : A →ₙₐ[R] B) (hφ : Function.Injective φ) : A ≃ₙₐ[R] φ.range :=
  have hbij : Function.Bijective φ.rangeRestrict := by
    refine ⟨(NonUnitalAlgHom.injective_codRestrict _ _ _).mpr hφ, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (NonUnitalAlgHom.mem_range φ).mp hy
    exact ⟨x, rfl⟩
  { Equiv.ofBijective φ.rangeRestrict hbij with
    map_mul' := map_mul φ.rangeRestrict
    map_add' := map_add φ.rangeRestrict
    map_smul' := map_smul φ.rangeRestrict }

/-- There exists a non-unital $\mathbb{C}$-subalgebra of $\mathbb{C}\mathcal{I}_n$ isomorphic to
$\mathbb{C}S_n$. -/
theorem exists_nonUnitalSubalgebra_algEquiv_symGroupAlgebra (n : ℕ) :
    ∃ S : NonUnitalSubalgebra ℂ (ImmaculateAlgebra n),
      Nonempty (MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ≃ₙₐ[ℂ] S) := by
  obtain ⟨φ, hφ⟩ := exists_injective_nonUnitalAlgHom_symGroupAlgebra n
  exact ⟨φ.range, ⟨nonUnitalAlgEquivOfInjective φ hφ⟩⟩

/-- The augmentation $\mathbb{C}$-algebra homomorphism $\varepsilon : \mathbb{C}S_n \to \mathbb{C}$
summing coefficients of group elements (corresponding to the $1$-dimensional trivial representation
$(n)$). -/
noncomputable def symGroupAugmentation (n : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) →ₐ[ℂ] ℂ where
  __ := MonoidAlgebra.augmentation ℂ (Equiv.Perm (Fin n))
  commutes' c := by
    change MonoidAlgebra.augmentation ℂ (Equiv.Perm (Fin n))
        (algebraMap ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) c) = c
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.augmentation_single]

/-- Evaluating `symGroupAugmentation n` agrees with `TauCeti.MonoidAlgebra.augmentation`. -/
@[simp]
theorem symGroupAugmentation_apply (n : ℕ) (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :
    symGroupAugmentation n x = MonoidAlgebra.augmentation ℂ (Equiv.Perm (Fin n)) x :=
  rfl

/-- Lift a non-unital algebra homomorphism $\varphi : A \to_{\mathrm{nu}} B$ and a unital
character $\varepsilon : A \to \mathbb{C}$ to a unital algebra homomorphism
$x \mapsto \varphi(x) + \varepsilon(x)(1_B - \varphi(1_A))$, which is injective whenever $\varphi$
is injective. -/
noncomputable def unitalizeViaCharacter {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₙₐ[ℂ] B) (ε : A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] B where
  toFun x := φ x + ε x • ((1 : B) - φ 1)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simp only [map_add, add_smul]
    abel
  map_mul' x y := by
    have hL : ((1 : B) - φ 1) * φ y = 0 := by
      rw [sub_mul, one_mul, ← map_mul, one_mul, sub_self]
    have hR : φ x * ((1 : B) - φ 1) = 0 := by
      rw [mul_sub, mul_one, ← map_mul, mul_one, sub_self]
    have hIdem : ((1 : B) - φ 1) * ((1 : B) - φ 1) = (1 : B) - φ 1 := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      rw [← map_mul, one_mul]
      abel
    simp only [map_mul, add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hL, hR,
      smul_zero, add_zero, zero_add, smul_smul, mul_comm (ε x) (ε y), hIdem]
  commutes' c := by
    have hε : ε 1 = 1 := map_one ε
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hε, smul_eq_mul, mul_one,
      ← smul_add, add_sub_cancel, Algebra.algebraMap_eq_smul_one]

/-- Pointwise formula for `unitalizeViaCharacter`. -/
@[simp]
theorem unitalizeViaCharacter_apply {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₙₐ[ℂ] B) (ε : A →ₐ[ℂ] ℂ) (x : A) :
    unitalizeViaCharacter φ ε x = φ x + ε x • ((1 : B) - φ 1) :=
  rfl

/-- `unitalizeViaCharacter φ ε` is injective whenever $\varphi$ is injective. -/
theorem unitalizeViaCharacter_injective {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] {φ : A →ₙₐ[ℂ] B} (hφ : Function.Injective φ) (ε : A →ₐ[ℂ] ℂ) :
    Function.Injective (unitalizeViaCharacter φ ε) := by
  intro x y hxy
  have hmul := congrArg (φ 1 * ·) hxy
  have hAnn : φ 1 * ((1 : B) - φ 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, one_mul, sub_self]
  dsimp only [unitalizeViaCharacter_apply] at hmul
  simp only [mul_add, Algebra.mul_smul_comm, hAnn, smul_zero, add_zero, ← map_mul,
    one_mul] at hmul
  exact hφ hmul

/-- Explicit block-entry behavior of the unital embedding
`unitalizeViaCharacter φ₀ (symGroupAugmentation n)` on partition and non-partition blocks of
$\mathbb{C}\mathcal{I}_n$. -/
theorem unitalizeViaCharacter_symGroupEmbed_apply (n : ℕ)
    (w : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ≃ₐ[ℂ]
      ∀ μ : n.Partition,
        Matrix (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
          (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) ℂ)
    (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :
    let φ₀ := (piMatrixSymToImmaculateEmbed n).comp w.toAlgHom.toNonUnitalAlgHom
    let ψ := unitalizeViaCharacter φ₀ (symGroupAugmentation n)
    (∀ (μ : n.Partition)
        (T₁ T₂ : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)),
      ψ x (compositionOfPartition μ) (sytToSit T₁) (sytToSit T₂) = w x μ T₁ T₂) ∧
    (∀ (μ : n.Partition) (U₁ U₂ : StandardImmaculateTableau (compositionOfPartition μ)),
      (¬ ∃ T₁, sytToSit T₁ = U₁) ∨ (¬ ∃ T₂, sytToSit T₂ = U₂) →
      ψ x (compositionOfPartition μ) U₁ U₂ =
        if U₁ = U₂ then symGroupAugmentation n x else 0) ∧
    (∀ α : Composition n, (¬ ∃ μ : n.Partition, compositionOfPartition μ = α) →
      ψ x α = symGroupAugmentation n x • 1) := by
  intro φ₀ ψ
  have hφ₀_apply : ∀ (z : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (μ : n.Partition),
      φ₀ z (compositionOfPartition μ) = matrixBlockCornerEmbed μ (w z μ) :=
    fun z μ ↦ piMatrixSymToImmaculateEmbed_apply_compositionOfPartition n (w z) μ
  refine ⟨?_, ?_, ?_⟩
  · intro μ T₁ T₂
    dsimp only [ψ]
    rw [unitalizeViaCharacter_apply]
    change φ₀ x (compositionOfPartition μ) (sytToSit T₁) (sytToSit T₂) +
        symGroupAugmentation n x •
          ((1 : Matrix (StandardImmaculateTableau (compositionOfPartition μ))
            (StandardImmaculateTableau (compositionOfPartition μ)) ℂ)
              (sytToSit T₁) (sytToSit T₂) -
            φ₀ 1 (compositionOfPartition μ) (sytToSit T₁) (sytToSit T₂)) = w x μ T₁ T₂
    rw [hφ₀_apply, hφ₀_apply, matrixBlockCornerEmbed_apply_sytToSit,
      matrixBlockCornerEmbed_apply_sytToSit, map_one, Pi.one_apply]
    by_cases hT : T₁ = T₂
    · subst hT; simp
    · have hSit : sytToSit T₁ ≠ sytToSit T₂ := fun h ↦ hT (sytToSit_injective h)
      simp [Matrix.one_apply_ne hT, Matrix.one_apply_ne hSit]
  · intro μ U₁ U₂ hnot
    have hPhi : φ₀ x (compositionOfPartition μ) U₁ U₂ = 0 := by
      rw [hφ₀_apply]
      rcases hnot with h1' | h2'
      · exact matrixBlockCornerEmbed_apply_of_notMem_left μ _ h1'
      · exact matrixBlockCornerEmbed_apply_of_notMem_right μ _ h2'
    have hPhiOne : φ₀ 1 (compositionOfPartition μ) U₁ U₂ = 0 := by
      rw [hφ₀_apply]
      rcases hnot with h1' | h2'
      · exact matrixBlockCornerEmbed_apply_of_notMem_left μ _ h1'
      · exact matrixBlockCornerEmbed_apply_of_notMem_right μ _ h2'
    change φ₀ x (compositionOfPartition μ) U₁ U₂ +
        symGroupAugmentation n x •
          ((1 : Matrix (StandardImmaculateTableau (compositionOfPartition μ))
            (StandardImmaculateTableau (compositionOfPartition μ)) ℂ) U₁ U₂ -
            φ₀ 1 (compositionOfPartition μ) U₁ U₂) =
      if U₁ = U₂ then symGroupAugmentation n x else 0
    rw [hPhi, hPhiOne, zero_add, sub_zero, smul_eq_mul]
    by_cases hU : U₁ = U₂
    · subst hU; simp
    · simp [hU]
  · intro α hα
    have hx : φ₀ x α = 0 := piMatrixSymToImmaculateEmbed_apply_of_not_exists n _ hα
    have h1 : φ₀ 1 α = 0 := piMatrixSymToImmaculateEmbed_apply_of_not_exists n _ hα
    change φ₀ x α + symGroupAugmentation n x • (1 - φ₀ 1 α) = symGroupAugmentation n x • 1
    rw [hx, h1, zero_add, sub_zero]

/-- There exists an injective unital $\mathbb{C}$-algebra homomorphism
$\mathbb{C}S_n \hookrightarrow \mathbb{C}\mathcal{I}_n$. -/
theorem exists_injective_algHom_symGroupAlgebra (n : ℕ) :
    ∃ φ : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) →ₐ[ℂ] ImmaculateAlgebra n,
      Function.Injective φ := by
  obtain ⟨w⟩ := wedderburn_symGroupAlgebra n
  let φ₀ := (piMatrixSymToImmaculateEmbed n).comp w.toAlgHom.toNonUnitalAlgHom
  have hφ₀ : Function.Injective φ₀ :=
    (piMatrixSymToImmaculateEmbed_injective n).comp w.injective
  exact ⟨unitalizeViaCharacter φ₀ (symGroupAugmentation n),
    unitalizeViaCharacter_injective hφ₀ (symGroupAugmentation n)⟩

/-- There exists a unital $\mathbb{C}$-subalgebra of $\mathbb{C}\mathcal{I}_n$ isomorphic to
$\mathbb{C}S_n$. -/
theorem exists_subalgebra_algEquiv_symGroupAlgebra (n : ℕ) :
    ∃ S : Subalgebra ℂ (ImmaculateAlgebra n),
      Nonempty (MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ≃ₐ[ℂ] S) := by
  obtain ⟨φ, hφ⟩ := exists_injective_algHom_symGroupAlgebra n
  exact ⟨φ.range, ⟨AlgEquiv.ofInjective φ hφ⟩⟩

end Embeddings

end Papers.arxiv_2507_02539
