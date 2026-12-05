module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.Symmetric.SubgroupFourierSparsity
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2505_23609.Defs
import Mathlib.Analysis.Real.Sqrt
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Fourier Sparsity on $S_n / S_{n-2}$ and Conjugation/Column-Count Witnesses

Formalizes Fourier sparsity for right-$S_{n-2}$-invariant functions on $S_n$, matrix-entry
column/block vanishing of `reducedKSpectrum`, the trace identity on the trivial representation
`(n)`, and genuine-carrier counterexamples for two paper discrepancies in `arXiv:2505.23609v1`,
proved under standard Lean axioms:

1. **Fourier sparsity** (`paper.tex:309–321`, Table 1 `L1228–1242`, Appendix B `L1364–1427`):
   vanishing outside `Nat.Partition.twoLastActiveSet n`, column vanishing outside
   `IsTwoLastTrivial`, active dimensions `(1, n - 1, n * (n - 3) / 2, (n - 1) * (n - 2) / 2)`,
   active column counts `(1, 2, 1, 1)`, self-adjointness of `subgroupTrivialProjector`, and the
   $n = 4$ loopless `{0, 1}` graph witness refuting the swapped `(n - 1, 1)` vs. `(n - 2, 2)`
   column counts in `L696` and `L1421`.
2. **Complex-conjugation discrepancy** (`L330` vs. `L334`, `L389` vs. `L395`, `L455` vs. `L468`):
   loopless complex-weighted $4$-vertex graphs with identical unconjugated $3$-correlations and
   literal Skew Spectrum sums yet distinct $3$-Spectra at `(4)`.
-/

public section
open scoped BigOperators InnerProductSpace Matrix
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation
open TauCeti (StandardYoungTableau)
open PaperLib

/-! ### Part 1: Fourier Sparsity on $S_n / S_{n-2}$ and `(3, 1)` vs. `(2, 2)` Witness -/
section FourierSparsity
variable {n : ℕ}

/-- The subgroup trivial projector onto `Perm.finTwoLastStabilizer n` in the Young orthogonal
unitary representation is self-adjoint. -/
theorem adjoint_subgroupTrivialProjector_spechtUnitaryRep (lam : n.Partition) :
    (subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)).adjoint =
      subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) :=
  adjoint_subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)
    (Nat.Partition.spechtUnitaryRep_isUnitary lam)

/-- Factorization of the normalized Fourier transform of a right-`finTwoLastStabilizer n`
invariant signal through a sum over left cosets composed with the trivial projector. -/
theorem normalizedFourierTransform_eq_coset_sum_twoLastStabilizer {f : Perm (Fin n) → ℂ}
    (hf : IsRightTwoLastInvariant f) (lam : n.Partition) :
    normalizedFourierTransform f lam.spechtUnitaryRep =
      ((Fintype.card (Perm.finTwoLastStabilizer n) : ℂ) /
        (Fintype.card (Perm (Fin n)) : ℂ)) •
        (∑ q : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n,
          f (Quotient.out q) • lam.spechtUnitaryRep (Quotient.out q)) ∘ₗ
          subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) := by
  rw [normalizedFourierTransform_eq_coset_sum_comp_subgroupTrivialProjector
    (Perm.finTwoLastStabilizer n) (isRightTwoLastInvariant_iff.mp hf) lam.spechtUnitaryRep]
  congr 1; ext v; simp [LinearMap.sum_apply]

open _root_.Nat.Partition in
/-- For any right-`finTwoLastStabilizer n`-invariant signal, the number of non-zero columns of
its normalized Fourier transform at `lam` is at most the count of two-last trivial tableaux. -/
theorem ncard_nonzero_fourier_cols_le_card_twoLastTrivial {f : Perm (Fin n) → ℂ}
    (hf : IsRightTwoLastInvariant f) (lam : n.Partition) :
    Set.ncard {T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam) |
      ∃ T₁ : StandardYoungTableau (YoungDiagram.ofPartition lam),
        LinearMap.toMatrix
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
          (normalizedFourierTransform f lam.spechtUnitaryRep) T₁ T₂ ≠ 0} ≤
      Fintype.card
        {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} := by
  have hf' := isRightTwoLastInvariant_iff.mp hf
  have hsub : {T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam) |
      ∃ T₁ : StandardYoungTableau (YoungDiagram.ofPartition lam),
        LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
          (EuclideanSpace.basisFun _ ℂ).toBasis
          (normalizedFourierTransform f lam.spechtUnitaryRep) T₁ T₂ ≠ 0} ⊆
      {T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam) | T₂.IsTwoLastTrivial} := by
    rintro T₂ ⟨T₁, hne⟩
    by_contra hnot
    exact hne
      (toMatrix_normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
        lam f hf' T₁ T₂ hnot)
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq ?_
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card]

open _root_.Nat.Partition in
/-- Fourier sparsity theorem for right-`finTwoLastStabilizer n`-invariant functions ($n \ge 4$):
outside `Nat.Partition.twoLastActiveSet n` the Fourier transform vanishes; inside every irrep,
columns with `¬ T.IsTwoLastTrivial` vanish; the four active partitions have cardinality $4$,
dimensions `(1, n - 1, n * (n - 3) / 2, (n - 1) * (n - 2) / 2)`, active tableau counts
`(1, 2, 1, 1)`, and self-adjoint trivial projectors. -/
theorem fourier_sparsity_twoLastStabilizer (hn : 4 ≤ n) {f : Perm (Fin n) → ℂ}
    (hf : IsRightTwoLastInvariant f) :
    (∀ lam ∉ Nat.Partition.twoLastActiveSet n,
      normalizedFourierTransform f lam.spechtUnitaryRep = 0) ∧
    (∀ (lam : n.Partition) (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)),
      ¬ T₂.IsTwoLastTrivial →
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (normalizedFourierTransform f lam.spechtUnitaryRep) T₁ T₂ = 0) ∧
    (Nat.Partition.twoLastActiveSet n).card = 4 ∧
    (Module.finrank ℂ (EuclideanSpace ℂ
        (StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)))) = 1 ∧
      Module.finrank ℂ (EuclideanSpace ℂ
        (StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.hookPartition n 1)))) =
        n - 1 ∧
      Module.finrank ℂ (EuclideanSpace ℂ
        (StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.schreyerPartition n 2)))) =
        n * (n - 3) / 2 ∧
      Module.finrank ℂ (EuclideanSpace ℂ
        (StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.hookPartition n 2)))) =
        (n - 1) * (n - 2) / 2) ∧
    (Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) // T.IsTwoLastTrivial} = 1 ∧
      Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition n 1)) // T.IsTwoLastTrivial} = 2 ∧
      Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.schreyerPartition n 2)) //
        T.IsTwoLastTrivial} = 1 ∧
      Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition n 2)) // T.IsTwoLastTrivial} = 1) ∧
    (∀ lam : n.Partition,
      (subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)).adjoint =
        subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)) :=
  let hf' := isRightTwoLastInvariant_iff.mp hf
  ⟨fun lam hlam ↦
    normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet
      hn lam hlam f hf',
   fun lam T₁ T₂ hT₂ ↦
    toMatrix_normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
      lam f hf' T₁ T₂ hT₂,
   card_twoLastActiveSet hn,
   ⟨finrank_spechtUnitaryRep_indiscrete n,
    finrank_spechtUnitaryRep_hookPartition_one (by omega),
    finrank_spechtUnitaryRep_schreyerPartition_two hn,
    finrank_spechtUnitaryRep_hookPartition_two (by omega)⟩,
   ⟨card_twoLastTrivial_indiscrete hn,
    card_twoLastTrivial_hookPartition_one hn,
    card_twoLastTrivial_schreyerPartition_two hn,
    card_twoLastTrivial_hookPartition_two hn⟩,
   adjoint_subgroupTrivialProjector_spechtUnitaryRep⟩

open _root_.Nat.Partition in
/-- Both rows and columns of `reducedKSpectrum` vanish outside `IsTwoLastTrivial` for any
right-`finTwoLastStabilizer n`-invariant multi-orbit signal. -/
theorem toMatrix_reducedKSpectrum_eq_zero_of_not_isTwoLastTrivial (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (lam : n.Partition) (I : Fin k → Fin d)
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hnot : ¬ (T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial)) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep
        (Perm.finTwoLastStabilizer n) I) T₁ T₂ = 0 := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  have hf_last := isRightTwoLastInvariant_iff.mp
    (isRightTwoLastInvariant_pi_iff.mp hf (I ⟨k - 1, by omega⟩))
  rw [reducedKSpectrum_eq_subgroupTrivialProjector_comp _ _ _ _ _ _
      (spechtUnitaryRep_isUnitary lam),
    LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply,
    LinearMap.comp_apply]
  by_cases hT₂ : T₂.IsTwoLastTrivial
  · have hT₁ : ¬ T₁.IsTwoLastTrivial := fun h₁ ↦ hnot ⟨h₁, hT₂⟩
    rw [bℂ.repr_apply_apply, ← LinearMap.adjoint_inner_left,
      adjoint_subgroupTrivialProjector_spechtUnitaryRep,
      subgroupTrivialProjector_spechtUnitaryRep_basisFun,
      ite_eq_right_iff.mpr fun h ↦ absurd h hT₁, inner_zero_left]
  · rw [kSpectrum_apply,
      normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
        lam _ hf_last T₂ hT₂, map_zero, map_zero, map_zero, PiLp.zero_apply]

/-- For any right-`finTwoLastStabilizer n`-invariant multi-orbit signal, `reducedKSpectrum` at
`lam` has at most `(card {T // T.IsTwoLastTrivial}) ^ 2` non-zero matrix entries. -/
theorem ncard_nonzero_entries_reducedKSpectrum_le (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (lam : n.Partition) (I : Fin k → Fin d) :
    Set.ncard {p : StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) |
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep
          (Perm.finTwoLastStabilizer n) I) p.1 p.2 ≠ 0} ≤
      Fintype.card
        {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2 := by
  have hsub : {p : StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) |
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep
          (Perm.finTwoLastStabilizer n) I) p.1 p.2 ≠ 0} ⊆
      {p : StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) |
        p.1.IsTwoLastTrivial ∧ p.2.IsTwoLastTrivial} := by
    rintro ⟨T₁, T₂⟩ hne
    by_contra hnot
    exact hne (toMatrix_reducedKSpectrum_eq_zero_of_not_isTwoLastTrivial
      k d hk hf Gtuple lam I T₁ T₂ hnot)
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq ?_
  let S := {T : StandardYoungTableau (YoungDiagram.ofPartition lam) | T.IsTwoLastTrivial}
  have hprod : {p : StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) |
      p.1.IsTwoLastTrivial ∧ p.2.IsTwoLastTrivial} = S ×ˢ S := rfl
  have hcardS : S.ncard = Fintype.card
      {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} := by
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card]
  rw [hprod, Set.ncard_prod, hcardS, sq]

private lemma normalizedFourierTransform_ind_finTwoLastStabilizer (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm (Fin n)) V) :
    normalizedFourierTransform
      (graphFunction hn (Matrix.of fun i j : Fin n ↦
        if i = ⟨n - 1, by omega⟩ ∧ j = ⟨n - 2, by omega⟩ then (1 : ℂ) else 0)) ρ =
      ((Fintype.card (Perm.finTwoLastStabilizer n) : ℂ) /
        (Fintype.card (Perm (Fin n)) : ℂ)) •
        subgroupTrivialProjector ρ (Perm.finTwoLastStabilizer n) := by
  classical
  let H := Perm.finTwoLastStabilizer n
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if i = ⟨n - 1, by omega⟩ ∧ j = ⟨n - 2, by omega⟩ then 1 else 0
  have hmem : ∀ g : Perm (Fin n), graphFunction hn A g = if g ∈ H then 1 else 0 := fun g ↦ by
    dsimp only [A]
    rw [graphFunction_apply, Matrix.of_apply]
    by_cases hg : g ∈ H
    · have hg' := (Perm.mem_finTwoLastStabilizer_iff_of_two_le hn).mp hg
      simp [hg, hg']
    · have hg' : ¬ (g ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧
          g ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩) := by
        rwa [and_comm, ← Perm.mem_finTwoLastStabilizer_iff_of_two_le hn]
      simp [hg, hg']
  ext v
  rw [normalizedFourierTransform_apply, LinearMap.smul_apply, subgroupTrivialProjector_apply,
    smul_smul]
  have hsum : (∑ s : Perm (Fin n), graphFunction hn A s • ρ s v) = ∑ h : H, ρ h.1 v := by
    simp_rw [hmem, ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
      ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ H))]
    exact Fintype.sum_equiv
      { toFun := fun s ↦ ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        invFun := fun h ↦ ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  rw [hsum]; congr 1
  have hcH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hcH, one_mul]

/-- Counterexample witness on $n = 4$: `(3, 1)` has `2` two-last trivial tableaux and a
loopless `{0, 1}` graph whose normalized Fourier transform has `2` non-zero columns and whose
reduced Skew Spectrum at `g₁ = 1` has `2` non-zero entries, whereas `(2, 2)` has at most `1`
non-zero Fourier column for every right-`finTwoLastStabilizer 4`-invariant signal. -/
theorem exists_rightTwoLastInvariant_hookOne_two_nonzero_cols_and_schreyerTwo_at_most_one :
    Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition 4 1)) // T.IsTwoLastTrivial} = 2 ∧
    Fintype.card {T : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.schreyerPartition 4 2)) //
        T.IsTwoLastTrivial} = 1 ∧
    (∃ A : Matrix (Fin 4) (Fin 4) ℂ,
      IsLoopless A ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      Set.ncard {T₂ : StandardYoungTableau
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition 4 1)) |
        ∃ T₁ : StandardYoungTableau
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition 4 1)),
          LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
            (EuclideanSpace.basisFun _ ℂ).toBasis
            (normalizedFourierTransform (graphFunction (by decide) A)
              (Nat.Partition.hookPartition 4 1).spechtUnitaryRep) T₁ T₂ ≠ 0} = 2 ∧
      Set.ncard {p : StandardYoungTableau
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition 4 1)) ×
          StandardYoungTableau
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition 4 1)) |
        LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
          (EuclideanSpace.basisFun _ ℂ).toBasis
          (reducedSkewSpectrum (graphFunction (by decide) A) 1
            (Nat.Partition.hookPartition 4 1).spechtUnitaryRep
            (Perm.finTwoLastStabilizer 4)) p.1 p.2 ≠ 0} = 2) ∧
    (∀ (f : Perm (Fin 4) → ℂ), IsRightTwoLastInvariant f →
      Set.ncard {T₂ : StandardYoungTableau
          (YoungDiagram.ofPartition (Nat.Partition.schreyerPartition 4 2)) |
        ∃ T₁ : StandardYoungTableau
            (YoungDiagram.ofPartition (Nat.Partition.schreyerPartition 4 2)),
          LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
            (EuclideanSpace.basisFun _ ℂ).toBasis
            (normalizedFourierTransform f
              (Nat.Partition.schreyerPartition 4 2).spechtUnitaryRep) T₁ T₂ ≠ 0} ≤ 1) := by
  refine ⟨Nat.Partition.card_twoLastTrivial_hookPartition_one le_rfl,
    Nat.Partition.card_twoLastTrivial_schreyerPartition_two le_rfl, ?_, fun f hf ↦ ?_⟩
  · let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      if i = ⟨3, by decide⟩ ∧ j = ⟨2, by decide⟩ then 1 else 0
    let lam := Nat.Partition.hookPartition 4 1
    let H := Perm.finTwoLastStabilizer 4
    let c : ℂ := (Fintype.card H : ℂ) / (Fintype.card (Perm (Fin 4)) : ℂ)
    have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hloop : IsLoopless A := isLoopless_iff.mpr fun i ↦ by fin_cases i <;> simp [A]
    have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
      dsimp [A]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hval : ∀ g, graphFunction (by decide) A g = 0 ∨ graphFunction (by decide) A g = 1 :=
      fun g ↦ by rw [graphFunction_apply]; exact h01 _ _
    have hft : normalizedFourierTransform (graphFunction (by decide) A) lam.spechtUnitaryRep =
        c • subgroupTrivialProjector lam.spechtUnitaryRep H :=
      normalizedFourierTransform_ind_finTwoLastStabilizer (by decide) lam.spechtUnitaryRep
    have hf_idem : ∀ g, graphFunction (by decide) A g * graphFunction (by decide) A (g * 1) =
        graphFunction (by decide) A g := fun g ↦ by
      rw [mul_one]
      rcases hval g with h | h <;> rw [h] <;> norm_num
    have hf_im : ∀ g, (graphFunction (by decide) A g).im = 0 := fun g ↦ by
      rcases hval g with h | h <;> rw [h] <;> simp
    have hred : reducedSkewSpectrum (graphFunction (by decide) A) 1 lam.spechtUnitaryRep H =
        (star c * c) • subgroupTrivialProjector lam.spechtUnitaryRep H := by
      dsimp only [H]
      rw [reducedSkewSpectrum_eq_adjoint_comp_of_im_eq_zero hf_im, skewRFactor_def,
        show (fun g ↦ graphFunction (by decide) A g * graphFunction (by decide) A (g * 1)) =
          graphFunction (by decide) A from funext hf_idem,
        hft, LinearMap.smul_comp, subgroupTrivialProjector_comp_self,
        map_smulₛₗ LinearMap.adjoint, adjoint_subgroupTrivialProjector_spechtUnitaryRep,
        LinearMap.smul_comp, LinearMap.comp_smul, subgroupTrivialProjector_comp_self,
        smul_smul]
      rfl
    have hsc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
    refine ⟨A, hloop, h01, ?_, ?_⟩
    · have hset : {T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam) |
          ∃ T₁ : StandardYoungTableau (YoungDiagram.ofPartition lam),
            LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
              (EuclideanSpace.basisFun _ ℂ).toBasis
              (normalizedFourierTransform (graphFunction (by decide) A)
                lam.spechtUnitaryRep) T₁ T₂ ≠ 0} =
          {T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam) | T₂.IsTwoLastTrivial} := by
        ext T₂
        simp only [Set.mem_ofPred_eq, hft, map_smul, Matrix.smul_apply, smul_eq_mul, H,
          Nat.Partition.toMatrix_subgroupTrivialProjector_spechtUnitaryRep]
        constructor
        · rintro ⟨T₁, hne⟩
          by_contra hnot
          have h : ¬ (T₁ = T₂ ∧ T₂.IsTwoLastTrivial) := fun hp ↦ hnot hp.2
          exact hne <| by simp only [h, ↓reduceIte, mul_zero]
        · intro hT₂
          refine ⟨T₂, ?_⟩
          simp only [hT₂, and_self, ↓reduceIte, mul_one]
          exact hc
      rw [hset, ← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card]
      exact Nat.Partition.card_twoLastTrivial_hookPartition_one le_rfl
    · have hset : {p : StandardYoungTableau (YoungDiagram.ofPartition lam) ×
            StandardYoungTableau (YoungDiagram.ofPartition lam) |
          LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
            (EuclideanSpace.basisFun _ ℂ).toBasis
            (reducedSkewSpectrum (graphFunction (by decide) A) 1
              lam.spechtUnitaryRep H) p.1 p.2 ≠ 0} =
          (fun T : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦ (T, T)) ''
            {T : StandardYoungTableau (YoungDiagram.ofPartition lam) | T.IsTwoLastTrivial} := by
        ext ⟨T₁, T₂⟩
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, hred, map_smul,
          Matrix.smul_apply, smul_eq_mul, H,
          Nat.Partition.toMatrix_subgroupTrivialProjector_spechtUnitaryRep]
        constructor
        · intro hne
          by_cases h : T₁ = T₂ ∧ T₂.IsTwoLastTrivial
          · exact ⟨T₂, h.2, h.1.symm, rfl⟩
          · exact absurd (by simp only [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, mul_zero]) hne
        · rintro ⟨T, hT, rfl, rfl⟩
          simp only [hT, and_self, ↓reduceIte, mul_one]
          exact hsc
      rw [hset, Set.ncard_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1,
        ← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card]
      exact Nat.Partition.card_twoLastTrivial_hookPartition_one le_rfl
  · exact (ncard_nonzero_fourier_cols_le_card_twoLastTrivial hf
      (Nat.Partition.schreyerPartition 4 2)).trans_eq
      (Nat.Partition.card_twoLastTrivial_schreyerPartition_two le_rfl)

end FourierSparsity

/-! ### Part 2: Trace on `(n)` and Complex Conjugation Discrepancy Witness -/
section ComplexConjugationWitness

/-- Trace of the normalized Fourier transform of any function `h : Perm (Fin n) → ℂ` on the
trivial representation `(n)` equals `|S_n|⁻¹ * ∑ s, h s`. -/
theorem trace_normalizedFourierTransform_indiscrete {n : ℕ} (h : Perm (Fin n) → ℂ) :
    LinearMap.trace ℂ _
      (normalizedFourierTransform h (Nat.Partition.indiscrete n).spechtUnitaryRep) =
      (Fintype.card (Perm (Fin n)) : ℂ)⁻¹ * ∑ s : Perm (Fin n), h s := by
  have heq : normalizedFourierTransform h (Nat.Partition.indiscrete n).spechtUnitaryRep =
      (Fintype.card (Perm (Fin n)) : ℂ)⁻¹ • ∑ s : Perm (Fin n),
        h s • (Nat.Partition.indiscrete n).spechtUnitaryRep s := by
    ext v; simp [LinearMap.sum_apply]
  rw [heq, map_smul, map_sum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change h s * (Nat.Partition.indiscrete n).spechtUnitaryRep.character s = h s
  rw [Nat.Partition.character_spechtUnitaryRep, TauCeti.spechtChar_indiscrete,
    Int.cast_one, mul_one]

/-- Complex-valued loopless graphs on $n = 4$ whose right-`finTwoLastStabilizer 4`-invariant
signals have identical unconjugated $3$-correlations and literal Skew Spectrum sums everywhere,
yet distinct $3$-Spectra at the trivial representation `(4)`. -/
theorem exists_complex_rightTwoLastInvariant_kCorrelation_eq_kSpectrum_ne :
    ∃ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ,
      IsLoopless A₁ ∧ IsLoopless A₂ ∧
      let f₁ : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A₁ g
      let f₂ : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A₂ g
      IsRightTwoLastInvariant f₁ ∧ IsRightTwoLastInvariant f₂ ∧
      (∀ (Gtuple : Fin 2 → Perm (Fin 4)) (I : Fin 3 → Fin 1),
        kCorrelation 3 1 (by decide) f₁ Gtuple I =
          kCorrelation 3 1 (by decide) f₂ Gtuple I) ∧
      (∀ (g₁ : Perm (Fin 4)) (lam : (4 : ℕ).Partition),
        skewSpectrum (graphFunction (by decide) A₁) g₁ lam.spechtUnitaryRep =
          skewSpectrum (graphFunction (by decide) A₂) g₁ lam.spechtUnitaryRep) ∧
      (∀ (Gtuple : Fin 1 → Perm (Fin 4)) (I : Fin 3 → Fin 1),
        kSpectrum 3 1 (by decide) f₁ Gtuple (Nat.Partition.indiscrete 4).spechtUnitaryRep I ≠
          kSpectrum 3 1 (by decide) f₂ Gtuple
            (Nat.Partition.indiscrete 4).spechtUnitaryRep I) := by
  let ω : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω_re : ω.re = -1 / 2 := by simp [ω]
  have hω_im : ω.im = Real.sqrt 3 / 2 := by simp [ω]
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
        hω_re, hω_im]
      nlinarith [hsq3]
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
        hω_re, hω_im]
      ring
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hω_star : star (ω ^ 2) * ω ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [sq, star_mul', Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, hω_re, hω_im] at hre
    nlinarith [hsq3]
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let A₂ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = j then 0 else ω
  have hg₁ : ∀ g : Perm (Fin 4), graphFunction (by decide) A₁ g = 1 :=
    fun g ↦ by simp [graphFunction_apply, A₁]
  have hg₂ : ∀ g : Perm (Fin 4), graphFunction (by decide) A₂ g = ω :=
    fun g ↦ by simp [graphFunction_apply, A₂]
  refine ⟨A₁, A₂, isLoopless_iff.mpr fun i ↦ by simp [A₁],
    isLoopless_iff.mpr fun i ↦ by simp [A₂], ?_, ?_, ?_, ?_, ?_⟩
  · rw [isRightTwoLastInvariant_pi_iff]
    exact fun _ ↦ isRightTwoLastInvariant_graphFunction (by decide) A₁
  · rw [isRightTwoLastInvariant_pi_iff]
    exact fun _ ↦ isRightTwoLastInvariant_graphFunction (by decide) A₂
  · intro Gtuple I
    rw [kCorrelation_def, kCorrelation_def]; congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [hg₁, hg₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring_nf; rw [hω3]
  · intro g₁ lam
    rw [skewSpectrum_def, skewSpectrum_def]; congr 1
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    simp only [hg₁, hg₂]
    ring_nf; rw [hω3]
  · intro Gtuple I heq
    let ρ := (Nat.Partition.indiscrete 4).spechtUnitaryRep
    let P₁ := normalizedFourierTransform (fun _ : Perm (Fin 4) ↦ (1 : ℂ)) ρ
    have htr : LinearMap.trace ℂ _ P₁ = 1 := by
      rw [trace_normalizedFourierTransform_indiscrete]
      simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at htr; norm_num at htr
    obtain ⟨v, hv⟩ : ∃ v, P₁ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hP₁_ne (LinearMap.ext hall)
    have hPP_ne : P₁.adjoint ∘ₗ P₁ ≠ 0 := fun h0 ↦ hv <| inner_self_eq_zero.mp <| by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, h0, LinearMap.zero_apply,
        inner_zero_right]
    have hrf₁ : kSpectrumRFun 3 1 (by decide) (fun g _ ↦ graphFunction (by decide) A₁ g)
        Gtuple (fun l ↦ I ⟨l.1, by omega⟩) = fun _ ↦ 1 := by
      ext g; rw [kSpectrumRFun_apply, Fin.prod_univ_one, hg₁, hg₁, mul_one]
    have hrf₂ : kSpectrumRFun 3 1 (by decide) (fun g _ ↦ graphFunction (by decide) A₂ g)
        Gtuple (fun l ↦ I ⟨l.1, by omega⟩) = (ω ^ 2) • fun _ : Perm (Fin 4) ↦ (1 : ℂ) := by
      ext g; rw [kSpectrumRFun_apply, Fin.prod_univ_one, hg₂, hg₂, ← sq]; simp
    have hf₁_eq : (fun g ↦ graphFunction (by decide) A₁ g) = fun _ ↦ 1 := funext hg₁
    have hf₂_eq : (fun g ↦ graphFunction (by decide) A₂ g) = ω • fun _ ↦ (1 : ℂ) :=
      funext fun g ↦ by rw [hg₂]; simp
    rw [kSpectrum_def, kSpectrum_def, kSpectrumRFactor_def, kSpectrumRFactor_def,
      hrf₁, hrf₂, hf₁_eq, hf₂_eq, normalizedFourierTransform_smul,
      normalizedFourierTransform_smul, map_smulₛₗ LinearMap.adjoint,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul] at heq
    change P₁.adjoint ∘ₗ P₁ = (star (ω ^ 2) * ω) • (P₁.adjoint ∘ₗ P₁) at heq
    have hsub : (1 - star (ω ^ 2) * ω) • (P₁.adjoint ∘ₗ P₁) = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    rcases smul_eq_zero.mp hsub with hsc | h0
    · exact hω_star (sub_eq_zero.mp hsc).symm
    · exact hPP_ne h0

end ComplexConjugationWitness
end Papers.arxiv_2505_23609
