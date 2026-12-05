module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_itcs_2025_64.AsymptoticRank
public import Papers.lipics_itcs_2025_64.CompositionBasis
public import Papers.lipics_itcs_2025_64.UniversalSequences
public import Papers.lipics_itcs_2025_64.TightAndMatrixMult
public import Papers.lipics_itcs_2025_64.SpechtDecomp
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Representation Theory and Universality of Specht Tensors (Section 4)

Formalization of the representation-theoretic decompositions and Specht tensor universality
theorems in Section 4 of Kaski and Michałek (ITCS 2025):

- **Equation (9)**: decomposition of the `S_p`-module `ℂ^{d^p}` and `(ℂ^{d^p})^{⊗ 3}` into Young
  permutation modules `M^μ`.
- **Equation (10)**: Young's rule `M^μ ≅ ⨁_α K_{α, μ} S^α` over `ℂ`.
- **Equation (11)**: decomposition of `(ℂ^{d^p})^{⊗ 3}` into triples of complex Specht modules
  `S^α ⊗ S^β ⊗ S^γ` with `α, β, γ ∈ I(p, d)`.
- **Definition 36**, **Remark 37**, and **Equation (12)**: invariant Specht tensors, Kronecker
  coefficients `K(α, β, γ) = dim (S^α ⊗ S^β ⊗ S^γ)^{S_p}`, and the exact dimension identity.
- **Corollary 38** and **Remark 39**: equivalence of `σ(d)` with the worst-case rank exponent of
  invariant Specht tensors of margins in `I(p, d)`, and the `2 ω / 3` upper bound.
-/

public section

open Cslib Filter Topology CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace Papers.lipics_itcs_2025_64

/-! ### Part 4: Equations (9), (10), (11), Definition 36, Remark 37, and Equation (12) -/

section RepresentationDecompositions

/-- The `S_p`-representation on `ℂ^{d^p}` (`(Fin p → Fin d) → ℂ`) where `σ ∈ S_p` acts by
`(σ • f)(I) = f(I ∘ σ)`. -/
@[expose] noncomputable def permTupleFDRep (d p : ℕ) : FDRep ℂ (Equiv.Perm (Fin p)) :=
  FDRep.of
    ({ toFun := fun σ =>
         { toFun := fun (f : (Fin p → Fin d) → ℂ) I => f (I ∘ σ)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
       map_one' := by
         ext f I; rfl
       map_mul' := fun σ τ => by
         ext f I; rfl } : Representation ℂ (Equiv.Perm (Fin p)) ((Fin p → Fin d) → ℂ))

@[simp]
theorem permTupleFDRep_ρ_apply (d p : ℕ) (σ : Equiv.Perm (Fin p))
    (f : (Fin p → Fin d) → ℂ) (I : Fin p → Fin d) :
    (permTupleFDRep d p).ρ σ f I = f (I ∘ σ) :=
  rfl

/-- Canonical linear equivalence identifying the carrier of `permTupleFDRep d p` with
`(Fin p → Fin d) → ℂ`. -/
noncomputable def permTupleToFun (d p : ℕ) :
    (permTupleFDRep d p : Type) ≃ₗ[ℂ] ((Fin p → Fin d) → ℂ) :=
  LinearEquiv.refl ℂ ((Fin p → Fin d) → ℂ)

@[simp]
theorem permTupleToFun_ρ (d p : ℕ) (σ : Equiv.Perm (Fin p))
    (u : (permTupleFDRep d p : Type)) (I : Fin p → Fin d) :
    permTupleToFun d p ((permTupleFDRep d p).ρ σ u) I = permTupleToFun d p u (I ∘ σ) := by
  rfl

/-- Standard coordinate basis of `permTupleFDRep d p`. -/
noncomputable def permTupleBasis (d p : ℕ) :
    Module.Basis (Fin p → Fin d) ℂ (permTupleFDRep d p) :=
  (Pi.basisFun ℂ (Fin p → Fin d)).map (permTupleToFun d p).symm

/-- Character of `permTupleFDRep d p` at `σ` is the number of `σ`-fixed tuples `I : Fin p → Fin d`.
-/
theorem character_permTupleFDRep (d p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (permTupleFDRep d p).character σ =
      (Nat.card {I : Fin p → Fin d // I ∘ σ = I} : ℂ) := by
  rw [← FDRep.character_ρ, Representation.character]
  let b := permTupleBasis d p
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ I : Fin p → Fin d,
      LinearMap.toMatrix b b ((permTupleFDRep d p).ρ σ) I I =
      if I ∘ σ = I then (1 : ℂ) else 0 := fun I => by
    rw [LinearMap.toMatrix_apply]
    simp only [b, permTupleBasis, Module.Basis.map_repr, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr, permTupleToFun_ρ,
      LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    by_cases h : I ∘ σ = I
    · rw [ite_eq_left h, h, Pi.single_eq_same]
    · rw [ite_eq_right h, Pi.single_eq_of_ne h]
  simp_rw [Matrix.diag_apply, hdiag, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Equation (9) (single leg, character form):**
`χ_{ℂ^{d^p}}(σ) = ∑_{μ ∈ I(p, d)} (d! / D(μ)) * χ_{M^μ}(σ)`. -/
theorem character_permTupleFDRep_eq_sum_permModule (d p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (permTupleFDRep d p).character σ =
      ∑ μ ∈ partLe p d,
        ((d.factorial / dFactor d μ : ℕ) : ℂ) *
          (TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ := by
  rw [character_permTupleFDRep]
  -- Partition fixed tuples `I` by `μ = tuplePartition I ∈ partLe p d` and `c = tupleProfile I`
  have hcard : Nat.card {I : Fin p → Fin d // I ∘ σ = I} =
      ∑ μ ∈ partLe p d,
        (d.factorial / dFactor d μ) *
          Nat.card {q : Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ // σ • q = q} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := tuplePartition) (t := partLe p d) (fun I _ =>
      tuplePartition_mem_partLe I)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hsplit_c : ((Finset.univ.filter fun I : Fin p → Fin d => I ∘ σ = I).filter
        fun I => tuplePartition I = μ).card =
        ∑ c ∈ profileSet d μ,
          Nat.card {I : Fin p → Fin d // tupleProfile I = c ∧ I ∘ σ = I} := by
      rw [Finset.card_eq_sum_card_fiberwise (f := tupleProfile) (t :=
        profileSet d μ) (fun I hI => by
        have hpart := (Finset.mem_filter.mp hI).2
        rw [← hpart]
        exact tupleProfile_mem_profileSet I)]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hσ, _⟩, hIc⟩; exact ⟨hIc, hσ⟩
      · rintro ⟨hIc, hσ⟩
        refine ⟨⟨hσ, ?_⟩, hIc⟩
        apply Nat.Partition.ext
        rw [tuplePartition_parts, hIc]
        exact mem_profileSet_iff.mp hc
    rw [hsplit_c]
    have hconst : ∀ c ∈ profileSet d μ,
        Nat.card {I : Fin p → Fin d // tupleProfile I = c ∧ I ∘ σ = I} =
        Nat.card {q : Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ // σ • q = q} :=
      fun c hc => card_fixed_fiber_eq_fixed_tabloids hμ hc σ
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_profileSet_eq_div hμ]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Nat.cast_mul, TauCeti.char_permutationModuleFDRep]

/-- **Equation (9) (single leg, `FDRep` isomorphism):**
`ℂ^{d^p} ≅ ⨁_{μ ∈ I(p, d)} (d! / D(μ)) • M^μ` as `S_p`-representations over `ℂ`. -/
theorem eq9_single_leg_iso (d p : ℕ) :
    Nonempty (permTupleFDRep d p ≅
      multFDRep (fun μ : partLe p d => TauCeti.permutationModuleFDRep (R := ℂ) μ.1)
        (fun μ => d.factorial / dFactor d μ.1)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ => ?_)
  rw [character_permTupleFDRep_eq_sum_permModule, character_multFDRep,
    Finset.sum_coe_sort (partLe p d) (fun μ =>
      ((d.factorial / dFactor d μ : ℕ) : ℂ) *
        (TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ)]

private theorem sum_triple_partLe {R : Type*} [AddCommMonoid R] (p d : ℕ)
    (f : p.Partition → p.Partition → p.Partition → R) :
    (∑ t : partLe p d × partLe p d × partLe p d, f t.1.1 t.2.1.1 t.2.2.1) =
      ∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d, f α β γ := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort (partLe p d)
    (fun α => ∑ β : partLe p d, ∑ γ : partLe p d, f α β.1 γ.1)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_coe_sort (partLe p d) (fun β => ∑ γ : partLe p d, f α β γ.1)]
  refine Finset.sum_congr rfl fun β _ => ?_
  exact Finset.sum_coe_sort (partLe p d) (fun γ => f α β γ)

/-- **Equation (9) (triple tensor product):**
`ℂ^{d^p} ⊗ ℂ^{d^p} ⊗ ℂ^{d^p} ≅ ⨁_{μ, ν, λ ∈ I(p, d)} (d!/D(μ))(d!/D(ν))(d!/D(λ)) M^μ ⊗ M^ν ⊗ M^λ`.
-/
theorem eq9_triple_iso (d p : ℕ) :
    Nonempty ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p) ≅
      multFDRep
        (fun t : partLe p d × partLe p d × partLe p d =>
          TauCeti.permutationModuleFDRep (R := ℂ) t.1.1 ⊗
            TauCeti.permutationModuleFDRep (R := ℂ) t.2.1.1 ⊗
            TauCeti.permutationModuleFDRep (R := ℂ) t.2.2.1)
        (fun t =>
          (d.factorial / dFactor d t.1.1) *
            (d.factorial / dFactor d t.2.1.1) *
            (d.factorial / dFactor d t.2.2.1))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ => ?_)
  rw [FDRep.char_tensor, FDRep.char_tensor, Pi.mul_apply, Pi.mul_apply,
    character_permTupleFDRep_eq_sum_permModule, character_multFDRep]
  simp only [FDRep.char_tensor, Pi.mul_apply, Nat.cast_mul]
  rw [sum_triple_partLe p d (fun μ ν lam =>
    ((d.factorial / dFactor d μ : ℕ) : ℂ) * ((d.factorial / dFactor d ν : ℕ) : ℂ) *
      ((d.factorial / dFactor d lam : ℕ) : ℂ) *
      ((TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ *
        ((TauCeti.permutationModuleFDRep (R := ℂ) ν).character σ *
          (TauCeti.permutationModuleFDRep (R := ℂ) lam).character σ)))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  ring

/-- Character of `M^μ` over `ℂ` equals the Young's rule expansion `∑_α K_{α, μ} χ^α`. -/
theorem character_permutationModuleFDRep_eq_sum_specht {p : ℕ} (μ : p.Partition)
    (σ : Equiv.Perm (Fin p)) :
    (TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ =
      ∑ α : p.Partition,
        (TauCeti.kostkaNumber α μ : ℂ) * (TauCeti.spechtModuleℂ α).character σ := by
  have hQ := TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar μ σ
  rw [TauCeti.char_permutationModule] at hQ
  have hC := congrArg (algebraMap ℚ ℂ) hQ
  simp only [map_natCast, map_sum, map_mul, eq_ratCast, Rat.cast_intCast] at hC
  rw [TauCeti.char_permutationModuleFDRep, hC]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [TauCeti.character_spechtModuleℂ_intCast]

/-- **Equation (10) (Young's rule over `ℂ`):**
`M^μ ≅ ⨁_{α ∈ I(p)} K_{α, μ} S^α` in `FDRep ℂ S_p`. -/
theorem eq10_young_rule_iso {p : ℕ} (μ : p.Partition) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) μ ≅
      multFDRep (fun α : p.Partition => TauCeti.spechtModuleℂ α)
        (fun α => TauCeti.kostkaNumber α μ)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ => ?_)
  rw [character_permutationModuleFDRep_eq_sum_specht, character_multFDRep]

/-- The multiplicity of `S^α` in the single leg `ℂ^{d^p}`:
`legMult d p α = ∑_{μ ∈ I(p, d)} (d! / D(μ)) * K_{α, μ}`. -/
noncomputable def legMult (d p : ℕ) (α : p.Partition) : ℕ :=
  ∑ μ ∈ partLe p d, (d.factorial / dFactor d μ) * TauCeti.kostkaNumber α μ

/-- Every `α ∈ I(p, d)` appears with positive multiplicity `legMult d p α ≥ 1` in `ℂ^{d^p}`. -/
theorem legMult_pos {d p : ℕ} {α : p.Partition} (hα : α ∈ partLe p d) :
    0 < legMult d p α := by
  unfold legMult
  have hterm : 0 < (d.factorial / dFactor d α) * TauCeti.kostkaNumber α α := by
    rw [TauCeti.kostkaNumber_self, mul_one, ← card_profileSet_eq_div hα]
    exact Finset.card_pos.mpr ⟨canonicalProfile d α, canonicalProfile_mem_profileSet hα⟩
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun μ => (d.factorial / dFactor d μ) * TauCeti.kostkaNumber α μ)
      (fun _ _ => Nat.zero_le _) hα)

/-- Character of the single leg `ℂ^{d^p}` decomposed into complex Specht characters with margins
in `I(p, d)`. -/
theorem character_permTupleFDRep_eq_sum_specht (d p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (permTupleFDRep d p).character σ =
      ∑ α ∈ partLe p d, (legMult d p α : ℂ) * (TauCeti.spechtModuleℂ α).character σ := by
  rw [character_permTupleFDRep_eq_sum_permModule]
  simp_rw [character_permutationModuleFDRep_eq_sum_specht, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ α : p.Partition, α ∉ partLe p d →
      ∑ μ ∈ partLe p d, ((d.factorial / dFactor d μ : ℕ) : ℂ) *
        ((TauCeti.kostkaNumber α μ : ℂ) * (TauCeti.spechtModuleℂ α).character σ) = 0 := by
    intro α hα
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [lemma35_kostkaNumber_eq_zero_of_not_mem_partLe hμ hα]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (partLe p d)) (fun α _ hα => hzero α hα)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [legMult, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- Single-leg Specht decomposition: `ℂ^{d^p} ≅ ⨁_{α ∈ I(p, d)} (legMult d p α) • S^α`. -/
theorem eq11_single_leg_specht_iso (d p : ℕ) :
    Nonempty (permTupleFDRep d p ≅
      multFDRep (fun α : partLe p d => TauCeti.spechtModuleℂ α.1)
        (fun α => legMult d p α.1)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ => ?_)
  rw [character_permTupleFDRep_eq_sum_specht, character_multFDRep,
    Finset.sum_coe_sort (partLe p d) (fun α =>
      (legMult d p α : ℂ) * (TauCeti.spechtModuleℂ α).character σ)]

/-- **Equation (11) (Full Specht decomposition of `ℂ^{d^p} ⊗ ℂ^{d^p} ⊗ ℂ^{d^p}`):**
`ℂ^{d^p} ⊗ ℂ^{d^p} ⊗ ℂ^{d^p}` decomposes into triples `S^α ⊗ S^β ⊗ S^γ` with `α, β, γ ∈ I(p, d)`
and multiplicities `∑_{μ, ν, λ ∈ I(p, d)} (d!/D(μ))(d!/D(ν))(d!/D(λ)) K_{α, μ} K_{β, ν} K_{γ, λ}`.
-/
theorem eq11_specht_decomp_iso (d p : ℕ) :
    Nonempty ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p) ≅
      multFDRep
        (fun t : partLe p d × partLe p d × partLe p d =>
          TauCeti.spechtModuleℂ t.1.1 ⊗
            TauCeti.spechtModuleℂ t.2.1.1 ⊗
            TauCeti.spechtModuleℂ t.2.2.1)
        (fun t => legMult d p t.1.1 * legMult d p t.2.1.1 * legMult d p t.2.2.1)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ => ?_)
  rw [FDRep.char_tensor, FDRep.char_tensor, Pi.mul_apply, Pi.mul_apply,
    character_permTupleFDRep_eq_sum_specht, character_multFDRep]
  simp only [FDRep.char_tensor, Pi.mul_apply, Nat.cast_mul]
  rw [sum_triple_partLe p d (fun α β γ =>
    (legMult d p α : ℂ) * (legMult d p β : ℂ) * (legMult d p γ : ℂ) *
      ((TauCeti.spechtModuleℂ α).character σ *
        ((TauCeti.spechtModuleℂ β).character σ *
          (TauCeti.spechtModuleℂ γ).character σ)))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- **Definition 36 (Space of invariant Specht tensors):**
`(S^α ⊗ S^β ⊗ S^γ)^{S_p}` for partitions `α, β, γ` of `p`. -/
noncomputable abbrev InvariantSpechtSpace {p : ℕ} (α β γ : p.Partition) :
    Submodule ℂ
      ((TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗ TauCeti.spechtModuleℂ γ :
        FDRep ℂ (Equiv.Perm (Fin p))) : Type) :=
  Representation.invariants
    (TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗ TauCeti.spechtModuleℂ γ).ρ

/-- The **Kronecker coefficient** `K(α, β, γ) = dim Hom_{S_p}(𝟙, S^α ⊗ S^β ⊗ S^γ)`. -/
@[expose] noncomputable def kroneckerCoeff {p : ℕ} (α β γ : p.Partition) : ℕ :=
  Module.finrank ℂ
    (𝟙_ (FDRep ℂ (Equiv.Perm (Fin p))) ⟶
      (TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗ TauCeti.spechtModuleℂ γ))

theorem kroneckerCoeff_eq {p : ℕ} (α β γ : p.Partition) :
    kroneckerCoeff α β γ =
      Module.finrank ℂ
        (𝟙_ (FDRep ℂ (Equiv.Perm (Fin p))) ⟶
          (TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗ TauCeti.spechtModuleℂ γ)) :=
  rfl

/-- **Remark 37:** The dimension of the space of invariant Specht tensors
`(S^α ⊗ S^β ⊗ S^γ)^{S_p}` equals the Kronecker coefficient `K(α, β, γ)`. -/
theorem remark37_finrank_invariantSpechtSpace {p : ℕ} (α β γ : p.Partition) :
    Module.finrank ℂ (InvariantSpechtSpace α β γ) = kroneckerCoeff α β γ :=
  (finrank_hom_unit_eq_finrank_invariants _).symm

/-- Canonical `S_p`-equivariant linear equivalence between
`ℂ^{d^p} ⊗ (ℂ^{d^p} ⊗ ℂ^{d^p})` and `Tensor ℂ (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d)`. -/
noncomputable def triplePermTupleEquivTensor (d p : ℕ) :
    ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
      FDRep ℂ (Equiv.Perm (Fin p))) : Type) ≃ₗ[ℂ]
      Tensor ℂ (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d) :=
  let b := permTupleBasis d p
  let b3 : Module.Basis ((Fin p → Fin d) × (Fin p → Fin d) × (Fin p → Fin d)) ℂ
      ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
        FDRep ℂ (Equiv.Perm (Fin p))) : Type) :=
    b.tensorProduct (b.tensorProduct b)
  let bT : Module.Basis ((Fin p → Fin d) × (Fin p → Fin d) × (Fin p → Fin d)) ℂ
      (Tensor ℂ (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d)) :=
    (Pi.basisFun ℂ ((Fin p → Fin d) × (Fin p → Fin d) × (Fin p → Fin d))).map
      { toFun := fun f I J K => f (I, J, K)
        invFun := fun T p => T p.1 p.2.1 p.2.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  b3.equiv bT (Equiv.refl _)

theorem triplePermTupleEquivTensor_tmul (d p : ℕ) (u v w : (permTupleFDRep d p : Type))
    (I J K : Fin p → Fin d) :
    triplePermTupleEquivTensor d p (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) I J K =
      permTupleToFun d p u I * permTupleToFun d p v J * permTupleToFun d p w K := by
  let b := permTupleBasis d p
  have hrepr : ∀ (x : (permTupleFDRep d p : Type)),
      x = ∑ L : Fin p → Fin d, permTupleToFun d p x L • b L := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp [b, permTupleBasis]
  conv_lhs => rw [hrepr u, hrepr v, hrepr w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hbasis : ∀ I' J' K' : Fin p → Fin d,
      triplePermTupleEquivTensor d p (b I' ⊗ₜ[ℂ] (b J' ⊗ₜ[ℂ] b K')) I J K =
      if (I, J, K) = (I', J', K') then 1 else 0 := fun I' J' K' => by
    have h1 : (b I' ⊗ₜ[ℂ] (b J' ⊗ₜ[ℂ] b K')) =
        (b.tensorProduct (b.tensorProduct b)) (I', J', K') := by
      simp [Module.Basis.tensorProduct_apply]
    rw [h1]
    simp only [triplePermTupleEquivTensor, b, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.map_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.basisFun_apply]
    by_cases h : (I, J, K) = (I', J', K')
    · rw [ite_eq_left h, h, Pi.single_eq_same]
    · rw [ite_eq_right h, Pi.single_eq_of_ne h]
  simp_rw [hbasis]
  rw [Fintype.sum_eq_single K (fun K' hK' => by
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun J' _ => ?_
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun I' _ => ?_
    have : (I, J, K) ≠ (I', J', K') := fun h => hK' (congrArg (fun x => x.2.2) h).symm
    simp [this])]
  rw [Fintype.sum_eq_single J (fun J' hJ' => by
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun I' _ => ?_
    have : (I, J, K) ≠ (I', J', K) := fun h => hJ' (congrArg (fun x => x.2.1) h).symm
    simp [this])]
  rw [Fintype.sum_eq_single I (fun I' hI' => by
    have : (I, J, K) ≠ (I', J, K) := fun h => hI' (congrArg Prod.fst h).symm
    simp [this])]
  simp [mul_comm, mul_left_comm]

theorem triplePermTupleEquivTensor_comm (d p : ℕ) (σ : Equiv.Perm (Fin p))
    (t : ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
      FDRep ℂ (Equiv.Perm (Fin p))) : Type)) :
    triplePermTupleEquivTensor d p
      ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ σ t) =
      permAction σ (triplePermTupleEquivTensor d p t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u vw =>
    induction vw using TensorProduct.inductionOn with
    | tmul v w =>
      funext I J K
      rw [FDRep.tensor_ρ, FDRep.tensor_ρ, TensorProduct.map_tmul, TensorProduct.map_tmul,
        triplePermTupleEquivTensor_tmul]
      simp only [permAction_apply, triplePermTupleEquivTensor_tmul, permTupleToFun_ρ]
    | add x y ihx ihy =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, ihx, ihy, permAction_add]
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, ihx, ihy, permAction_add]

/-- `triplePermTupleEquivTensor` restricts to an isomorphism between the `S_p`-invariants of
`(ℂ^{d^p})^{⊗ 3}` and `L_{d, p}` (`fullCompSpan ℂ d p`). -/
theorem triplePermTupleEquivTensor_mem_invariants_iff (d p : ℕ)
    (t : ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
      FDRep ℂ (Equiv.Perm (Fin p))) : Type)) :
    t ∈ Representation.invariants
        (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ ↔
      triplePermTupleEquivTensor d p t ∈ fullCompSpan ℂ d p := by
  rw [← corollary13_permInvariant_eq_fullCompSpan ℂ d p, mem_permInvariantSubmodule_iff]
  constructor
  · intro ht σ
    rw [← triplePermTupleEquivTensor_comm, ht σ]
  · intro ht σ
    apply (triplePermTupleEquivTensor d p).injective
    rw [triplePermTupleEquivTensor_comm, ht σ]

/-- Dimension of `S_p`-invariants in `(ℂ^{d^p})^{⊗ 3}` is `(d^3 - 1 + p).choose (d^3 - 1)`. -/
theorem finrank_invariants_triplePermTuple {d : ℕ} (hd : 1 ≤ d) (p : ℕ) :
    Module.finrank ℂ
      (Representation.invariants
        (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ) =
      (d ^ 3 - 1 + p).choose (d ^ 3 - 1) := by
  let e : Representation.invariants
        (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ ≃ₗ[ℂ]
      fullCompSpan ℂ d p :=
    { toFun := fun t => ⟨triplePermTupleEquivTensor d p t.1,
        (triplePermTupleEquivTensor_mem_invariants_iff d p t.1).mp t.2⟩
      invFun := fun T => ⟨(triplePermTupleEquivTensor d p).symm T.1,
        (triplePermTupleEquivTensor_mem_invariants_iff d p _).mpr (by simp)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ => Subtype.ext (LinearEquiv.apply_symm_apply _ _) }
  rw [e.finrank_eq, finrank_fullCompSpan]
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
  have heq : d ^ 3 + p - 1 = d ^ 3 - 1 + p := by omega
  rw [heq, ← Nat.choose_symm_add]

/-- **Equation (12) (Exact dimension identity):**
For every `d ≥ 1` and `p : ℕ`,
`(d^3 - 1 + p).choose (d^3 - 1) = ∑_{μ, ν, λ ∈ I(p, d)} (d!/D(μ))(d!/D(ν))(d!/D(λ))
  ∑_{α, β, γ ∈ I(p, d)} K_{α, μ} K_{β, ν} K_{γ, λ} K(α, β, γ)`. -/
theorem eq12_dimension_identity {d : ℕ} (hd : 1 ≤ d) (p : ℕ) :
    (d ^ 3 - 1 + p).choose (d ^ 3 - 1) =
      ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
        (d.factorial / dFactor d μ) * (d.factorial / dFactor d ν) * (d.factorial / dFactor d lam) *
          ∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d,
            TauCeti.kostkaNumber α μ * TauCeti.kostkaNumber β ν * TauCeti.kostkaNumber γ lam *
              kroneckerCoeff α β γ := by
  have hchar : (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).character =
      ∑ t : partLe p d × partLe p d × partLe p d,
        (legMult d p t.1.1 * legMult d p t.2.1.1 * legMult d p t.2.2.1) •
          (TauCeti.spechtModuleℂ t.1.1 ⊗ TauCeti.spechtModuleℂ t.2.1.1 ⊗
            TauCeti.spechtModuleℂ t.2.2.1).character := by
    obtain ⟨iso⟩ := eq11_specht_decomp_iso d p
    rw [FDRep.char_iso iso]
    funext σ
    rw [character_multFDRep, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [nsmul_eq_mul]
  have hfin := FDRep.finrank_hom_eq_sum_of_character_eq (𝟙_ (FDRep ℂ (Equiv.Perm (Fin p)))) hchar
  rw [finrank_hom_unit_eq_finrank_invariants, finrank_invariants_triplePermTuple hd p] at hfin
  rw [hfin]
  simp only [← kroneckerCoeff_eq]
  rw [sum_triple_partLe p d (fun α β γ =>
    legMult d p α * legMult d p β * legMult d p γ * kroneckerCoeff α β γ)]
  -- Expand `legMult` in the triple sum and reorder summations
  have hexp :
      ∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d,
        legMult d p α * legMult d p β * legMult d p γ * kroneckerCoeff α β γ =
      ∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d,
        ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
          (d.factorial / dFactor d μ) * (d.factorial / dFactor d ν) *
            (d.factorial / dFactor d lam) *
            (TauCeti.kostkaNumber α μ * TauCeti.kostkaNumber β ν * TauCeti.kostkaNumber γ lam *
              kroneckerCoeff α β γ) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    simp only [legMult]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hexp]
  -- Commute the three `(α, β, γ)` sums past the three `(μ, ν, λ)` sums
  have hswap1 : ∀ (f : p.Partition → p.Partition → p.Partition →
      p.Partition → p.Partition → p.Partition → ℕ),
      (∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d,
        ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d, f α β γ μ ν lam) =
      ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
        ∑ α ∈ partLe p d, ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d, f α β γ μ ν lam := by
    intro f
    have h1 : ∀ α β,
        (∑ γ ∈ partLe p d, ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
          f α β γ μ ν lam) =
        ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
          ∑ γ ∈ partLe p d, f α β γ μ ν lam := fun α β => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    simp_rw [h1]
    have h2 : ∀ α,
        (∑ β ∈ partLe p d, ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
          ∑ γ ∈ partLe p d, f α β γ μ ν lam) =
        ∑ μ ∈ partLe p d, ∑ ν ∈ partLe p d, ∑ lam ∈ partLe p d,
          ∑ β ∈ partLe p d, ∑ γ ∈ partLe p d, f α β γ μ ν lam := fun α => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun lam _ => ?_
  simp only [Finset.mul_sum]

end RepresentationDecompositions

/-! ### Part 5: Corollary 38 and Remark 39 (Universality of invariant Specht tensors) -/

section SpechtUniversality

/-- Tensor rank of a 3-tensor `t ∈ U ⊗[ℂ] (V ⊗[ℂ] W)`: the minimum number `r` of pure tensors
`u_i ⊗ₜ (v_i ⊗ₜ w_i)` summing to `t`. -/
noncomputable def moduleTensorRank {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : U ⊗[ℂ] (V ⊗[ℂ] W)) : ℕ :=
  sInf {r : ℕ | ∃ (u : Fin r → U) (v : Fin r → V) (w : Fin r → W),
    t = ∑ i : Fin r, u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i)}

/-- Every element of `U ⊗[ℂ] (V ⊗[ℂ] W)` has a finite pure-tensor decomposition. -/
theorem exists_moduleTensorRank_decomp {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : U ⊗[ℂ] (V ⊗[ℂ] W)) :
    ∃ (r : ℕ) (u : Fin r → U) (v : Fin r → V) (w : Fin r → W),
      t = ∑ i : Fin r, u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i) := by
  induction t using TensorProduct.inductionOn with
  | tmul u vw =>
    induction vw using TensorProduct.inductionOn with
    | tmul v w => exact ⟨1, fun _ => u, fun _ => v, fun _ => w, by simp⟩
    | add x y ihx ihy =>
      obtain ⟨r₁, u₁, v₁, w₁, hx⟩ := ihx
      obtain ⟨r₂, u₂, v₂, w₂, hy⟩ := ihy
      refine ⟨r₁ + r₂, Fin.append u₁ u₂, Fin.append v₁ v₂, Fin.append w₁ w₂, ?_⟩
      rw [TensorProduct.tmul_add, hx, hy, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.append_right]
  | add x y ihx ihy =>
    obtain ⟨r₁, u₁, v₁, w₁, hx⟩ := ihx
    obtain ⟨r₂, u₂, v₂, w₂, hy⟩ := ihy
    refine ⟨r₁ + r₂, Fin.append u₁ u₂, Fin.append v₁ v₂, Fin.append w₁ w₂, ?_⟩
    rw [hx, hy, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

theorem moduleTensorRank_spec {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : U ⊗[ℂ] (V ⊗[ℂ] W)) :
    ∃ (u : Fin (moduleTensorRank t) → U) (v : Fin (moduleTensorRank t) → V)
      (w : Fin (moduleTensorRank t) → W),
      t = ∑ i : Fin (moduleTensorRank t), u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i) := by
  obtain ⟨r, hr⟩ := exists_moduleTensorRank_decomp t
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ (u : Fin r → U) (v : Fin r → V) (w : Fin r → W),
      t = ∑ i : Fin r, u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i)})
    ⟨r, hr⟩

theorem moduleTensorRank_le_of_decomp {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {t : U ⊗[ℂ] (V ⊗[ℂ] W)} {r : ℕ} (u : Fin r → U) (v : Fin r → V) (w : Fin r → W)
    (ht : t = ∑ i : Fin r, u i ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] w i)) :
    moduleTensorRank t ≤ r :=
  Nat.sInf_le ⟨u, v, w, ht⟩

theorem moduleTensorRank_zero {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    moduleTensorRank (0 : U ⊗[ℂ] (V ⊗[ℂ] W)) = 0 :=
  Nat.eq_zero_of_le_zero (moduleTensorRank_le_of_decomp (r := 0) Fin.elim0 Fin.elim0 Fin.elim0
    (by simp))

theorem moduleTensorRank_add_le {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (x y : U ⊗[ℂ] (V ⊗[ℂ] W)) :
    moduleTensorRank (x + y) ≤ moduleTensorRank x + moduleTensorRank y := by
  obtain ⟨u₁, v₁, w₁, hx⟩ := moduleTensorRank_spec x
  obtain ⟨u₂, v₂, w₂, hy⟩ := moduleTensorRank_spec y
  refine moduleTensorRank_le_of_decomp (Fin.append u₁ u₂) (Fin.append v₁ v₂)
    (Fin.append w₁ w₂) ?_
  rw [Fin.sum_univ_add]
  conv_lhs => rw [hx, hy]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · exact Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

theorem moduleTensorRank_sum_le {ι U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : Finset ι) (f : ι → U ⊗[ℂ] (V ⊗[ℂ] W)) :
    moduleTensorRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, moduleTensorRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moduleTensorRank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (moduleTensorRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Factor-wise linear maps never increase `moduleTensorRank`. -/
theorem moduleTensorRank_map_le {U V W U' V' W' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W']
    (f : U →ₗ[ℂ] U') (g : V →ₗ[ℂ] V') (h : W →ₗ[ℂ] W') (t : U ⊗[ℂ] (V ⊗[ℂ] W)) :
    moduleTensorRank (TensorProduct.map f (TensorProduct.map g h) t) ≤ moduleTensorRank t := by
  obtain ⟨u, v, w, ht⟩ := moduleTensorRank_spec t
  refine moduleTensorRank_le_of_decomp (f ∘ u) (g ∘ v) (h ∘ w) ?_
  conv_lhs => rw [ht]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => rfl

/-- Under `triplePermTupleEquivTensor`, `moduleTensorRank` coincides with `tensorRank`. -/
theorem moduleTensorRank_eq_tensorRank (d p : ℕ)
    (t : ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
      FDRep ℂ (Equiv.Perm (Fin p))) : Type)) :
    moduleTensorRank t = tensorRank (triplePermTupleEquivTensor d p t) := by
  apply le_antisymm
  · obtain ⟨A, B, C, hABC⟩ := rank_tensorRank (triplePermTupleEquivTensor d p t)
    refine moduleTensorRank_le_of_decomp
      (fun i => (permTupleToFun d p).symm (fun I => A i I))
      (fun i => (permTupleToFun d p).symm (fun J => B i J))
      (fun i => (permTupleToFun d p).symm (fun K => C K i)) ?_
    apply (triplePermTupleEquivTensor d p).injective
    funext I J K
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    have hcomp := congrFun (congrFun (congrFun hABC I) J) K
    rw [Tensor.restrict_unit] at hcomp
    rw [← hcomp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [triplePermTupleEquivTensor_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · obtain ⟨u, v, w, ht⟩ := moduleTensorRank_spec t
    refine tensorRank_le_of_rank
      ⟨Matrix.of fun i I => permTupleToFun d p (u i) I,
       Matrix.of fun i J => permTupleToFun d p (v i) J,
       Matrix.of fun K i => permTupleToFun d p (w i) K, ?_⟩
    funext I J K
    rw [Tensor.restrict_unit]
    conv_rhs => rw [ht]
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [triplePermTupleEquivTensor_tmul, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]

/-- Tensor rank of an invariant Specht tensor `T ∈ (S^α ⊗ S^β ⊗ S^γ)^{S_p}`. -/
noncomputable def spechtTensorRank {p : ℕ} {α β γ : p.Partition}
    (T : InvariantSpechtSpace α β γ) : ℕ :=
  moduleTensorRank T.1

/-- Every invariant Specht tensor with margins `α, β, γ ∈ I(p, d)` embeds into `L_{d, p}` with
identical tensor rank. -/
theorem exists_fullCompSpan_rank_eq_spechtTensorRank {d p : ℕ} {α β γ : p.Partition}
    (hα : α ∈ partLe p d) (hβ : β ∈ partLe p d) (hγ : γ ∈ partLe p d)
    (T : InvariantSpechtSpace α β γ) :
    ∃ W ∈ fullCompSpan ℂ d p, tensorRank W = spechtTensorRank T := by
  classical
  obtain ⟨iso⟩ := eq11_single_leg_specht_iso d p
  let F : (Σ ξ : partLe p d, Fin (legMult d p ξ.1)) → FDRep ℂ (Equiv.Perm (Fin p)) :=
    fun x => TauCeti.spechtModuleℂ x.1.1
  let e : (permTupleFDRep d p : Type) ≃ₗ[ℂ] (piFDRep F : Type) := FDRep.isoToLinearEquiv iso
  have he_symm_comm : ∀ (σ : Equiv.Perm (Fin p)) (y : piFDRep F),
      (permTupleFDRep d p).ρ σ (e.symm y) = e.symm ((piFDRep F).ρ σ y) :=
    fun σ y => (congrFun (congrArg DFunLike.coe (FDRep.hom_hom_hom_comm iso.inv σ)) y).symm
  let iα : Σ ξ : partLe p d, Fin (legMult d p ξ.1) := ⟨⟨α, hα⟩, ⟨0, legMult_pos hα⟩⟩
  let iβ : Σ ξ : partLe p d, Fin (legMult d p ξ.1) := ⟨⟨β, hβ⟩, ⟨0, legMult_pos hβ⟩⟩
  let iγ : Σ ξ : partLe p d, Fin (legMult d p ξ.1) := ⟨⟨γ, hγ⟩, ⟨0, legMult_pos hγ⟩⟩
  let ι₁ : (TauCeti.spechtModuleℂ α : Type) →ₗ[ℂ] (permTupleFDRep d p : Type) :=
    e.symm.toLinearMap ∘ₗ piFDRepIncl F iα
  let ι₂ : (TauCeti.spechtModuleℂ β : Type) →ₗ[ℂ] (permTupleFDRep d p : Type) :=
    e.symm.toLinearMap ∘ₗ piFDRepIncl F iβ
  let ι₃ : (TauCeti.spechtModuleℂ γ : Type) →ₗ[ℂ] (permTupleFDRep d p : Type) :=
    e.symm.toLinearMap ∘ₗ piFDRepIncl F iγ
  let π₁ : (permTupleFDRep d p : Type) →ₗ[ℂ] (TauCeti.spechtModuleℂ α : Type) :=
    piFDRepProj F iα ∘ₗ e.toLinearMap
  let π₂ : (permTupleFDRep d p : Type) →ₗ[ℂ] (TauCeti.spechtModuleℂ β : Type) :=
    piFDRepProj F iβ ∘ₗ e.toLinearMap
  let π₃ : (permTupleFDRep d p : Type) →ₗ[ℂ] (TauCeti.spechtModuleℂ γ : Type) :=
    piFDRepProj F iγ ∘ₗ e.toLinearMap
  have hret₁ : π₁ ∘ₗ ι₁ = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, π₁, ι₁, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact piFDRepProj_comp_incl F iα v
  have hret₂ : π₂ ∘ₗ ι₂ = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, π₂, ι₂, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact piFDRepProj_comp_incl F iβ v
  have hret₃ : π₃ ∘ₗ ι₃ = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, π₃, ι₃, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact piFDRepProj_comp_incl F iγ v
  let emb := TensorProduct.map ι₁ (TensorProduct.map ι₂ ι₃)
  let ret := TensorProduct.map π₁ (TensorProduct.map π₂ π₃)
  have hret_emb : ret (emb T.1) = T.1 := by
    have hcomp : ret ∘ₗ emb = LinearMap.id := by
      simp only [ret, emb, ← TensorProduct.map_comp, hret₁, hret₂, hret₃, TensorProduct.map_id]
    exact congrFun (congrArg DFunLike.coe hcomp) T.1
  have hemb_inv : emb T.1 ∈
      Representation.invariants
        (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ := by
    intro σ
    have hι₁ : (permTupleFDRep d p).ρ σ ∘ₗ ι₁ = ι₁ ∘ₗ (TauCeti.spechtModuleℂ α).ρ σ :=
      LinearMap.ext fun v => by
        change (permTupleFDRep d p).ρ σ (e.symm (piFDRepIncl F iα v)) =
          e.symm (piFDRepIncl F iα ((F iα).ρ σ v))
        rw [he_symm_comm, piFDRepIncl_comm]
    have hι₂ : (permTupleFDRep d p).ρ σ ∘ₗ ι₂ = ι₂ ∘ₗ (TauCeti.spechtModuleℂ β).ρ σ :=
      LinearMap.ext fun v => by
        change (permTupleFDRep d p).ρ σ (e.symm (piFDRepIncl F iβ v)) =
          e.symm (piFDRepIncl F iβ ((F iβ).ρ σ v))
        rw [he_symm_comm, piFDRepIncl_comm]
    have hι₃ : (permTupleFDRep d p).ρ σ ∘ₗ ι₃ = ι₃ ∘ₗ (TauCeti.spechtModuleℂ γ).ρ σ :=
      LinearMap.ext fun v => by
        change (permTupleFDRep d p).ρ σ (e.symm (piFDRepIncl F iγ v)) =
          e.symm (piFDRepIncl F iγ ((F iγ).ρ σ v))
        rw [he_symm_comm, piFDRepIncl_comm]
    have hcomm : (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ σ ∘ₗ emb =
        emb ∘ₗ (TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗
          TauCeti.spechtModuleℂ γ).ρ σ := by
      simp only [FDRep.tensor_ρ, emb]
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hι₁, hι₂, hι₃,
        TensorProduct.map_comp, TensorProduct.map_comp]
    calc (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ σ (emb T.1)
        = emb ((TauCeti.spechtModuleℂ α ⊗ TauCeti.spechtModuleℂ β ⊗
            TauCeti.spechtModuleℂ γ).ρ σ T.1) := congrFun (congrArg DFunLike.coe hcomm) T.1
      _ = emb T.1 := congrArg emb (T.2 σ)
  refine ⟨triplePermTupleEquivTensor d p (emb T.1),
    (triplePermTupleEquivTensor_mem_invariants_iff d p _).mp hemb_inv, ?_⟩
  rw [← moduleTensorRank_eq_tensorRank, spechtTensorRank]
  apply le_antisymm
  · exact moduleTensorRank_map_le ι₁ ι₂ ι₃ T.1
  · calc moduleTensorRank T.1 = moduleTensorRank (ret (emb T.1)) := by rw [hret_emb]
      _ ≤ moduleTensorRank (emb T.1) := moduleTensorRank_map_le π₁ π₂ π₃ (emb T.1)

/-- Conversely, every tensor `W ∈ L_{d, p}` has rank at most
`(d^3 - 1 + p).choose (d^3 - 1)` times the maximum rank of invariant Specht tensors with margins
in `I(p, d)`. -/
theorem tensorRank_le_choose_mul_of_forall_spechtRank {d p B : ℕ} (hd : 1 ≤ d)
    (hB : ∀ α ∈ partLe p d, ∀ β ∈ partLe p d, ∀ γ ∈ partLe p d,
      ∀ T : InvariantSpechtSpace α β γ, spechtTensorRank T ≤ B)
    {W : Tensor ℂ (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d)}
    (hW : W ∈ fullCompSpan ℂ d p) :
    tensorRank W ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * B := by
  classical
  obtain ⟨iso⟩ := eq11_single_leg_specht_iso d p
  let Idx := Σ ξ : partLe p d, Fin (legMult d p ξ.1)
  let F : Idx → FDRep ℂ (Equiv.Perm (Fin p)) := fun x => TauCeti.spechtModuleℂ x.1.1
  let e : (permTupleFDRep d p : Type) ≃ₗ[ℂ] (piFDRep F : Type) := FDRep.isoToLinearEquiv iso
  have he_comm : ∀ (σ : Equiv.Perm (Fin p)) (x : permTupleFDRep d p),
      e ((permTupleFDRep d p).ρ σ x) = (piFDRep F).ρ σ (e x) := fun σ x =>
    congrFun (congrArg DFunLike.coe (FDRep.hom_hom_hom_comm iso.hom σ)) x
  let ι : ∀ x : Idx, (F x : Type) →ₗ[ℂ] (permTupleFDRep d p : Type) :=
    fun x => e.symm.toLinearMap ∘ₗ piFDRepIncl F x
  let π : ∀ x : Idx, (permTupleFDRep d p : Type) →ₗ[ℂ] (F x : Type) :=
    fun x => piFDRepProj F x ∘ₗ e.toLinearMap
  have hsum_id : ∑ x : Idx, ι x ∘ₗ π x = LinearMap.id := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, ι, π,
      LinearEquiv.coe_toLinearMap]
    rw [← map_sum, sum_piFDRepIncl_proj, e.symm_apply_apply]
  let t := (triplePermTupleEquivTensor d p).symm W
  have ht_inv : t ∈ Representation.invariants
      (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ :=
    (triplePermTupleEquivTensor_mem_invariants_iff d p t).mpr (by simpa [t] using hW)
  -- Expand `t = ∑_{(x, y, z)} (ι x ⊗ (ι y ⊗ ι z)) ((π x ⊗ (π y ⊗ π z)) t)`
  let proj : ∀ q : Idx × Idx × Idx,
      ((F q.1 ⊗ F q.2.1 ⊗ F q.2.2 : FDRep ℂ (Equiv.Perm (Fin p))) : Type) := fun q =>
    TensorProduct.map (π q.1) (TensorProduct.map (π q.2.1) (π q.2.2)) t
  have ht_expand : t = ∑ q : Idx × Idx × Idx,
      TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2)) (proj q) := by
    have hgen : ∀ (s : ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p :
        FDRep ℂ (Equiv.Perm (Fin p))) : Type)),
        s = ∑ q : Idx × Idx × Idx,
          TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2))
            (TensorProduct.map (π q.1) (TensorProduct.map (π q.2.1) (π q.2.2)) s) := by
      intro s
      induction s using TensorProduct.inductionOn with
      | tmul u vw =>
        induction vw using TensorProduct.inductionOn with
        | tmul v w =>
          have h1 : ∀ z : (permTupleFDRep d p : Type), ∑ x : Idx, ι x (π x z) = z := fun z => by
            have := congrFun (congrArg DFunLike.coe hsum_id) z
            simpa [LinearMap.sum_apply, LinearMap.comp_apply] using this
          conv_lhs => rw [← h1 u, ← h1 v, ← h1 w]
          simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Fintype.sum_prod_type,
            TensorProduct.map_tmul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        | add x y ihx ihy =>
          rw [TensorProduct.tmul_add]
          conv_lhs => rw [ihx, ihy]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [← map_add, ← map_add]
      | add x y ihx ihy =>
        conv_lhs => rw [ihx, ihy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by rw [← map_add, ← map_add]
    exact hgen t
  -- Each `proj q` is an invariant Specht tensor in `InvariantSpechtSpace q.1.1.1 q.2.1.1.1
  -- q.2.2.1.1`
  have hproj_inv : ∀ q : Idx × Idx × Idx,
      proj q ∈ InvariantSpechtSpace q.1.1.1 q.2.1.1.1 q.2.2.1.1 := fun q σ => by
    have hπ : ∀ x : Idx, (F x).ρ σ ∘ₗ π x = π x ∘ₗ (permTupleFDRep d p).ρ σ := fun x =>
      LinearMap.ext fun v => by
        change (F x).ρ σ (piFDRepProj F x (e v)) = piFDRepProj F x (e ((permTupleFDRep d p).ρ σ v))
        rw [he_comm, piFDRepProj_comm]
    have hcomm : (F q.1 ⊗ F q.2.1 ⊗ F q.2.2).ρ σ ∘ₗ
        TensorProduct.map (π q.1) (TensorProduct.map (π q.2.1) (π q.2.2)) =
        TensorProduct.map (π q.1) (TensorProduct.map (π q.2.1) (π q.2.2)) ∘ₗ
          (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ σ := by
      simp only [FDRep.tensor_ρ]
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hπ, hπ, hπ,
        TensorProduct.map_comp, TensorProduct.map_comp]
    calc (F q.1 ⊗ F q.2.1 ⊗ F q.2.2).ρ σ (proj q)
        = TensorProduct.map (π q.1) (TensorProduct.map (π q.2.1) (π q.2.2))
            ((permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).ρ σ t) :=
          congrFun (congrArg DFunLike.coe hcomm) t
      _ = proj q := congrArg _ (ht_inv σ)
  -- Restrict the sum to `NZ = {q | kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 ≠ 0}`
  let NZ : Finset (Idx × Idx × Idx) :=
    Finset.univ.filter fun q => kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 ≠ 0
  have hzero_out : ∀ q : Idx × Idx × Idx, q ∉ NZ → proj q = 0 := fun q hq => by
    have hK0 : kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 = 0 := by
      simpa [NZ] using hq
    have hfin0 : Module.finrank ℂ (InvariantSpechtSpace q.1.1.1 q.2.1.1.1 q.2.2.1.1) = 0 := by
      rw [remark37_finrank_invariantSpechtSpace, hK0]
    have hsub : Subsingleton (InvariantSpechtSpace q.1.1.1 q.2.1.1.1 q.2.2.1.1) :=
      Module.finrank_zero_iff.mp hfin0
    exact congrArg Subtype.val (Subsingleton.elim ⟨proj q, hproj_inv q⟩ 0)
  have ht_NZ : t = ∑ q ∈ NZ,
      TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2)) (proj q) := by
    rw [ht_expand]
    refine (Finset.sum_subset (Finset.subset_univ NZ) fun q _ hq => ?_).symm
    rw [hzero_out q hq, map_zero]
  -- Count `|NZ| ≤ (d^3 - 1 + p).choose (d^3 - 1)` via Equation (12)
  have hNZ_le : NZ.card ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) := by
    have hsum_K : (d ^ 3 - 1 + p).choose (d ^ 3 - 1) =
        ∑ q : Idx × Idx × Idx, kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 := by
      have hchar : (permTupleFDRep d p ⊗ permTupleFDRep d p ⊗ permTupleFDRep d p).character =
          ∑ t : partLe p d × partLe p d × partLe p d,
            (legMult d p t.1.1 * legMult d p t.2.1.1 * legMult d p t.2.2.1) •
              (TauCeti.spechtModuleℂ t.1.1 ⊗ TauCeti.spechtModuleℂ t.2.1.1 ⊗
                TauCeti.spechtModuleℂ t.2.2.1).character := by
        obtain ⟨iso3⟩ := eq11_specht_decomp_iso d p
        rw [FDRep.char_iso iso3]
        funext σ
        rw [character_multFDRep, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => by simp [nsmul_eq_mul]
      have hfin := FDRep.finrank_hom_eq_sum_of_character_eq
        (𝟙_ (FDRep ℂ (Equiv.Perm (Fin p)))) hchar
      rw [finrank_hom_unit_eq_finrank_invariants, finrank_invariants_triplePermTuple hd p] at hfin
      rw [hfin]
      simp only [← kroneckerCoeff_eq]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Idx, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => by ring
    rw [hsum_K]
    calc NZ.card = ∑ _q ∈ NZ, 1 := by simp
      _ ≤ ∑ q ∈ NZ, kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 := by
          refine Finset.sum_le_sum fun q hq => Nat.pos_of_ne_zero (Finset.mem_filter.mp hq).2
      _ ≤ ∑ q : Idx × Idx × Idx, kroneckerCoeff q.1.1.1 q.2.1.1.1 q.2.2.1.1 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ NZ)
  -- Bound `tensorRank W = moduleTensorRank t ≤ |NZ| * B`
  have hWeq : W = triplePermTupleEquivTensor d p t := by simp [t]
  rw [hWeq, ← moduleTensorRank_eq_tensorRank, ht_NZ]
  have hcalc : moduleTensorRank (∑ q ∈ NZ,
      TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2)) (proj q)) ≤
      (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * B :=
    calc moduleTensorRank (∑ q ∈ NZ,
            TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2)) (proj q))
        ≤ ∑ q ∈ NZ, moduleTensorRank
            (TensorProduct.map (ι q.1) (TensorProduct.map (ι q.2.1) (ι q.2.2)) (proj q)) :=
          moduleTensorRank_sum_le NZ _
      _ ≤ ∑ q ∈ NZ, moduleTensorRank (proj q) :=
          Finset.sum_le_sum fun q _ => moduleTensorRank_map_le _ _ _ _
      _ ≤ ∑ _q ∈ NZ, B :=
          Finset.sum_le_sum fun q _ =>
            hB q.1.1.1 q.1.1.2 q.2.1.1.1 q.2.1.1.2 q.2.2.1.1 q.2.2.1.2 ⟨proj q, hproj_inv q⟩
      _ = NZ.card * B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * B := Nat.mul_le_mul_right B hNZ_le
  exact hcalc

/-- The set of achievable asymptotic rank exponents for invariant Specht tensors of margins in
`I(p, d)`. -/
def spechtExponentSet (d : ℕ) : Set ℝ :=
  {τ : ℝ | 0 ≤ τ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ p in atTop, ∀ α ∈ partLe p d, ∀ β ∈ partLe p d, ∀ γ ∈ partLe p d,
      ∀ T : InvariantSpechtSpace α β γ,
        (spechtTensorRank T : ℝ) ≤ (d : ℝ) ^ ((τ + e p) * (p : ℝ))}

/-- **Corollary 38 (Universality of invariant Specht tensors):**
For every integer `d ≥ 2`, `σ(d)` (over `ℂ`) is the infimum of all `τ ≥ 0` such that for all
`α, β, γ ∈ I(p, d)`, every invariant Specht tensor `T ∈ (S^α ⊗ S^β ⊗ S^γ)^{S_p}` has tensor rank
at most `d ^ (τ * p + o(p))`. -/
theorem corollary38_specht_universality {d : ℕ} (hd : 2 ≤ d) :
    supExponent ℂ d = sInf (spechtExponentSet d) := by
  have hd1 : 1 ≤ d := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Helper: `sInf (spechtExponentSet d)` is bounded below by `0` and nonempty (`2` is in it)
  have hbdd : BddBelow (spechtExponentSet d) := ⟨0, fun _ h => h.1⟩
  have hmem_of_gt : ∀ τ : ℝ, supExponent ℂ d < τ → τ ∈ spechtExponentSet d := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := (supExponent_nonneg (F := ℂ) hd1).trans hτ.le
    let ε := (τ - supExponent ℂ d) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    -- By Theorem 3, `σ(𝒰_d) = σ(d)`, so eventually `R(U_{d, p}) ≤ (size U_{d, p}) ^ (σ(d) + ε)`
    have hpos_U : ∀ p, 1 ≤ (univSeq ℂ d).size p := fun p => by
      rw [univSeq_size]
      have h1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) p) := by
        rw [card_comp_univ hd1 p]; exact Nat.choose_pos (by omega)
      exact Nat.mul_pos h1 (Nat.one_le_pow p d hd1)
    have hU_ev : ∀ᶠ p in atTop,
        (tensorRank ((univSeq ℂ d).tensor p) : ℝ) ≤
          ((univSeq ℂ d).size p : ℝ) ^ (supExponent ℂ d + ε) := by
      have hle : seqExponent (univSeq ℂ d) ≤ supExponent ℂ d := by
        rw [theorem3_theorem23_universal (F := ℂ) hd1]
      exact (seqExponent_le_iff (Eventually.of_forall hpos_U)
        (supExponent_nonneg (F := ℂ) hd1)).mp hle ε hε
    -- Express the polynomial factor `((d^3 - 1 + p).choose (d^3 - 1))` as `d ^ (e(p) * p)`
    let e : ℕ → ℝ := fun p =>
      if p = 0 then 0 else
        (supExponent ℂ d + ε + 1) *
          Real.logb (d : ℝ) ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) / (p : ℝ)
    have he_tendsto : Tendsto e atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℕ =>
          Real.logb (d : ℝ) (((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹))
          atTop (𝓝 (Real.logb (d : ℝ) 1)) := by
        have hcont : ContinuousAt (fun x : ℝ => Real.logb (d : ℝ) x) 1 := by
          unfold Real.logb
          exact (Real.continuousAt_log one_ne_zero).div_const _
        exact hcont.tendsto.comp (tendsto_choose_rpow_inv (d ^ 3 - 1))
      rw [Real.logb_one] at h1
      have h2 := h1.const_mul (supExponent ℂ d + ε + 1)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp0 : p ≠ 0 := by omega
      have hch_pos : (0 : ℝ) < ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [e, hp0, ↓reduceIte]
      rw [Real.logb_rpow_eq_mul_logb_of_pos hch_pos]
      ring
    refine ⟨hτ0, e, he_tendsto, ?_⟩
    filter_upwards [hU_ev, eventually_ge_atTop 1] with p hpU hp1
    intro α hα β hβ γ hγ T
    obtain ⟨W, hWspan, hWrank⟩ := exists_fullCompSpan_rank_eq_spechtTensorRank hα hβ hγ T
    rw [← hWrank]
    -- `W ∈ L_{d, p}` is a linear combination of `T^{(g)}`, each a restriction of `U_{d, p}`
    have hW_le : tensorRank W ≤
        (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * tensorRank ((univSeq ℂ d).tensor p) := by
      let b := compBasis ℂ (Finset.univ : Finset (Fin d × Fin d × Fin d)) p
      have hW_sum : W = ∑ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) p,
          b.repr ⟨W, hWspan⟩ g • compTensor ℂ p g.1 := by
        have h := congrArg Subtype.val (b.sum_repr ⟨W, hWspan⟩)
        rw [Submodule.coe_sum] at h
        refine h.symm.trans (Finset.sum_congr rfl fun g _ => ?_)
        simp [b, compBasis_apply]
      rw [hW_sum]
      exact calc tensorRank (∑ g, b.repr ⟨W, hWspan⟩ g • compTensor ℂ p g.1)
          ≤ ∑ g, tensorRank (b.repr ⟨W, hWspan⟩ g • compTensor ℂ p g.1) := tensorRank_sum_le _ _
        _ ≤ ∑ g, tensorRank (compTensor ℂ p g.1) :=
            Finset.sum_le_sum fun g _ => tensorRank_smul_le _ _
        _ ≤ ∑ _g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) p,
              tensorRank ((univSeq ℂ d).tensor p) :=
            Finset.sum_le_sum fun g _ => tensorRank_compTensor_le_univSeq ℂ g
        _ = (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * tensorRank ((univSeq ℂ d).tensor p) := by
            rw [Finset.sum_const, Finset.card_univ, card_comp_univ hd1 p, smul_eq_mul]
    set C := ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ)
    have hC1 : (1 : ℝ) ≤ C := by
      dsimp only [C]
      exact_mod_cast Nat.choose_pos (by omega : d ^ 3 - 1 ≤ d ^ 3 - 1 + p)
    have hCpos : (0 : ℝ) < C := by linarith
    have hsize : ((univSeq ℂ d).size p : ℝ) = C * (d : ℝ) ^ (p : ℝ) := by
      rw [univSeq_size, Nat.cast_mul, card_comp_univ hd1 p, Nat.cast_pow,
        Real.rpow_natCast]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hC_rpow : C ^ (supExponent ℂ d + ε + 1) = (d : ℝ) ^ (e p * (p : ℝ)) := by
      have hne : p ≠ 0 := by omega
      simp only [e, hne, ↓reduceIte]
      have hmul : ((supExponent ℂ d + ε + 1) * Real.logb (d : ℝ) C / (p : ℝ)) * (p : ℝ) =
          (supExponent ℂ d + ε + 1) * Real.logb (d : ℝ) C := div_mul_cancel₀ _ hp0
      rw [hmul, mul_comm, Real.rpow_mul hd_pos.le, Real.rpow_logb hd_pos hd_gt1.ne' hCpos]
    calc (tensorRank W : ℝ)
        ≤ C * (tensorRank ((univSeq ℂ d).tensor p) : ℝ) := by
          dsimp only [C]; exact_mod_cast hW_le
      _ ≤ C * (C * (d : ℝ) ^ (p : ℝ)) ^ (supExponent ℂ d + ε) := by
          rw [← hsize]; exact mul_le_mul_of_nonneg_left hpU hCpos.le
      _ = C * (C ^ (supExponent ℂ d + ε) * ((d : ℝ) ^ (p : ℝ)) ^ (supExponent ℂ d + ε)) := by
          rw [Real.mul_rpow hCpos.le (by positivity)]
      _ = C ^ (supExponent ℂ d + ε + 1) * (d : ℝ) ^ ((supExponent ℂ d + ε) * (p : ℝ)) := by
          rw [← mul_assoc, mul_comm C (C ^ (supExponent ℂ d + ε)), ← Real.rpow_add_one hCpos.ne',
            ← Real.rpow_mul hd_pos.le, mul_comm (p : ℝ)]
      _ = (d : ℝ) ^ (e p * (p : ℝ)) * (d : ℝ) ^ ((supExponent ℂ d + ε) * (p : ℝ)) := by
          rw [hC_rpow]
      _ = (d : ℝ) ^ (((supExponent ℂ d + ε) + e p) * (p : ℝ)) := by
          rw [← Real.rpow_add hd_pos]; congr 1; ring
      _ ≤ (d : ℝ) ^ ((τ + e p) * (p : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_
          have hle : supExponent ℂ d + ε ≤ τ := by dsimp only [ε]; linarith
          nlinarith
  have hne : (spechtExponentSet d).Nonempty :=
    ⟨supExponent ℂ d + 1, hmem_of_gt _ (by linarith)⟩
  apply le_antisymm
  · -- Direction 1: `supExponent ℂ d ≤ sInf (spechtExponentSet d)`
    refine le_csInf hne fun τ hτ => ?_
    obtain ⟨hτ0, e, he_lim, hev⟩ := hτ
    -- Show `∀ T ≠ 0` in `ℂ^{d × d × d}`, `tensorExponent T ≤ τ`
    refine supExponent_le_of_forall hd1 fun T hTne => ?_
    -- Show `∀ ε > 0`, `tensorExponent T ≤ τ + ε`
    suffices hle_eps : ∀ ε : ℝ, 0 < ε → tensorExponent T ≤ τ + ε by
      by_contra hgt
      push Not at hgt
      have := hle_eps ((tensorExponent T - τ) / 2) (by linarith)
      linarith
    intro ε hε
    rw [tensorExponent_eq_logb hd hTne]
    suffices hasymp : asympRank T ≤ (d : ℝ) ^ (τ + ε) by
      calc Real.logb (d : ℝ) (asympRank T)
          ≤ Real.logb (d : ℝ) ((d : ℝ) ^ (τ + ε)) :=
            Real.logb_le_logb_of_le hd_gt1 (by linarith [one_le_asympRank_of_ne_zero hTne]) hasymp
        _ = τ + ε := Real.logb_rpow hd_pos hd_gt1.ne'
    -- Bound `(tensorRank (tpow p T))^(1/p)` using `tensorRank_le_choose_mul_of_forall_spechtRank`
    have hlim_rhs : Tendsto (fun p : ℕ =>
        (((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹) * (d : ℝ) ^ (τ + ε / 2))
        atTop (𝓝 (1 * (d : ℝ) ^ (τ + ε / 2))) :=
      (tendsto_choose_rpow_inv (d ^ 3 - 1)).mul_const _
    rw [one_mul] at hlim_rhs
    have hle_half : asympRank T ≤ (d : ℝ) ^ (τ + ε / 2) := by
      refine le_of_tendsto_of_tendsto (tendsto_asympRank T) hlim_rhs ?_
      have he_small : ∀ᶠ p in atTop, e p < ε / 2 :=
        he_lim.eventually (gt_mem_nhds (half_pos hε))
      filter_upwards [hev, he_small, eventually_ge_atTop 1] with p hpT hpe hp1
      let B : ℕ := Nat.floor ((d : ℝ) ^ ((τ + e p) * (p : ℝ)))
      have hB : ∀ α ∈ partLe p d, ∀ β ∈ partLe p d, ∀ γ ∈ partLe p d,
          ∀ S : InvariantSpechtSpace α β γ, spechtTensorRank S ≤ B := fun α hα β hβ γ hγ S =>
        Nat.le_floor (hpT α hα β hβ γ hγ S)
      have hrank := tensorRank_le_choose_mul_of_forall_spechtRank hd1 hB
        (tpow_mem_compSpan p (hasSupportIn_univ T))
      have hB_le : (B : ℝ) ≤ (d : ℝ) ^ ((τ + ε / 2) * (p : ℝ)) := by
        calc (B : ℝ) ≤ (d : ℝ) ^ ((τ + e p) * (p : ℝ)) :=
              Nat.floor_le (Real.rpow_nonneg hd_pos.le _)
          _ ≤ (d : ℝ) ^ ((τ + ε / 2) * (p : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_
              nlinarith [Nat.cast_nonneg (α := ℝ) p]
      have hrank_real : (tensorRank (Tensor.tpow p T) : ℝ) ≤
          ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) * (d : ℝ) ^ ((τ + ε / 2) * (p : ℝ)) :=
        (Nat.cast_le.mpr hrank).trans (by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      exact calc (tensorRank (Tensor.tpow p T) : ℝ) ^ (p : ℝ)⁻¹
          ≤ (((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) *
              (d : ℝ) ^ ((τ + ε / 2) * (p : ℝ))) ^ (p : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hrank_real (by positivity)
        _ = ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ *
              ((d : ℝ) ^ ((τ + ε / 2) * (p : ℝ))) ^ (p : ℝ)⁻¹ :=
            Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hd_pos.le _)
        _ = ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ *
              (d : ℝ) ^ (τ + ε / 2) := by
            rw [← Real.rpow_mul hd_pos.le, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
    exact hle_half.trans (Real.rpow_le_rpow_of_exponent_le hd_gt1.le (by linarith))
  · -- Direction 2: `sInf (spechtExponentSet d) ≤ supExponent ℂ d`
    by_contra hgt
    push Not at hgt
    let τ := (supExponent ℂ d + sInf (spechtExponentSet d)) / 2
    have hmem : τ ∈ spechtExponentSet d := hmem_of_gt τ (by dsimp only [τ]; linarith)
    have hle := csInf_le hbdd hmem
    dsimp only [τ] at hle
    linarith

/-- **Remark 39 (Nontrivial upper bound on ranks of invariant Specht tensors):**
Combining Corollary 38 with `σ(d) ≤ 2 ω / 3`, for every `d ≥ 2` and every `ε > 0`, eventually
for all `p`, every invariant Specht tensor `T ∈ (S^α ⊗ S^β ⊗ S^γ)^{S_p}` with margins
`α, β, γ ∈ I(p, d)` has tensor rank at most `d ^ ((2 ω / 3 + ε) * p)`. -/
theorem remark39_specht_rank_upper_bound {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, ∀ α ∈ partLe p d, ∀ β ∈ partLe p d, ∀ γ ∈ partLe p d,
      ∀ T : InvariantSpechtSpace α β γ,
        (spechtTensorRank T : ℝ) ≤ (d : ℝ) ^ ((2 * omega ℂ / 3 + ε) * (p : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hsig : supExponent ℂ d ≤ 2 * omega ℂ / 3 := by
    refine supExponent_le_of_forall hd1 fun T _ => lemma25_tensorExponent_le_two_thirds_omega hd1 T
  have hlt : sInf (spechtExponentSet d) < 2 * omega ℂ / 3 + ε / 2 := by
    rw [← corollary38_specht_universality hd]; linarith
  have hne : (spechtExponentSet d).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := corollary38_specht_universality hd
    rw [hemp, Real.sInf_empty] at this
    linarith [one_le_supExponent (F := ℂ) hd]
  obtain ⟨τ, ⟨_, e, he_lim, hev⟩, hτlt⟩ := exists_lt_of_csInf_lt hne hlt
  filter_upwards [hev, he_lim.eventually (gt_mem_nhds (half_pos hε))] with p hpT hpe
  intro α hα β hβ γ hγ T
  refine (hpT α hα β hβ γ hγ T).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

end SpechtUniversality

end Papers.lipics_itcs_2025_64
