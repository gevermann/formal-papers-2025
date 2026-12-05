module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_2508_14788.DualGarnir
public import Papers.arxiv_2508_14788.DualGarnirKernel
public import Papers.arxiv_2508_14788.MultilinearSpaces
public import Papers.arxiv_2508_14788.SchurEndofunctor
public import Papers.arxiv_2508_14788.Straightening
public import Papers.arxiv_2508_14788.Tableaux
public import Papers.arxiv_2508_14788.WeylDuality

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Main Theorems: Copolytabloid Basis, Kernel Identification, and Weyl Endofunctor Constructions

Assembly of the main results of the paper over an arbitrary unital commutative ring `R`, proved
under standard Lean axioms:

* The semistandard copolytabloid `R`-basis of `copolytab^μ(V)` (`copolytabloidBasis`,
  `copolytabloidRepBasis`).
* Equality `ker ∧ = GЯ^μ(V)` (and equality with the span of dual snake relations), basis
  independence and `G`-invariance of `GЯ^μ(V)` (`dualGarnirSubrep`), and the `RG`-isomorphism
  `Sym_μ V / GЯ^μ(V) ≅ copolytab^μ(V)` (`lowerSymQuotDualGarnirEquivCopolytab`,
  `copolytabEquivLowerSymQuotDualGarnir`).
* The short exact sequence `0 → GЯ^λ(V) → Sym_λ(V) → copolytab^λ(V) → 0` and semistandard basis
  for partitions `λ` of `n` (`copolytabloid_shortExact`, `copolytabloids_obey_dual_garnir`).
* The full chain of `RG`-isomorphisms `Δ^λ(V) ≅ copolytab^λ(V) ≅ Sym_λ(V) / GЯ^λ(V)`
  (`weylEndofunctorEquivLowerSymQuotDualGarnir`, `constructions_work`).
* A concrete intended-domain instantiation on the natural representation of `GL_2(ℤ)` for the
  partition `(2, 1)` of `3` witnessing that all three terms of the short exact sequence are
  nontrivial (`gl2_weyl_twoOne_nonvacuous`).

## Main declarations

* `copolytabloidBasis`, `coe_copolytabloidBasis_apply`, `copolytabloidRepBasis`,
  `coe_copolytabloidRepBasis_apply`
* `dualSnakeSubmodule_eq_ker_wedgeMap`, `dualGarnirSubmodule_eq_ker_wedgeMap`,
  `dualSnakeSubmodule_eq_dualGarnirSubmodule`, `dualGarnirSubmodule_invariant`
* `dualGarnirSubrep`, `toSubmodule_dualGarnirSubrep`, `mem_dualGarnirSubrep`,
  `dualGarnirSubrep_eq_ker_wedgeSurj`, `toSubmodule_dualGarnirSubrep_eq_dualGarnirSubmodule`,
  `toSubmodule_dualGarnirSubrep_eq_dualSnakeSubmodule`
* `lowerSymQuotDualGarnirEquivCopolytab`, `copolytabEquivLowerSymQuotDualGarnir`,
  `weylEndofunctorEquivLowerSymQuotDualGarnir`
* `copolytabloid_shortExact`, `copolytabloids_obey_dual_garnir`, `constructions_work`
* `gl2_weyl_twoOne_nonvacuous`

## Source correspondence

Formalizes Proposition 5.5 (`copolytabloidBasis`, `copolytabloidRepBasis`), Proposition 5.7
(`prop:Weyl_endofunctor_quotient_of_symmetric_power`: `dualGarnirSubmodule_eq_ker_wedgeMap`,
`dualGarnirSubmodule_invariant`, `lowerSymQuotDualGarnirEquivCopolytab`), Theorem 1.2
(`thm:copolytabloids_obey_dual_Garnir`: `copolytabloid_shortExact`,
`copolytabloids_obey_dual_garnir`), and Theorem 1.3 (`thm:constructions_work`:
`weylEndofunctorEquivLowerSymQuotDualGarnir`, `constructions_work`) of `arXiv:2508.14788`.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset YoungDiagram Representation

/-! ### Semistandard copolytabloid basis and kernel identification -/

section BasisAndKernel

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

private theorem copolytabloid_basis_data [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    LinearIndependent R
      (fun s : SSYT μ ι ↦
        (⟨copolytabloid b s.1,
          mem_copolytabSubmodule.mpr ⟨rsym b s.1, (copolytabloid_def b s.1).symm⟩⟩ :
          copolytabSubmodule R μ V)) ∧
      ⊤ ≤ Submodule.span R
        (Set.range fun s : SSYT μ ι ↦
          (⟨copolytabloid b s.1,
            mem_copolytabSubmodule.mpr ⟨rsym b s.1, (copolytabloid_def b s.1).symm⟩⟩ :
            copolytabSubmodule R μ V)) := by
  refine ⟨?_, ?_⟩
  · exact LinearIndependent.of_comp (copolytabSubmodule R μ V).subtype
      (linearIndependent_copolytabloid_ssyt b μ)
  · intro w _
    obtain ⟨x, hx⟩ := mem_copolytabSubmodule.mp w.2
    obtain ⟨γ, a, hγ, hsum⟩ := exists_dualSnake_straightening_of_mem b x
    have hγ_ker : wedgeMap R μ V γ = 0 := dualSnakeSubmodule_le_ker_wedgeMap b μ hγ
    have hw_eq : w = a.sum fun s r ↦
        r • (⟨copolytabloid b s.1,
          mem_copolytabSubmodule.mpr ⟨rsym b s.1, (copolytabloid_def b s.1).symm⟩⟩ :
          copolytabSubmodule R μ V) := by
      apply Subtype.ext
      have hmap := congrArg (wedgeMap R μ V) hsum
      rw [map_add, hγ_ker, add_zero, hx] at hmap
      rw [hmap, Finsupp.sum, map_sum, Finsupp.sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, SetLike.val_smul]
      exact congrArg (a s • ·) (copolytabloid_def b s.1).symm
    rw [hw_eq]
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨a, rfl⟩

/-- The semistandard copolytabloid `R`-basis `{ ɘ(s) | s ∈ SSYT(μ) }` of
`copolytabSubmodule R μ V`. -/
noncomputable def copolytabloidBasis [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) : Module.Basis (SSYT μ ι) R (copolytabSubmodule R μ V) :=
  Module.Basis.mk (copolytabloid_basis_data b μ).1 (copolytabloid_basis_data b μ).2

/-- Evaluation of `copolytabloidBasis` on a semistandard tableau, coerced to
`ExtPowerSpace R μ V`. -/
@[simp] theorem coe_copolytabloidBasis_apply [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) (s : SSYT μ ι) :
    ((copolytabloidBasis b μ s : copolytabSubmodule R μ V) : ExtPowerSpace R μ V) =
      copolytabloid b s.1 := by
  rw [copolytabloidBasis, Module.Basis.mk_apply]

/-- The semistandard copolytabloid `R`-basis of the subrepresentation `(copolytabSubrep ρ μ)`. -/
noncomputable def copolytabloidRepBasis {G : Type*} [Group G] [LinearOrder ι]
    (ρ : Representation R G V) (b : Module.Basis ι R V) (μ : YoungDiagram) :
    Module.Basis (SSYT μ ι) R (copolytabSubrep ρ μ).toSubmodule :=
  (copolytabloidBasis b μ).map (LinearEquiv.ofEq _ _ (toSubmodule_copolytabSubrep ρ μ).symm)

/-- Evaluation of `copolytabloidRepBasis` on a semistandard tableau, coerced to
`ExtPowerSpace R μ V`. -/
@[simp] theorem coe_copolytabloidRepBasis_apply {G : Type*} [Group G] [LinearOrder ι]
    (ρ : Representation R G V) (b : Module.Basis ι R V) (μ : YoungDiagram) (s : SSYT μ ι) :
    ((copolytabloidRepBasis ρ b μ s : (copolytabSubrep ρ μ).toSubmodule) :
      ExtPowerSpace R μ V) = copolytabloid b s.1 := by
  rw [copolytabloidRepBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    coe_copolytabloidBasis_apply]

private theorem dualSnakeSubmodule_eq_ker_wedgeMap_of_linearOrder [LinearOrder ι]
    (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ = LinearMap.ker (wedgeMap R μ V) := by
  refine le_antisymm (dualSnakeSubmodule_le_ker_wedgeMap b μ) ?_
  intro κ hκ
  have hκ_zero : wedgeMap R μ V κ = 0 := hκ
  obtain ⟨γ, a, hγ, hsum⟩ := exists_dualSnake_straightening_of_mem b κ
  have hγ_zero : wedgeMap R μ V γ = 0 := dualSnakeSubmodule_le_ker_wedgeMap b μ hγ
  have hmap : wedgeMap R μ V (a.sum fun s r ↦ r • rsym b s.1) = 0 := by
    rw [← hsum, map_add, hκ_zero, hγ_zero, add_zero]
  have hsum_sub : (a.sum fun s r ↦ r • copolytabloidBasis b μ s) = 0 := by
    apply Subtype.ext
    rw [Finsupp.sum, Submodule.coe_sum, Submodule.coe_zero]
    have heq : ∑ s ∈ a.support, ((a s • copolytabloidBasis b μ s :
        copolytabSubmodule R μ V) : ExtPowerSpace R μ V) =
        wedgeMap R μ V (∑ s ∈ a.support, a s • rsym b s.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [SetLike.val_smul, coe_copolytabloidBasis_apply, map_smul, copolytabloid_def]
    rw [heq]
    exact hmap
  have ha0 : a = 0 := by
    have hcomb : (copolytabloidBasis b μ).repr.symm a = 0 := by
      rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
      exact hsum_sub
    exact (copolytabloidBasis b μ).repr.symm.injective (hcomb.trans (map_zero _).symm)
  have hsum0 : κ + γ = 0 := by
    have h0 : (a.sum fun s r ↦ r • rsym b s.1) = 0 := by
      rw [ha0]
      exact Finsupp.sum_zero_index
    exact hsum.trans h0
  have hκ_eq : κ = -γ := eq_neg_of_add_eq_zero_left hsum0
  rw [hκ_eq]
  exact Submodule.neg_mem (dualSnakeSubmodule b μ) hγ

/-- The dual snake submodule `dualSnakeSubmodule b μ` equals `ker (wedgeMap R μ V)` for every
basis `b` of `V`. -/
theorem dualSnakeSubmodule_eq_ker_wedgeMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ = LinearMap.ker (wedgeMap R μ V) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact dualSnakeSubmodule_eq_ker_wedgeMap_of_linearOrder b μ

/-- The dual Garnir submodule `GЯ^μ(V)` equals `ker (wedgeMap R μ V)` for every basis `b` of `V`
(in particular, `dualGarnirSubmodule b μ` is independent of the choice of basis). -/
theorem dualGarnirSubmodule_eq_ker_wedgeMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualGarnirSubmodule b μ = LinearMap.ker (wedgeMap R μ V) :=
  le_antisymm (dualGarnirSubmodule_le_ker_wedgeMap b μ)
    ((dualSnakeSubmodule_eq_ker_wedgeMap b μ).symm.trans_le
      (dualSnakeSubmodule_le_dualGarnirSubmodule b μ))

/-- The dual snake relations span the same submodule as all dual Garnir relations. -/
theorem dualSnakeSubmodule_eq_dualGarnirSubmodule (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ = dualGarnirSubmodule b μ :=
  (dualSnakeSubmodule_eq_ker_wedgeMap b μ).trans (dualGarnirSubmodule_eq_ker_wedgeMap b μ).symm

end BasisAndKernel

/-! ### `G`-subrepresentation `GЯ^μ(V)` and quotient isomorphism -/

section DualGarnirRep

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The basis-independent dual Garnir subrepresentation `GЯ^μ(V) = ker ∧` of
`lowerSymPowerSubrep ρ μ`. -/
@[expose] noncomputable def dualGarnirSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    Subrepresentation (lowerSymPowerSubrep ρ μ).toRepresentation :=
  (wedgeMapIntertwining ρ μ).ker

/-- Underlying submodule of `dualGarnirSubrep`. -/
@[simp] theorem toSubmodule_dualGarnirSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    (dualGarnirSubrep ρ μ).toSubmodule = LinearMap.ker (wedgeMap R μ V) := by
  rw [dualGarnirSubrep, IntertwiningMap.ker_toSubmodule, wedgeMapIntertwining_toLinearMap]
  rfl

/-- Membership criterion for `dualGarnirSubrep`. -/
@[simp] theorem mem_dualGarnirSubrep (ρ : Representation R G V) (μ : YoungDiagram)
    {x : LowerSymPowerSpace R μ V} :
    x ∈ dualGarnirSubrep ρ μ ↔ wedgeMap R μ V x = 0 := by
  have h : x ∈ dualGarnirSubrep ρ μ ↔ (wedgeMapIntertwining ρ μ).toLinearMap x = 0 := Iff.rfl
  rw [h, wedgeMapIntertwining_toLinearMap]
  rfl

/-- `dualGarnirSubrep ρ μ` coincides with the kernel of `wedgeSurj ρ μ`. -/
theorem dualGarnirSubrep_eq_ker_wedgeSurj (ρ : Representation R G V) (μ : YoungDiagram) :
    dualGarnirSubrep ρ μ = (wedgeSurj ρ μ).ker :=
  Subrepresentation.ext ((toSubmodule_dualGarnirSubrep ρ μ).trans (ker_wedgeSurj ρ μ).symm)

/-- For every basis `b` of `V`, the underlying submodule of `dualGarnirSubrep ρ μ` equals
`dualGarnirSubmodule b μ`. -/
theorem toSubmodule_dualGarnirSubrep_eq_dualGarnirSubmodule {ι : Type*}
    (ρ : Representation R G V) (b : Module.Basis ι R V) (μ : YoungDiagram) :
    (dualGarnirSubrep ρ μ).toSubmodule = dualGarnirSubmodule b μ :=
  (toSubmodule_dualGarnirSubrep ρ μ).trans (dualGarnirSubmodule_eq_ker_wedgeMap b μ).symm

/-- For every basis `b` of `V`, the underlying submodule of `dualGarnirSubrep ρ μ` equals
`dualSnakeSubmodule b μ`. -/
theorem toSubmodule_dualGarnirSubrep_eq_dualSnakeSubmodule {ι : Type*}
    (ρ : Representation R G V) (b : Module.Basis ι R V) (μ : YoungDiagram) :
    (dualGarnirSubrep ρ μ).toSubmodule = dualSnakeSubmodule b μ :=
  (toSubmodule_dualGarnirSubrep ρ μ).trans (dualSnakeSubmodule_eq_ker_wedgeMap b μ).symm

/-- The dual Garnir submodule `GЯ^μ(V)` is `G`-invariant inside `Sym_μ V`. -/
theorem dualGarnirSubmodule_invariant {ι : Type*} (ρ : Representation R G V)
    (b : Module.Basis ι R V) (μ : YoungDiagram) (g : G) {x : LowerSymPowerSpace R μ V}
    (hx : x ∈ dualGarnirSubmodule b μ) :
    (lowerSymPowerSubrep ρ μ).toRepresentation g x ∈ dualGarnirSubmodule b μ := by
  rw [← toSubmodule_dualGarnirSubrep_eq_dualGarnirSubmodule ρ b μ] at hx ⊢
  exact (dualGarnirSubrep ρ μ).apply_mem_toSubmodule g hx

end DualGarnirRep

section SubrepQuotHelper

private noncomputable def subrepQuotKerEquivOfSurj {R : Type} [CommRing R] {G M N : Type*}
    [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {σ₁ : Representation R G M} {σ₂ : Representation R G N}
    (φ : σ₁.IntertwiningMap σ₂) (hsurj : Function.Surjective φ)
    {U : Subrepresentation σ₁} (hU : U = φ.ker) :
    U.quotient.Equiv σ₂ := by
  subst hU
  let f : (M ⧸ φ.ker.toSubmodule) →ₗ[R] N :=
    Submodule.liftQ φ.ker.toSubmodule φ.toLinearMap (le_of_eq φ.ker_toSubmodule)
  have hf_mk : ∀ x : M, f (Submodule.Quotient.mk x) = φ x := fun x ↦ Submodule.liftQ_apply _ _ x
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun x hx ↦ ?_) hq
      rw [hf_mk] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      exact hx
    · intro y
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk x, (hf_mk x).trans hx⟩
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f hf_bij) fun g ↦
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_
  have hq : φ.ker.quotient g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (σ₁ g x) :=
    Subrepresentation.quotient_apply_mk φ.ker g x
  change f (φ.ker.quotient g (Submodule.Quotient.mk x)) = σ₂ g (f (Submodule.Quotient.mk x))
  rw [hq, hf_mk, hf_mk]
  exact LinearMap.congr_fun (φ.isIntertwining' g) x

private theorem subrepQuotKerEquivOfSurj_mk {R : Type} [CommRing R] {G M N : Type*}
    [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {σ₁ : Representation R G M} {σ₂ : Representation R G N}
    (φ : σ₁.IntertwiningMap σ₂) (hsurj : Function.Surjective φ)
    {U : Subrepresentation σ₁} (hU : U = φ.ker) (x : M) :
    subrepQuotKerEquivOfSurj φ hsurj hU (Submodule.Quotient.mk x) = φ x := by
  subst hU
  exact Submodule.liftQ_apply φ.ker.toSubmodule φ.toLinearMap (h := le_of_eq φ.ker_toSubmodule) x

end SubrepQuotHelper

section DualGarnirEquiv

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The canonical `RG`-isomorphism `Sym_μ V / GЯ^μ(V) ≅ copolytab^μ(V)`. -/
noncomputable def lowerSymQuotDualGarnirEquivCopolytab (ρ : Representation R G V)
    (μ : YoungDiagram) :
    (Subrepresentation.quotient (dualGarnirSubrep ρ μ)).Equiv
      (copolytabSubrep ρ μ).toRepresentation :=
  subrepQuotKerEquivOfSurj (wedgeSurj ρ μ) (wedgeSurj_surjective ρ μ)
    (dualGarnirSubrep_eq_ker_wedgeSurj ρ μ)

/-- Action of `lowerSymQuotDualGarnirEquivCopolytab` on a quotient coset. -/
@[simp] theorem lowerSymQuotDualGarnirEquivCopolytab_mk (ρ : Representation R G V)
    (μ : YoungDiagram) (x : LowerSymPowerSpace R μ V) :
    lowerSymQuotDualGarnirEquivCopolytab ρ μ (Submodule.Quotient.mk x) = wedgeSurj ρ μ x :=
  subrepQuotKerEquivOfSurj_mk (wedgeSurj ρ μ) (wedgeSurj_surjective ρ μ)
    (dualGarnirSubrep_eq_ker_wedgeSurj ρ μ) x

/-- Coerced action of `lowerSymQuotDualGarnirEquivCopolytab` on a quotient coset. -/
theorem coe_lowerSymQuotDualGarnirEquivCopolytab_mk (ρ : Representation R G V)
    (μ : YoungDiagram) (x : LowerSymPowerSpace R μ V) :
    ((lowerSymQuotDualGarnirEquivCopolytab ρ μ (Submodule.Quotient.mk x) :
      (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) = wedgeMap R μ V x := by
  rw [lowerSymQuotDualGarnirEquivCopolytab_mk, coe_wedgeSurj]

/-- The canonical `RG`-isomorphism `copolytab^μ(V) ≅ Sym_μ V / GЯ^μ(V)`. -/
noncomputable def copolytabEquivLowerSymQuotDualGarnir (ρ : Representation R G V)
    (μ : YoungDiagram) :
    (copolytabSubrep ρ μ).toRepresentation.Equiv
      (Subrepresentation.quotient (dualGarnirSubrep ρ μ)) :=
  (lowerSymQuotDualGarnirEquivCopolytab ρ μ).symm

/-- Action of `copolytabEquivLowerSymQuotDualGarnir` on the image of `wedgeSurj`. -/
@[simp] theorem copolytabEquivLowerSymQuotDualGarnir_wedgeSurj (ρ : Representation R G V)
    (μ : YoungDiagram) (x : LowerSymPowerSpace R μ V) :
    copolytabEquivLowerSymQuotDualGarnir ρ μ (wedgeSurj ρ μ x) = Submodule.Quotient.mk x := by
  rw [copolytabEquivLowerSymQuotDualGarnir, ← lowerSymQuotDualGarnirEquivCopolytab_mk ρ μ x]
  exact (lowerSymQuotDualGarnirEquivCopolytab ρ μ).symm_apply_apply _

/-- The canonical `RG`-isomorphism `Δ^μ(V) ≅ Sym_μ V / GЯ^μ(V)` for a finite free `R`-module
`V`. -/
noncomputable def weylEndofunctorEquivLowerSymQuotDualGarnir [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    (weylEndofunctor ρ μ).Equiv (Subrepresentation.quotient (dualGarnirSubrep ρ μ)) :=
  (weylEndofunctorEquivCopolytab ρ μ).trans (copolytabEquivLowerSymQuotDualGarnir ρ μ)

end DualGarnirEquiv

/-! ### Headline theorems for partitions `λ` of `n` -/

section MainTheorems

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The short exact sequence `0 → GЯ^μ(V) → Sym_μ(V) →^∧ copolytab^μ(V) → 0`. -/
theorem copolytabloid_shortExact (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Injective (dualGarnirSubrep ρ μ).toSubmodule.subtype ∧
      Function.Exact (dualGarnirSubrep ρ μ).toSubmodule.subtype (wedgeSurj ρ μ).toLinearMap ∧
      Function.Surjective (wedgeSurj ρ μ) := by
  refine ⟨Submodule.subtype_injective _, fun y ↦ ?_, wedgeSurj_surjective ρ μ⟩
  have hy_ker : (wedgeSurj ρ μ).toLinearMap y = 0 ↔ y ∈ dualGarnirSubrep ρ μ := by
    have h1 : (wedgeSurj ρ μ).toLinearMap y = 0 ↔ y ∈ (wedgeSurj ρ μ).ker := Iff.rfl
    rw [h1, ← dualGarnirSubrep_eq_ker_wedgeSurj ρ μ]
  rw [hy_ker, Set.mem_range]
  refine ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, hxy⟩
  change x = y at hxy
  subst hxy
  exact hx

/-- For any group `G`, commutative ring `R`, free `R`-module representation `V` with ordered
basis `b`, and partition `lam` of `n`, the sequence
`0 → GЯ^λ(V) → Sym_λ(V) →^∧ copolytab^λ(V) → 0` is short exact with `∧` sending each row
symmetrisation `rsym(t)` to the copolytabloid `ɘ(t)`, and the semistandard copolytabloids form
an `R`-basis of `copolytab^λ(V)`. -/
theorem copolytabloids_obey_dual_garnir {ι : Type*} [LinearOrder ι]
    (ρ : Representation R G V) (b : Module.Basis ι R V)
    {n : ℕ} (lam : Nat.Partition n) :
    let μ := YoungDiagram.ofPartition lam
    (dualGarnirSubrep ρ μ).toSubmodule = dualGarnirSubmodule b μ ∧
      Function.Injective (dualGarnirSubrep ρ μ).toSubmodule.subtype ∧
      Function.Exact (dualGarnirSubrep ρ μ).toSubmodule.subtype (wedgeSurj ρ μ).toLinearMap ∧
      Function.Surjective (wedgeSurj ρ μ) ∧
      (∀ t : Tableau μ ι,
        ((wedgeSurj ρ μ (rsym b t) : (copolytabSubrep ρ μ).toSubmodule) :
          ExtPowerSpace R μ V) = copolytabloid b t) ∧
      LinearIndependent R (fun s : SSYT μ ι ↦ copolytabloid b s.1) ∧
      Submodule.span R (Set.range fun s : SSYT μ ι ↦ copolytabloid b s.1) =
        (copolytabSubrep ρ μ).toSubmodule := by
  intro μ
  have hex := copolytabloid_shortExact ρ μ
  refine ⟨toSubmodule_dualGarnirSubrep_eq_dualGarnirSubmodule ρ b μ, hex.1, hex.2.1, hex.2.2,
    fun t ↦ wedgeSurj_rsym ρ b t, linearIndependent_copolytabloid_ssyt b μ, ?_⟩
  rw [toSubmodule_copolytabSubrep]
  have hsp := (copolytabloidBasis b μ).span_eq
  have hmap := congrArg (Submodule.map (copolytabSubmodule R μ V).subtype) hsp
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
  convert hmap using 2
  ext x
  simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype,
    coe_copolytabloidBasis_apply]

/-- For any group `G`, commutative ring `R`, finite free `R`-module representation `V`, and
partition `lam` of `n`, there are `RG`-representation isomorphisms
`Δ^λ(V) ≅ copolytab^λ(V) ≅ Sym_λ(V) / GЯ^λ(V)`. -/
theorem constructions_work [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V)
    {n : ℕ} (lam : Nat.Partition n) :
    let μ := YoungDiagram.ofPartition lam
    Nonempty ((weylEndofunctor ρ μ).Equiv (copolytabSubrep ρ μ).toRepresentation) ∧
      Nonempty ((copolytabSubrep ρ μ).toRepresentation.Equiv
        (Subrepresentation.quotient (dualGarnirSubrep ρ μ))) :=
  ⟨⟨weylEndofunctorEquivCopolytab ρ (YoungDiagram.ofPartition lam)⟩,
    ⟨copolytabEquivLowerSymQuotDualGarnir ρ (YoungDiagram.ofPartition lam)⟩⟩

end MainTheorems

/-! ### Intended-domain non-vacuity on `GL_2(ℤ)` and partition `(2, 1)` -/

section NonVacuity

/-- The natural representation of `GL_2(ℤ)` on `ℤ²`. -/
def gl2IntNatRep :
    Representation ℤ (LinearMap.GeneralLinearGroup ℤ (Fin 2 → ℤ)) (Fin 2 → ℤ) :=
  Units.coeHom ((Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))

/-- Intended-domain non-vacuity check: on the natural representation of `GL_2(ℤ)` on `ℤ²` for
the partition `λ = (2, 1)` of `3`, both `GЯ^λ(ℤ²)` and `copolytab^λ(ℤ²)` are nontrivial (the
latter having at least two distinct semistandard basis elements), and the full chain of
`GL_2(ℤ)`-isomorphisms `Δ^λ(ℤ²) ≅ copolytab^λ(ℤ²) ≅ Sym_λ(ℤ²) / GЯ^λ(ℤ²)` holds. -/
theorem gl2_weyl_twoOne_nonvacuous :
    ∃ (lam : Nat.Partition 3),
      let μ := YoungDiagram.ofPartition lam
      (∃ x : LowerSymPowerSpace ℤ μ (Fin 2 → ℤ),
        x ∈ dualGarnirSubrep gl2IntNatRep μ ∧ x ≠ 0) ∧
      (∃ s₁ s₂ : SSYT μ (Fin 2), s₁ ≠ s₂ ∧
        copolytabloidRepBasis gl2IntNatRep (Pi.basisFun ℤ (Fin 2)) μ s₁ ≠ 0) ∧
      Nonempty ((weylEndofunctor gl2IntNatRep μ).Equiv
        (copolytabSubrep gl2IntNatRep μ).toRepresentation) ∧
      Nonempty ((copolytabSubrep gl2IntNatRep μ).toRepresentation.Equiv
        (Subrepresentation.quotient (dualGarnirSubrep gl2IntNatRep μ))) := by
  let μ0 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
  have hcard : μ0.card = 3 := by
    rw [← YoungDiagram.sum_rowLens_eq_card]
    have hrl : μ0.rowLens = [2, 1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
    rw [hrl]
    rfl
  let lam : Nat.Partition 3 := μ0.toPartition hcard
  have hμ_eq : YoungDiagram.ofPartition lam = μ0 := YoungDiagram.ofPartition_toPartition hcard
  let μ : YoungDiagram := YoungDiagram.ofPartition lam
  let b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
  have hmem00 : (0, 0) ∈ μ := by
    rw [show μ = μ0 from hμ_eq]; simp [μ0, YoungDiagram.mem_ofRowLens]
  have hmem01 : (0, 1) ∈ μ := by
    rw [show μ = μ0 from hμ_eq]; simp [μ0, YoungDiagram.mem_ofRowLens]
  have hmem10 : (1, 0) ∈ μ := by
    rw [show μ = μ0 from hμ_eq]; simp [μ0, YoungDiagram.mem_ofRowLens]
  have hcell : ∀ c : Cell μ, c = ⟨(0, 0), hmem00⟩ ∨ c = ⟨(0, 1), hmem01⟩ ∨
      c = ⟨(1, 0), hmem10⟩ := by
    rintro ⟨⟨i, j⟩, hc⟩
    have hc0 : (i, j) ∈ μ0 := hμ_eq ▸ hc
    obtain ⟨hi, hj⟩ := (YoungDiagram.mem_ofRowLens (w := [2, 1])).mp hc0
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp at hj
    · rcases j with _ | j
      · exact Or.inr (Or.inr rfl)
      · simp at hj
    · simp at hi
  let t0 : Tableau μ (Fin 2) := fun _ ↦ 0
  have ht0_rss : IsRowSemistandard t0 := isRowSemistandard_iff.mpr fun _ _ _ _ ↦ le_refl 0
  have ht0_ne : rsym b t0 ≠ 0 := by
    rw [← rsymBasis_apply b μ ⟨t0, ht0_rss⟩]
    exact (rsymBasis b μ).ne_zero ⟨t0, ht0_rss⟩
  have ht0_ker : rsym b t0 ∈ dualGarnirSubrep gl2IntNatRep μ := by
    rw [mem_dualGarnirSubrep, ← copolytabloid_def]
    have hT : IsRightTransversalIn (rstab t0) (RPP μ) ({(1 : Equiv.Perm (Cell μ))} : Finset _) := by
      rw [isRightTransversalIn_def]
      refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hσ
        subst hσ
        exact (RPP μ).one_mem
      · refine ⟨1, ⟨by simp, ?_⟩, fun x ⟨hx, _⟩ ↦ by simpa using hx⟩
        rw [inv_one, mul_one]
        exact mem_rstab_iff.mpr ⟨mem_stabTableau.mpr (funext fun c ↦ placeAct_apply t0 σ c), hσ⟩
    rw [copolytabloid_eq_sum_rightTransversal b t0 hT, Finset.sum_singleton, placeAct_one]
    have hne02 : (⟨(0, 0), hmem00⟩ : Cell μ) ≠ ⟨(1, 0), hmem10⟩ := fun h ↦ by
      have h1 : (0 : ℕ) = 1 := congrArg (fun c : Cell μ ↦ c.1.1) h
      exact Nat.zero_ne_one h1
    exact colTabloid_eq_zero_of_col_eq b t0 hne02 rfl rfl
  let s1 : SSYT μ (Fin 2) :=
    ⟨fun c ↦ if c.1.1 = 0 then 0 else 1, isSemistandard_iff.mpr ⟨
      isRowSemistandard_iff.mpr fun c₁ c₂ hrow _ ↦ by simp [hrow],
      isColStandard_iff.mpr fun c₁ c₂ hcol hlt ↦ by
        rcases hcell c₁ with rfl | rfl | rfl <;> rcases hcell c₂ with rfl | rfl | rfl <;>
          simp_all⟩⟩
  let s2 : SSYT μ (Fin 2) :=
    ⟨fun c ↦ if c = ⟨(0, 0), hmem00⟩ then 0 else 1, isSemistandard_iff.mpr ⟨
      isRowSemistandard_iff.mpr fun c₁ c₂ hrow hle ↦ by
        rcases hcell c₁ with rfl | rfl | rfl <;> rcases hcell c₂ with rfl | rfl | rfl <;>
          simp_all,
      isColStandard_iff.mpr fun c₁ c₂ hcol hlt ↦ by
        rcases hcell c₁ with rfl | rfl | rfl <;> rcases hcell c₂ with rfl | rfl | rfl <;>
          simp_all⟩⟩
  have hs12 : s1 ≠ s2 := fun h ↦ by
    have hval := congrFun (congrArg Subtype.val h) ⟨(0, 1), hmem01⟩
    simp [s1, s2] at hval
  have hcw := constructions_work gl2IntNatRep lam
  exact ⟨lam, ⟨rsym b t0, ht0_ker, ht0_ne⟩,
    ⟨s1, s2, hs12, (copolytabloidRepBasis gl2IntNatRep b μ).ne_zero s1⟩, hcw.1, hcw.2⟩

end NonVacuity

end Papers.arxiv_2508_14788
