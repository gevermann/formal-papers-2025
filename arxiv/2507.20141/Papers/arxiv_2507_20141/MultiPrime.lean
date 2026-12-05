module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2507_20141.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerBasis
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2507_20141.ArchimedeanDiscriminant
import Papers.arxiv_2507_20141.DiscriminantBound
import Papers.arxiv_2507_20141.PadicValuation
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Multi-Prime Height Bounds, Totally $p$-adic Numbers, and Fiber-Corrected Corollary

This module formalizes the totally $p$-adic characterization and multi-prime height lower bounds
of Anup B. Dixit and Sushant Kala, *A $p$-adic criterion for Lehmer's conjecture*
(`arXiv:2507.20141`):

* `Papers.arxiv_2507_20141.isTotallyPadic_iff_forall_algHom_adjoin`,
  `Papers.arxiv_2507_20141.isTotallyPadic_iff_forall_algHom`,
  `Papers.arxiv_2507_20141.isTotallyPadic_iff_forall_algHom_padicComplex`, and
  `Papers.arxiv_2507_20141.isTotallyPadic_invariant_ip`: independence of `IsTotallyPadic` from
  the chosen embedding `ip` and equivalence with landing in $\mathbb{Q}_p$ under every
  $\mathbb{Q}$-embedding into $\overline{\mathbb{Q}_p}$ or $\mathbb{C}_p$.
* `Papers.arxiv_2507_20141.multiPrimeSummand`,
  `Papers.arxiv_2507_20141.summable_multiPrimeSummand`,
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_multiPrime`, and
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_multiPrime_tsum`: the multi-prime height bound
  (Theorem `\ref{Main Theorem 3}`).
* `Papers.arxiv_2507_20141.absLogHeight₁_ge_of_isTotallyPadic`,
  `Papers.arxiv_2507_20141.finite_isTotallyPadic_absLogHeight₁_lt`,
  `Papers.arxiv_2507_20141.liminf_absLogHeight₁_isTotallyPadic`, and
  `Papers.arxiv_2507_20141.liminf_absLogHeight₁_totallyPadicInt`: the lower bound and $\liminf$
  consequence for totally $p$-adic algebraic integers.
* `Papers.arxiv_2507_20141.multiPrimeFiberSummand`,
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_multiPrime_fiber_tsum`, and
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_multiPrime_literal_of_eq`: the fiber-corrected
  multi-prime corollary and its agreement with the literal statement when `inLocalFieldSet` agrees
  with `exactLocalFiber`.

## Source correspondence

* Section 1 (`p-adic.tex`, lines 133–135): definition of totally
  $p$-adic algebraic numbers.
* Section 1 (`p-adic.tex`, lines 201–223): Theorem
  `\ref{Main Theorem 3}` and the Remark on totally $p$-adic algebraic integers.
* Section 1 (`p-adic.tex`, lines 232–237): fiber-corrected
  Corollary `\ref{corollary 1}`.

## Formalization Notes

See `README.md#formalization-notes` for the fiber-counting discrepancy in the literal
statement of Corollary `\ref{corollary 1}`; `absLogHeight₁_ge_multiPrime_fiber_tsum` provides the
repaired inequality using `exactLocalFiber`, and `absLogHeight₁_ge_multiPrime_literal_of_eq`
recovers the literal formula when `inLocalFieldSet = exactLocalFiber` across all generated local
fields.
-/

public section
noncomputable section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2507_20141

section TotallyPadic

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]

private lemma map_conjugateSet_eq_aroots (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) {α : Kbar} (hα : IsAlgebraic ℚ α) :
    (conjugateSet α).val.map ip = (minpoly ℚ α).aroots (AlgebraicClosure ℚ_[p]) := by
  classical
  let R := AlgebraicClosure ℚ_[p]
  have hsplit : ((minpoly ℚ α).map (algebraMap ℚ R)).Splits := IsAlgClosed.splits _
  have hnd_Kbar : ((minpoly ℚ α).aroots Kbar).Nodup :=
    Polynomial.nodup_roots (minpoly.irreducible hα.isIntegral).separable.map
  have hnd_map : (((minpoly ℚ α).aroots Kbar).map ip).Nodup := hnd_Kbar.map ip.injective
  have hval : (conjugateSet α).val = (minpoly ℚ α).aroots Kbar := by
    rw [conjugateSet_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd_Kbar]
  rw [hval]
  refine Multiset.eq_of_le_of_card_le ?_ ?_
  · rw [Multiset.le_iff_subset hnd_map]
    intro r hr
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hr
    rw [Polynomial.mem_aroots] at hβ ⊢
    refine ⟨hβ.1, ?_⟩
    have h0 := congrArg ip hβ.2
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h0
    exact h0
  · rw [Multiset.card_map, ← Multiset.toFinset_card_of_nodup hnd_Kbar, ← conjugateSet_def,
      card_conjugateSet_eq_natDegree α, Polynomial.aroots_def, ← hsplit.natDegree_eq_card_roots,
      Polynomial.natDegree_map]

/-- An algebraic element `α : Kbar` is totally `p`-adic with respect to `ip` if and only if every
`ℚ`-algebra homomorphism from `ℚ⟮α⟯` into `AlgebraicClosure ℚ_[p]` maps `α` into `ℚ_[p]`. -/
theorem isTotallyPadic_iff_forall_algHom_adjoin (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) {α : Kbar} (hα : IsAlgebraic ℚ α) :
    IsTotallyPadic p ip α ↔
      ∀ σ : ℚ⟮α⟯ →ₐ[ℚ] AlgebraicClosure ℚ_[p],
        σ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ ∈
          (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) := by
  constructor
  · intro htp σ
    have haeval_sub :
        Polynomial.aeval (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯)
          (minpoly ℚ α) = 0 := by
      have h : (IntermediateField.val ℚ⟮α⟯)
          (Polynomial.aeval (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯)
            (minpoly ℚ α)) = (IntermediateField.val ℚ⟮α⟯) 0 := by
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        exact minpoly.aeval ℚ α
      exact (IntermediateField.val ℚ⟮α⟯).injective h
    have hroot :
        Polynomial.aeval (σ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩)
          (minpoly ℚ α) = 0 := by
      rw [Polynomial.aeval_algHom_apply, haeval_sub, map_zero]
    have hmem_aroots :
        σ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ ∈
          (minpoly ℚ α).aroots (AlgebraicClosure ℚ_[p]) :=
      Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hα.isIntegral, hroot⟩
    rw [← map_conjugateSet_eq_aroots p ip hα] at hmem_aroots
    obtain ⟨β, hβ, hβ_eq⟩ := Multiset.mem_map.mp hmem_aroots
    rw [← hβ_eq]
    exact htp β (Finset.mem_def.mpr hβ)
  · intro hσ β hβ
    let pb := IntermediateField.adjoin.powerBasis hα.isIntegral
    have hgen : pb.gen = ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :=
      IntermediateField.adjoin.powerBasis_gen hα.isIntegral
    have hmin_pb : minpoly ℚ pb.gen = minpoly ℚ α := by
      rw [hgen]
      exact IntermediateField.minpoly_eq ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    have hroot : Polynomial.aeval (ip β) (minpoly ℚ pb.gen) = 0 := by
      rw [hmin_pb, Polynomial.aeval_algHom_apply, aeval_minpoly_of_mem_conjugateSet hβ, map_zero]
    let σ : ℚ⟮α⟯ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := pb.lift (ip β) hroot
    have him : σ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = ip β := by
      rw [← hgen]
      exact pb.lift_gen (ip β) hroot
    rw [← him]
    exact hσ σ

/-- Assuming `Kbar` is algebraic over `ℚ`, an element `α : Kbar` is totally `p`-adic with respect
to `ip` if and only if every `ℚ`-algebra homomorphism `Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]` maps `α`
into `ℚ_[p]`. -/
theorem isTotallyPadic_iff_forall_algHom [Algebra.IsAlgebraic ℚ Kbar] (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) (α : Kbar) :
    IsTotallyPadic p ip α ↔
      ∀ σ : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p],
        σ α ∈ (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) := by
  have hα : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  rw [isTotallyPadic_iff_forall_algHom_adjoin p ip hα]
  constructor
  · intro hσ σ
    let τ : ℚ⟮α⟯ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := σ.comp ℚ⟮α⟯.val
    exact hσ τ
  · intro hσ τ
    let _ : Algebra ℚ⟮α⟯ (AlgebraicClosure ℚ_[p]) := τ.toRingHom.toAlgebra
    have _ : IsScalarTower ℚ ℚ⟮α⟯ (AlgebraicClosure ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (τ.commutes x).symm
    have _ : Algebra.IsAlgebraic ℚ⟮α⟯ Kbar := Algebra.IsAlgebraic.tower_top (K := ℚ) ℚ⟮α⟯
    let ext : Kbar →ₐ[ℚ⟮α⟯] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
    let σ : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p] := ext.restrictScalars ℚ
    have him : σ α = τ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ := by
      change ext (algebraMap ℚ⟮α⟯ Kbar ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩) = _
      exact ext.commutes ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    rw [← him]
    exact hσ σ

/-- The property `IsTotallyPadic p ip α` is independent of the chosen embedding
`ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]`. -/
theorem isTotallyPadic_invariant_ip (p : ℕ) [Fact p.Prime]
    (ip₁ ip₂ : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) (α : Kbar) :
    IsTotallyPadic p ip₁ α ↔ IsTotallyPadic p ip₂ α := by
  by_cases hα : IsAlgebraic ℚ α
  · rw [isTotallyPadic_iff_forall_algHom_adjoin p ip₁ hα,
      isTotallyPadic_iff_forall_algHom_adjoin p ip₂ hα]
  · have hempty : conjugateSet α = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun β hβ ↦
        hα ((mem_conjugateSet_iff α β).mp hβ).1
    rw [isTotallyPadic_def, isTotallyPadic_def, hempty]
    simp

/-- An algebraic element `α : Kbar` (assuming `[Algebra.IsAlgebraic ℚ Kbar]`) is totally `p`-adic
with respect to `ip` if and only if every `ℚ`-algebra homomorphism `Kbar →ₐ[ℚ] ℂ_[p]` maps `α`
into the image of `ℚ_[p]` inside `ℂ_[p]`. -/
theorem isTotallyPadic_iff_forall_algHom_padicComplex [Algebra.IsAlgebraic ℚ Kbar]
    (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) (α : Kbar) :
    IsTotallyPadic p ip α ↔
      ∀ σ : Kbar →ₐ[ℚ] ℂ_[p], σ α ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  let emb : AlgebraicClosure ℚ_[p] →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p]
  let ι : AlgebraicClosure ℚ_[p] →ₐ[ℚ] ℂ_[p] :=
    { emb with
      commutes' := fun q ↦ by
        change emb (algebraMap ℚ (PadicAlgCl p) q) = algebraMap ℚ ℂ_[p] q
        rw [eq_ratCast, eq_ratCast, map_ratCast] }
  have hemb_inj : Function.Injective emb := emb.injective
  constructor
  · intro htp σ
    have hα : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
    have hsplit : ((minpoly ℚ α).map (algebraMap ℚ (AlgebraicClosure ℚ_[p]))).Splits :=
      IsAlgClosed.splits _
    have hprod := hsplit.eq_prod_roots_of_monic ((minpoly.monic hα.isIntegral).map _)
    have hmap : ((minpoly ℚ α).map (algebraMap ℚ ℂ_[p])) =
        (((minpoly ℚ α).aroots (AlgebraicClosure ℚ_[p])).map fun r ↦
          Polynomial.X - Polynomial.C (emb r)).prod := by
      have hcomp : emb.comp (algebraMap ℚ (AlgebraicClosure ℚ_[p])) = algebraMap ℚ ℂ_[p] :=
        RingHom.ext fun q ↦ ι.commutes q
      have h1 := congrArg (Polynomial.map emb) hprod
      rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at h1
      simpa [Function.comp_def, Polynomial.aroots_def] using h1
    have hrootC : Polynomial.eval (σ α) ((minpoly ℚ α).map (algebraMap ℚ ℂ_[p])) = 0 := by
      rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval ℚ α,
        map_zero]
    rw [hmap, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hrootC
    obtain ⟨p₀, hp₀, hp₀_zero⟩ := Multiset.mem_map.mp hrootC
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp₀
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp₀_zero
    rw [← map_conjugateSet_eq_aroots p ip hα] at hr
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (htp β (Finset.mem_def.mpr hβ))
    refine ⟨q, ?_⟩
    rw [hp₀_zero, ← hq]
    exact (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] q).symm
  · intro hσ
    rw [isTotallyPadic_iff_forall_algHom p ip]
    intro τ
    obtain ⟨q, hq⟩ := hσ (ι.comp τ)
    refine IntermediateField.mem_bot.mpr ⟨q, hemb_inj ?_⟩
    change ι (algebraMap ℚ_[p] (PadicAlgCl p) q) = ι (τ α)
    rw [show ι (algebraMap ℚ_[p] (PadicAlgCl p) q) = algebraMap ℚ_[p] ℂ_[p] q from
      (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] q).symm]
    exact hq

end TotallyPadic

section MultiPrimeTheorem

private def primeRange (N : ℕ) : Finset Nat.Primes :=
  (Finset.range N).subtype Nat.Prime

private lemma not_mem_primeRange {N : ℕ} {p : Nat.Primes} (hp : p ∉ primeRange N) :
    N ≤ (p : ℕ) := by
  have h : (⟨(p : ℕ), p.2⟩ : {n : ℕ // n.Prime}) ∉
      (Finset.range N).subtype Nat.Prime := hp
  rw [Finset.mem_subtype, Finset.mem_range, not_lt] at h
  exact h

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]

omit [IsAlgClosed Kbar] in
/-- The local contribution at prime `p` in the multi-prime height lower bound. -/
def multiPrimeSummand
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) (p : Nat.Primes) : ℝ :=
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  max 0
    (1 / (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
        (localRamificationIndex (p : ℕ) K.1 : ℝ) * (localResidueCard (p : ℕ) K.1 : ℝ)) -
      (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
        (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
          ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) /
            (localRamificationIndex (p : ℕ) K.1 : ℝ))) *
    Real.log ((p : ℕ) : ℝ)

omit [IsAlgClosed Kbar] in
/-- Unfolding lemma for `multiPrimeSummand`. -/
theorem multiPrimeSummand_def
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) (p : Nat.Primes) :
    multiPrimeSummand ip α p =
      (have : Fact (p : ℕ).Prime := ⟨p.2⟩
      max 0
        (1 / (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
            let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
            (localRamificationIndex (p : ℕ) K.1 : ℝ) * (localResidueCard (p : ℕ) K.1 : ℝ)) -
          (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
            (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
              let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
              ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) /
                (localRamificationIndex (p : ℕ) K.1 : ℝ))) *
        Real.log ((p : ℕ) : ℝ)) := by
  unfold multiPrimeSummand
  rfl

omit [IsAlgClosed Kbar] in
private lemma multiPrimeSummand_eq_div_natDegree_sq
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (p : Nat.Primes) :
    multiPrimeSummand ip α p =
      (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
        (let _ : Fact (p : ℕ).Prime := ⟨p.2⟩
         max 0 (((minpoly ℚ α).natDegree : ℝ) ^ 2 /
             (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
               let _ :=
                 finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
               (localRamificationIndex (p : ℕ) K.1 : ℝ) * (localResidueCard (p : ℕ) K.1 : ℝ)) -
           (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
             let _ :=
               finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
             ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) /
               (localRamificationIndex (p : ℕ) K.1 : ℝ))) * Real.log ((p : ℕ) : ℝ)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hd_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) :=
    Nat.cast_pos.mpr (minpoly.natDegree_pos hα.isIntegral)
  have hd2_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) ^ 2 := sq_pos_of_pos hd_pos
  have hrew : ∀ A B : ℝ,
      (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
          (((minpoly ℚ α).natDegree : ℝ) ^ 2 / A - B) =
        1 / A - (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) * B := fun A B ↦ by
    field_simp [hd2_pos.ne']
  rw [multiPrimeSummand_def]
  dsimp only
  rw [← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_zero, hrew]

/-- For an algebraic element `α` of degree `d`, `multiPrimeSummand ip α p` vanishes whenever
`d ^ 2 ≤ p.1`. -/
theorem multiPrimeSummand_eq_zero_of_natDegree_sq_le
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) {p : Nat.Primes}
    (hp_ge : (minpoly ℚ α).natDegree ^ 2 ≤ (p : ℕ)) :
    multiPrimeSummand ip α p = 0 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [multiPrimeSummand_eq_div_natDegree_sq ip hα p]
  have h0 := multiPrime_summand_eq_zero_of_natDegree_sq_le (p : ℕ) (ip (p : ℕ)) hα hp_ge
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
  dsimp only
  exact h0

/-- The family `multiPrimeSummand ip α` over all primes `p : Nat.Primes` is summable for every
algebraic element `α : Kbar`. -/
theorem summable_multiPrimeSummand
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    Summable (multiPrimeSummand ip α) := by
  refine summable_of_ne_finset_zero (s := primeRange ((minpoly ℚ α).natDegree ^ 2)) ?_
  intro p hp
  exact multiPrimeSummand_eq_zero_of_natDegree_sq_le ip hα (not_mem_primeRange hp)

/-- Multi-prime height lower bound summed over any finite set of primes `P : Finset Nat.Primes`
for an algebraic integer `α`. -/
theorem absLogHeight₁_ge_multiPrime (P : Finset Nat.Primes)
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    (1 / 2 : ℝ) * ∑ p ∈ P, multiPrimeSummand ip α p -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  classical
  let P₀ : Finset ℕ := P.image Subtype.val
  have hP₀ : ∀ q ∈ P₀, q.Prime := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact p.2
  have hsum_eq :
      ∑ p ∈ P, multiPrimeSummand ip α p =
        (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
          ∑ q ∈ P₀.attach,
            (let _ : Fact q.1.Prime := ⟨hP₀ q.1 q.2⟩
             max 0 (((minpoly ℚ α).natDegree : ℝ) ^ 2 /
                 (∑ K ∈ (generatedLocalFields q.1 (ip q.1) α).attach,
                   let _ := finiteDimensional_of_mem_generatedLocalFields q.1 (ip q.1) K.1 K.2
                   (localRamificationIndex q.1 K.1 : ℝ) * (localResidueCard q.1 K.1 : ℝ)) -
               (∑ K ∈ (generatedLocalFields q.1 (ip q.1) α).attach,
                 let _ := finiteDimensional_of_mem_generatedLocalFields q.1 (ip q.1) K.1 K.2
                 ((inLocalFieldSet q.1 (ip q.1) K.1 α).card : ℝ) /
                   (localRamificationIndex q.1 K.1 : ℝ))) * Real.log (q.1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p hp ↦ ⟨(p : ℕ), Finset.mem_image_of_mem _ hp⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Nat.Primes.coe_nat_injective
        (congrArg (Subtype.val : {q // q ∈ P₀} → ℕ) h))
      (fun q _ ↦ by
        obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp q.2
        exact ⟨p, hp, Subtype.ext hpeq⟩)
      (fun p _ ↦ multiPrimeSummand_eq_div_natDegree_sq ip hα p)
  have hlog_discr := log_abs_discr_primitiveMinpoly_ge_multi P₀ hP₀ ip hα hα_int
  have hheight := absLogHeight₁_ge_of_discr hα
  have hsum_le :
      ∑ p ∈ P, multiPrimeSummand ip α p ≤
        Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
          ((minpoly ℚ α).natDegree : ℝ) ^ 2 := by
    rw [hsum_eq, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_discr (sq_nonneg _)
  have hring :
      (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
          ((minpoly ℚ α).natDegree : ℝ) ^ 2 -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) / 2 =
        (1 / 2 : ℝ) * (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
            ((minpoly ℚ α).natDegree : ℝ) ^ 2) -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
    ring
  linarith [hheight, hsum_le, hring]

/-- Multi-prime height lower bound summed over all primes `p : Nat.Primes` for an algebraic
integer `α`. -/
theorem absLogHeight₁_ge_multiPrime_tsum
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    (1 / 2 : ℝ) * ∑' p : Nat.Primes, multiPrimeSummand ip α p -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  let S : Finset Nat.Primes := primeRange ((minpoly ℚ α).natDegree ^ 2)
  have hsupp : ∀ p ∉ S, multiPrimeSummand ip α p = 0 := fun p hp ↦
    multiPrimeSummand_eq_zero_of_natDegree_sq_le ip hα (not_mem_primeRange hp)
  rw [tsum_eq_sum hsupp]
  exact absLogHeight₁_ge_multiPrime S ip hα hα_int

end MultiPrimeTheorem

section TotallyPadicRemark

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]

/-- The bottom local field `ℚ_[p]` has degree `1` over `ℚ_[p]`. -/
theorem localDegree_bot (p : ℕ) [Fact p.Prime] :
    localDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  rw [localDegree_def, IntermediateField.finrank_bot]

/-- The bottom local field `ℚ_[p]` has ramification index `1` over `ℚ_[p]`. -/
theorem localRamificationIndex_bot (p : ℕ) [Fact p.Prime] :
    localRamificationIndex p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  have hef := localRamificationIndex_mul_localInertiaDegree p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  rw [localDegree_bot] at hef
  have he := localRamificationIndex_pos p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  have hf := localInertiaDegree_pos p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  nlinarith

/-- The bottom local field `ℚ_[p]` has inertia degree `1` over `ℚ_[p]`. -/
theorem localInertiaDegree_bot (p : ℕ) [Fact p.Prime] :
    localInertiaDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  have hef := localRamificationIndex_mul_localInertiaDegree p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  rw [localDegree_bot] at hef
  have he := localRamificationIndex_pos p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  have hf := localInertiaDegree_pos p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  nlinarith

/-- The bottom local field `ℚ_[p]` has residue field cardinality `p`. -/
theorem localResidueCard_bot (p : ℕ) [Fact p.Prime] :
    localResidueCard p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = p := by
  rw [localResidueCard_def, localInertiaDegree_bot, pow_one]

omit [IsAlgClosed Kbar] in
/-- For a totally `p`-adic element `α`, all Galois conjugates of `α` lie in `⊥`. -/
theorem inLocalFieldSet_bot_of_isTotallyPadic (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) {α : Kbar} (htp : IsTotallyPadic p ip α) :
    inLocalFieldSet p ip (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) α =
      conjugateSet α := by
  ext β
  simp only [mem_inLocalFieldSet_iff, and_iff_left_iff_imp]
  exact htp β

private lemma sum_attach_eq_singleton {α : Type*} {s : Finset α} {a : α}
    (hs : s = {a}) (f : ∀ x, x ∈ s → ℝ) :
    ∑ x ∈ s.attach, f x.1 x.2 = f a (hs ▸ Finset.mem_singleton_self a) := by
  subst hs
  have hsub : ({a} : Finset α).attach = {⟨a, Finset.mem_singleton_self a⟩} := by
    ext ⟨x, hx⟩
    simp [Finset.mem_singleton.mp hx]
  rw [hsub, Finset.sum_singleton]

/-- Lower bound on the absolute logarithmic Weil height of a totally `p`-adic algebraic integer:
`(log p / (2 * p)) * max 0 (1 - p / d) - log d / (2 * d) ≤ h(α)`. -/
theorem absLogHeight₁_ge_of_isTotallyPadic (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α)
    (htp : IsTotallyPadic p ip α) :
    (Real.log (p : ℝ) / (2 * (p : ℝ))) *
          max 0 (1 - (p : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  classical
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hval := padicValInt_discr_primitiveMinpoly_ge_multi p ip hα hα_int
  have hQ : generatedLocalFields p ip α = {⊥} := generatedLocalFields_of_isTotallyPadic p ip hα htp
  have hin : (inLocalFieldSet p ip ⊥ α).card = d := by
    rw [inLocalFieldSet_bot_of_isTotallyPadic p ip htp, card_conjugateSet_eq_natDegree α]
  have hden :
      (∑ K ∈ (generatedLocalFields p ip α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) = (p : ℝ) := by
    rw [sum_attach_eq_singleton hQ (fun K hK ↦
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K hK
      (localRamificationIndex p K : ℝ) * (localResidueCard p K : ℝ))]
    dsimp only
    rw [localRamificationIndex_bot, localResidueCard_bot]
    simp
  have hnum :
      (∑ K ∈ (generatedLocalFields p ip α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) =
        (d : ℝ) := by
    rw [sum_attach_eq_singleton hQ (fun K hK ↦
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K hK
      ((inLocalFieldSet p ip K α).card : ℝ) / (localRamificationIndex p K : ℝ))]
    dsimp only
    rw [hin, localRamificationIndex_bot]
    simp
  dsimp only at hval
  rw [hden, hnum] at hval
  have hmax : max 0 ((d : ℝ) ^ 2 / (p : ℝ) - (d : ℝ)) ≤
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) :=
    max_le (Nat.cast_nonneg _) hval
  have hlog_discr : max 0 ((d : ℝ) ^ 2 / (p : ℝ) - (d : ℝ)) * Real.log (p : ℝ) ≤
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| :=
    (mul_le_mul_of_nonneg_right hmax hlogp).trans
      (padicValInt_mul_log_le_log_abs p (discr_primitiveMinpoly_ne_zero hα))
  have hfactor :
      max 0 ((d : ℝ) ^ 2 / (p : ℝ) - (d : ℝ)) =
        ((d : ℝ) ^ 2 / (p : ℝ)) * max 0 (1 - (p : ℝ) / (d : ℝ)) := by
    have hrew :
        (d : ℝ) ^ 2 / (p : ℝ) - (d : ℝ) = ((d : ℝ) ^ 2 / (p : ℝ)) * (1 - (p : ℝ) / (d : ℝ)) := by
      field_simp [hp_pos.ne', hd_pos.ne']
    rw [hrew, mul_max_of_nonneg _ _ (by positivity)]
    simp
  rw [hfactor] at hlog_discr
  have hheight := absLogHeight₁_ge_of_discr hα
  have hdiv :
      (Real.log (p : ℝ) / (2 * (p : ℝ))) * max 0 (1 - (p : ℝ) / (d : ℝ)) ≤
        (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (d : ℝ) ^ 2) / 2 := by
    have h1 := div_le_div_of_nonneg_right hlog_discr (sq_nonneg (d : ℝ))
    have h2 :
        (((d : ℝ) ^ 2 / (p : ℝ)) * max 0 (1 - (p : ℝ) / (d : ℝ)) * Real.log (p : ℝ)) /
            (d : ℝ) ^ 2 / 2 =
          (Real.log (p : ℝ) / (2 * (p : ℝ))) * max 0 (1 - (p : ℝ) / (d : ℝ)) := by
      field_simp [hd_pos.ne', hp_pos.ne']
    linarith
  have hring :
      (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (d : ℝ) ^ 2 -
          Real.log (d : ℝ) / (d : ℝ)) / 2 =
        (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| / (d : ℝ) ^ 2) / 2 -
          Real.log (d : ℝ) / (2 * (d : ℝ)) := by
    ring
  change (Real.log (p : ℝ) / (2 * (p : ℝ))) * max 0 (1 - (p : ℝ) / (d : ℝ)) -
      Real.log (d : ℝ) / (2 * (d : ℝ)) ≤ NumberField.absLogHeight₁ α
  linarith [hheight, hdiv, hring]

/-- By Northcott's theorem, for every `ε > 0`, only finitely many nonzero totally `p`-adic
algebraic integers satisfy `h(α) < log p / (2 * p) - ε`. -/
theorem finite_isTotallyPadic_absLogHeight₁_lt (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) {ε : ℝ} (hε : 0 < ε) :
    {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α ∧
      NumberField.absLogHeight₁ α < Real.log (p : ℝ) / (2 * (p : ℝ)) - ε}.Finite := by
  let B : ℝ := Real.log (p : ℝ) / 2 + 1
  let D : ℕ := Nat.ceil ((B / ε) ^ 2)
  refine (northcott_finite D (Real.log (p : ℝ) / (2 * (p : ℝ)) - ε)).subset ?_
  rintro α ⟨_, hα, hα_int, htp, hlt⟩
  refine ⟨hα, ?_, hlt.le⟩
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hdR_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hbound := absLogHeight₁_ge_of_isTotallyPadic p ip hα hα_int htp
  have hdrop_max :
      (Real.log (p : ℝ) / (2 * (p : ℝ))) * (1 - (p : ℝ) / (d : ℝ)) -
          Real.log (d : ℝ) / (2 * (d : ℝ)) ≤
        (Real.log (p : ℝ) / (2 * (p : ℝ))) * max 0 (1 - (p : ℝ) / (d : ℝ)) -
          Real.log (d : ℝ) / (2 * (d : ℝ)) := by
    gcongr
    exact le_max_right _ _
  have hcombine :
      Real.log (p : ℝ) / (2 * (p : ℝ)) -
          (Real.log (p : ℝ) + Real.log (d : ℝ)) / (2 * (d : ℝ)) <
        Real.log (p : ℝ) / (2 * (p : ℝ)) - ε := by
    have hrew :
        (Real.log (p : ℝ) / (2 * (p : ℝ))) * (1 - (p : ℝ) / (d : ℝ)) -
            Real.log (d : ℝ) / (2 * (d : ℝ)) =
          Real.log (p : ℝ) / (2 * (p : ℝ)) -
            (Real.log (p : ℝ) + Real.log (d : ℝ)) / (2 * (d : ℝ)) := by
      field_simp [hp_pos.ne', hdR_pos.ne']
      ring
    linarith
  have heps_lt : ε < (Real.log (p : ℝ) + Real.log (d : ℝ)) / (2 * (d : ℝ)) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR_pos
  have hlogd_le : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    have hsq : (d : ℝ) = Real.sqrt (d : ℝ) ^ 2 := (Real.sq_sqrt hdR_pos.le).symm
    have hlog_sub : Real.log (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    calc Real.log (d : ℝ) = Real.log (Real.sqrt (d : ℝ) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt (d : ℝ)) := Real.log_pow _ _
      _ ≤ 2 * (Real.sqrt (d : ℝ) - 1) := by linarith
      _ ≤ 2 * Real.sqrt (d : ℝ) := by linarith
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hdR_ge_one
    nlinarith [Real.sq_sqrt hdR_pos.le]
  have hupper : (Real.log (p : ℝ) + Real.log (d : ℝ)) / (2 * (d : ℝ)) ≤ B / Real.sqrt (d : ℝ) := by
    have hlogp_div :
        Real.log (p : ℝ) / (2 * (d : ℝ)) ≤ (Real.log (p : ℝ) / 2) / Real.sqrt (d : ℝ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_d
    have hlogd_div : Real.log (d : ℝ) / (2 * (d : ℝ)) ≤ 1 / Real.sqrt (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hdR_pos.le
      nlinarith
    have hsum :
        (Real.log (p : ℝ) + Real.log (d : ℝ)) / (2 * (d : ℝ)) =
          Real.log (p : ℝ) / (2 * (d : ℝ)) + Real.log (d : ℝ) / (2 * (d : ℝ)) := add_div _ _ _
    rw [hsum]
    calc Real.log (p : ℝ) / (2 * (d : ℝ)) + Real.log (d : ℝ) / (2 * (d : ℝ))
        ≤ (Real.log (p : ℝ) / 2) / Real.sqrt (d : ℝ) + 1 / Real.sqrt (d : ℝ) :=
          add_le_add hlogp_div hlogd_div
      _ = B / Real.sqrt (d : ℝ) := by simp [B, add_div]
  have hsqrt_lt : Real.sqrt (d : ℝ) < B / ε := by
    have h1 : ε < B / Real.sqrt (d : ℝ) := heps_lt.trans_le hupper
    rw [lt_div_iff₀ hε, mul_comm, ← lt_div_iff₀ hsqrt_pos]
    exact h1
  have hd_lt : (d : ℝ) < (B / ε) ^ 2 := by
    calc (d : ℝ) = Real.sqrt (d : ℝ) ^ 2 := (Real.sq_sqrt hdR_pos.le).symm
      _ < (B / ε) ^ 2 := by nlinarith [hsqrt_pos, hsqrt_lt]
  exact Nat.cast_le.mp (hd_lt.le.trans (Nat.le_ceil _))

private def tpBoundedSeq (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.sqrt (1 + (p : ℝ) ^ 3 * tpBoundedSeq p n)

private lemma tpBoundedSeq_ge_one (p : ℕ) : ∀ n : ℕ, 1 ≤ tpBoundedSeq p n
  | 0 => le_rfl
  | n + 1 => by
    have ih := tpBoundedSeq_ge_one p n
    have hr_nonneg : 0 ≤ tpBoundedSeq p n := zero_le_one.trans ih
    rw [tpBoundedSeq]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (p : ℝ) ^ 3 * tpBoundedSeq p n) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) hr_nonneg))

private lemma tpBoundedSeq_lt_bound (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, tpBoundedSeq p n < ((p : ℝ) ^ 3 + Real.sqrt ((p : ℝ) ^ 6 + 4)) / 2 := by
  let C : ℝ := ((p : ℝ) ^ 3 + Real.sqrt ((p : ℝ) ^ 6 + 4)) / 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hC_sq : C ^ 2 = 1 + (p : ℝ) ^ 3 * C := by
    dsimp only [C]
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.sqrt ((p : ℝ) ^ 6 + 4) := Real.sqrt_nonneg _
    dsimp only [C]
    linarith [pow_pos hp_pos 3]
  intro n
  induction n with
  | zero =>
    change (1 : ℝ) < C
    have hsqrt : (p : ℝ) ^ 3 < Real.sqrt ((p : ℝ) ^ 6 + 4) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [pow_pos hp_pos 3]
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    dsimp only [C]
    linarith
  | succ n ih =>
    rw [tpBoundedSeq, Real.sqrt_lt' hC_pos, hC_sq]
    have hlt : 1 + (p : ℝ) ^ 3 * tpBoundedSeq p n < 1 + (p : ℝ) ^ 3 * C := by
      gcongr
    exact hlt

private lemma tpBoundedSeq_strictMono (p : ℕ) [Fact p.Prime] : StrictMono (tpBoundedSeq p) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  let r := tpBoundedSeq p n
  let C : ℝ := ((p : ℝ) ^ 3 + Real.sqrt ((p : ℝ) ^ 6 + 4)) / 2
  let C' : ℝ := ((p : ℝ) ^ 3 - Real.sqrt ((p : ℝ) ^ 6 + 4)) / 2
  have hr_ge : 1 ≤ r := tpBoundedSeq_ge_one p n
  have hr_lt : r < C := tpBoundedSeq_lt_bound p n
  have hC'_neg : C' < 0 := by
    have hlt : (p : ℝ) ^ 3 < Real.sqrt ((p : ℝ) ^ 6 + 4) := by
      rw [Real.lt_sqrt (by positivity)]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      nlinarith
    dsimp only [C']
    linarith
  have hquad : r ^ 2 - (p : ℝ) ^ 3 * r - 1 = (r - C) * (r - C') := by
    dsimp only [C, C']
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hneg : r ^ 2 - (p : ℝ) ^ 3 * r - 1 < 0 := by
    rw [hquad]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hr_lt) (by linarith)
  have hr_sq : r ^ 2 < 1 + (p : ℝ) ^ 3 * r := by linarith
  have hr_nonneg : 0 ≤ r := zero_le_one.trans hr_ge
  have hnext_sq : tpBoundedSeq p (n + 1) ^ 2 = 1 + (p : ℝ) ^ 3 * r := by
    rw [tpBoundedSeq, Real.sq_sqrt (by positivity)]
  nlinarith [tpBoundedSeq_ge_one p (n + 1)]

private lemma tpBoundedSeq_isIntegral (p : ℕ) : ∀ n : ℕ, IsIntegral ℤ (tpBoundedSeq p n)
  | 0 => isIntegral_one
  | n + 1 => by
    have ih := tpBoundedSeq_isIntegral p n
    have hr_nonneg : 0 ≤ tpBoundedSeq p n := zero_le_one.trans (tpBoundedSeq_ge_one p n)
    have hsq : tpBoundedSeq p (n + 1) ^ 2 = 1 + (p : ℝ) ^ 3 * tpBoundedSeq p n := by
      rw [tpBoundedSeq, Real.sq_sqrt (by positivity)]
    have hpoly : IsIntegral ℤ (1 + (p : ℝ) ^ 3 * tpBoundedSeq p n) :=
      isIntegral_one.add ((isIntegral_natCast p).pow 3 |>.mul ih)
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    simpa [hsq] using hpoly

private lemma padicInt_one_add_cube_mul_isSquare (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    IsSquare (1 + (p : ℤ_[p]) ^ 3 * z) := by
  let w : ℤ_[p] := 1 + (p : ℤ_[p]) ^ 3 * z
  let F : ℤ_[p][X] := Polynomial.X ^ 2 - Polynomial.C w
  have hFa : F.aeval (1 : ℤ_[p]) = -((p : ℤ_[p]) ^ 3 * z) := by
    simp [F, w]
  have hderiv : F.derivative.aeval (1 : ℤ_[p]) = 2 := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, map_mul,
      map_ofNat, mul_one, Nat.cast_ofNat]
    norm_num
  have hnorm_Fa : ‖F.aeval (1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
    rw [hFa, norm_neg, norm_mul, norm_pow, PadicInt.norm_def]
    have hp_coe : ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      simp [Padic.norm_p]
    rw [hp_coe]
    have hle1 : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
    have hpow : ((p : ℝ)⁻¹) ^ 3 = (p : ℝ) ^ (-3 : ℤ) := by
      rw [zpow_neg, inv_pow]
      norm_cast
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hnorm_lt : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hderiv]
    by_cases hp2 : p = 2
    · subst hp2
      have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        change ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹
        exact Padic.norm_p
      rw [h2]
      refine hnorm_Fa.trans_lt ?_
      norm_num
    · have hcop : p.Coprime 2 :=
        (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
      have h2 : ‖(2 : ℤ_[p])‖ = 1 :=
        PadicInt.norm_natCast_eq_one_iff.mpr hcop
      rw [h2, one_pow]
      have hpow_lt : (p : ℝ) ^ (-3 : ℤ) < 1 := by
        rw [zpow_neg, inv_lt_one_iff₀]
        right
        norm_cast
        exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
      exact hnorm_Fa.trans_lt hpow_lt
  obtain ⟨u, hu, _⟩ := hensels_lemma hnorm_lt
  refine ⟨u, ?_⟩
  have h0 : u ^ 2 - w = 0 := by
    simpa [F] using hu
  have h1 : u ^ 2 = w := sub_eq_zero.mp h0
  rw [← sq]
  exact h1.symm

private lemma multiset_prod_map_le_pow {α : Type*} (s : Multiset α) (f : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ B) :
    (s.map f).prod ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha.2 hs (Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact (hf x (Multiset.mem_cons_of_mem hx)).1) hB

private lemma algHom_of_root_minpoly {R M : Type*} [Field R] [CharZero R]
    [Algebra.IsAlgebraic ℚ R] [Field M] [CharZero M] [IsAlgClosed M]
    (a : R) {z : M} (hz : Polynomial.aeval z (minpoly ℚ a) = 0) :
    ∃ σ : R →ₐ[ℚ] M, σ a = z := by
  have ha_alg : IsAlgebraic ℚ a := Algebra.IsAlgebraic.isAlgebraic a
  let pb := IntermediateField.adjoin.powerBasis ha_alg.isIntegral
  have hgen : pb.gen = ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩ :=
    IntermediateField.adjoin.powerBasis_gen ha_alg.isIntegral
  have hmin_pb : minpoly ℚ pb.gen = minpoly ℚ a := by
    rw [hgen]
    exact IntermediateField.minpoly_eq ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have hroot : Polynomial.aeval z (minpoly ℚ pb.gen) = 0 := by
    rw [hmin_pb]
    exact hz
  let τ : ℚ⟮a⟯ →ₐ[ℚ] M := pb.lift z hroot
  let _ : Algebra ℚ⟮a⟯ M := τ.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ ℚ⟮a⟯ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (τ.commutes r).symm
  have _ : Algebra.IsAlgebraic ℚ⟮a⟯ R := Algebra.IsAlgebraic.tower_top (K := ℚ) ℚ⟮a⟯
  let ext : R →ₐ[ℚ⟮a⟯] M := IsAlgClosed.lift
  let σ : R →ₐ[ℚ] M := ext.restrictScalars ℚ
  refine ⟨σ, ?_⟩
  have h1 : σ a = τ ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩ := by
    change ext (algebraMap ℚ⟮a⟯ R ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩) = _
    exact ext.commutes ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  rw [h1, ← hgen]
  exact pb.lift_gen z hroot

private lemma isCoboundedUnder_absLogHeight₁_isTotallyPadic (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.cofinite
      (fun α : {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α} ↦
        NumberField.absLogHeight₁ α.1) := by
  let A := _root_.algebraicClosure ℚ ℝ
  let ψ : A →ₐ[ℚ] Kbar := IsAlgClosed.lift
  let a : ℕ → A := fun n ↦ ⟨tpBoundedSeq p n,
    (mem_algebraicClosure_iff' (F := ℚ) (E := ℝ)).mpr
      (IsIntegral.tower_top (R := ℤ) (tpBoundedSeq_isIntegral p n))⟩
  let x : ℕ → Kbar := fun n ↦ ψ (a n)
  have hx_ne : ∀ n, x n ≠ 0 := by
    intro n h0
    have ha_ne : a n ≠ 0 := by
      intro ha0
      have hcoe : tpBoundedSeq p n = 0 := congrArg Subtype.val ha0
      linarith [tpBoundedSeq_ge_one p n]
    exact ha_ne (ψ.injective (by simpa [x] using h0))
  have ha_int : ∀ n, IsIntegral ℤ (a n) := by
    intro n
    have hsub : IsIntegral ℤ (algebraMap A ℝ (a n)) := tpBoundedSeq_isIntegral p n
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := A) (B := ℝ)).mp hsub
  have hx_int : ∀ n, IsIntegral ℤ (x n) := fun n ↦ (ha_int n).map ψ
  have hx_alg : ∀ n, IsAlgebraic ℚ (x n) := fun n ↦ (hx_int n).tower_top.isAlgebraic
  have ha_sq : ∀ n, a (n + 1) ^ 2 = 1 + (p : A) ^ 3 * a n := by
    intro n
    apply Subtype.ext
    change tpBoundedSeq p (n + 1) ^ 2 = 1 + (p : ℝ) ^ 3 * tpBoundedSeq p n
    have hr_nonneg : 0 ≤ tpBoundedSeq p n := zero_le_one.trans (tpBoundedSeq_ge_one p n)
    rw [tpBoundedSeq, Real.sq_sqrt (by positivity)]
  have ha_tp : ∀ n, ∀ σ : A →ₐ[ℚ] AlgebraicClosure ℚ_[p],
      σ (a n) ∈ (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) := by
    intro n σ
    induction n with
    | zero =>
      have ha0 : a 0 = 1 := Subtype.ext rfl
      rw [ha0, map_one]
      exact one_mem _
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      have hσ_int : IsIntegral ℤ (σ (a n)) := (ha_int n).map σ
      have hσ_alg : IsAlgebraic ℚ (σ (a n)) := hσ_int.tower_top.isAlgebraic
      have hval_nonneg : 0 ≤ padicValAlgCl p (σ (a n)) := by
        have hmin_eq : TauCeti.primitiveMinpoly (σ (a n)) = minpoly ℤ (σ (a n)) :=
          TauCeti.primitiveMinpoly_eq_minpoly_int hσ_int
        have hg := padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero p
          (AlgHom.id ℚ (AlgebraicClosure ℚ_[p])) hσ_alg
        have hlc : (TauCeti.primitiveMinpoly (σ (a n))).leadingCoeff = 1 := by
          rw [hmin_eq, (minpoly.monic hσ_int).leadingCoeff]
        simp only [hlc, Int.cast_one, padicValAlgCl_one, zero_add, AlgHom.coe_id, id_eq] at hg
        have hnonpos : ∀ γ ∈ conjugateSet (σ (a n)), min 0 (padicValAlgCl p γ) ≤ 0 := fun _ _ ↦
          min_le_left _ _
        have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hg (σ (a n))
          (self_mem_conjugateSet hσ_alg)
        exact min_eq_left_iff.mp hzero
      have hz_norm : ‖z‖ ≤ 1 := by
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
          have hnorm_eq : ‖algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z‖ = ‖z‖ := by
            rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap]
            change ((TauCeti.normalizedAbsoluteValue ℚ_[p] z : NNReal) : ℝ) = ‖z‖
            rw [Padic.normalizedAbsoluteValue_eq_nnnorm p]
            rfl
          have hlogp : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
          have hz' : 0 ≤ -Real.log ‖z‖ / Real.log (p : ℝ) := by
            have hdef := padicValAlgCl_def p (σ (a n))
            have hcoe : (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z) = σ (a n) := hz
            rw [← hcoe] at hdef
            rw [← hnorm_eq, ← hdef, hcoe]
            exact hval_nonneg
          have hlogz : Real.log ‖z‖ ≤ 0 := by
            have hneg : 0 ≤ -Real.log ‖z‖ := by
              rcases div_nonneg_iff.mp hz' with ⟨h, _⟩ | ⟨_, h⟩
              · exact h
              · linarith
            linarith
          exact (Real.log_nonpos_iff (norm_nonneg z)).mp hlogz
      let z_int : ℤ_[p] := Padic.lift z hz_norm
      obtain ⟨u, hu⟩ := padicInt_one_add_cube_mul_isSquare p z_int
      have hsq_qp : (u : ℚ_[p]) ^ 2 = 1 + (p : ℚ_[p]) ^ 3 * z := by
        have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
        rw [← sq] at h
        simpa [z_int] using h.symm
      have hsq_alg :
          (σ (a (n + 1))) ^ 2 =
            (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (u : ℚ_[p])) ^ 2 := by
        calc (σ (a (n + 1))) ^ 2 = σ (a (n + 1) ^ 2) := (map_pow _ _ _).symm
          _ = σ (1 + (p : A) ^ 3 * a n) := by rw [ha_sq]
          _ = 1 + (p : AlgebraicClosure ℚ_[p]) ^ 3 * σ (a n) := by simp
          _ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (1 + (p : ℚ_[p]) ^ 3 * z) := by
              rw [← hz]; simp
          _ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) ((u : ℚ_[p]) ^ 2) := by rw [← hsq_qp]
          _ = (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (u : ℚ_[p])) ^ 2 := by simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_alg with heq | heq
      · rw [heq]
        exact IntermediateField.algebraMap_mem _ _
      · rw [heq]
        exact neg_mem (IntermediateField.algebraMap_mem _ _)
  have hx_tp : ∀ n, IsTotallyPadic p ip (x n) := by
    intro n β hβ
    have hmin_eq : minpoly ℚ (x n) = minpoly ℚ (a n) :=
      minpoly.algHom_eq ψ ψ.injective (a n)
    have hroot : Polynomial.aeval (ip β) (minpoly ℚ (a n)) = 0 := by
      rw [← hmin_eq, Polynomial.aeval_algHom_apply, aeval_minpoly_of_mem_conjugateSet hβ, map_zero]
    obtain ⟨σ, hσ⟩ := algHom_of_root_minpoly (a n) hroot
    rw [← hσ]
    exact ha_tp n σ
  have ha_norm_le : ∀ n, ∀ τ : A →ₐ[ℚ] ℂ, ‖τ (a n)‖ ≤ (p : ℝ) ^ 3 + 1 := by
    intro n τ
    induction n with
    | zero =>
      have ha0 : a 0 = 1 := Subtype.ext rfl
      rw [ha0, map_one, norm_one]
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
      linarith
    | succ n ih =>
      have hsq : ‖τ (a (n + 1))‖ ^ 2 ≤ ((p : ℝ) ^ 3 + 1) ^ 2 := by
        calc ‖τ (a (n + 1))‖ ^ 2 = ‖τ (a (n + 1)) ^ 2‖ := (norm_pow _ 2).symm
          _ = ‖τ (a (n + 1) ^ 2)‖ := by rw [map_pow]
          _ = ‖τ (1 + (p : A) ^ 3 * a n)‖ := by rw [ha_sq]
          _ = ‖(1 : ℂ) + (p : ℂ) ^ 3 * τ (a n)‖ := by simp
          _ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ 3 * τ (a n)‖ := norm_add_le _ _
          _ = 1 + (p : ℝ) ^ 3 * ‖τ (a n)‖ := by simp [norm_pow]
          _ ≤ 1 + (p : ℝ) ^ 3 * ((p : ℝ) ^ 3 + 1) := by gcongr
          _ ≤ ((p : ℝ) ^ 3 + 1) ^ 2 := by nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) 3]
      have hpos_rhs : 0 ≤ (p : ℝ) ^ 3 + 1 := by positivity
      nlinarith [norm_nonneg (τ (a (n + 1)))]
  have hx_height : ∀ n, NumberField.absLogHeight₁ (x n) ≤ Real.log ((p : ℝ) ^ 3 + 1) := by
    intro n
    let d : ℕ := (minpoly ℚ (x n)).natDegree
    have hd_pos : 0 < d := minpoly.natDegree_pos (hx_alg n).isIntegral
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hroots_le :
        ∀ z ∈ (minpoly ℚ (x n)).aroots ℂ, 0 ≤ max 1 ‖z‖ ∧ max 1 ‖z‖ ≤ (p : ℝ) ^ 3 + 1 := by
      intro z hz
      have hmin_eq : minpoly ℚ (x n) = minpoly ℚ (a n) :=
        minpoly.algHom_eq ψ ψ.injective (a n)
      have hroot : Polynomial.aeval z (minpoly ℚ (a n)) = 0 := by
        rw [← hmin_eq]
        exact (Polynomial.mem_aroots.mp hz).2
      obtain ⟨τ, hτ⟩ := algHom_of_root_minpoly (a n) hroot
      have hz_le : ‖z‖ ≤ (p : ℝ) ^ 3 + 1 := by
        rw [← hτ]
        exact ha_norm_le n τ
      refine ⟨by positivity, max_le ?_ hz_le⟩
      have : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
      linarith
    have hcard : ((minpoly ℚ (x n)).aroots ℂ).card = d := by
      have hsplit : ((minpoly ℚ (x n)).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      rw [Polynomial.aroots_def, ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have hlc : (TauCeti.primitiveMinpoly (x n)).leadingCoeff = 1 := by
      rw [TauCeti.primitiveMinpoly_eq_minpoly_int (hx_int n)]
      exact (minpoly.monic (hx_int n)).leadingCoeff
    have hM_le : TauCeti.mahlerMeasure (x n) ≤ ((p : ℝ) ^ 3 + 1) ^ d := by
      rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod (x n), hlc, Int.cast_one, one_mul,
        ← hcard]
      exact multiset_prod_map_le_pow _ _ (by positivity) hroots_le
    have hM_pos : 0 < TauCeti.mahlerMeasure (x n) :=
      zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure (x n))
    have hlogM := Real.log_le_log hM_pos hM_le
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (x n), Real.log_pow] at hlogM
    have hdiv := div_le_div_of_nonneg_right hlogM hdR_pos.le
    rw [mul_div_cancel_left₀ _ hdR_pos.ne', mul_div_cancel_left₀ _ hdR_pos.ne'] at hdiv
    exact hdiv
  let S := {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α}
  let y : ℕ → S := fun n ↦ ⟨x n, hx_ne n, hx_alg n, hx_int n, hx_tp n⟩
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hcoe : x i = x j := congrArg Subtype.val hij
    have ha_eq : a i = a j := ψ.injective hcoe
    have hr_eq : tpBoundedSeq p i = tpBoundedSeq p j := congrArg Subtype.val ha_eq
    exact (tpBoundedSeq_strictMono p).injective hr_eq
  have hinf : ({α : S | NumberField.absLogHeight₁ α.1 ≤ Real.log ((p : ℝ) ^ 3 + 1)}).Infinite := by
    refine (Set.infinite_range_of_injective hy_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact hx_height n
  have hfreq : ∃ᶠ α : S in Filter.cofinite,
      NumberField.absLogHeight₁ α.1 ≤ Real.log ((p : ℝ) ^ 3 + 1) :=
    Filter.frequently_cofinite_iff_infinite.mpr hinf
  refine ⟨Real.log ((p : ℝ) ^ 3 + 1), fun b hb ↦ ?_⟩
  obtain ⟨α, hαb, hαB⟩ := ((Filter.eventually_map.mp hb).and_frequently hfreq).exists
  exact hαb.trans hαB

/-- For every prime `p`, `liminf_{α ∈ O_{ℚ^{tp}} \ {0}} h(α) ≥ log p / (2 * p)` with respect
to the cofinite filter. -/
theorem liminf_absLogHeight₁_isTotallyPadic (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Real.log (p : ℝ) / (2 * (p : ℝ)) ≤
      Filter.liminf
        (fun α : {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α} ↦
          NumberField.absLogHeight₁ α.1)
        Filter.cofinite := by
  let S := {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α}
  have hcob := isCoboundedUnder_absLogHeight₁_isTotallyPadic p ip
  refine le_of_forall_lt fun b hb ↦ ?_
  let b' : ℝ := (b + Real.log (p : ℝ) / (2 * (p : ℝ))) / 2
  have hbb' : b < b' := by dsimp only [b']; linarith
  have hb' : b' < Real.log (p : ℝ) / (2 * (p : ℝ)) := by dsimp only [b']; linarith
  let ε : ℝ := Real.log (p : ℝ) / (2 * (p : ℝ)) - b'
  have hε : 0 < ε := sub_pos.mpr hb'
  have hfin : {α : S | ¬ (b' ≤ NumberField.absLogHeight₁ α.1)}.Finite := by
    have hsub :
        {α : S | ¬ (b' ≤ NumberField.absLogHeight₁ α.1)} ⊆
          Subtype.val ⁻¹'
            {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α ∧
              NumberField.absLogHeight₁ α < Real.log (p : ℝ) / (2 * (p : ℝ)) - ε} := by
      rintro ⟨α, hα⟩ hnot
      have hlt : NumberField.absLogHeight₁ α < b' := not_le.mp hnot
      have hrew : Real.log (p : ℝ) / (2 * (p : ℝ)) - ε = b' := by
        simp [ε]
      exact ⟨hα.1, hα.2.1, hα.2.2.1, hα.2.2.2, hrew ▸ hlt⟩
    exact ((finite_isTotallyPadic_absLogHeight₁_lt p ip hε).preimage
      Subtype.coe_injective.injOn).subset hsub
  have hev : ∀ᶠ α : S in Filter.cofinite, b' ≤ NumberField.absLogHeight₁ α.1 :=
    Filter.eventually_cofinite.mpr hfin
  exact hbb'.trans_le (Filter.le_liminf_of_le hcob hev)

/-- For every prime `p`, `liminf_{α ∈ O_{ℚ^{tp}}} h(α) ≥ log p / (2 * p)` over the full ring
of integers of the maximal totally `p`-adic subfield (including `0` and roots of unity). -/
theorem liminf_absLogHeight₁_totallyPadicInt (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    Real.log (p : ℝ) / (2 * (p : ℝ)) ≤
      Filter.liminf
        (fun α : {α : Kbar | IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α} ↦
          NumberField.absLogHeight₁ α.1)
        Filter.cofinite := by
  let S₀ := {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α}
  let O := {α : Kbar | IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α}
  let emb : S₀ → O := fun α ↦ ⟨α.1, α.2.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : O → Kbar) h)
  have hcob₀ := isCoboundedUnder_absLogHeight₁_isTotallyPadic p ip
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.cofinite
      (fun α : O ↦ NumberField.absLogHeight₁ α.1) := by
    obtain ⟨B, hB⟩ := hcob₀
    refine ⟨B, fun b hb ↦ hB b ?_⟩
    exact Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hb).filter_mono hemb_inj.tendsto_cofinite)
  refine le_of_forall_lt fun b hb ↦ ?_
  let b' : ℝ := (b + Real.log (p : ℝ) / (2 * (p : ℝ))) / 2
  have hbb' : b < b' := by dsimp only [b']; linarith
  have hb' : b' < Real.log (p : ℝ) / (2 * (p : ℝ)) := by dsimp only [b']; linarith
  let ε : ℝ := Real.log (p : ℝ) / (2 * (p : ℝ)) - b'
  have hε : 0 < ε := sub_pos.mpr hb'
  have hfin : {α : O | ¬ (b' ≤ NumberField.absLogHeight₁ α.1)}.Finite := by
    let Tpos : Set O := Subtype.val ⁻¹'
      {α : Kbar | α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ IsTotallyPadic p ip α ∧
        NumberField.absLogHeight₁ α < Real.log (p : ℝ) / (2 * (p : ℝ)) - ε}
    have hTpos : Tpos.Finite :=
      (finite_isTotallyPadic_absLogHeight₁_lt p ip hε).preimage Subtype.coe_injective.injOn
    have hTzero : ({α : O | α.1 = 0}).Finite :=
      (Set.finite_singleton (0 : Kbar)).preimage Subtype.coe_injective.injOn
    refine (hTpos.union hTzero).subset ?_
    rintro ⟨α, hα⟩ hnot
    by_cases h0 : α = 0
    · exact Or.inr h0
    · refine Or.inl ?_
      have hlt : NumberField.absLogHeight₁ α < b' := not_le.mp hnot
      have hrew : Real.log (p : ℝ) / (2 * (p : ℝ)) - ε = b' := by simp [ε]
      exact ⟨h0, hα.1, hα.2.1, hα.2.2, hrew ▸ hlt⟩
  have hev : ∀ᶠ α : O in Filter.cofinite, b' ≤ NumberField.absLogHeight₁ α.1 :=
    Filter.eventually_cofinite.mpr hfin
  exact hbb'.trans_le (Filter.le_liminf_of_le hcob hev)

end TotallyPadicRemark

section FiberCorollary

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]

omit [IsAlgClosed Kbar] in
/-- The fiber-corrected local contribution at prime `p`. -/
def multiPrimeFiberSummand
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) (p : Nat.Primes) : ℝ :=
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  max 0
    ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
      ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
        (((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
          (localResidueCard (p : ℕ) K.1 : ℝ) -
          ((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
          (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) / (localDegree (p : ℕ) K.1 : ℝ)))

omit [IsAlgClosed Kbar] in
/-- Unfolding lemma for `multiPrimeFiberSummand`. -/
theorem multiPrimeFiberSummand_def
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) (p : Nat.Primes) :
    multiPrimeFiberSummand ip α p =
      (have : Fact (p : ℕ).Prime := ⟨p.2⟩
      max 0
        ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
          ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
            let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
            (((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
              (localResidueCard (p : ℕ) K.1 : ℝ) -
              ((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
              (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                (localDegree (p : ℕ) K.1 : ℝ)))) := by
  unfold multiPrimeFiberSummand
  rfl

omit [IsAlgClosed Kbar] in
private lemma multiPrimeFiberSummand_eq_div_natDegree_sq
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) (p : Nat.Primes) :
    multiPrimeFiberSummand ip α p =
      (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
        (let _ : Fact (p : ℕ).Prime := ⟨p.2⟩
         max 0 (∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
           let _ :=
             finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
           (((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
             (localResidueCard (p : ℕ) K.1 : ℝ) -
             ((exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) /
             (localRamificationIndex (p : ℕ) K.1 : ℝ)) * Real.log ((p : ℕ) : ℝ)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hlogp : 0 ≤ Real.log ((p : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
  rw [multiPrimeFiberSummand_def]
  dsimp only
  rw [max_mul_of_nonneg _ _ hlogp, zero_mul, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  refine congrArg (max 0) (congrArg _ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
  rw [log_localResidueCard_div_localDegree (p : ℕ) K.1]
  ring

/-- For an element `α` of degree `d`, `multiPrimeFiberSummand ip α p` vanishes whenever
`d ^ 2 ≤ p.1`. -/
theorem multiPrimeFiberSummand_eq_zero_of_natDegree_sq_le
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} {p : Nat.Primes}
    (hp_ge : (minpoly ℚ α).natDegree ^ 2 ≤ (p : ℕ)) :
    multiPrimeFiberSummand ip α p = 0 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [multiPrimeFiberSummand_def]
  dsimp only
  refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  refine Finset.sum_nonpos fun K _ ↦ ?_
  let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
  have hlogp_nonneg : 0 ≤ Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
      (localDegree (p : ℕ) K.1 : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (localResidueCard (p : ℕ) K.1 : ℝ) := by
      exact_mod_cast two_le_localResidueCard (p : ℕ) K.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  refine mul_nonpos_of_nonpos_of_nonneg ?_ hlogp_nonneg
  let m : ℕ := (exactLocalFiber (p : ℕ) (ip (p : ℕ)) K.1 α).card
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [m, hm0]
  · have hm_le_d : m ≤ (minpoly ℚ α).natDegree := by
      calc m ≤ (inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card :=
            card_exactLocalFiber_le_card_inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α
        _ ≤ (minpoly ℚ α).natDegree :=
            card_inLocalFieldSet_le (p : ℕ) (ip (p : ℕ)) K.1 α
    have hm_sq : m ^ 2 ≤ (p : ℕ) :=
      (Nat.pow_le_pow_left hm_le_d 2).trans hp_ge
    have hp_le_res : (p : ℕ) ≤ localResidueCard (p : ℕ) K.1 := by
      rw [localResidueCard_def]
      calc (p : ℕ) = (p : ℕ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℕ) ^ localInertiaDegree (p : ℕ) K.1 :=
            Nat.pow_le_pow_right p.2.pos (localInertiaDegree_pos (p : ℕ) K.1)
    have hres_pos : (0 : ℝ) < (localResidueCard (p : ℕ) K.1 : ℝ) := by
      have : 2 ≤ localResidueCard (p : ℕ) K.1 := two_le_localResidueCard (p : ℕ) K.1
      positivity
    have hdiv_le_one : (m : ℝ) ^ 2 / (localResidueCard (p : ℕ) K.1 : ℝ) ≤ 1 := by
      rw [div_le_one hres_pos]
      exact_mod_cast hm_sq.trans hp_le_res
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    exact sub_nonpos.mpr (hdiv_le_one.trans hm_ge_one)

/-- The family `multiPrimeFiberSummand ip α` over all primes `p : Nat.Primes` is summable for
every element `α : Kbar`. -/
theorem summable_multiPrimeFiberSummand
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (α : Kbar) :
    Summable (multiPrimeFiberSummand ip α) := by
  refine summable_of_ne_finset_zero (s := primeRange ((minpoly ℚ α).natDegree ^ 2)) ?_
  intro p hp
  exact multiPrimeFiberSummand_eq_zero_of_natDegree_sq_le ip (not_mem_primeRange hp)

/-- Fiber-corrected multi-prime height lower bound summed over any finite set of primes
`P : Finset Nat.Primes` for an algebraic integer `α`. -/
theorem absLogHeight₁_ge_multiPrime_fiber (P : Finset Nat.Primes)
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    (1 / 2 : ℝ) * ∑ p ∈ P, multiPrimeFiberSummand ip α p -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  classical
  let P₀ : Finset ℕ := P.image Subtype.val
  have hP₀ : ∀ q ∈ P₀, q.Prime := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact p.2
  have hsum_eq :
      ∑ p ∈ P, multiPrimeFiberSummand ip α p =
        (1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
          ∑ q ∈ P₀.attach,
            (let _ : Fact q.1.Prime := ⟨hP₀ q.1 q.2⟩
             max 0 (∑ K ∈ (generatedLocalFields q.1 (ip q.1) α).attach,
               let _ := finiteDimensional_of_mem_generatedLocalFields q.1 (ip q.1) K.1 K.2
               (((exactLocalFiber q.1 (ip q.1) K.1 α).card : ℝ) ^ 2 /
                 (localResidueCard q.1 K.1 : ℝ) -
                 ((exactLocalFiber q.1 (ip q.1) K.1 α).card : ℝ)) /
                 (localRamificationIndex q.1 K.1 : ℝ)) * Real.log (q.1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p hp ↦ ⟨(p : ℕ), Finset.mem_image_of_mem _ hp⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Nat.Primes.coe_nat_injective
        (congrArg (Subtype.val : {q // q ∈ P₀} → ℕ) h))
      (fun q _ ↦ by
        obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp q.2
        exact ⟨p, hp, Subtype.ext hpeq⟩)
      (fun p _ ↦ multiPrimeFiberSummand_eq_div_natDegree_sq ip α p)
  have hlog_discr := log_abs_discr_primitiveMinpoly_ge_multi_fiber P₀ hP₀ ip hα hα_int
  have hheight := absLogHeight₁_ge_of_discr hα
  have hsum_le :
      ∑ p ∈ P, multiPrimeFiberSummand ip α p ≤
        Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
          ((minpoly ℚ α).natDegree : ℝ) ^ 2 := by
    rw [hsum_eq, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_discr (sq_nonneg _)
  have hring :
      (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
          ((minpoly ℚ α).natDegree : ℝ) ^ 2 -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) / 2 =
        (1 / 2 : ℝ) * (Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| /
            ((minpoly ℚ α).natDegree : ℝ) ^ 2) -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) := by
    ring
  linarith [hheight, hsum_le, hring]

/-- Fiber-corrected multi-prime height lower bound summed over all primes `p : Nat.Primes` for
an algebraic integer `α`. -/
theorem absLogHeight₁_ge_multiPrime_fiber_tsum
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    (1 / 2 : ℝ) * ∑' p : Nat.Primes, multiPrimeFiberSummand ip α p -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  let S : Finset Nat.Primes := primeRange ((minpoly ℚ α).natDegree ^ 2)
  have hsupp : ∀ p ∉ S, multiPrimeFiberSummand ip α p = 0 := fun p hp ↦
    multiPrimeFiberSummand_eq_zero_of_natDegree_sq_le ip (not_mem_primeRange hp)
  rw [tsum_eq_sum hsupp]
  exact absLogHeight₁_ge_multiPrime_fiber S ip hα hα_int

/-- Whenever `inLocalFieldSet` coincides with `exactLocalFiber` on every local field generated by
conjugates of `α`, the literal `inLocalFieldSet` form of the multi-prime corollary holds. -/
theorem absLogHeight₁_ge_multiPrime_literal_of_eq
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α)
    (heq : ∀ (p : ℕ) [Fact p.Prime]
        (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])),
      K ∈ generatedLocalFields p (ip p) α →
        inLocalFieldSet p (ip p) K α = exactLocalFiber p (ip p) K α) :
    (1 / 2 : ℝ) * ∑' p : Nat.Primes,
        (have : Fact (p : ℕ).Prime := ⟨p.2⟩
         max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
           ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
             let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
             (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
               (localResidueCard (p : ℕ) K.1 : ℝ) -
               ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
               (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                 (localDegree (p : ℕ) K.1 : ℝ)))) -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ α := by
  have hcongr :
      (∑' p : Nat.Primes,
        (have : Fact (p : ℕ).Prime := ⟨p.2⟩
         max 0 ((1 / ((minpoly ℚ α).natDegree : ℝ) ^ 2) *
           ∑ K ∈ (generatedLocalFields (p : ℕ) (ip (p : ℕ)) α).attach,
             let _ := finiteDimensional_of_mem_generatedLocalFields (p : ℕ) (ip (p : ℕ)) K.1 K.2
             (((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ) ^ 2 /
               (localResidueCard (p : ℕ) K.1 : ℝ) -
               ((inLocalFieldSet (p : ℕ) (ip (p : ℕ)) K.1 α).card : ℝ)) *
               (Real.log (localResidueCard (p : ℕ) K.1 : ℝ) /
                 (localDegree (p : ℕ) K.1 : ℝ))))) =
      ∑' p : Nat.Primes, multiPrimeFiberSummand ip α p := by
    refine tsum_congr fun p ↦ ?_
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    rw [multiPrimeFiberSummand_def]
    dsimp only
    refine congrArg (max 0) (congrArg _ (Finset.sum_congr rfl fun K _ ↦ ?_))
    rw [heq (p : ℕ) K.1 K.2]
  rw [hcongr]
  exact absLogHeight₁_ge_multiPrime_fiber_tsum ip hα hα_int

end FiberCorollary

section NonVacuity

private lemma isIntegral_int_sqrtTwo (α : AlgebraicClosure ℚ) (hα : α ^ 2 = 2) :
    IsIntegral ℤ α := by
  refine ⟨Polynomial.X ^ 2 - 2, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  · simp [hα]

/-- Non-vacuity instantiation of the multi-prime, fiber-corrected, and totally `p`-adic height
bounds on concrete algebraic integers `(2 : AlgebraicClosure ℚ)` and a root of `X ^ 2 - 2`. -/
theorem nonvacuity_multiPrime_instantiation :
    ∃ (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (α : AlgebraicClosure ℚ),
      α ^ 2 = 2 ∧
      (1 / 2 : ℝ) * ∑' p : Nat.Primes, multiPrimeSummand ip (2 : AlgebraicClosure ℚ) p -
          Real.log ((minpoly ℚ (2 : AlgebraicClosure ℚ)).natDegree : ℝ) /
            (2 * ((minpoly ℚ (2 : AlgebraicClosure ℚ)).natDegree : ℝ)) ≤
        NumberField.absLogHeight₁ (2 : AlgebraicClosure ℚ) ∧
      (1 / 2 : ℝ) * ∑' p : Nat.Primes, multiPrimeSummand ip α p -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
        NumberField.absLogHeight₁ α ∧
      (1 / 2 : ℝ) * ∑' p : Nat.Primes, multiPrimeFiberSummand ip α p -
          Real.log ((minpoly ℚ α).natDegree : ℝ) / (2 * ((minpoly ℚ α).natDegree : ℝ)) ≤
        NumberField.absLogHeight₁ α ∧
      (Real.log (2 : ℝ) / (2 * (2 : ℝ))) *
            max 0 (1 - (2 : ℝ) / ((minpoly ℚ (2 : AlgebraicClosure ℚ)).natDegree : ℝ)) -
          Real.log ((minpoly ℚ (2 : AlgebraicClosure ℚ)).natDegree : ℝ) /
            (2 * ((minpoly ℚ (2 : AlgebraicClosure ℚ)).natDegree : ℝ)) ≤
        NumberField.absLogHeight₁ (2 : AlgebraicClosure ℚ) := by
  let ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    fun _ ↦ IsAlgClosed.lift
  have h2_alg : IsAlgebraic ℚ (2 : AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isAlgebraic 2
  have h2_int : IsIntegral ℤ (2 : AlgebraicClosure ℚ) := isIntegral_natCast 2
  have h2_tp : IsTotallyPadic 2 (ip 2) (2 : AlgebraicClosure ℚ) := by
    intro β hβ
    have hmin : minpoly ℚ β = minpoly ℚ (2 : AlgebraicClosure ℚ) :=
      minpoly_eq_of_mem_conjugateSet hβ
    have hroot : Polynomial.aeval β (Polynomial.X - Polynomial.C (2 : ℚ)) = 0 := by
      have hdvd :
          minpoly ℚ (2 : AlgebraicClosure ℚ) ∣ (Polynomial.X - Polynomial.C (2 : ℚ)) := by
        refine minpoly.dvd ℚ (2 : AlgebraicClosure ℚ) ?_
        simp
      rw [← hmin] at hdvd
      exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℚ β)
    have hβ_eq : β = 2 := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat,
        sub_eq_zero] at hroot
      exact hroot
    rw [hβ_eq, map_ofNat]
    exact natCast_mem _ 2
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (2 : AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) (2 : AlgebraicClosure ℚ)]
    norm_num
  obtain ⟨α, hα_root⟩ :=
    IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (2 : AlgebraicClosure ℚ)) hdeg
  have hα_sq : α ^ 2 = 2 := by
    have h : α ^ 2 - 2 = 0 := by simpa [Polynomial.IsRoot] using hα_root
    exact sub_eq_zero.mp h
  have hα_alg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have hα_int : IsIntegral ℤ α := isIntegral_int_sqrtTwo α hα_sq
  exact ⟨ip, α, hα_sq,
    absLogHeight₁_ge_multiPrime_tsum ip h2_alg h2_int,
    absLogHeight₁_ge_multiPrime_tsum ip hα_alg hα_int,
    absLogHeight₁_ge_multiPrime_fiber_tsum ip hα_alg hα_int,
    absLogHeight₁_ge_of_isTotallyPadic 2 (ip 2) h2_alg h2_int h2_tp⟩

end NonVacuity

end Papers.arxiv_2507_20141
