module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2501_00156.LaurentSystem

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring

/-!
# Torsion-Free Specialisation over a Polynomial Ring

PID torsion-free specialisation inequality and parameter-restriction infrastructure used in the
proof of vertical parameter monotonicity for vertically parametrised Laurent systems from
Section 2.2 of Oliver Daisey, Yue Ren, and Yuvraj Singh, *Embedding polynomial systems into
vertically parametrised families: A case study on ODEbase* (`arXiv:2501.00156v1`).

Given a field `L` and a torsion-free `L[X]`-module `M` whose generic fibre
`FractionRing L[X] ⊗[L[X]] M` is finite-dimensional over `FractionRing L[X]`, any `L`-linearly
independent family in the special fibre `M ⧸ (⟨X⟩ • ⊤)` lifts to an `L[X]`-linearly independent
family in `M`, yielding
`Module.finrank L (M ⧸ (⟨X⟩ • ⊤)) ≤ Module.finrank (FractionRing L[X]) (FractionRing L[X] ⊗ M)`.
Specialising to the incidence ring over `L = FractionRing (MvPolynomial (Fin m) K)` and the last
vertical parameter `X = aₘ` connects the generic root count after dropping the last column to the
generic root count before dropping it.

All proofs use standard Lean axioms only.

## Main declarations

- **PID torsion-free specialisation**:
  `finiteDimensional_quotient_span_X_of_fractionRing`,
  `finrank_quotient_span_X_le_finrank_fractionRing`.
- **Base-change and evaluation equivalences for Laurent quotients**:
  `tensorFracLaurEquiv`, `quotSpanXLaurEquiv`.
- **Single-parameter extraction `K[a₀,...,aₘ] → K(a₀,...,aₘ₋₁)[aₘ]`**:
  `toPolyFrac`, `toPolyFrac_injective`, `toPolyFrac_X_castSucc`, `toPolyFrac_X_last`,
  `toPolyFrac_rename_castSucc`, `mapToPolyFrac`, `noZeroSMulDivisors_quotient_mapToPolyFrac`,
  `finiteDimensional_and_finrank_fracPoly_quot`, `map_evalZero_verticalIdeal`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.2, Lemma 2.8 (`\label{lem:degree}`): algebraic torsion-free specialisation machinery
  underlying single-parameter drop monotonicity.
-/

public section

namespace Papers.arxiv_2501_00156

open Polynomial TensorProduct

/-! ### PID torsion-free specialisation inequality -/

section TorsionFreeSpecialisation

private lemma linearIndependent_poly_of_quotient_span_X {L M ι : Type*} [Field L] [Finite ι]
    [AddCommGroup M] [Module L M] [Module (Polynomial L) M] [IsScalarTower L (Polynomial L) M]
    [NoZeroSMulDivisors (Polynomial L) M] {v : ι → M}
    (hv : LinearIndependent L (fun i ↦ Submodule.Quotient.mk
      (p := Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)) (v i))) :
    LinearIndependent (Polynomial L) v := by
  classical
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff] at hv ⊢
  suffices H : ∀ (n : ℕ) (c : ι → Polynomial L), (∑ i, (c i).natDegree) = n →
      ∑ i, c i • v i = 0 → ∀ i, c i = 0 by
    exact fun c hc i ↦ H _ c rfl hc i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hdeg hsum
    let N₀ : Submodule (Polynomial L) M :=
      Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)
    have hcoeff0 : ∀ i, (c i).coeff 0 = 0 := by
      apply hv
      have hmk : N₀.mkQ (∑ i, c i • v i) = 0 := by
        rw [hsum, map_zero]
      rw [← hmk, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdecomp : c i = C ((c i).coeff 0) + X * (c i).divX := by
        rw [add_comm, X_mul_divX_add]
      have hXmem : (X * (c i).divX) • v i ∈ N₀ := by
        rw [mul_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) Submodule.mem_top
      have hC : C ((c i).coeff 0) • v i = ((c i).coeff 0) • v i := by
        rw [← Polynomial.algebraMap_eq, algebraMap_smul]
      calc ((c i).coeff 0) • Submodule.Quotient.mk (p := N₀) (v i)
        _ = Submodule.Quotient.mk (p := N₀) (((c i).coeff 0) • v i) := rfl
        _ = Submodule.Quotient.mk (p := N₀)
              (C ((c i).coeff 0) • v i + (X * (c i).divX) • v i) := by
          rw [hC, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N₀).mpr hXmem, add_zero]
        _ = N₀.mkQ (c i • v i) := by rw [← add_smul, ← hdecomp]; rfl
    have hc_eq : ∀ i, c i = X * (c i).divX := fun i ↦ by
      have h := X_mul_divX_add (c i)
      rw [hcoeff0 i, map_zero, add_zero] at h
      exact h.symm
    have hdiv_sum : ∑ i, (c i).divX • v i = 0 := by
      have hXsum : (X : Polynomial L) • ∑ i, (c i).divX • v i = 0 := by
        rw [Finset.smul_sum]; simpa [← mul_smul, ← hc_eq] using hsum
      exact (smul_eq_zero.mp hXsum).resolve_left Polynomial.X_ne_zero
    by_cases hall : ∀ i, c i = 0
    · exact hall
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hdiv_ne : (c i₀).divX ≠ 0 := fun h0 ↦ hi₀ (by rw [hc_eq i₀, h0, mul_zero])
      have hlt_i₀ : (c i₀).divX.natDegree < (c i₀).natDegree := by
        nth_rw 2 [hc_eq i₀]; rw [Polynomial.natDegree_X_mul hdiv_ne]; omega
      have hsum_lt : (∑ i, (c i).divX.natDegree) < n := by
        rw [← hdeg]
        exact Finset.sum_lt_sum (fun _ _ ↦ Polynomial.natDegree_divX_le)
          ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
      exact (hdiv_ne (ih _ hsum_lt (fun i ↦ (c i).divX) rfl hdiv_sum i₀)).elim

private lemma card_finset_le_finrank_fractionRing {L M ι : Type*} [Field L]
    [AddCommGroup M] [Module L M] [Module (Polynomial L) M] [IsScalarTower L (Polynomial L) M]
    [NoZeroSMulDivisors (Polynomial L) M]
    [FiniteDimensional (FractionRing (Polynomial L))
      (FractionRing (Polynomial L) ⊗[Polynomial L] M)]
    {v : ι → M}
    (hv : LinearIndependent L (fun i ↦ Submodule.Quotient.mk
      (p := Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)) (v i)))
    (s : Finset ι) :
    s.card ≤ Module.finrank (FractionRing (Polynomial L))
      (FractionRing (Polynomial L) ⊗[Polynomial L] M) := by
  have hv_s := hv.comp (Subtype.val : s → ι) Subtype.val_injective
  have hv_poly := linearIndependent_poly_of_quotient_span_X hv_s
  have hv_frac : LinearIndependent (FractionRing (Polynomial L))
      (fun x : s ↦ (1 : FractionRing (Polynomial L)) ⊗ₜ[Polynomial L] v x.1) :=
    Module.Flat.linearIndependent_one_tmul hv_poly
  simpa using hv_frac.fintype_card_le_finrank

/-- For a torsion-free `L[X]`-module `M` over a field `L`, finite-dimensionality of the generic
fiber `FractionRing L[X] ⊗[L[X]] M` implies finite-dimensionality of the special fiber
`M ⧸ (⟨X⟩ • ⊤)` over `L`. -/
theorem finiteDimensional_quotient_span_X_of_fractionRing {L M : Type*} [Field L]
    [AddCommGroup M] [Module L M] [Module (Polynomial L) M] [IsScalarTower L (Polynomial L) M]
    [NoZeroSMulDivisors (Polynomial L) M]
    [FiniteDimensional (FractionRing (Polynomial L))
      (FractionRing (Polynomial L) ⊗[Polynomial L] M)] :
    FiniteDimensional L
      (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M))) := by
  let N₀ : Submodule (Polynomial L) M :=
    Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)
  let b := Module.Basis.ofVectorSpace L (M ⧸ N₀)
  let v : Module.Basis.ofVectorSpaceIndex L (M ⧸ N₀) → M := fun i ↦ Quotient.out (b i)
  have hv : LinearIndependent L (fun i ↦ Submodule.Quotient.mk (p := N₀) (v i)) := by
    have heq : (fun i ↦ Submodule.Quotient.mk (p := N₀) (v i)) = b :=
      funext fun i ↦ Submodule.Quotient.mk_out (b i)
    rw [heq]; exact b.linearIndependent
  have _ : Finite (Module.Basis.ofVectorSpaceIndex L (M ⧸ N₀)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq
      (Module.Basis.ofVectorSpaceIndex L (M ⧸ N₀))
      (Module.finrank (FractionRing (Polynomial L))
        (FractionRing (Polynomial L) ⊗[Polynomial L] M) + 1)
    have hle := card_finset_le_finrank_fractionRing hv s
    omega
  cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex L (M ⧸ N₀))
  exact Module.Finite.of_basis b

/-- For a torsion-free `L[X]`-module `M` over a field `L` whose generic fiber
`FractionRing L[X] ⊗[L[X]] M` is finite-dimensional, the `L`-dimension of `M ⧸ (⟨X⟩ • ⊤)` is at
most the `FractionRing L[X]`-dimension of `FractionRing L[X] ⊗[L[X]] M`. -/
theorem finrank_quotient_span_X_le_finrank_fractionRing {L M : Type*} [Field L]
    [AddCommGroup M] [Module L M] [Module (Polynomial L) M] [IsScalarTower L (Polynomial L) M]
    [NoZeroSMulDivisors (Polynomial L) M]
    [FiniteDimensional (FractionRing (Polynomial L))
      (FractionRing (Polynomial L) ⊗[Polynomial L] M)] :
    Module.finrank L
      (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M))) ≤
      Module.finrank (FractionRing (Polynomial L))
        (FractionRing (Polynomial L) ⊗[Polynomial L] M) := by
  let _ : FiniteDimensional L
      (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M))) :=
    finiteDimensional_quotient_span_X_of_fractionRing
  let N₀ : Submodule (Polynomial L) M :=
    Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)
  let b := Module.finBasis L (M ⧸ N₀)
  let v : Fin (Module.finrank L (M ⧸ N₀)) → M := fun i ↦ Quotient.out (b i)
  have hv : LinearIndependent L (fun i ↦ Submodule.Quotient.mk (p := N₀) (v i)) := by
    have heq : (fun i ↦ Submodule.Quotient.mk (p := N₀) (v i)) = b :=
      funext fun i ↦ Submodule.Quotient.mk_out (b i)
    rw [heq]; exact b.linearIndependent
  simpa using card_finset_le_finrank_fractionRing hv Finset.univ

end TorsionFreeSpecialisation

/-! ### Base-change and specialisation equivalences for Laurent quotients -/

section LaurentQuotientEquivs

/-- Base change of a Laurent quotient `A[x^±] ⧸ J` to the fraction field `FractionRing A`. -/
noncomputable def tensorFracLaurEquiv {A : Type*} [CommRing A] {n : ℕ}
    (J : Ideal (MvLaurent n A)) :
    (FractionRing A ⊗[A] (MvLaurent n A ⧸ J)) ≃ₗ[FractionRing A]
      (MvLaurent n (FractionRing A) ⧸
        J.map (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
          (Algebra.ofId A (FractionRing A))).toRingHom) := by
  let KA := FractionRing A
  let ι : MvLaurent n A →ₐ[A] MvLaurent n KA :=
    AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Algebra.ofId A KA)
  let JKA : Ideal (MvLaurent n KA) := J.map ι.toRingHom
  let qHom : MvLaurent n A ⧸ J →ₐ[A] MvLaurent n KA ⧸ JKA :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ A JKA).comp ι) fun f hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hf
  let fwd : KA ⊗[A] (MvLaurent n A ⧸ J) →ₐ[KA] MvLaurent n KA ⧸ JKA :=
    Algebra.TensorProduct.lift (Algebra.ofId KA (MvLaurent n KA ⧸ JKA)) qHom
      (fun _ _ ↦ Commute.all _ _)
  let preBwd : MvLaurent n KA →ₐ[KA] KA ⊗[A] (MvLaurent n A ⧸ J) :=
    AddMonoidAlgebra.lift KA (KA ⊗[A] (MvLaurent n A ⧸ J)) (Fin n → ℤ)
      { toFun := fun α ↦ 1 ⊗ₜ[A] Ideal.Quotient.mk J (AddMonoidAlgebra.single α.toAdd 1)
        map_one' := by
          change 1 ⊗ₜ[A] Ideal.Quotient.mk J 1 = 1
          simp [Algebra.TensorProduct.one_def]
        map_mul' := fun α β ↦ by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul]
          simp [toAdd_mul] }
  have hpre_ι : ∀ f : MvLaurent n A, preBwd (ι f) = 1 ⊗ₜ[A] Ideal.Quotient.mk J f := fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp [tmul_zero]
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, tmul_add]
    | single α a =>
      have hsingle : ι (AddMonoidAlgebra.single α a) =
          AddMonoidAlgebra.single α (algebraMap A KA a) := by simp [ι]
      rw [hsingle]
      simp only [preBwd, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← mul_one (algebraMap A KA a), ← Algebra.smul_def, smul_tmul]
      congr 1
      change Ideal.Quotient.mk J (a • AddMonoidAlgebra.single α (1 : A)) = _
      simp
  let bwd : MvLaurent n KA ⧸ JKA →ₐ[KA] KA ⊗[A] (MvLaurent n A ⧸ J) :=
    Ideal.Quotient.liftₐ JKA preBwd fun x hx ↦ by
      have hle : JKA ≤ RingHom.ker preBwd.toRingHom :=
        Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change preBwd (ι f) = 0
          rw [hpre_ι f, Ideal.Quotient.eq_zero_iff_mem.mpr hf, tmul_zero]
      exact hle hx
  have hfb : fwd.comp bwd = AlgHom.id KA _ := by
    apply AlgHom.ext; intro x
    induction x using Quotient.inductionOn' with
    | h g =>
      change fwd (preBwd g) = Ideal.Quotient.mk JKA g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | single α q =>
        simp only [preBwd, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
          toAdd_ofAdd, map_smul]
        have hfwd : fwd (1 ⊗ₜ[A] Ideal.Quotient.mk J (AddMonoidAlgebra.single α 1)) =
            Ideal.Quotient.mk JKA (ι (AddMonoidAlgebra.single α 1)) := by
          simp [fwd, qHom]; rfl
        rw [hfwd]
        change Ideal.Quotient.mk JKA (q • ι (AddMonoidAlgebra.single α 1)) = _
        congr 1
        simp [ι]
  have hbf : bwd.comp fwd = AlgHom.id KA _ := by
    apply AlgHom.ext; intro z
    refine TensorProduct.inductionOn z (fun q x ↦ ?_)
      (fun z₁ z₂ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂])
    induction x using Quotient.inductionOn' with
    | h f =>
      change bwd (algebraMap KA _ q * qHom (Ideal.Quotient.mk J f)) =
        q ⊗ₜ[A] Ideal.Quotient.mk J f
      rw [← Algebra.smul_def, map_smul]
      change q • preBwd (ι f) = _
      rw [hpre_ι f, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (AlgEquiv.ofAlgHom fwd bwd hfb hbf).toLinearEquiv

/-- Identifying the special fibre `(L[X][x^±] ⧸ J) ⧸ (⟨X⟩ • ⊤)` with the quotient of `L[x^±]` by
the evaluation `X ↦ 0` of `J`. -/
noncomputable def quotSpanXLaurEquiv {L : Type*} [Field L] {n : ℕ}
    (J : Ideal (MvLaurent n (Polynomial L))) :
    ((MvLaurent n (Polynomial L) ⧸ J) ⧸
      (Ideal.span {(Polynomial.X : Polynomial L)} •
        (⊤ : Submodule (Polynomial L) (MvLaurent n (Polynomial L) ⧸ J)))) ≃ₗ[L]
      (MvLaurent n L ⧸
        J.map (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Polynomial.aeval (0 : L))).toRingHom) := by
  let M := MvLaurent n (Polynomial L) ⧸ J
  let N₀ : Submodule (Polynomial L) M :=
    Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule (Polynomial L) M)
  let ev0 : MvLaurent n (Polynomial L) →ₐ[L] MvLaurent n L :=
    AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Polynomial.aeval (0 : L))
  let incC : MvLaurent n L →ₐ[L] MvLaurent n (Polynomial L) :=
    AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Algebra.ofId L (Polynomial L))
  let J₀ : Ideal (MvLaurent n L) := J.map ev0.toRingHom
  have hev_inc : ∀ g : MvLaurent n L, ev0 (incC g) = g := fun g ↦ by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single α q => simp [ev0, incC]
  have hdiff_mem : ∀ f : MvLaurent n (Polynomial L),
      Ideal.Quotient.mk J (f - incC (ev0 f)) ∈ N₀ := fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      have hsub : f₁ + f₂ - incC (ev0 (f₁ + f₂)) =
          (f₁ - incC (ev0 f₁)) + (f₂ - incC (ev0 f₂)) := by
        simp only [map_add]; ring
      rw [hsub, map_add]; exact N₀.add_mem ih₁ ih₂
    | single α p =>
      have hp : p - algebraMap L (Polynomial L) ((Polynomial.aeval (0 : L)) p) =
          Polynomial.X * p.divX := by
        have h := Polynomial.X_mul_divX_add p
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self_apply,
          Polynomial.algebraMap_eq]
        exact (eq_sub_of_add_eq h).symm
      have hsingle : AddMonoidAlgebra.single α p -
          incC (ev0 (AddMonoidAlgebra.single α p)) =
          (Polynomial.X : Polynomial L) • AddMonoidAlgebra.single α p.divX := by
        simp only [ev0, incC, AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply,
          ← AddMonoidAlgebra.single_sub, hp]
        rw [Algebra.smul_def]
        change _ = AddMonoidAlgebra.single 0 Polynomial.X * AddMonoidAlgebra.single α p.divX
        simp
      rw [hsingle]
      change (Polynomial.X : Polynomial L) •
        Ideal.Quotient.mk J (AddMonoidAlgebra.single α p.divX) ∈ N₀
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self Polynomial.X) Submodule.mem_top
  let ψ : M →ₐ[L] MvLaurent n L ⧸ J₀ :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ L J₀).comp ev0) fun f hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hf
  have hN₀_le : N₀.restrictScalars L ≤ LinearMap.ker ψ.toLinearMap := by
    intro x hx
    change x ∈ N₀ at hx
    refine Submodule.smul_induction_on hx (fun p hp y _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      induction y using Quotient.inductionOn' with
      | h f =>
        rw [LinearMap.mem_ker]
        have h1 : (Polynomial.X * q) • f = AddMonoidAlgebra.single 0 (Polynomial.X * q) * f := by
          rw [Algebra.smul_def]; rfl
        change Ideal.Quotient.mk J₀ (ev0 ((Polynomial.X * q) • f)) = 0
        rw [h1, map_mul]
        have hX0 : ev0 (AddMonoidAlgebra.single 0 (Polynomial.X * q)) = 0 := by simp [ev0]
        rw [hX0, zero_mul, map_zero]
    · rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv, add_zero]
  let fwd : M ⧸ N₀ →ₗ[L] MvLaurent n L ⧸ J₀ :=
    Submodule.liftQ (N₀.restrictScalars L) ψ.toLinearMap hN₀_le
  have hN₀_ideal : ∀ (u : M) {v : M}, v ∈ N₀ → u * v ∈ N₀ := fun u {v} hv ↦ by
    refine Submodule.smul_induction_on hv (fun p hp y _ ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hp Submodule.mem_top
    · rw [mul_add]; exact N₀.add_mem ha hb
  let K_inc : Ideal (MvLaurent n L) :=
    { carrier := { g | Submodule.Quotient.mk (p := N₀) (Ideal.Quotient.mk J (incC g)) = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, Submodule.Quotient.mk_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at ha ⊢
        rw [Submodule.Quotient.mk_eq_zero] at ha ⊢
        exact hN₀_ideal _ ha }
  have hJ₀_le : J₀ ≤ K_inc :=
    Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
      simp only [Ideal.mem_comap, K_inc, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.Quotient.mk_eq_zero]
      have hmemJ : Ideal.Quotient.mk J f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
      have hd := hdiff_mem f
      rw [map_sub, hmemJ, zero_sub] at hd
      simpa using N₀.neg_mem hd
  let bwd : MvLaurent n L ⧸ J₀ →ₗ[L] M ⧸ N₀ :=
    Submodule.liftQ (J₀.restrictScalars L)
      ((N₀.restrictScalars L).mkQ.comp ((Ideal.Quotient.mkₐ L J).comp incC).toLinearMap)
      fun g hg ↦ hJ₀_le hg
  have hfb : ∀ y : MvLaurent n L ⧸ J₀, fwd (bwd y) = y := fun y ↦
    Quotient.inductionOn' y fun g ↦ by
      change Ideal.Quotient.mk J₀ (ev0 (incC g)) = Ideal.Quotient.mk J₀ g
      rw [hev_inc]
  have hbf : ∀ z : M ⧸ N₀, bwd (fwd z) = z := fun z ↦
    Quotient.inductionOn' z fun x ↦ Quotient.inductionOn' x fun f ↦ by
      change Submodule.Quotient.mk (p := N₀) (Ideal.Quotient.mk J (incC (ev0 f))) =
        Submodule.Quotient.mk (p := N₀) (Ideal.Quotient.mk J f)
      symm; rw [Submodule.Quotient.eq, ← map_sub]; exact hdiff_mem f
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hfb) (LinearMap.ext hbf)

end LaurentQuotientEquivs

/-! ### Splitting off the last vertical parameter -/

section LastParameter

private noncomputable def finLastEquiv (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K) :=
  (MvPolynomial.renameEquiv K finSuccEquivLast).trans (MvPolynomial.optionEquivLeft K (Fin m))

/-- Canonical `K`-algebra embedding `K[a₀, ..., aₘ] →ₐ[K] K(a₀, ..., aₘ₋₁)[X]` viewing the last
parameter `aₘ` as the univariate polynomial indeterminate `X`. -/
noncomputable def toPolyFrac (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial (FractionRing (MvPolynomial (Fin m) K)) :=
  ((Polynomial.mapAlgHom (Algebra.ofId (MvPolynomial (Fin m) K)
    (FractionRing (MvPolynomial (Fin m) K)))).restrictScalars K).comp
    (finLastEquiv K m).toAlgHom

/-- The embedding `toPolyFrac K m` is injective over any field `K`. -/
theorem toPolyFrac_injective (K : Type*) [Field K] (m : ℕ) :
    Function.Injective (toPolyFrac K m) :=
  (Polynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)))).comp (finLastEquiv K m).injective

/-- Image of an initial parameter `a_j` (`j : Fin m`) under `toPolyFrac K m`. -/
@[simp]
theorem toPolyFrac_X_castSucc {K : Type*} [CommRing K] {m : ℕ} (j : Fin m) :
    toPolyFrac K m (MvPolynomial.X j.castSucc) =
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.X j)) := by
  simp [toPolyFrac, finLastEquiv, finSuccEquivLast_castSucc]

/-- Image of the last parameter `a_m` under `toPolyFrac K m`. -/
@[simp]
theorem toPolyFrac_X_last {K : Type*} [CommRing K] {m : ℕ} :
    toPolyFrac K m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
  simp [toPolyFrac, finLastEquiv, finSuccEquivLast_last]

/-- Action of `toPolyFrac K m` on a polynomial in the first `m` parameters. -/
@[simp]
theorem toPolyFrac_rename_castSucc {K : Type*} [CommRing K] {m : ℕ}
    (q : MvPolynomial (Fin m) K) :
    toPolyFrac K m (MvPolynomial.rename Fin.castSucc q) =
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) q) := by
  let lhs : MvPolynomial (Fin m) K →ₐ[K] Polynomial (FractionRing (MvPolynomial (Fin m) K)) :=
    (toPolyFrac K m).comp (MvPolynomial.rename Fin.castSucc)
  let rhs : MvPolynomial (Fin m) K →ₐ[K] Polynomial (FractionRing (MvPolynomial (Fin m) K)) :=
    (Algebra.ofId (FractionRing (MvPolynomial (Fin m) K)) _).restrictScalars K |>.comp
      ((Algebra.ofId (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K))).restrictScalars K)
  suffices lhs = rhs from DFunLike.congr_fun this q
  apply MvPolynomial.algHom_ext; intro j
  simp [lhs, rhs, toPolyFrac_X_castSucc]

private lemma exists_clear_denom_polyFrac {K : Type*} [Field K] {m : ℕ}
    (p : Polynomial (FractionRing (MvPolynomial (Fin m) K))) :
    ∃ d : MvPolynomial (Fin m) K, d ≠ 0 ∧ ∃ r : MvPolynomial (Fin (m + 1)) K,
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) d) * p = toPolyFrac K m r := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, r₁, hr₁⟩; rcases ih₂ with ⟨d₂, hd₂, r₂, hr₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      MvPolynomial.rename Fin.castSucc d₂ * r₁ + MvPolynomial.rename Fin.castSucc d₁ * r₂, ?_⟩
    simp only [map_add, map_mul, toPolyFrac_rename_castSucc, ← hr₁, ← hr₂]
    ring
  | monomial deg a =>
    obtain ⟨⟨num, den⟩, rfl⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial (Fin m) K)) a
    refine ⟨den, nonZeroDivisors.ne_zero den.2,
      (finLastEquiv K m).symm (Polynomial.monomial deg num), ?_⟩
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add,
      IsLocalization.mk'_spec']
    simp [toPolyFrac]

/-- Coefficient-wise extension of `toPolyFrac K m` to parametrised Laurent polynomials
`K[a₀,...,aₘ][x^±] →ₐ[K] K(a₀,...,aₘ₋₁)[X][x^±]`. -/
noncomputable def mapToPolyFrac (K : Type*) [CommRing K] (m n : ℕ) :
    ParamLaurent (m + 1) n K →ₐ[K]
      MvLaurent n (Polynomial (FractionRing (MvPolynomial (Fin m) K))) :=
  AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (toPolyFrac K m)

private lemma mapToPolyFrac_injective (K : Type*) [Field K] (m n : ℕ) :
    Function.Injective (mapToPolyFrac K m n) := fun f g hfg ↦ by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ ?_)
  have h := congrArg (fun x ↦ x.coeff α) hfg
  simp only [mapToPolyFrac, AddMonoidAlgebra.coeff_mapAlgHom] at h
  exact toPolyFrac_injective K m h

private lemma mapToPolyFrac_rename_smul {K : Type*} [CommRing K] {m n : ℕ}
    (d : MvPolynomial (Fin m) K) (f : ParamLaurent (m + 1) n K) :
    mapToPolyFrac K m n (MvPolynomial.rename Fin.castSucc d • f) =
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) d) • mapToPolyFrac K m n f := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  change mapToPolyFrac K m n (AddMonoidAlgebra.single 0 (MvPolynomial.rename Fin.castSucc d)) =
    AddMonoidAlgebra.single 0 (Polynomial.C (algebraMap _ _ d))
  simp [mapToPolyFrac, toPolyFrac_rename_castSucc]

private lemma exists_clear_denom_laurentPolyFrac {K : Type*} [Field K] {m n : ℕ}
    (g : MvLaurent n (Polynomial (FractionRing (MvPolynomial (Fin m) K)))) :
    ∃ d : MvPolynomial (Fin m) K, d ≠ 0 ∧ ∃ f : ParamLaurent (m + 1) n K,
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) d) • g = mapToPolyFrac K m n f := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add g₁ g₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, f₁, hf₁⟩; rcases ih₂ with ⟨d₂, hd₂, f₂, hf₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      MvPolynomial.rename Fin.castSucc d₂ • f₁ + MvPolynomial.rename Fin.castSucc d₁ • f₂, ?_⟩
    rw [map_add, mapToPolyFrac_rename_smul, mapToPolyFrac_rename_smul, ← hf₁, ← hf₂, smul_add,
      map_mul, Polynomial.C_mul, mul_smul, mul_smul,
      smul_comm (Polynomial.C (algebraMap _ _ d₁)) (Polynomial.C (algebraMap _ _ d₂)) g₁]
  | single α p =>
    rcases exists_clear_denom_polyFrac p with ⟨d, hd, r, hr⟩
    refine ⟨d, hd, AddMonoidAlgebra.single α r, ?_⟩
    rw [Algebra.smul_def]
    change AddMonoidAlgebra.single 0 (Polynomial.C (algebraMap _ _ d)) *
      AddMonoidAlgebra.single α p = mapToPolyFrac K m n (AddMonoidAlgebra.single α r)
    simp [mapToPolyFrac, ← hr]

private lemma exists_clear_denom_mem_map_ideal {K : Type*} [Field K] {m n : ℕ}
    (I : Ideal (ParamLaurent (m + 1) n K))
    {x : MvLaurent n (Polynomial (FractionRing (MvPolynomial (Fin m) K)))}
    (hx : x ∈ I.map (mapToPolyFrac K m n).toRingHom) :
    ∃ d : MvPolynomial (Fin m) K, d ≠ 0 ∧ ∃ y ∈ I,
      Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) d) • x = mapToPolyFrac K m n y := by
  rw [Ideal.map, Ideal.span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨y, hy, rfl⟩; exact ⟨1, one_ne_zero, y, hy, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, y₁, hy₁, h₁⟩; rcases ih₂ with ⟨d₂, hd₂, y₂, hy₂, h₂⟩
    have hmem : MvPolynomial.rename Fin.castSucc d₂ • y₁ +
        MvPolynomial.rename Fin.castSucc d₁ • y₂ ∈ I := by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact I.add_mem (I.mul_mem_left _ hy₁) (I.mul_mem_left _ hy₂)
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, _, hmem, ?_⟩
    rw [map_add, mapToPolyFrac_rename_smul, mapToPolyFrac_rename_smul, ← h₁, ← h₂, smul_add,
      map_mul, Polynomial.C_mul, mul_smul, mul_smul,
      smul_comm (Polynomial.C (algebraMap _ _ d₁)) (Polynomial.C (algebraMap _ _ d₂)) x₁]
  | smul h x₁ _ ih =>
    rcases exists_clear_denom_laurentPolyFrac h with ⟨d₀, hd₀, f₀, hf₀⟩
    rcases ih with ⟨d₁, hd₁, y₁, hy₁, h₁⟩
    refine ⟨d₀ * d₁, mul_ne_zero hd₀ hd₁, f₀ * y₁, I.mul_mem_left f₀ hy₁, ?_⟩
    have hprod : Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) (d₀ * d₁)) • (h • x₁) =
        (Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
          (FractionRing (MvPolynomial (Fin m) K)) d₀) • h) *
        (Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
          (FractionRing (MvPolynomial (Fin m) K)) d₁) • x₁) := by
      simp only [smul_eq_mul, map_mul, Algebra.smul_def]
      ring
    rw [hprod, hf₀, h₁, map_mul]

/-- Whenever `K[a₀,...,aₘ][x^±] ⧸ I` is a domain into which `K[a₀,...,aₘ]` injects, the localised
quotient `K(a₀,...,aₘ₋₁)[X][x^±] ⧸ I.map (mapToPolyFrac K m n)` is torsion-free over
`K(a₀,...,aₘ₋₁)[X]`. -/
theorem noZeroSMulDivisors_quotient_mapToPolyFrac {K : Type*} [Field K] {m n : ℕ}
    (I : Ideal (ParamLaurent (m + 1) n K))
    [IsDomain (ParamLaurent (m + 1) n K ⧸ I)]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + 1)) K)
      (ParamLaurent (m + 1) n K ⧸ I))) :
    NoZeroSMulDivisors (Polynomial (FractionRing (MvPolynomial (Fin m) K)))
      (MvLaurent n (Polynomial (FractionRing (MvPolynomial (Fin m) K))) ⧸
        I.map (mapToPolyFrac K m n).toRingHom) := by
  let J := I.map (mapToPolyFrac K m n).toRingHom
  refine ⟨fun {p x} hpx ↦ Quotient.inductionOn' x (fun g hpx ↦ ?_) hpx⟩
  rw [or_iff_not_imp_left]; intro hp
  change Ideal.Quotient.mk J (p • g) = 0 at hpx
  change Ideal.Quotient.mk J g = 0
  rw [Ideal.Quotient.eq_zero_iff_mem] at hpx ⊢
  rcases exists_clear_denom_polyFrac p with ⟨d₁, hd₁, r, hr⟩
  rcases exists_clear_denom_laurentPolyFrac g with ⟨d₂, hd₂, f, hf⟩
  rcases exists_clear_denom_mem_map_ideal I hpx with ⟨d₃, hd₃, y, hy, hy_eq⟩
  have hr_ne : r ≠ 0 := fun hr0 ↦ hp <|
    (mul_eq_zero.mp (by rw [hr, hr0, map_zero])).resolve_left <|
      Polynomial.C_ne_zero.mpr <| (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd₁
  have heq_param : (MvPolynomial.rename Fin.castSucc d₃ * r) • f =
      MvPolynomial.rename Fin.castSucc (d₁ * d₂) • y := by
    apply mapToPolyFrac_injective K m n
    have hsmul1 : ∀ (q : MvPolynomial (Fin (m + 1)) K) (z : ParamLaurent (m + 1) n K),
        mapToPolyFrac K m n (q • z) = (toPolyFrac K m q) • mapToPolyFrac K m n z := fun q z ↦ by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      change mapToPolyFrac K m n (AddMonoidAlgebra.single 0 q) =
        AddMonoidAlgebra.single 0 (toPolyFrac K m q)
      simp [mapToPolyFrac]
    rw [hsmul1, mapToPolyFrac_rename_smul, map_mul, toPolyFrac_rename_castSucc,
      ← hr, ← hf, ← hy_eq, map_mul, Polynomial.C_mul]
    simp only [Algebra.smul_def, map_mul]; ring
  have hmem_prod : (MvPolynomial.rename Fin.castSucc d₃ * r) • f ∈ I := by
    rw [heq_param, Algebra.smul_def]; exact I.mul_mem_left _ hy
  have hcoeff_ne : MvPolynomial.rename Fin.castSucc d₃ * r ≠ 0 :=
    mul_ne_zero
      ((map_ne_zero_iff _
        (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective m))).mpr hd₃) hr_ne
  have hmk_prod : algebraMap (MvPolynomial (Fin (m + 1)) K) (ParamLaurent (m + 1) n K ⧸ I)
      (MvPolynomial.rename Fin.castSucc d₃ * r) * Ideal.Quotient.mk I f = 0 := by
    rw [← Algebra.smul_def]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_prod
  have hf_mem : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <|
    (mul_eq_zero.mp hmk_prod).resolve_left ((map_ne_zero_iff _ hinj).mpr hcoeff_ne)
  have hd₂_unit : algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) d₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd₂
  have hg_eq : g = Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) d₂)⁻¹ •
      (Polynomial.C (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) d₂) • g) := by
    rw [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hd₂_unit, map_one, one_smul]
  rw [hg_eq, hf, Algebra.smul_def]
  exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ hf_mem)

private noncomputable def polyFracToFracHom (K : Type*) [Field K] (m : ℕ) :
    Polynomial (FractionRing (MvPolynomial (Fin m) K)) →+*
      FractionRing (MvPolynomial (Fin (m + 1)) K) :=
  Polynomial.eval₂RingHom
    (IsFractionRing.lift (A := MvPolynomial (Fin m) K)
      (g := (algebraMap (MvPolynomial (Fin (m + 1)) K)
        (FractionRing (MvPolynomial (Fin (m + 1)) K))).comp
        (MvPolynomial.rename Fin.castSucc).toRingHom)
      ((IsFractionRing.injective _ _).comp
        (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective m))))
    (algebraMap (MvPolynomial (Fin (m + 1)) K)
      (FractionRing (MvPolynomial (Fin (m + 1)) K)) (MvPolynomial.X (Fin.last m)))

private lemma polyFracToFracHom_comp_toPolyFrac (K : Type*) [Field K] (m : ℕ) :
    (polyFracToFracHom K m).comp (toPolyFrac K m).toRingHom =
      algebraMap (MvPolynomial (Fin (m + 1)) K) (FractionRing (MvPolynomial (Fin (m + 1)) K)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial (Fin m) K))
      (Polynomial (FractionRing (MvPolynomial (Fin m) K))), Polynomial.algebraMap_eq,
      polyFracToFracHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)),
      IsFractionRing.lift_algebraMap]
    simp
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [polyFracToFracHom, toPolyFrac_X_castSucc]
    · simp [polyFracToFracHom, toPolyFrac_X_last]

private lemma polyFracToFracHom_injective (K : Type*) [Field K] (m : ℕ) :
    Function.Injective (polyFracToFracHom K m) := by
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp_ne
  rcases exists_clear_denom_polyFrac p with ⟨d, hd, r, hr⟩
  have hr_ne : r ≠ 0 := fun hr0 ↦ hp_ne <|
    (mul_eq_zero.mp (by rw [hr, hr0, map_zero])).resolve_left <|
      Polynomial.C_ne_zero.mpr <| (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd
  have hzero : algebraMap (MvPolynomial (Fin (m + 1)) K)
      (FractionRing (MvPolynomial (Fin (m + 1)) K)) r = 0 := by
    rw [← RingHom.congr_fun (polyFracToFracHom_comp_toPolyFrac K m) r, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hr, map_mul, hp, mul_zero]
  exact hr_ne ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hzero)

private noncomputable def equivFracPoly (K : Type*) [Field K] (m : ℕ) :
    FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))) ≃+*
      FractionRing (MvPolynomial (Fin (m + 1)) K) := by
  let f₁ : FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))) →+*
      FractionRing (MvPolynomial (Fin (m + 1)) K) :=
    IsFractionRing.lift (polyFracToFracHom_injective K m)
  let g₀ : MvPolynomial (Fin (m + 1)) K →+*
      FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))) :=
    (algebraMap (Polynomial (FractionRing (MvPolynomial (Fin m) K))) _).comp
      (toPolyFrac K m).toRingHom
  have hg₀ : Function.Injective g₀ :=
    (IsFractionRing.injective (Polynomial (FractionRing (MvPolynomial (Fin m) K)))
      (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))))).comp
      (toPolyFrac_injective K m)
  let f₂ : FractionRing (MvPolynomial (Fin (m + 1)) K) →+*
      FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))) :=
    IsFractionRing.lift hg₀
  have h12 : f₁.comp f₂ = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin (m + 1)) K); intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, f₂, g₀, IsFractionRing.lift_algebraMap, f₁]
    exact RingHom.congr_fun (polyFracToFracHom_comp_toPolyFrac K m) r
  have h21 : f₂.comp f₁ = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Polynomial (FractionRing (MvPolynomial (Fin m) K)))
    intro p
    suffices (f₂.comp f₁).comp (algebraMap _ _) = algebraMap _ _ from RingHom.congr_fun this p
    apply Polynomial.ringHom_ext'
    · apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin m) K); intro q
      simp only [RingHom.comp_apply, f₁, IsFractionRing.lift_algebraMap, polyFracToFracHom,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, f₂]
      simp [g₀, toPolyFrac_rename_castSucc]
    · simp [f₁, polyFracToFracHom, f₂, g₀, toPolyFrac_X_last]
  exact RingEquiv.ofRingHom f₁ f₂ h12 h21

private lemma equivFracPoly_algebraMap_toPolyFrac (K : Type*) [Field K] (m : ℕ)
    (r : MvPolynomial (Fin (m + 1)) K) :
    equivFracPoly K m
        (algebraMap (Polynomial (FractionRing (MvPolynomial (Fin m) K)))
          (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))))
          (toPolyFrac K m r)) =
      algebraMap (MvPolynomial (Fin (m + 1)) K)
        (FractionRing (MvPolynomial (Fin (m + 1)) K)) r := by
  change (IsFractionRing.lift (polyFracToFracHom_injective K m) :
      FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))) →+* _)
    (algebraMap _ _ (toPolyFrac K m r)) = _
  rw [IsFractionRing.lift_algebraMap]
  exact RingHom.congr_fun (polyFracToFracHom_comp_toPolyFrac K m) r

/-- Specialising the last parameter `aₘ ↦ 0` in the localised vertical ideal recovers the generic
specialisation of the vertical ideal obtained by dropping the last column. -/
theorem map_evalZero_verticalIdeal {k m n : ℕ} {K : Type*} [Field K]
    (S : Fin (m + 1) → Fin n → ℤ) (c : Matrix (Fin k) (Fin (m + 1)) K) :
    ((verticalIdeal S c).map (mapToPolyFrac K m n).toRingHom).map
      (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
        (Polynomial.aeval (0 : FractionRing (MvPolynomial (Fin m) K)))).toRingHom =
      idealGenericSpecialize (verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)) := by
  rw [verticalIdeal_def, verticalIdeal_def, Ideal.map_span, Ideal.map_span,
    idealGenericSpecialize_span, ← Set.image_comp]
  congr 1; ext g
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine exists_congr fun i ↦ ?_
  suffices (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
      (Polynomial.aeval (0 : FractionRing (MvPolynomial (Fin m) K))))
      (mapToPolyFrac K m n (verticalSystem S c i)) =
      genericSpecialize (verticalSystem (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc) i) by
    rw [this]
  rw [verticalSystem_apply, verticalSystem_apply, map_sum, map_sum, map_sum, Fin.sum_univ_castSucc]
  have hlast : (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
      (Polynomial.aeval (0 : FractionRing (MvPolynomial (Fin m) K))))
      (mapToPolyFrac K m n (AddMonoidAlgebra.single (S (Fin.last m))
        (MvPolynomial.C (c i (Fin.last m)) * MvPolynomial.X (Fin.last m)))) = 0 := by
    simp [mapToPolyFrac, toPolyFrac_X_last]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mapToPolyFrac, toPolyFrac_X_castSucc, genericSpecialize_single,
    ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]

/-- When `genericDim I ≤ 0`, base-changing `I.map (mapToPolyFrac K m n)` to
`FractionRing (K(a₀,...,aₘ₋₁)[X])` yields a finite-dimensional vector space whose dimension equals
the `K(a₀,...,aₘ)`-dimension of `GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I`. -/
theorem finiteDimensional_and_finrank_fracPoly_quot {m n : ℕ} {K : Type*} [Field K]
    (I : Ideal (ParamLaurent (m + 1) n K)) (hdim : genericDim I ≤ 0) :
    FiniteDimensional (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))))
      (MvLaurent n (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K)))) ⧸
        (I.map (mapToPolyFrac K m n).toRingHom).map
          (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
            (Algebra.ofId (Polynomial (FractionRing (MvPolynomial (Fin m) K)))
              (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K)))))).toRingHom) ∧
      Module.finrank (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K))))
        (MvLaurent n (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K)))) ⧸
          (I.map (mapToPolyFrac K m n).toRingHom).map
            (AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
              (Algebra.ofId (Polynomial (FractionRing (MvPolynomial (Fin m) K)))
                (FractionRing (Polynomial (FractionRing (MvPolynomial (Fin m) K)))))).toRingHom) =
        Module.finrank (FractionRing (MvPolynomial (Fin (m + 1)) K))
          (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) := by
  let L := FractionRing (MvPolynomial (Fin m) K)
  let A := Polynomial L
  let KA := FractionRing A
  let K₁ := FractionRing (MvPolynomial (Fin (m + 1)) K)
  let J := I.map (mapToPolyFrac K m n).toRingHom
  let ιKA : MvLaurent n A →ₐ[A] MvLaurent n KA :=
    AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Algebra.ofId A KA)
  let JKA := J.map ιKA.toRingHom
  let ringEqv : MvLaurent n KA ≃+* GenericLaurent (m + 1) n K :=
    AddMonoidAlgebra.mapRingEquiv (Fin n → ℤ) (equivFracPoly K m)
  have hmap_ideal : JKA.map ringEqv.toRingHom = idealGenericSpecialize I := by
    dsimp only [JKA, J]
    rw [Ideal.map_map, Ideal.map_map, idealGenericSpecialize_def]
    congr 1; apply RingHom.ext; intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [RingHom.comp_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | single β r =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        genericSpecialize_single, mapToPolyFrac, AddMonoidAlgebra.mapAlgHom_single, ιKA,
        Algebra.ofId_apply, RingEquiv.toRingHom_eq_coe, ringEqv,
        AddMonoidAlgebra.mapRingEquiv_single]
      congr 1
      exact equivFracPoly_algebraMap_toPolyFrac K m r
  let qEquiv :
      (MvLaurent n KA ⧸ JKA) ≃+* (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) :=
    Ideal.quotientEquiv JKA (idealGenericSpecialize I) ringEqv (by rw [← hmap_ideal]; rfl)
  have hcomm : (algebraMap K₁ (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I)).comp
      (equivFracPoly K m).toRingHom =
      qEquiv.toRingHom.comp (algebraMap KA (MvLaurent n KA ⧸ JKA)) := by
    ext q
    change Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 (equivFracPoly K m q)) =
      qEquiv (Ideal.Quotient.mk JKA (AddMonoidAlgebra.single 0 q))
    rw [show qEquiv (Ideal.Quotient.mk JKA (AddMonoidAlgebra.single 0 q)) =
      Ideal.Quotient.mk (idealGenericSpecialize I)
        (ringEqv (AddMonoidAlgebra.single 0 q)) from Ideal.quotientEquiv_mk _ _ _ _ _]
    simp [ringEqv, AddMonoidAlgebra.mapRingEquiv_single]
  have hfinrank : Module.finrank KA (MvLaurent n KA ⧸ JKA) =
      Module.finrank K₁ (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) :=
    Algebra.finrank_eq_of_equiv_equiv (equivFracPoly K m) qEquiv hcomm
  have hle₁ : Ring.KrullDimLE 0 (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) := by
    rw [Ring.krullDimLE_iff, ← genericDim_def]; exact hdim
  have _ : Algebra.FiniteType K₁ (GenericLaurent (m + 1) n K) := MvLaurent.finiteType K₁ n
  have _ : Algebra.FiniteType K₁ (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) :=
    inferInstance
  have hfin_K₁ : FiniteDimensional K₁ (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I) :=
    (_root_.Module.finite_iff_krullDimLE_zero K₁
      (GenericLaurent (m + 1) n K ⧸ idealGenericSpecialize I)).mpr hle₁
  have hfin_KA : FiniteDimensional KA (MvLaurent n KA ⧸ JKA) := by
    rcases Submodule.fg_def.mp hfin_K₁.fg_top with ⟨S_gen, hS_fin, hS_span⟩
    refine ⟨Submodule.fg_def.mpr ⟨qEquiv.symm '' S_gen, hS_fin.image _, ?_⟩⟩
    rw [eq_top_iff]; intro x _
    have hx : qEquiv x ∈ Submodule.span K₁ S_gen := by rw [hS_span]; exact Submodule.mem_top
    have hpull : ∀ z ∈ Submodule.span K₁ S_gen,
        qEquiv.symm z ∈ Submodule.span KA (qEquiv.symm '' S_gen) := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero => simp
      | add u v _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
      | smul r u _ ihu =>
        have hsmul_eq : qEquiv.symm (r • u) = (equivFracPoly K m).symm r • qEquiv.symm u := by
          apply qEquiv.injective
          rw [qEquiv.apply_symm_apply, Algebra.smul_def,
            Algebra.smul_def ((equivFracPoly K m).symm r), map_mul, qEquiv.apply_symm_apply]
          congr 1
          simpa using RingHom.congr_fun hcomm ((equivFracPoly K m).symm r)
        rw [hsmul_eq]; exact Submodule.smul_mem _ _ ihu
    simpa using hpull (qEquiv x) hx
  exact ⟨hfin_KA, hfinrank⟩

end LastParameter

end Papers.arxiv_2501_00156
