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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2507_20141.Defs
public import Papers.arxiv_2507_20141.PadicValuation
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.Height.MahlerMeasure
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic

import PaperLib.NumberTheory.ArithmeticFunction.MinkowskiNumber.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2507_20141.ArchimedeanDiscriminant
import Papers.arxiv_2507_20141.Errata
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Counterexample Polynomial and Archimedean Upper Bounds for Corollary 1

This module defines the residue-class pair sum `localResidueFiberSum`, constructs the degree-$71519$
counterexample polynomial `corOnePolyPert` (a $2$-Eisenstein perturbation modulo $5^{30200}$ of
$\prod_{j=1}^{60000} (X - j) \prod_{n \in N} (X^n - 5)$), and proves its archimedean Mahler
measure and discriminant upper bounds, supporting `ErrataRoots.lean` and
`ErrataCorollaryOne.lean`.

## Main declarations

* `Papers.arxiv_2507_20141.localResidueFiberSum` and
  `Papers.arxiv_2507_20141.localResidueFiberSum_def`: the residue-class pair sum
  $\sum_{x \in \mathbb{F}_{q_K}} N_{K,x}(N_{K,x} - 1)$ over integral elements of
  $\mathcal{S}_K(\alpha)$.
* `Papers.arxiv_2507_20141.localResidueFiberSum_ge_of_integral` and
  `Papers.arxiv_2507_20141.localResidueFiberSum_eq_zero_of_lt_discr`: quadratic Cauchy-Schwarz
  lower bound and vanishing above `|D(m_α)|`.
* `Papers.arxiv_2507_20141.corOneNset`, `Papers.arxiv_2507_20141.corOneBaseCount`,
  `Papers.arxiv_2507_20141.corOneShiftExp`, `Papers.arxiv_2507_20141.corOneDegree`,
  `Papers.arxiv_2507_20141.corOnePolyBot`, `Papers.arxiv_2507_20141.corOnePolyRam`,
  `Papers.arxiv_2507_20141.corOnePolyProd`, `Papers.arxiv_2507_20141.corOnePolyPert`,
  `Papers.arxiv_2507_20141.exists_corOnePolyPert_root`, and
  `Papers.arxiv_2507_20141.corOnePolyPert_root_properties`: irreducibility and root invariants.
* `Papers.arxiv_2507_20141.log_corOneDegree_lt`,
  `Papers.arxiv_2507_20141.log_mahlerMeasure_corOnePolyPert_lt`, and
  `Papers.arxiv_2507_20141.log_discr_corOnePolyPert_lt`: archimedean height and discriminant
  upper bounds for a root of `corOnePolyPert`.

## Source correspondence

* Section 1 (`p-adic.tex`, lines 232–237) and Section 3 (lines
  450–452, 502): setup for the counterexample disproving literal `\eqref{disc-inequality}` and
  literal Corollary `\ref{corollary 1}`.

## Formalization Notes

See `README.md#formalization-notes` (§§3–4): `corOnePolyPert` provides the degree-$71519$
algebraic integer used in `ErrataCorollaryOne.lean` to disprove `\eqref{disc-inequality}` and
the literal `inLocalFieldSet` form of Corollary `\ref{corollary 1}`.
-/

public section
noncomputable section

open scoped Polynomial ValuativeRel IsLocalRing

namespace Papers.arxiv_2507_20141

section ResidueFiberSum

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar]

/-- The residue-class pair sum `∑ x : 𝓀[K], Nx * (Nx - 1)`, where `Nx` counts conjugates
`β ∈ inLocalFieldSet p ip K α` whose images `ip β` are integral in `𝒪[K]` with residue `x`. When
`α` is an algebraic integer, this equals the paper's `∑ x ∈ F_{q_K}, N_{K,x} (N_{K,x} - 1)`. -/
def localResidueFiberSum (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (α : Kbar) : ℕ :=
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  ∑ x : 𝓀[K],
    let Nx := (@Finset.filter Kbar
      (fun β ↦ ∃ (hK : ip β ∈ K) (hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K]),
        IsLocalRing.residue 𝒪[K] ⟨⟨ip β, hK⟩, hO⟩ = x)
      (Classical.decPred _) (inLocalFieldSet p ip K α)).card
    Nx * (Nx - 1)

/-- Unfolding lemma for `localResidueFiberSum`. -/
theorem localResidueFiberSum_def (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (α : Kbar) :
    localResidueFiberSum p ip K α =
      (let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
       let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
       have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
       let _ : Fintype 𝓀[K] := Fintype.ofFinite _
       ∑ x : 𝓀[K],
         let Nx := (@Finset.filter Kbar
           (fun β ↦ ∃ (hK : ip β ∈ K) (hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K]),
             IsLocalRing.residue 𝒪[K] ⟨⟨ip β, hK⟩, hO⟩ = x)
           (Classical.decPred _) (inLocalFieldSet p ip K α)).card
         Nx * (Nx - 1)) := by
  unfold localResidueFiberSum
  rfl

private lemma nat_mul_pred_cast (n : ℕ) : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    push_cast
    ring

/-- Cauchy-Schwarz lower bound for `localResidueFiberSum` when all conjugates in `K` are locally
integral. -/
theorem localResidueFiberSum_ge_of_integral (p : ℕ) [Fact p.Prime]
    (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hint : ∀ β ∈ inLocalFieldSet p ip K α, 0 ≤ padicValAlgCl p (ip β)) :
    ((inLocalFieldSet p ip K α).card : ℝ) ^ 2 / (localResidueCard p K : ℝ) -
        ((inLocalFieldSet p ip K α).card : ℝ) ≤ (localResidueFiberSum p ip K α : ℝ) := by
  classical
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  let res : Kbar → 𝓀[K] := fun β ↦ if h : β ∈ inLocalFieldSet p ip K α then
    let hK : ip β ∈ K := (mem_inLocalFieldSet_iff p ip K α β).mp h |>.2
    IsLocalRing.residue 𝒪[K] ⟨⟨ip β, hK⟩, mem_integer_of_padicValAlgCl_nonneg p (hint β h)⟩
    else 0
  let Nx : 𝓀[K] → ℕ := fun x ↦ (@Finset.filter Kbar
    (fun β ↦ ∃ (hK : ip β ∈ K) (hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K]),
      IsLocalRing.residue 𝒪[K] ⟨⟨ip β, hK⟩, hO⟩ = x)
    (Classical.decPred _) (inLocalFieldSet p ip K α)).card
  have hfib_eq : ∀ x : 𝓀[K],
      Nx x = ((inLocalFieldSet p ip K α).filter fun β ↦ res β = x).card := fun x ↦ by
    dsimp only [Nx]
    congr 1
    ext β
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hβ
    have hK : ip β ∈ K := (mem_inLocalFieldSet_iff p ip K α β).mp hβ |>.2
    have hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K] := mem_integer_of_padicValAlgCl_nonneg p (hint β hβ)
    constructor
    · rintro ⟨_, _, hres⟩; simp only [res, hβ, ↓reduceDIte]; convert hres
    · intro hres; refine ⟨hK, hO, ?_⟩; simp only [res, hβ, ↓reduceDIte] at hres; convert hres
  have hsum_R : ∑ x : 𝓀[K], (Nx x : ℝ) = ((inLocalFieldSet p ip K α).card : ℝ) := by
    exact_mod_cast (by
      simp_rw [hfib_eq]
      exact (Finset.card_eq_sum_card_fiberwise (f := res) (s := inLocalFieldSet p ip K α)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm : ∑ x : 𝓀[K], Nx x = _)
  have hq_eq : (Fintype.card 𝓀[K] : ℝ) = (localResidueCard p K : ℝ) := by
    have hc := natCard_residueField_eq_localResidueCard p K
    dsimp only at hc
    rw [Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset 𝓀[K])
    (fun x ↦ (Nx x : ℝ)) (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
  simp only [div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hq_eq,
    hsum_R] at hcs
  have hcast : (localResidueFiberSum p ip K α : ℝ) =
      ∑ x : 𝓀[K], ((Nx x : ℝ) ^ 2 - (Nx x : ℝ)) := by
    rw [localResidueFiberSum_def]
    dsimp only
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact nat_mul_pred_cast (Nx x)
  rw [hcast, Finset.sum_sub_distrib, hsum_R]
  linarith

/-- For an algebraic integer `α`, `localResidueFiberSum p ip K α` vanishes whenever
`|D(m_α)| < p`. -/
theorem localResidueFiberSum_eq_zero_of_lt_discr
    (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α)
    (hp_gt : (TauCeti.primitiveMinpoly α).discr.natAbs < p) :
    localResidueFiberSum p ip K α = 0 := by
  classical
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  by_contra hne0
  rw [localResidueFiberSum_def] at hne0
  dsimp only at hne0
  let fib : 𝓀[K] → Finset Kbar := fun x ↦ @Finset.filter Kbar
    (fun β ↦ ∃ (hK : ip β ∈ K) (hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K]),
      IsLocalRing.residue 𝒪[K] ⟨⟨ip β, hK⟩, hO⟩ = x)
    (Classical.decPred _) (inLocalFieldSet p ip K α)
  have hx_ex :
      ∃ x ∈ (Finset.univ : Finset 𝓀[K]), (fib x).card * ((fib x).card - 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (Finset.sum_eq_zero h)
  obtain ⟨x, _, hx_ne0⟩ := hx_ex
  have hcard_ge : 1 < (fib x).card := by
    by_contra hlt
    rcases (by omega : (fib x).card = 0 ∨ (fib x).card = 1) with h | h <;>
      simp [h] at hx_ne0
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ_ne⟩ := Finset.one_lt_card.mp hcard_ge
  have hm₁ := (@Finset.mem_filter _ _
    (Classical.decPred _) (inLocalFieldSet p ip K α) β₁).mp hβ₁
  have hm₂ := (@Finset.mem_filter _ _
    (Classical.decPred _) (inLocalFieldSet p ip K α) β₂).mp hβ₂
  obtain ⟨hK₁, hO₁, hres₁⟩ := hm₁.2
  obtain ⟨hK₂, hO₂, hres₂⟩ := hm₂.2
  have hc₁ : β₁ ∈ conjugateSet α := (mem_inLocalFieldSet_iff p ip K α β₁).mp hm₁.1 |>.1
  have hc₂ : β₂ ∈ conjugateSet α := (mem_inLocalFieldSet_iff p ip K α β₂).mp hm₂.1 |>.1
  let m : ℤ[X] := TauCeti.primitiveMinpoly α
  have hm_mon : m.Monic := by
    rw [show m = minpoly ℤ α from TauCeti.primitiveMinpoly_eq_minpoly_int hα_int]
    exact minpoly.monic hα_int
  let x₁ : 𝒪[K] := ⟨⟨ip β₁, hK₁⟩, hO₁⟩
  let x₂ : 𝒪[K] := ⟨⟨ip β₂, hK₂⟩, hO₂⟩
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hβ_ne (ip.injective (congrArg (Subtype.val ∘ Subtype.val) h))
  let f : 𝒪[K][X] := m.map (Int.castRingHom 𝒪[K])
  have hroot_of : ∀ {β : Kbar} {hK : ip β ∈ K} {hO : (⟨ip β, hK⟩ : K) ∈ 𝒪[K]},
      β ∈ conjugateSet α → f.IsRoot ⟨⟨ip β, hK⟩, hO⟩ := fun {β hK hO} hc ↦ by
    have h0 : Polynomial.aeval (ip β) m = 0 := by
      have h1 : Polynomial.aeval (ip β) (minpoly ℚ α) = 0 := by
        rw [Polynomial.aeval_algHom_apply, aeval_minpoly_of_mem_conjugateSet hc, map_zero]
      have h2 := congrArg (Polynomial.aeval (ip β)) (TauCeti.map_primitiveMinpoly hα)
      rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at h2
      simpa [m, hm_mon.leadingCoeff, h1] using h2
    apply Subtype.ext
    apply Subtype.ext
    rw [Polynomial.eval_map]
    let ψ : 𝒪[K] →+* AlgebraicClosure ℚ_[p] :=
      { toFun := fun z ↦ ((z : K) : AlgebraicClosure ℚ_[p])
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    change ψ (m.eval₂ (Int.castRingHom 𝒪[K]) ⟨⟨ip β, hK⟩, hO⟩) = 0
    rw [Polynomial.hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom 𝒪[K]))
      (algebraMap ℤ (AlgebraicClosure ℚ_[p]))]
    exact h0
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hroot_of hc₁)
  have hq_root : q.IsRoot x₂ := by
    have h0 := congrArg (Polynomial.eval x₂) hq
    rw [(hroot_of hc₂).eq_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr hx_ne.symm)
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
  let φ : ℤ →+* 𝓀[K] := (IsLocalRing.residue 𝒪[K]).comp (Int.castRingHom 𝒪[K])
  have hdiv_res : (Polynomial.X - Polynomial.C x) ^ 2 ∣ m.map φ := by
    have hdiv : (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) ∣ f :=
      ⟨r, by rw [hq, hr, mul_assoc]⟩
    have hmap := (Polynomial.mapRingHom (IsLocalRing.residue 𝒪[K])).map_dvd hdiv
    change IsLocalRing.residue 𝒪[K] x₁ = x at hres₁
    change IsLocalRing.residue 𝒪[K] x₂ = x at hres₂
    simpa [f, φ, Polynomial.map_map, sq, hres₁, hres₂] using hmap
  have hdiscr0 : φ m.discr = 0 := by
    by_contra hne
    have hsep := (m.separable_map_iff_map_discr_ne_zero φ
      (by simp [hm_mon.leadingCoeff])).mpr hne
    exact Polynomial.not_isUnit_X_sub_C x (hsep.squarefree _ (by simpa [sq] using hdiv_res))
  have hp_res0 : φ (p : ℤ) = 0 := by
    refine (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦ ?_)
    let pO : 𝒪[K] := Int.castRingHom 𝒪[K] (p : ℤ)
    have hpK_ne : (pO : K) ≠ 0 := by
      change ((p : ℤ) : K) ≠ 0
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hv1 : TauCeti.normalizedValuationWithZero K (pO : K) = 1 :=
      TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp hu
    rw [show (pO : K) = (Units.mk0 (pO : K) hpK_ne : K) from rfl,
      TauCeti.normalizedValuationWithZero_coe, ← WithZero.coe_one, WithZero.coe_inj] at hv1
    have h0 : padicValAlgCl p ((pO : K) : AlgebraicClosure ℚ_[p]) = 0 := by
      rw [padicValAlgCl_coe_intermediateField p (K := K) hpK_ne, hv1, toAdd_one, Int.cast_zero,
        zero_div]
    have h1 : padicValAlgCl p ((p : ℤ) : AlgebraicClosure ℚ_[p]) = 1 := by
      rw [padicValAlgCl_intCast p (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
        padicValInt.self (Fact.out : p.Prime).one_lt, Nat.cast_one]
    change padicValAlgCl p ((p : ℤ) : AlgebraicClosure ℚ_[p]) = 0 at h0
    linarith
  have hp_dvd : (p : ℤ) ∣ m.discr := by
    by_contra hnd
    have hndN : ¬ p ∣ m.discr.natAbs := fun h ↦ hnd (Int.natCast_dvd.mpr h)
    have hcop : IsCoprime (p : ℤ) m.discr := Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndN)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg φ hab
    simp only [map_add, map_mul, hp_res0, hdiscr0, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_primitiveMinpoly_ne_zero hα))
    (Int.natCast_dvd.mp hp_dvd)
  omega

end ResidueFiberSum

section CounterexampleConstruction

/-- The finite set of odd integers `n ∈ [3, 239]` coprime to `5` used for the ramified
`5`-adic components of the counterexample polynomial. -/
def corOneNset : Finset ℕ := (Finset.range 240).filter fun n ↦ 3 ≤ n ∧ n % 2 = 1 ∧ n % 5 ≠ 0

/-- Unfolding lemma for `corOneNset`. -/
theorem corOneNset_def :
    corOneNset = (Finset.range 240).filter fun n ↦ 3 ≤ n ∧ n % 2 = 1 ∧ n % 5 ≠ 0 := by
  unfold corOneNset
  rfl

/-- Cardinality of `corOneNset` (`95`). -/
theorem corOneNset_card : corOneNset.card = 95 := by
  rw [corOneNset_def]
  decide

/-- Sum of elements of `corOneNset` (`11519`). -/
theorem corOneNset_sum : ∑ n ∈ corOneNset, n = 11519 := by
  rw [corOneNset_def]
  decide

/-- Every element `n ∈ corOneNset` satisfies `3 ≤ n`, `¬ 5 ∣ n`, and `Nat.Coprime n 4`. -/
theorem mem_corOneNset_props {n : ℕ} (hn : n ∈ corOneNset) :
    3 ≤ n ∧ ¬ 5 ∣ n ∧ Nat.Coprime n 4 := by
  rw [corOneNset_def] at hn
  exact (by decide : ∀ k ∈ (Finset.range 240).filter fun n ↦ 3 ≤ n ∧ n % 2 = 1 ∧ n % 5 ≠ 0,
    3 ≤ k ∧ ¬ 5 ∣ k ∧ Nat.Coprime k 4) n hn

/-- Number of linear base roots (`60000`) in `ℚ_[5]` for the counterexample polynomial. -/
def corOneBaseCount : ℕ := 60000

/-- Numeric value of `corOneBaseCount`. -/
theorem corOneBaseCount_eq : corOneBaseCount = 60000 := by
  unfold corOneBaseCount
  rfl

/-- `5`-adic perturbation exponent (`30200`) used in the counterexample polynomial. -/
def corOneShiftExp : ℕ := 30200

/-- Numeric value of `corOneShiftExp`. -/
theorem corOneShiftExp_eq : corOneShiftExp = 30200 := by
  unfold corOneShiftExp
  rfl

/-- Total degree `60000 + ∑ n ∈ corOneNset, n` of the counterexample polynomial. -/
def corOneDegree : ℕ := corOneBaseCount + ∑ n ∈ corOneNset, n

/-- Unfolding lemma for `corOneDegree`. -/
theorem corOneDegree_def : corOneDegree = corOneBaseCount + ∑ n ∈ corOneNset, n := by
  unfold corOneDegree
  rfl

/-- Exact degree `71519` of the counterexample polynomial. -/
theorem corOneDegree_eq : corOneDegree = 71519 := by
  rw [corOneDegree_def, corOneBaseCount_eq, corOneNset_sum]

/-- Linear factor product `∏ j ∈ [1, 60000], (X - j)` in `ℤ[X]`. -/
def corOnePolyBot : ℤ[X] :=
  ∏ j ∈ Finset.Icc 1 corOneBaseCount, (Polynomial.X - Polynomial.C (j : ℤ))

/-- Unfolding lemma for `corOnePolyBot`. -/
theorem corOnePolyBot_def :
    corOnePolyBot =
      ∏ j ∈ Finset.Icc 1 corOneBaseCount, (Polynomial.X - Polynomial.C (j : ℤ)) := by
  unfold corOnePolyBot
  rfl

/-- Ramified factor product `∏ n ∈ corOneNset, (X^n - 5)` in `ℤ[X]`. -/
def corOnePolyRam : ℤ[X] := ∏ n ∈ corOneNset, (Polynomial.X ^ n - Polynomial.C 5)

/-- Unfolding lemma for `corOnePolyRam`. -/
theorem corOnePolyRam_def :
    corOnePolyRam = ∏ n ∈ corOneNset, (Polynomial.X ^ n - Polynomial.C 5) := by
  unfold corOnePolyRam
  rfl

/-- Unperturbed product `corOnePolyBot * corOnePolyRam` in `ℤ[X]`. -/
def corOnePolyProd : ℤ[X] := corOnePolyBot * corOnePolyRam

/-- Unfolding lemma for `corOnePolyProd`. -/
theorem corOnePolyProd_def : corOnePolyProd = corOnePolyBot * corOnePolyRam := by
  unfold corOnePolyProd
  rfl

/-- `2`-Eisenstein perturbation `corOnePolyProd + 5^30200 * (X^71519 + 2 - corOnePolyProd)` in
`ℤ[X]`. -/
def corOnePolyPert : ℤ[X] :=
  corOnePolyProd +
    Polynomial.C ((5 : ℤ) ^ corOneShiftExp) *
      (Polynomial.X ^ corOneDegree + Polynomial.C 2 - corOnePolyProd)

/-- Unfolding lemma for `corOnePolyPert`. -/
theorem corOnePolyPert_def :
    corOnePolyPert =
      corOnePolyProd +
        Polynomial.C ((5 : ℤ) ^ corOneShiftExp) *
          (Polynomial.X ^ corOneDegree + Polynomial.C 2 - corOnePolyProd) := by
  unfold corOnePolyPert
  rfl

private lemma corOnePolyBot_monic : corOnePolyBot.Monic := by
  rw [corOnePolyBot_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℤ)

private lemma corOnePolyBot_natDegree : corOnePolyBot.natDegree = corOneBaseCount := by
  rw [corOnePolyBot_def,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp [corOneBaseCount_eq]

private lemma corOnePolyRam_monic : corOnePolyRam.Monic := by
  rw [corOnePolyRam_def]
  exact Polynomial.monic_prod_of_monic _ _ fun n hn ↦
    Polynomial.monic_X_pow_sub_C 5 (by have := (mem_corOneNset_props hn).1; omega)

private lemma corOnePolyRam_natDegree : corOnePolyRam.natDegree = ∑ n ∈ corOneNset, n := by
  rw [corOnePolyRam_def, Polynomial.natDegree_prod_of_monic _ _ fun n hn ↦
    Polynomial.monic_X_pow_sub_C 5 (by have := (mem_corOneNset_props hn).1; omega)]
  exact Finset.sum_congr rfl fun n _ ↦ Polynomial.natDegree_X_pow_sub_C (5 : ℤ)

private lemma corOnePolyProd_monic : corOnePolyProd.Monic := by
  rw [corOnePolyProd_def]
  exact corOnePolyBot_monic.mul corOnePolyRam_monic

private lemma corOnePolyProd_natDegree : corOnePolyProd.natDegree = corOneDegree := by
  rw [corOnePolyProd_def, corOnePolyBot_monic.natDegree_mul' corOnePolyRam_monic.ne_zero,
    corOnePolyBot_natDegree, corOnePolyRam_natDegree, corOneDegree_def]

private lemma corOnePolyPert_monic_and_natDegree :
    corOnePolyPert.Monic ∧ corOnePolyPert.natDegree = corOneDegree := by
  let q : ℤ[X] := Polynomial.X ^ corOneDegree + Polynomial.C 2
  have hd_ne : corOneDegree ≠ 0 := by rw [corOneDegree_eq]; omega
  have hq_mon : q.Monic := Polynomial.monic_X_pow_add_C (2 : ℤ) hd_ne
  have hq_deg : q.natDegree = corOneDegree := by
    dsimp [q]; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have hdeg_eq : q.degree = corOnePolyProd.degree := by
    rw [Polynomial.degree_eq_natDegree hq_mon.ne_zero,
      Polynomial.degree_eq_natDegree corOnePolyProd_monic.ne_zero,
      hq_deg, corOnePolyProd_natDegree]
  have hsub_lt : (q - corOnePolyProd).degree < corOnePolyProd.degree := by
    rw [Polynomial.degree_eq_natDegree corOnePolyProd_monic.ne_zero]
    exact (Polynomial.degree_sub_lt_left hdeg_eq hq_mon.ne_zero
      (hq_mon.leadingCoeff.trans corOnePolyProd_monic.leadingCoeff.symm)).trans_eq
        (by rw [Polynomial.degree_eq_natDegree hq_mon.ne_zero, hq_deg, corOnePolyProd_natDegree])
  have hpert_lt :
      (Polynomial.C ((5 : ℤ) ^ corOneShiftExp) * (q - corOnePolyProd)).degree <
        corOnePolyProd.degree :=
    (Polynomial.degree_mul_le _ _).trans_lt
      ((add_le_add Polynomial.degree_C_le le_rfl).trans_lt (by simpa using hsub_lt))
  exact ⟨by rw [corOnePolyPert_def, Polynomial.Monic,
              Polynomial.leadingCoeff_add_of_degree_lt' hpert_lt]
            exact corOnePolyProd_monic.leadingCoeff,
    by rw [corOnePolyPert_def, Polynomial.natDegree_add_eq_left_of_degree_lt hpert_lt,
         corOnePolyProd_natDegree]⟩

private lemma corOnePolyPert_monic : corOnePolyPert.Monic :=
  corOnePolyPert_monic_and_natDegree.1

private lemma corOnePolyPert_natDegree : corOnePolyPert.natDegree = corOneDegree :=
  corOnePolyPert_monic_and_natDegree.2

private lemma four_dvd_one_sub_five_pow_shiftExp : (4 : ℤ) ∣ 1 - (5 : ℤ) ^ corOneShiftExp := by
  change ((4 : ℕ) : ℤ) ∣ 1 - (5 : ℤ) ^ corOneShiftExp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h5sq : ((5 : ℤ) : ZMod 4) ^ 2 = 1 := by decide
  rw [Int.cast_sub, Int.cast_one, Int.cast_pow,
    show corOneShiftExp = 2 * 15100 by rw [corOneShiftExp_eq],
    pow_mul, h5sq, one_pow, sub_self]

private lemma two_not_dvd_five_pow_shiftExp : ¬ (2 : ℤ) ∣ (5 : ℤ) ^ corOneShiftExp := by
  change ¬ ((2 : ℕ) : ℤ) ∣ (5 : ℤ) ^ corOneShiftExp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h5 : ((5 : ℤ) : ZMod 2) = 1 := by decide
  rw [Int.cast_pow, h5, one_pow]
  decide

private lemma corOnePolyPert_isEisenstein :
    corOnePolyPert.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have hrew :
      corOnePolyPert =
        Polynomial.C ((5 : ℤ) ^ corOneShiftExp) * (Polynomial.X ^ corOneDegree + Polynomial.C 2) +
          Polynomial.C (1 - (5 : ℤ) ^ corOneShiftExp) * corOnePolyProd := by
    rw [corOnePolyPert_def]; simp only [map_sub, map_one]; ring
  refine corOnePolyPert_monic.isEisensteinAt_of_mem_of_notMem
    (by rw [ne_eq, Ideal.span_singleton_eq_top]; decide) ?_ ?_
  · intro n hn
    rw [corOnePolyPert_natDegree] at hn
    rw [Ideal.mem_span_singleton, hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add, Polynomial.coeff_C]
    exact dvd_add (by split_ifs <;> simp) (dvd_mul_of_dvd_left
      (dvd_trans (by decide : (2 : ℤ) ∣ 4) four_dvd_one_sub_five_pow_shiftExp) _)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hrew, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [corOneDegree_eq]; omega),
      Polynomial.coeff_C_zero, zero_add]
    intro hdvd
    obtain ⟨k, hk⟩ := show (4 : ℤ) ∣ (5 : ℤ) ^ corOneShiftExp * 2 by
      simpa using dvd_sub hdvd
        (dvd_mul_of_dvd_left four_dvd_one_sub_five_pow_shiftExp (corOnePolyProd.coeff 0))
    exact two_not_dvd_five_pow_shiftExp ⟨k, by omega⟩

private lemma corOnePolyPert_irreducible : Irreducible corOnePolyPert :=
  corOnePolyPert_isEisenstein.irreducible
    ((Ideal.span_singleton_prime (show (2 : ℤ) ≠ 0 by decide)).mpr Int.prime_two)
    corOnePolyPert_monic.isPrimitive (by rw [corOnePolyPert_natDegree, corOneDegree_eq]; decide)

/-- Existence of a root `α : AlgebraicClosure ℚ` of the counterexample polynomial
`corOnePolyPert`. -/
theorem exists_corOnePolyPert_root :
    ∃ α : AlgebraicClosure ℚ, Polynomial.aeval α corOnePolyPert = 0 := by
  have hdeg : 0 < (corOnePolyPert.map (Int.castRingHom (AlgebraicClosure ℚ))).degree := by
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.degree_eq_natDegree corOnePolyPert_monic.ne_zero, corOnePolyPert_natDegree,
      corOneDegree_eq]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg.ne'
  refine ⟨α, ?_⟩
  rw [← Polynomial.eval_map_algebraMap, RingHom.ext_int (algebraMap ℤ (AlgebraicClosure ℚ))
    (Int.castRingHom (AlgebraicClosure ℚ))]
  exact hα

/-- Algebraic, integrality, non-torsion, minimal-polynomial, and degree invariants for any root
`α : AlgebraicClosure ℚ` of `corOnePolyPert`. -/
theorem corOnePolyPert_root_properties (α : AlgebraicClosure ℚ)
    (hα : Polynomial.aeval α corOnePolyPert = 0) :
    α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      minpoly ℚ α = corOnePolyPert.map (Int.castRingHom ℚ) ∧
      TauCeti.primitiveMinpoly α = corOnePolyPert ∧
      (minpoly ℚ α).natDegree = corOneDegree := by
  have hc0_ne : corOnePolyPert.coeff 0 ≠ 0 :=
    fun h0 ↦ corOnePolyPert_isEisenstein.notMem (h0 ▸ Submodule.zero_mem _)
  have hc0_even : (2 : ℤ) ∣ corOnePolyPert.coeff 0 :=
    Ideal.mem_span_singleton.mp
      (corOnePolyPert_isEisenstein.mem (by rw [corOnePolyPert_natDegree, corOneDegree_eq]; decide))
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h0 : Polynomial.aeval (0 : AlgebraicClosure ℚ) corOnePolyPert =
        (corOnePolyPert.coeff 0 : AlgebraicClosure ℚ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [h0, Int.cast_eq_zero] at hα
    exact hc0_ne hα
  have hα_int : IsIntegral ℤ α := ⟨corOnePolyPert, corOnePolyPert_monic, hα⟩
  have hprim : TauCeti.primitiveMinpoly α = corOnePolyPert :=
    TauCeti.primitiveMinpoly_eq_of_irreducible corOnePolyPert_irreducible
      (by simp [corOnePolyPert_monic.leadingCoeff]) hα
  have hminQ : minpoly ℚ α = corOnePolyPert.map (Int.castRingHom ℚ) := by
    have hirrQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      corOnePolyPert_monic.isPrimitive).mp corOnePolyPert_irreducible
    have hrootQ : Polynomial.aeval α (corOnePolyPert.map (Int.castRingHom ℚ)) = 0 := by
      simpa [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] using hα
    exact (minpoly.eq_of_irreducible_of_monic hirrQ hrootQ (corOnePolyPert_monic.map _)).symm
  have hα_not_fin : ¬ IsOfFinOrder α := by
    rintro hord
    rw [isOfFinOrder_iff_pow_eq_one] at hord
    obtain ⟨k, hk, hpow⟩ := hord
    have hdvdQ : corOnePolyPert.map (Int.castRingHom ℚ) ∣
        (Polynomial.X ^ k - 1 : ℤ[X]).map (Int.castRingHom ℚ) := by
      rw [← hminQ]
      refine minpoly.dvd ℚ α ?_
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      simp [hpow]
    obtain ⟨q, hq⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
      corOnePolyPert (Polynomial.X ^ k - 1 : ℤ[X]) corOnePolyPert_monic.isPrimitive).mpr hdvdQ
    have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hq
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk.ne',
      AddMonoidAlgebra.coeff_one_zero, zero_sub, Polynomial.mul_coeff_zero] at hc
    exact absurd (hc ▸ dvd_mul_of_dvd_left hc0_even (q.coeff 0)) (by decide)
  have hdeg : (minpoly ℚ α).natDegree = corOneDegree := by
    rw [hminQ, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      corOnePolyPert_natDegree]
  exact ⟨hα0, hα_int.tower_top.isAlgebraic, hα_int, hα_not_fin, hminQ, hprim, hdeg⟩

end CounterexampleConstruction

section FiveAdicDerivativeBounds

local instance instFactPrimeFivePoly : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma padicValInt_five_pow (k : ℕ) : padicValInt 5 ((5 : ℤ) ^ k) = k := by
  rw [padicValInt, Int.natAbs_pow, show (5 : ℤ).natAbs = 5 by rfl, Nat.multiplicity_prime_pow]

/-- Every integer `j ∈ [1, 60000]` is a root of `corOnePolyBot`. -/
theorem corOnePolyBot_eval_int (j : ℤ) (hj : j ∈ (Finset.Icc 1 corOneBaseCount).image Nat.cast) :
    corOnePolyBot.eval j = 0 := by
  rw [corOnePolyBot_def, Polynomial.eval_prod]
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.prod_eq_zero hk (by simp)

/-- Product formula for the derivative of `corOnePolyBot` evaluated at `j ∈ [1, 60000]`. -/
theorem corOnePolyBot_deriv_eval_eq_prod {j : ℕ} (hj : j ∈ Finset.Icc 1 corOneBaseCount) :
    corOnePolyBot.derivative.eval (j : ℤ) =
      ∏ i ∈ (Finset.Icc 1 corOneBaseCount).erase j, ((j : ℤ) - (i : ℤ)) := by
  have hfac : corOnePolyBot = (Polynomial.X - Polynomial.C (j : ℤ)) *
      ∏ i ∈ (Finset.Icc 1 corOneBaseCount).erase j, (Polynomial.X - Polynomial.C (i : ℤ)) := by
    rw [corOnePolyBot_def]
    exact (Finset.mul_prod_erase (Finset.Icc 1 corOneBaseCount)
      (fun i ↦ Polynomial.X - Polynomial.C (i : ℤ)) hj).symm
  have hderiv_lin : (Polynomial.X - Polynomial.C (j : ℤ)).derivative = 1 := by simp
  have heval_lin : (Polynomial.X - Polynomial.C (j : ℤ)).eval (j : ℤ) = 0 := by simp
  rw [hfac, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, hderiv_lin, heval_lin, Polynomial.eval_one, one_mul, zero_mul, add_zero]
  simp [Polynomial.eval_prod]

private lemma corOnePolyBot_deriv_eval_natAbs {j : ℕ} (hj : j ∈ Finset.Icc 1 corOneBaseCount) :
    (corOnePolyBot.derivative.eval (j : ℤ)).natAbs =
      Nat.factorial (j - 1) * Nat.factorial (corOneBaseCount - j) := by
  have ⟨hj_ge, hj_le⟩ := Finset.mem_Icc.mp hj
  rw [corOnePolyBot_deriv_eval_eq_prod hj, Int.natAbs_prod]
  have hsplit :
      (Finset.Icc 1 corOneBaseCount).erase j = Finset.Ico 1 j ∪ Finset.Ioc j corOneBaseCount := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega)]
  have hprod1 : ∏ i ∈ Finset.Ico 1 j, ((j : ℤ) - (i : ℤ)).natAbs = Nat.factorial (j - 1) := by
    have heq : ∏ i ∈ Finset.Ico 1 j, ((j : ℤ) - (i : ℤ)).natAbs = ∏ k ∈ Finset.Ico 1 j, k :=
      Finset.prod_bij (fun i _ ↦ j - i) (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun _ h1 _ h2 h ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
        (fun k hk ↦ ⟨j - k, by rw [Finset.mem_Ico] at hk ⊢; omega, by
          rw [Finset.mem_Ico] at hk; omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          rw [show (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) by omega, Int.natAbs_natCast])
    rw [heq, show j = (j - 1) + 1 by omega, Finset.prod_Ico_id_eq_factorial, Nat.add_sub_cancel]
  have hprod2 :
      ∏ i ∈ Finset.Ioc j corOneBaseCount, ((j : ℤ) - (i : ℤ)).natAbs =
        Nat.factorial (corOneBaseCount - j) := by
    have heq : ∏ i ∈ Finset.Ioc j corOneBaseCount, ((j : ℤ) - (i : ℤ)).natAbs =
        ∏ k ∈ Finset.Ico 1 (corOneBaseCount - j + 1), k :=
      Finset.prod_bij (fun i _ ↦ i - j)
        (fun i hi ↦ by rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Ico]; omega)
        (fun _ h1 _ h2 h ↦ by rw [Finset.mem_Ioc] at h1 h2; omega)
        (fun k hk ↦ ⟨j + k, by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega, by omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_Ioc] at hi
          rw [show (j : ℤ) - (i : ℤ) = -((i - j : ℕ) : ℤ) by omega,
            Int.natAbs_neg, Int.natAbs_natCast])
    rw [heq, Finset.prod_Ico_id_eq_factorial]
  rw [hprod1, hprod2]

private lemma padicValInt_prod_eq_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℤ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValInt.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma padicValInt_corOnePolyRam_eval_le (j : ℕ) (hj1 : 1 ≤ j) :
    corOnePolyRam.eval (j : ℤ) ≠ 0 ∧ padicValInt 5 (corOnePolyRam.eval (j : ℤ)) ≤ 95 := by
  have hterm : ∀ n ∈ corOneNset, (j : ℤ) ^ n - 5 ≠ 0 ∧ padicValInt 5 ((j : ℤ) ^ n - 5) ≤ 1 := by
    intro n hn
    have hn3 : 3 ≤ n := (mem_corOneNset_props hn).1
    have hne : (j : ℤ) ^ n - 5 ≠ 0 := by
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simp
      · have : (8 : ℤ) ≤ (j : ℤ) ^ n := (by norm_num : (8 : ℤ) = 2 ^ 3).trans_le
          ((pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hj2) 3).trans
            (pow_le_pow_right₀ (by omega) hn3))
        omega
    refine ⟨hne, ?_⟩
    by_cases h5 : (5 : ℤ) ∣ (j : ℤ)
    · have h25 : (25 : ℤ) ∣ (j : ℤ) ^ n := (by decide : (25 : ℤ) ∣ 5 ^ 3).trans
        ((pow_dvd_pow 5 hn3).trans (pow_dvd_pow_of_dvd h5 n))
      by_contra hgt
      push Not at hgt
      have h1 : (25 : ℤ) ∣ 5 := by
        simpa using dvd_sub h25 ((padicValInt_dvd_iff 2 ((j : ℤ) ^ n - 5)).mpr (Or.inr hgt))
      revert h1
      decide
    · rw [padicValInt.eq_zero_of_not_dvd fun hd ↦ h5 (Int.Prime.dvd_pow' Nat.prime_five
        (by simpa using dvd_add hd (dvd_refl (5 : ℤ))))]
      omega
  simp only [corOnePolyRam_def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun n hn ↦ (hterm n hn).1, ?_⟩
  rw [padicValInt_prod_eq_sum 5 corOneNset _ fun n hn ↦ (hterm n hn).1]
  exact (Finset.sum_le_sum fun n hn ↦ (hterm n hn).2).trans_eq (by simp [corOneNset_card])

/-- Nonvanishing and `5`-adic valuation upper bound (`≤ 15095`) for the derivative of
`corOnePolyProd` at each `j ∈ [1, 60000]`. -/
theorem corOnePolyProd_deriv_eval_bound {j : ℕ} (hj : j ∈ Finset.Icc 1 corOneBaseCount) :
    corOnePolyProd.derivative.eval (j : ℤ) ≠ 0 ∧
      padicValInt 5 (corOnePolyProd.derivative.eval (j : ℤ)) ≤ 15095 := by
  have hf0_deriv : corOnePolyProd.derivative.eval (j : ℤ) =
      corOnePolyBot.derivative.eval (j : ℤ) * corOnePolyRam.eval (j : ℤ) := by
    rw [corOnePolyProd_def, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, corOnePolyBot_eval_int j (Finset.mem_image_of_mem _ hj),
      zero_mul, add_zero]
  have hg1_natAbs := corOnePolyBot_deriv_eval_natAbs hj
  have hg1_ne : corOnePolyBot.derivative.eval (j : ℤ) ≠ 0 := by
    rw [← Int.natAbs_ne_zero, hg1_natAbs]
    exact mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  obtain ⟨hg2_ne, hg2_val⟩ := padicValInt_corOnePolyRam_eval_le j (Finset.mem_Icc.mp hj).1
  have hfac_dvd :
      Nat.factorial (j - 1) * Nat.factorial (corOneBaseCount - j) ∣
        Nat.factorial corOneBaseCount :=
    (Nat.factorial_mul_factorial_dvd_factorial_add (j - 1) (corOneBaseCount - j)).trans
      (Nat.factorial_dvd_factorial (by have := (Finset.mem_Icc.mp hj).2; omega))
  have hg1_val : padicValInt 5 (corOnePolyBot.derivative.eval (j : ℤ)) ≤ 15000 := by
    have hle := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero corOneBaseCount)).mpr hfac_dvd 5
    rw [← Nat.multiplicity_eq_factorization Nat.prime_five,
      ← Nat.multiplicity_eq_factorization Nat.prime_five] at hle
    have hmink := PaperLib.Nat.padicValNat_factorial_le_div_pred 5 (N := corOneBaseCount)
      (by rw [corOneBaseCount_eq]; decide)
    rw [Nat.padicValNat_def] at hmink
    rw [padicValInt, hg1_natAbs]
    exact hle.trans (hmink.trans (by rw [corOneBaseCount_eq]; decide))
  rw [hf0_deriv]
  exact ⟨mul_ne_zero hg1_ne hg2_ne, by rw [padicValInt.mul hg1_ne hg2_ne]; omega⟩

end FiveAdicDerivativeBounds

section ArchimedeanUpperBound

private lemma l1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).l1Norm ≤ ∏ i ∈ s, (f i).l1Norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.l1Norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Polynomial.l1Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (Polynomial.l1Norm_nonneg _))

private lemma mahlerMeasure_corOnePolyPert_le {α : AlgebraicClosure ℚ}
    (hprim : TauCeti.primitiveMinpoly α = corOnePolyPert) :
    TauCeti.mahlerMeasure α ≤
      (5 : ℝ) ^ corOneShiftExp *
        (4 * ((corOneBaseCount : ℝ) + 1) ^ corOneBaseCount * (6 : ℝ) ^ corOneNset.card) := by
  rw [TauCeti.mahlerMeasure_def, hprim]
  let fC : ℂ[X] := corOnePolyProd.map (Int.castRingHom ℂ)
  let pC : ℂ[X] := corOnePolyPert.map (Int.castRingHom ℂ)
  let B : ℝ := ((corOneBaseCount : ℝ) + 1) ^ corOneBaseCount * (6 : ℝ) ^ corOneNset.card
  have hm_le : pC.mahlerMeasure ≤ pC.l1Norm := by
    rw [Polynomial.l1Norm_eq_sum_support]
    exact pC.mahlerMeasure_le_sum_norm_coeff
  have hmap1 : corOnePolyBot.map (Int.castRingHom ℂ) =
      ∏ j ∈ Finset.Icc 1 corOneBaseCount, (Polynomial.X - Polynomial.C (j : ℂ)) := by
    rw [corOnePolyBot_def, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hf1_le : (corOnePolyBot.map (Int.castRingHom ℂ)).l1Norm ≤
      ((corOneBaseCount : ℝ) + 1) ^ corOneBaseCount := by
    rw [hmap1]
    refine (l1Norm_prod_le _ _).trans ((Finset.prod_le_prod₀
      (g := fun _ ↦ (corOneBaseCount : ℝ) + 1)
      (fun _ _ ↦ Polynomial.l1Norm_nonneg _) fun j hj ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Nat.card_Icc]; simp [corOneBaseCount_eq]))
    have hj_le : (j : ℝ) ≤ (corOneBaseCount : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    calc (Polynomial.X - Polynomial.C (j : ℂ)).l1Norm
        ≤ (Polynomial.X : ℂ[X]).l1Norm + (Polynomial.C (j : ℂ)).l1Norm :=
          Polynomial.l1Norm_sub_le _ _
      _ = 1 + (j : ℝ) := by rw [Polynomial.l1Norm_X, Polynomial.l1Norm_C]; simp
      _ ≤ (corOneBaseCount : ℝ) + 1 := by linarith
  have hmap2 : corOnePolyRam.map (Int.castRingHom ℂ) =
      ∏ n ∈ corOneNset, (Polynomial.X ^ n - Polynomial.C (5 : ℂ)) := by
    rw [corOnePolyRam_def, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun n _ ↦ by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      norm_num
  have hf2_le : (corOnePolyRam.map (Int.castRingHom ℂ)).l1Norm ≤ (6 : ℝ) ^ corOneNset.card := by
    rw [hmap2]
    refine (l1Norm_prod_le _ _).trans ((Finset.prod_le_prod₀
      (fun _ _ ↦ Polynomial.l1Norm_nonneg _) fun n _ ↦ (Polynomial.l1Norm_sub_le _ _).trans_eq
      (by rw [Polynomial.l1Norm_X_pow, Polynomial.l1Norm_C]; norm_num)).trans_eq
      (Finset.prod_const _))
  have hfC_le : fC.l1Norm ≤ B := by
    rw [show fC = corOnePolyBot.map (Int.castRingHom ℂ) * corOnePolyRam.map (Int.castRingHom ℂ) by
      simp [fC, corOnePolyProd_def, Polynomial.map_mul]]
    exact (Polynomial.l1Norm_mul_le _ _).trans
      (mul_le_mul hf1_le hf2_le (Polynomial.l1Norm_nonneg _) (by positivity))
  have hpC_eq : pC = fC + Polynomial.C ((5 : ℂ) ^ corOneShiftExp) *
      (Polynomial.X ^ corOneDegree + Polynomial.C (2 : ℂ) - fC) := by
    rw [show pC = corOnePolyPert.map (Int.castRingHom ℂ) from rfl, corOnePolyPert_def,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp [fC]
  have h5_norm : (Polynomial.C ((5 : ℂ) ^ corOneShiftExp)).l1Norm = (5 : ℝ) ^ corOneShiftExp := by
    rw [Polynomial.l1Norm_C, norm_pow]
    simp
  have hxd2_le : (Polynomial.X ^ corOneDegree + Polynomial.C (2 : ℂ)).l1Norm ≤ 3 :=
    (Polynomial.l1Norm_add_le _ _).trans
      (by rw [Polynomial.l1Norm_X_pow, Polynomial.l1Norm_C]; norm_num)
  have hB_ge : (3 : ℝ) ≤ B := by
    have h1 : (3 : ℝ) ≤ ((corOneBaseCount : ℝ) + 1) ^ corOneBaseCount :=
      (show (3 : ℝ) ≤ (corOneBaseCount : ℝ) + 1 by rw [corOneBaseCount_eq]; norm_num).trans
        (le_self_pow₀ (by rw [corOneBaseCount_eq]; norm_num)
          (by rw [corOneBaseCount_eq]; decide))
    have h2 : (1 : ℝ) ≤ (6 : ℝ) ^ corOneNset.card := one_le_pow₀ (by norm_num)
    dsimp only [B]
    nlinarith
  have h5M_ge : (1 : ℝ) ≤ (5 : ℝ) ^ corOneShiftExp := one_le_pow₀ (by norm_num)
  have hpert_norm : (Polynomial.C ((5 : ℂ) ^ corOneShiftExp) *
      (Polynomial.X ^ corOneDegree + Polynomial.C (2 : ℂ) - fC)).l1Norm ≤
        (5 : ℝ) ^ corOneShiftExp * (3 + B) := by
    refine (Polynomial.l1Norm_mul_le _ _).trans ?_
    rw [h5_norm]
    exact mul_le_mul_of_nonneg_left
      ((Polynomial.l1Norm_sub_le _ _).trans (add_le_add hxd2_le hfC_le)) (by positivity)
  refine hm_le.trans ?_
  calc pC.l1Norm
      ≤ fC.l1Norm + (Polynomial.C ((5 : ℂ) ^ corOneShiftExp) *
          (Polynomial.X ^ corOneDegree + Polynomial.C (2 : ℂ) - fC)).l1Norm := by
        rw [hpC_eq]; exact Polynomial.l1Norm_add_le _ _
    _ ≤ B + (5 : ℝ) ^ corOneShiftExp * (3 + B) := add_le_add hfC_le hpert_norm
    _ ≤ (5 : ℝ) ^ corOneShiftExp * B + (5 : ℝ) ^ corOneShiftExp * (B + B) := by nlinarith
    _ = (5 : ℝ) ^ corOneShiftExp * (3 * B) := by ring
    _ ≤ (5 : ℝ) ^ corOneShiftExp * (4 * B) := by gcongr; linarith
    _ = (5 : ℝ) ^ corOneShiftExp *
          (4 * ((corOneBaseCount : ℝ) + 1) ^ corOneBaseCount * (6 : ℝ) ^ corOneNset.card) := by
        dsimp only [B]; ring

/-- Logarithmic upper bound `log corOneDegree < 17 * log 2`. -/
theorem log_corOneDegree_lt : Real.log (corOneDegree : ℝ) < 17 * Real.log 2 := by
  have h1 := Real.log_lt_log (by rw [corOneDegree_eq]; positivity)
    (show (corOneDegree : ℝ) < (2 : ℝ) ^ 17 by rw [corOneDegree_eq]; norm_num)
  rw [Real.log_pow] at h1
  norm_num at h1
  exact h1

/-- Logarithmic Mahler-measure upper bound for a root of `corOnePolyPert`. -/
theorem log_mahlerMeasure_corOnePolyPert_lt {α : AlgebraicClosure ℚ}
    (hprim : TauCeti.primitiveMinpoly α = corOnePolyPert) :
    Real.log (TauCeti.mahlerMeasure α) <
      ((corOneShiftExp : ℝ) * 7 / 3 + (corOneBaseCount : ℝ) * 16 + 95 * 3 + 2) * Real.log 2 := by
  have hlog := Real.log_le_log (zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure α))
    (mahlerMeasure_corOnePolyPert_le hprim)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : Real.log 5 < (7 / 3 : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) (show (5 : ℝ) ^ 3 < (2 : ℝ) ^ 7 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogc : Real.log ((corOneBaseCount : ℝ) + 1) < 16 * Real.log 2 := by
    have h1 := Real.log_lt_log (by rw [corOneBaseCount_eq]; positivity)
      (show (corOneBaseCount : ℝ) + 1 < (2 : ℝ) ^ 16 by rw [corOneBaseCount_eq]; norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hlog6 : Real.log 6 < 3 * Real.log 2 := by
    have h1 := Real.log_lt_log (by norm_num) (show (6 : ℝ) < (2 : ℝ) ^ 3 by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    corOneNset_card] at hlog
  norm_num at hlog
  have hc₀_pos : (0 : ℝ) < (corOneBaseCount : ℝ) := by rw [corOneBaseCount_eq]; norm_num
  have hM_nonneg : (0 : ℝ) ≤ (corOneShiftExp : ℝ) := by positivity
  nlinarith

/-- Logarithmic discriminant upper bound for a root of `corOnePolyPert`. -/
theorem log_discr_corOnePolyPert_lt {α : AlgebraicClosure ℚ}
    (hα : IsAlgebraic ℚ α) (hprim : TauCeti.primitiveMinpoly α = corOnePolyPert)
    (hdeg : (minpoly ℚ α).natDegree = corOneDegree) :
    Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| <
      2 * (corOneDegree : ℝ) *
          ((corOneShiftExp : ℝ) * 7 / 3 + (corOneBaseCount : ℝ) * 16 + 95 * 3 + 2) *
          Real.log 2 +
        (corOneDegree : ℝ) * 17 * Real.log 2 := by
  have habs_pos : (0 : ℝ) < |((TauCeti.primitiveMinpoly α).discr : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_primitiveMinpoly_ne_zero hα))
  have hM_ge : 1 ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hlog := Real.log_le_log habs_pos (abs_discr_primitiveMinpoly_le hα)
  rw [hdeg, Real.log_mul (by rw [corOneDegree_eq]; positivity)
      (pow_ne_zero _ (zero_lt_one.trans_le hM_ge).ne'), Real.log_pow, Real.log_pow] at hlog
  have hexp : ((2 * corOneDegree - 2 : ℕ) : ℝ) ≤ 2 * (corOneDegree : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * corOneDegree) 2
  have hlogM_nonneg : 0 ≤ Real.log (TauCeti.mahlerMeasure α) := Real.log_nonneg hM_ge
  have hlogd := log_corOneDegree_lt
  have hlogM := log_mahlerMeasure_corOnePolyPert_lt hprim
  have hd_pos : (0 : ℝ) < (corOneDegree : ℝ) := by rw [corOneDegree_eq]; positivity
  nlinarith

end ArchimedeanUpperBound

end Papers.arxiv_2507_20141
