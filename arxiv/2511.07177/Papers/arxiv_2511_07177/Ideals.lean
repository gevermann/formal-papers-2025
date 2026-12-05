module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Aïd, "A Choice-free look at
   algebraic extensions of valuations", arXiv:2511.07177, https://arxiv.org/abs/2511.07177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Jacobson Radical and Ideals of the Relative Integral Closure

This module formalizes Section 2 of Cédric Aïd's *"A Choice-free look at algebraic extensions of
valuations"* (`arXiv:2511.07177`), studying reducedness, the Jacobson radical `Ring.jacobson R`,
and prime and maximal ideals of the relative integral closure
`R = integralClosure v.valuationSubring L` of a valuation ring in a field extension `L / K`.

## Main declarations

* `Papers.arxiv_2511_07177.isReduced_iff_no_nonzero_nilpotent`: characterization of reduced
  commutative rings via the absence of nonzero nilpotent elements.
* `Papers.arxiv_2511_07177.mem_jacobson_iff_forall_isUnit` and
  `Papers.arxiv_2511_07177.jacobson_eq_setOf_isUnit`: elementwise characterization
  `J(R) = {r ∈ R | ∀ s ∈ R, IsUnit (1 + r * s)}` of the Jacobson radical.
* `Papers.arxiv_2511_07177.jacobson_le_of_isMaximal`: containment `J(R) ≤ I` for every
  maximal ideal `I` of `R`.
* `Papers.arxiv_2511_07177.isRadical_jacobson`: radicality of the Jacobson radical `J(R)`.
* `Papers.arxiv_2511_07177.jacobson_comap_valuationSubring`: contraction identity
  `J(R) ∩ O_v = m_v` for the relative integral closure `R` of `O_v` in any field extension `L / K`.
* `Papers.arxiv_2511_07177.isMaximal_of_isPrime_of_comap_eq`: any prime ideal `I` of `R`
  contracting to `m_v` in `O_v` is maximal.
* `Papers.arxiv_2511_07177.comap_eq_maximalIdeal_of_isMaximal`: any maximal ideal `I` of `R`
  contracts to `m_v` in `O_v`.

## Source correspondence

Corresponds to Section 2 (`Ideals`) of `valuation_extensions.tex`
(`arXiv:2511.07177`):
* Definition 2.1: `isReduced_iff_no_nonzero_nilpotent`.
* Definition 2.2: `mem_jacobson_iff_forall_isUnit`, `jacobson_eq_setOf_isUnit`.
* Lemma `\label{in}`: `jacobson_le_of_isMaximal`.
* Proposition `\label{rad}`: `isRadical_jacobson`.
* Lemma `\label{int}`: `jacobson_comap_valuationSubring`.
* Proposition `\label{prime}`: `isMaximal_of_isPrime_of_comap_eq`.
* Proposition `\label{ex}`: `comap_eq_maximalIdeal_of_isMaximal`.

## Formalization Notes

None.
-/

public section

open IsLocalRing Polynomial

namespace Papers.arxiv_2511_07177

section GeneralRing

/-- A commutative ring is reduced if and only if it has no nonzero nilpotent elements. -/
theorem isReduced_iff_no_nonzero_nilpotent (R : Type*) [CommRing R] :
    IsReduced R ↔ ∀ x : R, IsNilpotent x → x = 0 :=
  isReduced_iff R

/-- Elementwise characterization of the Jacobson radical of a commutative ring:
`r ∈ J(R)` if and only if `1 + r * s` is a unit for every `s ∈ R`. -/
theorem mem_jacobson_iff_forall_isUnit {R : Type*} [CommRing R] (r : R) :
    r ∈ Ring.jacobson R ↔ ∀ s : R, IsUnit (1 + r * s) :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right

/-- Set-level description of the Jacobson radical `J(R) = {r ∈ R | ∀ s ∈ R, IsUnit (1 + r * s)}`. -/
theorem jacobson_eq_setOf_isUnit (R : Type*) [CommRing R] :
    (Ring.jacobson R : Set R) = { r : R | ∀ s : R, IsUnit (1 + r * s) } :=
  Set.ext fun r ↦ mem_jacobson_iff_forall_isUnit r

/-- The Jacobson radical of a commutative ring is contained in every maximal ideal. -/
theorem jacobson_le_of_isMaximal {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    Ring.jacobson R ≤ I := by
  intro r hr
  by_contra hrI
  obtain ⟨s, m, hmI, hrs⟩ := Ideal.IsMaximal.exists_inv ‹I.IsMaximal› hrI
  have hu : IsUnit (1 + r * (-s)) := (mem_jacobson_iff_forall_isUnit r).mp hr (-s)
  have hmem : 1 + r * (-s) ∈ I := by
    have heq : 1 + r * (-s) = m := by linear_combination -hrs
    rwa [heq]
  exact ‹I.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem I hmem hu)

/-- The Jacobson radical of a commutative ring is a radical ideal. -/
theorem isRadical_jacobson (R : Type*) [CommRing R] : (Ring.jacobson R).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 one_lt_two]
  intro r hr
  rw [mem_jacobson_iff_forall_isUnit]
  intro s
  have hsq : IsUnit (1 + r ^ 2 * (-s ^ 2)) :=
    (mem_jacobson_iff_forall_isUnit (r ^ 2)).mp hr (-s ^ 2)
  have hmul : (1 + r * s) * (1 - r * s) = 1 + r ^ 2 * (-s ^ 2) := by ring
  rw [← hmul] at hsq
  exact isUnit_of_mul_isUnit_left hsq

end GeneralRing

section RelativeIntegralClosure

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

private theorem isUnit_unit_add_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    {u m : A} (hu : IsUnit u) (hm : m ∈ maximalIdeal A) : IsUnit (u + m) := by
  by_contra hnot
  have hsum : u + m ∈ maximalIdeal A := (mem_maximalIdeal (u + m)).mpr hnot
  have hu_mem : u ∈ maximalIdeal A := by
    simpa only [add_sub_cancel_right] using (maximalIdeal A).sub_mem hsum hm
  exact ((mem_maximalIdeal u).mp hu_mem) hu

private theorem mem_jacobson_of_mem_maximalIdeal (v : Valuation K Γ₀)
    {r : v.valuationSubring} (hr : r ∈ maximalIdeal v.valuationSubring) :
    algebraMap v.valuationSubring (integralClosure v.valuationSubring L) r ∈
      Ring.jacobson (integralClosure v.valuationSubring L) := by
  classical
  let R := integralClosure v.valuationSubring L
  rw [mem_jacobson_iff_forall_isUnit]
  intro s
  obtain ⟨p, hpMonic, hpEval⟩ := integralClosure.isIntegral s
  set n := p.natDegree
  let f : (v.valuationSubring)[X] :=
    X ^ n + ∑ i ∈ Finset.range n, C (r ^ (n - i) * p.coeff i) * X ^ i
  let rs : R := algebraMap v.valuationSubring R r * s
  have hfaeval : aeval rs f = 0 := by
    have hp_sum : s ^ n + ∑ i ∈ Finset.range n,
        algebraMap v.valuationSubring R (p.coeff i) * s ^ i = 0 := by
      have h := hpEval
      rw [eval₂_eq_sum_range, Finset.sum_range_succ, hpMonic.coeff_natDegree, map_one, one_mul,
        add_comm] at h
      exact h
    have hpow : ∀ i ∈ Finset.range n,
        algebraMap v.valuationSubring R (r ^ (n - i) * p.coeff i) * rs ^ i =
          algebraMap v.valuationSubring R (r ^ n) *
            (algebraMap v.valuationSubring R (p.coeff i) * s ^ i) := by
      intro i hi
      have hin : i ≤ n := (Finset.mem_range.mp hi).le
      simp only [rs, map_mul, map_pow, mul_pow]
      have hexp : (algebraMap v.valuationSubring R r) ^ (n - i) *
          (algebraMap v.valuationSubring R r) ^ i = (algebraMap v.valuationSubring R r) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      calc
        (algebraMap v.valuationSubring R r) ^ (n - i) *
            algebraMap v.valuationSubring R (p.coeff i) *
            ((algebraMap v.valuationSubring R r) ^ i * s ^ i)
          = ((algebraMap v.valuationSubring R r) ^ (n - i) *
              (algebraMap v.valuationSubring R r) ^ i) *
              (algebraMap v.valuationSubring R (p.coeff i) * s ^ i) := by ring
        _ = (algebraMap v.valuationSubring R r) ^ n *
              (algebraMap v.valuationSubring R (p.coeff i) * s ^ i) := by rw [hexp]
    simp only [f, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      simpa only [map_mul, map_pow] using hpow i hi, ← Finset.mul_sum]
    have hrsn : rs ^ n = (algebraMap v.valuationSubring R r) ^ n * s ^ n := mul_pow _ _ n
    rw [hrsn, ← mul_add, ← map_pow, hp_sum, mul_zero]
  let g : (v.valuationSubring)[X] := f.comp (X - 1)
  have hgaeval : aeval (1 + rs) g = 0 := by
    rw [aeval_comp, map_sub, aeval_X, map_one, add_sub_cancel_left, hfaeval]
  have hc0_eq : g.coeff 0 =
      (-1 : v.valuationSubring) ^ n +
        ∑ i ∈ Finset.range n, r ^ (n - i) * p.coeff i * (-1 : v.valuationSubring) ^ i := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_one, zero_sub]
    simp only [f, eval_add, eval_pow, eval_X]
    congr 1
    let ev : (v.valuationSubring)[X] →+ v.valuationSubring :=
      { toFun := eval (-1), map_zero' := eval_zero, map_add' := fun _ _ ↦ eval_add }
    change ev (∑ i ∈ Finset.range n, C (r ^ (n - i) * p.coeff i) * X ^ i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ev]
  have hm_mem : ∑ i ∈ Finset.range n, r ^ (n - i) * p.coeff i * (-1 : v.valuationSubring) ^ i ∈
      maximalIdeal v.valuationSubring := by
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hpos : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have hpow_mem : r ^ (n - i) ∈ maximalIdeal v.valuationSubring := by
      rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
      exact (maximalIdeal v.valuationSubring).mul_mem_right _ hr
    exact (maximalIdeal v.valuationSubring).mul_mem_right _
      ((maximalIdeal v.valuationSubring).mul_mem_right _ hpow_mem)
  have hc0_unit : IsUnit (g.coeff 0) := by
    rw [hc0_eq]
    exact isUnit_unit_add_maximalIdeal (IsUnit.pow n isUnit_one.neg) hm_mem
  have hdecomp := congrArg (aeval (1 + rs)) (X_mul_divX_add g)
  simp only [map_add, map_mul, aeval_X, aeval_C, hgaeval] at hdecomp
  let c0Inv : v.valuationSubring := (hc0_unit.unit⁻¹ : (v.valuationSubring)ˣ)
  have hc0_mul : algebraMap v.valuationSubring R (g.coeff 0) *
      algebraMap v.valuationSubring R c0Inv = 1 := by
    rw [← map_mul]
    have h1 : g.coeff 0 * c0Inv = 1 := hc0_unit.mul_val_inv
    rw [h1, map_one]
  let invElem : R := -(algebraMap v.valuationSubring R c0Inv * aeval (1 + rs) g.divX)
  have hmul : (1 + rs) * invElem = 1 := by
    calc
      (1 + rs) * invElem
        = -((1 + rs) * aeval (1 + rs) g.divX) * algebraMap v.valuationSubring R c0Inv := by
          simp only [invElem]; ring
      _ = -(-(algebraMap v.valuationSubring R (g.coeff 0))) *
            algebraMap v.valuationSubring R c0Inv := by
          rw [eq_neg_of_add_eq_zero_left hdecomp]
      _ = algebraMap v.valuationSubring R (g.coeff 0) *
            algebraMap v.valuationSubring R c0Inv := by ring
      _ = 1 := hc0_mul
  exact ⟨⟨1 + rs, invElem, hmul, mul_comm (1 + rs) invElem ▸ hmul⟩, rfl⟩

/-- For a valuation `v` on `K` and any field extension `L / K` with relative integral closure
`R = integralClosure v.valuationSubring L`, the contraction of `J(R)` to `O_v` equals `m_v`. -/
theorem jacobson_comap_valuationSubring (v : Valuation K Γ₀) :
    (Ring.jacobson (integralClosure v.valuationSubring L)).comap
      (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring := by
  ext r
  rw [Ideal.mem_comap]
  refine ⟨fun hr ↦ ?_, fun hr ↦ mem_jacobson_of_mem_maximalIdeal v hr⟩
  by_contra hr_not
  have hunit : IsUnit r := notMem_maximalIdeal.mp hr_not
  let rInv : v.valuationSubring := (hunit.unit⁻¹ : (v.valuationSubring)ˣ)
  have h0 : (1 : integralClosure v.valuationSubring L) +
      algebraMap v.valuationSubring (integralClosure v.valuationSubring L) r *
        algebraMap v.valuationSubring (integralClosure v.valuationSubring L) (-rInv) = 0 := by
    rw [← map_mul, ← map_one (algebraMap v.valuationSubring _), ← map_add]
    have h1 : r * (-rInv) = -1 := by
      rw [mul_neg, hunit.mul_val_inv]
    rw [h1, add_neg_cancel, map_zero]
  have hu := (mem_jacobson_iff_forall_isUnit _).mp hr
    (algebraMap v.valuationSubring (integralClosure v.valuationSubring L) (-rInv))
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- Let `R = integralClosure v.valuationSubring L`. Any prime ideal `I` of `R` satisfying
`I ∩ O_v = m_v` is a maximal ideal of `R`. -/
theorem isMaximal_of_isPrime_of_comap_eq (v : Valuation K Γ₀)
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring) :
    I.IsMaximal := by
  classical
  let R := integralClosure v.valuationSubring L
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  let _ : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine { exists_pair_ne := ⟨0, 1, zero_ne_one⟩, mul_comm := mul_comm, mul_inv_cancel := ?_ }
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hxI : x ∉ I := fun hx ↦ hq ((Ideal.Quotient.eq_zero_iff_mem).mpr hx)
  obtain ⟨F, hFMonic, hFEval⟩ := integralClosure.isIntegral x
  let φ : v.valuationSubring →+* R ⧸ I := π.comp (algebraMap v.valuationSubring R)
  let f : (R ⧸ I)[X] := F.map φ
  have hfMonic : f.Monic := hFMonic.map φ
  have hf0 : f ≠ 0 := hfMonic.ne_zero
  have hfx : f.eval (π x) = 0 := by
    have h := congrArg π hFEval
    rw [map_zero] at h
    simpa only [f, φ, eval_map, ← hom_eval₂] using h
  set j := f.rootMultiplicity 0
  obtain ⟨G, hfG, hG0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  simp only [map_zero, sub_zero] at hfG hG0
  have hGx : G.eval (π x) = 0 := by
    have hmul : (π x) ^ j * G.eval (π x) = 0 := by
      have hev := congrArg (eval (π x)) hfG
      simpa only [eval_mul, eval_pow, eval_X, hfx] using hev.symm
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero j hq)
  have hGcoeff_ne : G.coeff 0 ≠ 0 := by
    intro h0
    exact hG0 (X_dvd_iff.mpr h0)
  have hfcoeff : f.coeff j = G.coeff 0 := by
    have hc := congrArg (fun p : (R ⧸ I)[X] ↦ p.coeff j) hfG
    simpa only [j, coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self] using hc
  have haj_not_I : algebraMap v.valuationSubring R (F.coeff j) ∉ I := by
    intro hmem
    apply hGcoeff_ne
    rw [← hfcoeff]
    simp only [f, coeff_map, φ, RingHom.comp_apply]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have haj_not_m : F.coeff j ∉ maximalIdeal v.valuationSubring := by
    intro hmem
    apply haj_not_I
    rw [← hI, Ideal.mem_comap] at hmem
    exact hmem
  have haj_unit : IsUnit (F.coeff j) := notMem_maximalIdeal.mp haj_not_m
  have hGc0_unit : IsUnit (G.coeff 0) := by
    rw [← hfcoeff]
    simp only [f, coeff_map, φ, RingHom.comp_apply]
    exact haj_unit.map φ
  have hGdecomp := congrArg (eval (π x)) (X_mul_divX_add G)
  simp only [eval_add, eval_mul, eval_X, eval_C, hGx] at hGdecomp
  let c0Inv : R ⧸ I := (hGc0_unit.unit⁻¹ : (R ⧸ I)ˣ)
  refine ⟨-(c0Inv * G.divX.eval (π x)), ?_⟩
  calc
    π x * -(c0Inv * G.divX.eval (π x))
      = -(π x * G.divX.eval (π x)) * c0Inv := by ring
    _ = -(-(G.coeff 0)) * c0Inv := by rw [eq_neg_of_add_eq_zero_left hGdecomp]
    _ = G.coeff 0 * c0Inv := by ring
    _ = 1 := hGc0_unit.mul_val_inv

/-- Let `R = integralClosure v.valuationSubring L`. Every maximal ideal `I` of `R` satisfies
`I ∩ O_v = m_v`. -/
theorem comap_eq_maximalIdeal_of_isMaximal (v : Valuation K Γ₀)
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsMaximal] :
    I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap] at hx
    by_contra hx_not
    have hunit : IsUnit (algebraMap v.valuationSubring (integralClosure v.valuationSubring L) x) :=
      (notMem_maximalIdeal.mp hx_not).map _
    exact ‹I.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem I hx hunit)
  · rw [← jacobson_comap_valuationSubring (L := L) v]
    exact Ideal.comap_mono (jacobson_le_of_isMaximal I)

end RelativeIntegralClosure

end Papers.arxiv_2511_07177
