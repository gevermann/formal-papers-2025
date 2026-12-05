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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2507_20141.Defs
public import Papers.arxiv_2507_20141.PadicValuation
public import TauCeti.FieldTheory.Minpoly.Primitive

import PaperLib.RingTheory.Henselian.LocalAlgebra.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.LocalField.Eisenstein.PowerBasis
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Counterexamples and Source Discrepancies for `arXiv:2507.20141`

This module formalizes Henselian lifting, Eisenstein local-field, and $p$-adic valuation helpers
together with genuine-carrier counterexamples disproving the non-partition and discriminant
double-counting claims in Anup B. Dixit and Sushant Kala, *A $p$-adic criterion for Lehmer's
conjecture* (`arXiv:2507.20141`), under standard Lean axioms:

* Non-partition of $\mathcal{S}_K(\alpha)$ and double-counting of
  $\mathrm{ord}_p D(m_\alpha)$ across $\mathcal{Q}_{p,\alpha}$ in the proof of Theorem
  `\ref{Main Theorem 3}` (`p-adic.tex` lines 442 and 465), demonstrated via $\alpha = 2^{1/3}$.

The companion modules `ErrataPoly.lean` (`Papers.arxiv_2507_20141.ErrataPoly`) and
`ErrataCorollaryOne.lean` (`Papers.arxiv_2507_20141.ErrataCorollaryOne`) export
`localResidueFiberSum`, `not_disc_inequality_inLocalFieldSet`, `not_literal_corollary_one`,
and `not_literal_corollary_one_tsum`, which import the helpers below to disprove
`\eqref{disc-inequality}` and literal Corollary `\ref{corollary 1}`.

## Main declarations

* `Papers.arxiv_2507_20141.hensel_lift_of_eval_eq_deriv_sq_mul` and
  `Papers.arxiv_2507_20141.hensel_lift_integerRing`: general Henselian local-ring lifting and
  root lifting in $\mathcal{O}_K$ for $P \in \mathbb{Z}[X]$.
* `Papers.arxiv_2507_20141.padicValAlgCl_add_eq_left_of_lt`,
  `Papers.arxiv_2507_20141.padicValAlgCl_sub_eq_of_lt`,
  `Papers.arxiv_2507_20141.padicValAlgCl_aeval_int_nonneg`, and
  `Papers.arxiv_2507_20141.padicValAlgCl_nonneg_of_isIntegral_int`: ultrametric strict-inequality
  valuation identities and integrality bounds on $\overline{\mathbb{Q}_p}$.
* `Papers.arxiv_2507_20141.eisenstein_X_pow_sub_natCast_invariants`,
  `Papers.arxiv_2507_20141.localDegree_bot_eq_one`,
  `Papers.arxiv_2507_20141.localRamificationIndex_bot_eq_one`,
  `Papers.arxiv_2507_20141.localResidueCard_bot_eq`, and
  `Papers.arxiv_2507_20141.eq_of_root_X_pow_sub_natCast_adjoin_eq`: local-field invariants for
  $\mathbb{Q}_p(p^{1/n})$, the base field $\mathbb{Q}_p = \bot$, and uniqueness of generating
  roots.
* `Papers.arxiv_2507_20141.exists_conjugate_map_eq_of_aeval_zero`,
  `Papers.arxiv_2507_20141.not_isRoot_of_irreducible_int_lt_natDegree`, and
  `Papers.arxiv_2507_20141.padicValInt_le_of_dvd`: conjugate lifting, degree separation for
  roots of integer polynomials, and divisibility monotonicity for `padicValInt`.
* `Papers.arxiv_2507_20141.erratum_sum_inLocalFieldSet_ne_natDegree`: $\alpha = 2^{1/3}$ at
  $p = 5$ satisfies $\sum_{K \in \mathcal{Q}_{5,\alpha}} |\mathcal{S}_K(\alpha)| = 4 \neq 3$.
* `Papers.arxiv_2507_20141.erratum_padicValInt_discr_ne_sum_generatedLocalFields`:
  $\alpha = 2^{1/3}$ disproves both the outer prime sum at $p = 5$ and the single-prime sum at
  $p = 2$.

## Source correspondence

* Section 3 (`p-adic.tex`, lines 440–466): intermediate proof claims
  for Theorem `\ref{Main Theorem 3}` equating $\sum_{K \in \mathcal{Q}_{p,\alpha}}
  |\mathcal{S}_K(\alpha)|$ with $d$ and $\mathrm{ord}_p(D(m_\alpha))$ with double sums over $p$
  and $\mathcal{Q}_{p,\alpha}$.

## Formalization Notes

See `README.md#formalization-notes` (§§1–2): `erratum_sum_inLocalFieldSet_ne_natDegree`
refutes the partition claim at `p-adic.tex` line 465 on $\alpha = 2^{1/3}$ ($4 \ne 3$), and
`erratum_padicValInt_discr_ne_sum_generatedLocalFields` refutes the discriminant-valuation
identity at `p-adic.tex` line 442.
-/

public section
noncomputable section

open scoped Polynomial ValuativeRel IsLocalRing

namespace Papers.arxiv_2507_20141

section HenselAndValuationHelpers

/-- General Henselian local-ring lifting when `f.eval a = (f.derivative.eval a) ^ 2 * d` for
some `d ∈ IsLocalRing.maximalIdeal R`. -/
theorem hensel_lift_of_eval_eq_deriv_sq_mul {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) {a d : R} (hd : d ∈ IsLocalRing.maximalIdeal R)
    (heval : f.eval a = (f.derivative.eval a) ^ 2 * d) :
    ∃ (β y : R), y ∈ IsLocalRing.maximalIdeal R ∧ f.IsRoot β ∧
      β - a = f.derivative.eval a * y := by
  let c : R := f.derivative.eval a
  let T : R[X] := f.taylor a
  let q : R[X] := T.divX.divX
  have hT_eq : T = Polynomial.C (T.coeff 0) + Polynomial.C (T.coeff 1) * Polynomial.X +
      Polynomial.X ^ 2 * q := by
    have h1 := Polynomial.X_mul_divX_add T
    have h2 := Polynomial.X_mul_divX_add T.divX
    have hdivX0 : T.divX.coeff 0 = T.coeff 1 := by simp [Polynomial.coeff_divX]
    rw [hdivX0] at h2
    calc
      T = Polynomial.X * T.divX + Polynomial.C (T.coeff 0) := h1.symm
      _ = Polynomial.X * (Polynomial.X * q + Polynomial.C (T.coeff 1)) +
            Polynomial.C (T.coeff 0) := by rw [← h2]
      _ = Polynomial.C (T.coeff 0) + Polynomial.C (T.coeff 1) * Polynomial.X +
            Polynomial.X ^ 2 * q := by ring
  have hT0 : T.coeff 0 = f.eval a := Polynomial.taylor_coeff_zero a f
  have hT1 : T.coeff 1 = c := Polynomial.taylor_coeff_one a f
  let H : R[X] :=
    Polynomial.C d + Polynomial.X + Polynomial.X ^ 2 * q.comp (Polynomial.C c * Polynomial.X)
  have hH_eval : H.eval 0 = d := by simp [H]
  have hH_deriv : H.derivative.eval 0 = 1 := by
    simp [H, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_comp]
  have hu : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (H.derivative.eval 0)) := by
    rw [hH_deriv, map_one]
    exact isUnit_one
  obtain ⟨y, hy_root, hy_mem⟩ := Polynomial.exists_isRoot_sub_mem H (hH_eval ▸ hd) hu
  rw [sub_zero] at hy_mem
  refine ⟨a + c * y, y, hy_mem, ?_, by ring⟩
  rw [Polynomial.IsRoot, add_comm a (c * y), ← Polynomial.taylor_eval]
  change T.eval (c * y) = 0
  rw [hT_eq, hT0, hT1, heval]
  have hH0 : H.eval y = 0 := hy_root
  simp only [H, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_comp] at hH0 ⊢
  calc
    c ^ 2 * d + c * (c * y) + (c * y) ^ 2 * q.eval (c * y) =
        c ^ 2 * (d + y + y ^ 2 * q.eval (c * y)) := by ring
    _ = c ^ 2 * 0 := by rw [hH0]
    _ = 0 := mul_zero _

private lemma henselianLocalRing_padicInt (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] := by
  apply ((HenselianLocalRing.TFAE ℤ_[p]).out 2 1).mp
  intro f _ a₀ ha₀ hda₀
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a₀
  have ha_mem : f.eval a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simpa [Polynomial.aeval_def, IsLocalRing.ResidueField.algebraMap_eq,
      Polynomial.eval₂_at_apply] using ha₀
  have hda_notMem : f.derivative.eval a ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simpa [Polynomial.aeval_def, IsLocalRing.ResidueField.algebraMap_eq,
      Polynomial.eval₂_at_apply] using hda₀
  have ha_norm : ‖f.eval a‖ < 1 := by
    rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at ha_mem
  have hda_norm : ‖f.derivative.eval a‖ = 1 := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, not_lt] at hda_notMem
    exact le_antisymm (PadicInt.norm_le_one _) hda_notMem
  have hhens : ‖f.aeval a‖ < ‖f.derivative.eval a‖ ^ 2 := by
    simpa [hda_norm] using ha_norm
  obtain ⟨z, hz_root, hz_lt, -, -⟩ := hensels_lemma hhens
  refine ⟨z, by simpa using hz_root, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]
  simpa [hda_norm] using hz_lt

private lemma henselianLocalRing_integerRing (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
    let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
    HenselianLocalRing 𝒪[K] := by
  dsimp only
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] K
  have _ : HenselianLocalRing ℤ_[p] := henselianLocalRing_padicInt p
  have _ : HenselianLocalRing 𝒪[ℚ_[p]] :=
    RingHom.henselianLocalRing_of_surjective (Padic.integerRingEquiv p).symm.toRingHom
      (Padic.integerRingEquiv p).symm.surjective
  have _ : Module.Finite 𝒪[ℚ_[p]] 𝒪[K] := TauCeti.integerRingModuleFinite ℚ_[p] K
  have _ : Algebra.IsIntegral 𝒪[ℚ_[p]] 𝒪[K] := Algebra.IsIntegral.of_finite 𝒪[ℚ_[p]] 𝒪[K]
  exact TauCeti.HenselianLocalRing.of_isIntegral_of_isDomain 𝒪[ℚ_[p]] 𝒪[K]

private lemma coe_eval_map_intCast_subring {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (Q : ℤ[X])
    (a : let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
         𝒪[K]) :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
    (((Q.map (Int.castRingHom 𝒪[K])).eval a : 𝒪[K]) : K) = Polynomial.aeval (a : K) Q := by
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  change algebraMap 𝒪[K] K ((Q.map (Int.castRingHom 𝒪[K])).eval a) = Polynomial.aeval (a : K) Q
  rw [← algebraMap_int_eq 𝒪[K], Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
    Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (algebraMap 𝒪[K] K).comp (algebraMap ℤ 𝒪[K]) = algebraMap ℤ K :=
    RingHom.ext_int _ _
  rw [hcomp]
  rfl

private lemma coe_aeval_intermediateField {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (a : K) (Q : ℤ[X]) :
    ((Polynomial.aeval a Q : K) : AlgebraicClosure ℚ_[p]) =
      Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) Q := by
  change K.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) a Q) =
    Polynomial.eval₂ (algebraMap ℤ (AlgebraicClosure ℚ_[p])) (K.val.toRingHom a) Q
  rw [Polynomial.hom_eval₂]
  have hcomp : K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ (AlgebraicClosure ℚ_[p]) :=
    RingHom.ext_int _ _
  rw [hcomp]

/-- Henselian root lifting in `𝒪[K]` for `P : ℤ[X]` at an integral approximate root `a ∈ K`
satisfying `2 * padicValAlgCl p (P'(a)) + 1 / e(K / ℚ_[p]) ≤ padicValAlgCl p (P(a))`. -/
theorem hensel_lift_integerRing (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (P : ℤ[X]) (a : K)
    (ha_int : 0 ≤ padicValAlgCl p (a : AlgebraicClosure ℚ_[p]))
    (ha_ne : Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P ≠ 0)
    (hc_ne : Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P.derivative ≠ 0)
    (hbound : 2 * padicValAlgCl p (Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P.derivative) +
        1 / (localRamificationIndex p K : ℝ) ≤
      padicValAlgCl p (Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P)) :
    ∃ β : K, 0 ≤ padicValAlgCl p (β : AlgebraicClosure ℚ_[p]) ∧
      Polynomial.aeval (β : AlgebraicClosure ℚ_[p]) P = 0 ∧
      padicValAlgCl p (Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P.derivative) +
        1 / (localRamificationIndex p K : ℝ) ≤
      padicValAlgCl p ((β : AlgebraicClosure ℚ_[p]) - (a : AlgebraicClosure ℚ_[p])) := by
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := henselianLocalRing_integerRing p K
  have ha_mem := mem_integer_of_padicValAlgCl_nonneg p ha_int
  let a₀ : 𝒪[K] := ⟨a, ha_mem⟩
  let f : 𝒪[K][X] := P.map (Int.castRingHom 𝒪[K])
  let c : 𝒪[K] := f.derivative.eval a₀
  have hc_K : (c : K) = Polynomial.aeval a P.derivative := by
    change (((P.map (Int.castRingHom 𝒪[K])).derivative.eval a₀ : 𝒪[K]) : K) =
      Polynomial.aeval a P.derivative
    rw [Polynomial.derivative_map]
    exact coe_eval_map_intCast_subring P.derivative a₀
  have hc_coe : (c : AlgebraicClosure ℚ_[p]) =
      Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P.derivative := by
    rw [← coe_aeval_intermediateField K a P.derivative]
    exact congrArg K.val hc_K
  have hc_val : (c : AlgebraicClosure ℚ_[p]) ≠ 0 := by simpa [hc_coe] using hc_ne
  have hcK_ne : (c : K) ≠ 0 := fun h0 ↦ hc_val (by simp [h0])
  let valA : K := Polynomial.aeval a P
  have hvalA_coe : (valA : AlgebraicClosure ℚ_[p]) =
      Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P :=
    coe_aeval_intermediateField K a P
  have hvalA_ne : valA ≠ 0 := fun h0 ↦ ha_ne (by simpa [h0] using hvalA_coe.symm)
  let dK : K := valA / (c : K) ^ 2
  have hdK_ne : dK ≠ 0 := div_ne_zero hvalA_ne (pow_ne_zero 2 hcK_ne)
  have hdK_coe : (dK : AlgebraicClosure ℚ_[p]) =
      Polynomial.aeval (a : AlgebraicClosure ℚ_[p]) P / (c : AlgebraicClosure ℚ_[p]) ^ 2 := by
    simp [dK, hvalA_coe]
  have hdK_val : 1 / (localRamificationIndex p K : ℝ) ≤
      padicValAlgCl p (dK : AlgebraicClosure ℚ_[p]) := by
    rw [hdK_coe, padicValAlgCl_div p (x := Polynomial.aeval _ P)
        (y := (c : AlgebraicClosure ℚ_[p]) ^ 2) ha_ne (pow_ne_zero 2 hc_val),
      padicValAlgCl_pow p (x := (c : AlgebraicClosure ℚ_[p])) hc_val 2, hc_coe]
    push_cast
    linarith
  have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
    Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have hdK_nonneg : 0 ≤ padicValAlgCl p (dK : AlgebraicClosure ℚ_[p]) :=
    le_trans (by positivity) hdK_val
  let d : 𝒪[K] := ⟨dK, mem_integer_of_padicValAlgCl_nonneg p hdK_nonneg⟩
  have hd_mem_max : d ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have hv1 : TauCeti.normalizedValuationWithZero K dK = 1 :=
      (TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one).mp hunit
    change TauCeti.normalizedValuationWithZero K (Units.mk0 dK hdK_ne : K) = 1 at hv1
    rw [TauCeti.normalizedValuationWithZero_coe (Units.mk0 dK hdK_ne),
      ← WithZero.coe_one, WithZero.coe_inj] at hv1
    have h0 : padicValAlgCl p (dK : AlgebraicClosure ℚ_[p]) = 0 := by
      rw [padicValAlgCl_coe_intermediateField p (x := dK) hdK_ne, hv1, toAdd_one, Int.cast_zero,
        zero_div]
    have hpos : (0 : ℝ) < 1 / (localRamificationIndex p K : ℝ) := div_pos zero_lt_one he_pos
    linarith
  have heval : f.eval a₀ = c ^ 2 * d := by
    apply Subtype.ext
    have hf_eval : ((f.eval a₀ : 𝒪[K]) : K) = valA := by
      change (((P.map (Int.castRingHom 𝒪[K])).eval a₀ : 𝒪[K]) : K) = Polynomial.aeval a P
      exact coe_eval_map_intCast_subring P a₀
    change ((f.eval a₀ : 𝒪[K]) : K) = (c : K) ^ 2 * dK
    rw [hf_eval]
    dsimp only [dK]
    field_simp [hcK_ne]
  obtain ⟨β, y, hy_max, hβ_root, hsub⟩ := hensel_lift_of_eval_eq_deriv_sq_mul f hd_mem_max heval
  have hβ_aeval : Polynomial.aeval ((β : K) : AlgebraicClosure ℚ_[p]) P = 0 := by
    have h1 := coe_eval_map_intCast_subring P β
    dsimp only at h1
    have h2 : (((P.map (Int.castRingHom 𝒪[K])).eval β : 𝒪[K]) : K) = 0 := by
      have h0 : (P.map (Int.castRingHom 𝒪[K])).eval β = 0 := hβ_root.eq_zero
      rw [h0]
      rfl
    rw [h2] at h1
    rw [← coe_aeval_intermediateField K (β : K) P, ← h1]
    simp
  have hy_ne : (y : K) ≠ 0 := by
    intro hy0
    have hy0' : y = 0 := Subtype.ext hy0
    have hβa : β = a₀ := sub_eq_zero.mp (by rw [hsub, hy0', mul_zero])
    exact ha_ne (by simpa [a₀, hβa] using hβ_aeval)
  have hy_nunit : ¬ IsUnit y := (IsLocalRing.mem_maximalIdeal _).mp hy_max
  have hy_v_ne : TauCeti.normalizedValuation K (Units.mk0 (y : K) hy_ne) ≠ 1 := by
    intro hv1
    apply hy_nunit
    rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one,
      show (y : K) = (Units.mk0 (y : K) hy_ne : K) from rfl,
      TauCeti.normalizedValuationWithZero_coe, hv1, WithZero.coe_one]
  have hy_toAdd_ge : (1 : ℤ) ≤
      (TauCeti.normalizedValuation K (Units.mk0 (y : K) hy_ne)).toAdd := by
    have h0 : (0 : ℤ) ≤ (TauCeti.normalizedValuation K (Units.mk0 (y : K) hy_ne)).toAdd :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp y.2
    have hne0 : (TauCeti.normalizedValuation K (Units.mk0 (y : K) hy_ne)).toAdd ≠ 0 := fun h ↦
      hy_v_ne (Multiplicative.toAdd.injective (by simpa using h))
    omega
  have hy_val : 1 / (localRamificationIndex p K : ℝ) ≤
      padicValAlgCl p (y : AlgebraicClosure ℚ_[p]) := by
    rw [padicValAlgCl_coe_intermediateField p (x := (y : K)) hy_ne]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hy_toAdd_ge) he_pos.le
  have hβ_nonneg : 0 ≤ padicValAlgCl p (β : AlgebraicClosure ℚ_[p]) := by
    rcases eq_or_ne (β : K) 0 with h0 | hne
    · simp [h0]
    rw [padicValAlgCl_coe_intermediateField p (x := (β : K)) hne]
    have h0 : (0 : ℤ) ≤ (TauCeti.normalizedValuation K (Units.mk0 (β : K) hne)).toAdd :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp β.2
    exact div_nonneg (by exact_mod_cast h0) he_pos.le
  refine ⟨(β : K), hβ_nonneg, hβ_aeval, ?_⟩
  have hsub_coe : (β : AlgebraicClosure ℚ_[p]) - (a : AlgebraicClosure ℚ_[p]) =
      (c : AlgebraicClosure ℚ_[p]) * (y : AlgebraicClosure ℚ_[p]) := by
    have hK := congrArg Subtype.val hsub
    have hAlg := congrArg K.val hK
    simpa [a₀] using hAlg
  have hy_alg_ne : (y : AlgebraicClosure ℚ_[p]) ≠ 0 := fun h0 ↦
    hy_ne (Subtype.ext (by simpa using h0))
  rw [hsub_coe, padicValAlgCl_mul p (x := (c : AlgebraicClosure ℚ_[p]))
    (y := (y : AlgebraicClosure ℚ_[p])) hc_val hy_alg_ne, hc_coe]
  linarith

/-- Ultrametric equality for sums: if `y = 0` or `padicValAlgCl p x < padicValAlgCl p y`,
then `x + y ≠ 0` and `padicValAlgCl p (x + y) = padicValAlgCl p x`. -/
theorem padicValAlgCl_add_eq_left_of_lt (p : ℕ) [Fact p.Prime]
    {x y : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0)
    (h : y = 0 ∨ padicValAlgCl p x < padicValAlgCl p y) :
    x + y ≠ 0 ∧ padicValAlgCl p (x + y) = padicValAlgCl p x := by
  rcases h with rfl | hlt
  · simp [hx]
  have hxy : x + y ≠ 0 := by
    intro h0
    have hy : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hy, padicValAlgCl_neg] at hlt
    exact (lt_irrefl _) hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · have hle := min_padicValAlgCl_le_add p (x := x + y) (y := -y) (by simpa using hx)
    rw [add_neg_cancel_right, padicValAlgCl_neg] at hle
    rcases min_le_iff.mp hle with h1 | h2
    · exact h1
    · exact absurd h2 hlt.not_ge
  · exact (le_min le_rfl hlt.le).trans (min_padicValAlgCl_le_add p (x := x) (y := y) hxy)

/-- Ultrametric equality for differences: if `y = 0` or `padicValAlgCl p x < padicValAlgCl p y`,
then `x - y ≠ 0` and `padicValAlgCl p (x - y) = padicValAlgCl p x`. -/
theorem padicValAlgCl_sub_eq_of_lt (p : ℕ) [Fact p.Prime]
    {x y : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0)
    (h : y = 0 ∨ padicValAlgCl p x < padicValAlgCl p y) :
    x - y ≠ 0 ∧ padicValAlgCl p (x - y) = padicValAlgCl p x := by
  have h' : -y = 0 ∨ padicValAlgCl p x < padicValAlgCl p (-y) := by
    rcases h with rfl | hlt
    · exact Or.inl neg_zero
    · exact Or.inr (by simpa using hlt)
  simpa [sub_eq_add_neg] using padicValAlgCl_add_eq_left_of_lt p hx h'

/-- Evaluating an integer polynomial `g : ℤ[X]` at an element `x` with `0 ≤ padicValAlgCl p x`
yields an element with nonnegative `p`-adic valuation. -/
theorem padicValAlgCl_aeval_int_nonneg (p : ℕ) [Fact p.Prime]
    {x : AlgebraicClosure ℚ_[p]} (hx : 0 ≤ padicValAlgCl p x) (g : ℤ[X]) :
    0 ≤ padicValAlgCl p (Polynomial.aeval x g) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    by_cases hfg : Polynomial.aeval x f + Polynomial.aeval x g = 0
    · simp [hfg]
    · exact (le_min hf hg).trans (min_padicValAlgCl_le_add p (x := Polynomial.aeval x f)
        (y := Polynomial.aeval x g) hfg)
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_intCast]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne x 0 with rfl | hx0
    · cases n
      · simp [padicValAlgCl_intCast p ha]
      · simp
    have ha' : (a : AlgebraicClosure ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha
    rw [padicValAlgCl_mul p (x := (a : AlgebraicClosure ℚ_[p])) (y := x ^ n)
      ha' (pow_ne_zero n hx0), padicValAlgCl_intCast p ha, padicValAlgCl_pow p hx0 n]
    positivity

private lemma adjoin_eq_top_of_mem {p : ℕ} [Fact p.Prime]
    (z : AlgebraicClosure ℚ_[p]) :
    let K := IntermediateField.adjoin ℚ_[p] ({z} : Set (AlgebraicClosure ℚ_[p]))
    IntermediateField.adjoin ℚ_[p]
      ({(⟨z, IntermediateField.mem_adjoin_simple_self ℚ_[p] z⟩ : K)} : Set K) = ⊤ := by
  intro K
  let L : IntermediateField ℚ_[p] K :=
    IntermediateField.adjoin ℚ_[p]
      ({(⟨z, IntermediateField.mem_adjoin_simple_self ℚ_[p] z⟩ : K)} : Set K)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hz_mem : z ∈ IntermediateField.map K.val L := by
    rw [IntermediateField.mem_map]
    exact ⟨⟨z, IntermediateField.mem_adjoin_simple_self _ z⟩,
      IntermediateField.mem_adjoin_simple_self _ _, rfl⟩
  have hK_le : K ≤ IntermediateField.map K.val L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz_mem)
  have hx_mem : (x : AlgebraicClosure ℚ_[p]) ∈ IntermediateField.map K.val L := hK_le x.2
  rw [IntermediateField.mem_map] at hx_mem
  obtain ⟨y, hy, hyx⟩ := hx_mem
  have heq : y = x := Subtype.ext hyx
  exact heq ▸ hy

/-- Local-field invariants (`FiniteDimensional`, `localDegree`, `localRamificationIndex`,
`localInertiaDegree`, `localResidueCard`, and `padicValAlgCl p γ`) for `ℚ_[p](γ)` where
`γ ^ n = p` with `0 < n`. -/
theorem eisenstein_X_pow_sub_natCast_invariants {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {γ : AlgebraicClosure ℚ_[p]} (hγ : γ ^ n = (p : AlgebraicClosure ℚ_[p])) :
    let K := IntermediateField.adjoin ℚ_[p] ({γ} : Set (AlgebraicClosure ℚ_[p]))
    FiniteDimensional ℚ_[p] K ∧
      localDegree p K = n ∧
      localRamificationIndex p K = n ∧
      localInertiaDegree p K = 1 ∧
      localResidueCard p K = p ∧
      padicValAlgCl p γ = 1 / (n : ℝ) := by
  intro K
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hp0 : (p : AlgebraicClosure ℚ_[p]) = 0 := by rw [← hγ, h0, zero_pow hn.ne']
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp0
  have hp_alg : padicValAlgCl p (p : AlgebraicClosure ℚ_[p]) = 1 := by
    have h1 := padicValAlgCl_intCast p (n := (p : ℤ))
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have h2 : padicValInt p (p : ℤ) = 1 := by
      simp [padicValInt, (Fact.out : p.Prime).one_lt]
    simpa [h2] using h1
  have hγ_val : padicValAlgCl p γ = 1 / (n : ℝ) := by
    have hpow := padicValAlgCl_pow p (x := γ) hγ_ne n
    rw [hγ, hp_alg] at hpow
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow' : padicValAlgCl p γ * (n : ℝ) = 1 := by linarith
    exact eq_div_of_mul_eq hnR hpow'
  have hint_alg : IsIntegral ℚ_[p] γ := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (p : ℚ_[p]),
      Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [hγ]
  have hfin : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional hint_alg
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] K
  have hγ_nonneg : 0 ≤ padicValAlgCl p γ := by
    rw [hγ_val]
    positivity
  let ξK : K := ⟨γ, IntermediateField.mem_adjoin_simple_self ℚ_[p] γ⟩
  let ξ : 𝒪[K] := ⟨ξK, mem_integer_of_padicValAlgCl_nonneg p hγ_nonneg⟩
  let f : (𝒪[ℚ_[p]])[X] := Polynomial.X ^ n - Polynomial.C (p : 𝒪[ℚ_[p]])
  have hf_eis : f.IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) :=
    TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible (TauCeti.Padic.irreducible_natCast_self p) hn
  have hroot : (f.map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])).IsRoot ξ := by
    rw [Polynomial.IsRoot]
    apply Subtype.ext
    apply Subtype.ext
    simp [f, ξ, ξK, hγ]
  have hgen : IntermediateField.adjoin ℚ_[p] ({(ξ : K)} : Set K) = ⊤ :=
    adjoin_eq_top_of_mem γ
  have he : localRamificationIndex p K = n := by
    have h1 := TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top f hf_eis ξ
      hroot hgen
    have hdeg : f.natDegree = n := by
      dsimp [f]
      exact Polynomial.natDegree_X_pow_sub_C (p : 𝒪[ℚ_[p]])
    exact h1.trans hdeg
  have hf1 : localInertiaDegree p K = 1 := by
    have h1 := TauCeti.inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top f hf_eis ξ hroot hgen
    exact h1
  have hdeg : localDegree p K = n := by
    rw [← localRamificationIndex_mul_localInertiaDegree p K, he, hf1, mul_one]
  have hq : localResidueCard p K = p := by
    rw [localResidueCard_def, hf1, pow_one]
  exact ⟨hfin, hdeg, he, hf1, hq, hγ_val⟩

/-- The base field `⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])` has `localDegree`
equal to `1`. -/
theorem localDegree_bot_eq_one (p : ℕ) [Fact p.Prime] :
    localDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  rw [localDegree_def, IntermediateField.finrank_bot]

/-- The base field `⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])` has
`localRamificationIndex` equal to `1`. -/
theorem localRamificationIndex_bot_eq_one (p : ℕ) [Fact p.Prime] :
    localRamificationIndex p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  have hef := localRamificationIndex_mul_localInertiaDegree p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  rw [localDegree_bot_eq_one] at hef
  exact (mul_eq_one.mp hef).1

/-- The base field `⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])` has
`localResidueCard` equal to `p`. -/
theorem localResidueCard_bot_eq (p : ℕ) [Fact p.Prime] :
    localResidueCard p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = p := by
  have hef := localRamificationIndex_mul_localInertiaDegree p
    (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  rw [localDegree_bot_eq_one] at hef
  rw [localResidueCard_def, (mul_eq_one.mp hef).2, pow_one]

/-- Every algebraic integer `z : AlgebraicClosure ℚ_[p]` (`IsIntegral ℤ z`) has nonnegative
`p`-adic valuation `0 ≤ padicValAlgCl p z`. -/
theorem padicValAlgCl_nonneg_of_isIntegral_int (p : ℕ) [Fact p.Prime]
    {z : AlgebraicClosure ℚ_[p]} (hz : IsIntegral ℤ z) :
    0 ≤ padicValAlgCl p z := by
  have hmin := TauCeti.primitiveMinpoly_eq_minpoly_int hz
  have hlc : (TauCeti.primitiveMinpoly z).leadingCoeff = 1 := by
    rw [hmin]
    exact (minpoly.monic hz).leadingCoeff
  have hg := padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero p
    (AlgHom.id ℚ (AlgebraicClosure ℚ_[p])) hz.tower_top.isAlgebraic
  rw [hlc, Int.cast_one, padicValAlgCl_one, zero_add] at hg
  have hle0 : ∀ γ ∈ conjugateSet z, min 0 (padicValAlgCl p γ) ≤ 0 := fun _ _ ↦ min_le_left _ _
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hg z
    (self_mem_conjugateSet hz.tower_top.isAlgebraic)
  exact min_eq_left_iff.mp h0

private lemma padicValAlgCl_zeta_sub_one_eq_zero {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hp_ndvd : ¬ p ∣ n) {ζ : AlgebraicClosure ℚ_[p]}
    (hζ_pow : ζ ^ n = 1) (hζ_ne : ζ ≠ 1) :
    padicValAlgCl p (ζ - 1) = 0 := by
  have hζ_ne0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hζ_pow
    exact zero_ne_one hζ_pow
  have hζ_val : padicValAlgCl p ζ = 0 := by
    have hpow := padicValAlgCl_pow p (x := ζ) hζ_ne0 n
    rw [hζ_pow, padicValAlgCl_one] at hpow
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (mul_eq_zero.mp hpow.symm).resolve_left hnR
  have hnonneg : 0 ≤ padicValAlgCl p (ζ - 1) := by
    have hmin := min_padicValAlgCl_le_sub p hζ_ne
    rwa [hζ_val, padicValAlgCl_one, min_self] at hmin
  by_contra hne0
  have hpos : 0 < padicValAlgCl p (ζ - 1) := lt_of_le_of_ne hnonneg (Ne.symm hne0)
  let g : ℤ[X] := ∑ k ∈ Finset.range n, Polynomial.X ^ k
  have hgζ : Polynomial.aeval ζ g = 0 := by
    have hmul : Polynomial.aeval ζ g * (ζ - 1) = 0 := by
      have h2 : Polynomial.aeval ζ g = ∑ k ∈ Finset.range n, ζ ^ k := by simp [g]
      rw [h2, geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  let T : ℤ[X] := g.taylor 1
  have hT_eq : T = Polynomial.C (T.coeff 0) + Polynomial.X * T.divX :=
    (Polynomial.X_mul_divX_add T).symm.trans (add_comm _ _)
  have hT0 : T.coeff 0 = (n : ℤ) := by
    rw [Polynomial.taylor_coeff_zero]
    simp [g]
  have hT_aeval : Polynomial.aeval (ζ - 1) T = 0 := by
    rw [← Polynomial.eval_map_algebraMap,
      RingHom.ext_int (algebraMap ℤ (AlgebraicClosure ℚ_[p]))
        (Int.castRingHom (AlgebraicClosure ℚ_[p]))]
    change ((g.taylor 1).map (Int.castRingHom (AlgebraicClosure ℚ_[p]))).eval (ζ - 1) = 0
    rw [Polynomial.map_taylor, map_one, Polynomial.taylor_eval, sub_add_cancel,
      ← RingHom.ext_int (algebraMap ℤ (AlgebraicClosure ℚ_[p]))
        (Int.castRingHom (AlgebraicClosure ℚ_[p])),
      Polynomial.eval_map_algebraMap]
    exact hgζ
  rw [hT_eq, hT0, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X,
    eq_intCast] at hT_aeval
  have hprod_eq :
      (ζ - 1) * Polynomial.aeval (ζ - 1) T.divX = -((n : ℤ) : AlgebraicClosure ℚ_[p]) :=
    eq_neg_of_add_eq_zero_right hT_aeval
  have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hdiv_ne : Polynomial.aeval (ζ - 1) T.divX ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_eq
    exact (Int.cast_ne_zero.mpr hn_ne) (neg_eq_zero.mp hprod_eq.symm)
  have hv_div : 0 ≤ padicValAlgCl p (Polynomial.aeval (ζ - 1) T.divX) :=
    padicValAlgCl_aeval_int_nonneg p hnonneg T.divX
  have hval_prod := padicValAlgCl_mul p (x := ζ - 1) (y := Polynomial.aeval (ζ - 1) T.divX)
    (sub_ne_zero.mpr hζ_ne) hdiv_ne
  rw [hprod_eq, padicValAlgCl_neg, padicValAlgCl_intCast p hn_ne] at hval_prod
  have hv_n : padicValInt p (n : ℤ) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hp_ndvd)
  rw [hv_n, Nat.cast_zero] at hval_prod
  linarith

/-- If `0 < n`, `¬ p ∣ n`, `Nat.Coprime n (p - 1)`, and two `n`-th roots `γ₁, γ₂` of `p`
generate the same intermediate field `ℚ_[p](γ₁) = ℚ_[p](γ₂)`, then `γ₁ = γ₂`. -/
theorem eq_of_root_X_pow_sub_natCast_adjoin_eq {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hp_ndvd : ¬ p ∣ n) (hcop : Nat.Coprime n (p - 1))
    {γ₁ γ₂ : AlgebraicClosure ℚ_[p]}
    (h₁ : γ₁ ^ n = (p : AlgebraicClosure ℚ_[p]))
    (h₂ : γ₂ ^ n = (p : AlgebraicClosure ℚ_[p]))
    (hK_eq : IntermediateField.adjoin ℚ_[p] ({γ₁} : Set (AlgebraicClosure ℚ_[p])) =
      IntermediateField.adjoin ℚ_[p] ({γ₂} : Set (AlgebraicClosure ℚ_[p]))) :
    γ₁ = γ₂ := by
  by_contra hne
  let K := IntermediateField.adjoin ℚ_[p] ({γ₁} : Set (AlgebraicClosure ℚ_[p]))
  obtain ⟨hfin, -, he, hf1, -, -⟩ := eisenstein_X_pow_sub_natCast_invariants hn h₁
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] K
  let r₁ : K := ⟨γ₁, IntermediateField.mem_adjoin_simple_self ℚ_[p] γ₁⟩
  have h2_in : γ₂ ∈ K := by
    change γ₂ ∈ IntermediateField.adjoin ℚ_[p] ({γ₁} : Set (AlgebraicClosure ℚ_[p]))
    rw [hK_eq]
    exact IntermediateField.mem_adjoin_simple_self ℚ_[p] γ₂
  let r₂ : K := ⟨γ₂, h2_in⟩
  let ζ : K := r₁ / r₂
  have hp_ne : (p : AlgebraicClosure ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hζ_pow : ζ ^ n = 1 := by
    apply Subtype.ext
    simp only [ζ, SubmonoidClass.coe_pow, IntermediateField.coe_div, r₁, r₂, div_pow, h₁, h₂]
    exact div_self hp_ne
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ hne (congrArg Subtype.val (eq_of_div_eq_one h1))
  have hζ_alg_pow : (ζ : AlgebraicClosure ℚ_[p]) ^ n = 1 := by
    change ((ζ ^ n : K) : AlgebraicClosure ℚ_[p]) = 1
    rw [hζ_pow, IntermediateField.coe_one]
  have hζ_alg_ne : (ζ : AlgebraicClosure ℚ_[p]) ≠ 1 := fun h ↦ hζ_ne (Subtype.ext h)
  have hζ_val : padicValAlgCl p (ζ : AlgebraicClosure ℚ_[p]) = 0 := by
    have h0 : (ζ : AlgebraicClosure ℚ_[p]) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne'] at hζ_alg_pow
      exact zero_ne_one hζ_alg_pow
    have hpow := padicValAlgCl_pow p (x := (ζ : AlgebraicClosure ℚ_[p])) h0 n
    rw [hζ_alg_pow, padicValAlgCl_one] at hpow
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (mul_eq_zero.mp hpow.symm).resolve_left hnR
  let z₀ : 𝒪[K] := ⟨ζ, mem_integer_of_padicValAlgCl_nonneg p hζ_val.ge⟩
  let zbar : 𝓀[K] := IsLocalRing.residue 𝒪[K] z₀
  have hzbar_pow : zbar ^ n = 1 := by
    have hz₀_pow : z₀ ^ n = 1 := Subtype.ext hζ_pow
    simpa [zbar] using congrArg (IsLocalRing.residue 𝒪[K]) hz₀_pow
  have hzbar_ne : zbar ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hzbar_pow
    exact zero_ne_one hzbar_pow
  obtain ⟨instFT⟩ : Nonempty (Fintype 𝓀[K]) := ⟨Fintype.ofFinite _⟩
  let _ := instFT
  obtain ⟨decK⟩ : Nonempty (DecidableEq 𝓀[K]) := ⟨Classical.decEq _⟩
  let _ := decK
  have hcard_K : Fintype.card 𝓀[K] = p := by
    have h1 := natCard_residueField_eq_localResidueCard p K
    dsimp only at h1
    rw [Nat.card_eq_fintype_card, localResidueCard_def, hf1, pow_one] at h1
    exact h1
  have hcard_u : Fintype.card 𝓀[K]ˣ = p - 1 := by rw [Fintype.card_units, hcard_K]
  let u : 𝓀[K]ˣ := Units.mk0 zbar hzbar_ne
  have hu_n : u ^ n = 1 := Units.ext (by simpa [u] using hzbar_pow)
  have hu_p : u ^ (p - 1) = 1 := by rw [← hcard_u]; exact pow_card_eq_one
  have hord : orderOf u ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_n) (orderOf_dvd_of_pow_eq_one hu_p)
  have hu_one : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  have hres_eq : IsLocalRing.residue 𝒪[K] z₀ =
      IsLocalRing.residue 𝒪[K] ⟨1, mem_integer_of_padicValAlgCl_nonneg p (by simp)⟩ := by
    change zbar = 1
    exact congrArg Units.val hu_one
  have hlow := one_div_localRamificationIndex_le_padicValAlgCl_sub p (x := ζ) (y := 1)
    hζ_val.ge (by simp) hζ_ne hres_eq
  rw [he, IntermediateField.coe_one,
    padicValAlgCl_zeta_sub_one_eq_zero hn hp_ndvd hζ_alg_pow hζ_alg_ne] at hlow
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  linarith

/-- Given `ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]` and an integer polynomial `m`
agreeing with `minpoly ℚ α`, any root `z` of `m` in `AlgebraicClosure ℚ_[p]` is the image under
`ip` of some conjugate `β ∈ conjugateSet α`. -/
theorem exists_conjugate_map_eq_of_aeval_zero {p : ℕ} [Fact p.Prime]
    (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : AlgebraicClosure ℚ} (hα_alg : IsAlgebraic ℚ α) {m : ℤ[X]}
    (hm_eq : minpoly ℚ α = m.map (Int.castRingHom ℚ))
    {z : AlgebraicClosure ℚ_[p]} (hz : Polynomial.aeval z m = 0) :
    ∃ β ∈ conjugateSet α, ip β = z := by
  classical
  let img : Finset (AlgebraicClosure ℚ_[p]) := (conjugateSet α).image ip
  let rts : Finset (AlgebraicClosure ℚ_[p]) :=
    ((minpoly ℚ α).aroots (AlgebraicClosure ℚ_[p])).toFinset
  have hsub : img ⊆ rts := by
    intro w hw
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hα_alg.isIntegral, ?_⟩
    rw [Polynomial.aeval_algHom_apply, aeval_minpoly_of_mem_conjugateSet hβ, map_zero]
  have hcard_rts : rts.card ≤ img.card := by
    calc
      rts.card ≤ ((minpoly ℚ α).aroots (AlgebraicClosure ℚ_[p])).card :=
        Multiset.toFinset_card_le _
      _ = (minpoly ℚ α).natDegree := IsAlgClosed.card_aroots_eq_natDegree
      _ = (conjugateSet α).card := (card_conjugateSet_eq_natDegree α).symm
      _ = img.card := (Finset.card_image_of_injective _ ip.injective).symm
  have hz_rts : z ∈ rts := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hα_alg.isIntegral, ?_⟩
    rw [hm_eq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    exact hz
  rw [← Finset.eq_of_subset_of_card_le hsub hcard_rts, Finset.mem_image] at hz_rts
  exact hz_rts

/-- If `P ∈ ℤ[X]` is irreducible over `ℚ` and `g ∈ ℤ[X]` is nonzero with
`g.natDegree < P.natDegree`, then no root of `g` in `AlgebraicClosure ℚ_[p]` is a root of `P`.
-/
theorem not_isRoot_of_irreducible_int_lt_natDegree {p : ℕ} [Fact p.Prime]
    {P g : ℤ[X]} (hP_irr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hg_ne : g ≠ 0) (hg_lt : g.natDegree < P.natDegree)
    {x : AlgebraicClosure ℚ_[p]} (hgx : Polynomial.aeval x g = 0) :
    Polynomial.aeval x P ≠ 0 := by
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  let gQ : ℚ[X] := g.map (algebraMap ℤ ℚ)
  have hPQ_irr : Irreducible PQ := by
    simpa only [PQ, RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)] using hP_irr
  have hgQ_ne : gQ ≠ 0 := Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.mpr hg_ne
  have hdeg_PQ : PQ.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hdeg_gQ : gQ.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hndvd : ¬ PQ ∣ gQ := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hgQ_ne
    omega
  obtain ⟨u, v, huv⟩ := (hPQ_irr.coprime_iff_not_dvd.mpr hndvd)
  intro hPx
  have huv_eval := congrArg (Polynomial.aeval x) huv
  have hPQx : Polynomial.aeval x PQ = 0 := by
    dsimp only [PQ]; rw [Polynomial.aeval_map_algebraMap]; exact hPx
  have hgQx : Polynomial.aeval x gQ = 0 := by
    dsimp only [gQ]; rw [Polynomial.aeval_map_algebraMap]; exact hgx
  rw [map_add, map_mul, map_mul, map_one, hPQx, hgQx, mul_zero, mul_zero, add_zero] at huv_eval
  exact zero_ne_one huv_eval

/-- Monotonicity of `padicValInt p` with respect to divisibility: if `a ∣ b` and `b ≠ 0`, then
`padicValInt p a ≤ padicValInt p b`. -/
theorem padicValInt_le_of_dvd (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hdvd : a ∣ b) (hb : b ≠ 0) :
    padicValInt p a ≤ padicValInt p b := by
  have ha_pow : (p : ℤ) ^ padicValInt p a ∣ a :=
    ((padicValInt_dvd_iff (padicValInt p a) a).mpr (Or.inr le_rfl))
  have hb_pow : (p : ℤ) ^ padicValInt p a ∣ b := ha_pow.trans hdvd
  rcases (padicValInt_dvd_iff (padicValInt p a) b).mp hb_pow with rfl | hle
  · exact absurd rfl hb
  · exact hle

end HenselAndValuationHelpers

section ErratumOneCubic

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private def cubicPoly : ℤ[X] := Polynomial.X ^ 3 - Polynomial.C 2

private lemma cubicPoly_monic : cubicPoly.Monic :=
  Polynomial.monic_X_pow_sub_C 2 (by decide)

private lemma cubicPoly_natDegree : cubicPoly.natDegree = 3 := by
  dsimp [cubicPoly]; compute_degree!

private lemma cubicPoly_isEisenstein : cubicPoly.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  refine cubicPoly_monic.isEisensteinAt_of_mem_of_notMem ?_ ?_ ?_
  · rw [ne_eq, Ideal.span_singleton_eq_top]; decide
  · intro n hn
    rw [cubicPoly_natDegree] at hn
    rw [Ideal.mem_span_singleton]
    have hcoeff : cubicPoly.coeff n = if n = 0 then -2 else 0 := by
      simp only [cubicPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        show n ≠ 3 by omega, ite_false, Polynomial.coeff_C, zero_sub]
      split_ifs <;> rfl
    rw [hcoeff]; split_ifs <;> decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hc0 : cubicPoly.coeff 0 = -2 := by simp [cubicPoly]
    rw [hc0]; decide

private lemma cubicPoly_irreducible : Irreducible cubicPoly :=
  cubicPoly_isEisenstein.irreducible
    ((Ideal.span_singleton_prime (show (2 : ℤ) ≠ 0 by decide)).mpr Int.prime_two)
    cubicPoly_monic.isPrimitive (by rw [cubicPoly_natDegree]; decide)

private lemma cubicPoly_root_properties (α : AlgebraicClosure ℚ)
    (hα : Polynomial.aeval α cubicPoly = 0) :
    α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
      minpoly ℚ α = Polynomial.X ^ 3 - Polynomial.C 2 ∧
      TauCeti.primitiveMinpoly α = Polynomial.X ^ 3 - Polynomial.C 2 ∧
      (TauCeti.primitiveMinpoly α).discr = -108 := by
  have hpow : α ^ 3 = 2 := by
    simp only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero] at hα
    exact hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hpow
  have hα_int : IsIntegral ℤ α := ⟨cubicPoly, cubicPoly_monic, hα⟩
  have hα_alg : IsAlgebraic ℚ α := hα_int.tower_top.isAlgebraic
  have hα_not_fin : ¬ IsOfFinOrder α := by
    rintro hord
    rw [isOfFinOrder_iff_pow_eq_one] at hord
    obtain ⟨n, hn, hnpow⟩ := hord
    have h2 : ((2 ^ n : ℕ) : AlgebraicClosure ℚ) = ((1 : ℕ) : AlgebraicClosure ℚ) := by
      calc ((2 ^ n : ℕ) : AlgebraicClosure ℚ) = (α ^ 3) ^ n := by simp [hpow]
        _ = (α ^ n) ^ 3 := by ring
        _ = 1 := by rw [hnpow, one_pow]
    have heq := (Nat.cast_injective (R := AlgebraicClosure ℚ)) h2
    have hge : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
    omega
  have hprim : TauCeti.primitiveMinpoly α = cubicPoly :=
    TauCeti.primitiveMinpoly_eq_of_irreducible cubicPoly_irreducible
      (by simp [cubicPoly_monic.leadingCoeff]) hα
  have hminQ : minpoly ℚ α = Polynomial.X ^ 3 - Polynomial.C 2 := by
    have hirrQ : Irreducible (cubicPoly.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        cubicPoly_monic.isPrimitive).mp cubicPoly_irreducible
    have hmonQ : (cubicPoly.map (Int.castRingHom ℚ)).Monic := cubicPoly_monic.map _
    have hrootQ : Polynomial.aeval α (cubicPoly.map (Int.castRingHom ℚ)) = 0 := by
      simpa [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] using hα
    have hmap : cubicPoly.map (Int.castRingHom ℚ) = Polynomial.X ^ 3 - Polynomial.C 2 := by
      simp only [cubicPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
      norm_num
    rw [hmap] at hirrQ hmonQ hrootQ
    exact (minpoly.eq_of_irreducible_of_monic hirrQ hrootQ hmonQ).symm
  have hdiscr : (TauCeti.primitiveMinpoly α).discr = -108 := by
    rw [hprim, cubicPoly, Polynomial.discr_X_pow_sub_C]; norm_num
  exact ⟨hα0, hα_alg, hα_int, hα_not_fin, hminQ, hprim, hdiscr⟩

private lemma exists_cubic_witness :
    ∃ α : AlgebraicClosure ℚ, Polynomial.aeval α cubicPoly = 0 := by
  have hdeg : 0 < (cubicPoly.map (Int.castRingHom (AlgebraicClosure ℚ))).degree := by
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.degree_eq_natDegree cubicPoly_monic.ne_zero, cubicPoly_natDegree]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg.ne'
  refine ⟨α, ?_⟩
  rw [← Polynomial.eval_map_algebraMap,
    RingHom.ext_int (algebraMap ℤ (AlgebraicClosure ℚ)) (Int.castRingHom (AlgebraicClosure ℚ))]
  exact hα

private lemma exists_root_cubic_five (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[5])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α cubicPoly = 0) :
    ∃ (β₁ β₂ β₃ : AlgebraicClosure ℚ)
      (K₂ : IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])),
      β₁ ≠ β₂ ∧ β₁ ≠ β₃ ∧ β₂ ≠ β₃ ∧
      (∀ β, β ∈ conjugateSet α ↔ β = β₁ ∨ β = β₂ ∨ β = β₃) ∧
      K₂ ≠ ⊥ ∧
      IntermediateField.adjoin ℚ_[5] ({ip β₁} : Set (AlgebraicClosure ℚ_[5])) = ⊥ ∧
      IntermediateField.adjoin ℚ_[5] ({ip β₂} : Set (AlgebraicClosure ℚ_[5])) = K₂ ∧
      IntermediateField.adjoin ℚ_[5] ({ip β₃} : Set (AlgebraicClosure ℚ_[5])) = K₂ := by
  classical
  obtain ⟨-, hα_alg, -, -, hminQ, -, -⟩ := cubicPoly_root_properties α hα
  have hhens_norm :
      ‖cubicPoly.aeval (3 : ℤ_[5])‖ < ‖cubicPoly.derivative.aeval (3 : ℤ_[5])‖ ^ 2 := by
    have hv1 : cubicPoly.aeval (3 : ℤ_[5]) = (25 : ℤ_[5]) := by
      simp only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]; norm_num
    have hv2 : cubicPoly.derivative.aeval (3 : ℤ_[5]) = (27 : ℤ_[5]) := by
      simp [cubicPoly, map_ofNat]; norm_num
    have h25 : ‖(25 : ℤ_[5])‖ = 1 / 25 := by
      rw [show (25 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) ^ 2 by norm_num, norm_pow, PadicInt.norm_p]
      norm_num
    have h27 : ‖(27 : ℤ_[5])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
      rw [show (27 : ℤ_[5]) = ((27 : ℤ) : ℤ_[5]) by norm_num, PadicInt.norm_int_lt_one_iff_dvd]
      decide
    rw [hv1, hv2, h25, h27]; norm_num
  obtain ⟨r₁, hr₁, -, -⟩ := hensels_lemma hhens_norm
  let q₁ : ℚ_[5] := (r₁ : ℚ_[5])
  have hq₁_pow : q₁ ^ 3 = 2 := by
    have hr₁' : r₁ ^ 3 - 2 = 0 := by
      simpa only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] using hr₁
    have h1 := congrArg (algebraMap ℤ_[5] ℚ_[5]) hr₁'
    rw [map_sub, map_pow] at h1
    exact sub_eq_zero.mp h1
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hq₁_pow; norm_num at hq₁_pow
  have hquad_no_root : ∀ x : ℚ_[5], x ^ 2 + q₁ * x + q₁ ^ 2 ≠ 0 := by
    intro x hx
    apply Padic.not_isSquare_neg_three
    refine ⟨(2 * x + q₁) / q₁, ?_⟩
    field_simp [hq₁_ne]
    linear_combination (-4 : ℚ_[5]) * hx
  let z₁ : AlgebraicClosure ℚ_[5] := algebraMap ℚ_[5] (AlgebraicClosure ℚ_[5]) q₁
  have hz₁_pow : z₁ ^ 3 = 2 := by
    have h1 := congrArg (algebraMap ℚ_[5] (AlgebraicClosure ℚ_[5])) hq₁_pow
    rw [map_pow] at h1; exact h1
  have hz₁_mem : z₁ ∈ (⊥ : IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])) :=
    IntermediateField.algebraMap_mem _ q₁
  let quad : Polynomial (AlgebraicClosure ℚ_[5]) :=
    Polynomial.X ^ 2 + Polynomial.C z₁ * Polynomial.X + Polynomial.C (z₁ ^ 2)
  have hquad_deg : quad.degree ≠ 0 := by
    have : quad.natDegree = 2 := by dsimp [quad]; compute_degree!
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨z₂, hz₂_root⟩ := IsAlgClosed.exists_root quad hquad_deg
  have hz₂_eq : z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 = 0 := by simpa [quad] using hz₂_root
  let z₃ : AlgebraicClosure ℚ_[5] := -z₁ - z₂
  have hz₂_pow : z₂ ^ 3 = 2 := by
    calc z₂ ^ 3 = z₁ ^ 3 + (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) := by ring
      _ = 2 := by rw [hz₁_pow, hz₂_eq, mul_zero, add_zero]
  have hz₃_pow : z₃ ^ 3 = 2 := by
    have hz₃_eq : z₃ ^ 2 + z₁ * z₃ + z₁ ^ 2 = 0 := by dsimp [z₃]; linear_combination hz₂_eq
    calc z₃ ^ 3 = z₁ ^ 3 + (z₃ - z₁) * (z₃ ^ 2 + z₁ * z₃ + z₁ ^ 2) := by ring
      _ = 2 := by rw [hz₁_pow, hz₃_eq, mul_zero, add_zero]
  have hz₂_not_bot : z₂ ∉ (⊥ : IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])) := by
    intro hz₂
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hz₂
    apply hquad_no_root x
    apply (algebraMap ℚ_[5] (AlgebraicClosure ℚ_[5])).injective
    simp only [map_add, map_pow, map_mul, map_zero, hx]; exact hz₂_eq
  have hz₃_not_bot : z₃ ∉ (⊥ : IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])) := fun hz₃ ↦
    hz₂_not_bot (by
      have h2 : z₂ = -z₁ - z₃ := by dsimp [z₃]; ring
      rw [h2]; exact sub_mem (neg_mem hz₁_mem) hz₃)
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hz₂_not_bot (h ▸ hz₁_mem)
  have hz₁₃ : z₁ ≠ z₃ := fun h ↦ hz₃_not_bot (h ▸ hz₁_mem)
  have hz₂₃ : z₂ ≠ z₃ := by
    intro h
    have h2 : 2 * z₂ = -z₁ := by have : z₂ = -z₁ - z₂ := h; linear_combination this
    apply hz₂_not_bot
    refine IntermediateField.mem_bot.mpr ⟨-q₁ / 2, ?_⟩
    apply mul_left_cancel₀ (show (2 : AlgebraicClosure ℚ_[5]) ≠ 0 by norm_num)
    rw [map_div₀, map_neg, map_ofNat]; linear_combination h2.symm
  have hmin_map : minpoly ℚ α = cubicPoly.map (Int.castRingHom ℚ) := by
    rw [hminQ]
    simp only [cubicPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    norm_num
  obtain ⟨β₁, hβ₁, hip₁⟩ := exists_conjugate_map_eq_of_aeval_zero ip hα_alg hmin_map (z := z₁)
    (by simp only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero,
      hz₁_pow])
  obtain ⟨β₂, hβ₂, hip₂⟩ := exists_conjugate_map_eq_of_aeval_zero ip hα_alg hmin_map (z := z₂)
    (by simp only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero,
      hz₂_pow])
  obtain ⟨β₃, hβ₃, hip₃⟩ := exists_conjugate_map_eq_of_aeval_zero ip hα_alg hmin_map (z := z₃)
    (by simp only [cubicPoly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero,
      hz₃_pow])
  have h12 : β₁ ≠ β₂ := fun h ↦ hz₁₂ (hip₁ ▸ hip₂ ▸ congrArg ip h)
  have h13 : β₁ ≠ β₃ := fun h ↦ hz₁₃ (hip₁ ▸ hip₃ ▸ congrArg ip h)
  have h23 : β₂ ≠ β₃ := fun h ↦ hz₂₃ (hip₂ ▸ hip₃ ▸ congrArg ip h)
  have hconj_eq : conjugateSet α = {β₁, β₂, β₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_conjugateSet_eq_natDegree α, hminQ]
      have hdeg3 : (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)).natDegree = 3 := by compute_degree!
      rw [hdeg3, Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hconj_mem : ∀ β, β ∈ conjugateSet α ↔ β = β₁ ∨ β = β₂ ∨ β = β₃ := fun β ↦ by
    simp [hconj_eq]
  let K₂ := IntermediateField.adjoin ℚ_[5] ({z₂} : Set (AlgebraicClosure ℚ_[5]))
  have hK₂_ne_bot : K₂ ≠ ⊥ := fun hbot ↦
    hz₂_not_bot (hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ_[5] z₂)
  have hK₁_eq : IntermediateField.adjoin ℚ_[5] ({ip β₁} : Set (AlgebraicClosure ℚ_[5])) = ⊥ := by
    rw [hip₁]
    exact le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz₁_mem))
      bot_le
  have hK₂_eq : IntermediateField.adjoin ℚ_[5] ({ip β₂} : Set (AlgebraicClosure ℚ_[5])) = K₂ := by
    rw [hip₂]
  have hK₃_eq : IntermediateField.adjoin ℚ_[5] ({ip β₃} : Set (AlgebraicClosure ℚ_[5])) = K₂ := by
    rw [hip₃]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · rw [Set.singleton_subset_iff]; dsimp [z₃]
      exact sub_mem (neg_mem ((bot_le : ⊥ ≤ K₂) hz₁_mem))
        (IntermediateField.mem_adjoin_simple_self ℚ_[5] z₂)
    · rw [Set.singleton_subset_iff]
      rw [show z₂ = -z₁ - z₃ by dsimp [z₃]; ring]
      exact sub_mem
        (neg_mem ((bot_le : ⊥ ≤ IntermediateField.adjoin ℚ_[5] ({z₃} :
          Set (AlgebraicClosure ℚ_[5]))) hz₁_mem))
        (IntermediateField.mem_adjoin_simple_self ℚ_[5] z₃)
  exact ⟨β₁, β₂, β₃, K₂, h12, h13, h23, hconj_mem, hK₂_ne_bot, hK₁_eq, hK₂_eq, hK₃_eq⟩

/-- Overlap counterexample at $p = 5$ for $\alpha = 2^{1/3}$: the conjugate subsets
$\mathcal{S}_K(\alpha)$ for $K \in \mathcal{Q}_{5,\alpha}$ overlap ($\mathbb{Q}_5 = \bot < K_2$),
giving $\sum_{K \in \mathcal{Q}_{5,\alpha}} |\mathcal{S}_K(\alpha)| = 4 \neq 3 = \deg(\alpha)$. -/
theorem erratum_sum_inLocalFieldSet_ne_natDegree
    (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[5]) :
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
        minpoly ℚ α = Polynomial.X ^ 3 - Polynomial.C 2 ∧
        TauCeti.primitiveMinpoly α = Polynomial.X ^ 3 - Polynomial.C 2 ∧
        (TauCeti.primitiveMinpoly α).discr = -108 ∧
        ∑ K ∈ generatedLocalFields 5 ip α, (inLocalFieldSet 5 ip K α).card = 4 ∧
        ∑ K ∈ generatedLocalFields 5 ip α, (inLocalFieldSet 5 ip K α).card ≠
          (minpoly ℚ α).natDegree := by
  classical
  obtain ⟨α, hα⟩ := exists_cubic_witness
  obtain ⟨hα0, hα_alg, hα_int, hα_not_fin, hminQ, hprim, hdiscr⟩ :=
    cubicPoly_root_properties α hα
  obtain ⟨β₁, β₂, β₃, K₂, h12, h13, h23, hconj, hK₂_ne, hK₁, hK₂, hK₃⟩ :=
    exists_root_cubic_five ip hα
  have hQ_eq : generatedLocalFields 5 ip α = {⊥, K₂} := by
    ext K
    simp only [mem_generatedLocalFields_iff, hconj, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨β, rfl | rfl | rfl, rfl⟩; exacts [Or.inl hK₁, Or.inr hK₂, Or.inr hK₃],
      by rintro (rfl | rfl); exacts [⟨β₁, Or.inl rfl, hK₁⟩, ⟨β₂, Or.inr (Or.inl rfl), hK₂⟩]⟩
  have hSbot_eq : inLocalFieldSet 5 ip ⊥ α = {β₁} := by
    ext β
    simp only [mem_inLocalFieldSet_iff, hconj, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hmem⟩
      · rfl
      · exact False.elim (hK₂_ne (hK₂ ▸ le_antisymm
          (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)) bot_le))
      · exact False.elim (hK₂_ne (hK₃ ▸ le_antisymm
          (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)) bot_le))
    · rintro rfl
      exact ⟨Or.inl rfl, hK₁ ▸ IntermediateField.mem_adjoin_simple_self ℚ_[5] _⟩
  have hSK₂_eq : inLocalFieldSet 5 ip K₂ α = {β₁, β₂, β₃} := by
    ext β
    simp only [mem_inLocalFieldSet_iff, hconj, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, bot_le (a := K₂) (hK₁ ▸ IntermediateField.mem_adjoin_simple_self _ _)⟩
    · exact ⟨Or.inr (Or.inl rfl), hK₂ ▸ IntermediateField.mem_adjoin_simple_self _ _⟩
    · exact ⟨Or.inr (Or.inr rfl), hK₃ ▸ IntermediateField.mem_adjoin_simple_self _ _⟩
  have hsum4 : ∑ K ∈ generatedLocalFields 5 ip α, (inLocalFieldSet 5 ip K α).card = 4 := by
    rw [hQ_eq, Finset.sum_pair hK₂_ne.symm, hSbot_eq, hSK₂_eq, Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdeg3 : (minpoly ℚ α).natDegree = 3 := by rw [hminQ]; compute_degree!
  refine ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hminQ, hprim, hdiscr, hsum4, ?_⟩
  omega

private lemma cubic_two_distinct_fields (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[2])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α cubicPoly = 0) :
    (generatedLocalFields 2 ip α).card = 3 := by
  classical
  obtain ⟨-, -, -, -, hminQ, -, -⟩ := cubicPoly_root_properties α hα
  have hinj : Set.InjOn
      (fun β ↦ IntermediateField.adjoin ℚ_[2] ({ip β} : Set (AlgebraicClosure ℚ_[2])))
      (conjugateSet α) := by
    intro β₁ hβ₁ β₂ hβ₂ hK_eq
    have hpow : ∀ β ∈ conjugateSet α, (ip β) ^ 3 = (2 : ℕ) := fun β hβ ↦ by
      have h1 := aeval_minpoly_of_mem_conjugateSet hβ
      rw [hminQ] at h1
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero] at h1
      simpa only [map_pow, map_ofNat, Nat.cast_ofNat] using congrArg ip h1
    exact ip.injective (eq_of_root_X_pow_sub_natCast_adjoin_eq (p := 2) (n := 3) (by decide)
      (by decide) (by decide) (hpow β₁ hβ₁) (hpow β₂ hβ₂) hK_eq)
  have hcard : (generatedLocalFields 2 ip α).card = (conjugateSet α).card :=
    Finset.card_image_of_injOn hinj
  rw [hcard, card_conjugateSet_eq_natDegree α, hminQ]
  compute_degree!

/-- Discriminant-valuation double-counting counterexample for $\alpha = 2^{1/3}$ with
discriminant $D(m_\alpha) = -108$:
1. The outer-sum over $p \in \{2, 3, 5\}$ at $p = 5$ gives
   $\mathrm{ord}_5(-108) = 0 \neq \sum_{p \in \{2,3,5\}} \sum_{K \in \mathcal{Q}_{p,\alpha}}
   \nu_p(-108)$.
2. Even for a single prime ($p = 2$), all three roots of $X^3 - 2$ generate distinct cubic fields
   ($|\mathcal{Q}_{2,\alpha}| = 3$), giving
   $\sum_{K \in \mathcal{Q}_{2,\alpha}} \nu_2(-108) = 6 \neq 2 = \mathrm{ord}_2(-108)$. -/
theorem erratum_padicValInt_discr_ne_sum_generatedLocalFields
    (ip : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
    let P : Finset ℕ := {2, 3, 5}
    have hP : ∀ p ∈ P, p.Prime := by decide
    ∃ α : AlgebraicClosure ℚ,
      α ≠ 0 ∧ IsAlgebraic ℚ α ∧ IsIntegral ℤ α ∧ ¬ IsOfFinOrder α ∧
        (TauCeti.primitiveMinpoly α).discr = -108 ∧
        (padicValInt 5 (TauCeti.primitiveMinpoly α).discr : ℝ) = 0 ∧
        (padicValInt 5 (TauCeti.primitiveMinpoly α).discr : ℝ) ≠
          (∑ p ∈ P.attach,
            let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
            ∑ _K ∈ generatedLocalFields p.1 (ip p.1) α,
              padicValAlgCl p.1 ((TauCeti.primitiveMinpoly α).discr : AlgebraicClosure ℚ_[p.1])) ∧
        (generatedLocalFields 2 (ip 2) α).card = 3 ∧
        (∑ _K ∈ generatedLocalFields 2 (ip 2) α,
          padicValAlgCl 2 ((TauCeti.primitiveMinpoly α).discr : AlgebraicClosure ℚ_[2])) = 6 ∧
        (padicValInt 2 (TauCeti.primitiveMinpoly α).discr : ℝ) = 2 ∧
        (∑ _K ∈ generatedLocalFields 2 (ip 2) α,
          padicValAlgCl 2 ((TauCeti.primitiveMinpoly α).discr : AlgebraicClosure ℚ_[2])) ≠
          (padicValInt 2 (TauCeti.primitiveMinpoly α).discr : ℝ) := by
  classical
  let P : Finset ℕ := {2, 3, 5}
  have hP : ∀ p ∈ P, p.Prime := by decide
  obtain ⟨α, hα⟩ := exists_cubic_witness
  obtain ⟨hα0, hα_alg, hα_int, hα_not_fin, -, -, hdiscr⟩ := cubicPoly_root_properties α hα
  have hv5_int : (padicValInt 5 (-108 : ℤ) : ℝ) = 0 := by
    have h5 : padicValInt 5 (-108 : ℤ) = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
    simp [h5]
  have hv2_int : (padicValInt 2 (-108 : ℤ) : ℝ) = 2 := by
    have h2 : padicValInt 2 (-108 : ℤ) = 2 := by
      have hge := (padicValInt_dvd_iff (p := 2) 2 (-108 : ℤ)).mp (by decide)
      have hlt := (padicValInt_dvd_iff (p := 2) 3 (-108 : ℤ)).not.mp (by decide)
      omega
    simp [h2]
  have hcard2 : (generatedLocalFields 2 (ip 2) α).card = 3 :=
    cubic_two_distinct_fields (ip 2) hα
  have hsum2 : (∑ _K ∈ generatedLocalFields 2 (ip 2) α,
      padicValAlgCl 2 ((-108 : ℤ) : AlgebraicClosure ℚ_[2])) = 6 := by
    rw [Finset.sum_const, hcard2, padicValAlgCl_intCast 2 (by decide), hv2_int]
    norm_num
  have hsum_outer_ge : (6 : ℝ) ≤ ∑ p ∈ P.attach,
      (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
       ∑ _K ∈ generatedLocalFields p.1 (ip p.1) α,
         padicValAlgCl p.1 ((-108 : ℤ) : AlgebraicClosure ℚ_[p.1])) := by
    have hterm_nonneg : ∀ p ∈ P.attach, 0 ≤
        (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
         ∑ _K ∈ generatedLocalFields p.1 (ip p.1) α,
           padicValAlgCl p.1 ((-108 : ℤ) : AlgebraicClosure ℚ_[p.1])) := by
      intro p _
      let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
      refine Finset.sum_nonneg fun _ _ ↦ ?_
      rw [padicValAlgCl_intCast p.1 (by decide)]
      exact Nat.cast_nonneg _
    have hsingle := Finset.single_le_sum hterm_nonneg
      (Finset.mem_attach P (⟨2, by simp [P]⟩ : {p // p ∈ P}))
    dsimp only at hsingle
    have h2_eq : (let _ : Fact (Nat.Prime 2) := ⟨hP 2 (by simp [P])⟩
        ∑ _K ∈ generatedLocalFields 2 (ip 2) α,
          padicValAlgCl 2 ((-108 : ℤ) : AlgebraicClosure ℚ_[2])) = 6 := by
      simpa using hsum2
    linarith
  refine ⟨α, hα0, hα_alg, hα_int, hα_not_fin, hdiscr, ?_, ?_, hcard2, ?_, ?_, ?_⟩
  · rw [hdiscr, hv5_int]
  · rw [hdiscr, hv5_int]; linarith
  · simpa [hdiscr] using hsum2
  · rw [hdiscr, hv2_int]
  · rw [hdiscr, hv2_int]; linarith

end ErratumOneCubic

end Papers.arxiv_2507_20141
