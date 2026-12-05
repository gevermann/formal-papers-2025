module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.ProjectiveAction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Inert Semisimple Case of `GL₂(𝔽_p)` on `ℙ¹(𝔽_p)`

This module establishes the inert semisimple spectral case (`Tr(N)² - 4 det(N)` nonsquare in
`ZMod p`, `p` odd prime) for the projective linear action `proj2Perm N` on `ℙ¹(ZMod p)`, proving
that it has zero fixed points, decomposes into uniform cycles of length `l ∣ p + 1`, has sign
determined by `IsSquare N.det`, and every root of `X² + (2 - Tr(N)² / det(N)) X + 1` in any field
extension of `ZMod p` is a primitive `l`-th root of unity, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.proj2Perm_disc_nonsq`: inert semisimple classification theorem for
  `proj2Perm N hdet` when `N.trace ^ 2 - 4 * N.det` is a nonsquare in `ZMod p`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 153–267): inert spectral analysis supporting
  Theorem 1 and Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2504_08709

private lemma two_ne_zero_inert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma mat2_cayley_hamilton_inert {p : ℕ} (N : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    N * N - N.trace • N + N.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

private def projEquivOfLinearEquiv {R V W : Type*} [DivisionRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) : Projectivization R V ≃ Projectivization R W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv x := by
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      congr 1; exact e.symm_apply_apply v
  right_inv y := by
    induction y using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      congr 1; exact e.apply_symm_apply w

private lemma nat_sq_sub_one_cast {p : ℕ} (hp : 1 ≤ p) :
    ((p ^ 2 - 1 : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp, hp2]
  ring

private lemma inert_charpoly_props {p : ℕ} [Fact p.Prime] (t d : ZMod p)
    (hdisc : ∀ s : ZMod p, s ^ 2 ≠ t ^ 2 - 4 * d) :
    let P : (ZMod p)[X] := X ^ 2 - C t * X + C d
    P.Monic ∧ P.natDegree = 2 ∧ (∀ x : ZMod p, ¬ P.IsRoot x) ∧ Irreducible P := by
  intro P
  have hdeg1 : (C t * X).degree < (X ^ 2 : (ZMod p)[X]).degree := by
    have : (X ^ 2 : (ZMod p)[X]).degree = 2 := by simp
    rw [this]; exact (degree_C_mul_X_le t).trans_lt (by decide)
  have hdeg0 : (C d).degree < (X ^ 2 - C t * X : (ZMod p)[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt hdeg1]
    have : (X ^ 2 : (ZMod p)[X]).degree = 2 := by simp
    rw [this]; exact degree_C_le.trans_lt (by decide)
  have hP_monic : P.Monic := ((monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg0
  have hP_deg : P.natDegree = 2 := by
    have hdegP : P.degree = 2 := by
      change (X ^ 2 - C t * X + C d).degree = 2
      rw [degree_add_eq_left_of_degree_lt hdeg0, degree_sub_eq_left_of_degree_lt hdeg1]
      simp
    exact natDegree_eq_of_degree_eq_some hdegP
  have hP_no_root : ∀ x : ZMod p, ¬ P.IsRoot x := by
    intro x hx
    rw [IsRoot.def] at hx
    simp only [P, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hx
    exact hdisc (2 * x - t) (by linear_combination 4 * hx)
  have hP_irr : Irreducible P := by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hab, h0, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hP_deg]
    by_cases ha1 : a.natDegree = 0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr
        ((natDegree_eq_zero_iff_degree_le_zero.mp ha1).antisymm (zero_le_degree_iff.mpr ha0)))
    · by_cases hb1 : b.natDegree = 0
      · exact Or.inr (isUnit_iff_degree_eq_zero.mpr
          ((natDegree_eq_zero_iff_degree_le_zero.mp hb1).antisymm (zero_le_degree_iff.mpr hb0)))
      · exfalso
        have ha_eq : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ :=
          exists_root_of_degree_eq_one ((degree_eq_natDegree ha0).trans (by simp [ha_eq]))
        exact hP_no_root r (by rw [IsRoot.def, hab, eval_mul, hr, zero_mul])
  exact ⟨hP_monic, hP_deg, hP_no_root, hP_irr⟩

private lemma inert_sign_iff_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard_K_units : Fintype.card Kˣ = p ^ 2 - 1)
    {d : ZMod p} (hd : d ≠ 0) {αu : Kˣ}
    (hα_pow_succ : (αu : K) ^ (p + 1) = algebraMap (ZMod p) K d)
    (hker_φ : ∀ x : Kˣ, x ∈ (powMonoidHom (p - 1) : Kˣ →* Kˣ).ker ↔
      ∃ c : (ZMod p)ˣ, Units.map (algebraMap (ZMod p) K).toMonoidHom c = x)
    (hcard_H : Fintype.card (powMonoidHom (p - 1) : Kˣ →* Kˣ).range = p + 1) :
    let φ : Kˣ →* Kˣ := powMonoidHom (p - 1)
    let rH : φ.range := ⟨φ αu, ⟨αu, rfl⟩⟩
    (Equiv.Perm.sign (Equiv.mulLeft rH) : ℤ) = 1 ↔ IsSquare d := by
  classical
  intro φ rH
  have hp : p.Prime := Fact.out
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hevenH : Even (Fintype.card φ.range) := by
    rw [hcard_H]
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  rw [(sign_mulLeft_of_isCyclic_even hevenH rH).1]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = p ^ 2 - 1 := by
    rw [← hcard_K_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hfact_g : (orderOf g : ℤ) = ((p + 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
    rw [hord_g]; exact nat_sq_sub_one_cast hp.one_le
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg αu)
  have hsq_rH : IsSquare rH ↔ Even k := by
    constructor
    · rintro ⟨⟨y, x, rfl⟩, hy⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      have hval : φ αu = φ x * φ x := congrArg Subtype.val hy
      rw [← hk, ← hm] at hval
      simp only [φ, powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, ← zpow_add] at hval
      rw [zpow_eq_zpow_iff_modEq] at hval
      have hdiv : (orderOf g : ℤ) ∣ (m * (p - 1 : ℕ) + m * (p - 1 : ℕ)) - k * (p - 1 : ℕ) :=
        Int.ModEq.dvd hval
      have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) :=
        Int.natCast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)
      rw [hfact_g, show m * (p - 1 : ℕ) + m * (p - 1 : ℕ) - k * (p - 1 : ℕ) =
          (2 * m - k) * ((p - 1 : ℕ) : ℤ) by ring] at hdiv
      have hdiv2 : ((p + 1 : ℕ) : ℤ) ∣ 2 * m - k :=
        (mul_dvd_mul_iff_right hpm1_pos.ne').mp hdiv
      obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
      have h2div : (2 : ℤ) ∣ 2 * m - k := dvd_trans ⟨(c + 1 : ℤ), by omega⟩ hdiv2
      obtain ⟨t, ht⟩ := h2div
      exact ⟨m - t, by omega⟩
    · rintro ⟨m, rfl⟩
      refine ⟨⟨φ (g ^ m), ⟨g ^ m, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change φ αu = φ (g ^ m) * φ (g ^ m)
      rw [← hk, ← map_mul, ← zpow_add]
  rw [hsq_rH]
  constructor
  · rintro ⟨m, rfl⟩
    have hpow_m : ((g ^ ((p + 1 : ℕ) * m) : Kˣ) : K) ^ (p - 1) = 1 := by
      have h1 : (g ^ ((p + 1 : ℕ) * m)) ^ (p - 1) = 1 := by
        rw [← zpow_natCast, ← zpow_mul,
          show ((p + 1 : ℕ) : ℤ) * m * ((p - 1 : ℕ) : ℤ) = (orderOf g : ℤ) * m by
            rw [hfact_g]; ring,
          zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      simpa using congrArg Units.val h1
    have hmem_ker : g ^ ((p + 1 : ℕ) * m) ∈ φ.ker := by
      rw [MonoidHom.mem_ker]; apply Units.ext; simpa [φ] using hpow_m
    obtain ⟨c, hc⟩ := (hker_φ _).mp hmem_ker
    refine ⟨(c : ZMod p), ?_⟩
    apply ι.injective
    rw [map_mul]
    change ι d = ι (c : ZMod p) * ι (c : ZMod p)
    rw [← hα_pow_succ]
    have hcu : ι (c : ZMod p) = ((g ^ ((p + 1 : ℕ) * m) : Kˣ) : K) := congrArg Units.val hc
    rw [hcu]
    have hsq_u : αu ^ (p + 1) = g ^ ((p + 1 : ℕ) * m) * g ^ ((p + 1 : ℕ) * m) := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1; ring
    simpa using congrArg Units.val hsq_u
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hd (by rw [ha, h0, zero_mul])
    let au : Kˣ := Units.map ι.toMonoidHom (Units.mk0 a ha0)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg au)
    have hau_ker : au ∈ φ.ker := (hker_φ au).mpr ⟨Units.mk0 a ha0, rfl⟩
    have hm_div : ((p + 1 : ℕ) : ℤ) ∣ m := by
      have h1 : g ^ (m * ((p - 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, hm, zpow_natCast]
        exact MonoidHom.mem_ker.mp hau_ker
      have hdiv : (orderOf g : ℤ) ∣ m * ((p - 1 : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr h1
      have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) :=
        Int.natCast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)
      rw [hfact_g] at hdiv
      exact (mul_dvd_mul_iff_right hpm1_pos.ne').mp hdiv
    obtain ⟨m', rfl⟩ := hm_div
    have hdet_u : αu ^ (p + 1) = au * au := by
      apply Units.ext
      simpa [au, hα_pow_succ, map_mul] using congrArg ι ha
    rw [← hk, ← hm, ← zpow_natCast, ← zpow_mul, ← zpow_add] at hdet_u
    rw [zpow_eq_zpow_iff_modEq] at hdet_u
    have hdiv : (orderOf g : ℤ) ∣
        ((p + 1 : ℕ) : ℤ) * m' + ((p + 1 : ℕ) : ℤ) * m' - k * ((p + 1 : ℕ) : ℤ) :=
      Int.ModEq.dvd hdet_u
    have hpp1_pos : (0 : ℤ) < ((p + 1 : ℕ) : ℤ) := by positivity
    rw [hfact_g, mul_comm ((p + 1 : ℕ) : ℤ),
      show ((p + 1 : ℕ) : ℤ) * m' + ((p + 1 : ℕ) : ℤ) * m' - k * ((p + 1 : ℕ) : ℤ) =
        (2 * m' - k) * ((p + 1 : ℕ) : ℤ) by ring] at hdiv
    have hdiv2 : ((p - 1 : ℕ) : ℤ) ∣ 2 * m' - k :=
      (mul_dvd_mul_iff_right hpp1_pos.ne').mp hdiv
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
    have h2div : (2 : ℤ) ∣ 2 * m' - k := dvd_trans ⟨(c : ℤ), by omega⟩ hdiv2
    obtain ⟨t, ht⟩ := h2div
    exact ⟨m' - t, by omega⟩

private lemma inert_roots_isPrimitiveRoot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type} [Field K] [Algebra (ZMod p) K]
    {t d : ZMod p} (hd : d ≠ 0) {α rK : K} {l : ℕ}
    (hα_ne0 : α ≠ 0) (hrK_ne0 : rK ≠ 0) (hrK_ne1 : rK ≠ 1)
    (hα_sum : α + α ^ p = algebraMap (ZMod p) K t)
    (hα_prod : α * α ^ p = algebraMap (ZMod p) K d)
    (hrK_eq : rK = α ^ p / α)
    (hl_pos : 0 < l) (hl_dvd : l ∣ p + 1) (hord_rK : orderOf rK = l) :
    ∀ (L : Type*) [Field L] [Algebra (ZMod p) L] (μ : L),
      ((X ^ 2 + C (2 - t ^ 2 * d⁻¹) * X + 1).map (algebraMap (ZMod p) L)).IsRoot μ →
        IsPrimitiveRoot μ l := by
  have hp : p.Prime := Fact.out
  have h2 := two_ne_zero_inert hp2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let f : (ZMod p)[X] := X ^ 2 + C (2 - t ^ 2 * d⁻¹) * X + 1
  have hsum_r : rK + rK⁻¹ = ι (t ^ 2 * d⁻¹ - 2) := by
    rw [hrK_eq, inv_div]
    have hαp_ne0 : α ^ p ≠ 0 := pow_ne_zero p hα_ne0
    have hdetK : ι d ≠ 0 := fun h0 ↦ hd (ι.injective (by simpa using h0))
    rw [map_sub, map_mul, map_pow, map_inv₀, map_ofNat]
    calc α ^ p / α + α / α ^ p
        = ((α ^ p) ^ 2 + α ^ 2) / (α * α ^ p) := by field_simp
      _ = ((α + α ^ p) ^ 2 - 2 * (α * α ^ p)) / (α * α ^ p) := by ring
      _ = (ι t ^ 2 - 2 * ι d) / ι d := by rw [hα_sum, hα_prod]
      _ = ι t ^ 2 * (ι d)⁻¹ - 2 := by field_simp
  have hf_mapK : f.map ι = (X - C rK) * (X - C rK⁻¹) := by
    have hf_expand : f.map ι = X ^ 2 + C (ι (2 - t ^ 2 * d⁻¹)) * X + 1 := by simp [f]
    rw [hf_expand]
    have hcoeff : C (ι (2 - t ^ 2 * d⁻¹)) = -C (rK + rK⁻¹) := by
      rw [hsum_r, ← map_neg, ← map_neg]; congr 2; ring
    rw [hcoeff, map_add]
    calc X ^ 2 + -(C rK + C rK⁻¹) * X + 1
        = X ^ 2 - (C rK + C rK⁻¹) * X + C (rK * rK⁻¹) := by
            rw [mul_inv_cancel₀ hrK_ne0, map_one]; ring
      _ = (X - C rK) * (X - C rK⁻¹) := by rw [map_mul]; ring
  have hprim_rK : IsPrimitiveRoot rK l := by
    rw [← hord_rK]; exact IsPrimitiveRoot.orderOf rK
  have hprim_rK_inv : IsPrimitiveRoot rK⁻¹ l := by
    have h1 : orderOf rK⁻¹ = l := by
      have hinv : rK⁻¹ = ((Units.mk0 rK hrK_ne0)⁻¹ : Kˣ) := rfl
      rw [hinv, orderOf_units, orderOf_inv, ← orderOf_units]
      exact hord_rK
    rw [← h1]; exact IsPrimitiveRoot.orderOf rK⁻¹
  intro L _ _ μ hμ
  have _ : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  have hnot_dvd : ¬ p ∣ l := by
    intro hdvd
    have h1 : p ∣ p + 1 := hdvd.trans hl_dvd
    have h2' : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
    exact hp.not_dvd_one h2'
  by_cases hreq : rK = rK⁻¹
  · have hrK_sq : rK ^ 2 = 1 := by
      calc rK ^ 2 = rK * rK := sq rK
        _ = rK * rK⁻¹ := by rw [← hreq]
        _ = 1 := mul_inv_cancel₀ hrK_ne0
    have hrK_neg1 : rK = -1 := by
      have hdiff : (rK - 1) * (rK + 1) = 0 := by linear_combination hrK_sq
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrK_ne1))
    have hord2 : l = 2 := by
      rw [← hord_rK, hrK_neg1]
      have hne1 : (-1 : K) ≠ 1 := by
        intro h1
        have h2K : (2 : K) = 0 := by linear_combination -h1
        exact h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h2K))
      have hdvd : orderOf (-1 : K) ∣ 2 := orderOf_dvd_of_pow_eq_one (by ring)
      exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left
        fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
    have hf_eq : f = (X + 1) ^ 2 := by
      apply Polynomial.map_injective ι ι.injective
      rw [hf_mapK, hrK_neg1, inv_neg, inv_one, Polynomial.map_pow, Polynomial.map_add,
        map_X, Polynomial.map_one, sq]
      simp [sub_neg_eq_add]
    change (f.map (algebraMap (ZMod p) L)).IsRoot μ at hμ
    rw [hf_eq, Polynomial.map_pow, Polynomial.map_add, map_X, Polynomial.map_one, IsRoot.def,
      eval_pow, eval_add, eval_X, eval_one, sq_eq_zero_iff] at hμ
    have hμ_eq : μ = -1 := eq_neg_of_add_eq_zero_left hμ
    rw [hord2, hμ_eq]
    have h2L : (2 : L) ≠ 0 := fun h0 ↦
      h2 ((algebraMap (ZMod p) L).injective (by rw [map_ofNat, map_zero]; exact h0))
    have hne1L : (-1 : L) ≠ 1 := fun h1 ↦ h2L (by linear_combination -h1)
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by ring, fun k hk ↦ ?_⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by omega⟩
    · exfalso
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hk
      exact hne1L hk
  · have hf_monic : f.Monic := by
      have hd1 : (C (2 - t ^ 2 * d⁻¹) * X).degree < (X ^ 2 : (ZMod p)[X]).degree := by
        have : (X ^ 2 : (ZMod p)[X]).degree = 2 := by simp
        rw [this]; exact (degree_C_mul_X_le _).trans_lt (by decide)
      have hd0 : (1 : (ZMod p)[X]).degree <
          (X ^ 2 + C (2 - t ^ 2 * d⁻¹) * X : (ZMod p)[X]).degree := by
        rw [degree_add_eq_left_of_degree_lt hd1]
        have : (X ^ 2 : (ZMod p)[X]).degree = 2 := by simp
        rw [this]; exact degree_one_le.trans_lt (by decide)
      exact ((monic_X_pow 2).add_of_left hd1).add_of_left hd0
    have hdvd_K : f.map ι ∣ Polynomial.cyclotomic l K := by
      rw [hf_mapK]
      have hd1 : X - C rK ∣ Polynomial.cyclotomic l K :=
        dvd_iff_isRoot.mpr (hprim_rK.isRoot_cyclotomic hl_pos)
      have hd2 : X - C rK⁻¹ ∣ Polynomial.cyclotomic l K :=
        dvd_iff_isRoot.mpr (hprim_rK_inv.isRoot_cyclotomic hl_pos)
      have hcop : IsCoprime (X - C rK) (X - C rK⁻¹) := by
        refine ⟨C (rK⁻¹ - rK)⁻¹, -C (rK⁻¹ - rK)⁻¹, ?_⟩
        have hne : rK⁻¹ - rK ≠ 0 := sub_ne_zero.mpr (Ne.symm hreq)
        calc C (rK⁻¹ - rK)⁻¹ * (X - C rK) + -C (rK⁻¹ - rK)⁻¹ * (X - C rK⁻¹)
            = C (rK⁻¹ - rK)⁻¹ * C (rK⁻¹ - rK) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      exact hcop.mul_dvd hd1 hd2
    have hdvd_ZMod : f ∣ Polynomial.cyclotomic l (ZMod p) := by
      rw [← modByMonic_eq_zero_iff_dvd hf_monic]
      apply Polynomial.map_injective ι ι.injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic ι hf_monic, Polynomial.map_cyclotomic]
      exact (modByMonic_eq_zero_iff_dvd (hf_monic.map ι)).mpr hdvd_K
    have hdvd_L : f.map (algebraMap (ZMod p) L) ∣ Polynomial.cyclotomic l L := by
      rw [← Polynomial.map_cyclotomic l (algebraMap (ZMod p) L)]
      exact Polynomial.map_dvd (algebraMap (ZMod p) L) hdvd_ZMod
    have hroot_cyc : (Polynomial.cyclotomic l L).IsRoot μ := by
      obtain ⟨q₀, hq₀⟩ := hdvd_L
      rw [IsRoot.def, hq₀, eval_mul, IsRoot.def.mp hμ, zero_mul]
    have _ : NeZero ((l : ℕ) : L) :=
      ⟨fun h0 ↦ hnot_dvd ((CharP.cast_eq_zero_iff L p l).mp h0)⟩
    exact (Polynomial.isRoot_cyclotomic_iff (n := l)).mp hroot_cyc

/-- Inert semisimple spectral case (`Tr(N)² - 4 det(N)` nonsquare): for an odd prime `p` and
invertible `2 × 2` matrix `N` over `ZMod p` whose discriminant is a nonsquare, `proj2Perm N hdet`
has `0` fixed points, all cycles of equal length `l ∣ p + 1` (`1 < l`), sign determined by
`IsSquare N.det`, and every root of `X² + (2 - Tr(N)² / det(N)) X + 1` in any field extension of
`ZMod p` is a primitive `l`-th root of unity. -/
theorem proj2Perm_disc_nonsq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    [DecidableEq (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : N.det ≠ 0)
    (hdisc : ∀ s : ZMod p, s ^ 2 ≠ N.trace ^ 2 - 4 * N.det) :
    (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 0 ∧
      ∃ l : ℕ, 1 < l ∧ l ∣ p + 1 ∧
        (proj2Perm N hdet).cycleType = Multiset.replicate ((p + 1) / l) l ∧
        ((Equiv.Perm.sign (proj2Perm N hdet) : ℤ) = 1 ↔ IsSquare N.det) ∧
        ∀ (L : Type*) [Field L] [Algebra (ZMod p) L] (μ : L),
          ((X ^ 2 + C (2 - N.trace ^ 2 * N.det⁻¹) * X + 1).map
            (algebraMap (ZMod p) L)).IsRoot μ → IsPrimitiveRoot μ l := by
  classical
  have hp : p.Prime := Fact.out
  let P : (ZMod p)[X] := X ^ 2 - C N.trace * X + C N.det
  obtain ⟨hP_monic, hP_deg, hP_no_root, hP_irr⟩ := inert_charpoly_props N.trace N.det hdisc
  have _ : Fact (Irreducible P) := ⟨hP_irr⟩
  let K := AdjoinRoot P
  let α : K := AdjoinRoot.root P
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hα_eq : α ^ 2 - ι N.trace * α + ι N.det = 0 := by
    have h := AdjoinRoot.eval₂_root P
    change eval₂ (AdjoinRoot.of P) α (X ^ 2 - C N.trace * X + C N.det) = 0 at h
    rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_C] at h
    exact h
  have hα_ne_alg : ∀ c : ZMod p, α ≠ ι c := by
    intro c hc
    apply hP_no_root c
    rw [IsRoot.def]
    apply ι.injective
    have h := hα_eq
    rw [hc] at h
    simpa [P, map_add, map_sub, map_mul, map_pow] using h
  have hα_ne0 : α ≠ 0 := by simpa using hα_ne_alg 0
  let eK : (Fin 2 → ZMod p) ≃ₗ[ZMod p] K := LinearEquiv.ofBijective
    { toFun := fun v ↦ ι (v 0) + ι (v 1) * α
      map_add' := fun u v ↦ by simp [map_add]; ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul]
        ring }
    ⟨by
      intro u v h
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
      have hsub : ι (u 0 - v 0) + ι (u 1 - v 1) * α = 0 := by
        simp only [map_sub]; linear_combination h
      have h1 : u 1 = v 1 := by
        by_contra hne
        have hsub1 : u 1 - v 1 ≠ 0 := sub_ne_zero.mpr hne
        apply hα_ne_alg (-(u 0 - v 0) / (u 1 - v 1))
        apply mul_left_cancel₀ (show ι (u 1 - v 1) ≠ 0 from
          fun h0 ↦ hsub1 (ι.injective (by simpa using h0)))
        rw [← map_mul, mul_div_cancel₀ _ hsub1, map_neg]
        linear_combination hsub
      have h0 : u 0 = v 0 := by
        rw [h1, sub_self, map_zero, zero_mul, add_zero] at hsub
        exact sub_eq_zero.mp (ι.injective (by simpa using hsub))
      ext i; fin_cases i <;> assumption,
    by
      intro y
      induction y using AdjoinRoot.induction_on with
      | ih g =>
        let r := g %ₘ P
        have hr_eq : AdjoinRoot.mk P g = AdjoinRoot.mk P r := by
          have hdiv := Polynomial.modByMonic_add_div g P
          have h1 := congrArg (AdjoinRoot.mk P) hdiv
          rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
          exact h1.symm
        have hr_deg : r.degree < 2 := by
          have hlt := Polynomial.degree_modByMonic_lt g hP_monic
          rw [degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hlt
          exact hlt
        have hr_repr : r = C (r.coeff 0) + C (r.coeff 1) * X := by
          ext n
          rcases n with _ | (_ | n)
          · simp
          · simp
          · have hzero : r.coeff (n + 2) = 0 :=
              coeff_eq_zero_of_degree_lt (hr_deg.trans_le (by exact_mod_cast Nat.le_add_left 2 n))
            rw [coeff_add, coeff_C_mul, coeff_C, coeff_X]
            simp [hzero]
        refine ⟨![r.coeff 0, r.coeff 1], ?_⟩
        change ι (r.coeff 0) + ι (r.coeff 1) * α = AdjoinRoot.mk P g
        conv_rhs => rw [hr_eq, hr_repr, map_add, map_mul]
        rfl⟩
  let _ : Fintype K := Fintype.ofEquiv (Fin 2 → ZMod p) eK.toEquiv
  have hcard_K : Fintype.card K = p ^ 2 := by
    rw [Fintype.card_congr eK.toEquiv.symm, Fintype.card_pi]
    simp [ZMod.card, sq]
  have hcard_K_units : Fintype.card Kˣ = p ^ 2 - 1 := by
    have h1 := Fintype.card_units (α := K)
    omega
  -- Intertwine `proj2Perm N` with multiplication by `α` on `ℙ¹(K)`
  let e₀ : Fin 2 → ZMod p := ![1, 0]
  let e₁ : Fin 2 → ZMod p := N *ᵥ e₀
  have hN10_ne : N 1 0 ≠ 0 := by
    intro h10
    apply hP_no_root (N 0 0)
    rw [IsRoot.def]
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C,
      Matrix.trace_fin_two, Matrix.det_fin_two, h10, mul_zero, sub_zero]
    ring
  let θ : K ≃ₗ[ZMod p] (Fin 2 → ZMod p) := LinearEquiv.ofBijective
    { toFun := fun y ↦ (eK.symm y 0) • e₀ + (eK.symm y 1) • e₁
      map_add' := fun x y ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c x ↦ by simp [map_smul, smul_add, smul_smul] }
    ⟨by
      intro x y h
      apply eK.symm.injective
      have h0 : eK.symm x 0 + eK.symm x 1 * N 0 0 = eK.symm y 0 + eK.symm y 1 * N 0 0 := by
        have := congrFun h 0
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero] at this
        exact this
      have h1 : eK.symm x 1 * N 1 0 = eK.symm y 1 * N 1 0 := by
        have := congrFun h 1
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at this
        exact this
      have hv1 : eK.symm x 1 = eK.symm y 1 := mul_right_cancel₀ hN10_ne h1
      have hv0 : eK.symm x 0 = eK.symm y 0 := by linear_combination h0 - N 0 0 * hv1
      ext i; fin_cases i <;> assumption,
    by
      intro w
      refine ⟨eK ![w 0 - N 0 0 * (w 1 / N 1 0), w 1 / N 1 0], ?_⟩
      change (eK.symm (eK ![w 0 - N 0 0 * (w 1 / N 1 0), w 1 / N 1 0]) 0) • e₀ +
          (eK.symm (eK ![w 0 - N 0 0 * (w 1 / N 1 0), w 1 / N 1 0]) 1) • e₁ = w
      rw [eK.symm_apply_apply]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, e₁, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
          mul_zero, add_zero]
        ring
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, e₁, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
          mul_zero, add_zero, zero_add]
        exact div_mul_cancel₀ (w 1) hN10_ne⟩
  have hθ_mul : ∀ y : K, θ (α * y) = N *ᵥ θ y := by
    intro y
    set v := eK.symm y
    have hy : y = ι (v 0) + ι (v 1) * α := by
      have := eK.apply_symm_apply y; exact this.symm
    have hαy : α * y = ι (-N.det * v 1) + ι (v 0 + N.trace * v 1) * α := by
      rw [hy]
      simp only [map_add, map_mul, map_neg]
      linear_combination ι (v 1) * hα_eq
    have heK_αy : eK.symm (α * y) = ![-N.det * v 1, v 0 + N.trace * v 1] := by
      apply eK.injective; rw [eK.apply_symm_apply]; exact hαy
    have hCH : N *ᵥ e₁ = (-N.det) • e₀ + N.trace • e₁ := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M *ᵥ e₀)
        (mat2_cayley_hamilton_inert N)
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec] at h0
      rw [← Matrix.mulVec_mulVec] at h0
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        e₁, neg_mul] at hi ⊢
      linear_combination hi
    change (eK.symm (α * y) 0) • e₀ + (eK.symm (α * y) 1) • e₁ =
      N *ᵥ ((v 0) • e₀ + (v 1) • e₁)
    rw [heK_αy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hCH]
    ext i; fin_cases i <;> simp [e₁] <;> ring
  -- Identify `ℙ¹(K)` with `H = range (x ↦ x ^ (p - 1))` inside `Kˣ`
  let φ : Kˣ →* Kˣ := powMonoidHom (p - 1)
  have hker_φ : ∀ x : Kˣ, x ∈ φ.ker ↔ ∃ c : (ZMod p)ˣ, Units.map ι.toMonoidHom c = x := by
    have hsub : Set.range (Units.map ι.toMonoidHom) ⊆ (φ.ker : Set Kˣ) := by
      rintro _ ⟨c, rfl⟩
      change Units.map ι.toMonoidHom c ∈ φ.ker
      rw [MonoidHom.mem_ker]
      apply Units.ext
      change (ι (c : ZMod p)) ^ (p - 1) = 1
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one c.ne_zero, map_one]
    have hfin_ker : Fintype.card φ.ker ≤ p - 1 := by
      let poly : K[X] := X ^ (p - 1) - 1
      have hpoly_ne : poly ≠ 0 := by
        have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
        exact X_pow_sub_C_ne_zero hpos (1 : K)
      have hinj : Function.Injective (fun x : φ.ker ↦ (x.1 : K)) :=
        fun x y h ↦ Subtype.ext (Units.ext h)
      have hmem : ∀ x : φ.ker, (x.1 : K) ∈ poly.roots := by
        intro x
        rw [mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        have hx := MonoidHom.mem_ker.mp x.2
        simpa [φ] using congrArg Units.val hx
      have hcard_le : Fintype.card φ.ker ≤ poly.roots.toFinset.card := by
        calc Fintype.card φ.ker
            = (Finset.univ.image fun x : φ.ker ↦ (x.1 : K)).card :=
                (Finset.card_image_of_injective _ hinj).symm
          _ ≤ poly.roots.toFinset.card := Finset.card_le_card fun z hz ↦ by
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
                exact Multiset.mem_toFinset.mpr (hmem x)
      have hdeg : poly.natDegree ≤ p - 1 := by
        simpa [poly] using (natDegree_X_pow_sub_C (n := p - 1) (a := (1 : K))).le
      exact hcard_le.trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans hdeg))
    have hcard_img : Fintype.card (Set.range (Units.map ι.toMonoidHom)) = p - 1 := by
      have hinj : Function.Injective (Units.map ι.toMonoidHom) :=
        fun a b h ↦ Units.ext (ι.injective (congrArg Units.val h))
      rw [← ZMod.card_units p]
      exact (Fintype.card_of_bijective (Equiv.ofInjective _ hinj).bijective).symm
    have hset_eq : Set.range (Units.map ι.toMonoidHom) = (φ.ker : Set Kˣ) := by
      apply Set.eq_of_subset_of_card_le hsub
      have : Fintype.card φ.ker ≤ Fintype.card (Set.range (Units.map ι.toMonoidHom)) := by
        rw [hcard_img]; exact hfin_ker
      simpa [Set.toFinset_card] using this
    intro x
    change x ∈ (φ.ker : Set Kˣ) ↔ _
    rw [← hset_eq]
    rfl
  let H := φ.range
  have hcard_ker : Fintype.card φ.ker = p - 1 := by
    have hinj : Function.Injective (fun c : (ZMod p)ˣ ↦
        (⟨Units.map ι.toMonoidHom c, (hker_φ _).mpr ⟨c, rfl⟩⟩ : φ.ker)) :=
      fun a b h ↦ Units.ext (ι.injective (congrArg (fun z : φ.ker ↦ (z.1 : K)) h))
    have hsurj : Function.Surjective (fun c : (ZMod p)ˣ ↦
        (⟨Units.map ι.toMonoidHom c, (hker_φ _).mpr ⟨c, rfl⟩⟩ : φ.ker)) := by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := (hker_φ x).mp hx
      exact ⟨c, rfl⟩
    rw [← ZMod.card_units p]
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm
  have hcard_H : Fintype.card H = p + 1 := by
    have hmul : Fintype.card (Kˣ ⧸ φ.ker) * Fintype.card φ.ker = Fintype.card Kˣ := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      simp only [Nat.card_eq_fintype_card] at h1
      exact h1.symm
    have hq_eq : Fintype.card (Kˣ ⧸ φ.ker) = Fintype.card H :=
      Fintype.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq_eq, hcard_ker, hcard_K_units] at hmul
    have hfact : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have hz := nat_sq_sub_one_cast hp.one_le
      exact_mod_cast hz
    rw [hfact] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hmul
  let eH : Projectivization (ZMod p) K ≃ H := by
    let toFun : Projectivization (ZMod p) K → H :=
      Projectivization.lift
        (fun x : {x : K // x ≠ 0} ↦ ⟨φ (Units.mk0 x.1 x.2), ⟨Units.mk0 x.1 x.2, rfl⟩⟩)
        (fun a b c hc ↦ by
          have hc0 : c ≠ 0 := fun h0 ↦ a.2 (by simp [hc, h0])
          apply Subtype.ext
          change φ (Units.mk0 a.1 a.2) = φ (Units.mk0 b.1 b.2)
          have hab : Units.mk0 a.1 a.2 = Units.map ι.toMonoidHom (Units.mk0 c hc0) *
              Units.mk0 b.1 b.2 := by
            apply Units.ext
            simpa [Algebra.smul_def, ι] using hc
          rw [hab, map_mul]
          have hker : φ (Units.map ι.toMonoidHom (Units.mk0 c hc0)) = 1 :=
            MonoidHom.mem_ker.mp ((hker_φ _).mpr ⟨Units.mk0 c hc0, rfl⟩)
          rw [hker, one_mul])
    refine Equiv.ofBijective toFun ⟨?_, ?_⟩
    · intro x y h
      induction x using Projectivization.ind with
      | h a ha =>
        induction y using Projectivization.ind with
        | h b hb =>
          have hφ : φ (Units.mk0 a ha) = φ (Units.mk0 b hb) := congrArg Subtype.val h
          have hker : Units.mk0 a ha * (Units.mk0 b hb)⁻¹ ∈ φ.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hφ, mul_inv_cancel]
          obtain ⟨c, hc⟩ := (hker_φ _).mp hker
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨c, ?_⟩
          have hcval : ι (c : ZMod p) = a * b⁻¹ := by
            have h1 := congrArg Units.val hc
            simpa [Units.val_inv_eq_inv_val] using h1
          rw [Units.smul_def, Algebra.smul_def, hcval, inv_mul_cancel_right₀ hb]
    · rintro ⟨y, x, rfl⟩
      exact ⟨Projectivization.mk (ZMod p) (x : K) x.ne_zero, Subtype.ext (by simp [toFun])⟩
  let eProj : Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ H :=
    (projEquivOfLinearEquiv θ.symm).trans eH
  let αu : Kˣ := Units.mk0 α hα_ne0
  let rH : H := ⟨φ αu, ⟨αu, rfl⟩⟩
  have hrH_ne1 : rH ≠ 1 := by
    intro h1
    have hker : αu ∈ φ.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val h1)
    obtain ⟨c, hc⟩ := (hker_φ αu).mp hker
    exact hα_ne_alg (c : ZMod p) (congrArg Units.val hc).symm
  have hact : eProj.permCongr (proj2Perm N hdet) = Equiv.mulLeft rH := by
    apply Equiv.ext
    intro z
    obtain ⟨y, rfl⟩ := eH.surjective z
    induction y using Projectivization.ind with
    | h x hx =>
      have hsymm : eProj.symm (eH (Projectivization.mk (ZMod p) x hx)) =
          Projectivization.mk (ZMod p) (θ x) (fun h0 ↦ hx (θ.injective (by simpa using h0))) := by
        change (projEquivOfLinearEquiv θ.symm).symm
            (eH.symm (eH (Projectivization.mk (ZMod p) x hx))) = _
        rw [eH.symm_apply_apply]
        exact Projectivization.map_mk θ.toLinearMap θ.injective x hx
      rw [Equiv.permCongr_apply, hsymm, proj2Perm_mk]
      have hNθ_ne : N *ᵥ θ x ≠ 0 := fun h0 ↦ by
        have h1 : θ x = 0 :=
          mulVecLin_injective_of_det_ne_zero hdet (by simpa [Matrix.mulVecLin_apply] using h0)
        exact hx (θ.injective (by simpa using h1))
      have hmap : Projectivization.map θ.symm.toLinearMap θ.symm.injective
          (Projectivization.mk (ZMod p) (N *ᵥ θ x) hNθ_ne) =
          Projectivization.mk (ZMod p) (α * x) (mul_ne_zero hα_ne0 hx) := by
        rw [Projectivization.map_mk]
        congr 1
        apply θ.injective
        simp [hθ_mul]
      change eH (Projectivization.map θ.symm.toLinearMap θ.symm.injective
        (Projectivization.mk (ZMod p) (N *ᵥ θ x) hNθ_ne)) =
        rH * eH (Projectivization.mk (ZMod p) x hx)
      rw [hmap]
      apply Subtype.ext
      change φ (Units.mk0 (α * x) _) = φ αu * φ (Units.mk0 x hx)
      rw [← map_mul]
      congr 1
      apply Units.ext; rfl
  have hfix : (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 0 := by
    have h1 := card_fixedPoints_permCongr eProj (proj2Perm N hdet)
    rw [hact] at h1
    rw [← h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hfz
    exact hrH_ne1 (mul_right_cancel (b := z) (by simpa using hfz))
  have hord_pos := orderOf_pos rH
  have hord_gt1 : 1 < orderOf rH := by
    have hne1 : orderOf rH ≠ 1 := fun h1 ↦ hrH_ne1 (orderOf_eq_one_iff.mp h1)
    omega
  have hord_dvd : orderOf rH ∣ p + 1 := by
    rw [← hcard_H]; exact orderOf_dvd_card
  have hct : (proj2Perm N hdet).cycleType =
      Multiset.replicate ((p + 1) / orderOf rH) (orderOf rH) := by
    have h1 := cycleType_permCongr eProj (proj2Perm N hdet)
    rw [hact, cycleType_mulLeft hrH_ne1, hcard_H] at h1
    exact h1.symm
  -- Frobenius conjugation: `α^p` is the other root of `P`
  have hcharK : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hαp_root : (α ^ p) ^ 2 - ι N.trace * (α ^ p) + ι N.det = 0 := by
    have hpow := congrArg (fun z : K ↦ z ^ p) hα_eq
    rw [zero_pow hp.ne_zero, add_pow_char, sub_pow_char, mul_pow, ← pow_mul, mul_comm 2 p,
      pow_mul] at hpow
    have hιp : ∀ c : ZMod p, (ι c) ^ p = ι c := fun c ↦ by rw [← map_pow, ZMod.pow_card]
    rw [hιp N.trace, hιp N.det] at hpow
    exact hpow
  have hαp_ne : α ^ p ≠ α := by
    intro heq
    apply hrH_ne1
    apply Subtype.ext
    apply Units.ext
    change α ^ (p - 1) = 1
    apply mul_right_cancel₀ hα_ne0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, heq]
  have hα_sum : α + α ^ p = ι N.trace := by
    have hdiff : (α ^ p - α) * (α ^ p + α - ι N.trace) = 0 := by
      linear_combination hαp_root - hα_eq
    have hsum0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hαp_ne)
    linear_combination hsum0
  have hα_prod : α * α ^ p = ι N.det := by
    linear_combination -hα_eq + α * hα_sum
  have hα_pow_succ : (αu : K) ^ (p + 1) = ι N.det := by
    change α ^ (p + 1) = ι N.det
    rw [pow_succ', hα_prod]
  have hsign_iff : (Equiv.Perm.sign (proj2Perm N hdet) : ℤ) = 1 ↔ IsSquare N.det := by
    have hsign_eq : Equiv.Perm.sign (proj2Perm N hdet) = Equiv.Perm.sign (Equiv.mulLeft rH) := by
      have h1 := Equiv.Perm.sign_permCongr eProj (proj2Perm N hdet)
      rw [hact] at h1
      exact h1.symm
    rw [hsign_eq]
    exact inert_sign_iff_isSquare hp2 hcard_K_units hdet hα_pow_succ hker_φ hcard_H
  have hrK_eq : (rH.1 : K) = α ^ p / α := by
    change α ^ (p - 1) = α ^ p / α
    rw [eq_div_iff hα_ne0, ← pow_succ, Nat.sub_add_cancel hp.one_le]
  have hrK_ne1 : (rH.1 : K) ≠ 1 := fun h1 ↦ hrH_ne1 (Subtype.ext (Units.ext h1))
  have hord_rK : orderOf (rH.1 : K) = orderOf rH := by
    rw [orderOf_units, Subgroup.orderOf_coe]
  refine ⟨hfix, orderOf rH, hord_gt1, hord_dvd, hct, hsign_iff, ?_⟩
  exact inert_roots_isPrimitiveRoot hp2 hdet hα_ne0 rH.1.ne_zero hrK_ne1 hα_sum hα_prod hrK_eq
    hord_pos hord_dvd hord_rK

end Papers.arxiv_2504_08709
