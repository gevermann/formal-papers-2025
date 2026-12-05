module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14878.Preliminaries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Binomial Root Splitting and Nodal-Weight Identities

Algebraic identities for binomials `X ^ n - C (lam : F)` over finite fields `F` with
`n ∣ Fintype.card F - 1` (`arXiv:2509.14878`, Lemma 2.4 and nodal-weight
identities):

1. **Divisor properties and binomial splitting**:
   `one_le_of_dvd_card_sub_one`, `natCast_ne_zero_of_dvd_card_sub_one`,
   `exists_splitting_X_pow_sub_C`, `roots_map_X_pow_sub_C_mem_units_and_nodup`, and
   `mem_units_and_injective_of_map_X_pow_sub_C_eq_prod`.
2. **Factorization consequences, nodal weights, and parity-check scaling**:
   `pow_eq_of_X_pow_sub_C_eq_prod`, `ne_zero_of_X_pow_sub_C_eq_prod`,
   `injective_of_X_pow_sub_C_eq_prod`, `prod_sub_erase_of_X_pow_sub_C_eq_prod`,
   `nodalWeight_of_X_pow_sub_C_eq_prod`, `neg_one_pow_mul_prod_of_X_pow_sub_C_eq_prod`, and
   `starLPTGRSPhi_of_X_pow_sub_C_eq_prod`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

section BinomialRoots

variable {F : Type*} [Field F]

/-- Over a finite field `F`, any divisor `n` of `Fintype.card F - 1` satisfies `1 ≤ n`. -/
theorem one_le_of_dvd_card_sub_one [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1) :
    1 ≤ n := by
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hne hn
  omega

/-- Over a finite field `F`, any divisor `n` of `Fintype.card F - 1` casts to a nonzero element
`(n : F) ≠ 0` (i.e. `n` is coprime to the field characteristic). -/
theorem natCast_ne_zero_of_dvd_card_sub_one [Fintype F] {n : ℕ}
    (hn : n ∣ Fintype.card F - 1) :
    (n : F) ≠ 0 := by
  intro hn0
  obtain ⟨d, hd⟩ := hn
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : F) = ((n * d : ℕ) : F) := congr_arg Nat.cast hd
  rw [Nat.cast_sub hpos, Nat.cast_mul, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub,
    hn0, zero_mul] at hcast
  exact one_ne_zero (neg_eq_zero.mp hcast)

/-- Over a finite field `F`, if `n ∣ Fintype.card F - 1` and
`orderOf lam ∣ (Fintype.card F - 1) / n` for `lam : Fˣ`, then `X ^ n - C (lam : F)` splits
completely over `F` into `n` distinct nonzero linear factors. -/
theorem exists_splitting_X_pow_sub_C [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) :
    ∃ α : Fin n → F,
      (∀ i, α i ≠ 0) ∧ Function.Injective α ∧
        X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)) := by
  have hn_pos : 1 ≤ n := one_le_of_dvd_card_sub_one hn
  set m : ℕ := (Fintype.card F - 1) / n
  have hm_mul : n * m = Fintype.card F - 1 := Nat.mul_div_cancel' hn
  have hcard_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mul_zero] at hm_mul
      omega
    · exact hm_pos
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hg_zpow : ∀ x : Fˣ, x ∈ Subgroup.zpowers g := by
    intro x
    obtain ⟨k, hk⟩ := hg_gen x
    exact ⟨k, by simpa using hk⟩
  have hg_ord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg_zpow, Nat.card_units, Nat.card_eq_fintype_card]
  obtain ⟨a, ha⟩ := hg_gen lam
  dsimp only at ha
  have hpow_one : g ^ (a * m) = 1 := by
    rw [pow_mul, ha]
    exact orderOf_dvd_iff_pow_eq_one.mp hlam
  have hdvd_am : n * m ∣ a * m := by
    rw [hm_mul, ← hg_ord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow_one
  obtain ⟨b, rfl⟩ : n ∣ a := (Nat.mul_dvd_mul_iff_right hm_pos).mp hdvd_am
  let β₀ : Fˣ := g ^ b
  let ζ : Fˣ := g ^ m
  have hζ_ord : orderOf ζ = n := by
    have hg_ne : orderOf g ≠ 0 := by rw [hg_ord]; omega
    have hn_dvd_g : n ∣ orderOf g := by rwa [hg_ord]
    have hm_eq : m = orderOf g / n := by rw [hg_ord]
    dsimp [ζ]
    rw [hm_eq]
    exact orderOf_pow_orderOf_div hg_ne hn_dvd_g
  let u : Fin n → Fˣ := fun i ↦ β₀ * ζ ^ (i : ℕ)
  let α : Fin n → F := fun i ↦ (u i : F)
  have hα0 : ∀ i, α i ≠ 0 := fun i ↦ (u i).ne_zero
  have hα_inj : Function.Injective α := by
    intro i j hij
    have hu_eq : β₀ * ζ ^ (i : ℕ) = β₀ * ζ ^ (j : ℕ) := Units.ext hij
    have hζ_eq : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel hu_eq
    have hi_lt : (i : ℕ) ∈ Set.Iio (orderOf ζ) := by rw [hζ_ord]; exact i.2
    have hj_lt : (j : ℕ) ∈ Set.Iio (orderOf ζ) := by rw [hζ_ord]; exact j.2
    exact Fin.ext (pow_injOn_Iio_orderOf hi_lt hj_lt hζ_eq)
  refine ⟨α, hα0, hα_inj, ?_⟩
  have hmonic_l : (X ^ n - C (lam : F)).Monic := monic_X_pow_sub_C (lam : F) (by omega)
  have hmonic_r : (∏ i : Fin n, (X - C (α i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)
  have hdeg_l : (X ^ n - C (lam : F)).degree = (n : WithBot ℕ) :=
    degree_X_pow_sub_C (by omega) (lam : F)
  have hdeg_r : (∏ i : Fin n, (X - C (α i))).degree = (n : WithBot ℕ) := by
    rw [degree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
    simp [degree_X_sub_C]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hα_inj.injOn
    (by rw [hdeg_l, Finset.card_fin]) (hdeg_l.trans hdeg_r.symm)
    (hmonic_l.leadingCoeff.trans hmonic_r.leadingCoeff.symm) ?_
  intro i _
  have hζ_pow : ζ ^ n = 1 := by
    rw [← hζ_ord, pow_orderOf_eq_one]
  have hβ_pow : β₀ ^ n = lam := by
    dsimp [β₀]
    rw [← pow_mul, mul_comm, ha]
  have hl_eval : (X ^ n - C (lam : F)).eval (α i) = 0 := by
    simp only [eval_sub, eval_pow, eval_X, eval_C, α, u]
    rw [← Units.val_pow_eq_pow_val, mul_pow, hβ_pow, ← pow_mul, mul_comm (i : ℕ) n, pow_mul,
      hζ_pow, one_pow, mul_one, sub_self]
  have hr_eval : (∏ j : Fin n, (X - C (α j))).eval (α i) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hl_eval, hr_eval]

/-- In any extension field `E` of a finite field `F`, when `n ∣ Fintype.card F - 1` and
`orderOf lam ∣ (Fintype.card F - 1) / n`, the mapped polynomial `X ^ n - C (lam : F)` over `E` has
`n` pairwise distinct roots and every root lies in the image of `Fˣ`. -/
theorem roots_map_X_pow_sub_C_mem_units_and_nodup [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) :
    ((Polynomial.map (algebraMap F E) (X ^ n - C (lam : F))).roots.card = n ∧
        (Polynomial.map (algebraMap F E) (X ^ n - C (lam : F))).roots.Nodup) ∧
      ∀ β ∈ (Polynomial.map (algebraMap F E) (X ^ n - C (lam : F))).roots,
        ∃ u : Fˣ, algebraMap F E (u : F) = β := by
  obtain ⟨α, hα0, hα_inj, hpoly⟩ := exists_splitting_X_pow_sub_C hn hlam
  have hmap :
      Polynomial.map (algebraMap F E) (X ^ n - C (lam : F)) =
        ((Finset.univ.val.map fun i : Fin n ↦ algebraMap F E (α i)).map
          fun a : E ↦ X - C a).prod := by
    rw [hpoly, Polynomial.map_prod, Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp
  have hroots :
      (Polynomial.map (algebraMap F E) (X ^ n - C (lam : F))).roots =
        Finset.univ.val.map fun i : Fin n ↦ algebraMap F E (α i) := by
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp
  · exact (Finset.nodup Finset.univ).map ((algebraMap F E).injective.comp hα_inj)
  · intro β hβ
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hβ
    exact ⟨Units.mk0 (α i) (hα0 i), by simp⟩

/-- In any extension field `E` of a finite field `F`, if `n ∣ Fintype.card F - 1`,
`orderOf lam ∣ (Fintype.card F - 1) / n`, and
`Polynomial.map (algebraMap F E) (X ^ n - C (lam : F)) = ∏ i : Fin n, (X - C (β i))`, then every
`β i` lies in the image of `Fˣ` and `β` is injective. -/
theorem mem_units_and_injective_of_map_X_pow_sub_C_eq_prod [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {n : ℕ} (hn : n ∣ Fintype.card F - 1) {lam : Fˣ}
    (hlam : orderOf lam ∣ (Fintype.card F - 1) / n) {β : Fin n → E}
    (hpoly :
      Polynomial.map (algebraMap F E) (X ^ n - C (lam : F)) = ∏ i : Fin n, (X - C (β i))) :
    (∀ i : Fin n, ∃ u : Fˣ, algebraMap F E (u : F) = β i) ∧ Function.Injective β := by
  classical
  obtain ⟨⟨_, hnodup⟩, hmem⟩ := roots_map_X_pow_sub_C_mem_units_and_nodup (E := E) hn hlam
  have hprod :
      Polynomial.map (algebraMap F E) (X ^ n - C (lam : F)) =
        ((Finset.univ.val.map β).map fun a : E ↦ X - C a).prod := by
    rw [hpoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots :
      (Polynomial.map (algebraMap F E) (X ^ n - C (lam : F))).roots =
        Finset.univ.val.map β := by
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots] at hnodup hmem
  have hcard : (Finset.univ.image β).card = (Finset.univ : Finset (Fin n)).card := by
    change (Finset.univ.val.map β).dedup.card = Finset.univ.card
    rw [hnodup.dedup, Multiset.card_map, Finset.card_val]
  exact ⟨fun i ↦ hmem (β i) (Multiset.mem_map_of_mem β (Finset.mem_univ i)),
    fun i j hij ↦ (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

/-- Every factor root `α i` in a factorization `X ^ n - C (lam : F) = ∏ i, (X - C (α i))` satisfies
`α i ^ n = (lam : F)`. -/
theorem pow_eq_of_X_pow_sub_C_eq_prod {n : ℕ} {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) (i : Fin n) :
    α i ^ n = (lam : F) := by
  have heval := congr_arg (Polynomial.eval (α i)) hpoly
  rw [eval_sub, eval_pow, eval_X, eval_C, eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at heval
  exact sub_eq_zero.mp heval

/-- Every factor root `α i` in `X ^ n - C (lam : F) = ∏ i, (X - C (α i))` with
`n ∣ Fintype.card F - 1` is nonzero. -/
theorem ne_zero_of_X_pow_sub_C_eq_prod [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) (i : Fin n) :
    α i ≠ 0 := by
  intro h0
  have hn0 : n ≠ 0 := Nat.ne_of_gt (one_le_of_dvd_card_sub_one hn)
  have hpow := pow_eq_of_X_pow_sub_C_eq_prod hpoly i
  rw [h0, zero_pow hn0] at hpow
  exact lam.ne_zero hpow.symm

/-- When `n ∣ Fintype.card F - 1` and `X ^ n - C (lam : F) = ∏ i, (X - C (α i))`, the root tuple
`α : Fin n → F` is injective. -/
theorem injective_of_X_pow_sub_C_eq_prod [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) :
    Function.Injective α := by
  intro i j hij
  by_contra hne
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
  let Q : F[X] := ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (α k))
  have hfac :
      ∏ k : Fin n, (X - C (α k)) = (X - C (α i)) * ((X - C (α j)) * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hderiv := congr_arg Polynomial.derivative (hpoly.trans hfac)
  have heval := congr_arg (Polynomial.eval (α i)) hderiv
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
    derivative_X, one_mul, eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_C,
    sub_self, zero_mul, add_zero, ← hij] at heval
  have hne_zero : (n : F) * α i ^ (n - 1) ≠ 0 :=
    mul_ne_zero (natCast_ne_zero_of_dvd_card_sub_one hn)
      (pow_ne_zero _ (ne_zero_of_X_pow_sub_C_eq_prod hn hpoly i))
  exact hne_zero heval

/-- Derivative-at-root product formula: for `n ∣ Fintype.card F - 1` and
`X ^ n - C (lam : F) = ∏ j, (X - C (α j))`, `∏ j ≠ i, (α i - α j) = (n : F) * α i ^ (n - 1)`. -/
theorem prod_sub_erase_of_X_pow_sub_C_eq_prod [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (α i - α j) = (n : F) * α i ^ (n - 1) := by
  classical
  have hα : Function.Injective α := injective_of_X_pow_sub_C_eq_prod hn hpoly
  have hmem : α i ∈ Finset.univ.val.map α := Multiset.mem_map_of_mem α (Finset.mem_univ i)
  have hmult :
      X ^ n - C (lam : F) = ((Finset.univ.val.map α).map fun a ↦ X - C a).prod := by
    rw [hpoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hderiv :=
    (congr_arg (fun p : F[X] ↦ (derivative p).eval (α i)) hmult).trans
      (eval_multiset_prod_X_sub_C_derivative hmem)
  have herase : (Finset.univ.val.map α).erase (α i) = (Finset.univ.erase i).val.map α := by
    have himg : (Finset.univ.image α).erase (α i) = (Finset.univ.erase i).image α :=
      (Finset.image_erase hα Finset.univ i).symm
    have hval1 : (Finset.univ.image α).val = Finset.univ.val.map α :=
      Finset.image_val_of_injOn hα.injOn
    have hval2 : ((Finset.univ.erase i).image α).val = (Finset.univ.erase i).val.map α :=
      Finset.image_val_of_injOn (hα.injOn.mono (Finset.erase_subset i Finset.univ))
    simpa only [Finset.erase_val, hval1, hval2] using congr_arg Finset.val himg
  rw [herase, Multiset.map_map, ← Finset.prod_eq_multiset_prod] at hderiv
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X, Function.comp_apply] at hderiv
  exact hderiv.symm

/-- Closed-form nodal weight $u_i = \frac{\alpha_i}{n\lambda}$ for roots of
`X ^ n - C (lam : F) = ∏ j, (X - C (α j))` when `n ∣ Fintype.card F - 1`. -/
theorem nodalWeight_of_X_pow_sub_C_eq_prod [Fintype F] {n : ℕ} (hn : n ∣ Fintype.card F - 1)
    {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) = α i / ((n : F) * (lam : F)) := by
  rw [Finset.prod_inv_distrib, prod_sub_erase_of_X_pow_sub_C_eq_prod hn hpoly i]
  have hn1 : 1 ≤ n := one_le_of_dvd_card_sub_one hn
  have hnF : (n : F) ≠ 0 := natCast_ne_zero_of_dvd_card_sub_one hn
  have hpow : α i ^ (n - 1) * α i = (lam : F) := by
    rw [← pow_succ, Nat.sub_add_cancel hn1, pow_eq_of_X_pow_sub_C_eq_prod hpoly i]
  have hdenom : (n : F) * (lam : F) ≠ 0 := mul_ne_zero hnF lam.ne_zero
  apply inv_eq_of_mul_eq_one_right
  calc
    (n : F) * α i ^ (n - 1) * (α i / ((n : F) * (lam : F)))
        = ((n : F) * (α i ^ (n - 1) * α i)) / ((n : F) * (lam : F)) := by ring
    _ = ((n : F) * (lam : F)) / ((n : F) * (lam : F)) := by rw [hpow]
    _ = 1 := div_self hdenom

/-- Signed Vieta constant-term identity `(-1) ^ (n - 1) * ∏ i, α i = (lam : F)` for
`X ^ n - C (lam : F) = ∏ i, (X - C (α i))` when `n ∣ Fintype.card F - 1`. -/
theorem neg_one_pow_mul_prod_of_X_pow_sub_C_eq_prod [Fintype F] {n : ℕ}
    (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i))) :
    (-1 : F) ^ (n - 1) * (∏ i : Fin n, α i) = (lam : F) := by
  have hn1 : 1 ≤ n := one_le_of_dvd_card_sub_one hn
  have hn0 : n ≠ 0 := by omega
  have heval := congr_arg (Polynomial.eval (0 : F)) hpoly
  rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hn0, zero_sub, eval_prod] at heval
  have hrhs :
      ∏ i : Fin n, (X - C (α i)).eval 0 = (-1 : F) ^ n * ∏ i : Fin n, α i := by
    have hcongr :
        ∏ i : Fin n, (X - C (α i)).eval 0 = ∏ i : Fin n, ((-1 : F) * α i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hrhs] at heval
  have hsign : (-1 : F) ^ n = -((-1 : F) ^ (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1]
    rw [pow_succ]
    ring
  rw [hsign, neg_mul] at heval
  exact (neg_inj.mp heval).symm

/-- When `X ^ n - C (lam : F) = ∏ i, (X - C (α i))` with `n ∣ Fintype.card F - 1`,
`starLPTGRSPhi α η r` simplifies to `(lam : F) * starLPTGRSOmega α η r`. -/
theorem starLPTGRSPhi_of_X_pow_sub_C_eq_prod [Fintype F] {n ℓ : ℕ}
    (hn : n ∣ Fintype.card F - 1) {lam : Fˣ} {α : Fin n → F}
    (hpoly : X ^ n - C (lam : F) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → F) (r : ℕ) :
    starLPTGRSPhi α η r = (lam : F) * starLPTGRSOmega α η r := by
  rw [starLPTGRSPhi_apply, neg_one_pow_mul_prod_of_X_pow_sub_C_eq_prod hn hpoly]

end BinomialRoots

end Papers.arxiv_2509_14878
