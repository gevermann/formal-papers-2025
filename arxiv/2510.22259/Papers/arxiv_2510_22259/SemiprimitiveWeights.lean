module

public import Papers.arxiv_2510_22259.CodingTools
public import PaperLib.InformationTheory.Coding.CyclicEvaluation

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Trace Representations, Frobenius Trace Polynomials, and Type 1 Arithmetic

This module establishes the irreducible trace representation of
`Coding.bchCode (ZMod 2) n β 3 1`, the relative trace / Artin–Schreier polynomial toolkit
`frobTracePoly` over characteristic `2` finite fields, and the basic order/divisibility properties
for the Type 1 semiprimitive length `n = (2^{2s} + 1)(2^s - 1)`.

Main declarations:
- `bchGenPoly_three_one_eq_minpoly`, `euclideanDual_bchCode_three_one`: trace representation of
  `(C_{(2, n, 3, 1)})^⊥`.
- `cyclicEvalMap_trace_injective_of_finrank`, `weightDistribution_cyclicEvalCode_eq_card_filter`,
  `card_finrank_eq_of_card_two_pow`, `card_ker_pow_units`, `charP_two_of_algebra`: finite-field
  evaluation helpers shared by the semiprimitive dual enumerator proofs.
- `frobTracePoly`, `frobTracePoly_def`, `eval_frobTracePoly`, `frobTracePoly_two_mul`,
  `frobTracePoly_four_mul`, `frobTracePoly_telescope_sq`, `exists_sq_add_self_eq`,
  `card_filter_frobTracePoly_eq_one_units`: Frobenius trace polynomials and Artin–Schreier fiber
  counts over characteristic `2` finite fields.
- `typeOne_n_pos`, `typeOne_n_dvd`, `typeOne_n_odd`, `orderOf_two_typeOne`: basic arithmetic for
  `n = (2^{2s} + 1)(2^s - 1)`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2510_22259

/-! ### 1. Trace representation of `C_{(2, n, 3, 1)}^⊥` -/

section TraceRepresentation

/-- For `2 ≤ n` and a primitive `n`-th root of unity `β : K`, `Coding.bchGenPoly (ZMod 2) n β 3 1`
equals `minpoly (ZMod 2) β`. -/
theorem bchGenPoly_three_one_eq_minpoly {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {β : K} (hβ : IsPrimitiveRoot β n) :
    Coding.bchGenPoly (ZMod 2) n β 3 1 = minpoly (ZMod 2) β := by
  have h1val : ((1 : ZMod n).val : ℕ) = 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  have hprod := bchGenPoly_eq_prod_of_coset_reps (F := ZMod 2) (K := K) hβ (δ := 3) (b := 1)
    (T := {(1 : ZMod n)})
    (fun j hj ↦ by
      refine ⟨1, Finset.mem_singleton_self _, ZMod.mem_cyclotomicCoset.mpr ?_⟩
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩)
    (fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ]
      exact ⟨0, by decide, by simpa using ZMod.self_mem_cyclotomicCoset n 2 (1 : ZMod n)⟩)
    (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
  rw [hprod, Finset.prod_singleton, h1val, pow_one]

/-- Euclidean dual of `Coding.bchCode (ZMod 2) n β 3 1` equals `cyclicEvalCode n β Tr`. -/
theorem euclideanDual_bchCode_three_one {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {β : K} (hβ : IsPrimitiveRoot β n) :
    Submodule.euclideanDual (Coding.bchCode (ZMod 2) n β 3 1) =
      cyclicEvalCode n β (Algebra.trace (ZMod 2) K) := by
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_finite
  have hint : IsIntegral (ZMod 2) β :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), by simp [hβ.pow_eq_one]⟩
  have hdual := euclideanDual_cyclicEvalCode_trace_of_irreducible (L := ZMod 2) (K := K) (n := n)
    (minpoly.monic hint) (minpoly.irreducible hint) (minpoly.aeval (ZMod 2) β)
  rw [← bchGenPoly_three_one_eq_minpoly hn hβ, ← Coding.bchCode_def] at hdual
  have hdd := congrArg Submodule.euclideanDual hdual
  rw [Submodule.euclideanDual_euclideanDual] at hdd
  exact hdd.symm

/-- Injectivity of `cyclicEvalMap n β Tr` when `orderOf (2 : ZMod n) = [K : 𝔽_2]`. -/
theorem cyclicEvalMap_trace_injective_of_finrank {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) {β : K} (hβ : IsPrimitiveRoot β n)
    (hord : orderOf (2 : ZMod n) = Module.finrank (ZMod 2) K) (hn_odd : Nat.Coprime 2 n) :
    Function.Injective (cyclicEvalMap n β (Algebra.trace (ZMod 2) K)) := by
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_finite
  have hint : IsIntegral (ZMod 2) β :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), by simp [hβ.pow_eq_one]⟩
  have h1val : (1 : ZMod n).val = 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  have hdeg : (minpoly (ZMod 2) β).natDegree = Module.finrank (ZMod 2) K := by
    have h := ZMod.natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot (ZMod 2) hβ (1 : ZMod n)
    rw [h1val, pow_one, ZMod.card 2, ZMod.card_cyclotomicCoset_one hn_odd] at h
    exact h.trans hord
  have hdim_range : Module.finrank (ZMod 2) (cyclicEvalCode n β (Algebra.trace (ZMod 2) K)) =
      Module.finrank (ZMod 2) K := by
    rw [finrank_cyclicEvalCode_trace_of_irreducible hβ.pow_eq_one (minpoly.monic hint)
      (minpoly.irreducible hint) (minpoly.aeval (ZMod 2) β), hdeg]
  have hrn := LinearMap.finrank_range_add_finrank_ker (cyclicEvalMap n β (Algebra.trace (ZMod 2) K))
  rw [← cyclicEvalCode_def, hdim_range] at hrn
  have hker0 : Module.finrank (ZMod 2)
      (LinearMap.ker (cyclicEvalMap n β (Algebra.trace (ZMod 2) K))) = 0 := by omega
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  exact hker0

/-- Weight distribution of an injective image code equals a filter count over the domain. -/
theorem weightDistribution_cyclicEvalCode_eq_card_filter {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ}
    (f : K →ₗ[ZMod 2] (Fin n → ZMod 2)) (hf : Function.Injective f) (w : ℕ) :
    (LinearMap.range f : Set (Fin n → ZMod 2)).weightDistribution w =
      (Finset.univ.filter fun a : K ↦ hammingNorm (f a) = w).card := by
  classical
  have hfin : (LinearMap.range f : Set (Fin n → ZMod 2)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfin]
  have himg : hfin.toFinset.filter (fun x ↦ hammingNorm x = w) =
      (Finset.univ.filter fun a : K ↦ hammingNorm (f a) = w).image f := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
      LinearMap.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, ha⟩
  rw [himg, Finset.card_image_of_injective _ hf]

/-- Rank of an algebra over `ZMod 2` of cardinality `2 ^ m`. -/
theorem card_finrank_eq_of_card_two_pow {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (hcard : Fintype.card K = 2 ^ m) :
    Module.finrank (ZMod 2) K = m := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [ZMod.card 2, hcard] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h.symm

/-- Number of solutions to `u ^ d = 1` in `Kˣ` when `d ∣ |K| - 1`. -/
theorem card_ker_pow_units {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (hd : d ∣ Fintype.card K - 1) :
    (Finset.univ.filter fun u : Kˣ ↦ u ^ d = 1).card = d := by
  have hc := IsCyclic.card_powMonoidHom_ker (G := Kˣ) d
  have hcard_u : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard_u, Nat.gcd_eq_right hd, Nat.card_eq_fintype_card] at hc
  have heq : (Finset.univ.filter fun u : Kˣ ↦ u ^ d = 1).card =
      Fintype.card (powMonoidHom (α := Kˣ) d).ker := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl Kˣ) fun u ↦ by
      simp [Finset.mem_filter, MonoidHom.mem_ker])
  exact heq.trans hc

/-- Characteristic `2` for a field admitting an algebra structure from `ZMod 2`. -/
theorem charP_two_of_algebra {K : Type*} [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

end TraceRepresentation

/-! ### 2. Frobenius trace polynomial and Artin–Schreier fibers over characteristic `2` -/

section FrobTracePoly

/-- The polynomial `∑ i ∈ range m, X ^ (2 ^ i)` representing `x ↦ ∑_{i < m} x^{2^i}`. -/
noncomputable def frobTracePoly (K : Type*) [Semiring K] (m : ℕ) : K[X] :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ (2 ^ i)

/-- Definitional unfolding lemma for `frobTracePoly`. -/
theorem frobTracePoly_def (K : Type*) [Semiring K] (m : ℕ) :
    frobTracePoly K m = ∑ i ∈ Finset.range m, Polynomial.X ^ (2 ^ i) := by
  rfl

/-- Evaluational unfolding of `frobTracePoly`. -/
theorem eval_frobTracePoly_eq_sum {K : Type*} [CommRing K] (m : ℕ) (x : K) :
    (frobTracePoly K m).eval x = ∑ i ∈ Finset.range m, x ^ (2 ^ i) := by
  rw [frobTracePoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `frobTracePoly` at `0` is `0`. -/
@[simp]
theorem eval_frobTracePoly_zero {K : Type*} [CommRing K] (m : ℕ) :
    (frobTracePoly K m).eval (0 : K) = 0 := by
  rw [eval_frobTracePoly_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ zero_pow (pow_ne_zero i (by decide))

/-- Relative trace equals `algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K x)`. -/
theorem eval_frobTracePoly_eq_algebraMap_trace {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : Module.finrank (ZMod 2) K = m) (x : K) :
    (frobTracePoly K m).eval x = algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K x) := by
  rw [eval_frobTracePoly_eq_sum, FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K x,
    Nat.card_zmod, hm]

/-- Artin–Schreier identity `T_m(x)^2 + T_m(x) = x^{2^m} - x` in characteristic `2`. -/
theorem eval_frobTracePoly {K : Type*} [CommRing K] [CharP K 2] (m : ℕ) (x : K) :
    (frobTracePoly K m).eval x ^ 2 + (frobTracePoly K m).eval x = x ^ (2 ^ m) - x := by
  rw [eval_frobTracePoly_eq_sum, sum_pow_char (p := 2)]
  have hsq : ∀ i : ℕ, (x ^ (2 ^ i)) ^ 2 = x ^ (2 ^ (i + 1)) := fun i ↦ by
    rw [← pow_mul, pow_succ]
  simp_rw [hsq]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih + x ^ (2 ^ m) * h2

private lemma frobTracePoly_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    frobTracePoly K m ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : K[X] ↦ p.coeff 1) h0
  simp only [frobTracePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single 0] at hc
  · simp at hc
  · intro i _ hi0
    have hpow : 2 ^ i ≠ 1 := by
      have : 2 ≤ 2 ^ i := Nat.le_self_pow hi0 2
      omega
    simp [hpow.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem

private lemma frobTracePoly_add_one_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    frobTracePoly K m + 1 ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : K[X] ↦ p.coeff 1) h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, frobTracePoly, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single 0] at hc
  · simp at hc
  · intro i _ hi0
    have hpow : 2 ^ i ≠ 1 := by
      have : 2 ≤ 2 ^ i := Nat.le_self_pow hi0 2
      omega
    simp [hpow.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem

private lemma natDegree_frobTracePoly_le (K : Type*) [Field K] {m : ℕ} :
    (frobTracePoly K m).natDegree ≤ 2 ^ (m - 1) := by
  refine Polynomial.natDegree_le_of_degree_le ?_
  refine (Polynomial.degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ ?_
  simp only [frobTracePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : 2 ^ i ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  have hk' : 2 ^ (m - 1) < k := WithBot.coe_lt_coe.mp hk
  have hlt : 2 ^ i < k := lt_of_le_of_lt hi_le hk'
  have hne : k ≠ 2 ^ i := hlt.ne'
  simp [hne]

private lemma natDegree_frobTracePoly_add_one_le (K : Type*) [Field K] {m : ℕ} :
    (frobTracePoly K m + 1).natDegree ≤ 2 ^ (m - 1) := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  simp only [Polynomial.natDegree_one, Nat.max_zero]
  exact natDegree_frobTracePoly_le K

/-- Exact unit count `#{w : Kˣ | w^(2^s - 1) = 1 ∧ T_s(w) = 1} = 2^(s - 1)`
when `2^s - 1 ∣ |K| - 1`. -/
theorem card_filter_frobTracePoly_eq_one_units {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] {s : ℕ} (hs : 1 ≤ s) (hdvd : 2 ^ s - 1 ∣ Fintype.card K - 1) :
    (Finset.univ.filter fun w : Kˣ ↦
      w ^ (2 ^ s - 1) = 1 ∧ (frobTracePoly K s).eval (w : K) = 1).card = 2 ^ (s - 1) := by
  let S : Finset K := Finset.univ.filter fun x : K ↦ x ^ (2 ^ s) = x
  have hS_split : S = insert 0 ((Finset.univ.filter fun w : Kˣ ↦ w ^ (2 ^ s - 1) = 1).image
      Units.val) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    by_cases hx0 : x = 0
    · subst hx0
      simp [zero_pow (pow_ne_zero s (by decide : 2 ≠ 0))]
    · constructor
      · intro hpow
        refine Or.inr ⟨Units.mk0 x hx0, Units.ext ?_, rfl⟩
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        apply mul_left_cancel₀ hx0
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), mul_one, hpow]
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact absurd rfl hx0
        · rw [← Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), pow_succ',
            ← Units.val_pow_eq_pow_val, hw, Units.val_one, mul_one]
  have h0not : (0 : K) ∉ (Finset.univ.filter fun w : Kˣ ↦ w ^ (2 ^ s - 1) = 1).image Units.val :=
    fun h ↦ by rcases Finset.mem_image.mp h with ⟨w, _, hw⟩; exact w.ne_zero hw
  have hS_card : S.card = 2 ^ s := by
    rw [hS_split, Finset.card_insert_of_notMem h0not,
      Finset.card_image_of_injective _ Units.val_injective, card_ker_pow_units hdvd,
      Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide))]
  let Z0 := S.filter fun x ↦ (frobTracePoly K s).eval x = 0
  let Z1 := S.filter fun x ↦ (frobTracePoly K s).eval x = 1
  have hZ0_le : Z0.card ≤ 2 ^ (s - 1) := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := frobTracePoly K s) fun x hx ↦ ?_).trans
      (natDegree_frobTracePoly_le K)
    exact (Polynomial.mem_roots (frobTracePoly_ne_zero K hs)).mpr
      ((Finset.mem_filter.mp hx).2)
  have hZ1_le : Z1.card ≤ 2 ^ (s - 1) := by
    refine (Polynomial.card_le_degree_of_subset_roots
        (p := frobTracePoly K s + 1) fun x hx ↦ ?_).trans
      (natDegree_frobTracePoly_add_one_le K)
    have hx1 : (frobTracePoly K s).eval x = 1 := (Finset.mem_filter.mp hx).2
    refine (Polynomial.mem_roots (frobTracePoly_add_one_ne_zero K hs)).mpr ?_
    simp [Polynomial.IsRoot, hx1, CharTwo.add_self_eq_zero]
  have hS_sub : S ⊆ Z0 ∪ Z1 := fun x hx ↦ by
    have hpow : x ^ (2 ^ s) = x := (Finset.mem_filter.mp hx).2
    have hev := eval_frobTracePoly s x
    rw [hpow, sub_self] at hev
    have hmul : (frobTracePoly K s).eval x * ((frobTracePoly K s).eval x + 1) = 0 := by
      linear_combination hev
    rcases mul_eq_zero.mp hmul with hev0 | hev1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hev0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, CharTwo.add_eq_zero.mp hev1⟩)
  have hZ1_eq : Z1.card = 2 ^ (s - 1) := by
    have hsum : S.card ≤ Z0.card + Z1.card :=
      (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
    have h2s : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_add, pow_one, mul_two]
    omega
  rw [← hZ1_eq]
  refine Finset.card_bij (fun w _ ↦ (w : K)) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Units.ext h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine Finset.mem_filter.mpr ⟨?_, hw.2⟩
    rw [hS_split]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩)
  · simp only [Z1, Finset.mem_filter] at hx
    rcases Finset.mem_insert.mp (hS_split ▸ hx.1) with rfl | hx_img
    · exfalso
      rw [eval_frobTracePoly_zero] at hx
      exact zero_ne_one hx.2
    · rcases Finset.mem_image.mp hx_img with ⟨w, hw, rfl⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2, hx.2⟩, rfl⟩

/-- Transitivity formula `T_{2m}(x) = T_m(x + x^{2^m})` in characteristic `2`. -/
theorem frobTracePoly_two_mul {K : Type*} [CommRing K] [CharP K 2] (m : ℕ) (x : K) :
    (frobTracePoly K (2 * m)).eval x = (frobTracePoly K m).eval (x + x ^ (2 ^ m)) := by
  rw [eval_frobTracePoly_eq_sum, eval_frobTracePoly_eq_sum]
  have h2 : 2 * m = m + m := by omega
  rw [h2, Finset.sum_range_add]
  simp_rw [add_pow_char_pow]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_add, add_comm m i]

/-- Transitivity formula `T_{4s}(x) = T_s(x + x^{2^s} + x^{2^{2s}} + x^{2^{3s}})` in char `2`. -/
theorem frobTracePoly_four_mul {K : Type*} [CommRing K] [CharP K 2] (s : ℕ) (x : K) :
    (frobTracePoly K (4 * s)).eval x =
      (frobTracePoly K s).eval
        (x + x ^ (2 ^ s) + x ^ (2 ^ (2 * s)) + x ^ (2 ^ (3 * s))) := by
  have h1 : 4 * s = 2 * (2 * s) := by omega
  rw [h1, frobTracePoly_two_mul, frobTracePoly_two_mul, add_pow_char_pow]
  congr 1
  rw [← pow_mul, ← pow_add, show 2 * s + s = 3 * s by omega]
  ring

/-- Telescoping Artin–Schreier identity `T_m(y^2 + y) = y^{2^m} + y` in characteristic `2`. -/
theorem frobTracePoly_telescope_sq {K : Type*} [CommRing K] [CharP K 2] (m : ℕ) (y : K) :
    (frobTracePoly K m).eval (y ^ 2 + y) = y ^ (2 ^ m) + y := by
  rw [eval_frobTracePoly_eq_sum]
  simp_rw [add_pow_char_pow]
  have hsq : ∀ i : ℕ, (y ^ 2) ^ (2 ^ i) = y ^ (2 ^ (i + 1)) := fun i ↦ by
    rw [← pow_mul, pow_succ']
  simp_rw [hsq]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  induction m with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [Finset.sum_add_distrib] at ih
    rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    linear_combination ih + y ^ (2 ^ m) * h2

private lemma algebraMap_zmod2_pow_two_pow {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (c : ZMod 2) (k : ℕ) :
    (algebraMap (ZMod 2) K c) ^ (2 ^ k) = algebraMap (ZMod 2) K c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : c ^ 2 = c := by simp
    rw [pow_succ, pow_mul, ih, ← map_pow, h2]

/-- Hilbert 90 / Artin–Schreier surjectivity on `𝔽_{2^{4s}}`: `T_{4s}(μ) = 0` implies
`∃ y, y^2 + y = μ`. -/
theorem exists_sq_add_self_eq {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s))
    {μ : K} (hμ : (frobTracePoly K (4 * s)).eval μ = 0) :
    ∃ y : K, y ^ 2 + y = μ := by
  classical
  have : CharP K 2 := charP_two_of_algebra
  have hrank : Module.finrank (ZMod 2) K = 4 * s := card_finrank_eq_of_card_two_pow hcard
  let artinMap : K →ₗ[ZMod 2] K :=
    { toFun := fun y ↦ y ^ 2 + y
      map_add' := fun a b ↦ by rw [add_pow_char (p := 2)]; ring
      map_smul' := fun c y ↦ by
        have h2 : c ^ 2 = c := by simp
        simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, ← map_pow, h2, mul_add] }
  let traceMap : K →ₗ[ZMod 2] K :=
    { toFun := fun x ↦ (frobTracePoly K (4 * s)).eval x
      map_add' := fun a b ↦ by
        simp_rw [eval_frobTracePoly_eq_sum, add_pow_char_pow, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [Algebra.smul_def, RingHom.id_apply, eval_frobTracePoly_eq_sum, mul_pow,
          algebraMap_zmod2_pow_two_pow, ← Finset.mul_sum] }
  have hker_artin : LinearMap.ker artinMap = Submodule.span (ZMod 2) ({(1 : K)} : Set K) := by
    refine le_antisymm ?_ ?_
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      have hy' : y ^ 2 + y = 0 := hy
      have hmul : y * (y + 1) = 0 := by linear_combination hy'
      rcases mul_eq_zero.mp hmul with rfl | hy1
      · exact Submodule.zero_mem _
      · have hchar2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hy_eq : y = 1 := by linear_combination hy1 - hchar2
        rw [hy_eq]
        exact Submodule.subset_span (Set.mem_singleton 1)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      simp [artinMap, CharTwo.add_self_eq_zero]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker artinMap) = 1 := by
    rw [hker_artin, finrank_span_singleton (one_ne_zero)]
  have hrn := LinearMap.finrank_range_add_finrank_ker artinMap
  rw [hrank, hker_dim] at hrn
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range artinMap) = 4 * s - 1 := by omega
  have hle : LinearMap.range artinMap ≤ LinearMap.ker traceMap := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change (frobTracePoly K (4 * s)).eval (y ^ 2 + y) = 0
    rw [frobTracePoly_telescope_sq]
    have hpow : y ^ (2 ^ (4 * s)) = y := by
      simpa [hcard] using FiniteField.pow_card y
    rw [hpow, CharTwo.add_self_eq_zero]
  have hker_card : (Finset.univ.filter fun x : K ↦ x ∈ LinearMap.ker traceMap).card ≤
      2 ^ (4 * s - 1) := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := frobTracePoly K (4 * s))
      fun x hx ↦ ?_).trans (natDegree_frobTracePoly_le K)
    exact (Polynomial.mem_roots (frobTracePoly_ne_zero K (by omega))).mpr
      ((Finset.mem_filter.mp hx).2)
  have hker_natCard : Nat.card (LinearMap.ker traceMap) ≤ 2 ^ (4 * s - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hker_card
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hker_natCard
  have hker_dim_le : Module.finrank (ZMod 2) (LinearMap.ker traceMap) ≤ 4 * s - 1 := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ (4 * s) ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker traceMap) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : 2 ^ (4 * s - 1) < 2 ^ (4 * s) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have heq_sub : LinearMap.range artinMap = LinearMap.ker traceMap :=
    Submodule.eq_of_le_of_finrank_le hle (hrange_dim.symm ▸ hker_dim_le)
  have hμ_mem : μ ∈ LinearMap.range artinMap := heq_sub ▸ (LinearMap.mem_ker.mpr hμ)
  exact LinearMap.mem_range.mp hμ_mem

end FrobTracePoly

/-! ### 3. Type 1 length arithmetic (`n = (2^{2s} + 1)(2^s - 1)`) -/

section TypeOneArithmetic

/-- `2 ^ a - 1 ∣ 2 ^ (a * k) - 1`. -/
theorem two_pow_sub_one_dvd_pow_mul {a k : ℕ} : 2 ^ a - 1 ∣ 2 ^ (a * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ 2 ^ (a * k) := Nat.one_le_pow _ 2 (by decide)
    have ha1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
    have hmul1 : 1 ≤ 2 ^ (a * k) * 2 ^ a := Nat.mul_pos hk1 ha1
    rw [Nat.mul_succ, pow_add]
    have hsplit : 2 ^ (a * k) * 2 ^ a - 1 =
        (2 ^ (a * k) - 1) * 2 ^ a + (2 ^ a - 1) := by
      zify [hk1, ha1, hmul1]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

/-- Divisibility `n = (2^{2s} + 1)(2^s - 1) ∣ 2^{4s} - 1`. -/
theorem typeOne_n_dvd {s : ℕ} :
    (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∣ 2 ^ (4 * s) - 1 := by
  have h1 : 2 ^ (4 * s) - 1 = (2 ^ (2 * s) - 1) * (2 ^ (2 * s) + 1) := by
    have hle1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow _ 2 (by decide)
    zify [hle1, Nat.one_le_pow (4 * s) 2 (by decide)]
    rw [show 4 * s = 2 * s * 2 by ring, pow_mul]
    ring
  rw [h1, mul_comm (2 ^ (2 * s) - 1) (2 ^ (2 * s) + 1)]
  refine mul_dvd_mul_left _ ?_
  rw [show 2 * s = s * 2 by ring]
  exact two_pow_sub_one_dvd_pow_mul (a := s) (k := 2)

/-- Oddness (`Coprime 2 n`) for `n = (2^{2s} + 1)(2^s - 1)` when `1 ≤ s`. -/
theorem typeOne_n_odd {s : ℕ} (hs : 1 ≤ s) :
    Nat.Coprime 2 ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) := by
  rw [Nat.coprime_two_left, Nat.odd_mul]
  constructor
  · obtain ⟨x, hx⟩ := dvd_pow_self 2 (show 2 * s ≠ 0 by omega)
    exact ⟨x, by omega⟩
  · obtain ⟨y, hy⟩ := dvd_pow_self 2 (show s ≠ 0 by omega)
    have hy1 : 1 ≤ y := by
      have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      omega
    exact ⟨y - 1, by omega⟩

/-- Positivity `0 < (2^{2s} + 1)(2^s - 1)` for `s ≥ 1`. -/
theorem typeOne_n_pos {s : ℕ} (hs : 1 ≤ s) :
    0 < (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  have h2s : 2 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  exact Nat.mul_pos (by positivity) (by omega)

/-- Multiplicative order of `2` modulo `(2^{2s} + 1)(2^s - 1)` is `4s` for `s ≥ 1`. -/
theorem orderOf_two_typeOne {s : ℕ} (hs : 1 ≤ s) :
    orderOf (2 : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) = 4 * s := by
  set n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
  have hn_pos : 0 < n := typeOne_n_pos hs
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (2 : ZMod n) ^ (4 * s) = 1 := by
    rw [← sub_eq_zero,
      show (2 : ZMod n) ^ (4 * s) - 1 = ((2 ^ (4 * s) - 1 : ℕ) : ZMod n) by
        rw [Nat.cast_sub (Nat.one_le_pow (4 * s) 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      ZMod.natCast_eq_zero_iff]
    exact typeOne_n_dvd
  have hdvd : orderOf (2 : ZMod n) ∣ 4 * s := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < 4 * s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  have hle : orderOf (2 : ZMod n) ≤ 2 * s := by
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · omega
      · omega
      · exact hk2
    have hmul := Nat.mul_le_mul_left (orderOf (2 : ZMod n)) hk2
    omega
  have hord_pos : 0 < orderOf (2 : ZMod n) := by
    rw [show (2 : ZMod n) = ((ZMod.unitOfCoprime 2 (typeOne_n_odd hs) : (ZMod n)ˣ) : ZMod n)
      from rfl, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hndvd : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff,
      show ((2 ^ orderOf (2 : ZMod n) - 1 : ℕ) : ZMod n) =
          (2 : ZMod n) ^ orderOf (2 : ZMod n) - 1 by
        rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      pow_orderOf_eq_one, sub_self]
  have hle_n : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hord_pos.ne' (by decide))) hndvd
  have hpow_le : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ (2 * s) :=
    Nat.pow_le_pow_right (by decide) hle
  have hn_gt : 2 ^ (2 * s) < n := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · decide
    · have : 2 ≤ 2 ^ s - 1 := by
        have : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs2)
        omega
      calc 2 ^ (2 * s) < 2 ^ (2 * s) + 1 := Nat.lt_succ_self _
      _ ≤ (2 ^ (2 * s) + 1) * 1 := (Nat.mul_one _).symm.le
      _ ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

end TypeOneArithmetic

end Papers.arxiv_2510_22259
