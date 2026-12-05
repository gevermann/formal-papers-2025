module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2507_18612.Defs
import CslibFrontier.Foundations.Data.Finset.Density
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Independent Hash Families and Bitvector Slicing for `pact`

This module formalizes bitvector slicing (`main.tex:503-508`), the three pairwise independent
vector hash families used by `pact` (`main.tex:477-490`) — multiply-mod-prime
(`ℋ_prime`), multiply-shift (`ℋ_shift`, Dietzfelbinger 1996), and bitwise XOR (`ℋ_xor`) —
and Cartesian products of pairwise independent hash families (`main.tex:499-500`), reusing
`Cslib.Probability.IsPairwiseIndependentHash`, `Cslib.Probability.affineHash`, and
`Cslib.BitString.LinearHash.affineHash`.

## Main definitions

* `Papers.arxiv_2507_18612.sliceBitVec`, `Papers.arxiv_2507_18612.sliceProjAssign`:
  slicing bitvectors of width `w` into `⌈w / ℓ⌉` slices of width `ℓ`.
* `Papers.arxiv_2507_18612.mulModPrimeHash`: multiply-mod-prime hash family `ℋ_prime`.
* `Papers.arxiv_2507_18612.mulShiftHash`: multiply-shift hash family `ℋ_shift`.
* `Papers.arxiv_2507_18612.xorHash`: bitwise XOR hash family `ℋ_xor`.
* `Papers.arxiv_2507_18612.SingleSeed`, `Papers.arxiv_2507_18612.SingleRange`,
  `Papers.arxiv_2507_18612.singleHashEval`, `Papers.arxiv_2507_18612.SingleConstraint`:
  unified interface for a single hash constraint `h(x) = α` on `ProjAssign w`.

## Main results

* `Papers.arxiv_2507_18612.sliceBitVec_injective`,
  `Papers.arxiv_2507_18612.sliceProjAssign_injective`: bitvector slicing is injective.
* `Papers.arxiv_2507_18612.isPairwiseIndependentHash_mulModPrime`: `ℋ_prime` is pairwise
  independent.
* `Papers.arxiv_2507_18612.isPairwiseIndependentHash_xorHash`: `ℋ_xor` is pairwise
  independent.
* `Papers.arxiv_2507_18612.isPairwiseIndependentHash_mulShiftHash`: `ℋ_shift` is pairwise
  independent whenever `ℓ ≤ wbar` and `w + ℓ ≤ wbar + 1`.
* `Papers.arxiv_2507_18612.isPairwiseIndependentHash_prod`,
  `Papers.arxiv_2507_18612.isPairwiseIndependentHash_pi`: Cartesian products of pairwise
  independent hash families are pairwise independent.
* `Papers.arxiv_2507_18612.isPairwiseIndependentHash_singleHashEval`: every sliced hash
  family of `pact` is pairwise independent on `ProjAssign w`.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset Cslib.Probability
open scoped BigOperators

/-! ### Combinators for `IsPairwiseIndependentHash` -/

section Combinators

variable {ι ι₁ ι₂ X Y Y₁ Y₂ Z : Type*}

/-- Post-composing a pairwise independent hash family with a bijection on the codomain preserves
pairwise independence. -/
public theorem isPairwiseIndependentHash_map_equiv [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {h : ι → X → Y} (hh : IsPairwiseIndependentHash h) (e : Y ≃ Z) :
    IsPairwiseIndependentHash fun i x => e (h i x) where
  dens_filter_apply_eq x z := by
    have hfilt : (univ.filter fun i : ι => e (h i x) = z) =
        (univ.filter fun i : ι => h i x = e.symm z) := by
      ext i
      simp [← e.eq_symm_apply]
    change (univ.filter fun i : ι => e (h i x) = z).dens = _
    rw [hfilt, ← Fintype.card_congr e]
    exact hh.dens_filter_apply_eq x (e.symm z)
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx z₁ z₂ := by
    have hfilt : (univ.filter fun i : ι => e (h i x₁) = z₁ ∧ e (h i x₂) = z₂) =
        (univ.filter fun i : ι => h i x₁ = e.symm z₁ ∧ h i x₂ = e.symm z₂) := by
      ext i
      simp [← e.eq_symm_apply]
    change (univ.filter fun i : ι => e (h i x₁) = z₁ ∧ e (h i x₂) = z₂).dens = _
    rw [hfilt, ← Fintype.card_congr e]
    exact hh.dens_filter_apply_eq_and_apply_eq hx (e.symm z₁) (e.symm z₂)

/-- Cartesian product of two independent pairwise independent hash families is pairwise
independent (`main.tex:499-500`). -/
public theorem isPairwiseIndependentHash_prod [Fintype ι₁] [Fintype ι₂] [Fintype Y₁]
    [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] {h₁ : ι₁ → X → Y₁} {h₂ : ι₂ → X → Y₂}
    (hh₁ : IsPairwiseIndependentHash h₁) (hh₂ : IsPairwiseIndependentHash h₂) :
    IsPairwiseIndependentHash fun (p : ι₁ × ι₂) x => (h₁ p.1 x, h₂ p.2 x) where
  dens_filter_apply_eq x y := by
    have hfilt : (univ.filter fun p : ι₁ × ι₂ => (h₁ p.1 x, h₂ p.2 x) = y) =
        (univ.filter fun i₁ : ι₁ => h₁ i₁ x = y.1) ×ˢ
          (univ.filter fun i₂ : ι₂ => h₂ i₂ x = y.2) := by
      ext ⟨i₁, i₂⟩
      simp [Prod.ext_iff]
    change (univ.filter fun p : ι₁ × ι₂ => (h₁ p.1 x, h₂ p.2 x) = y).dens = _
    rw [hfilt, dens_eq_card_div_card, card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, ← dens_eq_card_div_card, ← dens_eq_card_div_card]
    rw [show (univ.filter fun i₁ : ι₁ => h₁ i₁ x = y.1).dens = (Fintype.card Y₁ : ℚ≥0)⁻¹ from
        hh₁.dens_filter_apply_eq x y.1,
      show (univ.filter fun i₂ : ι₂ => h₂ i₂ x = y.2).dens = (Fintype.card Y₂ : ℚ≥0)⁻¹ from
        hh₂.dens_filter_apply_eq x y.2,
      Fintype.card_prod, Nat.cast_mul, mul_inv]
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hfilt : (univ.filter fun p : ι₁ × ι₂ =>
        (h₁ p.1 x₁, h₂ p.2 x₁) = y₁ ∧ (h₁ p.1 x₂, h₂ p.2 x₂) = y₂) =
        (univ.filter fun i₁ : ι₁ => h₁ i₁ x₁ = y₁.1 ∧ h₁ i₁ x₂ = y₂.1) ×ˢ
          (univ.filter fun i₂ : ι₂ => h₂ i₂ x₁ = y₁.2 ∧ h₂ i₂ x₂ = y₂.2) := by
      ext ⟨i₁, i₂⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
      tauto
    change (univ.filter fun p : ι₁ × ι₂ =>
      (h₁ p.1 x₁, h₂ p.2 x₁) = y₁ ∧ (h₁ p.1 x₂, h₂ p.2 x₂) = y₂).dens = _
    rw [hfilt, dens_eq_card_div_card, card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, ← dens_eq_card_div_card, ← dens_eq_card_div_card]
    rw [show (univ.filter fun i₁ : ι₁ => h₁ i₁ x₁ = y₁.1 ∧ h₁ i₁ x₂ = y₂.1).dens =
        ((Fintype.card Y₁ : ℚ≥0) ^ 2)⁻¹ from hh₁.dens_filter_apply_eq_and_apply_eq hx y₁.1 y₂.1,
      show (univ.filter fun i₂ : ι₂ => h₂ i₂ x₁ = y₁.2 ∧ h₂ i₂ x₂ = y₂.2).dens =
        ((Fintype.card Y₂ : ℚ≥0) ^ 2)⁻¹ from hh₂.dens_filter_apply_eq_and_apply_eq hx y₁.2 y₂.2,
      Fintype.card_prod, Nat.cast_mul, mul_pow, mul_inv]

/-- Finite Cartesian product `∏ k, h k` of independent pairwise independent hash families is
pairwise independent (`main.tex:499-500`). -/
public theorem isPairwiseIndependentHash_pi {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] {Y : κ → Type*} [∀ k, Fintype (Y k)]
    [∀ k, DecidableEq (Y k)] (h : ∀ k, ι k → X → Y k)
    (hh : ∀ k, IsPairwiseIndependentHash (h k)) :
    IsPairwiseIndependentHash fun (s : ∀ k, ι k) (x : X) (k : κ) => h k (s k) x where
  dens_filter_apply_eq x y := by
    have hfilt : (univ.filter fun s : ∀ k, ι k => (fun k => h k (s k) x) = y) =
        Fintype.piFinset fun k => univ.filter fun i : ι k => h k i x = y k := by
      ext s
      simp [funext_iff]
    change (univ.filter fun s : ∀ k, ι k => (fun k => h k (s k) x) = y).dens = _
    rw [hfilt, dens_eq_card_div_card, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
      Nat.cast_prod, ← Finset.prod_div_distrib]
    simp_rw [← dens_eq_card_div_card]
    have hprod : ∀ k : κ, (univ.filter fun i : ι k => h k i x = y k).dens =
        (Fintype.card (Y k) : ℚ≥0)⁻¹ := fun k => (hh k).dens_filter_apply_eq x (y k)
    simp_rw [hprod]
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hfilt : (univ.filter fun s : ∀ k, ι k =>
        (fun k => h k (s k) x₁) = y₁ ∧ (fun k => h k (s k) x₂) = y₂) =
        Fintype.piFinset fun k =>
          univ.filter fun i : ι k => h k i x₁ = y₁ k ∧ h k i x₂ = y₂ k := by
      ext s
      simp [funext_iff, forall_and]
    change (univ.filter fun s : ∀ k, ι k =>
      (fun k => h k (s k) x₁) = y₁ ∧ (fun k => h k (s k) x₂) = y₂).dens = _
    rw [hfilt, dens_eq_card_div_card, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
      Nat.cast_prod, ← Finset.prod_div_distrib]
    simp_rw [← dens_eq_card_div_card]
    have hprod : ∀ k : κ,
        (univ.filter fun i : ι k => h k i x₁ = y₁ k ∧ h k i x₂ = y₂ k).dens =
        ((Fintype.card (Y k) : ℚ≥0) ^ 2)⁻¹ :=
      fun k => (hh k).dens_filter_apply_eq_and_apply_eq hx (y₁ k) (y₂ k)
    simp_rw [hprod]
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]

/-- Ignoring an independent nonempty dummy seed factor preserves pairwise independence. -/
public theorem isPairwiseIndependentHash_fst [Fintype ι₁] [Fintype ι₂] [Nonempty ι₂]
    [Fintype Y] [DecidableEq Y] {h : ι₁ → X → Y} (hh : IsPairwiseIndependentHash h) :
    IsPairwiseIndependentHash fun (p : ι₁ × ι₂) x => h p.1 x where
  dens_filter_apply_eq x y := by
    have hfilt : (univ.filter fun p : ι₁ × ι₂ => h p.1 x = y) =
        (univ.filter fun i₁ : ι₁ => h i₁ x = y) ×ˢ (univ : Finset ι₂) := by
      ext ⟨i₁, i₂⟩
      simp
    have h2 : (Fintype.card ι₂ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (univ.filter fun p : ι₁ × ι₂ => h p.1 x = y).dens = _
    rw [hfilt, dens_eq_card_div_card, card_product, card_univ, Fintype.card_prod, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_right _ _ h2, ← dens_eq_card_div_card]
    exact hh.dens_filter_apply_eq x y
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hfilt : (univ.filter fun p : ι₁ × ι₂ => h p.1 x₁ = y₁ ∧ h p.1 x₂ = y₂) =
        (univ.filter fun i₁ : ι₁ => h i₁ x₁ = y₁ ∧ h i₁ x₂ = y₂) ×ˢ (univ : Finset ι₂) := by
      ext ⟨i₁, i₂⟩
      simp
    have h2 : (Fintype.card ι₂ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (univ.filter fun p : ι₁ × ι₂ => h p.1 x₁ = y₁ ∧ h p.1 x₂ = y₂).dens = _
    rw [hfilt, dens_eq_card_div_card, card_product, card_univ, Fintype.card_prod, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_right _ _ h2, ← dens_eq_card_div_card]
    exact hh.dens_filter_apply_eq_and_apply_eq hx y₁ y₂

end Combinators

/-! ### Bitvector Slicing (`main.tex:503-508`) -/

section Slicing

/-- Number of width-`ℓ` slices needed to cover a bitvector of width `w`: `⌈w / ℓ⌉`. -/
@[expose]
public def numSlices (w ℓ : ℕ) : ℕ :=
  (w + ℓ - 1) / ℓ

/-- For `ℓ > 0`, `numSlices w ℓ` slices of width `ℓ` cover all `w` bits. -/
public theorem le_numSlices_mul {w ℓ : ℕ} (hℓ : 0 < ℓ) : w ≤ numSlices w ℓ * ℓ := by
  unfold numSlices
  have h1 := Nat.div_add_mod (w + ℓ - 1) ℓ
  have h2 := Nat.mod_lt (w + ℓ - 1) hℓ
  rw [mul_comm] at h1
  omega

/-- Slice a width-`w` bitvector into `⌈w / ℓ⌉` slices of width `ℓ` (`main.tex:506-507`), where
slice `i` extracts bits `[(i + 1) * ℓ - 1 : i * ℓ]`. -/
public def sliceBitVec (w ℓ : ℕ) (x : BitVec w) : Fin (numSlices w ℓ) → Fin (2 ^ ℓ) :=
  fun i => ⟨(x.toNat / 2 ^ (i.val * ℓ)) % 2 ^ ℓ, Nat.mod_lt _ (Nat.two_pow_pos ℓ)⟩

private theorem eq_of_slices_eq {ℓ : ℕ} :
    ∀ k a b : ℕ, a < 2 ^ (k * ℓ) → b < 2 ^ (k * ℓ) →
      (∀ i < k, (a / 2 ^ (i * ℓ)) % 2 ^ ℓ = (b / 2 ^ (i * ℓ)) % 2 ^ ℓ) → a = b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    simp only [zero_mul, pow_zero] at ha hb
    omega
  | succ k ih =>
    intro a b ha hb hslice
    have hpow : 2 ^ ((k + 1) * ℓ) = 2 ^ ℓ * 2 ^ (k * ℓ) := by
      rw [add_mul, one_mul, pow_add, mul_comm]
    have hmod : a % 2 ^ ℓ = b % 2 ^ ℓ := by
      simpa using hslice 0 (Nat.succ_pos k)
    have hdiv : a / 2 ^ ℓ = b / 2 ^ ℓ := by
      refine ih (a / 2 ^ ℓ) (b / 2 ^ ℓ) ?_ ?_ ?_
      · exact Nat.div_lt_of_lt_mul (hpow ▸ ha)
      · exact Nat.div_lt_of_lt_mul (hpow ▸ hb)
      · intro i hi
        have hstep := hslice (i + 1) (Nat.succ_lt_succ hi)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add,
          show ℓ + i * ℓ = (i + 1) * ℓ by ring]
        exact hstep
    rw [← Nat.div_add_mod a (2 ^ ℓ), ← Nat.div_add_mod b (2 ^ ℓ), hdiv, hmod]

/-- Bitvector slicing with positive slice width `ℓ` is injective. -/
public theorem sliceBitVec_injective {w ℓ : ℕ} (hℓ : 0 < ℓ) :
    Function.Injective (sliceBitVec w ℓ) := by
  intro x y hxy
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ w ≤ 2 ^ (numSlices w ℓ * ℓ) :=
    Nat.pow_le_pow_right (by norm_num) (le_numSlices_mul hℓ)
  refine eq_of_slices_eq (numSlices w ℓ) x.toNat y.toNat
    (lt_of_lt_of_le x.isLt hpow) (lt_of_lt_of_le y.isLt hpow) fun i hi => ?_
  exact congrArg Fin.val (congrFun hxy ⟨i, hi⟩)

/-- Index type of all width-`ℓ` slices across the discrete projection variables `S`. -/
public abbrev SliceIdx {S : Type*} (w : S → ℕ) (ℓ : ℕ) : Type _ :=
  (v : S) × Fin (numSlices (w v) ℓ)

/-- Slicing an entire projection assignment `σ : ProjAssign w` into width-`ℓ` slices across all
projection variables `S`. -/
public def sliceProjAssign {S : Type*} (w : S → ℕ) (ℓ : ℕ) (σ : ProjAssign w) :
    SliceIdx w ℓ → Fin (2 ^ ℓ) :=
  fun idx => sliceBitVec (w idx.1) ℓ (σ idx.1) idx.2

/-- Slicing projection assignments with positive slice width `ℓ` is injective. -/
public theorem sliceProjAssign_injective {S : Type*} (w : S → ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Function.Injective (sliceProjAssign w ℓ) := by
  intro σ₁ σ₂ h
  funext v
  apply sliceBitVec_injective hℓ
  funext i
  exact congrFun h ⟨v, i⟩

end Slicing

/-! ### Multiply-Mod-Prime Hash Family (`ℋ_prime`, `main.tex:481-482`) -/

section MulModPrime

/-- Multiply-mod-prime hash function `h_{a, b}(x) = (∑ i, a_i x_i + b) mod p` (`main.tex:481-482`)
from `(ι → ZMod p)` to `ZMod p`. -/
@[expose]
public def mulModPrimeHash {ι : Type*} [Fintype ι] (p : ℕ)
    (seed : (ι → ZMod p) × ZMod p) (x : ι → ZMod p) : ZMod p :=
  (∑ i, seed.1 i * x i) + seed.2

/-- Multiply-mod-prime hashing agrees with `Cslib.Probability.affineHash` over `ZMod p` for a
single output coordinate. -/
public theorem mulModPrimeHash_eq_affineHash {ι : Type*} [Fintype ι] (p : ℕ)
    (a : ι → ZMod p) (b : ZMod p) (x : ι → ZMod p) :
    mulModPrimeHash p (a, b) x =
      Cslib.Probability.affineHash (m := Unit) (n := ι) (F := ZMod p)
        (Matrix.of fun _ i => a i, fun _ => b) x () := by
  simp [mulModPrimeHash, Cslib.Probability.affineHash, Matrix.mulVec, dotProduct]

/-- For prime `p`, the multiply-mod-prime hash family `ℋ_prime` is pairwise independent
(proved via `Cslib.Probability.isPairwiseIndependentHash_affineHash`). -/
public theorem isPairwiseIndependentHash_mulModPrime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] :
    IsPairwiseIndependentHash (mulModPrimeHash (ι := ι) p) := by
  let eSeed : ((ι → ZMod p) × ZMod p) ≃ Matrix Unit ι (ZMod p) × (Unit → ZMod p) :=
    { toFun := fun s => (Matrix.of fun _ i => s.1 i, fun _ => s.2)
      invFun := fun m => (fun i => m.1 () i, m.2 ())
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨A, b⟩ => by
        refine Prod.ext ?_ ?_
        · ext ⟨⟩ i; rfl
        · ext ⟨⟩; rfl }
  have h1 : IsPairwiseIndependentHash
      (fun (s : (ι → ZMod p) × ZMod p) (x : ι → ZMod p) =>
        Cslib.Probability.affineHash (eSeed s) x ()) :=
    isPairwiseIndependentHash_map_equiv
      ((Cslib.Probability.isPairwiseIndependentHash_affineHash
        (F := ZMod p) (m := Unit) (n := ι)).comp_seedEquiv eSeed)
      (Equiv.funUnique Unit (ZMod p))
  have hEq : (fun (s : (ι → ZMod p) × ZMod p) (x : ι → ZMod p) =>
      Cslib.Probability.affineHash (eSeed s) x ()) = mulModPrimeHash p := by
    funext ⟨a, b⟩ x
    exact (mulModPrimeHash_eq_affineHash p a b x).symm
  rwa [hEq] at h1

end MulModPrime

/-! ### Bitwise XOR Hash Family (`ℋ_xor`, `main.tex:487-488`) -/

section XorHash

/-- Bitwise XOR hash function `h_{a, b}(x) = (⊕_{i | a_i = 1} x_i) ⊕ b` (`main.tex:487-488`) on
arbitrary finite bit index types `ι`. -/
@[expose]
public def xorHash {ι : Type*} [Fintype ι] (seed : (ι → Bool) × Bool) (x : ι → Bool) : Bool :=
  (∑ i, seed.1 i * x i) + seed.2

/-- On `Fin d`, `xorHash` agrees with the single-bit `Cslib.BitString.LinearHash.affineHash`. -/
public theorem xorHash_eq_bitString_affineHash {d : ℕ} (seed : (Fin d → Bool) × Bool)
    (x : Fin d → Bool) :
    xorHash seed x =
      Cslib.BitString.LinearHash.affineHash (k := 1) (n := d)
        (fun _ => seed.1, fun _ => seed.2) x 0 := by
  simp [xorHash, Cslib.BitString.LinearHash.affineHash, Cslib.BitString.LinearHash.hash,
    dotProduct]

/-- The bitwise XOR hash family `ℋ_xor` is pairwise independent (proved via
`Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash`). -/
public theorem isPairwiseIndependentHash_xorHash {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsPairwiseIndependentHash (xorHash (ι := ι)) := by
  let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eSeed : ((ι → Bool) × Bool) ≃
      (Fin 1 → Cslib.BitString (Fintype.card ι)) × Cslib.BitString 1 :=
    { toFun := fun s => (fun _ k => s.1 (eIdx.symm k), fun _ => s.2)
      invFun := fun m => (fun i => m.1 0 (eIdx i), m.2 0)
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ rfl
        funext i; simp
      right_inv := fun ⟨A, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext r k; fin_cases r; simp
        · funext r; fin_cases r; rfl }
  have h1 : IsPairwiseIndependentHash
      (fun (s : (ι → Bool) × Bool) (x : ι → Bool) =>
        Cslib.BitString.LinearHash.affineHash (eSeed s) (fun k => x (eIdx.symm k)) 0) :=
    isPairwiseIndependentHash_map_equiv
      (((Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash
        1 (Fintype.card ι)).comp_seedEquiv eSeed).comp
        (e := fun (x : ι → Bool) (k : Fin (Fintype.card ι)) => x (eIdx.symm k))
        (fun x₁ x₂ h => funext fun i => by simpa using congrFun h (eIdx i)))
      (Equiv.funUnique (Fin 1) Bool)
  have hEq : (fun (s : (ι → Bool) × Bool) (x : ι → Bool) =>
      Cslib.BitString.LinearHash.affineHash (eSeed s) (fun k => x (eIdx.symm k)) 0) =
      xorHash := by
    funext ⟨a, b⟩ x
    simp only [xorHash, Cslib.BitString.LinearHash.affineHash, Cslib.BitString.LinearHash.hash,
      dotProduct, Pi.add_apply, eSeed, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.sum_equiv eIdx.symm _ _ fun k => rfl
  rwa [hEq] at h1

end XorHash

/-! ### Multiply-Shift Hash Family (`ℋ_shift`, Dietzfelbinger 1996, `main.tex:484-485`) -/

section MulShift

private theorem two_pow_div_lt {wbar ℓ : ℕ} (hℓ : ℓ ≤ wbar) (z : ZMod (2 ^ wbar)) :
    z.val / 2 ^ (wbar - ℓ) < 2 ^ ℓ := by
  have : NeZero (2 ^ wbar) := ⟨pow_ne_zero wbar (by norm_num)⟩
  have hmul : 2 ^ wbar = 2 ^ (wbar - ℓ) * 2 ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓ]
  exact Nat.div_lt_of_lt_mul (hmul ▸ z.val_lt)

/-- Multiply-shift hash function (`ℋ_shift`, Dietzfelbinger 1996, `main.tex:484-485`):
for `a_i, b ∈ [2^wbar]` and `x_i ∈ [2^w]`, extracts the top `ℓ` bits
`[wbar - ℓ, wbar)` of `(∑ i, a_i x_i + b) mod 2^wbar`. -/
public def mulShiftHash {ι : Type*} [Fintype ι] (w wbar ℓ : ℕ) (hℓ : ℓ ≤ wbar)
    (seed : (ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar)) (x : ι → Fin (2 ^ w)) : Fin (2 ^ ℓ) :=
  ⟨((∑ i, seed.1 i * (x i : ZMod (2 ^ wbar))) + seed.2).val / 2 ^ (wbar - ℓ),
    two_pow_div_lt hℓ _⟩

/-- Numeric value of `mulShiftHash`: top `ℓ` bits of `(∑ i, a_i * x_i + b) mod 2^wbar`. -/
public theorem mulShiftHash_val {ι : Type*} [Fintype ι] (w wbar ℓ : ℕ) (hℓ : ℓ ≤ wbar)
    (seed : (ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar)) (x : ι → Fin (2 ^ w)) :
    (mulShiftHash w wbar ℓ hℓ seed x).val =
      ((∑ i, seed.1 i * (x i : ZMod (2 ^ wbar))) + seed.2).val / 2 ^ (wbar - ℓ) := by
  rfl

private theorem card_zmod_div_eq {wbar ℓ : ℕ} (hℓ : ℓ ≤ wbar) (y : Fin (2 ^ ℓ)) :
    #{z : ZMod (2 ^ wbar) | z.val / 2 ^ (wbar - ℓ) = y.val} = 2 ^ (wbar - ℓ) := by
  have : NeZero (2 ^ wbar) := ⟨pow_ne_zero wbar (by norm_num)⟩
  set B := 2 ^ (wbar - ℓ) with hB
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hmul : 2 ^ wbar = B * 2 ^ ℓ := by rw [hB, ← pow_add, Nat.sub_add_cancel hℓ]
  calc #{z : ZMod (2 ^ wbar) | z.val / B = y.val}
      = #(Finset.range B) := by
        refine Finset.card_nbij' (fun z => z.val % B)
          (fun r => ((y.val * B + r : ℕ) : ZMod (2 ^ wbar))) ?_ ?_ ?_ ?_
        · intro z _
          exact mem_coe.2 (mem_range.2 (Nat.mod_lt _ hBpos))
        · intro r hr
          rw [mem_coe, mem_range] at hr
          have hlt : y.val * B + r < 2 ^ wbar := by
            have hy : y.val + 1 ≤ 2 ^ ℓ := y.isLt
            calc y.val * B + r < y.val * B + B := Nat.add_lt_add_left hr _
              _ = (y.val + 1) * B := by ring
              _ ≤ 2 ^ ℓ * B := Nat.mul_le_mul_right B hy
              _ = 2 ^ wbar := by rw [hmul, mul_comm]
          simp only [mem_coe, mem_filter, mem_univ, true_and]
          rw [ZMod.val_natCast_of_lt hlt, mul_comm y.val B,
            Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr, add_zero]
        · intro z hz
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hz
          have hEq : y.val * B + z.val % B = z.val := by
            rw [← hz, mul_comm, Nat.div_add_mod]
          dsimp only
          rw [hEq, ZMod.natCast_zmod_val]
        · intro r hr
          rw [mem_coe, mem_range] at hr
          have hlt : y.val * B + r < 2 ^ wbar := by
            have hy : y.val + 1 ≤ 2 ^ ℓ := y.isLt
            calc y.val * B + r < y.val * B + B := Nat.add_lt_add_left hr _
              _ = (y.val + 1) * B := by ring
              _ ≤ 2 ^ ℓ * B := Nat.mul_le_mul_right B hy
              _ = 2 ^ wbar := by rw [hmul, mul_comm]
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt, mul_comm y.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    _ = B := Finset.card_range B

private theorem card_zmod_mul_two_pow_add_div_eq {wbar ℓ s : ℕ} (hℓ : ℓ ≤ wbar)
    (hs : s ≤ wbar - ℓ) (c₀ : ZMod (2 ^ wbar)) (y : Fin (2 ^ ℓ)) :
    #{t : ZMod (2 ^ wbar) | (t * (2 ^ s : ZMod (2 ^ wbar)) + c₀).val / 2 ^ (wbar - ℓ) = y.val} =
      2 ^ (wbar - ℓ) := by
  have : NeZero (2 ^ wbar) := ⟨pow_ne_zero wbar (by norm_num)⟩
  set m := wbar - ℓ - s with hm
  have hws : wbar - ℓ = s + m := by omega
  have hle_s : s ≤ wbar := by omega
  have hws' : wbar - s = m + ℓ := by omega
  have h2w : 2 ^ wbar = 2 ^ (wbar - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hle_s]
  have h2b : 2 ^ (wbar - ℓ) = 2 ^ s * 2 ^ m := by rw [hws, pow_add]
  have h2ws : 2 ^ (wbar - s) = 2 ^ m * 2 ^ ℓ := by rw [hws', pow_add]
  have hSpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hMpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hWSpos : 0 < 2 ^ (wbar - s) := Nat.two_pow_pos (wbar - s)
  set q₀ := c₀.val / 2 ^ s
  set r₀ := c₀.val % 2 ^ s
  have hr₀ : r₀ < 2 ^ s := Nat.mod_lt _ hSpos
  have hc₀ : c₀.val = 2 ^ s * q₀ + r₀ := (Nat.div_add_mod c₀.val (2 ^ s)).symm
  have hcond : ∀ t : ZMod (2 ^ wbar),
      (t * (2 ^ s : ZMod (2 ^ wbar)) + c₀).val / 2 ^ (wbar - ℓ) = y.val ↔
        ((t.val + q₀) % 2 ^ (wbar - s)) / 2 ^ m = y.val := by
    intro t
    have hval : (t * (2 ^ s : ZMod (2 ^ wbar)) + c₀).val =
        ((t.val + q₀) % 2 ^ (wbar - s)) * 2 ^ s + r₀ := by
      have h1 : (t * (2 ^ s : ZMod (2 ^ wbar)) + c₀).val =
          (t.val * 2 ^ s + c₀.val) % 2 ^ wbar := by
        have hcast : ((2 ^ s : ℕ) : ZMod (2 ^ wbar)) = (2 ^ s : ZMod (2 ^ wbar)) := by
          push_cast; rfl
        rw [ZMod.val_add, ZMod.val_mul, ← hcast, ZMod.val_natCast, Nat.mul_mod_mod,
          Nat.mod_add_mod]
      rw [h1, hc₀]
      have h2 : t.val * 2 ^ s + (2 ^ s * q₀ + r₀) = (t.val + q₀) * 2 ^ s + r₀ := by ring
      rw [h2]
      set Q := (t.val + q₀) / 2 ^ (wbar - s)
      set R := (t.val + q₀) % 2 ^ (wbar - s)
      have hQR : t.val + q₀ = 2 ^ (wbar - s) * Q + R := (Nat.div_add_mod _ _).symm
      have hRlt : R < 2 ^ (wbar - s) := Nat.mod_lt _ hWSpos
      have h3 : (t.val + q₀) * 2 ^ s + r₀ = 2 ^ wbar * Q + (R * 2 ^ s + r₀) := by
        rw [hQR, h2w]; ring
      have hlt : R * 2 ^ s + r₀ < 2 ^ wbar := by
        calc R * 2 ^ s + r₀ < R * 2 ^ s + 2 ^ s := Nat.add_lt_add_left hr₀ _
          _ = (R + 1) * 2 ^ s := by ring
          _ ≤ 2 ^ (wbar - s) * 2 ^ s := Nat.mul_le_mul_right _ hRlt
          _ = 2 ^ wbar := h2w.symm
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hval, h2b, ← Nat.div_div_eq_div_mul, mul_comm _ (2 ^ s),
      Nat.mul_add_div hSpos, Nat.div_eq_of_lt hr₀, add_zero]
  have : NeZero (2 ^ (wbar - s)) := ⟨pow_ne_zero _ (by norm_num)⟩
  calc #{t : ZMod (2 ^ wbar) | (t * (2 ^ s : ZMod (2 ^ wbar)) + c₀).val / 2 ^ (wbar - ℓ) = y.val}
      = #{t : ZMod (2 ^ wbar) | ((t.val + q₀) % 2 ^ (wbar - s)) / 2 ^ m = y.val} := by
        congr 1; ext t; simp [hcond]
    _ = #(Finset.univ (α := Fin (2 ^ s) × Fin (2 ^ m))) := by
        refine Finset.card_nbij'
          (fun t => (⟨t.val / 2 ^ (wbar - s), Nat.div_lt_of_lt_mul (h2w ▸ t.val_lt)⟩,
            ⟨((t.val + q₀) % 2 ^ (wbar - s)) % 2 ^ m, Nat.mod_lt _ hMpos⟩))
          (fun p =>
            let target : ZMod (2 ^ (wbar - s)) :=
              ((y.val * 2 ^ m + p.2.val : ℕ) : ZMod (2 ^ (wbar - s))) -
                (q₀ : ZMod (2 ^ (wbar - s)))
            ((p.1.val * 2 ^ (wbar - s) + target.val : ℕ) : ZMod (2 ^ wbar))) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_coe.2 (mem_univ _)
        · intro p _
          dsimp only
          set target : ZMod (2 ^ (wbar - s)) :=
            ((y.val * 2 ^ m + p.2.val : ℕ) : ZMod (2 ^ (wbar - s))) -
              (q₀ : ZMod (2 ^ (wbar - s)))
          have hlt_w : p.1.val * 2 ^ (wbar - s) + target.val < 2 ^ wbar := by
            calc p.1.val * 2 ^ (wbar - s) + target.val
                < p.1.val * 2 ^ (wbar - s) + 2 ^ (wbar - s) := Nat.add_lt_add_left target.val_lt _
              _ = (p.1.val + 1) * 2 ^ (wbar - s) := by ring
              _ ≤ 2 ^ s * 2 ^ (wbar - s) := Nat.mul_le_mul_right _ p.1.isLt
              _ = 2 ^ wbar := by rw [h2w, mul_comm]
          have hlt_ws : y.val * 2 ^ m + p.2.val < 2 ^ (wbar - s) := by
            calc y.val * 2 ^ m + p.2.val
                < y.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left p.2.isLt _
              _ = (y.val + 1) * 2 ^ m := by ring
              _ ≤ 2 ^ ℓ * 2 ^ m := Nat.mul_le_mul_right _ y.isLt
              _ = 2 ^ (wbar - s) := by rw [h2ws, mul_comm]
          have hsum : (target.val + q₀) % 2 ^ (wbar - s) = y.val * 2 ^ m + p.2.val := by
            have hz : (target + (q₀ : ZMod (2 ^ (wbar - s)))).val =
                (target.val + q₀) % 2 ^ (wbar - s) := by
              rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
            rw [← hz, sub_add_cancel, ZMod.val_natCast_of_lt hlt_ws]
          simp only [mem_coe, mem_filter, mem_univ, true_and]
          rw [ZMod.val_natCast_of_lt hlt_w, add_assoc, mul_comm p.1.val _,
            Nat.mul_add_mod, hsum, mul_comm y.val _, Nat.mul_add_div hMpos,
            Nat.div_eq_of_lt p.2.isLt, add_zero]
        · intro t ht
          simp only [mem_coe, mem_filter, mem_univ, true_and] at ht
          dsimp only
          have hsum_eq : y.val * 2 ^ m + ((t.val + q₀) % 2 ^ (wbar - s)) % 2 ^ m =
              (t.val + q₀) % 2 ^ (wbar - s) := by
            rw [← ht, mul_comm, Nat.div_add_mod]
          have htarget :
              (((y.val * 2 ^ m + ((t.val + q₀) % 2 ^ (wbar - s)) % 2 ^ m : ℕ) :
                ZMod (2 ^ (wbar - s))) - (q₀ : ZMod (2 ^ (wbar - s)))).val =
                t.val % 2 ^ (wbar - s) := by
            rw [hsum_eq, ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_right, ZMod.val_natCast]
          rw [htarget, mul_comm _ (2 ^ (wbar - s)), Nat.div_add_mod, ZMod.natCast_zmod_val]
        · intro p _
          dsimp only
          set target : ZMod (2 ^ (wbar - s)) :=
            ((y.val * 2 ^ m + p.2.val : ℕ) : ZMod (2 ^ (wbar - s))) -
              (q₀ : ZMod (2 ^ (wbar - s)))
          have hlt_w : p.1.val * 2 ^ (wbar - s) + target.val < 2 ^ wbar := by
            calc p.1.val * 2 ^ (wbar - s) + target.val
                < p.1.val * 2 ^ (wbar - s) + 2 ^ (wbar - s) := Nat.add_lt_add_left target.val_lt _
              _ = (p.1.val + 1) * 2 ^ (wbar - s) := by ring
              _ ≤ 2 ^ s * 2 ^ (wbar - s) := Nat.mul_le_mul_right _ p.1.isLt
              _ = 2 ^ wbar := by rw [h2w, mul_comm]
          have hlt_ws : y.val * 2 ^ m + p.2.val < 2 ^ (wbar - s) := by
            calc y.val * 2 ^ m + p.2.val
                < y.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left p.2.isLt _
              _ = (y.val + 1) * 2 ^ m := by ring
              _ ≤ 2 ^ ℓ * 2 ^ m := Nat.mul_le_mul_right _ y.isLt
              _ = 2 ^ (wbar - s) := by rw [h2ws, mul_comm]
          have hsum : (target.val + q₀) % 2 ^ (wbar - s) = y.val * 2 ^ m + p.2.val := by
            have hz : (target + (q₀ : ZMod (2 ^ (wbar - s)))).val =
                (target.val + q₀) % 2 ^ (wbar - s) := by
              rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
            rw [← hz, sub_add_cancel, ZMod.val_natCast_of_lt hlt_ws]
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · dsimp only
            rw [ZMod.val_natCast_of_lt hlt_w, mul_comm p.1.val _,
              Nat.mul_add_div hWSpos, Nat.div_eq_of_lt target.val_lt, add_zero]
          · dsimp only
            rw [ZMod.val_natCast_of_lt hlt_w, add_assoc, mul_comm p.1.val _,
              Nat.mul_add_mod, hsum, mul_comm y.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    _ = 2 ^ (wbar - ℓ) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h2b]

private theorem card_zmod_mul_diff_add_div_eq {w wbar ℓ : ℕ} (hℓ : ℓ ≤ wbar)
    (hw : w + ℓ ≤ wbar + 1) {u₁ u₂ : Fin (2 ^ w)} (hneq : u₁ ≠ u₂)
    (c₀ : ZMod (2 ^ wbar)) (y : Fin (2 ^ ℓ)) :
    #{a : ZMod (2 ^ wbar) |
        (a * ((u₂ : ZMod (2 ^ wbar)) - (u₁ : ZMod (2 ^ wbar))) + c₀).val /
          2 ^ (wbar - ℓ) = y.val} = 2 ^ (wbar - ℓ) := by
  have : NeZero (2 ^ wbar) := ⟨pow_ne_zero wbar (by norm_num)⟩
  suffices hpos : ∀ {d : ℕ} (hd0 : 0 < d) (hdw : d < 2 ^ w) (c : ZMod (2 ^ wbar)),
      #{a : ZMod (2 ^ wbar) |
        (a * (d : ZMod (2 ^ wbar)) + c).val / 2 ^ (wbar - ℓ) = y.val} = 2 ^ (wbar - ℓ) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hneq) with hlt | hgt
    · have hsub : ((u₂ : ZMod (2 ^ wbar)) - (u₁ : ZMod (2 ^ wbar))) =
          ((u₂.val - u₁.val : ℕ) : ZMod (2 ^ wbar)) := by
        rw [Nat.cast_sub hlt.le]
      rw [hsub]
      exact hpos (by omega) (by have := u₂.isLt; omega) c₀
    · have hsub : ((u₂ : ZMod (2 ^ wbar)) - (u₁ : ZMod (2 ^ wbar))) =
          -(((u₁.val - u₂.val : ℕ) : ZMod (2 ^ wbar))) := by
        rw [Nat.cast_sub hgt.le, neg_sub]
      rw [hsub]
      have hneg : #{a : ZMod (2 ^ wbar) |
          (a * -((u₁.val - u₂.val : ℕ) : ZMod (2 ^ wbar)) + c₀).val / 2 ^ (wbar - ℓ) = y.val} =
          #{a : ZMod (2 ^ wbar) |
          (a * ((u₁.val - u₂.val : ℕ) : ZMod (2 ^ wbar)) + c₀).val / 2 ^ (wbar - ℓ) = y.val} := by
        refine Finset.card_bij (fun a _ => -a) ?_ ?_ ?_
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          simpa [neg_mul, mul_neg] using ha
        · intro a₁ _ a₂ _ h
          exact neg_injective h
        · intro b hb
          refine ⟨-b, ?_, neg_neg b⟩
          simp only [mem_filter, mem_univ, true_and] at hb ⊢
          simpa [neg_mul, mul_neg] using hb
      rw [hneg]
      exact hpos (by omega) (by have := u₁.isLt; omega) c₀
  intro d hd0 hdw c
  obtain ⟨s, u, hu_odd, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd0.ne'
  have hs_lt : s < w := by
    have h1 : 2 ^ s ≤ d := hd_eq ▸ Nat.le_mul_of_pos_right _ hu_odd.pos
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt hdw)
  have hs_le : s ≤ wbar - ℓ := by omega
  have hcop : Nat.Coprime u (2 ^ wbar) :=
    hu_odd.coprime_two_right.pow_right wbar
  have hunit : IsUnit (u : ZMod (2 ^ wbar)) := (ZMod.isUnit_iff_coprime u (2 ^ wbar)).2 hcop
  obtain ⟨uUnit, huUnit⟩ := hunit
  have hmul_eq : #{a : ZMod (2 ^ wbar) |
      (a * (d : ZMod (2 ^ wbar)) + c).val / 2 ^ (wbar - ℓ) = y.val} =
      #{t : ZMod (2 ^ wbar) |
      (t * (2 ^ s : ZMod (2 ^ wbar)) + c).val / 2 ^ (wbar - ℓ) = y.val} := by
    refine Finset.card_nbij' (fun a => a * (uUnit : ZMod (2 ^ wbar)))
      (fun t => t * ((uUnit⁻¹ : (ZMod (2 ^ wbar))ˣ) : ZMod (2 ^ wbar))) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
      have hd_cast : (d : ZMod (2 ^ wbar)) =
          (uUnit : ZMod (2 ^ wbar)) * (2 ^ s : ZMod (2 ^ wbar)) := by
        rw [hd_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, huUnit, mul_comm]
      rwa [hd_cast, ← mul_assoc] at ha
    · intro t ht
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ht ⊢
      have hd_cast : (d : ZMod (2 ^ wbar)) =
          (uUnit : ZMod (2 ^ wbar)) * (2 ^ s : ZMod (2 ^ wbar)) := by
        rw [hd_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, huUnit, mul_comm]
      rw [hd_cast, ← mul_assoc, mul_assoc t, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one]
      exact ht
    · intro a _
      simp [mul_assoc]
    · intro t _
      simp [mul_assoc]
  rw [hmul_eq]
  exact card_zmod_mul_two_pow_add_div_eq hℓ hs_le c y

/-- **Multiply-shift is pairwise independent** (Dietzfelbinger 1996, `main.tex:484-485`):
for `ℓ ≤ wbar` and `w + ℓ ≤ wbar + 1` (i.e. `wbar ≥ w + ℓ - 1` when `w ≥ 1`), the
multiply-shift hash family `ℋ_shift` from `(ι → Fin (2 ^ w))` to `Fin (2 ^ ℓ)` satisfies
`Cslib.Probability.IsPairwiseIndependentHash`. -/
public theorem isPairwiseIndependentHash_mulShiftHash {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w wbar ℓ : ℕ) (hℓ : ℓ ≤ wbar) (hw : w + ℓ ≤ wbar + 1) :
    IsPairwiseIndependentHash (mulShiftHash (ι := ι) w wbar ℓ hℓ) := by
  have : NeZero (2 ^ wbar) := ⟨pow_ne_zero wbar (by norm_num)⟩
  have hmul : 2 ^ wbar = 2 ^ (wbar - ℓ) * 2 ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓ]
  refine ⟨?_, ?_⟩
  · intro x y
    have hcard : #{s : (ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar) |
        mulShiftHash w wbar ℓ hℓ s x = y} =
        Fintype.card (ι → ZMod (2 ^ wbar)) * 2 ^ (wbar - ℓ) := by
      have hreparam : #{s : (ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar) |
          mulShiftHash w wbar ℓ hℓ s x = y} =
          #((univ : Finset (ι → ZMod (2 ^ wbar))) ×ˢ
            (univ.filter fun z : ZMod (2 ^ wbar) => z.val / 2 ^ (wbar - ℓ) = y.val)) := by
        refine Finset.card_nbij'
          (fun s => (s.1, (∑ i, s.1 i * (x i : ZMod (2 ^ wbar))) + s.2))
          (fun p => (p.1, p.2 - ∑ i, p.1 i * (x i : ZMod (2 ^ wbar)))) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [mem_coe, mem_filter, mem_univ, true_and, mulShiftHash, Fin.ext_iff] at hs
          simp [hs]
        · intro p hp
          simp only [mem_coe, mem_product, mem_univ, mem_filter, true_and] at hp
          simp [mulShiftHash, Fin.ext_iff, hp]
        · intro s _; ext <;> simp
        · intro p _; ext <;> simp
      rw [hreparam, card_product, card_univ, card_zmod_div_eq hℓ y]
    rw [dens_eq_card_div_card, hcard, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    have hA : (Fintype.card (ι → ZMod (2 ^ wbar)) : ℚ≥0) ≠ 0 := by positivity
    have hB : ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) ≠ 0 := by positivity
    have hmulQ : ((2 ^ wbar : ℕ) : ℚ≥0) =
        ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) * ((2 ^ ℓ : ℕ) : ℚ≥0) := by exact_mod_cast hmul
    have hden : ((Fintype.card (ι → ZMod (2 ^ wbar)) * 2 ^ wbar : ℕ) : ℚ≥0) =
        (Fintype.card (ι → ZMod (2 ^ wbar)) : ℚ≥0) * ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) *
          ((2 ^ ℓ : ℕ) : ℚ≥0) := by
      rw [Nat.cast_mul, hmulQ, mul_assoc]
    rw [hden, Nat.cast_mul, mul_assoc, mul_div_mul_left _ _ hA, div_mul_eq_div_div,
      div_self hB, one_div]
  · intro x₁ x₂ hx y₁ y₂
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    let Rest := {i : ι // i ≠ j}
    let splitA : (ι → ZMod (2 ^ wbar)) ≃ (Rest → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar) :=
      { toFun := fun a => (fun r => a r.1, a j)
        invFun := fun p i => if hi : i = j then p.2 else p.1 ⟨i, hi⟩
        left_inv := fun a => by funext i; by_cases hi : i = j <;> simp [hi]
        right_inv := fun ⟨r, aj⟩ => by
          refine Prod.ext ?_ ?_
          · funext ⟨i, hi⟩; simp [hi]
          · simp }
    have hsum_split : ∀ (p : (Rest → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar))
        (x : ι → Fin (2 ^ w)),
        ∑ i, splitA.symm p i * (x i : ZMod (2 ^ wbar)) =
          (∑ r : Rest, p.1 r * (x r.1 : ZMod (2 ^ wbar))) + p.2 * (x j : ZMod (2 ^ wbar)) := by
      intro p x
      rw [← Finset.add_sum_erase _ _ (mem_univ j), add_comm]
      congr 1
      · refine Finset.sum_bij (fun i hi => (⟨i, (mem_erase.mp hi).1⟩ : Rest)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, mem_erase.mpr ⟨r.2, mem_univ _⟩, rfl⟩
        · intro i hi; simp [splitA, (mem_erase.mp hi).1]
      · simp [splitA]
    set S₁ : (Rest → ZMod (2 ^ wbar)) → ZMod (2 ^ wbar) :=
      fun aR => ∑ r : Rest, aR r * (x₁ r.1 : ZMod (2 ^ wbar))
    set S₂ : (Rest → ZMod (2 ^ wbar)) → ZMod (2 ^ wbar) :=
      fun aR => ∑ r : Rest, aR r * (x₂ r.1 : ZMod (2 ^ wbar))
    let T : Finset (((Rest → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar)) × ZMod (2 ^ wbar)) :=
      univ.filter fun p =>
        p.1.2.val / 2 ^ (wbar - ℓ) = y₁.val ∧
        (p.2 * ((x₂ j : ZMod (2 ^ wbar)) - (x₁ j : ZMod (2 ^ wbar))) +
          (p.1.2 + (S₂ p.1.1 - S₁ p.1.1))).val / 2 ^ (wbar - ℓ) = y₂.val
    have hcard_eq : #{s : (ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar) |
        mulShiftHash w wbar ℓ hℓ s x₁ = y₁ ∧ mulShiftHash w wbar ℓ hℓ s x₂ = y₂} = #T := by
      refine Finset.card_nbij'
        (fun s => ((fun r : Rest => s.1 r.1,
          (∑ i, s.1 i * (x₁ i : ZMod (2 ^ wbar))) + s.2), s.1 j))
        (fun p => (splitA.symm (p.1.1, p.2),
          p.1.2 - S₁ p.1.1 - p.2 * (x₁ j : ZMod (2 ^ wbar)))) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [mem_coe, mem_filter, mem_univ, true_and, mulShiftHash, Fin.ext_iff] at hs
        simp only [T, mem_coe, mem_filter, mem_univ, true_and]
        refine ⟨hs.1, ?_⟩
        have hsp1 := hsum_split (splitA s.1) x₁
        have hsp2 := hsum_split (splitA s.1) x₂
        simp only [Equiv.symm_apply_apply] at hsp1 hsp2
        have hdiff : s.1 j * ((x₂ j : ZMod (2 ^ wbar)) - (x₁ j : ZMod (2 ^ wbar))) +
            ((∑ i, s.1 i * (x₁ i : ZMod (2 ^ wbar))) + s.2 +
              (S₂ (fun r => s.1 r.1) - S₁ (fun r => s.1 r.1))) =
            (∑ i, s.1 i * (x₂ i : ZMod (2 ^ wbar))) + s.2 := by
          rw [hsp1, hsp2]; simp only [splitA, Equiv.coe_fn_mk, S₁, S₂]; ring
        rw [hdiff]
        exact hs.2
      · intro p hp
        simp only [T, mem_coe, mem_filter, mem_univ, true_and] at hp
        simp only [mem_coe, mem_filter, mem_univ, true_and, mulShiftHash, Fin.ext_iff]
        have hsp1 := hsum_split (p.1.1, p.2) x₁
        have hsp2 := hsum_split (p.1.1, p.2) x₂
        rw [hsp1, hsp2]
        have heq1 : S₁ p.1.1 + p.2 * (x₁ j : ZMod (2 ^ wbar)) +
            (p.1.2 - S₁ p.1.1 - p.2 * (x₁ j : ZMod (2 ^ wbar))) = p.1.2 := by ring
        have heq2 : S₂ p.1.1 + p.2 * (x₂ j : ZMod (2 ^ wbar)) +
            (p.1.2 - S₁ p.1.1 - p.2 * (x₁ j : ZMod (2 ^ wbar))) =
            p.2 * ((x₂ j : ZMod (2 ^ wbar)) - (x₁ j : ZMod (2 ^ wbar))) +
              (p.1.2 + (S₂ p.1.1 - S₁ p.1.1)) := by ring
        exact ⟨by simpa [S₁, heq1] using hp.1, by simpa [S₂, heq2] using hp.2⟩
      · intro s _
        refine Prod.ext ?_ ?_
        · funext i
          by_cases hi : i = j <;> simp [splitA, hi]
        · dsimp only
          have hsp1 := hsum_split (splitA s.1) x₁
          simp only [Equiv.symm_apply_apply] at hsp1
          rw [hsp1]; simp only [splitA, Equiv.coe_fn_mk, S₁]; ring
      · intro p _
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext ⟨i, hi⟩; simp [splitA, hi]
        · dsimp only
          have hsp1 := hsum_split (p.1.1, p.2) x₁
          rw [hsp1]; simp only [S₁]; ring
        · simp [splitA]
    have hcardT : #T = Fintype.card (Rest → ZMod (2 ^ wbar)) * 2 ^ (wbar - ℓ) * 2 ^ (wbar - ℓ) := by
      have hfib : #T = ∑ base ∈ (univ : Finset (Rest → ZMod (2 ^ wbar))) ×ˢ
          (univ.filter fun z : ZMod (2 ^ wbar) => z.val / 2 ^ (wbar - ℓ) = y₁.val),
          #{a : ZMod (2 ^ wbar) |
            (a * ((x₂ j : ZMod (2 ^ wbar)) - (x₁ j : ZMod (2 ^ wbar))) +
              (base.2 + (S₂ base.1 - S₁ base.1))).val / 2 ^ (wbar - ℓ) = y₂.val} := by
        rw [← Finset.card_sigma]
        refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun q => (q.1, q.2)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [T, mem_coe, mem_filter, mem_univ, true_and] at hp
          simp [hp.1, hp.2]
        · intro q hq
          simp only [mem_coe, mem_sigma, mem_product, mem_univ, mem_filter, true_and] at hq
          simp [T, hq.1, hq.2]
        · intro _ _; rfl
        · intro _ _; rfl
      rw [hfib]
      simp_rw [card_zmod_mul_diff_add_div_eq hℓ hw hj]
      rw [sum_const, card_product, card_univ, card_zmod_div_eq hℓ y₁, smul_eq_mul]
    have hcard_seed : Fintype.card ((ι → ZMod (2 ^ wbar)) × ZMod (2 ^ wbar)) =
        Fintype.card (Rest → ZMod (2 ^ wbar)) * 2 ^ wbar * 2 ^ wbar := by
      rw [Fintype.card_prod, Fintype.card_congr splitA, Fintype.card_prod, ZMod.card]
    rw [dens_eq_card_div_card, hcard_eq, hcardT, hcard_seed, Fintype.card_fin]
    have hR : (Fintype.card (Rest → ZMod (2 ^ wbar)) : ℚ≥0) ≠ 0 := by positivity
    have hB : ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) ≠ 0 := by positivity
    have hmulQ : ((2 ^ wbar : ℕ) : ℚ≥0) =
        ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) * ((2 ^ ℓ : ℕ) : ℚ≥0) := by exact_mod_cast hmul
    have hden : ((Fintype.card (Rest → ZMod (2 ^ wbar)) * 2 ^ wbar * 2 ^ wbar : ℕ) : ℚ≥0) =
        (Fintype.card (Rest → ZMod (2 ^ wbar)) : ℚ≥0) *
          (((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0) * ((2 ^ (wbar - ℓ) : ℕ) : ℚ≥0)) *
          ((2 ^ ℓ : ℕ) : ℚ≥0) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, hmulQ]; ring
    rw [hden, Nat.cast_mul, Nat.cast_mul, mul_assoc (Fintype.card _ : ℚ≥0),
      mul_assoc (Fintype.card _ : ℚ≥0), mul_div_mul_left _ _ hR, div_mul_eq_div_div,
      div_self (mul_ne_zero hB hB), one_div]

end MulShift

/-! ### Unified Sliced Hash Families on `ProjAssign w` -/

section UnifiedHash

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Seed space for a single hash function of family `fam` with parameter `ℓ` on `ProjAssign w`. -/
@[expose]
public def SingleSeed (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ) : Type _ :=
  match fam with
  | .xor => (SliceIdx w 1 → Bool) × Bool
  | .shift => (SliceIdx w ℓ → ZMod (2 ^ (2 * ℓ))) × ZMod (2 ^ (2 * ℓ))
  | .prime =>
    (SliceIdx w (max 1 ℓ) → ZMod (smallestPrimeGtPow ℓ)) × ZMod (smallestPrimeGtPow ℓ)

/-- Codomain type of a single hash function of family `fam` with parameter `ℓ`. -/
@[expose]
public def SingleRange (fam : HashFamilyKind) (ℓ : ℕ) : Type :=
  match fam with
  | .xor => Bool
  | .shift => Fin (2 ^ ℓ)
  | .prime => ZMod (smallestPrimeGtPow ℓ)

public instance instFintypeSingleSeed (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ) :
    Fintype (SingleSeed w fam ℓ) := by
  cases fam with
  | xor => exact inferInstanceAs (Fintype ((SliceIdx w 1 → Bool) × Bool))
  | shift =>
    have : NeZero (2 ^ (2 * ℓ)) := ⟨pow_ne_zero _ (by norm_num)⟩
    exact inferInstanceAs (Fintype ((SliceIdx w ℓ → ZMod (2 ^ (2 * ℓ))) × ZMod (2 ^ (2 * ℓ))))
  | prime =>
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    exact inferInstanceAs
      (Fintype ((SliceIdx w (max 1 ℓ) → ZMod (smallestPrimeGtPow ℓ)) ×
        ZMod (smallestPrimeGtPow ℓ)))

public instance instNonemptySingleSeed (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ) :
    Nonempty (SingleSeed w fam ℓ) := by
  cases fam with
  | xor => exact ⟨(fun _ => false, false)⟩
  | shift =>
    have : NeZero (2 ^ (2 * ℓ)) := ⟨pow_ne_zero _ (by norm_num)⟩
    exact ⟨(fun _ => 0, 0)⟩
  | prime =>
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    exact ⟨(fun _ => 0, 0)⟩

public instance instFintypeSingleRange (fam : HashFamilyKind) (ℓ : ℕ) :
    Fintype (SingleRange fam ℓ) := by
  cases fam with
  | xor => exact inferInstanceAs (Fintype Bool)
  | shift => exact inferInstanceAs (Fintype (Fin (2 ^ ℓ)))
  | prime =>
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    exact inferInstanceAs (Fintype (ZMod (smallestPrimeGtPow ℓ)))

public instance instDecidableEqSingleRange (fam : HashFamilyKind) (ℓ : ℕ) :
    DecidableEq (SingleRange fam ℓ) := by
  cases fam with
  | xor => exact inferInstanceAs (DecidableEq Bool)
  | shift => exact inferInstanceAs (DecidableEq (Fin (2 ^ ℓ)))
  | prime => exact inferInstanceAs (DecidableEq (ZMod (smallestPrimeGtPow ℓ)))

public instance instNonemptySingleRange (fam : HashFamilyKind) (ℓ : ℕ) :
    Nonempty (SingleRange fam ℓ) := by
  cases fam with
  | xor => exact ⟨false⟩
  | shift => exact ⟨⟨0, Nat.two_pow_pos ℓ⟩⟩
  | prime =>
    unfold SingleRange
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    exact ⟨0⟩

/-- Cardinality of `SingleRange fam ℓ` equals `hashRangeCard fam ℓ`. -/
public theorem card_singleRange (fam : HashFamilyKind) (ℓ : ℕ) :
    Fintype.card (SingleRange fam ℓ) = hashRangeCard fam ℓ := by
  cases fam with
  | xor => exact (Fintype.card_congr (Equiv.refl Bool)).trans Fintype.card_bool
  | shift => exact (Fintype.card_congr (Equiv.refl (Fin (2 ^ ℓ)))).trans (Fintype.card_fin (2 ^ ℓ))
  | prime =>
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    exact (Fintype.card_congr (Equiv.refl (ZMod (smallestPrimeGtPow ℓ)))).trans
      (ZMod.card (smallestPrimeGtPow ℓ))

/-- Evaluation of a single sliced hash function from family `fam` with parameter `ℓ` on a
projection assignment `σ : ProjAssign w`. -/
public def singleHashEval (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ) :
    SingleSeed w fam ℓ → ProjAssign w → SingleRange fam ℓ :=
  match fam with
  | .xor =>
    fun seed σ =>
      xorHash seed (fun idx => (sliceProjAssign w 1 σ idx).val == 1)
  | .shift =>
    fun seed σ =>
      mulShiftHash ℓ (2 * ℓ) ℓ (by omega) seed (sliceProjAssign w ℓ σ)
  | .prime =>
    have : NeZero (smallestPrimeGtPow ℓ) := ⟨smallestPrimeGtPow_ne_zero ℓ⟩
    fun seed σ =>
      mulModPrimeHash (smallestPrimeGtPow ℓ) seed
        (fun idx => ((sliceProjAssign w (max 1 ℓ) σ idx).val : ZMod (smallestPrimeGtPow ℓ)))

/-- Every sliced hash family of `pact` (`ℋ_xor`, `ℋ_shift` with `ℓ > 0`, and `ℋ_prime` for any
`ℓ ≥ 0`) is pairwise independent on `ProjAssign w`. -/
public theorem isPairwiseIndependentHash_singleHashEval (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ)
    (hshift : fam = .shift → 0 < ℓ) :
    IsPairwiseIndependentHash (singleHashEval w fam ℓ) := by
  cases fam with
  | xor =>
    refine (isPairwiseIndependentHash_xorHash (ι := SliceIdx w 1)).comp
      (e := fun σ idx => (sliceProjAssign w 1 σ idx).val == 1) ?_
    intro σ₁ σ₂ h
    apply sliceProjAssign_injective w (by norm_num : 0 < 1)
    funext idx
    have hi := congrFun h idx
    apply Fin.ext
    have h1 := (sliceProjAssign w 1 σ₁ idx).isLt
    have h2 := (sliceProjAssign w 1 σ₂ idx).isLt
    simp only [pow_one] at h1 h2
    have hiff : ((sliceProjAssign w 1 σ₁ idx).val = 1) ↔
        ((sliceProjAssign w 1 σ₂ idx).val = 1) := by
      simpa [beq_iff_eq] using congrArg (· = true) hi
    omega
  | shift =>
    have hℓ : 0 < ℓ := hshift rfl
    exact (isPairwiseIndependentHash_mulShiftHash ℓ (2 * ℓ) ℓ (by omega) (by omega)).comp
      (sliceProjAssign_injective w hℓ)
  | prime =>
    have : Fact (smallestPrimeGtPow ℓ).Prime := ⟨smallestPrimeGtPow_prime ℓ⟩
    have hle : 2 ^ max 1 ℓ ≤ smallestPrimeGtPow ℓ := by
      by_cases h0 : ℓ = 0
      · subst h0; simp [smallestPrimeGtPow_zero]
      · have hmax : max 1 ℓ = ℓ := max_eq_right (Nat.one_le_iff_ne_zero.mpr h0)
        rw [hmax]
        exact (two_pow_lt_smallestPrimeGtPow ℓ).le
    refine (isPairwiseIndependentHash_mulModPrime (smallestPrimeGtPow ℓ)).comp ?_
    intro σ₁ σ₂ h
    apply sliceProjAssign_injective w (by omega : 0 < max 1 ℓ)
    funext idx
    have hi := congrFun h idx
    apply Fin.ext
    have hlt1 : (sliceProjAssign w (max 1 ℓ) σ₁ idx).val < smallestPrimeGtPow ℓ :=
      lt_of_lt_of_le (sliceProjAssign w (max 1 ℓ) σ₁ idx).isLt hle
    have hlt2 : (sliceProjAssign w (max 1 ℓ) σ₂ idx).val < smallestPrimeGtPow ℓ :=
      lt_of_lt_of_le (sliceProjAssign w (max 1 ℓ) σ₂ idx).isLt hle
    have hval := congrArg ZMod.val hi
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

/-- A hash-based constraint `h(x) = α` (`main.tex:365`, `main.tex:492`), consisting of a hash
seed and a randomly chosen target value `α` from the hash range. -/
public abbrev SingleConstraint (w : S → ℕ) (fam : HashFamilyKind) (ℓ : ℕ) : Type _ :=
  SingleSeed w fam ℓ × SingleRange fam ℓ

/-- A projection assignment `σ` satisfies a hash constraint `(seed, α)` iff
`h_seed(σ) = α`. -/
@[expose]
public def SingleConstraint.holds {w : S → ℕ} {fam : HashFamilyKind} {ℓ : ℕ}
    (c : SingleConstraint w fam ℓ) (σ : ProjAssign w) : Prop :=
  singleHashEval w fam ℓ c.1 σ = c.2

omit [DecidableEq S] in
/-- Satisfaction of a single hash constraint `c = (seed, α)` at `σ`. -/
public theorem SingleConstraint.holds_iff {w : S → ℕ} {fam : HashFamilyKind} {ℓ : ℕ}
    (c : SingleConstraint w fam ℓ) (σ : ProjAssign w) :
    c.holds σ ↔ singleHashEval w fam ℓ c.1 σ = c.2 :=
  Iff.rfl

public instance instDecidableSingleConstraintHolds {w : S → ℕ} {fam : HashFamilyKind} {ℓ : ℕ}
    (c : SingleConstraint w fam ℓ) (σ : ProjAssign w) : Decidable (c.holds σ) :=
  inferInstanceAs (Decidable (singleHashEval w fam ℓ c.1 σ = c.2))

end UnifiedHash

end Papers.arxiv_2507_18612
