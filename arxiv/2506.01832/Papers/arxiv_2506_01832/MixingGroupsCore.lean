module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.KWiseIndependent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core combinatorial and representation-theoretic lemmas for mixing-group PRGs

This module provides the foundational lemmas used by `MixingGroups.lean` to prove
`thm_fooling_mixing_groups` (`thm:fooling-mixing-groups`, Sections 2 & 5), as well as the scalar
irreducible-representation characterization `commGroup_irrep_scalar` for finite commutative groups:

* `card_isolated_buckets_ge`, `card_repeat_on_subset_le`, `prob_repeats_ge_le`: sequential
  balls-into-bins repeat-collision bounds for isolated buckets.
* `isKWiseIndependentHash_uniform_sub`: marginal uniformity of `k`-wise independent hashes on
  `s ≤ k` distinct coordinates.
* `foldl_xor_eq`, `foldl_xor_map_flip`, `norm_avg_list_prod_indep_bits_le`: matrix-product decay
  over independent isolated-bucket random bits.
* `dist_pmfXor_restrict_le`: total-variation contraction under independent XOR on any coordinate
  subset `S`.
* `commGroup_irrep_scalar`: every irreducible unitary representation of a finite commutative group
  acts by scalar multiples of the identity.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Sequential collision bounds for isolated buckets -/

/-- Deterministic pigeonhole for balls into bins: if `h : Fin s → Fin B` has `R` repeat indices
(indices `r` with `∃ j < r, h j = h r`), then the number of isolated buckets (buckets hit by
exactly one element of `Fin s`) is at least `s - 2 * R`. -/
theorem card_isolated_buckets_ge {s B : ℕ} (h : Fin s → Fin B) :
    let R := (Finset.univ.filter fun r : Fin s => ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card
    let k1 := (Finset.univ.filter fun b : Fin B =>
      (Finset.univ.filter fun r : Fin s => h r = b).card = 1).card
    s ≤ k1 + 2 * R := by
  classical
  intro R k1
  let hit : Finset (Fin B) := Finset.univ.image h
  let iso : Finset (Fin B) := Finset.univ.filter fun b : Fin B =>
    (Finset.univ.filter fun r : Fin s => h r = b).card = 1
  let multi : Finset (Fin B) := hit.filter fun b : Fin B =>
    2 ≤ (Finset.univ.filter fun r : Fin s => h r = b).card
  have hiso_sub : iso ⊆ hit := by
    intro b hb
    have h1 : (Finset.univ.filter fun r : Fin s => h r = b).card = 1 :=
      (Finset.mem_filter.mp hb).2
    obtain ⟨r, hr⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun r : Fin s => h r = b).card)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
  have hdisj : Disjoint iso multi := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp hb1).2
    have h2 := (Finset.mem_filter.mp hb2).2
    omega
  have hunion : hit = iso ∪ multi := by
    ext b
    simp only [Finset.mem_union, multi, Finset.mem_filter, iso, Finset.mem_univ, true_and]
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨r, _, rfl⟩
      have hpos : 1 ≤ (Finset.univ.filter fun r' : Fin s => h r' = h r).card :=
        Finset.card_pos.mpr ⟨r, by simp⟩
      by_cases h1 : (Finset.univ.filter fun r' : Fin s => h r' = h r).card = 1
      · exact Or.inl h1
      · exact Or.inr ⟨hb, by omega⟩
    · rintro (h1 | ⟨hb, _⟩)
      · exact hiso_sub (by simpa [iso] using h1)
      · exact hb
  have hfirst_card : hit.card + R = s := by
    let firsts : Finset (Fin s) :=
      Finset.univ.filter fun r : Fin s => ¬ ∃ j : Fin s, j.1 < r.1 ∧ h j = h r
    have hcompl : firsts.card + R = s := by
      have hdisjF : Disjoint firsts
          (Finset.univ.filter fun r : Fin s => ∃ j : Fin s, j.1 < r.1 ∧ h j = h r) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
      have hunionF : firsts ∪
          (Finset.univ.filter fun r : Fin s => ∃ j : Fin s, j.1 < r.1 ∧ h j = h r) =
          Finset.univ := by
        ext r; simp only [firsts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _).symm
      calc firsts.card + R
          = (firsts ∪ Finset.univ.filter fun r : Fin s =>
              ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card :=
            (Finset.card_union_of_disjoint hdisjF).symm
        _ = (Finset.univ : Finset (Fin s)).card := by rw [hunionF]
        _ = s := Finset.card_fin s
    have hbij : firsts.card = hit.card := by
      refine Finset.card_bij (fun r _ => h r)
        (fun r _ => Finset.mem_image_of_mem h (Finset.mem_univ r)) ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        push Not at h1 h2
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact h2 r₁ hlt heq
        · exact h1 r₂ hgt heq.symm
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨r0, _, rfl⟩
        let fib := Finset.univ.filter fun r : Fin s => h r = h r0
        have hfib_ne : fib.Nonempty := ⟨r0, by simp [fib]⟩
        let rmin := fib.min' hfib_ne
        have hrmin_mem : rmin ∈ fib := Finset.min'_mem fib hfib_ne
        have hrmin_eq : h rmin = h r0 := (Finset.mem_filter.mp hrmin_mem).2
        refine ⟨rmin, ?_, hrmin_eq⟩
        simp only [firsts, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨j, hjlt, hjeq⟩
        have hjmem : j ∈ fib := by simp [fib, hjeq, hrmin_eq]
        have hle : rmin ≤ j := Finset.min'_le fib j hjmem
        exact not_lt_of_ge hle hjlt
    omega
  have hsum_le : k1 + 2 * multi.card ≤ s := by
    have hpart : s = ∑ b ∈ hit, (Finset.univ.filter fun r : Fin s => h r = b).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := h) (s := Finset.univ) (t := hit)
        (fun r _ => Finset.mem_image_of_mem h (Finset.mem_univ r)))
    rw [hpart, hunion, Finset.sum_union hdisj]
    have h1 : ∑ b ∈ iso, (Finset.univ.filter fun r : Fin s => h r = b).card = k1 := by
      have : ∀ b ∈ iso, (Finset.univ.filter fun r : Fin s => h r = b).card = 1 :=
        fun b hb => (Finset.mem_filter.mp hb).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : 2 * multi.card ≤
        ∑ b ∈ multi, (Finset.univ.filter fun r : Fin s => h r = b).card := by
      calc 2 * multi.card = ∑ _b ∈ multi, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ multi, (Finset.univ.filter fun r : Fin s => h r = b).card :=
            Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
    omega
  have hhit_card : hit.card = k1 + multi.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Sequential repeat probability for uniform functions `Fin s → Fin B`: for any fixed subset
`A : Finset (Fin s)`, the number of functions `h : Fin s → Fin B` such that every `r ∈ A` repeats
some earlier value `h j` (`j < r`) is at most `s ^ A.card * B ^ (s - A.card)`. -/
theorem card_repeat_on_subset_le {s B : ℕ} (A : Finset (Fin s)) :
    (Finset.univ.filter fun h : Fin s → Fin B =>
      ∀ r ∈ A, ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card ≤
      s ^ A.card * B ^ (s - A.card) := by
  classical
  induction s with
  | zero =>
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA; simp
  | succ s ih =>
    let A0 : Finset (Fin s) := Finset.univ.filter fun i : Fin s => i.castSucc ∈ A
    let eSplit : (Fin (s + 1) → Fin B) ≃ (Fin s → Fin B) × Fin B :=
      { toFun := fun h => (fun i => h i.castSucc, h (Fin.last s))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun h => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨h0, b⟩ => by
          apply Prod.ext
          · funext i; simp
          · simp }
    let goodInit : Finset (Fin s → Fin B) :=
      Finset.univ.filter fun h0 : Fin s → Fin B =>
        ∀ r ∈ A0, ∃ j : Fin s, j.1 < r.1 ∧ h0 j = h0 r
    have hih : goodInit.card ≤ s ^ A0.card * B ^ (s - A0.card) := ih A0
    by_cases hlast : Fin.last s ∈ A
    · have hcardA : A.card = A0.card + 1 := by
        have hbij : (A.erase (Fin.last s)).card = A0.card := by
          refine Finset.card_bij (fun r hr => ⟨r.1, by
            have hne := (Finset.mem_erase.mp hr).1
            have hlt := r.2
            have : r.1 ≠ s := fun h => hne (Fin.ext h)
            omega⟩) ?_ ?_ ?_
          · intro r hr
            simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
            have hrA := (Finset.mem_erase.mp hr).2
            convert hrA using 1
            exact Fin.ext rfl
          · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro i hi
            refine ⟨i.castSucc,
              Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, (Finset.mem_filter.mp hi).2⟩, ?_⟩
            ext; rfl
        have := Finset.card_erase_add_one hlast
        omega
      let toSigma : (Fin (s + 1) → Fin B) → Σ _ : Fin s → Fin B, Fin B :=
        fun h => ⟨fun i => h i.castSucc, h (Fin.last s)⟩
      have htoSigma_inj : Function.Injective toSigma := by
        intro h₁ h₂ heq
        apply eSplit.injective
        exact Prod.ext (congrArg Sigma.fst heq)
          (by simpa [eSplit, toSigma] using congrArg Sigma.snd heq)
      have hsub :
          (Finset.univ.filter fun h : Fin (s + 1) → Fin B =>
            ∀ r ∈ A, ∃ j : Fin (s + 1), j.1 < r.1 ∧ h j = h r).image toSigma ⊆
          goodInit.sigma fun h0 => Finset.univ.image h0 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
        have hcond := (Finset.mem_filter.mp hh).2
        rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · simp only [goodInit, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r hr
          rcases hcond r.castSucc (Finset.mem_filter.mp hr).2 with ⟨j, hjlt, hjeq⟩
          refine ⟨⟨j.1, by have := r.2; omega⟩, hjlt, ?_⟩
          simpa [toSigma] using hjeq
        · rcases hcond (Fin.last s) hlast with ⟨j, hjlt, hjeq⟩
          exact Finset.mem_image.mpr
            ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, by simpa [toSigma] using hjeq⟩
      have hcard_le :
          (Finset.univ.filter fun h : Fin (s + 1) → Fin B =>
            ∀ r ∈ A, ∃ j : Fin (s + 1), j.1 < r.1 ∧ h j = h r).card ≤
          ∑ h0 ∈ goodInit, (Finset.univ.image h0).card := by
        rw [← Finset.card_image_of_injective _ htoSigma_inj]
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_sigma])
      calc _ ≤ ∑ _h0 ∈ goodInit, s := hcard_le.trans (Finset.sum_le_sum fun h0 _ =>
              Finset.card_image_le.trans (by simp))
        _ = goodInit.card * s := by simp
        _ ≤ (s ^ A0.card * B ^ (s - A0.card)) * s := Nat.mul_le_mul_right s hih
        _ = s ^ (A0.card + 1) * B ^ (s - A0.card) := by rw [pow_succ]; ring
        _ ≤ (s + 1) ^ A.card * B ^ (s + 1 - A.card) := by
            rw [hcardA]
            have hsub_eq : s + 1 - (A0.card + 1) = s - A0.card := by omega
            rw [hsub_eq]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ s) _)
    · have hcardA : A.card = A0.card := by
        refine Finset.card_bij (fun r hr => ⟨r.1, by
          have hne : r ≠ Fin.last s := fun h => hlast (h ▸ hr)
          have hlt := r.2
          have : r.1 ≠ s := fun h => hne (Fin.ext h)
          omega⟩) ?_ ?_ ?_
        · intro r hr
          simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hr using 1
          exact Fin.ext rfl
        · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro i hi
          exact ⟨i.castSucc, (Finset.mem_filter.mp hi).2, by ext; rfl⟩
      have hsub :
          (Finset.univ.filter fun h : Fin (s + 1) → Fin B =>
            ∀ r ∈ A, ∃ j : Fin (s + 1), j.1 < r.1 ∧ h j = h r).image eSplit ⊆
          goodInit ×ˢ (Finset.univ : Finset (Fin B)) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
        have hcond := (Finset.mem_filter.mp hh).2
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        simp only [goodInit, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r hr
        rcases hcond r.castSucc (Finset.mem_filter.mp hr).2 with ⟨j, hjlt, hjeq⟩
        exact ⟨⟨j.1, by have := r.2; omega⟩, hjlt, by simpa [eSplit] using hjeq⟩
      have hcard_le :
          (Finset.univ.filter fun h : Fin (s + 1) → Fin B =>
            ∀ r ∈ A, ∃ j : Fin (s + 1), j.1 < r.1 ∧ h j = h r).card ≤
          goodInit.card * B := by
        rw [← Finset.card_image_of_injective _ eSplit.injective]
        exact (Finset.card_le_card hsub).trans (by simp [Finset.card_product])
      have hA0_le : A0.card ≤ s := Finset.card_le_univ A0 |>.trans (by simp)
      calc _ ≤ (s ^ A0.card * B ^ (s - A0.card)) * B := hcard_le.trans (Nat.mul_le_mul_right B hih)
        _ = s ^ A0.card * B ^ (s - A0.card + 1) := by rw [pow_succ]; ring
        _ ≤ (s + 1) ^ A.card * B ^ (s + 1 - A.card) := by
            rw [hcardA]
            have hsub_eq : s + 1 - A0.card = s - A0.card + 1 := by omega
            rw [hsub_eq]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ s) _)

/-- For a uniform random function `h : Fin s → Fin B` (`B ≥ 1`), the probability of having at least
`t` repeats is at most `2 ^ s * (s / B) ^ t`. -/
theorem prob_repeats_ge_le {s B t : ℕ} (hB : 0 < B) :
    ((Finset.univ.filter fun h : Fin s → Fin B =>
      t ≤ (Finset.univ.filter fun r : Fin s =>
        ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card).card : ℝ) /
      (B : ℝ) ^ s ≤
      (2 : ℝ) ^ s * ((s : ℝ) / (B : ℝ)) ^ t := by
  classical
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hsub :
      (Finset.univ.filter fun h : Fin s → Fin B =>
        t ≤ (Finset.univ.filter fun r : Fin s => ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card) ⊆
      (Finset.powersetCard t (Finset.univ : Finset (Fin s))).biUnion fun A =>
        Finset.univ.filter fun h : Fin s → Fin B =>
          ∀ r ∈ A, ∃ j : Fin s, j.1 < r.1 ∧ h j = h r := by
    intro h hh
    have hge := (Finset.mem_filter.mp hh).2
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    rw [Finset.mem_biUnion]
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro r hr
    exact (Finset.mem_filter.mp (hAsub hr)).2
  have hcard_nat :
      (Finset.univ.filter fun h : Fin s → Fin B =>
        t ≤ (Finset.univ.filter fun r : Fin s => ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card).card ≤
      s.choose t * (s ^ t * B ^ (s - t)) := by
    calc _ ≤ ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin s)),
            (Finset.univ.filter fun h : Fin s → Fin B =>
              ∀ r ∈ A, ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin s)),
            (s ^ t * B ^ (s - t)) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAc := (Finset.mem_powersetCard.mp hA).2
          simpa [hAc] using card_repeat_on_subset_le (B := B) A
      _ = s.choose t * (s ^ t * B ^ (s - t)) := by simp [Finset.card_powersetCard]
  by_cases hts : t ≤ s
  · have hchoose_le : (s.choose t : ℝ) ≤ (2 : ℝ) ^ s := by
      have h1 : s.choose t ≤ 2 ^ s := by
        have := Nat.sum_range_choose s
        have hmem : t ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
        calc s.choose t ≤ ∑ k ∈ Finset.range (s + 1), s.choose k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ s := this
      exact_mod_cast h1
    have hnat_r :
        ((Finset.univ.filter fun h : Fin s → Fin B =>
          t ≤ (Finset.univ.filter fun r : Fin s =>
            ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card).card : ℝ) ≤
        (s.choose t : ℝ) * ((s : ℝ) ^ t * (B : ℝ) ^ (s - t)) := by exact_mod_cast hcard_nat
    calc _ ≤ ((s.choose t : ℝ) * ((s : ℝ) ^ t * (B : ℝ) ^ (s - t))) / (B : ℝ) ^ s :=
          div_le_div_of_nonneg_right hnat_r (by positivity)
      _ = (s.choose t : ℝ) * ((s : ℝ) / (B : ℝ)) ^ t := by
          have hpow : (B : ℝ) ^ s = (B : ℝ) ^ t * (B : ℝ) ^ (s - t) := by
            rw [← pow_add, Nat.add_sub_of_le hts]
          rw [hpow, div_pow]
          field_simp [hB_pos.ne']
      _ ≤ (2 : ℝ) ^ s * ((s : ℝ) / (B : ℝ)) ^ t := by gcongr
  · have h0 : s.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, zero_mul] at hcard_nat
    have hc0 : (Finset.univ.filter fun h : Fin s → Fin B =>
        t ≤ (Finset.univ.filter fun r : Fin s =>
          ∃ j : Fin s, j.1 < r.1 ∧ h j = h r).card).card = 0 :=
      Nat.eq_zero_of_le_zero hcard_nat
    rw [hc0, Nat.cast_zero, zero_div]
    positivity

/-! ### Hash marginal uniformity, XOR folding, and matrix-product decay -/

/-- Restricting a `k`-wise independent hash family to `s ≤ k` distinct inputs yields the
uniform distribution on `Fin s → Y`. -/
theorem isKWiseIndependentHash_uniform_sub {ι X Y : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] {k s : ℕ} {h : ι → X → Y}
    (hH : IsKWiseIndependentHash k h) (hsk : s ≤ k) (pts : Fin s → X)
    (hinj : Function.Injective pts) :
    (PMF.uniformOfFintype ι).map (fun i a => h i (pts a)) =
      PMF.uniformOfFintype (Fin s → Y) := by
  classical
  have hι_pos : 0 < Fintype.card ι := Fintype.card_pos
  let T : Finset X := Finset.univ.image pts
  have hTcard : #T = s := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hTle : #T ≤ k := hTcard.le.trans hsk
  let eT : Fin s ≃ T := Equiv.ofBijective
    (fun a => ⟨pts a, Finset.mem_image_of_mem pts (Finset.mem_univ a)⟩)
    ⟨fun a₁ a₂ heq => hinj (congrArg Subtype.val heq),
     fun ⟨x, hx⟩ => by
       rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
       exact ⟨a, rfl⟩⟩
  ext v
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Fintype.card_fun, Fintype.card_fin]
  let y : T → Y := fun t => v (eT.symm t)
  have hdens := hH.dens_filter_restrict_eq hTle y
  rw [hTcard] at hdens
  have hfilt : (Finset.univ.filter fun i : ι => v = fun a => h i (pts a)) =
      Finset.univ.filter fun i : ι => T.restrict (h i) = y := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      funext t
      have ha : pts (eT.symm t) = t.1 := congrArg Subtype.val (eT.apply_symm_apply t)
      have := congrFun hv (eT.symm t)
      simpa [Finset.restrict, y, ha] using this.symm
    · intro hy
      funext a
      have ha : (eT a).1 = pts a := rfl
      have he : eT.symm (eT a) = a := eT.symm_apply_apply a
      have := congrFun hy (eT a)
      simpa [Finset.restrict, y, ha, he] using this.symm
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  have hdens_val : ((Finset.univ.filter fun i : ι => T.restrict (h i) = y).card : ℚ≥0) /
      (Fintype.card ι : ℚ≥0) = ((Fintype.card Y : ℚ≥0) ^ s)⁻¹ := by
    simpa [Finset.dens] using hdens
  have hι_q : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hι_pos.ne'
  have hYs_pos : 0 < Fintype.card Y ^ s := by
    cases s with
    | zero => simp
    | succ s' =>
      have hY_pos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨v ⟨0, Nat.succ_pos _⟩⟩
      exact pow_pos hY_pos (s' + 1)
  have hcard_eq : (Finset.univ.filter fun i : ι => T.restrict (h i) = y).card *
      Fintype.card Y ^ s = Fintype.card ι := by
    have hq : ((Finset.univ.filter fun i : ι => T.restrict (h i) = y).card : ℚ≥0) *
        (Fintype.card Y : ℚ≥0) ^ s = (Fintype.card ι : ℚ≥0) := by
      have hYs : (Fintype.card Y : ℚ≥0) ^ s ≠ 0 := by exact_mod_cast hYs_pos.ne'
      rw [div_eq_iff hι_q] at hdens_val
      calc _ = ((Fintype.card Y : ℚ≥0) ^ s)⁻¹ * (Fintype.card ι : ℚ≥0) *
              (Fintype.card Y : ℚ≥0) ^ s := by rw [hdens_val]
        _ = (Fintype.card ι : ℚ≥0) := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hYs, one_mul]
    exact_mod_cast hq
  have hcast : ((Finset.univ.filter fun i : ι => T.restrict (h i) = y).card : ENNReal) *
      ((Fintype.card Y ^ s : ℕ) : ENNReal) = (Fintype.card ι : ENNReal) := by
    exact_mod_cast hcard_eq
  have hne_ι : (Fintype.card ι : ENNReal) ≠ 0 := by positivity
  have htop_ι : (Fintype.card ι : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hne_Y : ((Fintype.card Y ^ s : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast hYs_pos.ne'
  have htop_Y : ((Fintype.card Y ^ s : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_left_inj hne_Y htop_Y, mul_assoc, mul_comm (Fintype.card ι : ENNReal)⁻¹,
    ← mul_assoc, hcast, ENNReal.mul_inv_cancel hne_ι htop_ι, ENNReal.inv_mul_cancel hne_Y htop_Y]

/-- Pulling an initial accumulator out of `List.foldl xor`. -/
theorem foldl_xor_eq (init : Bool) (L : List Bool) :
    L.foldl xor init = xor init (L.foldl xor false) := by
  induction L generalizing init with
  | nil => cases init <;> rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init a), ih (xor false a)]
    cases init <;> cases a <;> cases (t.foldl xor false) <;> rfl

/-- Flipping a single entry of a `Nodup` list flips its XOR fold. -/
theorem foldl_xor_map_flip {α : Type*} (L : List α) (hnd : L.Nodup)
    (f g : α → Bool) (a : α) (ha : a ∈ L)
    (heq : ∀ x ∈ L, x ≠ a → g x = f x) (hflip : g a = !(f a)) :
    (L.map g).foldl xor false = !((L.map f).foldl xor false) := by
  classical
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_xor_eq (xor false (g b)), foldl_xor_eq (xor false (f b))]
    by_cases hba : b = a
    · subst hba
      have hmap : t.map g = t.map f :=
        List.map_congr_left fun x hx =>
          heq x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
      rw [hmap, hflip]
      cases f b <;> cases (t.map f).foldl xor false <;> rfl
    · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
      have hgb : g b = f b := heq b (List.mem_cons_self ..) hba
      have htail := ih hnd.2 hat (fun x hx => heq x (List.mem_cons_of_mem _ hx))
      rw [hgb, htail]
      cases f b <;> cases (t.map f).foldl xor false <;> rfl

/-- Expectation over independent uniform bits `v : Iso → Bool` of a matrix product where each
position `a` either reads a distinct bit `v b` (giving `(I + M a)/2` with `M a ∈ 𝒰_θ(d)`) or is a
constant matrix `C a` with `‖C a‖ ≤ 1`. -/
theorem norm_avg_list_prod_indep_bits_le {α Iso : Type*} [Fintype Iso] [DecidableEq Iso]
    {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (readIdx : α → Option Iso) (c0 : α → Bool)
    (M C : α → Matrix (Fin d) (Fin d) ℂ)
    (hsep : ∀ a, (readIdx a).isSome → UnitarySeparated θ d (M a))
    (hC : ∀ a, readIdx a = none → ‖C a‖ ≤ 1)
    (L : List α) (hnd : L.Nodup)
    (hinj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, ∀ b, readIdx a₁ = some b → readIdx a₂ = some b → a₁ = a₂) :
    ‖∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal •
        (L.map fun a => match readIdx a with
          | some b => if xor (v b) (c0 a) then M a else 1
          | none => C a).prod‖ ≤
      (1 - θ ^ 2 / 8) ^ (L.countP fun a => (readIdx a).isSome) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.countP_nil, pow_zero, ← Finset.sum_smul]
    have hsum : ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    rw [hsum, one_smul]
    exact Matrix.l2_opNorm_one_le
  | cons a tail ih =>
    rw [List.nodup_cons] at hnd
    have htail_ih := ih hnd.2 fun a₁ h1 a₂ h2 b hb1 hb2 =>
      hinj a₁ (List.mem_cons_of_mem _ h1) a₂ (List.mem_cons_of_mem _ h2) b hb1 hb2
    let tailProd (v : Iso → Bool) : Matrix (Fin d) (Fin d) ℂ :=
      (tail.map fun x => match readIdx x with
        | some b => if xor (v b) (c0 x) then M x else 1
        | none => C x).prod
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    cases hra : readIdx a with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hpull :
          ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal • (C a * tailProd v) =
          C a * ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal • tailProd v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => (Matrix.mul_smul _ _ _).symm
      rw [hpull]
      refine (norm_mul_le _ _).trans ?_
      have h1 := mul_le_mul (hC a hra) htail_ih (norm_nonneg _) zero_le_one
      rwa [one_mul] at h1
    | some b =>
      simp only [Option.isSome_some, ↓reduceIte]
      rw [pow_succ]
      let flip : (Iso → Bool) ≃ (Iso → Bool) :=
        { toFun := fun v i => if i = b then !v i else v i
          invFun := fun v i => if i = b then !v i else v i
          left_inv := fun v => by funext i; by_cases h : i = b <;> simp [h]
          right_inv := fun v => by funext i; by_cases h : i = b <;> simp [h] }
      have htail_flip : ∀ v : Iso → Bool, tailProd (flip v) = tailProd v := by
        intro v
        dsimp [tailProd]
        congr 1
        refine List.map_congr_left fun x hx => ?_
        cases hrx : readIdx x with
        | none => rfl
        | some b' =>
          have hne : b' ≠ b := by
            intro hbb; subst hbb
            have heq := hinj a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) b' hra hrx
            exact hnd.1 (heq ▸ hx)
          simp [flip, hne]
      have hsplit :
          ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal •
            ((if xor (v b) (c0 a) then M a else 1) * tailProd v) =
          ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M a)) *
            ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal • tailProd v := by
        have hpair :
            (2 : ℝ) • ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal •
              ((if xor (v b) (c0 a) then M a else 1) * tailProd v) =
            ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal •
              (((1 : Matrix (Fin d) (Fin d) ℂ) + M a) * tailProd v) := by
          rw [two_smul]
          conv_lhs => arg 2; rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hu : (PMF.uniformOfFintype (Iso → Bool) (flip v)).toReal =
              (PMF.uniformOfFintype (Iso → Bool) v).toReal := by
            simp [PMF.uniformOfFintype_apply]
          rw [hu, htail_flip v, ← smul_add, ← add_mul]
          congr 1
          cases hv : v b <;> cases c0 a <;> simp [flip, hv, add_comm]
        rw [Finset.mul_sum]
        have hmul_sum :
            ∑ v : Iso → Bool, ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M a)) *
              ((PMF.uniformOfFintype (Iso → Bool) v).toReal • tailProd v) =
            (2 : ℝ)⁻¹ • ∑ v : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) v).toReal •
              (((1 : Matrix (Fin d) (Fin d) ℂ) + M a) * tailProd v) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ext i j
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Complex.real_smul,
            Finset.mul_sum, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hmul_sum, ← hpair, smul_smul]
        norm_num
      rw [hsplit]
      have hfac : ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M a)‖ ≤ 1 - θ ^ 2 / 8 :=
        opNorm_one_add_unitarySeparated_div_two_le hθ0 hθhalf (hsep a (by simp [hra]))
      have hpos : 0 ≤ 1 - θ ^ 2 / 8 := by nlinarith
      rw [mul_comm _ (1 - θ ^ 2 / 8)]
      exact (norm_mul_le _ _).trans (mul_le_mul hfac htail_ih (norm_nonneg _) hpos)

/-! ### Total-variation contraction under independent XOR -/

/-- XORing a distribution `D1` with any independent distribution `D2` cannot increase its total
variation distance from uniform on any coordinate subset `S`. -/
theorem dist_pmfXor_restrict_le {n : ℕ} (D1 D2 : PMF (BitString n)) (S : Finset (Fin n)) :
    dist ((pmfXor D1 D2).map S.restrict) ((uniformBits n).map S.restrict) ≤
      dist (D1.map S.restrict) ((uniformBits n).map S.restrict) := by
  classical
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
  have hsp_eq : ∀ s0 : S → Bool, (((pmfXor D1 D2).map S.restrict) s0).toReal =
      ∑ z : BitString n, (D2 z).toReal *
        ((D1.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal := by
    intro s0
    rw [pmfXor_eq_bind, PMF.map_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hinner : ∀ x : BitString n,
        (D1 x * (D2.map (bitXor x)).map S.restrict s0).toReal =
        ∑ z : BitString n, (D2 z).toReal *
          if s0 = S.restrict (bitXor x z) then (D1 x).toReal else 0 := by
      intro x
      rw [ENNReal.toReal_mul, PMF.map_comp, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp [mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : s0 = S.restrict (bitXor x z) ↔
        (fun i : S => xor (s0 i) (z i.1)) = S.restrict x := by
      constructor
      · intro h; funext i; have := congrFun h i
        simp only [Finset.restrict, bitXor_apply] at this ⊢
        rw [this]; cases x i.1 <;> cases z i.1 <;> rfl
      · intro h; funext i; have := congrFun h i
        simp only [Finset.restrict, bitXor_apply] at this ⊢
        rw [← this]; cases s0 i <;> cases z i.1 <;> rfl
    by_cases h : s0 = S.restrict (bitXor x z)
    · have h' := hiff.mp h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' := mt hiff.mpr h
      simp only [h', h, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
  have hunif_inv : ∀ (z : BitString n) (s0 : S → Bool),
      (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal =
      (((uniformBits n).map S.restrict) s0).toReal := by
    intro z s0; congr 1
    simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
      tsum_fintype]
    let eXor : BitString n ≃ BitString n :=
      { toFun := fun x => bitXor x z
        invFun := fun x => bitXor x z
        left_inv := fun x => by funext i; dsimp [bitXor_apply]; cases x i <;> cases z i <;> rfl
        right_inv := fun x => by funext i; dsimp [bitXor_apply]; cases x i <;> cases z i <;> rfl }
    refine Fintype.sum_equiv eXor _ _ fun x => ?_
    change (if (fun i : S => xor (s0 i) (z i.1)) = S.restrict x then _ else 0) =
      if s0 = S.restrict (bitXor x z) then _ else 0
    have hiff : (fun i : S => xor (s0 i) (z i.1)) = S.restrict x ↔
        s0 = S.restrict (bitXor x z) := by
      constructor
      · intro h; funext i; have := congrFun h i
        simp only [Finset.restrict, bitXor_apply] at this ⊢
        rw [← this]; cases s0 i <;> cases z i.1 <;> rfl
      · intro h; funext i; have := congrFun h i
        simp only [Finset.restrict, bitXor_apply] at this ⊢
        rw [this]; cases x i.1 <;> cases z i.1 <;> rfl
    by_cases h : (fun i : S => xor (s0 i) (z i.1)) = S.restrict x
    · have h' := hiff.mp h
      simp only [h, ↓reduceIte]
      simp only [h', ↓reduceIte]
    · have h' := mt hiff.mpr h
      simp only [h, h', ↓reduceIte]
  have hsum_le :
      (∑ s0 : S → Bool, |(((pmfXor D1 D2).map S.restrict) s0).toReal -
          (((uniformBits n).map S.restrict) s0).toReal|) ≤
      ∑ s0 : S → Bool, |((D1.map S.restrict) s0).toReal -
          (((uniformBits n).map S.restrict) s0).toReal| := by
    calc ∑ s0 : S → Bool, |(((pmfXor D1 D2).map S.restrict) s0).toReal -
            (((uniformBits n).map S.restrict) s0).toReal|
        = ∑ s0 : S → Bool, |∑ z : BitString n, (D2 z).toReal *
            (((D1.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal -
             (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal)| := by
            refine Finset.sum_congr rfl fun s0 _ => ?_
            rw [hsp_eq s0]
            have h1 : (((uniformBits n).map S.restrict) s0).toReal =
                ∑ z : BitString n, (D2 z).toReal *
                  (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal := by
              simp only [hunif_inv, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
            rw [h1, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ s0 : S → Bool, ∑ z : BitString n, (D2 z).toReal *
            |((D1.map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal -
             (((uniformBits n).map S.restrict) (fun i => xor (s0 i) (z i.1))).toReal| := by
            refine Finset.sum_le_sum fun s0 _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ z : BitString n, (D2 z).toReal *
            ∑ s0 : S → Bool, |((D1.map S.restrict) s0).toReal -
              (((uniformBits n).map S.restrict) s0).toReal| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum]; congr 1
            let eS : (S → Bool) ≃ (S → Bool) :=
              { toFun := fun s0 i => xor (s0 i) (z i.1)
                invFun := fun s0 i => xor (s0 i) (z i.1)
                left_inv := fun s0 => by funext i; dsimp; cases s0 i <;> cases z i.1 <;> rfl
                right_inv := fun s0 => by funext i; dsimp; cases s0 i <;> cases z i.1 <;> rfl }
            exact Fintype.sum_equiv eS _ _ fun _ => rfl
      _ = ∑ s0 : S → Bool, |((D1.map S.restrict) s0).toReal -
            (((uniformBits n).map S.restrict) s0).toReal| := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  linarith

/-! ### Scalar irreducible representations of finite commutative groups -/

/-- Every irreducible unitary representation of a finite commutative group `G` acts by scalar
matrices `χ g • 1` for a unitary character `χ : G →* ℂ` with `(χ g) ^ |G| = 1`. -/
theorem commGroup_irrep_scalar {G : Type*} [CommGroup G] [Fintype G] :
    let _ : TopologicalSpace G := ⊥
    ∀ c : TauCeti.IrrepClass ℂ G,
      ∃ χ : G →* ℂ,
        (∀ g : G, irrepMatrix c.model g =
          χ g • (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ)) ∧
        (∀ g : G, ‖χ g‖ = 1) ∧
        (∀ g : G, χ g ^ Fintype.card G = 1) := by
  intro _ c
  let ρ := c.model.rep
  let V := EuclideanSpace ℂ (Fin c.model.dim)
  have hdim_pos : 0 < c.model.dim := by
    by_contra h0
    have hd0 : c.model.dim = 0 := by omega
    have hsub : Subsingleton V := by
      have : IsEmpty (Fin c.model.dim) := by rw [hd0]; exact Fin.isEmpty
      infer_instance
    obtain ⟨x, y, hxy⟩ := c.model.isIrreducible.nontrivial
    exact hxy (Subsingleton.elim x y)
  have hρ_apply : ∀ (g : G) (w : V),
      ((ρ g w : V) : Fin c.model.dim → ℂ) =
        irrepMatrix c.model g *ᵥ (w : Fin c.model.dim → ℂ) := by
    intro g w
    ext i
    have hmat := LinearMap.toMatrix_mulVec_repr c.model.basis.toBasis c.model.basis.toBasis
      (ρ g).toLinearMap w
    have hi := congrFun hmat i
    have hrepr : ∀ v : V, ⇑(c.model.basis.toBasis.repr v) = v.ofLp := by
      intro v; ext j; rw [c.model.basis_def]; simp
    have hrepr' : ∀ v : V, (c.model.basis.repr v).ofLp = v.ofLp := by
      intro v; rw [c.model.basis_def]; rfl
    simpa [irrepMatrix_apply, ρ, hrepr, hrepr'] using hi.symm
  have hscalar : ∀ g : G, ∃ μ : ℂ, irrepMatrix c.model g = μ • 1 := by
    intro g
    have : Nontrivial V := by
      let i0 : Fin c.model.dim := ⟨0, hdim_pos⟩
      refine ⟨(EuclideanSpace.equiv (Fin c.model.dim) ℂ).symm (Pi.single i0 1), 0, fun h => ?_⟩
      have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin c.model.dim) ℂ) h) i0
      simp at h0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g).toLinearMap
    let K : Submodule ℂ V := Module.End.eigenspace (ρ g).toLinearMap μ
    have hK_ne_bot : K ≠ ⊥ := hμ
    have hK_inv : ∀ x : G, ∀ w ∈ K, ρ x w ∈ K := by
      intro x w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have hcomm : g * x = x * g := mul_comm g x
      calc (ρ g).toLinearMap (ρ x w) = ρ (g * x) w := by rw [map_mul]; rfl
        _ = ρ (x * g) w := by rw [hcomm]
        _ = ρ x ((ρ g).toLinearMap w) := by rw [map_mul]; rfl
        _ = ρ x (μ • w) := by rw [hw]
        _ = μ • (ρ x w) := map_smul (ρ x) μ w
    let subK : Subrepresentation c.model.rep.toRepresentation :=
      { toSubmodule := K
        apply_mem_toSubmodule := fun x w hw => hK_inv x w hw }
    have hsub_ne_bot : subK ≠ ⊥ := fun h => hK_ne_bot (congrArg Subrepresentation.toSubmodule h)
    have : IsSimpleOrder (Subrepresentation c.model.rep.toRepresentation) :=
      c.model.isIrreducible
    have hK_top : K = ⊤ :=
      congrArg Subrepresentation.toSubmodule
        ((IsSimpleOrder.eq_bot_or_eq_top subK).resolve_left hsub_ne_bot)
    refine ⟨μ, ?_⟩
    ext i j
    let ej : V := (EuclideanSpace.equiv (Fin c.model.dim) ℂ).symm
      (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
    have hej : ej ∈ K := hK_top ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hej
    have h1 := congrFun (hρ_apply g ej) i
    have h2 : ((ρ g ej : V) : Fin c.model.dim → ℂ) i =
        μ * (Pi.single (M := fun _ => ℂ) j (1 : ℂ) i) := by
      exact congrFun (congrArg (EuclideanSpace.equiv (Fin c.model.dim) ℂ) hej) i
    rw [h2] at h1
    have hmv : (irrepMatrix c.model g *ᵥ Pi.single (M := fun _ => ℂ) j (1 : ℂ)) i =
        irrepMatrix c.model g i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [show (ej : Fin c.model.dim → ℂ) = Pi.single (M := fun _ => ℂ) j 1 by rfl, hmv] at h1
    rw [← h1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply]
  let i0 : Fin c.model.dim := ⟨0, hdim_pos⟩
  let χFun : G → ℂ := fun g => irrepMatrix c.model g i0 i0
  have hχ_mat : ∀ g : G, irrepMatrix c.model g = χFun g • 1 := by
    intro g
    obtain ⟨μ, hμ⟩ := hscalar g
    have hμ_eq : χFun g = μ := by simp [χFun, hμ]
    rwa [hμ_eq]
  have hχ_one : χFun 1 = 1 := by
    have h1 : irrepMatrix c.model 1 = 1 := map_one (irrepMatrix c.model)
    simp [χFun, h1]
  have hχ_mul : ∀ g₁ g₂ : G, χFun (g₁ * g₂) = χFun g₁ * χFun g₂ := by
    intro g₁ g₂
    have hmul : irrepMatrix c.model (g₁ * g₂) =
        irrepMatrix c.model g₁ * irrepMatrix c.model g₂ := map_mul (irrepMatrix c.model) g₁ g₂
    have h2 := congrFun (congrFun hmul i0) i0
    rw [hχ_mat g₁, hχ_mat g₂, smul_mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h2
    exact h2
  let χ : G →* ℂ := { toFun := χFun, map_one' := hχ_one, map_mul' := hχ_mul }
  refine ⟨χ, hχ_mat, ?_, ?_⟩
  · intro g
    have hu := irrepMatrix_mem_unitaryGroup c.model g
    rw [Matrix.mem_unitaryGroup_iff] at hu
    have hdiag := congrFun (congrFun hu i0) i0
    rw [hχ_mat g, Matrix.mul_apply] at hdiag
    have hstar : star (χ g • (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ)) =
        starRingEnd ℂ (χ g) • 1 := by
      ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    change ∑ j, (χ g • (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ)) i0 j *
        (star (χ g • (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ))) j i0 = 1 at hdiag
    rw [hstar] at hdiag
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdiag
    have hnorm2 : ‖χ g‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdiag
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (χ g)]
  · intro g
    rw [← map_pow, pow_card_eq_one, map_one]

/-- Elementary bound `y ≤ 2 ^ (2 * ⌈log y⌉₊)` for `y ≥ 1`. -/
theorem le_two_pow_two_mul_ceil_log_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    y ≤ (2 : ℝ) ^ (2 * Nat.ceil (Real.log y)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlog_le : Real.log y ≤ (Nat.ceil (Real.log y) : ℝ) := Nat.le_ceil _
  have hexp_le : y ≤ Real.exp (Nat.ceil (Real.log y) : ℝ) := by
    calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
      _ ≤ Real.exp (Nat.ceil (Real.log y) : ℝ) := Real.exp_le_exp.mpr hlog_le
  have he_le4 : Real.exp 1 ≤ (4 : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  calc y ≤ Real.exp (Nat.ceil (Real.log y) : ℝ) := hexp_le
    _ = (Real.exp 1) ^ Nat.ceil (Real.log y) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ) ^ Nat.ceil (Real.log y) := pow_le_pow_left₀ (by positivity) he_le4 _
    _ = (2 : ℝ) ^ (2 * Nat.ceil (Real.log y)) := by rw [pow_mul]; norm_num

/-- Arithmetic seed-length bound for the mixing-group PRG construction in
`thm_fooling_mixing_groups`. -/
theorem mixing_prg_seed_bound {m n : ℕ} {ε' : ℝ}
    (hm_pos : 0 < m) (hε'_pos : 0 < ε') (hε'_le1 : ε' ≤ 1) :
    let decConst : ℕ := 8 * m ^ 2
    let logM : ℕ := Nat.clog 2 (m + 2) + 1
    let c_G : ℕ := 2 ^ 38 * decConst * (logM + 20) ^ 2
    let L_n : ℕ := Nat.clog 2 (n + 2)
    let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
    let ε_rep : ℝ := ε' / (4 * Real.sqrt (m : ℝ))
    let baseL : ℕ := L_ε + logM + 10
    let ℓ : ℕ := 64 * decConst * baseL
    let d_sm : ℕ := max 1 (Nat.clog 2 (n + 1))
    let r_sm : ℕ := max 1 ((ℓ + 1) / 2 + Nat.clog 2 (ℓ * d_sm + 1) +
        Nat.clog 2 (Nat.ceil (1 / (ε_rep / 4)) + 1) + 1)
    let m_mom : ℕ := ℓ / 64
    let k_sel : ℕ := 2 * m_mom
    let d_sel : ℕ := max L_n (max 1 (Nat.clog 2 (n + 1)))
    let b_bkt : ℕ := Nat.clog 2 (ℓ + 2) + 30
    let B_cnt : ℕ := 2 ^ b_bkt
    let k_bkt : ℕ := min (3 * ℓ) n
    let d_bkt : ℕ := max b_bkt (max 1 (Nat.clog 2 (n + 1)))
    2 * r_sm + k_sel * d_sel + k_bkt * d_bkt + L_n * B_cnt ≤
      c_G * (L_n + L_ε + 1) * (L_ε + 1) := by
  intro decConst logM c_G L_n L_ε ε_rep baseL ℓ d_sm r_sm m_mom k_sel d_sel b_bkt B_cnt k_bkt d_bkt
  have hdec_pos : 0 < decConst := by dsimp [decConst]; positivity
  have hL_n_ge : 1 ≤ L_n := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hB_le : B_cnt ≤ 2 ^ 31 * (ℓ + 2) := by
    dsimp [B_cnt, b_bkt]
    rw [pow_add]
    have hclog : 2 ^ Nat.clog 2 (ℓ + 2) ≤ 2 * (ℓ + 2) := by
      have h1 : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hlt : 2 ^ (Nat.clog 2 (ℓ + 2) - 1) < ℓ + 2 := by
        by_contra hge
        have hle : ℓ + 2 ≤ 2 ^ (Nat.clog 2 (ℓ + 2) - 1) := Nat.le_of_not_lt hge
        have hcl : Nat.clog 2 (ℓ + 2) ≤ Nat.clog 2 (ℓ + 2) - 1 :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
        omega
      have hpow : 2 ^ Nat.clog 2 (ℓ + 2) = 2 * 2 ^ (Nat.clog 2 (ℓ + 2) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
      omega
    calc 2 ^ Nat.clog 2 (ℓ + 2) * 2 ^ 30 ≤ (2 * (ℓ + 2)) * 2 ^ 30 := Nat.mul_le_mul_right _ hclog
      _ = 2 ^ 31 * (ℓ + 2) := by ring
  have hd_sel_le : d_sel ≤ L_n := by
    dsimp [d_sel, L_n]
    exact max_le le_rfl (max_le hL_n_ge (Nat.clog_mono_right 2 (by omega)))
  have hinv_er : Nat.clog 2 (Nat.ceil (1 / (ε_rep / 4)) + 1) ≤ 2 * L_ε + logM + 8 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hge1 : 1 ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le1
    have hinv_ε : 1 / ε' ≤ (2 : ℝ) ^ (2 * L_ε) :=
      le_two_pow_two_mul_ceil_log_of_one_le hge1
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
        have h1 : m + 2 ≤ 2 ^ (Nat.clog 2 (m + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
        have h2 : 2 ^ (Nat.clog 2 (m + 2)) ≤ 2 ^ logM :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
        push_cast at h3; linarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [sq]; exact le_mul_of_one_le_left (by positivity) hm1⟩
      exact hsq.trans hm_le
    have h1 : 1 / (ε_rep / 4) ≤ (2 : ℝ) ^ (2 * L_ε + logM + 4) := by
      have hrew : 1 / (ε_rep / 4) = 16 * Real.sqrt (m : ℝ) * (1 / ε') := by
        dsimp [ε_rep]; field_simp; ring
      rw [hrew]
      have hpow : (2 : ℝ) ^ (2 * L_ε + logM + 4) =
          16 * (2 : ℝ) ^ logM * (2 : ℝ) ^ (2 * L_ε) := by
        simp only [pow_add]; norm_num; ring
      rw [hpow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_m (by norm_num)) hinv_ε
        (by positivity) (by positivity)
    have hceil : Nat.ceil (1 / (ε_rep / 4)) ≤ 2 ^ (2 * L_ε + logM + 4) := by
      rw [Nat.ceil_le]; exact_mod_cast h1
    have hpow1 : 1 ≤ 2 ^ (2 * L_ε + logM + 4) := Nat.one_le_pow _ 2 (by decide)
    calc Nat.ceil (1 / (ε_rep / 4)) + 1
        ≤ 2 ^ (2 * L_ε + logM + 4) + 2 ^ (2 * L_ε + logM + 4) := by omega
      _ = 2 ^ (2 * L_ε + logM + 5) := by ring
      _ ≤ 2 ^ (2 * L_ε + logM + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog_kd : Nat.clog 2 (ℓ * d_sm + 1) ≤ ℓ + L_n + 4 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hd_le : d_sm ≤ L_n + 1 := by
      dsimp [d_sm, L_n]
      have : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
      omega
    have hℓp : ℓ + 1 ≤ 2 ^ (ℓ + 1) := by have := Nat.lt_two_pow_self (n := ℓ + 1); omega
    have hLp : L_n + 2 ≤ 2 ^ (L_n + 2) := by have := Nat.lt_two_pow_self (n := L_n + 2); omega
    have hmul_le : ℓ * d_sm + 1 ≤ (ℓ + 1) * (L_n + 2) := by
      have ha : ℓ * d_sm ≤ ℓ * (L_n + 1) := Nat.mul_le_mul_left ℓ hd_le
      have hb : (ℓ + 1) * (L_n + 2) = ℓ * (L_n + 1) + ℓ + L_n + 2 := by ring
      omega
    calc ℓ * d_sm + 1 ≤ (ℓ + 1) * (L_n + 2) := hmul_le
      _ ≤ 2 ^ (ℓ + 1) * 2 ^ (L_n + 2) := Nat.mul_le_mul hℓp hLp
      _ = 2 ^ (ℓ + L_n + 3) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (ℓ + L_n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hr_sm_le : r_sm ≤ 2 * ℓ + L_n + 2 * L_ε + logM + 16 := by
    dsimp [r_sm]; omega
  have hbase_le : baseL ≤ (logM + 10) * (L_ε + 1) := by
    dsimp [baseL]
    have h1 : (logM + 10) * (L_ε + 1) = (logM + 10) * L_ε + logM + 10 := by ring
    have h2 : L_ε ≤ (logM + 10) * L_ε := Nat.le_mul_of_pos_left L_ε (by omega)
    omega
  have hℓ_prod : ℓ ≤ 64 * decConst * (logM + 10) * (L_ε + 1) := by
    calc ℓ = 64 * decConst * baseL := rfl
      _ ≤ 64 * decConst * ((logM + 10) * (L_ε + 1)) := Nat.mul_le_mul_left _ hbase_le
      _ = 64 * decConst * (logM + 10) * (L_ε + 1) := by ring
  have hb_bkt_sharp : b_bkt ≤ L_ε + 3 * logM + 48 := by
    dsimp [b_bkt]
    have hclog_le : Nat.clog 2 (ℓ + 2) ≤ L_ε + 3 * logM + 18 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have hm_pow : m ≤ 2 ^ logM := by
        have h1 := Nat.le_pow_clog (by decide : 1 < 2) (m + 2)
        have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ logM :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      have hdec_pow : decConst ≤ 2 ^ (2 * logM + 3) := by
        dsimp [decConst]
        have hsq : m ^ 2 ≤ (2 ^ logM) ^ 2 := Nat.pow_le_pow_left hm_pow 2
        calc 8 * m ^ 2 ≤ 8 * (2 ^ logM) ^ 2 := Nat.mul_le_mul_left 8 hsq
          _ = 2 ^ (2 * logM + 3) := by
              rw [← pow_mul, mul_comm logM 2, pow_add]; norm_num; ring
      have hbase_pow : baseL + 1 ≤ 2 ^ (L_ε + logM + 5) := by
        dsimp [baseL]
        have hpow32 : 32 * 2 ^ (L_ε + logM) = 2 ^ (L_ε + logM + 5) := by
          rw [pow_add]; ring
        have hge : L_ε + logM + 1 ≤ 2 ^ (L_ε + logM) := by
          have := Nat.lt_two_pow_self (n := L_ε + logM); omega
        omega
      have hℓ2 : ℓ + 2 ≤ 2 ^ 6 * decConst * (baseL + 1) := by
        dsimp [ℓ]
        have hrew : 64 * decConst * (baseL + 1) =
            64 * decConst * baseL + 64 * decConst := by ring
        rw [hrew]
        omega
      calc ℓ + 2 ≤ 2 ^ 6 * 2 ^ (2 * logM + 3) * 2 ^ (L_ε + logM + 5) :=
            hℓ2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdec_pow) hbase_pow)
        _ = 2 ^ (L_ε + 3 * logM + 14) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ (L_ε + 3 * logM + 18) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd_bkt_sharp : d_bkt ≤ L_n + L_ε + 3 * logM + 48 := by
    dsimp [d_bkt, L_n]
    have h1 : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    omega
  have hk_bkt_le : k_bkt ≤ 3 * ℓ := min_le_left _ _
  -- Bound each of the 4 additive terms cleanly by `A * P`.
  let P : ℕ := decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)
  have hP_ge1 : 1 ≤ decConst * (logM + 20) ^ 2 := Nat.mul_pos hdec_pos (by positivity)
  have hℓ_P : ℓ ≤ 64 * decConst * (logM + 20) * (L_ε + 1) := by
    calc ℓ ≤ 64 * decConst * (logM + 10) * (L_ε + 1) := hℓ_prod
      _ ≤ 64 * decConst * (logM + 20) * (L_ε + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hterm1 : 2 * r_sm ≤ 1000 * P := by
    have h1 : 2 * r_sm ≤ 4 * ℓ + 2 * L_n + 4 * L_ε + 2 * logM + 32 := by omega
    have h2 : 4 * ℓ ≤ 256 * P := by
      calc 4 * ℓ ≤ 4 * (64 * decConst * (logM + 20) * (L_ε + 1)) := Nat.mul_le_mul_left 4 hℓ_P
        _ ≤ 256 * (decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)) := by
            have : (logM + 20) ≤ (logM + 20) ^ 2 := Nat.le_self_pow (by decide) _
            have h3 : (logM + 20) * 1 ≤ (logM + 20) ^ 2 * (L_n + L_ε + 1) :=
              Nat.mul_le_mul this (by omega)
            calc 4 * (64 * decConst * (logM + 20) * (L_ε + 1))
                = 256 * decConst * ((logM + 20) * 1) * (L_ε + 1) := by ring
              _ ≤ 256 * decConst * ((logM + 20) ^ 2 * (L_n + L_ε + 1)) * (L_ε + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
              _ = 256 * (decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)) := by ring
    have h3 : 2 * L_n + 4 * L_ε + 2 * logM + 32 ≤ 100 * P := by
      have ha : 2 * L_n + 4 * L_ε + 2 * logM + 32 ≤ 4 * (logM + 20) * (L_n + L_ε + 1) := by
        have hrew : 4 * (logM + 20) * (L_n + L_ε + 1) =
            4 * logM * L_n + 4 * logM * L_ε + 4 * logM + 80 * L_n + 80 * L_ε + 80 := by ring
        omega
      have hb : 4 * (logM + 20) * (L_n + L_ε + 1) ≤
          100 * (decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)) := by
        have hsq : logM + 20 ≤ (logM + 20) ^ 2 := Nat.le_self_pow (by decide) _
        have h1d : 1 ≤ decConst := hdec_pos
        have h1e : 1 ≤ L_ε + 1 := Nat.succ_pos _
        calc 4 * (logM + 20) * (L_n + L_ε + 1)
            = 4 * (1 * (logM + 20) * (L_n + L_ε + 1) * 1) := by ring
          _ ≤ 100 * (decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)) :=
              Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul h1d hsq) le_rfl) h1e)
      exact ha.trans hb
    omega
  have hterm2 : k_sel * d_sel ≤ 1000 * P := by
    have h2 : k_sel * d_sel ≤ ℓ * L_n := by
      have : k_sel ≤ ℓ := by dsimp [k_sel, m_mom]; omega
      exact Nat.mul_le_mul this hd_sel_le
    calc k_sel * d_sel ≤ ℓ * L_n := h2
      _ ≤ (64 * decConst * (logM + 20) * (L_ε + 1)) * (L_n + L_ε + 1) :=
          Nat.mul_le_mul hℓ_P (by omega)
      _ ≤ 1000 * P := by
          have hsq : logM + 20 ≤ (logM + 20) ^ 2 := Nat.le_self_pow (by decide) _
          calc (64 * decConst * (logM + 20) * (L_ε + 1)) * (L_n + L_ε + 1)
              = 64 * (decConst * (logM + 20) * (L_n + L_ε + 1) * (L_ε + 1)) := by ring
            _ ≤ 1000 * (decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1)) :=
                Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ hsq)))
  have hterm3 : k_bkt * d_bkt ≤ 1000 * P := by
    have hfac : L_n + L_ε + 3 * logM + 48 ≤ 3 * (logM + 20) * (L_n + L_ε + 1) := by
      have hrew : 3 * (logM + 20) * (L_n + L_ε + 1) =
          3 * logM * L_n + 3 * logM * L_ε + 3 * logM + 60 * L_n + 60 * L_ε + 60 := by ring
      omega
    calc k_bkt * d_bkt ≤ 3 * ℓ * (L_n + L_ε + 3 * logM + 48) :=
          Nat.mul_le_mul hk_bkt_le hd_bkt_sharp
      _ ≤ 3 * (64 * decConst * (logM + 20) * (L_ε + 1)) * (3 * (logM + 20) * (L_n + L_ε + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hℓ_P) hfac
      _ = 576 * P := by dsimp [P]; ring
      _ ≤ 1000 * P := Nat.mul_le_mul_right P (by omega)
  have hterm4 : L_n * B_cnt ≤ 2 ^ 31 * 66 * P := by
    have hℓ2 : ℓ + 2 ≤ 66 * decConst * (logM + 20) ^ 2 * (L_ε + 1) := by
      have hsq : logM + 20 ≤ (logM + 20) ^ 2 := Nat.le_self_pow (by decide) _
      have h1 : ℓ ≤ 64 * decConst * (logM + 20) ^ 2 * (L_ε + 1) :=
        hℓ_P.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq))
      have h2 : 2 ≤ 2 * (decConst * (logM + 20) ^ 2 * (L_ε + 1)) := by
        have : 1 ≤ decConst * (logM + 20) ^ 2 * (L_ε + 1) :=
          Nat.mul_pos hP_ge1 (Nat.succ_pos _)
        omega
      calc ℓ + 2 ≤ 64 * decConst * (logM + 20) ^ 2 * (L_ε + 1) +
            2 * (decConst * (logM + 20) ^ 2 * (L_ε + 1)) := Nat.add_le_add h1 h2
        _ = 66 * decConst * (logM + 20) ^ 2 * (L_ε + 1) := by ring
    calc L_n * B_cnt ≤ (L_n + L_ε + 1) * (2 ^ 31 * (ℓ + 2)) :=
          Nat.mul_le_mul (by omega) hB_le
      _ ≤ (L_n + L_ε + 1) * (2 ^ 31 * (66 * decConst * (logM + 20) ^ 2 * (L_ε + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hℓ2)
      _ = 2 ^ 31 * 66 * P := by dsimp [P]; ring
  have htot : 2 * r_sm + k_sel * d_sel + k_bkt * d_bkt + L_n * B_cnt ≤
      (1000 + 1000 + 1000 + 2 ^ 31 * 66) * P := by
    calc 2 * r_sm + k_sel * d_sel + k_bkt * d_bkt + L_n * B_cnt
        ≤ 1000 * P + 1000 * P + 1000 * P + 2 ^ 31 * 66 * P :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3) hterm4
      _ = (1000 + 1000 + 1000 + 2 ^ 31 * 66) * P := by ring
  have hc_ge : 1000 + 1000 + 1000 + 2 ^ 31 * 66 ≤ 2 ^ 38 := by norm_num
  calc 2 * r_sm + k_sel * d_sel + k_bkt * d_bkt + L_n * B_cnt
      ≤ (1000 + 1000 + 1000 + 2 ^ 31 * 66) * P := htot
    _ ≤ 2 ^ 38 * P := Nat.mul_le_mul_right P hc_ge
    _ = c_G * (L_n + L_ε + 1) * (L_ε + 1) := by dsimp [c_G, P]; ring

end Papers.arxiv_2506_01832
