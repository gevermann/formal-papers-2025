module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_01058.BlockConj

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting Sylow Double Cosets and the Inclusion-Exclusion Formula

This module formalizes the double-coset size-counting functions (`f(a; k)` and `Z`) and the exact
inclusion-exclusion formula in `S_{pk}` (`p` prime,
`k < p`), via affine-block bijections on subsets of `blockConjSet`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `doubleCosetCountFor`, `doubleCosetCount`, `totalDoubleCosetCount`,
  `doubleCosetCountFor_sylow_eq`, `totalDoubleCosetCount_sylow_eq`,
  `card_filter_doubleCosetSizeLog_eq`, `doubleCosetCount_eq_zero_of_not_mem_Icc`,
  `totalDoubleCosetCount_eq_sum_Icc`.
* `numCosetsTerm`, `pow_mul_doubleCosetCount_eq_sum`, `doubleCosetCount_eq_numCosets`,
  `sylow_doubleCosetCount_eq_numCosets`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{thrm:formula}`, `\label{eq:numcosets}`: `numCosetsTerm`,
  `pow_mul_doubleCosetCount_eq_sum`, `doubleCosetCount_eq_numCosets`,
  `sylow_doubleCosetCount_eq_numCosets`.
* Section 1.1.1 / Section 2.2: `doubleCosetCount`, `totalDoubleCosetCount`,
  `totalDoubleCosetCount_eq_sum_Icc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Counting double cosets by size and Sylow invariance -/

section DoubleCosetCountBasic

variable (p k : ℕ)

/-- Number of `H`-double cosets in `Equiv.Perm (Fin (p * k))` whose cardinality equals `p ^ a`. -/
@[expose] noncomputable def doubleCosetCountFor
    (H : Subgroup (Equiv.Perm (Fin (p * k)))) (a : ℕ) : ℕ :=
  Nat.card { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _) //
    Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p ^ a }

theorem doubleCosetCountFor_def (H : Subgroup (Equiv.Perm (Fin (p * k)))) (a : ℕ) :
    doubleCosetCountFor p k H a =
      Nat.card { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _) //
        Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p ^ a } := rfl

/-- Canonical number `f(a; k)` of `sylowBlockSubgroup p k`-double cosets of size `p ^ a`. -/
@[expose] noncomputable def doubleCosetCount (a : ℕ) : ℕ :=
  doubleCosetCountFor p k (sylowBlockSubgroup p k) a

theorem doubleCosetCount_def (a : ℕ) :
    doubleCosetCount p k a = doubleCosetCountFor p k (sylowBlockSubgroup p k) a := rfl

/-- Total number `Z` of `H`-double cosets in `Equiv.Perm (Fin (p * k))`. -/
@[expose] noncomputable def totalDoubleCosetCount
    (H : Subgroup (Equiv.Perm (Fin (p * k)))) : ℕ :=
  Nat.card (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _))

theorem totalDoubleCosetCount_def (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    totalDoubleCosetCount p k H =
      Nat.card (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _)) := rfl

/-- Total number of `H`-double cosets is strictly positive. -/
theorem totalDoubleCosetCount_pos (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    0 < totalDoubleCosetCount p k H := by
  rw [totalDoubleCosetCount_def]
  have : Nonempty
      (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _)) :=
    ⟨DoubleCoset.mk H H 1⟩
  exact Nat.card_pos

/-- Every Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * k))` (`p` prime, `k < p`) has the same
double-coset counts `f(a; k)` as `sylowBlockSubgroup p k`. -/
theorem doubleCosetCountFor_sylow_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (a : ℕ) :
    doubleCosetCountFor p k (P : Subgroup (Equiv.Perm (Fin (p * k)))) a =
      doubleCosetCount p k a := by
  obtain ⟨g, hg⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq (sylowBlock p k hk) P
  let H := sylowBlockSubgroup p k
  have hP : (P : Subgroup (Equiv.Perm (Fin (p * k)))) = MulAut.conj g • H := by
    rw [← hg]
    rfl
  rw [hP, doubleCosetCountFor_def, doubleCosetCount_def, doubleCosetCountFor_def]
  refine (Nat.card_congr ?_).symm
  exact (conjDoubleCosetQuotientEquiv H g).subtypeEquiv fun q ↦ by
    rw [card_quotToDoubleCoset_conj]

/-- Total number of `P`-double cosets is invariant over Sylow `p`-subgroups when `k < p`. -/
theorem totalDoubleCosetCount_sylow_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    totalDoubleCosetCount p k (P : Subgroup (Equiv.Perm (Fin (p * k)))) =
      totalDoubleCosetCount p k (sylowBlockSubgroup p k) := by
  obtain ⟨g, hg⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq (sylowBlock p k hk) P
  have hP : (P : Subgroup (Equiv.Perm (Fin (p * k)))) = MulAut.conj g • sylowBlockSubgroup p k := by
    rw [← hg]
    rfl
  rw [totalDoubleCosetCount_def, totalDoubleCosetCount_def, hP]
  exact (Nat.card_congr (conjDoubleCosetQuotientEquiv (sylowBlockSubgroup p k) g)).symm

private lemma card_sigma_const_finite {α : Type*} [Finite α] (β : α → Type*)
    [∀ a, Finite (β a)] (c : ℕ) (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a, β a) = c * Nat.card α := by
  let fα : Fintype α := Fintype.ofFinite α
  rw [@Nat.card_sigma _ _ fα _, @Nat.card_eq_fintype_card _ fα]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma card_sigma_sum_finite {α : Type*} (s : Finset α) (β : α → Type*)
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : ↥s, β a.1) = ∑ a ∈ s, Nat.card (β a) := by
  rw [Nat.card_sigma]
  exact Finset.sum_coe_sort s fun a ↦ Nat.card (β a)

private lemma natCard_quotToDoubleCoset_mk_sylow [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    Nat.card (DoubleCoset.quotToDoubleCoset (sylowBlockSubgroup p k) (sylowBlockSubgroup p k)
      (DoubleCoset.mk (sylowBlockSubgroup p k) (sylowBlockSubgroup p k) σ)) =
      p ^ doubleCosetSizeLog p k σ := by
  rw [PaperLib.DoubleCoset.quotToDoubleCoset_mk, card_doubleCoset_sylowBlockSubgroup]

/-- Number of permutations `τ` with `doubleCosetSizeLog p k τ = a` equals `p ^ a * f(a; k)`. -/
theorem card_filter_doubleCosetSizeLog_eq [hp : Fact p.Prime] (a : ℕ) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k τ = a).card = p ^ a * doubleCosetCount p k a := by
  classical
  let H := sylowBlockSubgroup p k
  let S := { τ : Equiv.Perm (Fin (p * k)) // doubleCosetSizeLog p k τ = a }
  let Q := { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _) //
    Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p ^ a }
  let f : S → Q := fun τ ↦
    ⟨DoubleCoset.mk H H τ.1, by rw [natCard_quotToDoubleCoset_mk_sylow, τ.2]⟩
  have hS : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k τ = a).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfib : ∀ q : Q, Nat.card { τ : S // f τ = q } = p ^ a := by
    intro q
    have he : { τ : S // f τ = q } ≃ DoubleCoset.quotToDoubleCoset H H q.1 :=
      { toFun := fun τ ↦ ⟨τ.1.1, (DoubleCoset.mem_quotToDoubleCoset_iff q.1 τ.1.1).mpr
          (congrArg Subtype.val τ.2)⟩
        invFun := fun y ↦
          have hmk : DoubleCoset.mk H H y.1 = q.1 :=
            (DoubleCoset.mem_quotToDoubleCoset_iff q.1 y.1).mp y.2
          have hpow : p ^ doubleCosetSizeLog p k y.1 = p ^ a := by
            rw [← natCard_quotToDoubleCoset_mk_sylow, hmk, q.2]
          ⟨⟨y.1, Nat.pow_right_injective hp.out.two_le hpow⟩, Subtype.ext hmk⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr he, q.2]
  rw [hS, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), card_sigma_const_finite _ (p ^ a) hfib,
    doubleCosetCount_def, doubleCosetCountFor_def]

/-- `doubleCosetCount p k a = 0` outside `[k, 2 * k]`. -/
theorem doubleCosetCount_eq_zero_of_not_mem_Icc [hp : Fact p.Prime] {a : ℕ}
    (ha : ¬ (k ≤ a ∧ a ≤ 2 * k)) : doubleCosetCount p k a = 0 := by
  have hfil : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k τ = a).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hT
    exact ha (hT ▸ doubleCosetSizeLog_mem_Icc p k τ)
  rw [card_filter_doubleCosetSizeLog_eq] at hfil
  exact (mul_eq_zero.mp hfil).resolve_left (pow_ne_zero a hp.out.ne_zero)

/-- Total number of `sylowBlockSubgroup p k`-double cosets equals `∑ a ∈ Icc k (2 * k), f(a; k)`.
-/
theorem totalDoubleCosetCount_eq_sum_Icc [hp : Fact p.Prime] :
    totalDoubleCosetCount p k (sylowBlockSubgroup p k) =
      ∑ a ∈ Finset.Icc k (2 * k), doubleCosetCount p k a := by
  let H := sylowBlockSubgroup p k
  let Q := DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * k)))) (H : Set _)
  let g : Q → ↥(Finset.Icc k (2 * k)) := fun q ↦
    ⟨Nat.log p (Nat.card (DoubleCoset.quotToDoubleCoset H H q)), by
      induction q using Quotient.inductionOn with
      | _ σ =>
        change Nat.log p (Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ))) ∈
          Finset.Icc k (2 * k)
        rw [natCard_quotToDoubleCoset_mk_sylow, Nat.log_pow hp.out.one_lt, Finset.mem_Icc]
        exact doubleCosetSizeLog_mem_Icc p k σ⟩
  have hfib : ∀ a : ↥(Finset.Icc k (2 * k)),
      { q : Q // g q = a } ≃
        { q : Q // Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p ^ a.1 } :=
    fun a ↦ Equiv.subtypeEquivRight fun q ↦ by
      induction q using Quotient.inductionOn with
      | _ σ =>
        change (⟨Nat.log p (Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ))),
            _⟩ : ↥(Finset.Icc k (2 * k))) = a ↔
          Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ)) = p ^ a.1
        rw [Subtype.ext_iff]
        dsimp only
        rw [natCard_quotToDoubleCoset_mk_sylow, Nat.log_pow hp.out.one_lt]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.pow_right_injective hp.out.two_le h⟩
  rw [totalDoubleCosetCount_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv g),
    Nat.card_congr (Equiv.sigmaCongrRight hfib),
    card_sigma_sum_finite (Finset.Icc k (2 * k))
      (fun a ↦ { q : Q // Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p ^ a })]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [doubleCosetCount_def, doubleCosetCountFor_def]

end DoubleCosetCountBasic

/-! ### 2. Exact counting formula via affine-block bijections and inclusion-exclusion -/

section NumCosetsFormula

/-- Summand `Γ_{j, a} = ((k - j) p)! j! \binom{k}{j}^2 (p (p - 1))^j \binom{j}{2 k - a}` in
the double-coset counting formula. -/
@[expose] def numCosetsTerm (p k a j : ℕ) : ℕ :=
  Nat.factorial ((k - j) * p) * Nat.factorial j * (k.choose j) ^ 2 *
    (p * (p - 1)) ^ j * j.choose (2 * k - a)

theorem numCosetsTerm_def (p k a j : ℕ) :
    numCosetsTerm p k a j =
      Nat.factorial ((k - j) * p) * Nat.factorial j * (k.choose j) ^ 2 *
        (p * (p - 1)) ^ j * j.choose (2 * k - a) := rfl

variable (p k : ℕ)

private lemma blockConj_affine_params [hp : Fact p.Prime]
    {σ : Equiv.Perm (Fin (p * k))} {j : Fin k} (hj : j ∈ blockConjSet p k σ) :
    let pr0 := (blockEquiv p k).symm (σ (blockEquiv p k (j, (0 : Fin p))))
    let pr1 := (blockEquiv p k).symm (σ (blockEquiv p k (j, ⟨1, hp.out.one_lt⟩)))
    let s := finZModEquiv p pr0.2
    let c := finZModEquiv p pr1.2 - s
    c ≠ 0 ∧ ∀ i : Fin p,
      σ (blockEquiv p k (j, i)) =
        blockEquiv p k (pr0.1, (finZModEquiv p).symm (s + c * finZModEquiv p i)) := by
  dsimp only
  obtain ⟨j', c', s', hc', hmap⟩ := (blockCycle_conj_iff p k σ j).mp hj
  have h0 : (blockEquiv p k).symm (σ (blockEquiv p k (j, (0 : Fin p)))) =
      (j', (finZModEquiv p).symm s') := by
    rw [hmap 0, (blockEquiv p k).symm_apply_apply, finZModEquiv_zero, mul_zero, add_zero]
  have h1 : (blockEquiv p k).symm (σ (blockEquiv p k (j, ⟨1, hp.out.one_lt⟩))) =
      (j', (finZModEquiv p).symm (s' + c')) := by
    have h1z : finZModEquiv p ⟨1, hp.out.one_lt⟩ = (1 : ZMod p) := by
      rw [finZModEquiv_apply]
      norm_num
    rw [hmap ⟨1, hp.out.one_lt⟩, (blockEquiv p k).symm_apply_apply, h1z, mul_one]
  rw [h0, h1, (finZModEquiv p).apply_symm_apply, (finZModEquiv p).apply_symm_apply,
    add_sub_cancel_left]
  exact ⟨hc', hmap⟩

private lemma dite_pos_eq {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α}
    (h : c) : dite c t e = t h := by
  split_ifs
  rfl

private lemma dite_neg_eq {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α}
    (h : ¬c) : dite c t e = e h := by
  split_ifs
  rfl

private noncomputable def subsetBlockConjPerm [hp : Fact p.Prime] (J : Finset (Fin k))
    (φ : ↥J ↪ Fin k) (cs : ↥J → {c : ZMod p // c ≠ 0} × ZMod p)
    (ρ : (↥(Finset.univ \ J) × Fin p) ≃
      (↥(Finset.univ \ Finset.univ.image φ) × Fin p)) :
    Equiv.Perm (Fin k × Fin p) where
  toFun x :=
    if hx : x.1 ∈ J then
      (φ ⟨x.1, hx⟩,
        (finZModEquiv p).symm ((cs ⟨x.1, hx⟩).2 + (cs ⟨x.1, hx⟩).1.1 * finZModEquiv p x.2))
    else
      let y := ρ (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hx⟩⟩, x.2)
      (y.1.1, y.2)
  invFun y :=
    if hy : y.1 ∈ Finset.univ.image φ then
      let u := (Finset.mem_image.mp hy).choose
      (u.1, (finZModEquiv p).symm ((finZModEquiv p y.2 - (cs u).2) * (cs u).1.1⁻¹))
    else
      let x := ρ.symm (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy⟩⟩, y.2)
      (x.1.1, x.2)
  left_inv x := by
    classical
    dsimp only
    by_cases hx : x.1 ∈ J
    · rw [dite_pos_eq hx]
      dsimp only
      have hmem : φ ⟨x.1, hx⟩ ∈ Finset.univ.image φ :=
        Finset.mem_image_of_mem φ (Finset.mem_univ _)
      rw [dite_pos_eq hmem]
      have hu : (Finset.mem_image.mp hmem).choose = ⟨x.1, hx⟩ :=
        φ.injective (Finset.mem_image.mp hmem).choose_spec.2
      rw [hu, (finZModEquiv p).apply_symm_apply, add_sub_cancel_left]
      have hc : (cs ⟨x.1, hx⟩).1.1 ≠ 0 := (cs ⟨x.1, hx⟩).1.2
      refine Prod.ext rfl ?_
      rw [mul_comm _ (finZModEquiv p x.2), mul_assoc, mul_inv_cancel₀ hc, mul_one,
        (finZModEquiv p).symm_apply_apply]
    · rw [dite_neg_eq hx]
      dsimp only
      set y := ρ (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hx⟩⟩, x.2) with hydef
      have hy : y.1.1 ∉ Finset.univ.image φ := (Finset.mem_sdiff.mp y.1.2).2
      rw [dite_neg_eq hy]
      have hpair : (⟨y.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1.1, hy⟩⟩, y.2) = y := rfl
      rw [hpair, hydef, ρ.symm_apply_apply]
  right_inv y := by
    classical
    dsimp only
    by_cases hy : y.1 ∈ Finset.univ.image φ
    · rw [dite_pos_eq hy]
      dsimp only
      set u := (Finset.mem_image.mp hy).choose
      have hu : φ u = y.1 := (Finset.mem_image.mp hy).choose_spec.2
      have huJ : u.1 ∈ J := u.2
      rw [dite_pos_eq huJ]
      have hc : (cs u).1.1 ≠ 0 := (cs u).1.2
      have hu' : (⟨u.1, huJ⟩ : ↥J) = u := rfl
      rw [hu']
      refine Prod.ext hu ?_
      apply (finZModEquiv p).injective
      rw [(finZModEquiv p).apply_symm_apply, (finZModEquiv p).apply_symm_apply,
        mul_comm _ ((cs u).1.1⁻¹), ← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    · rw [dite_neg_eq hy]
      dsimp only
      set x := ρ.symm (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy⟩⟩, y.2) with hxdef
      have hx : x.1.1 ∉ J := (Finset.mem_sdiff.mp x.1.2).2
      rw [dite_neg_eq hx]
      have hpair : (⟨x.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1.1, hx⟩⟩, x.2) = x := rfl
      rw [hpair, hxdef, ρ.apply_symm_apply]

private lemma subsetBlockConjPerm_apply_mem [hp : Fact p.Prime] (J : Finset (Fin k))
    (φ : ↥J ↪ Fin k) (cs : ↥J → {c : ZMod p // c ≠ 0} × ZMod p)
    (ρ : (↥(Finset.univ \ J) × Fin p) ≃
      (↥(Finset.univ \ Finset.univ.image φ) × Fin p))
    {j : Fin k} (hj : j ∈ J) (i : Fin p) :
    subsetBlockConjPerm p k J φ cs ρ (j, i) =
      (φ ⟨j, hj⟩,
        (finZModEquiv p).symm ((cs ⟨j, hj⟩).2 + (cs ⟨j, hj⟩).1.1 * finZModEquiv p i)) := by
  dsimp only [subsetBlockConjPerm, Equiv.coe_fn_mk]
  rw [dite_pos_eq hj]

private lemma subsetBlockConjPerm_apply_not_mem [hp : Fact p.Prime]
    (J : Finset (Fin k)) (φ : ↥J ↪ Fin k) (cs : ↥J → {c : ZMod p // c ≠ 0} × ZMod p)
    (ρ : (↥(Finset.univ \ J) × Fin p) ≃
      (↥(Finset.univ \ Finset.univ.image φ) × Fin p))
    {j : Fin k} (hj : j ∉ J) (i : Fin p) :
    subsetBlockConjPerm p k J φ cs ρ (j, i) =
      let y := ρ (⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩, i)
      (y.1.1, y.2) := by
  dsimp only [subsetBlockConjPerm, Equiv.coe_fn_mk]
  rw [dite_neg_eq hj]

private lemma prod_heq_of_eq_heq {α : Type*} {β₁ β₂ : Type _} (hβ : β₁ = β₂) (a₁ a₂ : α)
    (b₁ : β₁) (b₂ : β₂) (ha : a₁ = a₂) (hb : b₁ ≍ b₂) : (a₁, b₁) ≍ (a₂, b₂) := by
  subst hβ
  subst ha
  cases hb
  rfl

private lemma subtype_prod_equiv_heq {α γ δ : Type*} {p₁ p₂ : γ → Prop}
    (hp : p₁ = p₂) (e₁ : α ≃ {c // p₁ c} × δ) (e₂ : α ≃ {c // p₂ c} × δ)
    (h₁ : ∀ x, (e₁ x).1.1 = (e₂ x).1.1) (h₂ : ∀ x, (e₁ x).2 = (e₂ x).2) :
    e₁ ≍ e₂ := by
  subst hp
  exact heq_of_eq (Equiv.ext fun x ↦ Prod.ext (Subtype.ext (h₁ x)) (h₂ x))

private lemma subsetBlockConjPhi_inj [hp : Fact p.Prime] (J : Finset (Fin k))
    (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ }) :
    Function.Injective (fun u : ↥J ↦
      ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, (0 : Fin p))))).1) := by
  intro u₁ u₂ hu
  dsimp only at hu
  obtain ⟨_, hmap₁⟩ := blockConj_affine_params p k (σ.2 u₁.2)
  obtain ⟨hc₂, hmap₂⟩ := blockConj_affine_params p k (σ.2 u₂.2)
  set pr0₁ := (blockEquiv p k).symm (σ.1 (blockEquiv p k (u₁.1, (0 : Fin p))))
  set pr0₂ := (blockEquiv p k).symm (σ.1 (blockEquiv p k (u₂.1, (0 : Fin p))))
  set s₁ := finZModEquiv p pr0₁.2
  set s₂ := finZModEquiv p pr0₂.2
  set c₂ := finZModEquiv p
    ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u₂.1, ⟨1, hp.out.one_lt⟩)))).2 - s₂
  let t : ZMod p := (s₁ - s₂) * c₂⁻¹
  have ht : s₂ + c₂ * t = s₁ := by
    simp only [t]
    field_simp [hc₂]
    ring
  have heq1 : σ.1 (blockEquiv p k (u₁.1, (0 : Fin p))) =
      blockEquiv p k (pr0₁.1, (finZModEquiv p).symm s₁) := by
    simpa [finZModEquiv_zero, s₁] using hmap₁ 0
  have heq2 : σ.1 (blockEquiv p k (u₂.1, (finZModEquiv p).symm t)) =
      blockEquiv p k (pr0₁.1, (finZModEquiv p).symm s₁) := by
    have hh := hmap₂ ((finZModEquiv p).symm t)
    have hpr : pr0₂.1 = pr0₁.1 := hu.symm
    rw [hpr, (finZModEquiv p).apply_symm_apply, ht] at hh
    exact hh
  have hinj := σ.1.injective (heq1.trans heq2.symm)
  exact Subtype.ext (congrArg Prod.fst ((blockEquiv p k).injective hinj))

private noncomputable def subsetBlockConjPhi [hp : Fact p.Prime]
    (J : Finset (Fin k)) (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ }) :
    ↥J ↪ Fin k :=
  ⟨fun u ↦ ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, (0 : Fin p))))).1,
    subsetBlockConjPhi_inj p k J σ⟩

private noncomputable def subsetBlockConjCS [hp : Fact p.Prime]
    (J : Finset (Fin k)) (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ }) :
    ↥J → {c : ZMod p // c ≠ 0} × ZMod p := fun u ↦
  let s := finZModEquiv p ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, (0 : Fin p))))).2
  let c := finZModEquiv p
    ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, ⟨1, hp.out.one_lt⟩)))).2 - s
  (⟨c, (blockConj_affine_params p k (σ.2 u.2)).1⟩, s)

private lemma subsetBlockConjOffFwd [hp : Fact p.Prime] (J : Finset (Fin k))
    (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ })
    (x : ↥(Finset.univ \ J) × Fin p) :
    ((blockEquiv p k).symm (σ.1 (blockEquiv p k (x.1.1, x.2)))).1 ∈
      Finset.univ \ Finset.univ.image (subsetBlockConjPhi p k J σ) := by
  classical
  rcases x with ⟨⟨x, hx⟩, i⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  rintro ⟨u, -, hu⟩
  dsimp only [subsetBlockConjPhi, Function.Embedding.coeFn_mk] at hu
  obtain ⟨hc, hmap⟩ := blockConj_affine_params p k (σ.2 u.2)
  set pr0 := (blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, (0 : Fin p))))
  set s := finZModEquiv p pr0.2
  set c := finZModEquiv p
    ((blockEquiv p k).symm (σ.1 (blockEquiv p k (u.1, ⟨1, hp.out.one_lt⟩)))).2 - s
  set ypr := (blockEquiv p k).symm (σ.1 (blockEquiv p k (x, i)))
  let t : ZMod p := (finZModEquiv p ypr.2 - s) * c⁻¹
  have ht : s + c * t = finZModEquiv p ypr.2 := by
    simp only [t]
    field_simp [hc]
    ring
  have heq1 : σ.1 (blockEquiv p k (x, i)) = blockEquiv p k (pr0.1, ypr.2) := by
    calc σ.1 (blockEquiv p k (x, i))
        = blockEquiv p k ypr := ((blockEquiv p k).apply_symm_apply _).symm
      _ = blockEquiv p k (pr0.1, ypr.2) := by
          congr 1; exact Prod.ext hu.symm rfl
  have heq2 : σ.1 (blockEquiv p k (u.1, (finZModEquiv p).symm t)) =
      blockEquiv p k (pr0.1, ypr.2) := by
    have hh := hmap ((finZModEquiv p).symm t)
    rw [(finZModEquiv p).apply_symm_apply, ht, (finZModEquiv p).symm_apply_apply] at hh
    exact hh
  have hxu := σ.1.injective (heq1.trans heq2.symm)
  have hmem : x = u.1 := congrArg Prod.fst ((blockEquiv p k).injective hxu)
  exact (Finset.mem_sdiff.mp hx).2 (hmem ▸ u.2)

private lemma subsetBlockConjOffBwd [hp : Fact p.Prime] (J : Finset (Fin k))
    (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ })
    (y : ↥(Finset.univ \ Finset.univ.image (subsetBlockConjPhi p k J σ)) × Fin p) :
    ((blockEquiv p k).symm (σ.1⁻¹ (blockEquiv p k (y.1.1, y.2)))).1 ∈ Finset.univ \ J := by
  classical
  rcases y with ⟨⟨y, hy⟩, i'⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hxJ
  let u : ↥J := ⟨((blockEquiv p k).symm (σ.1⁻¹ (blockEquiv p k (y, i')))).1, hxJ⟩
  have hyimg : subsetBlockConjPhi p k J σ u = y := by
    dsimp only [subsetBlockConjPhi, Function.Embedding.coeFn_mk]
    obtain ⟨_, hmap⟩ := blockConj_affine_params p k (σ.2 u.2)
    set pr := (blockEquiv p k).symm (σ.1⁻¹ (blockEquiv p k (y, i')))
    have hpr : σ.1 (blockEquiv p k (u.1, pr.2)) = blockEquiv p k (y, i') := by
      calc σ.1 (blockEquiv p k (u.1, pr.2))
          = σ.1 (blockEquiv p k pr) := rfl
        _ = σ.1 (σ.1⁻¹ (blockEquiv p k (y, i'))) := by
            rw [(blockEquiv p k).apply_symm_apply]
        _ = blockEquiv p k (y, i') := σ.1.apply_symm_apply _
    have hu1 := hmap pr.2
    rw [hpr] at hu1
    exact (congrArg Prod.fst ((blockEquiv p k).injective hu1)).symm
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hyimg⟩)

private noncomputable def subsetBlockConjRho [hp : Fact p.Prime]
    (J : Finset (Fin k)) (σ : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ }) :
    (↥(Finset.univ \ J) × Fin p) ≃
      (↥(Finset.univ \ Finset.univ.image (subsetBlockConjPhi p k J σ)) × Fin p) where
  toFun x :=
    (⟨((blockEquiv p k).symm (σ.1 (blockEquiv p k (x.1.1, x.2)))).1,
      subsetBlockConjOffFwd p k J σ x⟩,
      ((blockEquiv p k).symm (σ.1 (blockEquiv p k (x.1.1, x.2)))).2)
  invFun y :=
    (⟨((blockEquiv p k).symm (σ.1⁻¹ (blockEquiv p k (y.1.1, y.2)))).1,
      subsetBlockConjOffBwd p k J σ y⟩,
      ((blockEquiv p k).symm (σ.1⁻¹ (blockEquiv p k (y.1.1, y.2)))).2)
  left_inv := fun ⟨⟨x, hx⟩, i⟩ ↦ by
    ext <;> simp [(blockEquiv p k).apply_symm_apply, σ.1.symm_apply_apply,
      (blockEquiv p k).symm_apply_apply]
  right_inv := fun ⟨⟨y, hy⟩, i'⟩ ↦ by
    ext <;> simp [(blockEquiv p k).apply_symm_apply, σ.1.apply_symm_apply,
      (blockEquiv p k).symm_apply_apply]

private noncomputable def subsetBlockConjEquiv [hp : Fact p.Prime]
    (J : Finset (Fin k)) :
    { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ } ≃
      Σ φ : ↥J ↪ Fin k,
        (↥J → {c : ZMod p // c ≠ 0} × ZMod p) ×
        ((↥(Finset.univ \ J) × Fin p) ≃ (↥(Finset.univ \ Finset.univ.image φ) × Fin p)) where
  toFun σ := ⟨subsetBlockConjPhi p k J σ, subsetBlockConjCS p k J σ, subsetBlockConjRho p k J σ⟩
  invFun := fun ⟨φ, cs, ρ⟩ ↦
    let σ := Equiv.permCongr (blockEquiv p k) (subsetBlockConjPerm p k J φ cs ρ)
    ⟨σ, fun j hj ↦ (blockCycle_conj_iff p k σ j).mpr
      ⟨φ ⟨j, hj⟩, (cs ⟨j, hj⟩).1.1, (cs ⟨j, hj⟩).2, (cs ⟨j, hj⟩).1.2, fun i ↦ by
        dsimp only [σ]
        rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          subsetBlockConjPerm_apply_mem p k J φ cs ρ hj i]⟩⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    ext1
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨⟨j, i⟩, rfl⟩ := (blockEquiv p k).surjective x
    dsimp only
    rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply]
    by_cases hj : j ∈ J
    · rw [subsetBlockConjPerm_apply_mem p k J _ _ _ hj i]
      exact ((blockConj_affine_params p k (hσ hj)).2 i).symm
    · rw [subsetBlockConjPerm_apply_not_mem p k J _ _ _ hj i]
      exact (blockEquiv p k).apply_symm_apply _
  right_inv := fun ⟨φ, cs, ρ⟩ ↦ by
    dsimp only
    set σSub : { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ } :=
      ⟨Equiv.permCongr (blockEquiv p k) (subsetBlockConjPerm p k J φ cs ρ), fun j hj ↦
        (blockCycle_conj_iff p k _ j).mpr
          ⟨φ ⟨j, hj⟩, (cs ⟨j, hj⟩).1.1, (cs ⟨j, hj⟩).2, (cs ⟨j, hj⟩).1.2, fun i ↦ by
            rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
              subsetBlockConjPerm_apply_mem p k J φ cs ρ hj i]⟩⟩
    have hφ : subsetBlockConjPhi p k J σSub = φ := by
      ext u
      dsimp only [subsetBlockConjPhi, Function.Embedding.coeFn_mk, σSub]
      rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
        (blockEquiv p k).symm_apply_apply, subsetBlockConjPerm_apply_mem p k J φ cs ρ u.2 0]
    refine Sigma.ext hφ ?_
    refine prod_heq_of_eq_heq
      (congrArg (fun ψ : ↥J ↪ Fin k ↦
        (↥(Finset.univ \ J) × Fin p) ≃ (↥(Finset.univ \ Finset.univ.image ψ) × Fin p)) hφ)
      (subsetBlockConjCS p k J σSub) cs (subsetBlockConjRho p k J σSub) ρ ?_ ?_
    · ext u
      · dsimp only [subsetBlockConjCS, σSub]
        rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          (blockEquiv p k).symm_apply_apply, subsetBlockConjPerm_apply_mem p k J φ cs ρ u.2,
          Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          (blockEquiv p k).symm_apply_apply, subsetBlockConjPerm_apply_mem p k J φ cs ρ u.2,
          finZModEquiv_zero, mul_zero, add_zero, (finZModEquiv p).apply_symm_apply,
          (finZModEquiv p).apply_symm_apply]
        have h1z : finZModEquiv p ⟨1, hp.out.one_lt⟩ = (1 : ZMod p) := by
          rw [finZModEquiv_apply]
          norm_num
        rw [h1z, mul_one, add_sub_cancel_left]
      · dsimp only [subsetBlockConjCS, σSub]
        rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          (blockEquiv p k).symm_apply_apply, subsetBlockConjPerm_apply_mem p k J φ cs ρ u.2 0,
          finZModEquiv_zero, mul_zero, add_zero, (finZModEquiv p).apply_symm_apply]
    · refine subtype_prod_equiv_heq
        (congrArg (fun (ψ : ↥J ↪ Fin k) (y : Fin k) ↦
          y ∈ Finset.univ \ Finset.univ.image ψ) hφ)
        (subsetBlockConjRho p k J σSub) ρ ?_ ?_
      · rintro ⟨⟨j, hj⟩, i⟩
        have hj' : j ∉ J := (Finset.mem_sdiff.mp hj).2
        dsimp only [subsetBlockConjRho, Equiv.coe_fn_mk, σSub]
        rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          (blockEquiv p k).symm_apply_apply,
          subsetBlockConjPerm_apply_not_mem p k J φ cs ρ hj' i]
      · rintro ⟨⟨j, hj⟩, i⟩
        have hj' : j ∉ J := (Finset.mem_sdiff.mp hj).2
        dsimp only [subsetBlockConjRho, Equiv.coe_fn_mk, σSub]
        rw [Equiv.permCongr_apply, (blockEquiv p k).symm_apply_apply,
          (blockEquiv p k).symm_apply_apply,
          subsetBlockConjPerm_apply_not_mem p k J φ cs ρ hj' i]

private lemma card_filter_subset_blockConjSet [hp : Fact p.Prime]
    (J : Finset (Fin k)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (p * k)) ↦ J ⊆ blockConjSet p k σ).card =
      Nat.factorial ((k - J.card) * p) * Nat.factorial J.card *
        k.choose J.card * (p * (p - 1)) ^ J.card := by
  classical
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin (p * k)) ↦
      J ⊆ blockConjSet p k σ).card =
      Fintype.card { σ : Equiv.Perm (Fin (p * k)) // J ⊆ blockConjSet p k σ } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (subsetBlockConjEquiv p k J), Fintype.card_sigma]
  have hterm : ∀ φ : ↥J ↪ Fin k,
      Fintype.card ((↥J → {c : ZMod p // c ≠ 0} × ZMod p) ×
        ((↥(Finset.univ \ J) × Fin p) ≃ (↥(Finset.univ \ Finset.univ.image φ) × Fin p))) =
      Nat.factorial ((k - J.card) * p) * (p * (p - 1)) ^ J.card := by
    intro φ
    have hc1 : Fintype.card {c : ZMod p // c ≠ 0} = p - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    have hc_cs : Fintype.card (↥J → {c : ZMod p // c ≠ 0} × ZMod p) =
        (p * (p - 1)) ^ J.card := by
      rw [Fintype.card_fun, Fintype.card_prod, hc1, ZMod.card, Fintype.card_coe, mul_comm]
    have hcard_J : Fintype.card (↥(Finset.univ \ J) × Fin p) = (k - J.card) * p := by
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hcard_img : (Finset.univ.image φ).card = J.card := by
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_coe]
    have hcard_I : Fintype.card (↥(Finset.univ \ Finset.univ.image φ) × Fin p) =
        (k - J.card) * p := by
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hcard_img, Fintype.card_fin]
    let e₁ := Fintype.equivFinOfCardEq hcard_J
    let e₂ := Fintype.equivFinOfCardEq hcard_I
    have hperm : Fintype.card ((↥(Finset.univ \ J) × Fin p) ≃
        (↥(Finset.univ \ Finset.univ.image φ) × Fin p)) =
        Nat.factorial ((k - J.card) * p) := by
      rw [Fintype.card_congr (Equiv.equivCongr e₁ e₂), Fintype.card_perm, Fintype.card_fin]
    rw [Fintype.card_prod, hc_cs, hperm, mul_comm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, smul_eq_mul]
  ring

private lemma int_sum_choose_alternating (r m k' : ℕ) (hm : m ≤ k') :
    (∑ j ∈ Finset.Icc r k', ((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (m.choose j : ℤ))) =
      if m = r then 1 else 0 := by
  by_cases hmr : m < r
  · have hzero : ∀ j ∈ Finset.Icc r k',
        ((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (m.choose j : ℤ)) = 0 := by
      intro j hj
      have hmj : m < j := lt_of_lt_of_le hmr (Finset.mem_Icc.mp hj).1
      rw [Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, mul_zero]
    rw [Finset.sum_eq_zero hzero, ite_eq_right_iff.mpr fun h ↦ (hmr.ne h).elim]
  · have hrm : r ≤ m := Nat.le_of_not_lt hmr
    have hsub : Finset.Icc r m ⊆ Finset.Icc r k' := Finset.Icc_subset_Icc_right hm
    rw [← Finset.sum_subset hsub (fun j hj hnot ↦ by
      have h1 : r ≤ j := (Finset.mem_Icc.mp hj).1
      have h2 : m < j := by
        rw [Finset.mem_Icc, not_and] at hnot
        exact lt_of_not_ge (hnot h1)
      rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero])]
    have hmul : ∀ j ∈ Finset.Icc r m,
        ((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (m.choose j : ℤ)) =
          (m.choose r : ℤ) * ((-1 : ℤ) ^ (j - r) * ((m - r).choose (j - r) : ℤ)) := by
      intro j hj
      have hrj : r ≤ j := (Finset.mem_Icc.mp hj).1
      have hch := Nat.choose_mul (n := m) (k := j) (s := r) hrj
      have hchz : ((m.choose j : ℤ) * (j.choose r : ℤ)) =
          (m.choose r : ℤ) * ((m - r).choose (j - r) : ℤ) := by exact_mod_cast hch
      calc ((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (m.choose j : ℤ))
          = (-1 : ℤ) ^ (j - r) * ((m.choose j : ℤ) * (j.choose r : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (j - r) * ((m.choose r : ℤ) * ((m - r).choose (j - r) : ℤ)) := by rw [hchz]
        _ = (m.choose r : ℤ) * ((-1 : ℤ) ^ (j - r) * ((m - r).choose (j - r) : ℤ)) := by ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hreindex : (∑ j ∈ Finset.Icc r m,
        ((-1 : ℤ) ^ (j - r) * ((m - r).choose (j - r) : ℤ))) =
        ∑ i ∈ Finset.range (m - r + 1), ((-1 : ℤ) ^ i * ((m - r).choose i : ℤ)) := by
      refine Finset.sum_bij (fun j _ ↦ j - r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        have := Finset.mem_Icc.mp hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := Finset.mem_Icc.mp hj₁
        have h2 := Finset.mem_Icc.mp hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨r + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hreindex, Int.alternating_sum_range_choose]
    by_cases hmeq : m = r
    · subst hmeq
      simp
    · have hsub0 : m - r ≠ 0 := by omega
      simp [hmeq, hsub0]

/-- Exact integer identity:
`p ^ a * f(a; k) = ∑ j ∈ Icc (2k - a) k, (-1)^(j - (2k - a)) * numCosetsTerm p k a j`. -/
theorem pow_mul_doubleCosetCount_eq_sum [hp : Fact p.Prime] {a : ℕ}
    (ha1 : k ≤ a) (ha2 : a ≤ 2 * k) :
    (p ^ a : ℤ) * (doubleCosetCount p k a : ℤ) =
      ∑ j ∈ Finset.Icc (2 * k - a) k,
        (-1 : ℤ) ^ (j - (2 * k - a)) * (numCosetsTerm p k a j : ℤ) := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  set r := 2 * k - a
  have hcard : (p ^ a : ℤ) * (doubleCosetCount p k a : ℤ) =
      ∑ σ : Equiv.Perm (Fin (p * k)),
        if (blockConjSet p k σ).card = r then (1 : ℤ) else 0 := by
    have hnat := card_filter_doubleCosetSizeLog_eq p k a
    have hfil : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
        doubleCosetSizeLog p k τ = a) =
        Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
          (blockConjSet p k τ).card = r := by
      refine Finset.filter_congr fun τ _ ↦ ?_
      rw [doubleCosetSizeLog_def]
      have hle : (blockConjSet p k τ).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      dsimp only [r]
      omega
    rw [hfil, Finset.card_filter] at hnat
    have hcast : ((∑ x : Equiv.Perm (Fin (p * k)),
        if (blockConjSet p k x).card = r then 1 else 0 : ℕ) : ℤ) =
        ((p ^ a * doubleCosetCount p k a : ℕ) : ℤ) := congrArg Nat.cast hnat
    simpa [Nat.cast_sum] using hcast.symm
  rw [hcard]
  have hsumJ (j : ℕ) :
      ((k.choose j : ℤ) *
        ((Nat.factorial ((k - j) * p) * Nat.factorial j * k.choose j *
          (p * (p - 1)) ^ j : ℕ) : ℤ)) =
        ∑ σ : Equiv.Perm (Fin (p * k)), ((blockConjSet p k σ).card.choose j : ℤ) := by
    have h1 : ((Finset.univ : Finset (Fin k)).powersetCard j).card = k.choose j := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h2 : ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (p * k)) ↦ J ⊆ blockConjSet p k σ).card : ℤ) =
        (k.choose j : ℤ) *
          ((Nat.factorial ((k - j) * p) * Nat.factorial j * k.choose j *
            (p * (p - 1)) ^ j : ℕ) : ℤ) := by
      have hsub : ∀ J ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (p * k)) ↦
              J ⊆ blockConjSet p k σ).card : ℤ) =
            ((Nat.factorial ((k - j) * p) * Nat.factorial j * k.choose j *
              (p * (p - 1)) ^ j : ℕ) : ℤ) := by
        intro J hJ
        rw [Finset.mem_powersetCard] at hJ
        rw [card_filter_subset_blockConjSet p k J, hJ.2]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, h1, nsmul_eq_mul]
    rw [← h2]
    have hswap :
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (p * k)) ↦
              J ⊆ blockConjSet p k σ).card : ℤ) =
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            ∑ σ : Equiv.Perm (Fin (p * k)), if J ⊆ blockConjSet p k σ then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hfilt : ((Finset.univ : Finset (Fin k)).powersetCard j).filter
        (fun J ↦ J ⊆ blockConjSet p k σ) = (blockConjSet p k σ).powersetCard j := by
      ext J
      simp [Finset.mem_powersetCard, Finset.subset_univ, and_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      mul_one]
  have hRHS :
      ∑ j ∈ Finset.Icc r k, (-1 : ℤ) ^ (j - r) * (numCosetsTerm p k a j : ℤ) =
        ∑ j ∈ Finset.Icc r k,
          ((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ)) *
            ∑ σ : Equiv.Perm (Fin (p * k)), ((blockConjSet p k σ).card.choose j : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hsumJ j, numCosetsTerm_def]
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hRHS]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hle : (blockConjSet p k σ).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  simpa only [mul_assoc] using (int_sum_choose_alternating r (blockConjSet p k σ).card k hle).symm

/-- Exact inclusion-exclusion formula for the number `f(a; k)` of `sylowBlockSubgroup p k`-double
cosets of size `p ^ a`: for prime `p` and `k ≤ a ≤ 2 * k`,
`f(a; k) = (1 / p ^ a) * ∑ j ∈ Icc (2k - a) k, (-1)^(j - (2k - a)) * Γ_{j, a}`. -/
theorem doubleCosetCount_eq_numCosets [hp : Fact p.Prime] {a : ℕ}
    (ha1 : k ≤ a) (ha2 : a ≤ 2 * k) :
    (doubleCosetCount p k a : ℝ) =
      (1 / (p : ℝ) ^ a) * ∑ j ∈ Finset.Icc (2 * k - a) k,
        (-1 : ℝ) ^ (j - (2 * k - a)) * (numCosetsTerm p k a j : ℝ) := by
  have hp0 : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hz : (p ^ a : ℝ) * (doubleCosetCount p k a : ℝ) =
      ∑ j ∈ Finset.Icc (2 * k - a) k,
        (-1 : ℝ) ^ (j - (2 * k - a)) * (numCosetsTerm p k a j : ℝ) := by
    exact_mod_cast pow_mul_doubleCosetCount_eq_sum p k ha1 ha2
  calc (doubleCosetCount p k a : ℝ)
      = (1 / (p : ℝ) ^ a) * ((p : ℝ) ^ a * (doubleCosetCount p k a : ℝ)) := by
          field_simp [hp0]
    _ = (1 / (p : ℝ) ^ a) * ∑ j ∈ Finset.Icc (2 * k - a) k,
          (-1 : ℝ) ^ (j - (2 * k - a)) * (numCosetsTerm p k a j : ℝ) := by rw [hz]

/-- Sylow-invariant version of the exact double-coset counting formula for any `P : Sylow p S_{pk}`
when `k < p` and `k ≤ a ≤ 2 * k`. -/
theorem sylow_doubleCosetCount_eq_numCosets [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) {a : ℕ} (ha1 : k ≤ a) (ha2 : a ≤ 2 * k) :
    (doubleCosetCountFor p k (P : Subgroup _) a : ℝ) =
      (1 / (p : ℝ) ^ a) * ∑ j ∈ Finset.Icc (2 * k - a) k,
        (-1 : ℝ) ^ (j - (2 * k - a)) * (numCosetsTerm p k a j : ℝ) := by
  rw [doubleCosetCountFor_sylow_eq p k hk P a]
  exact doubleCosetCount_eq_numCosets p k ha1 ha2

end NumCosetsFormula

end Papers.arxiv_2511_01058
