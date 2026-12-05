module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.DeletionAndQSeries
public import Mathlib.Combinatorics.Derangements.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Derangements.Rencontre

/-!
# Colored Derangements, Faliharimalala–Zeng Formulas, and Classical Derangement Inversions

This module formalizes the first half of Section 4 of Ahmia, Ramírez, and Villamizar
(`arXiv:2505.01550`, lines 494–564): colored derangements $\mathcal{D}_n^{(c)}$
(`IsColoredDerangement`, `coloredDerangements`, `coloredDerangementCount`), the
Faliharimalala–Zeng closed form and recurrence (`coloredDerangementCount_eq_sum`,
`coloredDerangementCount_succ`), the inclusion–exclusion and fixed-subset API
(`sum_coloredDerangements_pie`, `sum_coloredDerangements_pie_powersetCard`, `permFixedOnEquiv`,
`coloredFixedOnEquiv`, `card_perm_apply_eq`, `sum_powersetCard_sum_mem`,
`card_compl_inv_permFixedOn`, `sum_permFixedOn_pair_rel`), the GKP `(5.26)` binomial identity
(`sum_Icc_choose_mul_choose`), and Theorem `\ref{theo41}` for classical derangement inversions
(`totalDerangementInv`, `aTerm`, `bTerm`, `totalDerangementInv_one`), all proved under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01550

open Equiv (Perm)
open ColoredPerm

section ColoredDerangements

/-- A colored permutation `σ : ColoredPerm c n` is a *colored derangement* if no position `i` is
fixed with color `0`. -/
def IsColoredDerangement {c n : ℕ} (σ : ColoredPerm c n) : Prop :=
  ∀ i : Fin n, σ.perm i ≠ i ∨ (σ.col i).val ≠ 0

theorem isColoredDerangement_def {c n : ℕ} (σ : ColoredPerm c n) :
    IsColoredDerangement σ ↔ ∀ i : Fin n, σ.perm i ≠ i ∨ (σ.col i).val ≠ 0 := Iff.rfl

instance instDecidablePredIsColoredDerangement (c n : ℕ) :
    DecidablePred (IsColoredDerangement (c := c) (n := n)) :=
  fun σ ↦ decidable_of_iff (∀ i : Fin n, σ.perm i ≠ i ∨ (σ.col i).val ≠ 0)
    (isColoredDerangement_def σ).symm

/-- A colored permutation (`[NeZero c]`) is a colored derangement if and only if its action
`σ.toEquiv` on `Fin n × Fin c` is a derangement. -/
theorem isColoredDerangement_iff_toEquiv {c n : ℕ} [NeZero c] (σ : ColoredPerm c n) :
    IsColoredDerangement σ ↔ σ.toEquiv ∈ derangements (Fin n × Fin c) := by
  rw [isColoredDerangement_def, Equiv.Perm.mem_derangements]
  constructor
  · rintro h ⟨i, j⟩ heq
    rw [toEquiv_apply, Prod.mk.injEq] at heq
    have hc : σ.col i = 0 := add_eq_right.mp heq.2
    rcases h i with hp | hcol
    · exact hp heq.1
    · exact hcol (by simp [hc])
  · intro h i
    have h0 := h (i, 0)
    rw [toEquiv_apply, add_zero] at h0
    by_cases hp : σ.perm i = i
    · exact Or.inr fun hval ↦ h0 (Prod.ext hp (Fin.ext (by simpa using hval)))
    · exact Or.inl hp

/-- For `c = 1`, `IsColoredDerangement σ` coincides with `σ.perm ∈ derangements (Fin n)`. -/
theorem isColoredDerangement_one_iff {n : ℕ} (σ : ColoredPerm 1 n) :
    IsColoredDerangement σ ↔ σ.perm ∈ derangements (Fin n) := by
  rw [isColoredDerangement_def, Equiv.Perm.mem_derangements]
  exact forall_congr' fun i ↦ by simp

/-- The finset $\mathcal{D}_n^{(c)}$ of all colored derangements in `ColoredPerm c n`. -/
def coloredDerangements (c n : ℕ) : Finset (ColoredPerm c n) :=
  Finset.univ.filter IsColoredDerangement

theorem coloredDerangements_def (c n : ℕ) :
    coloredDerangements c n = Finset.univ.filter IsColoredDerangement := by rfl

@[simp, grind =] theorem mem_coloredDerangements_iff {c n : ℕ} (σ : ColoredPerm c n) :
    σ ∈ coloredDerangements c n ↔ IsColoredDerangement σ := by
  simp [coloredDerangements_def]

/-- The colored derangement number $d_n^{(c)} = |\mathcal{D}_n^{(c)}|$. -/
def coloredDerangementCount (c n : ℕ) : ℕ := (coloredDerangements c n).card

theorem coloredDerangementCount_def (c n : ℕ) :
    coloredDerangementCount c n = (coloredDerangements c n).card := by rfl

end ColoredDerangements

section ColoredDerangementPIE

/-- The set of positions fixed with color `0` by `σ : ColoredPerm c n`. -/
def fixedZeroSet {c n : ℕ} (σ : ColoredPerm c n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ σ.perm i = i ∧ (σ.col i).val = 0

theorem fixedZeroSet_def {c n : ℕ} (σ : ColoredPerm c n) :
    fixedZeroSet σ = Finset.univ.filter fun i : Fin n ↦ σ.perm i = i ∧ (σ.col i).val = 0 := by
  rfl

@[simp, grind =] theorem mem_fixedZeroSet_iff {c n : ℕ} (σ : ColoredPerm c n) (i : Fin n) :
    i ∈ fixedZeroSet σ ↔ σ.perm i = i ∧ (σ.col i).val = 0 := by
  simp [fixedZeroSet_def]

theorem isColoredDerangement_iff_fixedZeroSet_eq_empty {c n : ℕ} (σ : ColoredPerm c n) :
    IsColoredDerangement σ ↔ fixedZeroSet σ = ∅ := by
  rw [isColoredDerangement_def, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_fixedZeroSet_iff]; tauto

/-- Colored permutations fixing every element of `S` with color `0`. -/
def coloredFixedOn (c n : ℕ) (S : Finset (Fin n)) : Finset (ColoredPerm c n) :=
  Finset.univ.filter fun σ : ColoredPerm c n ↦ ∀ i ∈ S, σ.perm i = i ∧ (σ.col i).val = 0

theorem coloredFixedOn_def (c n : ℕ) (S : Finset (Fin n)) :
    coloredFixedOn c n S =
      Finset.univ.filter fun σ : ColoredPerm c n ↦ ∀ i ∈ S, σ.perm i = i ∧ (σ.col i).val = 0 := by
  rfl

@[simp, grind =] theorem mem_coloredFixedOn_iff (c n : ℕ) (S : Finset (Fin n))
    (σ : ColoredPerm c n) :
    σ ∈ coloredFixedOn c n S ↔ ∀ i ∈ S, σ.perm i = i ∧ (σ.col i).val = 0 := by
  simp [coloredFixedOn_def]

/-- Inclusion–exclusion principle over subsets of fixed-with-color-0 positions for any weight `w`
on `ColoredPerm c n` valued in a commutative ring `R`. -/
theorem sum_coloredDerangements_pie {R : Type*} [CommRing R] (c n : ℕ)
    (w : ColoredPerm c n → R) :
    (∑ σ ∈ coloredDerangements c n, w σ) =
      ∑ S : Finset (Fin n), (-1 : R) ^ S.card * ∑ σ ∈ coloredFixedOn c n S, w σ := by
  rw [coloredDerangements_def, Finset.sum_filter]
  have hind : ∀ σ : ColoredPerm c n, (if IsColoredDerangement σ then w σ else 0) =
      ∑ S : Finset (Fin n), if S ⊆ fixedZeroSet σ then (-1 : R) ^ S.card * w σ else 0 := by
    intro σ
    have hpow : (∑ S ∈ (fixedZeroSet σ).powerset, (-1 : R) ^ S.card) =
        if fixedZeroSet σ = ∅ then 1 else 0 := by
      have hp : (∑ S ∈ (fixedZeroSet σ).powerset, ∏ _i ∈ S, (-1 : R)) =
          ∏ _i ∈ fixedZeroSet σ, (1 + (-1 : R)) := (Finset.prod_one_add _).symm
      simp_rw [Finset.prod_const] at hp
      by_cases hemp : fixedZeroSet σ = ∅
      · simp [hemp]
      · simp [hp, hemp, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)]
    have hsum : (∑ S : Finset (Fin n),
        if S ⊆ fixedZeroSet σ then (-1 : R) ^ S.card * w σ else 0) =
        (∑ S ∈ (fixedZeroSet σ).powerset, (-1 : R) ^ S.card) * w σ := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl
    rw [hsum, hpow]
    by_cases hder : IsColoredDerangement σ
    · simp [hder, (isColoredDerangement_iff_fixedZeroSet_eq_empty σ).mp hder]
    · simp [hder, show fixedZeroSet σ ≠ ∅ from
        fun h ↦ hder ((isColoredDerangement_iff_fixedZeroSet_eq_empty σ).mpr h)]
  simp_rw [hind]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmem : ∀ σ : ColoredPerm c n, S ⊆ fixedZeroSet σ ↔ σ ∈ coloredFixedOn c n S :=
    fun σ ↦ by simp [Finset.subset_iff]
  simp_rw [hmem]
  rw [Finset.sum_ite_mem Finset.univ (coloredFixedOn c n S), Finset.univ_inter, Finset.mul_sum]

/-- Inclusion–exclusion sum grouped by the cardinality `k` of the fixed-with-color-0 subset `S`.
-/
theorem sum_coloredDerangements_pie_powersetCard {R : Type*} [CommRing R] (c n : ℕ)
    (w : ColoredPerm c n → R) :
    (∑ σ ∈ coloredDerangements c n, w σ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ σ ∈ coloredFixedOn c n S, w σ := by
  rw [sum_coloredDerangements_pie, ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, show (Finset.univ : Finset (Finset (Fin n))).filter (·.card = k) =
    Finset.powersetCard k Finset.univ from by ext S; simp]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- Permutations of `Fin n` fixing every element of `S`. -/
def permFixedOn (n : ℕ) (S : Finset (Fin n)) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ i ∈ S, π i = i

theorem permFixedOn_def (n : ℕ) (S : Finset (Fin n)) :
    permFixedOn n S = Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ i ∈ S, π i = i := by rfl

@[simp, grind =] theorem mem_permFixedOn_iff (n : ℕ) (S : Finset (Fin n)) (π : Perm (Fin n)) :
    π ∈ permFixedOn n S ↔ ∀ i ∈ S, π i = i := by simp [permFixedOn_def]

private lemma card_compl_fin {n : ℕ} (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- Order-preserving bijection `Fin (n - S.card) ≃o ↥(Sᶜ)`. -/
def complOrderIso {n : ℕ} (S : Finset (Fin n)) : Fin (n - S.card) ≃o ↥(Sᶜ) :=
  Sᶜ.orderIsoOfFin (card_compl_fin S)

theorem complOrderIso_apply_lt_iff {n : ℕ} (S : Finset (Fin n)) (a b : Fin (n - S.card)) :
    (complOrderIso S a).1 < (complOrderIso S b).1 ↔ a < b :=
  (complOrderIso S).lt_iff_lt

/-- Equivalence between permutations of `Fin n` fixing `S` and `Perm (Fin (n - S.card))`. -/
def permFixedOnEquiv (n : ℕ) (S : Finset (Fin n)) :
    {π : Perm (Fin n) // π ∈ permFixedOn n S} ≃ Perm (Fin (n - S.card)) where
  toFun π := (complOrderIso S).toEquiv.permCongr.symm
    (π.1.subtypePerm fun i ↦ by
      have hfix : ∀ x ∈ S, π.1 x = x := (mem_permFixedOn_iff n S π.1).mp π.2
      simp only [Finset.mem_compl]
      exact ⟨fun hpi hi ↦ hpi (by rw [hfix i hi] at *; exact hi),
        fun hi hpi ↦ hi ((π.1.injective (hfix _ hpi)) ▸ hpi)⟩)
  invFun τ := ⟨Equiv.Perm.ofSubtype ((complOrderIso S).toEquiv.permCongr τ),
    (mem_permFixedOn_iff n S _).mpr fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hi)⟩
  left_inv π := Subtype.ext (Equiv.Perm.ext fun i ↦ by
    by_cases hi : i ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hi)]
      exact ((mem_permFixedOn_iff n S π.1).mp π.2 i hi).symm
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (Finset.mem_compl.mpr hi)]; simp)
  right_inv τ := Equiv.Perm.ext fun x ↦ (complOrderIso S).injective (Subtype.ext (by
    dsimp only; simp))

theorem permFixedOnEquiv_symm_apply_compl {n : ℕ} (S : Finset (Fin n))
    (τ : Perm (Fin (n - S.card))) (x : Fin (n - S.card)) :
    ((permFixedOnEquiv n S).symm τ).1 (complOrderIso S x).1 = (complOrderIso S (τ x)).1 := by
  change Equiv.Perm.ofSubtype ((complOrderIso S).toEquiv.permCongr τ) (complOrderIso S x).1 = _
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (complOrderIso S x).2]; simp

theorem complOrderIso_permFixedOnEquiv_apply {n : ℕ} (S : Finset (Fin n))
    (π : {π : Perm (Fin n) // π ∈ permFixedOn n S}) (x : Fin (n - S.card)) :
    (complOrderIso S (permFixedOnEquiv n S π x)).1 = π.1 (complOrderIso S x).1 := by
  have h := permFixedOnEquiv_symm_apply_compl S (permFixedOnEquiv n S π) x
  simpa [(permFixedOnEquiv n S).symm_apply_apply π] using h.symm

theorem card_permFixedOn (n : ℕ) (S : Finset (Fin n)) :
    (permFixedOn n S).card = (n - S.card).factorial := by
  rw [← Fintype.card_coe, Fintype.card_congr (permFixedOnEquiv n S), Fintype.card_perm,
    Fintype.card_fin]

/-- Equivalence between `coloredFixedOn c n S` and `ColoredPerm c (n - S.card)` for `1 ≤ c`. -/
def coloredFixedOnEquiv (c n : ℕ) (hc : 1 ≤ c) (S : Finset (Fin n)) :
    {σ : ColoredPerm c n // σ ∈ coloredFixedOn c n S} ≃ ColoredPerm c (n - S.card) where
  toFun σ :=
    { perm := permFixedOnEquiv n S ⟨σ.1.perm, (mem_permFixedOn_iff n S σ.1.perm).mpr fun i hi ↦
        ((mem_coloredFixedOn_iff c n S σ.1).mp σ.2 i hi).1⟩
      col := fun x ↦ σ.1.col (complOrderIso S x).1 }
  invFun τ :=
    ⟨{ perm := ((permFixedOnEquiv n S).symm τ.perm).1
       col := fun i ↦ if hi : i ∈ S then ⟨0, hc⟩
         else τ.col ((complOrderIso S).symm ⟨i, Finset.mem_compl.mpr hi⟩) },
      (mem_coloredFixedOn_iff c n S _).mpr fun i hi ↦
        ⟨Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hi), by simp [hi]⟩⟩
  left_inv σ := Subtype.ext (ColoredPerm.ext
    (congrArg Subtype.val ((permFixedOnEquiv n S).symm_apply_apply _))
    (funext fun i ↦ by
      dsimp only; split_ifs with hi
      · exact Fin.ext (((mem_coloredFixedOn_iff c n S σ.1).mp σ.2 i hi).2).symm
      · simp))
  right_inv τ :=
    ColoredPerm.ext ((permFixedOnEquiv n S).apply_symm_apply τ.perm) (funext fun x ↦ by
      have hx : (complOrderIso S x).1 ∉ S := Finset.mem_compl.mp (complOrderIso S x).2
      dsimp only; simp [hx])

theorem coloredFixedOnEquiv_symm_perm_compl {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n))
    (τ : ColoredPerm c (n - S.card)) (x : Fin (n - S.card)) :
    ((coloredFixedOnEquiv c n hc S).symm τ).1.perm (complOrderIso S x).1 =
      (complOrderIso S (τ.perm x)).1 :=
  permFixedOnEquiv_symm_apply_compl S τ.perm x

theorem coloredFixedOnEquiv_symm_col_compl {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n))
    (τ : ColoredPerm c (n - S.card)) (x : Fin (n - S.card)) :
    ((coloredFixedOnEquiv c n hc S).symm τ).1.col (complOrderIso S x).1 = τ.col x := by
  have hx : (complOrderIso S x).1 ∉ S := Finset.mem_compl.mp (complOrderIso S x).2
  change (if hi : (complOrderIso S x).1 ∈ S then ⟨0, hc⟩
    else τ.col ((complOrderIso S).symm ⟨(complOrderIso S x).1, Finset.mem_compl.mpr hi⟩)) = _
  simp [hx]

theorem card_coloredFixedOn (c n : ℕ) (hc : 1 ≤ c) (S : Finset (Fin n)) :
    (coloredFixedOn c n S).card = c ^ (n - S.card) * (n - S.card).factorial := by
  rw [← Fintype.card_coe, Fintype.card_congr (coloredFixedOnEquiv c n hc S), ColoredPerm.card_eq]

/-- **Faliharimalala–Zeng closed form** for the colored derangement numbers $d_n^{(c)}$
($1 \le c$): $d_n^{(c)} = n! \sum_{k=0}^n \frac{(-1)^k c^{n-k}}{k!}$. -/
theorem coloredDerangementCount_eq_sum (c n : ℕ) (hc : 1 ≤ c) :
    (coloredDerangementCount c n : ℚ) =
      (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ) := by
  rw [coloredDerangementCount_def]
  have hpie := sum_coloredDerangements_pie_powersetCard (R := ℚ) c n (fun _ ↦ (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hpie
  rw [hpie, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ((coloredFixedOn c n S).card : ℚ) = (c : ℚ) ^ (n - k) * ((n - k).factorial : ℚ) :=
    fun S hS ↦ by
      rw [card_coloredFixedOn c n hc S, (Finset.mem_powersetCard.mp hS).2]; push_cast; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  field_simp [hk0]; rw [← hchoose]; ring

/-- **Faliharimalala–Zeng recurrence** for the colored derangement numbers ($1 \le c$):
$d_{n+1}^{(c)} = (cn + c) d_n^{(c)} + (-1)^{n+1}$. -/
theorem coloredDerangementCount_succ (c n : ℕ) (hc : 1 ≤ c) :
    (coloredDerangementCount c (n + 1) : ℤ) =
      (c * n + c : ℤ) * (coloredDerangementCount c n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  have hq : ((coloredDerangementCount c (n + 1) : ℤ) : ℚ) =
      (((c * n + c : ℤ) * (coloredDerangementCount c n : ℤ) + (-1 : ℤ) ^ (n + 1)) : ℚ) := by
    push_cast
    rw [coloredDerangementCount_eq_sum c (n + 1) hc, coloredDerangementCount_eq_sum c n hc,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (c : ℚ) ^ (n + 1 - k) / (k.factorial : ℚ) =
          (c : ℚ) * ((-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ)) := fun k hk ↦ by
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    have hf : ((n + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.factorial_succ]
    push_cast; field_simp [hf]
  exact_mod_cast hq

end ColoredDerangementPIE

section TotalDerangementInvOne

/-- The total number of colored inversions over all colored derangements of size `n` with `c`
colors: $t_n^{(c)} = \sum_{\sigma \in \mathcal{D}_n^{(c)}} \mathrm{inv}_c(\sigma)$. -/
def totalDerangementInv (c n : ℕ) : ℕ := ∑ σ ∈ coloredDerangements c n, σ.coloredInv

theorem totalDerangementInv_def (c n : ℕ) :
    totalDerangementInv c n = ∑ σ ∈ coloredDerangements c n, σ.coloredInv := by rfl

/-- Total inversion count over all permutations in $\mathfrak{S}_m$:
$2 \sum_{\pi \in \mathfrak{S}_m} \mathrm{inv}(\pi) = m! \binom{m}{2}$. -/
theorem two_mul_sum_invCount_perm (m : ℕ) :
    2 * ∑ π : Perm (Fin m), invCount π = m.factorial * m.choose 2 := by
  have hrev : ∀ π : Perm (Fin m), invCount (Fin.revPerm * π) + invCount π = m.choose 2 := by
    intro π
    simp only [invCount_def, Equiv.Perm.coe_mul, Function.comp_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2),
      show (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.1 < π p.2) ∪
          (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.2 < π p.1) =
          Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 from by
        ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hij ↦ ?_⟩
        rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
        exacts [Or.inl ⟨hij, hlt⟩, absurd (π.injective heq) hij.ne, Or.inr ⟨hij, hgt⟩],
      Fintype.card_product_filter_lt, Fintype.card_fin]
  have hbij : (∑ π : Perm (Fin m), invCount (Fin.revPerm * π)) =
      ∑ π : Perm (Fin m), invCount π :=
    Fintype.sum_bijective (Fin.revPerm * ·) (Equiv.mulLeft Fin.revPerm).bijective
      (fun π ↦ invCount (Fin.revPerm * π)) (fun π ↦ invCount π) fun _ ↦ rfl
  calc 2 * ∑ π : Perm (Fin m), invCount π
      = (∑ π : Perm (Fin m), invCount (Fin.revPerm * π)) + ∑ π : Perm (Fin m), invCount π := by
        rw [two_mul, hbij]
    _ = ∑ π : Perm (Fin m), (invCount (Fin.revPerm * π) + invCount π) :=
        Finset.sum_add_distrib.symm
    _ = m.factorial * m.choose 2 := by simp [hrev, Fintype.card_perm]

private lemma two_mul_sum_range_id (m : ℕ) :
    2 * ∑ j ∈ Finset.range (m + 1), j = m * (m + 1) := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Six times $\sum_{j=0}^m j(m - j)$ equals $(m - 1) m (m + 1)$. -/
theorem six_mul_sum_range_mul_sub (m : ℕ) :
    6 * ∑ j ∈ Finset.range (m + 1), j * (m - j) = (m - 1) * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero, Finset.sum_congr rfl
      fun j hj ↦ show j * (m + 1 - j) = j * (m - j) + j by
        have := Finset.mem_range_succ_iff.mp hj; rw [show m + 1 - j = (m - j) + 1 by omega]; ring,
      Finset.sum_add_distrib, mul_add, ih,
      show 6 * ∑ j ∈ Finset.range (m + 1), j = 3 * (2 * ∑ j ∈ Finset.range (m + 1), j) by ring,
      two_mul_sum_range_id]
    cases m
    · simp
    · simp; ring

/-- Closed-form evaluation $\sum_{j=0}^{m} j (m - j) = \frac{(m - 1) m (m + 1)}{6}$. -/
theorem sum_range_mul_sub (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), j * (m - j) = (m - 1) * m * (m + 1) / 6 :=
  (Nat.mul_div_cancel_left _ (by decide : 0 < 6)).symm.trans
    (congrArg (· / 6) (six_mul_sum_range_mul_sub m))

private lemma sum_Icc_choose_mul_choose_gen (n a b : ℕ) :
    ∑ p ∈ Finset.Icc 1 n, (p - 1).choose a * (n - p).choose b = n.choose (a + b + 1) := by
  have hsum_ch : ∀ m : ℕ, ∑ p ∈ Finset.range (m + 1), p.choose a = (m + 1).choose (a + 1) := by
    intro m; induction m with
    | zero => cases a <;> simp [Nat.choose_eq_zero_of_lt]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, add_comm ((m + 1).choose _), ← Nat.choose_succ_succ]
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
      ext p; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, Finset.sum_insert (by simp)]
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      have hbij : ∑ p ∈ Finset.Icc 1 n, (p - 1).choose a = ∑ p ∈ Finset.range n, p.choose a :=
        Finset.sum_bij (fun p _ ↦ p - 1)
          (fun _ hp ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega))
          (fun _ h1 _ h2 h ↦ by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun q hq ↦ ⟨q + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hq⟩,
            by simp⟩) fun _ _ ↦ rfl
      rw [Nat.add_sub_cancel, hbij, add_comm, ← Finset.sum_range_succ, hsum_ch]
    | succ b =>
      rw [show (n + 1 - 1).choose a * (n + 1 - (n + 1)).choose (b + 1) = 0 by simp, zero_add,
        Finset.sum_congr rfl fun p hp ↦ show (p - 1).choose a * (n + 1 - p).choose (b + 1) =
            (p - 1).choose a * (n - p).choose (b + 1) + (p - 1).choose a * (n - p).choose b by
          have := (Finset.mem_Icc.mp hp).2
          rw [show n + 1 - p = (n - p) + 1 by omega, Nat.choose_succ_succ]; ring,
        Finset.sum_add_distrib, ih (b + 1), ih b,
        show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, add_comm (n.choose (a + b + 2)),
        Nat.choose_succ_succ]

/-- Graham–Knuth–Patashnik binomial convolution identity: for `1 ≤ k ≤ n` and `j ≤ n - k`,
$\sum_{p=1}^n \binom{p-1}{j} \binom{n-p}{n-k-j} = \binom{n}{k-1}$. -/
theorem sum_Icc_choose_mul_choose {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hj : j ≤ n - k) :
    ∑ p ∈ Finset.Icc 1 n, (p - 1).choose j * (n - p).choose (n - k - j) = n.choose (k - 1) := by
  rw [sum_Icc_choose_mul_choose_gen, show j + (n - k - j) + 1 = n - (k - 1) by omega,
    Nat.choose_symm (by omega : k - 1 ≤ n)]

/-- Double-sum reduction over all `k`-subsets `S` and elements `p ∈ S` of any function `f` of
`|(Finset.Iio p) \ S|`. -/
theorem sum_powersetCard_sum_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : ℕ → ℚ) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ p ∈ S, f (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) =
      (n.choose (k - 1) : ℚ) * ∑ j ∈ Finset.range (n - k + 1), f j := by
  let r := n - k + 1
  have hr_eq : n.choose (k - 1) = n.choose r := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ n)]; congr 1; omega
  have hbij :
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ p ∈ S, f (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) =
      ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        ∑ p ∈ T, f (T.filter (· < p)).card := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨insert x.2 x.1ᶜ, x.2⟩)
      (fun ⟨S, p⟩ hx ↦ by
        rcases Finset.mem_sigma.mp hx with ⟨hS, hp⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.mem_insert_self p _⟩
        rw [Finset.card_insert_of_notMem (by simp [hp]), card_compl_fin S,
          (Finset.mem_powersetCard.mp hS).2])
      (fun ⟨S₁, p₁⟩ h1 ⟨S₂, p₂⟩ h2 heq ↦ by
        have hp : p₁ = p₂ := by simpa using congrArg Sigma.snd heq
        have hcomp := congrArg (fun U : Finset (Fin n) ↦ U.erase p₁)
          (show insert p₁ S₁ᶜ = insert p₁ S₂ᶜ by simpa [hp] using congrArg Sigma.fst heq)
        simp only [Finset.erase_insert (by simp [(Finset.mem_sigma.mp h1).2] : p₁ ∉ S₁ᶜ),
          Finset.erase_insert (by simp [hp, (Finset.mem_sigma.mp h2).2] : p₁ ∉ S₂ᶜ)] at hcomp
        exact Sigma.ext (by ext q; have := Finset.ext_iff.mp hcomp q; simp at this; tauto)
          (by simp [hp]))
      (fun ⟨T, p⟩ hT ↦ by
        rcases Finset.mem_sigma.mp hT with ⟨hTcard, hpT⟩
        exact ⟨⟨(T.erase p)ᶜ, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem hpT,
              (Finset.mem_powersetCard.mp hTcard).2]; omega⟩, by simp⟩,
          by simp [compl_compl, Finset.insert_erase hpT]⟩)
      (fun ⟨S, p⟩ _ ↦ congrArg f (congrArg Finset.card (by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_compl]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h2, h1⟩,
          by rintro ⟨rfl | h2, h1⟩; exacts [absurd h1 (lt_irrefl _), ⟨h1, h2⟩]⟩)))
  have hinner : ∀ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      (∑ p ∈ T, f (T.filter (· < p)).card) = ∑ j ∈ Finset.range (n - k + 1), f j := by
    intro T hT; let eT : Fin r ≃o T := T.orderIsoOfFin (Finset.mem_powersetCard.mp hT).2
    rw [← Fin.sum_univ_eq_sum_range f r]
    refine Finset.sum_bij (fun p hp ↦ eT.symm ⟨p, hp⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ by simpa using congrArg (fun a ↦ (eT a).1) heq)
      (fun j _ ↦ ⟨(eT j).1, (eT j).2, by simp⟩) (fun p hp ↦ congrArg f ?_)
    rw [← Fin.card_Iio (eT.symm ⟨p, hp⟩)]
    refine Finset.card_bij (fun q hq ↦ eT.symm ⟨q, (Finset.mem_filter.mp hq).1⟩)
      (fun q hq ↦ by
        rw [Finset.mem_Iio, ← eT.lt_iff_lt, eT.apply_symm_apply, eT.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ heq ↦ by simpa using congrArg (fun a ↦ (eT a).1) heq)
      (fun a ha ↦ ⟨(eT a).1, Finset.mem_filter.mpr ⟨(eT a).2, by
        have hlt := eT.strictMono (Finset.mem_Iio.mp ha)
        rw [eT.apply_symm_apply] at hlt; exact Subtype.mk_lt_mk.mp hlt⟩, by simp⟩)
  rw [hbij, Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr_eq]

/-- Number of permutations of a finite type `α` sending `y` to `v`: `(|α| - 1)!`. -/
theorem card_perm_apply_eq {α : Type*} [Fintype α] [DecidableEq α] (y v : α) :
    (Finset.univ.filter fun τ : Perm α ↦ τ y = v).card = (Fintype.card α - 1).factorial := by
  have e1 : {τ : Perm α // τ y = v} ≃ {τ : Perm α // τ y = y} :=
    { toFun := fun τ ↦ ⟨Equiv.swap v y * τ.1, by simp [τ.2]⟩
      invFun := fun τ ↦ ⟨Equiv.swap v y * τ.1, by simp [τ.2]⟩
      left_inv := fun τ ↦ Subtype.ext (by simp [← mul_assoc])
      right_inv := fun τ ↦ Subtype.ext (by simp [← mul_assoc]) }
  have e2 : Perm {z : α // z ≠ y} ≃ {τ : Perm α // τ y = y} :=
    (Equiv.Perm.subtypeEquivSubtypePerm (· ≠ y)).trans (Equiv.subtypeEquivRight fun τ ↦
      ⟨fun h ↦ h y (not_not.mpr rfl), fun hy a ha ↦ (not_not.mp ha).symm ▸ hy⟩)
  rw [← Fintype.card_subtype, Fintype.card_congr (e1.trans e2.symm), Fintype.card_perm,
    Fintype.card_of_subtype (({y} : Finset α)ᶜ) (fun _ ↦ by simp), Finset.card_compl,
    Finset.card_singleton]

/-- Total internal inversions `a(n, k)` among the `n - k` non-fixed positions across all
`k`-element fixed subsets. -/
def aTerm (n k : ℕ) : ℕ := n.choose k * ∑ π : Perm (Fin (n - k)), invCount π

theorem aTerm_def (n k : ℕ) :
    aTerm n k = n.choose k * ∑ π : Perm (Fin (n - k)), invCount π := by rfl

theorem aTerm_eq_rat {n k : ℕ} (hk : k ≤ n) :
    (aTerm n k : ℚ) =
      ((n - k : ℚ) * (n - k - 1 : ℚ) * (n.factorial : ℚ)) / (4 * (k.factorial : ℚ)) := by
  have hq : (2 : ℚ) * (aTerm n k : ℚ) =
      (n.choose k : ℚ) * ((n - k).factorial : ℚ) * ((n - k).choose 2 : ℚ) := by
    rw [aTerm_def]
    exact_mod_cast (by rw [mul_left_comm, two_mul_sum_invCount_perm (n - k), mul_assoc])
  have hchoose2 : (2 : ℚ) * ((n - k).choose 2 : ℚ) = (n - k : ℚ) * (n - k - 1 : ℚ) := by
    have hnat : 2 * (n - k).choose 2 = (n - k) * ((n - k) - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    cases hm : n - k with
    | zero => rw [show (n : ℚ) = (k : ℚ) by exact_mod_cast (by omega : n = k)]; simp
    | succ m =>
      have hq' : (2 : ℚ) * ((m + 1).choose 2 : ℚ) = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
        exact_mod_cast (by simpa [hm] using hnat)
      rw [hq', show (n : ℚ) - (k : ℚ) = ((m + 1 : ℕ) : ℚ) by rw [← Nat.cast_sub hk, hm]]
      push_cast; ring
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfact : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [hk0]
  linear_combination 2 * (k.factorial : ℚ) * hq +
    (n.choose k : ℚ) * ((n - k).factorial : ℚ) * (k.factorial : ℚ) * hchoose2 +
    (n - k : ℚ) * (n - k - 1 : ℚ) * hfact

/-- Total relative inversions `b(n, k)` between fixed and non-fixed positions across all
`k`-element fixed subsets. -/
def bTerm (n k : ℕ) : ℕ :=
  2 * (n - k - 1).factorial *
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ p ∈ S,
        let j := (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card
        j * (n - k - j)

theorem bTerm_def (n k : ℕ) :
    bTerm n k = 2 * (n - k - 1).factorial *
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ p ∈ S,
          (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card *
            (n - k - (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) := by rfl

@[simp] theorem bTerm_zero_right (n : ℕ) : bTerm n 0 = 0 := by simp [bTerm_def]
@[simp] theorem bTerm_self (n : ℕ) : bTerm n n = 0 := by simp [bTerm_def]

theorem bTerm_eq_rat {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (bTerm n k : ℚ) = ((n - k - 1 : ℚ) * (n.factorial : ℚ)) / (3 * ((k - 1).factorial : ℚ)) := by
  rw [bTerm_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  simp only [Nat.cast_sum]
  have hq6 : (6 : ℚ) * ∑ j ∈ Finset.range (n - k + 1), ((j * (n - k - j) : ℕ) : ℚ) =
      ((n - k - 1 : ℕ) : ℚ) * ((n - k : ℕ) : ℚ) * ((n - k + 1 : ℕ) : ℚ) := by
    exact_mod_cast six_mul_sum_range_mul_sub (n - k)
  rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one] at hq6
  rw [sum_powersetCard_sum_mem hk1 hkn.le (fun j : ℕ ↦ ((j * (n - k - j) : ℕ) : ℚ)),
    show (∑ j ∈ Finset.range (n - k + 1), ((j * (n - k - j) : ℕ) : ℚ)) =
      (n - k - 1 : ℚ) * (n - k : ℚ) * (n - k + 1 : ℚ) / 6 by linarith]
  have hk10 : ((k - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hfact_nk : ((n - k - 1).factorial : ℚ) * (n - k : ℚ) * (n - k + 1 : ℚ) =
      ((n - (k - 1)).factorial : ℚ) := by
    have hnat : (n - k - 1).factorial * (n - k) * (n - k + 1) = (n - (k - 1)).factorial := by
      cases hm : n - k with
      | zero => omega
      | succ m => rw [show n - (k - 1) = m + 2 by omega]; simp [Nat.factorial_succ]; ring
    have hq : ((n - k - 1).factorial : ℚ) * ((n - k : ℕ) : ℚ) * ((n - k + 1 : ℕ) : ℚ) =
        ((n - (k - 1)).factorial : ℚ) := by exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one] at hq
  have hchoose_fac : (n.choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
      ((n - (k - 1)).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n)
  field_simp [hk10]
  linear_combination 6 * (n - k - 1 : ℚ) * (n.choose (k - 1) : ℚ) *
    ((k - 1).factorial : ℚ) * hfact_nk + 6 * (n - k - 1 : ℚ) * hchoose_fac

/-- Number of permutations fixing `S` whose image of `y ∉ S` satisfies `P`. -/
theorem card_permFixedOn_pred {n : ℕ} (S : Finset (Fin n)) {y : Fin n} (hy : y ∉ S)
    (P : Fin n → Prop) [DecidablePred P] :
    ((permFixedOn n S).filter fun π : Perm (Fin n) ↦ P (π y)).card =
      (Sᶜ.filter P).card * (n - S.card - 1).factorial := by
  have hmaps : ∀ π ∈ (permFixedOn n S).filter (fun π ↦ P (π y)), π y ∈ Sᶜ.filter P := fun π hπ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hm ↦
      hy (π.injective ((mem_permFixedOn_iff n S π).mp (Finset.mem_filter.mp hπ).1 (π y) hm) ▸ hm),
      (Finset.mem_filter.mp hπ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ v ∈ Sᶜ.filter P,
      (((permFixedOn n S).filter (fun π ↦ P (π y))).filter fun π ↦ π y = v).card =
        (n - S.card - 1).factorial := fun v hv ↦ by
    have hv' : v ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hv).1
    let y' := (complOrderIso S).symm ⟨y, Finset.mem_compl.mpr hy⟩
    let v' := (complOrderIso S).symm ⟨v, Finset.mem_compl.mpr hv'⟩
    have hy' : (complOrderIso S y').1 = y :=
      congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
    have hv'' : (complOrderIso S v').1 = v :=
      congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
    rw [show ((permFixedOn n S).filter (fun π ↦ P (π y))).filter (fun π ↦ π y = v) =
        (permFixedOn n S).filter (fun π ↦ π y = v) by
      ext π; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ (Finset.mem_filter.mp hv).2⟩, h.2⟩⟩,
      show ((permFixedOn n S).filter fun π ↦ π y = v).card =
        (Finset.univ.filter fun τ : Perm (Fin (n - S.card)) ↦ τ y' = v').card from
      Finset.card_bij (fun π hπ ↦ permFixedOnEquiv n S ⟨π, (Finset.mem_filter.mp hπ).1⟩)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (complOrderIso S).injective (Subtype.ext (by
            rw [complOrderIso_permFixedOnEquiv_apply S ⟨π, (Finset.mem_filter.mp hπ).1⟩ y',
              hy', hv'']; exact (Finset.mem_filter.mp hπ).2))⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val ((permFixedOnEquiv n S).injective heq))
        (fun τ hτ ↦ ⟨((permFixedOnEquiv n S).symm τ).1, Finset.mem_filter.mpr
          ⟨((permFixedOnEquiv n S).symm τ).2, by
            rw [← hy', permFixedOnEquiv_symm_apply_compl S τ y',
              (Finset.mem_filter.mp hτ).2, hv'']⟩,
          (permFixedOnEquiv n S).apply_symm_apply τ⟩),
      card_perm_apply_eq, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Complement count `{q ∉ S | x < q}` in terms of `{q < x | q ∉ S}` when `x ∈ S`. -/
theorem card_compl_gt_eq {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) :
    (Sᶜ.filter fun q : Fin n ↦ x < q).card =
      n - S.card - (Finset.univ.filter fun q : Fin n ↦ q < x ∧ q ∉ S).card := by
  have hdisj : Disjoint (Sᶜ.filter fun q : Fin n ↦ q < x) (Sᶜ.filter fun q : Fin n ↦ x < q) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : (Sᶜ.filter fun q : Fin n ↦ q < x) ∪ (Sᶜ.filter fun q : Fin n ↦ x < q) = Sᶜ := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
    refine ⟨by rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq, fun hq ↦ ?_⟩
    rcases lt_trichotomy q x with hlt | rfl | hgt
    exacts [Or.inl ⟨hq, hlt⟩, absurd hx hq, Or.inr ⟨hq, hgt⟩]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    show Sᶜ.filter (fun q : Fin n ↦ q < x) = Finset.univ.filter fun q ↦ q < x ∧ q ∉ S by
      ext q; simp [and_comm], card_compl_fin S] at hcard; omega

/-- Pair-count identity over `permFixedOn n S` for `(x ∈ S, y ∉ S, Q x y ∧ P x (π y))`. -/
theorem sum_permFixedOn_pair_rel {n : ℕ} (S : Finset (Fin n)) (Q P : Fin n → Fin n → Prop)
    [DecidableRel Q] [DecidableRel P] :
    (∑ π ∈ permFixedOn n S, (Finset.univ.filter fun q : Fin n × Fin n ↦
      q.1 ∈ S ∧ q.2 ∉ S ∧ Q q.1 q.2 ∧ P q.1 (π q.2)).card) =
      (n - S.card - 1).factorial *
        ∑ x ∈ S, (Sᶜ.filter (Q x)).card * (Sᶜ.filter (P x)).card := by
  let T := (S ×ˢ Sᶜ).filter fun q : Fin n × Fin n ↦ Q q.1 q.2
  have hcard : ∀ π : Perm (Fin n),
      (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 ∈ S ∧ q.2 ∉ S ∧ Q q.1 q.2 ∧ P q.1 (π q.2)).card =
        ∑ q ∈ T, if P q.1 (π q.2) then 1 else 0 := fun π ↦ by
    rw [← Finset.card_filter]; congr 1; ext ⟨x, y⟩; simp [T, Finset.mem_product, and_assoc]
  simp_rw [hcard]; rw [Finset.sum_comm]
  have hq : ∀ q ∈ T, (∑ π ∈ permFixedOn n S, if P q.1 (π q.2) then 1 else 0) =
      (Sᶜ.filter (P q.1)).card * (n - S.card - 1).factorial := fun q hqT ↦ by
    have hq2 : q.2 ∉ S :=
      Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqT).1).2
    rw [← Finset.card_filter, card_permFixedOn_pred S hq2 (P q.1)]
  rw [Finset.sum_congr rfl hq, Finset.sum_filter, Finset.sum_product]
  have hx : ∀ x ∈ S, (∑ y ∈ Sᶜ,
      if Q x y then (Sᶜ.filter (P x)).card * (n - S.card - 1).factorial else 0) =
      (n - S.card - 1).factorial *
        ((Sᶜ.filter (Q x)).card * (Sᶜ.filter (P x)).card) := fun x _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl hx, ← Finset.mul_sum]

/-- Order-preserving bijection transfers internal inversions on `Sᶜ` to `permFixedOnEquiv`. -/
theorem card_compl_inv_permFixedOn {n : ℕ} (S : Finset (Fin n))
    (π : {π : Perm (Fin n) // π ∈ permFixedOn n S}) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ π.1 p.2 < π.1 p.1).card =
      invCount (permFixedOnEquiv n S π) := by
  rw [invCount_def]; symm
  refine Finset.card_bij (fun q _ ↦ ((complOrderIso S q.1).1, (complOrderIso S q.2).1))
    (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨-, hab, hτ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_compl.mp (complOrderIso S q.1).2,
        Finset.mem_compl.mp (complOrderIso S q.2).2,
        (complOrderIso_apply_lt_iff S q.1 q.2).mpr hab, ?_⟩
      rw [← complOrderIso_permFixedOnEquiv_apply S π q.1,
        ← complOrderIso_permFixedOnEquiv_apply S π q.2]
      exact (complOrderIso_apply_lt_iff S _ _).mpr hτ)
    (fun _ _ _ _ heq ↦ Prod.ext
      ((complOrderIso S).injective (Subtype.ext (congrArg Prod.fst heq)))
      ((complOrderIso S).injective (Subtype.ext (congrArg Prod.snd heq))))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨-, hi, hj, hij, hpi⟩
      let a := (complOrderIso S).symm ⟨p.1, Finset.mem_compl.mpr hi⟩
      let b := (complOrderIso S).symm ⟨p.2, Finset.mem_compl.mpr hj⟩
      have ha : (complOrderIso S a).1 = p.1 :=
        congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
      have hb : (complOrderIso S b).1 = p.2 :=
        congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (complOrderIso_apply_lt_iff S a b).mp (by rwa [ha, hb]),
        (complOrderIso_apply_lt_iff S _ _).mp (by
          rw [complOrderIso_permFixedOnEquiv_apply, complOrderIso_permFixedOnEquiv_apply,
            ha, hb]; exact hpi)⟩, Prod.ext ha hb⟩)

/-- Exact PIE decomposition of $\sum_{|S|=k} \sum_{\pi \text{ fixes } S} \mathrm{inv}(\pi)$ into
`aTerm n k + bTerm n k`. -/
theorem sum_invCount_permFixedOn_eq (n k : ℕ) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ π ∈ permFixedOn n S, invCount π) = aTerm n k + bTerm n k := by
  have hS_split : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (∑ π ∈ permFixedOn n S, invCount π) =
        (∑ τ : Perm (Fin (n - k)), invCount τ) +
          2 * (n - k - 1).factorial *
            ∑ p ∈ S, (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card *
              (n - k - (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) := by
    intro S hS; have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hinv_add : ∀ π : {π : Perm (Fin n) // π ∈ permFixedOn n S},
        invCount π.1 = invCount (permFixedOnEquiv n S π) +
          (Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ π.1 p.2 < p.1).card +
          (Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 ∈ S ∧ p.2 ∉ S ∧ p.2 < p.1 ∧ p.1 < π.1 p.2).card := by
      rintro ⟨π, hπ⟩
      have hfix : ∀ i ∈ S, π i = i := (mem_permFixedOn_iff n S π).mp hπ
      let I1 := Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ π p.2 < π p.1
      let I2 := Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ π p.2 < p.1
      let I3 := Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ∉ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 < π p.1
      have hI3 : I3.card = (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 ∈ S ∧ p.2 ∉ S ∧ p.2 < p.1 ∧ p.1 < π p.2).card :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun _ hp ↦ by rcases Finset.mem_filter.mp hp with ⟨-, h1, h2, h3, h4⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3, h4⟩)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun q hq ↦ ⟨(q.2, q.1), by
            rcases Finset.mem_filter.mp hq with ⟨-, h1, h2, h3, h4⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3, h4⟩, rfl⟩)
      have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1) =
          I1 ∪ I2 ∪ I3 := by
        ext ⟨i, j⟩
        simp only [I1, I2, I3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hij, hpi⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
          · rw [hfix i hi, hfix j hj] at hpi; exact absurd hpi (lt_asymm hij)
          · rw [hfix i hi] at hpi; exact Or.inl (Or.inr ⟨hi, hj, hij, hpi⟩)
          · rw [hfix j hj] at hpi; exact Or.inr ⟨hi, hj, hij, hpi⟩
          · exact Or.inl (Or.inl ⟨hi, hj, hij, hpi⟩)
        · rcases h with ((⟨_, _, hij, hpi⟩ | ⟨hi, _, hij, hpi⟩) | ⟨_, hj, hij, hpi⟩)
          · exact ⟨hij, hpi⟩
          · rw [hfix i hi]; exact ⟨hij, hpi⟩
          · rw [hfix j hj]; exact ⟨hij, hpi⟩
      have hd12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hd123 : Disjoint (I1 ∪ I2) I3 := Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
        rcases Finset.mem_union.mp h12 with h1 | h2
        exacts [(Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h3).2.2.1,
          (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h3).2.2.1]
      rw [invCount_def, hunion, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12, card_compl_inv_permFixedOn S ⟨π, hπ⟩, hI3]
    have hsplit : (∑ π ∈ permFixedOn n S, invCount π) =
        (∑ π : {π : Perm (Fin n) // π ∈ permFixedOn n S}, invCount (permFixedOnEquiv n S π)) +
          (∑ π ∈ permFixedOn n S, (Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ π p.2 < p.1).card) +
          (∑ π ∈ permFixedOn n S, (Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 ∈ S ∧ p.2 ∉ S ∧ p.2 < p.1 ∧ p.1 < π p.2).card) := by
      rw [← Finset.sum_coe_sort (permFixedOn n S) (fun π ↦ invCount π),
        ← Finset.sum_coe_sort (permFixedOn n S), ← Finset.sum_coe_sort (permFixedOn n S),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ hinv_add π
    have hsum1 : (∑ π : {π : Perm (Fin n) // π ∈ permFixedOn n S},
        invCount (permFixedOnEquiv n S π)) = ∑ τ : Perm (Fin (n - k)), invCount τ := by
      rw [Fintype.sum_equiv (permFixedOnEquiv n S) _ (fun τ ↦ invCount τ) fun _ ↦ rfl, hScard]
    have hlt_eq : ∀ x : Fin n, Sᶜ.filter (· < x) =
        Finset.univ.filter fun q : Fin n ↦ q < x ∧ q ∉ S := fun x ↦ by ext q; simp [and_comm]
    rw [hsplit, hsum1, sum_permFixedOn_pair_rel S (· < ·) (fun x v ↦ v < x),
      sum_permFixedOn_pair_rel S (fun x y ↦ y < x) (· < ·), hScard]
    have h1 : (∑ x ∈ S, (Sᶜ.filter (x < ·)).card * (Sᶜ.filter (· < x)).card) =
        ∑ p ∈ S, (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card *
          (n - k - (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [card_compl_gt_eq S hx, hlt_eq x, hScard, mul_comm]
    have h2 : (∑ x ∈ S, (Sᶜ.filter (· < x)).card * (Sᶜ.filter (x < ·)).card) =
        ∑ p ∈ S, (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card *
          (n - k - (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [card_compl_gt_eq S hx, hlt_eq x, hScard]
    rw [h1, h2]; ring
  rw [Finset.sum_congr rfl hS_split, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
    aTerm_def, bTerm_def]

/-- Rational evaluation of $\sum_{|S|=k} \sum_{\pi \text{ fixes } S} \mathrm{inv}(\pi)$ for
`k < n`. -/
theorem sum_invCount_permFixedOn_rat {n k : ℕ} (hk : k < n) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ π ∈ permFixedOn n S, (invCount π : ℚ)) =
      (n.factorial : ℚ) / 12 *
        ((n - k - 1 : ℚ) * (3 * n + k : ℚ) / (k.factorial : ℚ)) := by
  have hcast :
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ π ∈ permFixedOn n S, (invCount π : ℚ)) = ((aTerm n k + bTerm n k : ℕ) : ℚ) := by
    rw [← sum_invCount_permFixedOn_eq n k]; push_cast; rfl
  rw [hcast, Nat.cast_add, aTerm_eq_rat hk.le]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [bTerm_zero_right, Nat.cast_zero, add_zero]
    simp only [sub_zero, add_zero, Nat.factorial_zero, Nat.cast_one]; ring
  · rw [bTerm_eq_rat hk1 hk]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      conv_lhs => rw [hk_eq, Nat.factorial_succ]
      push_cast; rw [hk_eq]; push_cast; ring
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk10 : ((k - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    field_simp [hk0, hk10]; rw [hkfac]; ring

/-- **Theorem (`\ref{theo41}`)** for the total number of inversions in all classical derangements
of size `n`: $t_n^{(1)} = \frac{n!}{12} \sum_{k=0}^{n-1} (-1)^k \frac{(3n + k)(n - k - 1)}{k!}$.
-/
theorem totalDerangementInv_one (n : ℕ) :
    (totalDerangementInv 1 n : ℚ) =
      (n.factorial : ℚ) / 12 *
        ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ k * ((3 * n + k : ℚ) * (n - k - 1 : ℚ)) / (k.factorial : ℚ) := by
  rw [totalDerangementInv_def, Nat.cast_sum,
    sum_coloredDerangements_pie_powersetCard (R := ℚ) 1 n (fun σ ↦ (σ.coloredInv : ℚ))]
  have hS_eq : ∀ S : Finset (Fin n),
      (∑ σ ∈ coloredFixedOn 1 n S, (σ.coloredInv : ℚ)) =
        ∑ π ∈ permFixedOn n S, (invCount π : ℚ) := fun S ↦
    Finset.sum_bij (fun σ _ ↦ σ.perm)
      (fun σ hσ ↦ (mem_permFixedOn_iff n S σ.perm).mpr fun i hi ↦
        ((mem_coloredFixedOn_iff 1 n S σ).mp hσ i hi).1)
      (fun _ _ _ _ heq ↦ ColoredPerm.ext heq (funext fun _ ↦ Subsingleton.elim _ _))
      (fun π hπ ↦ ⟨⟨π, fun _ ↦ 0⟩, (mem_coloredFixedOn_iff 1 n S _).mpr fun i hi ↦
        ⟨(mem_permFixedOn_iff n S π).mp hπ i hi, rfl⟩, rfl⟩)
      (fun σ _ ↦ by rw [coloredInv_one_left])
  simp_rw [hS_eq]; rw [Finset.sum_range_succ]
  have hlast : (-1 : ℚ) ^ n *
      ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin n)),
        ∑ π ∈ permFixedOn n S, (invCount π : ℚ) = 0 := by
    have huniv : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      ext S; rw [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨_, hc⟩ ↦ Finset.eq_univ_of_card S (by simpa using hc),
        fun h ↦ ⟨fun _ _ ↦ Finset.mem_univ _, h ▸ Finset.card_fin n⟩⟩
    have hperm_one : permFixedOn n Finset.univ = {1} := by
      ext π; rw [mem_permFixedOn_iff, Finset.mem_singleton, Equiv.Perm.ext_iff]; simp
    rw [huniv, Finset.sum_singleton, hperm_one, Finset.sum_singleton, invCount_perm_one,
      Nat.cast_zero, mul_zero]
  rw [hlast, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [sum_invCount_permFixedOn_rat (Finset.mem_range.mp hk)]; ring

end TotalDerangementInvOne

end Papers.arxiv_2505_01550
