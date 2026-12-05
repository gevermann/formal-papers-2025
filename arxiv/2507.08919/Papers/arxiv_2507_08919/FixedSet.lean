module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "Communication complexity
   of pointer chasing via the fixed-set lemma", arXiv:2507.08919,
   https://arxiv.org/abs/2507.08919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2507_08919.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fixed-set lemma and liveness bounds

This module proves the combinatorial core of Emanuele Viola, *Communication complexity of pointer
chasing via the fixed-set lemma* (`arXiv:2507.08919`, `pointer-chasing-fixed-set.tex:90-124`):

* the density upper bound `unfixedDensity A F ≤ 1` for sets fixed on `F`;
* the fixed-set lemma (`exists_fixedSet_all_alive`): iteratively fixing non-alive coordinates
  increases the unfixed density by a factor of `2` per fixed coordinate until every unfixed
  coordinate is alive;
* the heavy alive fiber lemma (`exists_alive_fiber_card_ge`): when `A[p₀]` is alive and
  `|F'| ≤ n / 4`, some unfixed coordinate `i ∉ F'` satisfies `ℙ_{a ∈ A}[a[p₀] = i] ≥ 1 / (2n)`;
* the base-case liveness lemma (`exists_ne_of_isAlive_of_isBalancedBit`): no balanced bit of an
  alive coordinate is constant;
* the message-tree averaging lemma (`BitTree.exists_leaf_subset_card_ge`).

## Main results

* `Papers.arxiv_2507_08919.unfixedDensity_le_one`: fixed sets have unfixed density at most `1`.
* `Papers.arxiv_2507_08919.exists_fixedSet_all_alive_with`,
  `Papers.arxiv_2507_08919.exists_fixedSet_all_alive`: the fixed-set lemma.
* `Papers.arxiv_2507_08919.exists_alive_fiber_card_ge`: extracting a dense fiber avoiding a small
  fixed set `F'`.
* `Papers.arxiv_2507_08919.exists_ne_of_isAlive_of_isBalancedBit`: base-case impossibility.
* `Papers.arxiv_2507_08919.BitTree.exists_leaf_subset_card_ge`: fixing the heaviest message leaf
  in a prefix-free binary tree.
-/

public section

namespace Papers.arxiv_2507_08919

/-! ### Cardinality and density bounds for fixed sets -/

/-- If `A ⊆ (ι → α)` is fixed on `F`, then `|A| ≤ |α| ^ (|ι| - |F|)`. -/
theorem card_le_of_isFixedOn {ι α : Type*} [Fintype ι] [Fintype α]
    {A : Finset (ι → α)} {F : Finset ι} (hfix : IsFixedOn A F) :
    A.card ≤ Fintype.card α ^ (Fintype.card ι - F.card) := by
  classical
  let res : (ι → α) → ({i : ι // i ∉ F} → α) := fun a i ↦ a i.1
  have hinj : Set.InjOn res (A : Set (ι → α)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    funext i
    by_cases hi : i ∈ F
    · obtain ⟨v, hv⟩ := hfix.exists_const hi
      rw [hv a₁ ha₁, hv a₂ ha₂]
    · exact congrFun heq ⟨i, hi⟩
  calc A.card = (A.image res).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({i : ι // i ∉ F} → α) := Finset.card_le_univ _
    _ = Fintype.card α ^ Fintype.card {i : ι // i ∉ F} := Fintype.card_fun
    _ = Fintype.card α ^ (Fintype.card ι - F.card) := by
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Any set fixed on `F` has unfixed density at most `1`. -/
theorem unfixedDensity_le_one {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {A : Finset (ι → α)} {F : Finset ι} (hfix : IsFixedOn A F) :
    unfixedDensity A F ≤ 1 := by
  rw [unfixedDensity_eq]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card) := by
    positivity
  rw [div_le_one hpos]
  exact_mod_cast card_le_of_isFixedOn hfix

/-- If `unfixedDensity A F` is strictly positive, then `A` is nonempty. -/
theorem nonempty_of_unfixedDensity_pos {ι α : Type*} [Fintype ι] [Fintype α]
    {A : Finset (ι → α)} {F : Finset ι} (h : 0 < unfixedDensity A F) :
    A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hA
  rw [hA, unfixedDensity_eq, Finset.card_empty, Nat.cast_zero, zero_div] at h
  exact lt_irrefl 0 h

/-- The full space `Finset.univ` with no fixed coordinates has unfixed density `1`. -/
theorem unfixedDensity_univ_empty {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [Nonempty α] :
    unfixedDensity (Finset.univ : Finset (ι → α)) ∅ = 1 := by
  rw [unfixedDensity_eq, Finset.card_univ, Fintype.card_fun, Finset.card_empty, Nat.sub_zero,
    Nat.cast_pow]
  have hne : (Fintype.card α : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  exact div_self hne

/-- When `|α| ≥ 2`, every coordinate in the full space `Finset.univ` is alive. -/
theorem isAlive_univ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (i : ι) :
    IsAlive (Finset.univ : Finset (ι → α)) i := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine IsAlive.mk Finset.univ_nonempty (fun v ↦ ?_)
  have hcard : (Finset.univ.filter (fun a : ι → α ↦ a i = v)).card =
      Fintype.card α ^ (Fintype.card ι - 1) := by
    let e : {a : ι → α // a i = v} ≃ ({j : ι // j ≠ i} → α) :=
      { toFun := fun a j ↦ a.1 j.1
        invFun := fun f ↦
          ⟨fun j ↦ if hj : j = i then v else f ⟨j, hj⟩, by simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          apply Subtype.ext
          funext j
          by_cases hj : j = i
          · subst hj; simp [ha]
          · simp [hj]
        right_inv := fun f ↦ by
          funext ⟨j, hj⟩
          simp [hj] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_unique (α := {x // x = i})]
  have hi_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hpow : (Fintype.card α : ℝ) ^ Fintype.card ι =
      (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * (Fintype.card α : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hi_pos]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, hpow]
  have hne : (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  rw [← div_div, div_self hne]
  exact div_lt_div_of_pos_right (by norm_num) hα_pos

/-- When `|α| ≥ 2`, an alive coordinate cannot belong to the fixed set `F`. -/
theorem not_mem_of_isAlive {ι α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {F : Finset ι} {i : ι}
    (hα : 2 ≤ Fintype.card α) (hfix : IsFixedOn A F) (halive : IsAlive A i) :
    i ∉ F := by
  intro hiF
  obtain ⟨v, hv⟩ := hfix.exists_const hiF
  have hfilt : A.filter (fun a ↦ a i = v) = A :=
    Finset.filter_true_of_mem (fun a ha ↦ hv a ha)
  have hlt := halive.prob_lt v
  rw [hfilt] at hlt
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr halive.nonempty.card_pos
  rw [div_self hApos.ne'] at hlt
  have hle : (2 : ℝ) / (Fintype.card α : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hα
  linarith

/-! ### The fixed-set lemma -/

private theorem fixedSet_step {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq ι] [DecidableEq α]
    {c : ℝ} (hc : 0 < c) {B : Finset (ι → α)} {F : Finset ι}
    (hB : B.Nonempty) (hfix : IsFixedOn B F)
    {i : ι} (hiF : i ∉ F) (hnot : ¬IsAliveWith c B i) :
    ∃ B₁ : Finset (ι → α), B₁ ⊆ B ∧ B₁.Nonempty ∧ IsFixedOn B₁ (insert i F) ∧
      c * unfixedDensity B F ≤ unfixedDensity B₁ (insert i F) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hαpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∃ v : α, c / (Fintype.card α : ℝ) ≤
      ((B.filter (fun b ↦ b i = v)).card : ℝ) / (B.card : ℝ) := by
    by_contra hno
    push Not at hno
    exact hnot (IsAliveWith.mk hB hno)
  obtain ⟨v, hv⟩ := hex
  let B₁ := B.filter (fun b ↦ b i = v)
  have hB₁_sub : B₁ ⊆ B := Finset.filter_subset _ _
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := by
    have h1 : 0 < c / (Fintype.card α : ℝ) := div_pos hc hαpos
    have h2 : 0 < (B₁.card : ℝ) / (B.card : ℝ) := lt_of_lt_of_le h1 hv
    exact (div_pos_iff_of_pos_right hBpos).mp h2
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB₁_pos)
  refine ⟨B₁, hB₁_sub, hB₁_ne, hfix.insert_filter i v, ?_⟩
  have hcard_lt : F.card < Fintype.card ι := by
    calc F.card < (insert i F).card := by rw [Finset.card_insert_of_notMem hiF]; omega
      _ ≤ Fintype.card ι := Finset.card_le_univ _
  have hcard_ins : (insert i F).card = F.card + 1 := Finset.card_insert_of_notMem hiF
  have hpow : (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card) =
      (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ (Fintype.card ι - (insert i F).card) := by
    rw [hcard_ins, ← pow_succ']
    congr 1
    omega
  have hmul : c * (B.card : ℝ) ≤ (Fintype.card α : ℝ) * (B₁.card : ℝ) := by
    have hv' := (div_le_div_iff₀ hαpos hBpos).mp hv
    linarith
  rw [unfixedDensity_eq, unfixedDensity_eq, hpow]
  have hden_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ (Fintype.card ι - (insert i F).card) := by
    positivity
  have hden2_pos : (0 : ℝ) <
      (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ (Fintype.card ι - (insert i F).card) :=
    mul_pos hαpos hden_pos
  rw [mul_div_assoc', div_le_div_iff₀ hden2_pos hden_pos]
  nlinarith

/-- **Fixed-set lemma** (general liveness parameter `c > 0`): starting from a nonempty set
`B ⊆ (ι → α)` fixed on `F`, iteratively fixing non-`c`-alive coordinates yields `B' ⊆ B` and
`F' ⊇ F` such that `B'` is fixed on `F'`, every coordinate outside `F'` is `c`-alive in `B'`,
and the unfixed density grows by at least `c ^ (|F'| - |F|)`. -/
theorem exists_fixedSet_all_alive_with {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α]
    {c : ℝ} (hc : 0 < c) (B : Finset (ι → α)) (F : Finset ι)
    (hB : B.Nonempty) (hfix : IsFixedOn B F) :
    ∃ (B' : Finset (ι → α)) (F' : Finset ι),
      B' ⊆ B ∧ B'.Nonempty ∧ F ⊆ F' ∧ IsFixedOn B' F' ∧
      (∀ i, i ∉ F' → IsAliveWith c B' i) ∧
      c ^ (F'.card - F.card) * unfixedDensity B F ≤ unfixedDensity B' F' := by
  classical
  suffices h : ∀ m : ℕ, ∀ (B : Finset (ι → α)) (F : Finset ι),
      Fintype.card ι - F.card = m → B.Nonempty → IsFixedOn B F →
      ∃ (B' : Finset (ι → α)) (F' : Finset ι),
        B' ⊆ B ∧ B'.Nonempty ∧ F ⊆ F' ∧ IsFixedOn B' F' ∧
        (∀ i, i ∉ F' → IsAliveWith c B' i) ∧
        c ^ (F'.card - F.card) * unfixedDensity B F ≤ unfixedDensity B' F' from
    h (Fintype.card ι - F.card) B F rfl hB hfix
  intro m
  induction m with
  | zero =>
    intro B F hm hB hfix
    refine ⟨B, F, Finset.Subset.rfl, hB, Finset.Subset.rfl, hfix, fun i hi ↦ ?_, by simp⟩
    have hlt : F.card < Fintype.card ι := by
      calc F.card < (insert i F).card := by rw [Finset.card_insert_of_notMem hi]; omega
        _ ≤ Fintype.card ι := Finset.card_le_univ _
    omega
  | succ m ih =>
    intro B F hm hB hfix
    by_cases hall : ∀ i, i ∉ F → IsAliveWith c B i
    · exact ⟨B, F, Finset.Subset.rfl, hB, Finset.Subset.rfl, hfix, hall, by simp⟩
    · push Not at hall
      obtain ⟨i, hiF, hnot⟩ := hall
      obtain ⟨B₁, hB₁_sub, hB₁_ne, hB₁_fix, hB₁_dens⟩ := fixedSet_step hc hB hfix hiF hnot
      have hcard_ins : (insert i F).card = F.card + 1 := Finset.card_insert_of_notMem hiF
      have hm₁ : Fintype.card ι - (insert i F).card = m := by omega
      obtain ⟨B', F', hB'_sub, hB'_ne, hF'_sub, hF'_fix, hF'_alive, hF'_dens⟩ :=
        ih B₁ (insert i F) hm₁ hB₁_ne hB₁_fix
      have hF_sub : F ⊆ F' := (Finset.subset_insert i F).trans hF'_sub
      have hF_card_le : F.card + 1 ≤ F'.card := by
        simpa only [hcard_ins] using Finset.card_le_card hF'_sub
      have hexp : F'.card - (insert i F).card + 1 = F'.card - F.card := by omega
      refine ⟨B', F', hB'_sub.trans hB₁_sub, hB'_ne, hF_sub, hF'_fix, hF'_alive, ?_⟩
      calc c ^ (F'.card - F.card) * unfixedDensity B F
          = c ^ (F'.card - (insert i F).card + 1) * unfixedDensity B F := by rw [hexp]
        _ = c ^ (F'.card - (insert i F).card) * (c * unfixedDensity B F) := by
          rw [pow_succ, mul_assoc]
        _ ≤ c ^ (F'.card - (insert i F).card) * unfixedDensity B₁ (insert i F) :=
          mul_le_mul_of_nonneg_left hB₁_dens (pow_nonneg hc.le _)
        _ ≤ unfixedDensity B' F' := hF'_dens

/-- **Fixed-set lemma** (`c = 2`, `pointer-chasing-fixed-set.tex:100-112`): iteratively fixing
non-alive coordinates yields `B' ⊆ B` and `F' ⊇ F` where every unfixed coordinate is alive and
the unfixed density increases by at least `2 ^ (|F'| - |F|)`. -/
theorem exists_fixedSet_all_alive {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α]
    (B : Finset (ι → α)) (F : Finset ι) (hB : B.Nonempty) (hfix : IsFixedOn B F) :
    ∃ (B' : Finset (ι → α)) (F' : Finset ι),
      B' ⊆ B ∧ B'.Nonempty ∧ F ⊆ F' ∧ IsFixedOn B' F' ∧
      (∀ i, i ∉ F' → IsAlive B' i) ∧
      (2 : ℝ) ^ (F'.card - F.card) * unfixedDensity B F ≤ unfixedDensity B' F' := by
  obtain ⟨B', F', h1, h2, h3, h4, h5, h6⟩ :=
    exists_fixedSet_all_alive_with (c := 2) (by norm_num) B F hB hfix
  exact ⟨B', F', h1, h2, h3, h4, fun i hi ↦ (isAlive_iff_isAliveWith B' i).mpr (h5 i hi), h6⟩

/-! ### Heavy alive fiber extraction and base-case liveness -/

/-- If `A[p₀]` is alive and `|F'| ≤ n / 4`, then `ℙ_{a ∈ A}[a[p₀] ∉ F'] ≥ 1 / 2`, so some
`i ∉ F'` has fiber size `≥ |A| / (2n)` (`pointer-chasing-fixed-set.tex:115-118`). -/
theorem exists_alive_fiber_card_ge {n : ℕ} (hn : 0 < n)
    {A : Finset (Fin n → Fin n)} {p₀ : Fin n} {F' : Finset (Fin n)}
    (halive : IsAlive A p₀) (hF' : (F'.card : ℝ) ≤ (n : ℝ) / 4) :
    ∃ i : Fin n, i ∉ F' ∧
      (A.card : ℝ) / (2 * (n : ℝ)) ≤ ((A.filter (fun a ↦ a p₀ = i)).card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr halive.nonempty.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpart : ∀ S : Finset (Fin n),
      (A.filter (fun a ↦ a p₀ ∈ S)).card =
        ∑ i ∈ S, (A.filter (fun a ↦ a p₀ = i)).card := by
    intro S
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨ha, hS⟩
        exact ⟨a p₀, hS, ha, rfl⟩
      · rintro ⟨_, hS, ha, rfl⟩
        exact ⟨ha, hS⟩
    · intro i _ j _ hij
      exact Finset.disjoint_filter.mpr (fun a _ h1 h2 ↦ hij (h1.symm.trans h2))
  have hbound_each : ∀ i : Fin n,
      ((A.filter (fun a ↦ a p₀ = i)).card : ℝ) ≤ 2 * (A.card : ℝ) / (n : ℝ) := by
    intro i
    have hlt := halive.prob_lt i
    rw [Fintype.card_fin] at hlt
    have h1 := (div_lt_div_iff₀ hApos hn_pos).mp hlt
    rw [le_div_iff₀ hn_pos]
    linarith
  have hin_le : ((A.filter (fun a ↦ a p₀ ∈ F')).card : ℝ) ≤ (A.card : ℝ) / 2 := by
    rw [hpart F', Nat.cast_sum]
    calc ∑ i ∈ F', ((A.filter (fun a ↦ a p₀ = i)).card : ℝ)
        ≤ ∑ _i ∈ F', (2 * (A.card : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum (fun i _ ↦ hbound_each i)
      _ = (F'.card : ℝ) * (2 * (A.card : ℝ) / (n : ℝ)) := by simp
      _ ≤ ((n : ℝ) / 4) * (2 * (A.card : ℝ) / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hF' (by positivity)
      _ = (A.card : ℝ) / 2 := by field_simp; ring
  have hsplit : (A.filter (fun a ↦ a p₀ ∈ F')).card +
      (A.filter (fun a ↦ a p₀ ∈ F'ᶜ)).card = A.card := by
    have hcomp : A.filter (fun a ↦ a p₀ ∈ F'ᶜ) = A.filter (fun a ↦ ¬(a p₀ ∈ F')) := by
      ext a; simp
    rw [hcomp, Finset.card_filter_add_card_filter_not]
  have hout_ge : (A.card : ℝ) / 2 ≤ ∑ i ∈ F'ᶜ, ((A.filter (fun a ↦ a p₀ = i)).card : ℝ) := by
    rw [← Nat.cast_sum, ← hpart F'ᶜ]
    have hsplitR : ((A.filter (fun a ↦ a p₀ ∈ F')).card : ℝ) +
        ((A.filter (fun a ↦ a p₀ ∈ F'ᶜ)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  by_contra hno
  push Not at hno
  have hlt_sum : ∑ i ∈ F'ᶜ, ((A.filter (fun a ↦ a p₀ = i)).card : ℝ) < (A.card : ℝ) / 2 := by
    have hne : F'ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.sum_empty] at hout_ge
      linarith
    calc ∑ i ∈ F'ᶜ, ((A.filter (fun a ↦ a p₀ = i)).card : ℝ)
        < ∑ _i ∈ F'ᶜ, ((A.card : ℝ) / (2 * (n : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne (fun i hi ↦ hno i (Finset.mem_compl.mp hi))
      _ = (F'ᶜ.card : ℝ) * ((A.card : ℝ) / (2 * (n : ℝ))) := by simp
      _ ≤ (n : ℝ) * ((A.card : ℝ) / (2 * (n : ℝ))) := by
          have hcle : (F'ᶜ.card : ℝ) ≤ (n : ℝ) := by
            have : F'ᶜ.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
            simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
          exact mul_le_mul_of_nonneg_right hcle (by positivity)
      _ = (A.card : ℝ) / 2 := by field_simp
  linarith

/-- Base-case liveness lemma (`pointer-chasing-fixed-set.tex:92-93`): if `A[p₀]` is alive and `f`
is a balanced Boolean function on `Fin n`, then `f (a p₀)` cannot be constant on `A`. -/
theorem exists_ne_of_isAlive_of_isBalancedBit {n : ℕ} (hn : 0 < n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f)
    {A : Finset (Fin n → Fin n)} {p₀ : Fin n} (halive : IsAlive A p₀) (c : Bool) :
    ∃ a ∈ A, f (a p₀) ≠ c := by
  by_contra hall
  push Not at hall
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr halive.nonempty.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Sc := Finset.univ.filter (fun v : Fin n ↦ f v = c)
  have hSc_le : 2 * (Sc.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbal.two_mul_card_le c
  have hA_eq : A = Sc.biUnion (fun v ↦ A.filter (fun a ↦ a p₀ = v)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Sc]
    constructor
    · intro ha
      exact ⟨a p₀, hall a ha, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩
      exact ha
  have hA_card : (A.card : ℝ) = ∑ v ∈ Sc, ((A.filter (fun a ↦ a p₀ = v)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    conv_lhs => rw [hA_eq]
    rw [Finset.card_biUnion]
    intro v₁ _ v₂ _ hv
    exact Finset.disjoint_filter.mpr (fun a _ h1 h2 ↦ hv (h1.symm.trans h2))
  have hSc_ne : Sc.Nonempty := by
    obtain ⟨a, ha⟩ := halive.nonempty
    exact ⟨a p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall a ha⟩⟩
  have hlt : (A.card : ℝ) < (A.card : ℝ) := by
    calc (A.card : ℝ)
        = ∑ v ∈ Sc, ((A.filter (fun a ↦ a p₀ = v)).card : ℝ) := hA_card
      _ < ∑ _v ∈ Sc, (2 * (A.card : ℝ) / (n : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty hSc_ne (fun v _ ↦ ?_)
          have hv := halive.prob_lt v
          rw [Fintype.card_fin] at hv
          have h1 := (div_lt_div_iff₀ hApos hn_pos).mp hv
          rw [lt_div_iff₀ hn_pos]
          linarith
      _ = (Sc.card : ℝ) * (2 * (A.card : ℝ) / (n : ℝ)) := by simp
      _ = (2 * (Sc.card : ℝ)) * (A.card : ℝ) / (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (A.card : ℝ) / (n : ℝ) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSc_le hApos.le) hn_pos.le
      _ = (A.card : ℝ) := mul_div_cancel_left₀ (A.card : ℝ) hn_pos.ne'
  exact lt_irrefl _ hlt

/-! ### Message-tree averaging lemma -/

/-- Fixing the most likely message leaf in a `BitTree` (`pointer-chasing-fixed-set.tex:97-99`):
for every `T : BitTree X α` and finite set `B : Finset X`, there is a leaf `q` at depth `d` and a
subset `B₀ ⊆ B` of size at least `|B| / 2 ^ d` on which `T` evaluates to `q`. -/
theorem BitTree.exists_leaf_subset_card_ge {X α : Type*} (T : BitTree X α) (B : Finset X) :
    ∃ (d : ℕ) (q : α) (B₀ : Finset X),
      T.HasLeaf d q ∧ B₀ ⊆ B ∧ (∀ x ∈ B₀, T.eval x = q) ∧ B.card ≤ 2 ^ d * B₀.card := by
  induction T generalizing B with
  | leaf a =>
    exact ⟨0, a, B, .leaf a, Finset.Subset.rfl, fun x _ ↦ BitTree.eval_leaf a x, by simp⟩
  | branch bit t₀ t₁ ih₀ ih₁ =>
    let Bf := B.filter (fun x ↦ bit x = false)
    let Bt := B.filter (fun x ↦ bit x = true)
    have hsplit : Bf.card + Bt.card = B.card := by
      have hBt : Bt = B.filter (fun x ↦ ¬(bit x = false)) := by
        ext x
        simp only [Finset.mem_filter, Bt]
        cases bit x <;> simp
      rw [hBt, Finset.card_filter_add_card_filter_not]
    by_cases hle : Bt.card ≤ Bf.card
    · obtain ⟨d, q, B₀, hleaf, hsub, heval, hcard⟩ := ih₀ Bf
      refine ⟨d + 1, q, B₀, .left bit hleaf, hsub.trans (Finset.filter_subset _ _), fun x hx ↦ ?_,
        ?_⟩
      · have hxf : bit x = false := (Finset.mem_filter.mp (hsub hx)).2
        simp [eval_branch, hxf, heval x hx]
      · rw [pow_succ', mul_assoc]
        omega
    · obtain ⟨d, q, B₀, hleaf, hsub, heval, hcard⟩ := ih₁ Bt
      refine ⟨d + 1, q, B₀, .right bit hleaf, hsub.trans (Finset.filter_subset _ _), fun x hx ↦ ?_,
        ?_⟩
      · have hxt : bit x = true := (Finset.mem_filter.mp (hsub hx)).2
        simp [eval_branch, hxt, heval x hx]
      · rw [pow_succ', mul_assoc]
        omega

end Papers.arxiv_2507_08919
