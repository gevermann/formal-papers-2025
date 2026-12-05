module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2512_14403.Defs

import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Strong Inequalities for Odd Dimensions

Modified strong inequalities from Section 5 of *On exponential Freiman dimension*
(`arXiv:2512.14403`), the middle-slice case $k = m + 1$ of Theorem 1.2 for odd $d = 2m + 1 \ge 7$,
and the $k = 3$ counterexample and repair for `\label{lem:strongineq3}`.

## Source correspondence

From `A+A_cubes_arxiv.tex`, Section 5:
* Subsection 5.1:
  `strongCoeffMod2`, `strongIneq2`, `mainIneq_odd_mid`.
* Subsection 5.2: `strongCoeffMod3`, `strongIneq3_counterexample_k3`,
  `strongIneq3_false_at_k3`, `strongIneq3` (repaired for $4 \le k < d$).
* Subsection 5.2: `strongCoeffMod4`, `strongIneq4`.
-/

public section

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Modified Strong Inequality Infrastructure and Combinatorics -/

private def wMinus {k : ℕ} (w : Fin k → Fin 3) : Fin k → Fin 2 :=
  fun i ↦ if w i = 2 then 1 else 0

private def wPlus {k : ℕ} (w : Fin k → Fin 3) : Fin k → Fin 2 :=
  fun i ↦ if w i = 0 then 0 else 1

private theorem toGrid_wMinus_add_wPlus {k : ℕ} (w : Fin k → Fin 3) :
    toGrid (wMinus w) + toGrid (wPlus w) = w := by
  ext i; rw [toGrid_add_apply]; simp only [wMinus, wPlus]
  exact (by decide : ∀ a : Fin 3, (if a = 2 then (1 : Fin 2) else 0).val +
    (if a = 0 then (0 : Fin 2) else 1).val = a.val) (w i)

private theorem wMinus_le_wPlus {k : ℕ} (w : Fin k → Fin 3) : wMinus w ≤ wPlus w := fun i ↦
  (by decide : ∀ a : Fin 3,
    (if a = 2 then (1 : Fin 2) else 0) ≤ (if a = 0 then (0 : Fin 2) else 1)) (w i)

private theorem wMinus_toGrid {k : ℕ} (u : Fin k → Fin 2) : wMinus (toGrid u) = 0 := by
  funext i; simp only [wMinus, Pi.zero_apply, ite_eq_right_iff]; intro h2
  have hv := congrArg Fin.val h2; rw [toGrid_apply] at hv; have := (u i).2; omega

private theorem wPlus_toGrid {k : ℕ} (u : Fin k → Fin 2) : wPlus (toGrid u) = u := by
  ext i; simp only [wPlus]
  have h0 : (toGrid u i = 0) ↔ (u i = 0) := by simp only [Fin.ext_iff, toGrid_apply]; rfl
  rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (u i) with hu | hu <;> simp [h0, hu]

private def siTerm (d k : ℕ) (x : (Fin k → Fin 2) → ℝ) (w : Fin k → Fin 3) : ℝ :=
  (x (wMinus w)) ^ (d - k) + ((2 : ℝ) ^ (d - k) - 1) * (x (wPlus w)) ^ (d - k)

private theorem siTerm_le {d k : ℕ} (hkd : k < d) {x : (Fin k → Fin 2) → ℝ}
    {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) (w : Fin k → Fin 3) :
    siTerm d k x w ≤ (y w) ^ (d - k) := by
  have hxy : x (wMinus w) + x (wPlus w) ≤ y w := by
    simpa [toGrid_wMinus_add_wPlus w] using h.sum_le (wMinus w) (wPlus w)
  exact le_trans (pow_add_ge_of_le (h.x_nonneg _) (h.mono _ _ (wMinus_le_wPlus w)) (by omega))
    (pow_le_pow_left₀ (add_nonneg (h.x_nonneg _) (h.x_nonneg _)) hxy _)

private theorem hammingWeight_cons {k : ℕ} (b : Fin 2) (u : Fin k → Fin 2) :
    hammingWeight (Fin.cons b u) = b.val + hammingWeight u := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, Fin.sum_univ_succ]; simp

private theorem sum_coord_fiber (φ : Fin 3 → Fin 2) (c0 c1 : ℝ)
    (h0 : (∑ a : Fin 3, if φ a = 0 then (1 : ℝ) else 0) = c0)
    (h1 : (∑ a : Fin 3, if φ a = 1 then (1 : ℝ) else 0) = c1) :
    ∀ (k : ℕ) (f : (Fin k → Fin 2) → ℝ),
      ∑ w : Fin k → Fin 3, f (fun i ↦ φ (w i)) =
        ∑ u : Fin k → Fin 2, c0 ^ (k - hammingWeight u) * c1 ^ hammingWeight u * f u
  | 0, f => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have hhw : ∀ u : Fin 0 → Fin 2, hammingWeight u = 0 := fun u ↦ by
      rw [hammingWeight_eq_sum]; simp
    rw [hhw _, Nat.sub_zero, pow_zero, pow_zero, one_mul, one_mul]
    congr 1; ext i; exact Fin.elim0 i
  | k + 1, f => by
    have hlhs : ∑ w : Fin (k + 1) → Fin 3, f (fun i ↦ φ (w i)) =
        ∑ a : Fin 3, ∑ w : Fin k → Fin 3, f (Fin.cons (φ a) (fun i ↦ φ (w i))) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 3)).symm _ _ fun w ↦ ?_
      congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hmid : (∑ a : Fin 3, ∑ w : Fin k → Fin 3, f (Fin.cons (φ a) (fun i ↦ φ (w i)))) =
        ∑ a : Fin 3, ∑ u : Fin k → Fin 2,
          c0 ^ (k - hammingWeight u) * c1 ^ hammingWeight u * f (Fin.cons (φ a) u) :=
      Finset.sum_congr rfl fun a _ ↦
        sum_coord_fiber φ c0 c1 h0 h1 k (fun u ↦ f (Fin.cons (φ a) u))
    have hrhs : ∑ u : Fin (k + 1) → Fin 2,
          c0 ^ (k + 1 - hammingWeight u) * c1 ^ hammingWeight u * f u =
        ∑ b : Fin 2, ∑ u : Fin k → Fin 2,
          c0 ^ (k + 1 - (b.val + hammingWeight u)) * c1 ^ (b.val + hammingWeight u) *
            f (Fin.cons b u) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).symm _ _ fun u ↦ ?_
      have hcon : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      have hhw : hammingWeight u = (u 0).val + hammingWeight (Fin.tail u) := by
        conv_lhs => rw [← hcon, hammingWeight_cons]
      dsimp only [Fin.consEquiv, Equiv.coe_fn_symm_mk]; rw [hhw, hcon]
    rw [hlhs, hmid, hrhs, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hle : hammingWeight u ≤ k := hammingWeight_le u
    have ha : ∀ a : Fin 3, f (Fin.cons (φ a) u) =
        (if φ a = 0 then (1 : ℝ) else 0) * f (Fin.cons 0 u) +
        (if φ a = 1 then (1 : ℝ) else 0) * f (Fin.cons 1 u) := fun a ↦ by
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (φ a) with h | h <;> (rw [h]; simp)
    simp_rw [← Finset.mul_sum, ha, Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, add_comm 1 (hammingWeight u),
      show k + 1 - hammingWeight u = (k - hammingWeight u) + 1 by omega,
      show k + 1 - (hammingWeight u + 1) = k - hammingWeight u by omega,
      pow_succ c0, pow_succ c1]
    ring

private theorem sum_siTerm_eq {d k : ℕ} (x : (Fin k → Fin 2) → ℝ) :
    ∑ w : Fin k → Fin 3, siTerm d k x w =
      ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s := by
  have hm := sum_coord_fiber (fun a : Fin 3 ↦ if a = 2 then (1 : Fin 2) else 0) 2 1
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) k (fun u ↦ (x u) ^ (d -
      k))
  have hp := sum_coord_fiber (fun a : Fin 3 ↦ if a = 0 then (0 : Fin 2) else 1) 1 2
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) k (fun u ↦ (x u) ^ (d -
      k))
  have hsi : ∑ w : Fin k → Fin 3, siTerm d k x w = ∑ w : Fin k → Fin 3, (x (wMinus w)) ^ (d - k) +
      ((2 : ℝ) ^ (d - k) - 1) * ∑ w : Fin k → Fin 3, (x (wPlus w)) ^ (d - k) := by
    simp only [siTerm, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsi]
  change ∑ w : Fin k → Fin 3, (x (fun i ↦ if w i = 2 then 1 else 0)) ^ (d - k) +
      ((2 : ℝ) ^ (d - k) - 1) *
        ∑ w : Fin k → Fin 3, (x (fun i ↦ if w i = 0 then 0 else 1)) ^ (d - k) = _
  rw [hm, hp]
  have hcongr : ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s =
      ∑ u : Fin k → Fin 2, strongCoeff d k (hammingWeight u) * (x u) ^ (d - k) := by
    have h1 : ∀ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin 2 ↦ hammingWeight u = s),
          strongCoeff d k (hammingWeight u) * (x u) ^ (d - k) := fun s _ ↦ by
      rw [sliceSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
    · refine Finset.sum_congr (by ext u; simp [hammingWeight_le]) fun _ _ ↦ rfl
    · intro s₁ _ s₂ _ hne; exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        rw [Finset.mem_filter] at hu₁ hu₂; exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hcongr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [strongCoeff_def]; simp; ring

private theorem strongIneq_modify_image {α : Type*} {d k : ℕ} (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (S : Finset α) (f : α → Fin k → Fin 3) (hf_inj : Set.InjOn f S)
    (aTerm : α → ℝ) (ha_le : ∀ a ∈ S, aTerm a ≤ (y (f a)) ^ (d - k)) :
    (∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s) +
        ∑ a ∈ S, (aTerm a - siTerm d k x (f a)) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  classical
  let g : (Fin k → Fin 3) → ℝ := fun w ↦
    if hw : ∃ a ∈ S, f a = w then aTerm (Classical.choose hw) else siTerm d k x w
  have hg_app : ∀ a ∈ S, g (f a) = aTerm a := fun a ha ↦ by
    dsimp only [g]; split_ifs with hw
    · rw [hf_inj (Classical.choose_spec hw).1 ha (Classical.choose_spec hw).2]
    · exact absurd ⟨a, ha, rfl⟩ hw
  have hsum_le : ∑ w : Fin k → Fin 3, g w ≤ ∑ w : Fin k → Fin 3, (y w) ^ (d - k) :=
    Finset.sum_le_sum fun w _ ↦ by
      by_cases hw : ∃ a ∈ S, f a = w
      · rcases hw with ⟨a, ha, rfl⟩; rw [hg_app a ha]; exact ha_le a ha
      · simpa [g, hw] using siTerm_le hkd h w
  have hsplit : ∑ w : Fin k → Fin 3, g w =
      ∑ w : Fin k → Fin 3, siTerm d k x w + ∑ w ∈ S.image f, (g w - siTerm d k x w) := by
    have hite : ∑ w ∈ S.image f, (g w - siTerm d k x w) =
        ∑ w : Fin k → Fin 3, if w ∈ S.image f then g w - siTerm d k x w else 0 := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
    rw [hite, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ S.image f
    · simp [hw]
    · have hnot : ¬ ∃ a ∈ S, f a = w := fun ⟨a, ha, haw⟩ ↦ hw (Finset.mem_image.mpr ⟨a, ha, haw⟩)
      simp [hw, g, hnot]
  rw [hsplit, sum_siTerm_eq, Finset.sum_image hf_inj] at hsum_le
  rw [show (∑ a ∈ S, (g (f a) - siTerm d k x (f a))) =
      ∑ a ∈ S, (aTerm a - siTerm d k x (f a)) from
    Finset.sum_congr rfl fun a ha ↦ by rw [hg_app a ha]] at hsum_le
  exact hsum_le

private theorem sum_range_diff_of_eq (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1))
    (f g : ℕ → ℝ) (heq : ∀ s, s ∉ S → f s = g s) :
    ∑ s ∈ Finset.range (n + 1), f s - ∑ s ∈ Finset.range (n + 1), g s = ∑ s ∈ S, (f s - g s) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hS,
    Finset.sum_eq_zero fun s hs ↦ sub_eq_zero.mpr (heq s (Finset.mem_sdiff.mp hs).2), zero_add]

private theorem sum_y_comp {k r : ℕ} (y : (Fin k → Fin 3) → ℝ) (σ : Equiv.Perm (Fin k)) :
    ∑ w : Fin k → Fin 3, (y (w ∘ σ)) ^ r = ∑ w : Fin k → Fin 3, (y w) ^ r := by
  refine Finset.sum_nbij (fun w ↦ w ∘ σ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro w₁ _ w₂ _ heq; funext i; simpa using congrFun heq (σ.symm i)
  · intro w _; exact ⟨w ∘ σ.symm, Finset.mem_univ _, by funext i; simp⟩

private theorem basisVec_comp_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (basisVec i) ∘ σ.symm = basisVec (σ i) := by
  ext j; simp only [Function.comp_apply]
  by_cases hj : σ.symm j = i
  · rw [hj, (Equiv.symm_apply_eq σ).mp hj, basisVec_self, basisVec_self]
  · rw [basisVec_of_ne hj, basisVec_of_ne (fun h ↦ hj ((Equiv.symm_apply_eq σ).mpr h))]

private theorem exists_sorted_reindex {k : ℕ} (x : (Fin k → Fin 2) → ℝ) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (fun i : Fin k ↦ x ((basisVec i) ∘ σ.symm)) := by
  let σ := Tuple.sortDesc (fun i : Fin k ↦ x (basisVec i))
  refine ⟨σ, fun i j hij ↦ ?_⟩; dsimp only; rw [basisVec_comp_symm, basisVec_comp_symm]
  exact Tuple.antitone_sortDesc (fun t : Fin k ↦ x (basisVec t)) hij

private def supportFinset {k : ℕ} (u : Fin k → Fin 2) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ u i = 1

private def indVec {k : ℕ} (S : Finset (Fin k)) : Fin k → Fin 2 :=
  fun i ↦ if i ∈ S then 1 else 0

private theorem indVec_supportFinset {k : ℕ} (u : Fin k → Fin 2) :
    indVec (supportFinset u) = u := by
  funext i; simp only [indVec, supportFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (by decide : ∀ b : Fin 2, (if b = 1 then (1 : Fin 2) else 0) = b) (u i)

private theorem supportFinset_indVec {k : ℕ} (S : Finset (Fin k)) :
    supportFinset (indVec S) = S := by
  ext i; simp only [supportFinset, indVec]; by_cases hi : i ∈ S <;> simp [hi]

private theorem indVec_inj {k : ℕ} : Function.Injective (indVec (k := k)) :=
  Function.LeftInverse.injective supportFinset_indVec

private theorem hammingWeight_indVec {k : ℕ} (S : Finset (Fin k)) :
    hammingWeight (indVec S) = S.card := by
  rw [hammingWeight_eq_sum]; simp [indVec, apply_ite Fin.val]

private theorem hammingWeight_eq_card_support {k : ℕ} (u : Fin k → Fin 2) :
    hammingWeight u = (supportFinset u).card := by
  simpa [indVec_supportFinset] using hammingWeight_indVec (supportFinset u)

private theorem indVec_mono {k : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T) :
    indVec S ≤ indVec T := fun i ↦ by
  simp only [indVec]; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hST h1) h2
  · exact Fin.zero_le _
  · exact le_rfl

private theorem toGrid_indVec_add {k : ℕ} {S T : Finset (Fin k)} (hdisj : Disjoint S T) :
    toGrid (indVec S) + toGrid (indVec T) = toGrid (indVec (S ∪ T)) := by
  ext i; rw [toGrid_add_apply, toGrid_apply]; simp only [indVec, Finset.mem_union]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · exact absurd (Finset.disjoint_left.mp hdisj hS hT) id
  all_goals simp [hS, hT]

private theorem sliceSum_eq_powersetCard (k r s : ℕ) (x : (Fin k → Fin 2) → ℝ) :
    sliceSum k r x s =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, (x (indVec S)) ^ r := by
  rw [sliceSum_def]; symm
  refine Finset.sum_nbij indVec ?_ (fun _ _ _ _ h ↦ indVec_inj h) ?_ (fun _ _ ↦ rfl)
  · intro S hS; rw [Finset.mem_powersetCard] at hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingWeight_indVec, hS.2]⟩
  · intro u hu; rw [Finset.mem_coe, Finset.mem_filter] at hu
    exact ⟨supportFinset u, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [← hammingWeight_eq_card_support, hu.2]⟩),
      indVec_supportFinset u⟩

private theorem card_slice_eq_choose (k s : ℕ) :
    (Finset.univ.filter fun u : Fin k → Fin 2 ↦ hammingWeight u = s).card = Nat.choose k s := by
  have h := sliceSum_eq_powersetCard k 0 s (fun _ ↦ (1 : ℝ))
  rw [sliceSum_def] at h
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at h
  exact Nat.cast_injective h

private theorem indVec_singleton {k : ℕ} (i : Fin k) :
    indVec ({i} : Finset (Fin k)) = basisVec i := by
  rw [basisVec_def]; ext j; simp [indVec]

private theorem sliceSum_zero {k r : ℕ} (x : (Fin k → Fin 2) → ℝ) :
    sliceSum k r x 0 = (x 0) ^ r := by
  rw [sliceSum_eq_powersetCard, Finset.powersetCard_zero, Finset.sum_singleton]
  rw [show indVec (∅ : Finset (Fin k)) = 0 by ext i; simp [indVec]]

private theorem sliceSum_one {k r : ℕ} (x : (Fin k → Fin 2) → ℝ) :
    sliceSum k r x 1 = ∑ i : Fin k, (x (basisVec i)) ^ r := by
  rw [sliceSum_eq_powersetCard, Finset.powersetCard_one, Finset.sum_map]; simp [indVec_singleton]

private abbrev pairVec {k : ℕ} (i j : Fin k) : Fin k → Fin 2 := indVec {i, j}

private theorem toGrid_basisVec_add_basisVec {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    toGrid (basisVec i) + toGrid (basisVec j) = toGrid (pairVec i j) := by
  rw [← indVec_singleton i, ← indVec_singleton j,
    toGrid_indVec_add (Finset.disjoint_singleton.mpr hij)]; rfl

private theorem pairVec_bij {k : ℕ} :
    Set.BijOn (fun p : Fin k × Fin k ↦ pairVec p.1 p.2)
      (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2) : Finset (Fin k × Fin k))
      (Finset.univ.filter (fun u : Fin k → Fin 2 ↦ hammingWeight u = 2) :
        Finset (Fin k → Fin 2)) := by
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by rw [hammingWeight_indVec, Finset.card_pair hp.2.ne]⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hs : ({p₁.1, p₁.2} : Finset (Fin k)) = {p₂.1, p₂.2} := indVec_inj heq
    have hle : ∀ {a b : Fin k × Fin k}, a.1 < a.2 → b.1 < b.2 →
        ({a.1, a.2} : Finset (Fin k)) = {b.1, b.2} → a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
      intro a b ha hb hab
      have hm1 : b.1 ∈ ({a.1, a.2} : Finset (Fin k)) := by rw [hab]; simp
      have hm2 : a.2 ∈ ({b.1, b.2} : Finset (Fin k)) := by rw [← hab]; simp
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_insert.mp hm1 with h1 | h1
        · rw [h1]
        · rw [Finset.mem_singleton.mp h1]; exact ha.le
      · rcases Finset.mem_insert.mp hm2 with h2 | h2
        · rw [h2]; exact hb.le
        · rw [Finset.mem_singleton.mp h2]
    have h12 := hle hp₁.2 hp₂.2 hs; have h21 := hle hp₂.2 hp₁.2 hs.symm
    exact Prod.ext (le_antisymm h12.1 h21.1) (le_antisymm h12.2 h21.2)
  · rw [Finset.mem_coe, Finset.mem_filter] at hu
    obtain ⟨a, b, hab, hset⟩ :=
      Finset.card_eq_two.mp (by rw [← hammingWeight_eq_card_support, hu.2])
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), ?_⟩
      dsimp only [pairVec]; rw [← hset, indVec_supportFinset]
    · refine ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩), ?_⟩
      dsimp only [pairVec]; rw [Finset.pair_comm, ← hset, indVec_supportFinset]

private theorem sliceSum_two {k r : ℕ} (x : (Fin k → Fin 2) → ℝ) :
    sliceSum k r x 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (x (pairVec p.1 p.2)) ^ r := by
  rw [sliceSum_def]; symm
  exact Finset.sum_nbij (fun p : Fin k × Fin k ↦ pairVec p.1 p.2)
    (fun _ hp ↦ pairVec_bij.mapsTo hp) pairVec_bij.injOn pairVec_bij.surjOn (fun _ _ ↦ rfl)

private theorem card_pairs_lt (k : ℕ) :
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card = Nat.choose k 2 := by
  rw [← card_slice_eq_choose k 2]
  exact Finset.card_nbij (fun p : Fin k × Fin k ↦ pairVec p.1 p.2)
    (fun _ hp ↦ pairVec_bij.mapsTo hp) pairVec_bij.injOn pairVec_bij.surjOn

/-! ### Section 2: Modified Strong Inequality 2 (`lem:strongineq2`) and Case `k = m + 1` -/

/-- Coefficients $D'_s$ for the second modified strong inequality. -/
@[expose] def strongCoeffMod2 (d k s : ℕ) : ℝ :=
  if s = 0 then strongCoeff d k 0 - 1
  else if s = 1 then strongCoeff d k 1 + 1
  else if s = 2 then strongCoeff d k 2 - (2 : ℝ) ^ (d - k) + 1
  else strongCoeff d k s

/-- Definitional unfolding of `strongCoeffMod2`. -/
theorem strongCoeffMod2_def (d k s : ℕ) :
    strongCoeffMod2 d k s =
      if s = 0 then strongCoeff d k 0 - 1
      else if s = 1 then strongCoeff d k 1 + 1
      else if s = 2 then strongCoeff d k 2 - (2 : ℝ) ^ (d - k) + 1
      else strongCoeff d k s :=
  rfl

private theorem strongIneq2_sorted {d k : ℕ} (hkd : k < d) (hk2 : k ≤ 2 ^ (d - k)) (hkge2 : 2 ≤ k)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (hanti : Antitone (fun i : Fin k ↦ x (basisVec i))) :
    ∑ s ∈ Finset.range (k + 1), strongCoeffMod2 d k s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := fun heq ↦ by have := congrArg Fin.val heq; simp [i0, i1] at this
  let w0 : Fin k → Fin 3 := toGrid (pairVec i0 i1)
  let modVal :=
    (x (basisVec i0)) ^ (d - k) + ((2 : ℝ) ^ (d - k) - 1) * (x (basisVec i1)) ^ (d - k)
  have hsi_mod := strongIneq_modify_image hkd h {()} (fun _ ↦ w0) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ modVal) fun _ _ ↦ by
      have hxy : x (basisVec i0) + x (basisVec i1) ≤ y w0 := by
        simpa [w0, toGrid_basisVec_add_basisVec h01_ne] using h.sum_le (basisVec i0) (basisVec i1)
      exact le_trans (pow_add_ge_of_le (h.x_nonneg _)
        (hanti (by change (0 : ℕ) ≤ 1; omega)) (by omega))
        (pow_le_pow_left₀ (add_nonneg (h.x_nonneg _) (h.x_nonneg _)) hxy (d - k))
  rw [Finset.sum_singleton, siTerm, wMinus_toGrid, wPlus_toGrid] at hsi_mod
  have hx1_le : sliceSum k (d - k) x 1 ≤ modVal := by
    rw [sliceSum_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0, (x (basisVec i)) ^ (d - k) ≤
        ((k - 1 : ℕ) : ℝ) * (x (basisVec i1)) ^ (d - k) :=
      le_trans (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (h.x_nonneg _)
        (hanti (show i1 ≤ i from Fin.le_def.mpr
          (Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)))) _)
        (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin])
    have hcoeff : ((k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d - k) - 1 := by
      have : (k : ℝ) ≤ (2 : ℝ) ^ (d - k) := by exact_mod_cast hk2
      rw [Nat.cast_sub (show 1 ≤ k by omega)]; norm_num; linarith
    have := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (h.x_nonneg (basisVec i1)) (d - k))
    dsimp only [modVal]; linarith
  have hx2_le : (x (pairVec i0 i1)) ^ (d - k) ≤ sliceSum k (d - k) x 2 := by
    rw [sliceSum_def]; exact Finset.single_le_sum (fun u _ ↦ pow_nonneg (h.x_nonneg u) (d - k))
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hammingWeight_indVec, Finset.card_pair h01_ne]⟩)
  have h2_ge : (0 : ℝ) ≤ (2 : ℝ) ^ (d - k) - 1 := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d - k)]
  have hdiff_s : ∑ s ∈ Finset.range (k + 1), strongCoeffMod2 d k s * sliceSum k (d - k) x s -
      ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s =
      -sliceSum k (d - k) x 0 + sliceSum k (d - k) x 1 -
        ((2 : ℝ) ^ (d - k) - 1) * sliceSum k (d - k) x 2 := by
    rw [sum_range_diff_of_eq k {0, 1, 2}
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                     rw [Finset.mem_range]; omega) _ _
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                     simp [strongCoeffMod2_def, hs.1, hs.2.1, hs.2.2])]
    simp [strongCoeffMod2_def]; ring
  rw [← sliceSum_zero x] at hsi_mod; linarith [mul_le_mul_of_nonneg_left hx2_le h2_ge]

/-- **Modified Strong Inequality 2**. For $0 \le k < d$ with
$k \le 2^{d-k}$, under `ValidCubeSeq k x y`,
$$\sum_{s=0}^k D_s' X_s \le \sum_{w \in \{0,1,2\}^k} y_w^{d-k}.$$ -/
theorem strongIneq2 {d k : ℕ} (hkd : k < d) (hk2 : k ≤ 2 ^ (d - k))
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    ∑ s ∈ Finset.range (k + 1), strongCoeffMod2 d k s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  by_cases hk0 : k = 0
  · subst hk0; have hsi := strongIneq hkd h
    have hx0 : 0 ≤ sliceSum 0 (d - 0) x 0 := sliceSum_nonneg h.x_nonneg 0
    rw [Finset.range_one, Finset.sum_singleton] at hsi ⊢
    rw [show strongCoeffMod2 d 0 0 = strongCoeff d 0 0 - 1 by simp [strongCoeffMod2_def]]
    linarith
  by_cases hk1 : k = 1
  · subst hk1; have hsi := strongIneq hkd h
    have hbv : basisVec (0 : Fin 1) = 1 := by ext i; rw [Fin.eq_zero i, basisVec_self]; rfl
    have hx10 : sliceSum 1 (d - 1) x 1 ≤ sliceSum 1 (d - 1) x 0 := by
      rw [sliceSum_one, Fintype.sum_unique, show (default : Fin 1) = 0 from rfl, hbv,
        sliceSum_zero]
      exact pow_le_pow_left₀ (h.x_nonneg 1) (h.mono 0 1 (fun _ ↦ Fin.zero_le _)) (d - 1)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      strongCoeffMod2_def, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false] at hsi ⊢
    linarith
  obtain ⟨σ, hanti⟩ := exists_sorted_reindex x
  have hre := strongIneq2_sorted hkd hk2 (by omega) (h.reindex σ.symm) hanti
  simp_rw [sliceSum_comp] at hre; rwa [sum_y_comp] at hre

/-- Case $k = m + 1$ of Theorem 1.2 for odd $d = 2m + 1 \ge 7$. -/
theorem mainIneq_odd_mid {m : ℕ} (hm : 3 ≤ m)
    {x : (Fin (m + 1) → Fin 2) → ℝ} {y : (Fin (m + 1) → Fin 3) → ℝ}
    (h : ValidCubeSeq (m + 1) x y) :
    expFreimanConst (2 * m + 1) *
        ∑ u : Fin (m + 1) → Fin 2, (x u) ^ (2 * m + 1 - (m + 1)) ≤
      ∑ w : Fin (m + 1) → Fin 3, (y w) ^ (2 * m + 1 - (m + 1)) := by
  have hkd : m + 1 < 2 * m + 1 := by omega
  have hk2 : m + 1 ≤ 2 ^ (2 * m + 1 - (m + 1)) := by
    rw [show 2 * m + 1 - (m + 1) = m by omega]; clear x y h hkd
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ']; have := Nat.two_pow_pos n; omega
  have hsi1 := strongIneq hkd h; have hsi2 := strongIneq2 hkd hk2 h
  have havg : ∑ s ∈ Finset.range (m + 2),
      ((strongCoeff (2 * m + 1) (m + 1) s + strongCoeffMod2 (2 * m + 1) (m + 1) s) / 2) *
        sliceSum (m + 1) (2 * m + 1 - (m + 1)) x s ≤
      ∑ w : Fin (m + 1) → Fin 3, (y w) ^ (2 * m + 1 - (m + 1)) := by
    simp_rw [div_eq_inv_mul, mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [← sum_sliceSum_eq (m + 1) (2 * m + 1 - (m + 1)) x, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_right ?_ (sliceSum_nonneg h.x_nonneg s)) havg
  rw [expFreimanConst_two_mul_add_one hm]
  have hsub : 2 * m + 1 - (m + 1) = m := by omega
  have h2m8 : (8 : ℝ) ≤ (2 : ℝ) ^ m := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm)
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [strongCoeffMod2_def, ite_true, strongCoeff_def, hsub]
    rw [show m + 1 - 0 = m + 1 by omega, pow_succ' (2 : ℝ) m, pow_zero]; linarith
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [strongCoeffMod2_def, show ¬ (1 : ℕ) = 0 by omega, ite_false, ite_true,
      strongCoeff_def, hsub]; rw [show m + 1 - 1 = m by omega, pow_one]; linarith
  rcases eq_or_ne s 2 with rfl | hs2
  · simp only [strongCoeffMod2_def, show ¬ (2 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 1 by omega,
      ite_false, ite_true, strongCoeff_def, hsub]
    rw [show m + 1 - 2 = m - 1 by omega,
      show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) from by
        rw [← pow_succ', show m - 1 + 1 = m by omega]]
    have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    norm_num; linarith
  · simp only [strongCoeffMod2_def, hs0, hs1, hs2, ite_false, strongCoeff_def, hsub]
    have h2s : (8 : ℝ) ≤ (2 : ℝ) ^ s :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ s))
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1 - s) by positivity]

/-! ### Section 3: Modified Strong Inequality 3 (`lem:strongineq3`), Counterexample, and Repair -/

/-- Coefficients $D'_s$ for the third modified strong inequality. -/
@[expose] def strongCoeffMod3 (d k s : ℕ) : ℝ :=
  if s = 0 then strongCoeff d k 0 - (Nat.choose k 2 : ℝ) - (2 : ℝ) ^ (d - k + 1) + 4
  else if s = 1 then strongCoeff d k 1 + 1
  else if s = 2 then strongCoeff d k 2 + (2 : ℝ) ^ (d - k) - 1
  else if s = 3 then strongCoeff d k 3 - (2 : ℝ) ^ (d - k) + 1
  else strongCoeff d k s

/-- Definitional unfolding of `strongCoeffMod3`. -/
theorem strongCoeffMod3_def (d k s : ℕ) :
    strongCoeffMod3 d k s =
      if s = 0 then strongCoeff d k 0 - (Nat.choose k 2 : ℝ) - (2 : ℝ) ^ (d - k + 1) + 4
      else if s = 1 then strongCoeff d k 1 + 1
      else if s = 2 then strongCoeff d k 2 + (2 : ℝ) ^ (d - k) - 1
      else if s = 3 then strongCoeff d k 3 - (2 : ℝ) ^ (d - k) + 1
      else strongCoeff d k s :=
  rfl

/-- Counterexample showing `\label{lem:strongineq3}` fails at $k = 3$
($d = 4, x \equiv 1, y \equiv 2$), where
$\sum y_w^{4-3} = 54 < 56 = \sum_{s=0}^3 D_s' X_s$. -/
theorem strongIneq3_counterexample_k3 :
    let x : (Fin 3 → Fin 2) → ℝ := fun _ ↦ 1
    let y : (Fin 3 → Fin 3) → ℝ := fun _ ↦ 2
    ValidCubeSeq 3 x y ∧
      ∑ w : Fin 3 → Fin 3, (y w) ^ (4 - 3) = 54 ∧
      ∑ s ∈ Finset.range 4, strongCoeffMod3 4 3 s * sliceSum 3 (4 - 3) x s = 56 ∧
      ∑ w : Fin 3 → Fin 3, (y w) ^ (4 - 3) <
        ∑ s ∈ Finset.range 4, strongCoeffMod3 4 3 s * sliceSum 3 (4 - 3) x s := by
  intro x y
  have hy_sum : ∑ w : Fin 3 → Fin 3, (y w) ^ (4 - 3) = 54 := by
    simp [y, Fintype.card_fin]; norm_num
  have hsl : ∀ s : ℕ, sliceSum 3 (4 - 3) x s = (Nat.choose 3 s : ℝ) := fun s ↦ by
    rw [sliceSum_def]; simp [x, card_slice_eq_choose]
  have hsi_sum : ∑ s ∈ Finset.range 4, strongCoeffMod3 4 3 s * sliceSum 3 (4 - 3) x s = 56 := by
    simp_rw [hsl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [strongCoeffMod3_def, strongCoeff_def, Nat.choose]
  exact ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num [x, y],
    fun _ _ _ ↦ le_rfl⟩, hy_sum, hsi_sum, by linarith⟩

/-- Explicit negation of `\label{lem:strongineq3}` at $k = 3$. -/
theorem strongIneq3_false_at_k3 :
    ¬ (∀ d : ℕ, 3 < d → ∀ (x : (Fin 3 → Fin 2) → ℝ) (y : (Fin 3 → Fin 3) → ℝ),
      ValidCubeSeq 3 x y →
        ∑ s ∈ Finset.range 4, strongCoeffMod3 d 3 s * sliceSum 3 (d - 3) x s ≤
          ∑ w : Fin 3 → Fin 3, (y w) ^ (d - 3)) := by
  intro h
  rcases strongIneq3_counterexample_k3 with ⟨hval, _, _, hlt⟩
  exact absurd (h 4 (by omega) _ _ hval) (not_le_of_gt hlt)

private abbrev tripleVec {k : ℕ} (i j l : Fin k) : Fin k → Fin 2 := indVec {i, j, l}

private theorem toGrid_basisVec_add_pairVec {k : ℕ} {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) :
    toGrid (basisVec i) + toGrid (pairVec j l) = toGrid (tripleVec i j l) := by
  rw [← indVec_singleton i,
    toGrid_indVec_add (Finset.disjoint_singleton_left.mpr (by simp [hij, hil]))]; rfl

private def mod3ChooseI {k : ℕ} (j l : Fin k) : Fin k :=
  if j.1 = 0 then ⟨l.1 - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩

private theorem strongIneq3_sorted {d k : ℕ} (hk4 : 4 ≤ k) (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (hanti : Antitone (fun i : Fin k ↦ x (basisVec i))) :
    ∑ s ∈ Finset.range (k + 1), strongCoeffMod3 d k s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩; let ikm1 : Fin k := ⟨k - 1, by omega⟩
  let allPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2
  let P : Finset (Fin k × Fin k) := allPairs \ {(i0, i1), (i0, i2)}
  have hmemP : ∀ a b : Fin k, (a, b) ∈ P ↔ a.1 < b.1 ∧ (a.1 = 0 → 3 ≤ b.1) := fun a b ↦ by
    simp only [P, allPairs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    change a.1 < b.1 ∧ ¬((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2)) ↔ _; omega
  have hsub_pairs : {(i0, i1), (i0, i2)} ⊆ allPairs := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, i0, i1]⟩
    · rw [Finset.mem_singleton.mp hp]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, i0, i2]⟩
  have hne_pairs : (i0, i1) ≠ (i0, i2) := by simp [Prod.ext_iff, Fin.ext_iff, i1, i2]
  have hP_card : P.card = Nat.choose k 2 - 2 := by
    rw [Finset.card_sdiff_of_subset hsub_pairs, card_pairs_lt, Finset.card_pair hne_pairs]
  have hP_prop : ∀ p ∈ P, p.1 < p.2 ∧ mod3ChooseI p.1 p.2 < p.2 ∧
      mod3ChooseI p.1 p.2 ≠ p.1 ∧ mod3ChooseI p.1 p.2 ≠ p.2 ∧ (p.1.1 = 0 → 3 ≤ p.2.1) :=
    fun p hp ↦ by
      obtain ⟨hlt, h0l⟩ := (hmemP p.1 p.2).mp hp
      refine ⟨hlt, ?_, fun heq ↦ ?_, fun heq ↦ ?_, h0l⟩
      · change (mod3ChooseI p.1 p.2).val < p.2.val
        by_cases h0 : p.1.1 = 0 <;> [have := h0l h0; skip] <;> simp [mod3ChooseI, h0] <;> omega
      all_goals have hv := congrArg Fin.val heq; by_cases h0 : p.1.1 = 0 <;>
        [have := h0l h0; skip] <;> simp [mod3ChooseI, h0] at hv <;> omega
  let f3 : Fin k × Fin k → Fin k → Fin 2 := fun p ↦ tripleVec (mod3ChooseI p.1 p.2) p.1 p.2
  let wMap : Fin k × Fin k → Fin k → Fin 3 := fun p ↦ toGrid (f3 p)
  have hwMap_inj : Set.InjOn wMap P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hset : ({mod3ChooseI p₁.1 p₁.2, p₁.1, p₁.2} : Finset (Fin k)) =
        {mod3ChooseI p₂.1 p₂.2, p₂.1, p₂.2} := indVec_inj (toGrid_inj heq)
    obtain ⟨hlt₁, hi₁, _, _, _⟩ := hP_prop p₁ hp₁; obtain ⟨hlt₂, hi₂, _, _, _⟩ := hP_prop p₂ hp₂
    have hmax : ∀ a b : Fin k × Fin k,
        ({mod3ChooseI a.1 a.2, a.1, a.2} : Finset (Fin k)) =
          {mod3ChooseI b.1 b.2, b.1, b.2} → b.1 < b.2 → mod3ChooseI b.1 b.2 < b.2 →
          a.2 ≤ b.2 := by
      intro a b hab hb1 hb2
      have hm : a.2 ∈ ({mod3ChooseI b.1 b.2, b.1, b.2} : Finset (Fin k)) := by rw [← hab]; simp
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]; exact hb2.le
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h]; exact hb1.le
        · rw [Finset.mem_singleton.mp h]
    have hl_eq : p₁.2 = p₂.2 := le_antisymm (hmax p₁ p₂ hset hlt₂ hi₂)
      (hmax p₂ p₁ hset.symm hlt₁ hi₁)
    have hj_contra : ∀ {a b : Fin k × Fin k}, a ∈ P → b ∈ P →
        ({mod3ChooseI a.1 a.2, a.1, a.2} : Finset (Fin k)) =
          {mod3ChooseI b.1 b.2, b.1, b.2} → a.2 = b.2 → a.1.1 = 0 → b.1.1 ≠ 0 → False := by
      intro a b ha hb hab h2eq ha0 hb0
      have h3 : 3 ≤ a.2.1 := (hP_prop _ ha).2.2.2.2 ha0
      have hblt : b.1.1 < b.2.1 := (hP_prop _ hb).1
      have h2v : a.2.1 = b.2.1 := congrArg Fin.val h2eq
      have hm1 : mod3ChooseI a.1 a.2 ∈ ({mod3ChooseI b.1 b.2, b.1, b.2} : Finset (Fin k)) := by
        rw [← hab]; simp
      have hb1 : b.1.1 = a.2.1 - 1 := by
        rcases Finset.mem_insert.mp hm1 with h1 | h1
        · have := congrArg Fin.val h1; simp [mod3ChooseI, ha0, hb0] at this; omega
        · rcases Finset.mem_insert.mp h1 with h1 | h1
          · have := congrArg Fin.val h1; simp [mod3ChooseI, ha0] at this; omega
          · exact False.elim ((hP_prop _ ha).2.2.2.1 ((Finset.mem_singleton.mp h1).trans h2eq.symm))
      have hm2 : a.1 ∈ ({mod3ChooseI b.1 b.2, b.1, b.2} : Finset (Fin k)) := by
        rw [← hab]; simp
      rcases Finset.mem_insert.mp hm2 with h2 | h2
      · have := congrArg Fin.val h2; simp [mod3ChooseI, hb0] at this; omega
      · rcases Finset.mem_insert.mp h2 with h2 | h2
        · have := congrArg Fin.val h2; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp h2); omega
    refine Prod.ext ?_ hl_eq
    by_cases h01 : p₁.1.1 = 0 <;> by_cases h02 : p₂.1.1 = 0
    · exact Fin.ext (h01.trans h02.symm)
    · exact False.elim (hj_contra hp₁ hp₂ hset hl_eq h01 h02)
    · exact False.elim (hj_contra hp₂ hp₁ hset.symm hl_eq.symm h02 h01)
    · have hlt_m : ∀ a : Fin k × Fin k, a.1.1 ≠ 0 → mod3ChooseI a.1 a.2 < a.1 := fun a ha0 ↦ by
        change (mod3ChooseI a.1 a.2).val < a.1.val; simp [mod3ChooseI, ha0]; omega
      have hle1 : ∀ a b : Fin k × Fin k, a ∈ P → b ∈ P →
          ({mod3ChooseI a.1 a.2, a.1, a.2} : Finset (Fin k)) =
            {mod3ChooseI b.1 b.2, b.1, b.2} → a.2 = b.2 → b.1.1 ≠ 0 → a.1 ≤ b.1 := by
        intro a b ha hb hab h2eq hb0
        have hm : a.1 ∈ ({mod3ChooseI b.1 b.2, b.1, b.2} : Finset (Fin k)) := by rw [← hab]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · rw [h]; exact (hlt_m b hb0).le
        · rcases Finset.mem_insert.mp h with h | h
          · rw [h]
          · exact absurd (Finset.mem_singleton.mp h |>.trans h2eq.symm) (hP_prop _ ha).1.ne
      exact le_antisymm (hle1 p₁ p₂ hp₁ hp₂ hset hl_eq h02)
        (hle1 p₂ p₁ hp₂ hp₁ hset.symm hl_eq.symm h01)
  let pTerm : Fin k × Fin k → ℝ := fun p ↦
    (x (basisVec (mod3ChooseI p.1 p.2))) ^ (d - k) +
      ((2 : ℝ) ^ (d - k) - 1) * (x (pairVec p.1 p.2)) ^ (d - k)
  have hsi_mod := strongIneq_modify_image hkd h P wMap hwMap_inj pTerm fun p hp ↦ by
    obtain ⟨_, hi_lt, hij, hil, _⟩ := hP_prop p hp
    have hxy : x (basisVec (mod3ChooseI p.1 p.2)) + x (pairVec p.1 p.2) ≤ y (wMap p) := by
      simpa [wMap, f3, toGrid_basisVec_add_pairVec hij hil] using
        h.sum_le (basisVec (mod3ChooseI p.1 p.2)) (pairVec p.1 p.2)
    have hle_p : basisVec p.2 ≤ pairVec p.1 p.2 := by
      rw [← indVec_singleton p.2]
      exact indVec_mono (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact le_trans (pow_add_ge_of_le (h.x_nonneg _)
      ((h.mono _ _ hle_p).trans (hanti (le_of_lt hi_lt))) (by omega))
      (pow_le_pow_left₀ (add_nonneg (h.x_nonneg _) (h.x_nonneg _)) hxy (d - k))
  have hsum_P_eval : ∑ p ∈ P, (pTerm p - siTerm d k x (wMap p)) =
      (∑ p ∈ P, (x (basisVec (mod3ChooseI p.1 p.2))) ^ (d - k)) +
      ((2 : ℝ) ^ (d - k) - 1) * (∑ p ∈ P, (x (pairVec p.1 p.2)) ^ (d - k)) -
      ((Nat.choose k 2 - 2 : ℕ) : ℝ) * (x 0) ^ (d - k) -
      ((2 : ℝ) ^ (d - k) - 1) * (∑ p ∈ P, (x (f3 p)) ^ (d - k)) := by
    simp_rw [pTerm, siTerm, wMap, wMinus_toGrid, wPlus_toGrid]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hP_card]; ring
  have hsum_x1 : sliceSum k (d - k) x 1 ≤
      ∑ p ∈ P, (x (basisVec (mod3ChooseI p.1 p.2))) ^ (d - k) := by
    let p12 : Fin k × Fin k := (i1, i2)
    have hp12 : p12 ∈ P := (hmemP i1 i2).mpr ⟨by simp [i1, i2], by simp [i1]⟩
    have hi_p12 : mod3ChooseI p12.1 p12.2 = i0 := Fin.ext (by simp [mod3ChooseI, p12, i1, i0])
    let g : Fin k → Fin k × Fin k := fun a ↦
      if a.1 = 0 then (i1, ⟨3, by omega⟩) else if a.1 = 1 then (i2, ⟨3, by omega⟩)
      else if hlt : a.1 + 1 < k then (i0, ⟨a.1 + 1, hlt⟩) else p12
    have hg_prop : ∀ a ∈ Finset.univ.erase ikm1,
        g a ∈ P.erase p12 ∧ mod3ChooseI (g a).1 (g a).2 = a := fun a ha ↦ by
      have ha_lt : a.1 + 1 < k := by
        have : a.1 ≠ k - 1 := fun hv ↦ Finset.ne_of_mem_erase ha (Fin.ext hv); omega
      rcases eq_or_ne a.1 0 with ha0 | ha0
      · rw [show g a = (i1, ⟨3, by omega⟩) by simp [g, ha0], Finset.mem_erase, hmemP]
        exact ⟨⟨by simp [p12, Prod.ext_iff, Fin.ext_iff, i1, i2], by simp [i1]⟩,
          Fin.ext (by simp [mod3ChooseI, i1, ha0])⟩
      · rcases eq_or_ne a.1 1 with ha1 | ha1
        · rw [show g a = (i2, ⟨3, by omega⟩) by simp [g, ha1], Finset.mem_erase, hmemP]
          exact ⟨⟨by simp [p12, Prod.ext_iff, Fin.ext_iff, i1, i2], by simp [i2]⟩,
            Fin.ext (by simp [mod3ChooseI, i2, ha1])⟩
        · rw [show g a = (i0, ⟨a.1 + 1, ha_lt⟩) by simp [g, ha0, ha1, ha_lt],
            Finset.mem_erase, hmemP]
          exact ⟨⟨by simp [p12, Prod.ext_iff, Fin.ext_iff, i0, i1],
            ⟨by simp [i0], fun _ ↦ by dsimp; omega⟩⟩, Fin.ext (by simp [mod3ChooseI, i0])⟩
    have hg_inj : Set.InjOn g (Finset.univ.erase ikm1) := fun a₁ ha₁ a₂ ha₂ hga ↦ by
      rw [← (hg_prop a₁ ha₁).2, hga, (hg_prop a₂ ha₂).2]
    have hfib : ∑ a ∈ Finset.univ.erase ikm1, (x (basisVec a)) ^ (d - k) ≤
        ∑ p ∈ P.erase p12, (x (basisVec (mod3ChooseI p.1 p.2))) ^ (d - k) := by
      rw [Finset.sum_congr rfl fun a ha ↦
        congrArg (fun z ↦ (x (basisVec z)) ^ (d - k)) (hg_prop a ha).2.symm]
      rw [← Finset.sum_image (f := fun p : Fin k × Fin k ↦
        (x (basisVec (mod3ChooseI p.1 p.2))) ^ (d - k)) (fun _ h₁ _ h₂ ↦ hg_inj h₁ h₂)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun a ha ↦ (hg_prop a ha).1)
        (fun _ _ _ ↦ pow_nonneg (h.x_nonneg _) _)
    have h0_ge_km1 := pow_le_pow_left₀ (h.x_nonneg _)
      (hanti (by change (0 : ℕ) ≤ k - 1; omega : i0 ≤ ikm1)) (d - k)
    rw [sliceSum_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ ikm1),
      ← Finset.add_sum_erase _ _ hp12, hi_p12]; linarith
  have hsum_x2 : sliceSum k (d - k) x 2 - 2 * sliceSum k (d - k) x 0 ≤
      ∑ p ∈ P, (x (pairVec p.1 p.2)) ^ (d - k) := by
    rw [sliceSum_two, sliceSum_zero]; change ∑ p ∈ allPairs, _ - _ ≤ _
    rw [← Finset.sdiff_union_of_subset hsub_pairs, Finset.sum_union disjoint_sdiff_self_left,
      Finset.sum_pair hne_pairs]
    linarith [pow_le_pow_left₀ (h.x_nonneg _) (h.mono 0 (pairVec i0 i1) (fun _ ↦ Fin.zero_le _))
      (d - k), pow_le_pow_left₀ (h.x_nonneg _) (h.mono 0 (pairVec i0 i2) (fun _ ↦ Fin.zero_le _))
      (d - k)]
  have hsum_x3 : ∑ p ∈ P, (x (f3 p)) ^ (d - k) ≤ sliceSum k (d - k) x 3 := by
    rw [sliceSum_def, ← Finset.sum_image (f := fun u : Fin k → Fin 2 ↦ (x u) ^ (d - k))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ hwMap_inj hp₁ hp₂ (congrArg toGrid heq))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_)
      (fun u _ _ ↦ pow_nonneg (h.x_nonneg u) _)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hlt, _, hij, hil, _⟩ := hP_prop p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f3]
    rw [hammingWeight_indVec, Finset.card_insert_of_notMem (by simp [hij, hil]),
      Finset.card_pair hlt.ne]
  have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d - k) - 1 := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d - k)]
  have hchoose_ge : 2 ≤ Nat.choose k 2 := by
    have hk1 : 3 ≤ k - 1 := by omega
    rw [Nat.choose_two_right]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  have hcast_c : ((Nat.choose k 2 - 2 : ℕ) : ℝ) = (Nat.choose k 2 : ℝ) - 2 := by
    rw [Nat.cast_sub hchoose_ge]; norm_num
  have hdiff_s : ∑ s ∈ Finset.range (k + 1), strongCoeffMod3 d k s * sliceSum k (d - k) x s -
      ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s =
      sliceSum k (d - k) x 1 + ((2 : ℝ) ^ (d - k) - 1) * sliceSum k (d - k) x 2 -
        ((Nat.choose k 2 : ℝ) + 2 * (2 : ℝ) ^ (d - k) - 4) * sliceSum k (d - k) x 0 -
        ((2 : ℝ) ^ (d - k) - 1) * sliceSum k (d - k) x 3 := by
    rw [sum_range_diff_of_eq k {0, 1, 2, 3}
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                     rw [Finset.mem_range]; omega) _ _
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                     simp [strongCoeffMod3_def, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2])]
    simp [strongCoeffMod3_def, pow_succ']; ring
  rw [hsum_P_eval, ← sliceSum_zero x, hcast_c] at hsi_mod
  linarith [mul_le_mul_of_nonneg_left hsum_x2 h2_nn, mul_le_mul_of_nonneg_left hsum_x3 h2_nn]

/-- **Modified Strong Inequality 3 (Repaired)**. For all $4 \le k < d$
under `ValidCubeSeq k x y`,
$$\sum_{s=0}^k D_s' X_s \le \sum_{w \in \{0,1,2\}^k} y_w^{d-k}.$$ -/
theorem strongIneq3 {d k : ℕ} (hk4 : 4 ≤ k) (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    ∑ s ∈ Finset.range (k + 1), strongCoeffMod3 d k s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  obtain ⟨σ, hanti⟩ := exists_sorted_reindex x
  have hre := strongIneq3_sorted hk4 hkd (h.reindex σ.symm) hanti
  simp_rw [sliceSum_comp] at hre; rwa [sum_y_comp] at hre

/-! ### Section 4: Modified Strong Inequality 4 (`lem:strongineq4`) -/

/-- Coefficients $D'_s$ for the fourth modified strong inequality. -/
@[expose] noncomputable def strongCoeffMod4 (d k t s : ℕ) : ℝ :=
  if s = 0 then strongCoeff d k 0 - (Nat.choose k t : ℝ)
  else if s = 1 then strongCoeff d k 1 + (Nat.choose k t : ℝ) / (k : ℝ)
  else if s = t - 1 then
    strongCoeff d k (t - 1) + (Nat.choose k t : ℝ) / (Nat.choose k (t - 1) : ℝ)
  else if s = t then strongCoeff d k t - (2 : ℝ) ^ (d - k) + 1
  else strongCoeff d k s

/-- Definitional unfolding of `strongCoeffMod4`. -/
theorem strongCoeffMod4_def (d k t s : ℕ) :
    strongCoeffMod4 d k t s =
      if s = 0 then strongCoeff d k 0 - (Nat.choose k t : ℝ)
      else if s = 1 then strongCoeff d k 1 + (Nat.choose k t : ℝ) / (k : ℝ)
      else if s = t - 1 then
        strongCoeff d k (t - 1) + (Nat.choose k t : ℝ) / (Nat.choose k (t - 1) : ℝ)
      else if s = t then strongCoeff d k t - (2 : ℝ) ^ (d - k) + 1
      else strongCoeff d k s :=
  rfl

private theorem card_slice_coord_one {k t : ℕ} (ht1 : 1 ≤ t) (i : Fin k) :
    (Finset.univ.filter fun w : Fin k → Fin 2 ↦ hammingWeight w = t ∧ w i = 1).card =
      Nat.choose (k - 1) (t - 1) := by
  rw [show k - 1 = (Finset.univ.erase i : Finset (Fin k)).card from by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin],
    ← Finset.card_powersetCard]
  symm
  refine Finset.card_nbij (fun S ↦ indVec (insert i S)) ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at hS
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hammingWeight_indVec, Finset.card_insert_of_notMem hS.1.2, hS.2]; omega,
      by simp [indVec]⟩)
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at hS₁ hS₂
    have hs := congrArg (fun S ↦ S.erase i) (indVec_inj heq)
    rwa [Finset.erase_insert hS₁.1.2, Finset.erase_insert hS₂.1.2] at hs
  · intro w hw; rw [Finset.mem_coe, Finset.mem_filter] at hw
    have hi : i ∈ supportFinset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2⟩
    refine ⟨(supportFinset w).erase i, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase i (Finset.subset_univ _),
        by rw [Finset.card_erase_of_mem hi, ← hammingWeight_eq_card_support, hw.2.1]⟩), ?_⟩
    dsimp only; rw [Finset.insert_erase hi, indVec_supportFinset]

private theorem toGrid_basisVec_add_update_zero {k : ℕ} {w : Fin k → Fin 2} {i : Fin k}
    (hi : w i = 1) : toGrid (basisVec i) + toGrid (Function.update w i 0) = toGrid w := by
  have hup : Function.update w i 0 = indVec ((supportFinset w).erase i) := by
    ext j; by_cases hj : j = i
    · simp [indVec, hj]
    · by_cases h1 : w j = 1
      · simp [indVec, supportFinset, hj, h1]
      · have hj0 : w j = 0 := Fin.ext (by have := (w j).2; have := Fin.val_ne_of_ne h1; omega)
        simp [indVec, supportFinset, hj, hj0]
  have hi_mem : i ∈ supportFinset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← indVec_singleton i, hup,
    toGrid_indVec_add (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)),
    Finset.singleton_union, Finset.insert_erase hi_mem, indVec_supportFinset]

private theorem hammingWeight_update_eq {k : ℕ} (v : Fin k → Fin 2) (i : Fin k) (b : Fin 2) :
    hammingWeight (Function.update v i b) + (v i).val = hammingWeight v + b.val := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j ↦ (v j).val) (Finset.mem_univ i),
    Function.update_self, Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  omega

private theorem card_coord_zero_of_weight {k s : ℕ} {v : Fin k → Fin 2}
    (hw : hammingWeight v = s) :
    (Finset.univ.filter fun i : Fin k ↦ v i = 0).card = k - s := by
  have hcomp : Finset.univ.filter (fun i : Fin k ↦ v i = 0) = (supportFinset v)ᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, supportFinset]
    exact (by decide : ∀ b : Fin 2, b = 0 ↔ ¬ b = 1) (v i)
  rw [hcomp, Finset.card_compl, Fintype.card_fin, ← hammingWeight_eq_card_support, hw]

/-- **Modified Strong Inequality 4**. For $3 \le t \le k < d$
under `ValidCubeSeq k x y`,
$$\sum_{s=0}^k D_s' X_s \le \sum_{w \in \{0,1,2\}^k} y_w^{d-k}.$$ -/
theorem strongIneq4 {d k t : ℕ} (ht3 : 3 ≤ t) (htk : t ≤ k) (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    ∑ s ∈ Finset.range (k + 1), strongCoeffMod4 d k t s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  classical
  let W : Finset (Fin k → Fin 2) := Finset.univ.filter fun w : Fin k → Fin 2 ↦ hammingWeight w = t
  let Wpred : Finset (Fin k → Fin 2) :=
    Finset.univ.filter fun v : Fin k → Fin 2 ↦ hammingWeight v = t - 1
  let wMod : (Fin k → Fin 2) → ℝ := fun w ↦
    (t : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ w i = 1),
      ((x (basisVec i)) ^ (d - k) + (x (Function.update w i 0)) ^ (d - k))
  have hsi_mod := strongIneq_modify_image hkd h W toGrid
    (fun _ _ _ _ heq ↦ toGrid_inj heq) wMod fun w hw ↦ by
      have hcard : (Finset.univ.filter (fun i : Fin k ↦ w i = 1)).card = t := by
        rw [← (Finset.mem_filter.mp hw).2, hammingWeight_eq_card_support, supportFinset]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ w i = 1),
            ((x (basisVec i)) ^ (d - k) + (x (Function.update w i 0)) ^ (d - k)) ≤
          (t : ℝ) * (y (toGrid w)) ^ (d - k) := by
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
        have hxy : x (basisVec i) + x (Function.update w i 0) ≤ y (toGrid w) := by
          simpa [toGrid_basisVec_add_update_zero (Finset.mem_filter.mp hi).2] using
            h.sum_le (basisVec i) (Function.update w i 0)
        exact le_trans (pow_add_ge_pow_add (h.x_nonneg _) (h.x_nonneg _) (by omega))
          (pow_le_pow_left₀ (add_nonneg (h.x_nonneg _) (h.x_nonneg _)) hxy (d - k))
      exact (inv_mul_le_iff₀ ht_pos).mpr hsum_le
  have hsum_basis :
      ∑ w ∈ W, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ w i = 1), (x (basisVec i)) ^ (d - k) =
      ((Nat.choose (k - 1) (t - 1) : ℕ) : ℝ) * sliceSum k (d - k) x 1 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
        card_slice_coord_one (by omega) i], ← Finset.mul_sum, sliceSum_one]
  have hsum_pred :
      ∑ w ∈ W, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ w i = 1),
        (x (Function.update w i 0)) ^ (d - k) =
      ((k - (t - 1) : ℕ) : ℝ) * sliceSum k (d - k) x (t - 1) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hswap :
        ∑ i : Fin k, ∑ w ∈ W, (if w i = 1 then (x (Function.update w i 0)) ^ (d - k) else 0) =
          ∑ i : Fin k, ∑ v ∈ Wpred, (if v i = 0 then (x v) ^ (d - k) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun w ↦ Function.update w i 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro w hw; rw [Finset.mem_filter, Finset.mem_filter] at hw
        have := hammingWeight_update_eq w i 0; rw [hw.1.2, hw.2] at this
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Function.update_self _ _ _⟩
      · intro w₁ hw₁ w₂ hw₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        ext j; by_cases hj : j = i
        · subst hj; rw [hw₁.2, hw₂.2]
        · have hup := congrFun heq j; dsimp only at hup
          rw [Function.update_of_ne hj, Function.update_of_ne hj] at hup; exact congrArg Fin.val hup
      · intro v hv; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hv
        have := hammingWeight_update_eq v i 1; rw [hv.1.2, hv.2] at this
        refine ⟨Function.update v i 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Function.update_self _ _ _⟩), ?_⟩
        dsimp only; rw [Function.update_idem, Function.update_eq_self_iff.mpr hv.2.symm]
    rw [hswap, Finset.sum_comm, sliceSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_coord_zero_of_weight (Finset.mem_filter.mp hv).2]
  have hsum_si : ∑ w ∈ W, siTerm d k x (toGrid w) =
      (Nat.choose k t : ℝ) * sliceSum k (d - k) x 0 +
      ((2 : ℝ) ^ (d - k) - 1) * sliceSum k (d - k) x t := by
    simp_rw [siTerm, wMinus_toGrid, wPlus_toGrid]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_slice_eq_choose,
      ← Finset.mul_sum, sliceSum_zero, sliceSum_def]
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hchoose_1 : (t : ℝ)⁻¹ * ((Nat.choose (k - 1) (t - 1) : ℕ) : ℝ) =
      (Nat.choose k t : ℝ) / (k : ℝ) := by
    have hnat : k * Nat.choose (k - 1) (t - 1) = Nat.choose k t * t := by
      rw [show k = (k - 1) + 1 by omega, show t = (t - 1) + 1 by omega]
      exact Nat.add_one_mul_choose_eq (k - 1) (t - 1)
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
    exact_mod_cast (by linarith [hnat] : Nat.choose (k - 1) (t - 1) * k = t * Nat.choose k t)
  have hchoose_2 : (t : ℝ)⁻¹ * ((k - (t - 1) : ℕ) : ℝ) =
      (Nat.choose k t : ℝ) / (Nat.choose k (t - 1) : ℝ) := by
    have hnat : Nat.choose k t * t = Nat.choose k (t - 1) * (k - (t - 1)) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]; exact Nat.choose_succ_right_eq k (t - 1)
    have hc_ne : (Nat.choose k (t - 1) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (by omega : t - 1 ≤ k)).ne'
    field_simp
    exact_mod_cast (by linarith [hnat] :
      (k - (t - 1)) * Nat.choose k (t - 1) = t * Nat.choose k t)
  have hsum_wMod : ∑ w ∈ W, wMod w =
      ((Nat.choose k t : ℝ) / (k : ℝ)) * sliceSum k (d - k) x 1 +
      ((Nat.choose k t : ℝ) / (Nat.choose k (t - 1) : ℝ)) * sliceSum k (d - k) x (t - 1) := by
    simp only [wMod, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_basis, hsum_pred]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hchoose_1, hchoose_2]
  have hdiff_s : ∑ s ∈ Finset.range (k + 1), strongCoeffMod4 d k t s * sliceSum k (d - k) x s -
      ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s =
      ((Nat.choose k t : ℝ) / (k : ℝ)) * sliceSum k (d - k) x 1 +
        ((Nat.choose k t : ℝ) / (Nat.choose k (t - 1) : ℝ)) * sliceSum k (d - k) x (t - 1) -
        (Nat.choose k t : ℝ) * sliceSum k (d - k) x 0 -
        ((2 : ℝ) ^ (d - k) - 1) * sliceSum k (d - k) x t := by
    rw [sum_range_diff_of_eq k {0, 1, t - 1, t}
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                     rw [Finset.mem_range]; omega) _ _
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                     simp [strongCoeffMod4_def, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    simp only [strongCoeffMod4_def, ite_true, show ¬ (1 : ℕ) = 0 by omega,
      show ¬ t - 1 = 0 by omega, show ¬ t - 1 = 1 by omega, show ¬ t = 0 by omega,
      show ¬ t = 1 by omega, show ¬ t = t - 1 by omega, ite_false]; ring
  rw [Finset.sum_sub_distrib, hsum_wMod, hsum_si] at hsi_mod; linarith

end Papers.arxiv_2512_14403
