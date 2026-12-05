module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.MinkowskiWeyl

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Local-Global Principles for Symmetric Cone Chains

This module formalizes Section 4 of Dinh Van Le's paper (`arXiv:2505.11786v1`): coordinate
truncation and merging helpers, the support-reduction lemma (`l:support-reduction`, `cl:notin`,
`cl:nonnegative`), the local-global characterization of `Sym`-equivariant finite generation
(`t:finte-generation`), and the characterization of stabilizing `Sym`-invariant cone chains
(`t:stabilizing-cones`).

## Main declarations

- `truncVec`, `padVecLinear_truncVec_of_vanish`,
  `exists_localSymAct_padVecLinear_trunc_of_localSupportSize_le`: truncation and permutation
  compression into lower-dimensional ambient spaces.
- `mergeLastTwo`, `padVecLinear_mergeLastTwo_apply`: merging the last two coordinates of a vector.
- `support_reduction_local`: local support-reduction lemma (`n ≥ 3 * p ^ 2`).
- `local_global_fg_cone_tfae`, `isSymEquivFG_chainConeLimit_iff`,
  `stabilizesAt_of_equiv_fg_bound`: local-global finite generation and `3 * p ^ 2` bound.
- `stabilizing_cone_chain_tfae`: five-way equivalence for stabilizing `Sym`-invariant cone chains.

## Formalization Notes

In the proof of `t:finte-generation` (line 876), the source writes `0 \cdot w_s` instead of
`0 \cdot w_r`; the formalized proof uses `w_r` via `insertZeroCoord_dotProduct`.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators

/-! ### Coordinate truncation and merging helpers -/

section CoordHelpers

/-- Truncation of `u : Fin n → ℝ` to its first `m` coordinates (`m ≤ n`). -/
def truncVec {m n : ℕ} (hmn : m ≤ n) (u : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ u ⟨i, lt_of_lt_of_le i.isLt hmn⟩

@[simp]
lemma truncVec_apply {m n : ℕ} (hmn : m ≤ n) (u : Fin n → ℝ) (i : Fin m) :
    truncVec hmn u i = u ⟨i, lt_of_lt_of_le i.isLt hmn⟩ := by rfl

/-- If `u : Fin n → ℝ` vanishes on all coordinates `≥ m`, then zero-padding `truncVec hmn u`
recovers `u`. -/
lemma padVecLinear_truncVec_of_vanish {m n : ℕ} (hmn : m ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i : Fin n, m ≤ (i : ℕ) → u i = 0) :
    padVecLinear hmn (truncVec hmn u) = u := by
  ext i; by_cases hi : (i : ℕ) < m
  · rw [padVecLinear_apply_lt hmn _ hi, truncVec_apply]
  · rw [padVecLinear_apply_ge hmn _ (not_lt.mp hi), hu i (not_lt.mp hi)]

private lemma card_filter_ne_zero_eq {n : ℕ} (u : Fin n → ℝ) :
    (by classical exact (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card) =
      localSupportSize u :=
  (localSupportSize_def u).symm

/-- Every `u : Fin n → ℝ` with `localSupportSize u ≤ m` (`m ≤ n`) can be permuted into the image
of `padVecLinear hmn`. -/
lemma exists_localSymAct_padVecLinear_trunc_of_localSupportSize_le {m n : ℕ} {u : Fin n → ℝ}
    (hu : localSupportSize u ≤ m) (hmn : m ≤ n) :
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin m → ℝ), localSymAct n σ u = padVecLinear hmn w := by
  classical
  let ind : Fin n → ℝ := fun i ↦ if u i = 0 then 1 else 0
  obtain ⟨σ, hσ⟩ := exists_localSymAct_mem_orderedSet ind
  have hmono : Monotone (localSymAct n σ ind) := mem_orderedSet_iff.mp hσ
  have hdown : ∀ {i j : Fin n}, i ≤ j → localSymAct n σ u j ≠ 0 →
      localSymAct n σ u i ≠ 0 := fun hij hj hi ↦ by
    rw [localSymAct_apply] at hj hi
    have hle := hmono hij
    simp only [localSymAct_apply, ind, hj, hi, ↓reduceIte] at hle; linarith
  have hvan : ∀ i : Fin n, m ≤ (i : ℕ) → localSymAct n σ u i = 0 := fun i him ↦ by_contra
    fun hne ↦ by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ localSymAct n σ u j ≠ 0
      have hScard : S.card ≤ m :=
        (by convert card_filter_ne_zero_eq (localSymAct n σ u) :
          S.card = localSupportSize (localSymAct n σ u)).trans_le
          (by rw [localSupportSize_localSymAct]; exact hu)
      let f : Fin (m + 1) → Fin n := fun k ↦ ⟨k.1, by have := i.isLt; omega⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
      have hsub : (Finset.univ : Finset (Fin (m + 1))).map ⟨f, hf_inj⟩ ⊆ S := fun j hj ↦ by
        rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown (show (k : ℕ) ≤ i by omega) hne⟩
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega
  exact ⟨σ, truncVec hmn (localSymAct n σ u), (padVecLinear_truncVec_of_vanish hmn hvan).symm⟩

/-- Merging the last two coordinates of `u : Fin n → ℝ` (`n ≥ 2`) by summing them. -/
def mergeLastTwo {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ if hi : (i : ℕ) < n - 2 then u ⟨i, by omega⟩
    else u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩

@[simp]
lemma mergeLastTwo_apply_lt {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) {i : Fin (n - 1)}
    (hi : (i : ℕ) < n - 2) :
    mergeLastTwo hn u i = u ⟨i, by omega⟩ := by dsimp only [mergeLastTwo]; exact dite_eq_left hi

@[simp]
lemma mergeLastTwo_apply_last {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) :
    mergeLastTwo hn u ⟨n - 2, by omega⟩ = u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩ := by
  dsimp only [mergeLastTwo]; exact dite_eq_right (by omega)

/-- Coordinate evaluation of `padVecLinear (Nat.sub_le n 1) (mergeLastTwo hn u)`. -/
lemma padVecLinear_mergeLastTwo_apply {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) (i : Fin n) :
    padVecLinear (Nat.sub_le n 1) (mergeLastTwo hn u) i =
      if hi : (i : ℕ) < n - 2 then u ⟨i, by omega⟩
      else if (i : ℕ) = n - 2 then u ⟨n - 2, by omega⟩ + u ⟨n - 1, by omega⟩
      else 0 := by
  by_cases hi1 : (i : ℕ) < n - 2
  · rw [padVecLinear_apply_lt (Nat.sub_le n 1) _ (by omega : (i : ℕ) < n - 1),
      mergeLastTwo_apply_lt hn u (i := ⟨i, by omega⟩) hi1]; simp [hi1]
  · by_cases hi2 : (i : ℕ) = n - 2
    · rw [padVecLinear_apply_lt (Nat.sub_le n 1) _ (by omega : (i : ℕ) < n - 1),
        show (⟨i, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from Fin.ext hi2,
        mergeLastTwo_apply_last]; simp [hi2]
    · rw [padVecLinear_apply_ge (Nat.sub_le n 1) _ (by have := i.isLt; omega)]; simp [hi1, hi2]

end CoordHelpers

/-! ### Support reduction lemma -/

section SupportReduction

private lemma exists_merge_pair_of_ne_zero {p n : ℕ} (hp : 1 ≤ p) (hn : 3 * p ^ 2 ≤ n)
    {v : Fin n → (Fin n → ℝ)} (hv_supp : ∀ i : Fin n, localSupportSize (v i) ≤ p)
    (u : Fin n → ℝ) (hne : ∀ j : Fin n, ∃ i : Fin n, v i j ≠ 0) :
    ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ (∀ i : Fin n, v i c₂ ≠ 0 → v i c₁ = 0) ∧
      0 ≤ u c₁ * u c₂ := by
  classical
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
  have hn3 : 3 ≤ n := by omega
  let supp : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun l : Fin n ↦ v i l ≠ 0
  let T : Fin n → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i : Fin n ↦ v i j ≠ 0
  let S : Fin n → Finset (Fin n) := fun j ↦ (T j).biUnion supp
  have hsupp_card (i : Fin n) : (supp i).card ≤ p := by
    simpa [supp, card_filter_ne_zero_eq] using hv_supp i
  have hSj_card (j : Fin n) : (S j).card ≤ p * (T j).card := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun i _ ↦ hsupp_card i).trans_eq (by simp [mul_comm]))
  have hdouble : ∑ j : Fin n, (T j).card ≤ n * p := by
    have hswap : ∑ j : Fin n, (T j).card = ∑ i : Fin n, (supp i).card := by
      simp only [T, supp, Finset.card_filter]; exact Finset.sum_comm
    exact hswap ▸ (Finset.sum_le_sum fun i _ ↦ hsupp_card i).trans_eq (by simp)
  have hj_mem_Sj (j : Fin n) : j ∈ S j := by
    obtain ⟨i, hi⟩ := hne j
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨b, -, hb_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun j ↦ (T j).card) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hnTb : n * (T b).card ≤ n * p :=
    ((by simp : n * (T b).card = ∑ _ : Fin n, (T b).card).trans_le
      (Finset.sum_le_sum fun j _ ↦ hb_min j (Finset.mem_univ _))).trans hdouble
  have hSb_card : (S b).card ≤ p ^ 2 := (hSj_card b).trans
    ((Nat.mul_le_mul_left p (Nat.le_of_mul_le_mul_left hnTb (by omega))).trans_eq (sq p).symm)
  have hcompl_card : n - p ^ 2 ≤ (S b)ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image (S b)ᶜ (fun j ↦ (T j).card)
    (Finset.card_pos.mp (by omega))
  have ha_not : a ∉ S b := Finset.mem_compl.mp ha_mem
  have hTa_mul : (n - p ^ 2) * (T a).card ≤ n * p := (Nat.mul_le_mul_right _ hcompl_card).trans <|
    ((by simp : (S b)ᶜ.card * (T a).card = ∑ _ ∈ (S b)ᶜ, (T a).card).trans_le <|
      (Finset.sum_le_sum fun j hj ↦ ha_min j hj).trans <|
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hdouble)
  have hTa_lt : (T a).card < 2 * p := by
    by_contra hge
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    have hmul_le : (2 * p ^ 2 + d) * (2 * p) ≤ (3 * p ^ 2 + d) * p :=
      (by rw [show n - p ^ 2 = 2 * p ^ 2 + d by omega] :
          (2 * p ^ 2 + d) * (2 * p) = (n - p ^ 2) * (2 * p)).trans_le <|
        (Nat.mul_le_mul_left _ (not_lt.mp hge)).trans (hTa_mul.trans_eq (by rw [hd]))
    have hdiff : (3 * p ^ 2 + d) * p + (p ^ 2 * p + d * p) = (2 * p ^ 2 + d) * (2 * p) := by ring
    have hp3 : 1 ≤ p ^ 2 * p := Nat.mul_pos hp2 hp; omega
  have hSa_card : (S a).card < 2 * p ^ 2 :=
    (hSj_card a).trans_lt ((Nat.mul_lt_mul_of_pos_left hTa_lt hp).trans_eq (by ring))
  have hunion_card : (S a ∪ S b).card < 3 * p ^ 2 := (Finset.card_union_le _ _).trans_lt (by omega)
  obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]; omega : 0 < (S a ∪ S b)ᶜ.card)
  rw [Finset.mem_compl, Finset.mem_union, not_or] at hk_mem
  have hvanish {c₁ c₂ : Fin n} (hc : c₁ ∉ S c₂) : ∀ i : Fin n, v i c₂ ≠ 0 → v i c₁ = 0 :=
    fun i hi2 ↦ by_contra fun hi1 ↦ hc (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩)
  rcases le_or_gt 0 (u a * u b) with hab | hab
  · exact ⟨a, b, fun h ↦ ha_not (h ▸ hj_mem_Sj b), hvanish ha_not, hab⟩
  · rcases le_or_gt 0 (u k * u b) with hkb | hkb
    · exact ⟨k, b, fun h ↦ hk_mem.2 (h ▸ hj_mem_Sj b), hvanish hk_mem.2, hkb⟩
    · refine ⟨k, a, fun h ↦ hk_mem.1 (h ▸ hj_mem_Sj a), hvanish hk_mem.1, ?_⟩
      have hsq : 0 < u b * u b := mul_self_pos.mpr fun hb ↦ by simp [hb] at hab
      have hmul : 0 < (u k * u a) * (u b * u b) := by
        linarith [mul_pos_of_neg_of_neg hab hkb,
          show (u a * u b) * (u k * u b) = (u k * u a) * (u b * u b) by ring]
      exact (pos_of_mul_pos_left hmul hsq.le).le

/-- **Support reduction lemma**: if `p ≥ 1`, `3 * p ^ 2 ≤ n`, and a `Sym(n)`-invariant cone
`C_n ⊆ Fin n → ℝ` is generated by vectors of support size at most `p`, then every `u ∈ C_n` can
be permuted so that its last two coordinates have nonnegative product and their merge lies in
`C_n`. -/
theorem support_reduction_local {p n : ℕ} (hp : 1 ≤ p) (hn : 3 * p ^ 2 ≤ n)
    {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : IsLocalSymInvariant (C_n : Set (Fin n → ℝ)))
    {G : Set (Fin n → ℝ)} (hG_supp : ∀ g ∈ G, localSupportSize g ≤ p)
    (hG_gen : PointedCone.hull ℝ G = C_n) (u : Fin n → ℝ) (hu : u ∈ C_n) :
    ∃ σ : Equiv.Perm (Fin n),
      0 ≤ localSymAct n σ u ⟨n - 2, by have := one_le_pow₀ (n := 2) hp; omega⟩ *
          localSymAct n σ u ⟨n - 1, by have := one_le_pow₀ (n := 2) hp; omega⟩ ∧
        padVecLinear (Nat.sub_le n 1)
          (mergeLastTwo (by have := one_le_pow₀ (n := 2) hp; omega : 2 ≤ n)
            (localSymAct n σ u)) ∈ C_n := by
  classical
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp; have hn3 : 3 ≤ n := by omega
  obtain ⟨m, hm, c, v, hc_pos, hv_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull (hG_gen ▸ hu)
  have hmn : m ≤ n := by simpa [Module.finrank_fin_fun] using hm
  let lam : Fin n → ℝ := fun i ↦ if hi : (i : ℕ) < m then c ⟨i, hi⟩ else 0
  let v' : Fin n → (Fin n → ℝ) := fun i ↦ if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0
  have hlam_nonneg (i : Fin n) : 0 ≤ lam i := by
    dsimp only [lam]; split_ifs; exacts [(hc_pos _).le, le_rfl]
  have hv'_mem (i : Fin n) : v' i ∈ C_n := by
    dsimp only [v']; split_ifs; exacts [hG_gen ▸ PointedCone.subset_hull (hv_mem _), C_n.zero_mem]
  have hv'_supp (i : Fin n) : localSupportSize (v' i) ≤ p := by
    dsimp only [v']; split_ifs; exacts [hG_supp _ (hv_mem _), by simp]
  have hsum' : ∑ i : Fin n, lam i • v' i = u := by
    have hd : m + (n - m) = n := Nat.add_sub_of_le hmn
    let e := (Fin.castOrderIso hd).toEquiv
    rw [← Equiv.sum_comp e fun i ↦ lam i • v' i, Fin.sum_univ_add]
    have h1 : ∑ i : Fin m, lam (e (Fin.castAdd (n - m) i)) •
        v' (e (Fin.castAdd (n - m) i)) = ∑ i : Fin m, c i • v i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam, v', e]; simp
    have h2 : ∑ i : Fin (n - m), lam (e (Fin.natAdd m i)) •
        v' (e (Fin.natAdd m i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by dsimp only [lam, e]; rw [dite_eq_right (by simp), zero_smul]
    rw [h1, h2, add_zero, hsum]
  by_cases hzero : ∃ j : Fin n, u j = 0
  · obtain ⟨j, hj⟩ := hzero
    let σ : Equiv.Perm (Fin n) := Equiv.swap j ⟨n - 1, by omega⟩
    have hlast : u (σ.symm ⟨n - 1, by omega⟩) = 0 := by simpa [σ] using hj
    refine ⟨σ, by simp [localSymAct_apply, hlast], ?_⟩
    have hmerge_eq : padVecLinear (Nat.sub_le n 1)
        (mergeLastTwo (by omega : 2 ≤ n) (localSymAct n σ u)) = localSymAct n σ u := by
      ext k; rw [padVecLinear_mergeLastTwo_apply]; split_ifs with hk1 hk2
      · simp [localSymAct_apply]
      · simp [localSymAct_apply, show k = ⟨n - 2, by omega⟩ from Fin.ext hk2, hlast]
      · simp [localSymAct_apply, show k = ⟨n - 1, by omega⟩ from
          Fin.ext (by have := k.isLt; dsimp; omega), hlast]
    rw [hmerge_eq]; exact hC.localSymAct_mem σ hu
  · push Not at hzero
    have hne : ∀ j : Fin n, ∃ i : Fin n, v' i j ≠ 0 := fun j ↦ by_contra fun hall ↦ by
      push Not at hall
      refine hzero j (hsum' ▸ (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_))
      simp only [Pi.smul_apply, smul_eq_mul, hall i, mul_zero]
    obtain ⟨c₁, c₂, hc_ne, hc_disj, hc_nonneg⟩ :=
      exists_merge_pair_of_ne_zero hp hn hv'_supp u hne
    let d₁ : Fin n := ⟨n - 2, by omega⟩; let d₂ : Fin n := ⟨n - 1, by omega⟩
    have hd_ne : d₁ ≠ d₂ := by simp [d₁, d₂, Fin.ext_iff]; omega
    let σ : Equiv.Perm (Fin n) := Equiv.swap (Equiv.swap c₂ d₂ c₁) d₁ * Equiv.swap c₂ d₂
    have hσ₁ : σ c₁ = d₁ := by dsimp only [σ]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hσ₂ : σ c₂ = d₂ := by
      dsimp only [σ]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hc_ne ((Equiv.swap c₂ d₂).injective
        (h.symm.trans (Equiv.swap_apply_left c₂ d₂).symm))) hd_ne.symm
    have hsymm₁ : σ.symm d₁ = c₁ := (Equiv.symm_apply_eq σ).mpr hσ₁.symm
    have hsymm₂ : σ.symm d₂ = c₂ := (Equiv.symm_apply_eq σ).mpr hσ₂.symm
    let T₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v' i c₂ ≠ 0
    let π : Equiv.Perm (Fin n) := Equiv.swap d₁ d₂
    let z : Fin n → ℝ := (∑ i ∈ T₂, lam i • localSymAct n (π * σ) (v' i)) +
      ∑ i ∈ T₂ᶜ, lam i • localSymAct n σ (v' i)
    have hz_mem : z ∈ C_n := C_n.add_mem
      (Submodule.sum_mem C_n fun i _ ↦
        C_n.smul_mem (hlam_nonneg i) (hC.localSymAct_mem (π * σ) (hv'_mem i)))
      (Submodule.sum_mem C_n fun i _ ↦
        C_n.smul_mem (hlam_nonneg i) (hC.localSymAct_mem σ (hv'_mem i)))
    let A : Fin n → ℝ := ∑ i ∈ T₂, lam i • localSymAct n σ (v' i)
    let B : Fin n → ℝ := ∑ i ∈ T₂ᶜ, lam i • localSymAct n σ (v' i)
    have hAB : A + B = localSymAct n σ u := by
      dsimp only [A, B]; rw [Finset.sum_add_sum_compl, ← hsum', map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul (localSymAct n σ) (lam i) (v' i)).symm
    have hz_eq : z = localSymAct n π A + B := by
      dsimp only [z, A]; congr 1; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, localSymAct_mul]
    have hA_d1 : A d₁ = 0 := by
      dsimp only [A]; rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        simp [localSymAct_apply, hsymm₁, hc_disj i (Finset.mem_filter.mp hi).2]
    have hB_d2 : B d₂ = 0 := by
      dsimp only [B]; rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hi2 : v' i c₂ = 0 := by simpa [T₂] using hi
        simp [localSymAct_apply, hsymm₂, hi2]
    have hz_merge : z = padVecLinear (Nat.sub_le n 1)
        (mergeLastTwo (by omega : 2 ≤ n) (localSymAct n σ u)) := by
      rw [hz_eq]; ext k; rw [padVecLinear_mergeLastTwo_apply]
      by_cases hk1 : (k : ℕ) < n - 2
      · have hπk : π.symm k = k := by
          dsimp only [π]; rw [Equiv.symm_swap]
          exact Equiv.swap_apply_of_ne_of_ne (by simp [d₁, Fin.ext_iff]; omega)
            (by simp [d₂, Fin.ext_iff]; omega)
        have hval : (localSymAct n π A + B) k = (A + B) k := by simp [localSymAct_apply, hπk]
        rw [hval, hAB, localSymAct_apply]; simp [hk1]
      · by_cases hk2 : (k : ℕ) = n - 2
        · rw [show k = d₁ from Fin.ext hk2, show (localSymAct n π A + B) d₁ =
              (A + B) d₁ + (A + B) d₂ by
            simp only [Pi.add_apply, localSymAct_apply, (by simp [π] : π.symm d₁ = d₂)]; linarith,
            hAB]; simp [d₁, d₂]
        · rw [show k = d₂ from Fin.ext (by simp [d₂]; omega),
            show (localSymAct n π A + B) d₂ = 0 by
              simp only [Pi.add_apply, localSymAct_apply, (by simp [π] : π.symm d₂ = d₁),
                hA_d1, hB_d2, add_zero]]
          simp [show ¬ (d₂ : ℕ) < n - 2 by simp [d₂]; omega,
            show (d₂ : ℕ) ≠ n - 2 by simp [d₂]; omega]
    exact ⟨σ, by simpa [d₁, d₂, localSymAct_apply, hsymm₁, hsymm₂] using hc_nonneg,
      hz_merge ▸ hz_mem⟩

end SupportReduction

/-! ### Local-global finite generation and stabilization theorems -/

section LocalGlobalTheorems

private lemma hull_localSymOrbit_finset_eq {p n : ℕ} (hpn : p ≤ n) (G_p : Finset (Fin p → ℝ)) :
    ∃ G_n : Finset (Fin n → ℝ), (∀ u ∈ G_n, localSupportSize u ≤ p) ∧
      PointedCone.hull ℝ (G_n : Set (Fin n → ℝ)) =
        PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' (G_p : Set (Fin p → ℝ)))) := by
  classical
  let G_n : Finset (Fin n → ℝ) :=
    (Finset.univ ×ˢ G_p).image fun x ↦ localSymAct n x.1 (padVecLinear hpn x.2)
  refine ⟨G_n, fun u hu ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨⟨_, g⟩, _, rfl⟩
    rw [localSupportSize_localSymAct, localSupportSize_padVecLinear]; exact localSupportSize_le g
  · congr 1; ext y
    simp only [G_n, Finset.coe_image, Finset.coe_product, Finset.coe_univ, Set.mem_image,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists, mem_localSymOrbit_iff]
    exact ⟨fun ⟨σ, g, hg, h⟩ ↦ ⟨σ, padVecLinear hpn g, ⟨g, hg, rfl⟩, h⟩,
      fun ⟨σ, _, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨σ, g, hg, h⟩⟩

private lemma hull_localSymOrbit_pad_eq_of_eq_hull {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    {p n : ℕ} (hpn : p ≤ n) {G : Set (Fin p → ℝ)} (hG : PointedCone.hull ℝ G = C p) :
    PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G)) =
      PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' (C p : Set (Fin p → ℝ)))) := by
  refine le_antisymm (Submodule.span_mono fun y hy ↦ ?_) (Submodule.span_le.mpr fun y hy ↦ ?_)
  · rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_localSymOrbit_iff.mpr ⟨σ, padVecLinear hpn g,
      ⟨g, hG ▸ PointedCone.subset_hull hg, rfl⟩, rfl⟩
  · rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨x, hx, rfl⟩, rfl⟩
    have hmem : ∀ z ∈ PointedCone.hull ℝ G, localSymAct n σ (padVecLinear hpn z) ∈
        PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G)) := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem g hg => exact PointedCone.subset_hull (mem_localSymOrbit_iff.mpr
          ⟨σ, padVecLinear hpn g, ⟨g, hg, rfl⟩, rfl⟩)
      | zero => simp only [map_zero]; exact zero_mem _
      | add _ _ _ _ ih1 ih2 => simp only [map_add]; exact add_mem ih1 ih2
      | smul c w _ ih =>
        rw [show localSymAct n σ (padVecLinear hpn (c • w)) =
            (c : ℝ) • localSymAct n σ (padVecLinear hpn w) by
          change localSymAct n σ (padVecLinear hpn ((c : ℝ) • w)) = _; rw [map_smul, map_smul]]
        exact PointedCone.smul_mem _ c.2 ih
    exact hmem x (hG ▸ hx)

private lemma stabilizesAt_of_equiv_gen_from {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {p : ℕ} (hp : 1 ≤ p) {G_p : Set (Fin p → ℝ)}
    (hgen : ∀ n : ℕ, (hpn : p ≤ n) →
      C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G_p))) :
    G_p ⊆ C p ∧ StabilizesAtConeChain C p := by
  have hsub : G_p ⊆ C p := fun g hg ↦ by
    rw [hgen p le_rfl]
    exact PointedCone.subset_hull (subset_localSymOrbit _ ⟨g, hg, padVecLinear_refl g⟩)
  refine ⟨hsub, (stabilizesAtConeChain_iff_eq_hull_base hC).mpr ⟨hp, fun n hpn ↦ ?_⟩⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr fun y hy ↦ ?_)
  · rw [hgen n hpn]; refine Submodule.span_mono fun y hy ↦ ?_
    rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_localSymOrbit_iff.mpr ⟨σ, padVecLinear hpn g, ⟨g, hsub hg, rfl⟩, rfl⟩
  · rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨u, hu, rfl⟩, rfl⟩
    exact (hC.localSymInvariant (hp.trans hpn)).localSymAct_mem σ (hC.pad_mem hpn hp hu)

private lemma comap_succ_eq_of_stabilizes_at {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r : ℕ} (hStab : StabilizesAtConeChain C r)
    (hfg_2r : (C (2 * r)).FG) {n : ℕ} (h2rn : 2 * r ≤ n) (hfg_n : (C n).FG)
    {u : Fin n → ℝ} (hu : padVecLinear (Nat.le_succ n) u ∈ C (n + 1)) : u ∈ C n := by
  have hr1 : 1 ≤ r := (stabilizesAtConeChain_def C r ▸ hStab).1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨F_2r, hF_sub, hF_gen, hF_n⟩ :=
    finite_equivariant_dual_generators_of_stabilizes_at hC hStab hfg_2r
  have hF_n1 := (hF_n (by omega : 2 * r < n + 1)).2
  rw [← localDualCone_dual hfg_n, mem_localDualCone_iff]
  intro v hv
  have hpair_of_w : ∀ a ∈ (F_2r : Set (Fin (2 * r) → ℝ)), ∀ (σ : Equiv.Perm (Fin n))
      (w' : Fin (n + 1) → ℝ),
      w' ∈ F_insertSet hr1 (lt_two_mul_self hr1) (Nat.le_trans h2rn (Nat.le_succ n)) a →
      0 ≤ localSymAct n σ (dropCoord ⟨r, by omega⟩ w') ⬝ᵥ u := by
    intro a haF σ w' hw'
    have hw'_dual : w' ∈ localDualCone (n + 1) (C (n + 1)) :=
      hF_n1 ▸ PointedCone.subset_hull (subset_localSymOrbit _ (Set.mem_iUnion₂.mpr ⟨a, haF, hw'⟩))
    have hpair_eq : localSymAct n σ (dropCoord ⟨r, by omega⟩ w') ⬝ᵥ u =
        insertZeroCoord ⟨r, by omega⟩ (localSymAct n σ⁻¹ u) ⬝ᵥ w' := by
      rw [localSymAct_dotProduct_eq, dotProduct_comm, ← insertZeroCoord_dotProduct]
    rw [hpair_eq]
    obtain ⟨τ, hτ⟩ := exists_localSymAct_padVecLinear_eq_insertZeroCoord ⟨r, by omega⟩
      (localSymAct n σ⁻¹ u)
    rw [← hτ, ← localSymAct_embedPermPad_padVecLinear, ← localSymAct_mul]
    exact (mem_localDualCone_iff.mp hw'_dual) _
      ((hC.localSymInvariant (by omega : 1 ≤ n + 1)).localSymAct_mem _ hu)
  have hspan : ∀ {S : Set (Fin n → ℝ)}, (∀ y ∈ S, 0 ≤ y ⬝ᵥ u) →
      ∀ (w : Fin n → ℝ), w ∈ PointedCone.hull ℝ S → 0 ≤ w ⬝ᵥ u := fun hS w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_dotProduct]; exact add_nonneg ih1 ih2
    | smul c _ _ ih => rw [smul_dotProduct]; exact mul_nonneg c.2 ih
  by_cases hlt : 2 * r < n
  · rw [(hF_n hlt).2] at hv; refine hspan (fun y hy ↦ ?_) v hv
    rcases mem_localSymOrbit_iff.mp hy with ⟨σ, w, hw, rfl⟩
    rcases Set.mem_iUnion₂.mp hw with ⟨a, haF, hwa⟩
    obtain ⟨w', hw', hw_eq⟩ := exists_mem_F_insertSet_dropCoord_eq hr1 h2rn (hF_sub haF)
      ⟨fun h ↦ False.elim (by omega), fun _ ↦ hwa⟩
    exact hw_eq ▸ hpair_of_w a haF σ w' hw'
  · have heq : n = 2 * r := by omega
    subst heq
    rw [← hull_localSymOrbit_eq_of_ordered_gen
      (localDualCone_localSymInvariant (hC.localSymInvariant hn1)) hF_gen] at hv
    refine hspan (fun y hy ↦ ?_) v hv
    rcases mem_localSymOrbit_iff.mp hy with ⟨σ, w, hw, rfl⟩
    obtain ⟨w', hw', hw_eq⟩ := exists_mem_F_insertSet_dropCoord_eq hr1 h2rn (hF_sub hw)
      ⟨fun _ ↦ rfl, fun h ↦ False.elim (by omega)⟩
    exact hw_eq ▸ hpair_of_w w hw σ w' hw'

private lemma comap_eq_of_fg_stabilizes_at {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r : ℕ} (hStab : StabilizesAtConeChain C r)
    (hfg : ∀ n : ℕ, 2 * r ≤ n → (C n).FG) {n : ℕ} (h2rn : 2 * r ≤ n) :
    C n = (chainConeLimit C).comap (embedFinLinear n) := by
  have hr1 : 1 ≤ r := (stabilizesAtConeChain_def C r ▸ hStab).1
  have hpad_back : ∀ {m : ℕ} (hnm : n ≤ m) (u : Fin n → ℝ),
      padVecLinear hnm u ∈ C m → u ∈ C n := by
    intro m hnm u hum
    induction m, hnm using Nat.le_induction with
    | base => simpa using hum
    | succ k hnk ih => exact ih (comap_succ_eq_of_stabilizes_at hC hStab (hfg (2 * r) le_rfl)
        (h2rn.trans hnk) (hfg k (h2rn.trans hnk)) (by simpa [padVecLinear_trans] using hum))
  refine le_antisymm ?_ ?_
  · intro u hu; rw [PointedCone.mem_comap, mem_chainConeLimit_iff hC]
    exact ⟨n, by omega, u, hu, rfl⟩
  · intro u hu; rw [PointedCone.mem_comap, mem_chainConeLimit_iff hC] at hu
    rcases hu with ⟨m, hm, w, hw, hwm⟩
    have hpad_eq : padVecLinear (le_max_left n m) u = padVecLinear (le_max_right n m) w :=
      embedFinLinear_injective (max n m) (by
        rw [embedFinLinear_padVecLinear, embedFinLinear_padVecLinear, hwm])
    exact hpad_back (le_max_left n m) u (hpad_eq ▸ hC.pad_mem (le_max_right n m) hm hw)

private lemma comap_eq_of_equiv_gen_bound {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {p : ℕ} (hp : 1 ≤ p) {G_p : Set (Fin p → ℝ)}
    (hgen : ∀ n : ℕ, (hpn : p ≤ n) →
      C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G_p)))
    {n : ℕ} (h2pn : 2 * p ≤ n) :
    C n = (chainConeLimit C).comap (embedFinLinear n) := by
  classical
  refine le_antisymm ?_ ?_
  · intro u hu; rw [PointedCone.mem_comap, mem_chainConeLimit_iff hC]
    exact ⟨n, by omega, u, hu, rfl⟩
  · intro u hu; rw [PointedCone.mem_comap, mem_chainConeLimit_iff hC] at hu
    rcases hu with ⟨m, hm, w, hw, hwm⟩
    let k := max m (max n p)
    have hmk : m ≤ k := le_max_left _ _
    have hnk : n ≤ k := (le_max_left n p).trans (le_max_right _ _)
    have hpk : p ≤ k := (le_max_right n p).trans (le_max_right _ _)
    have hpad_eq : padVecLinear hnk u = padVecLinear hmk w := embedFinLinear_injective k (by
      rw [embedFinLinear_padVecLinear, embedFinLinear_padVecLinear, hwm])
    have huk : padVecLinear hnk u ∈ C k := hpad_eq ▸ hC.pad_mem hmk hm hw
    rw [hgen k hpk, PointedCone.mem_hull_set] at huk
    rcases huk with ⟨f, hf_supp, hf_nonneg, hf_sum⟩
    have hex : ∀ y ∈ f.support, ∃ (σ : Equiv.Perm (Fin k)) (g : Fin p → ℝ),
        g ∈ G_p ∧ localSymAct k σ (padVecLinear hpk g) = y := fun y hy ↦ by
      rcases mem_localSymOrbit_iff.mp (hf_supp hy) with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨σ, g, hg, rfl⟩
    choose σf gf hgf_mem hgf_eq using hex
    let G_p' : Finset (Fin p → ℝ) := f.support.attach.image fun y ↦ gf y.1 y.2
    let C' := symConeChainFrom p (G_p' : Set (Fin p → ℝ))
    have hC' := isSymConeChain_symConeChainFrom (G_p' : Set (Fin p → ℝ))
    have hfg' : ∀ j : ℕ, 2 * p ≤ j → (C' j).FG := fun j hj ↦ by
      obtain ⟨G_j, _, hGj⟩ := hull_localSymOrbit_finset_eq (by omega : p ≤ j) G_p'
      exact ⟨G_j, hGj.trans (symConeChainFrom_ge _ (by omega : p ≤ j)).symm⟩
    have hu_C' : padVecLinear hnk u ∈ C' k := by
      dsimp only [C']; rw [symConeChainFrom_ge _ hpk, ← hf_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun y hy ↦ PointedCone.smul_mem _ (hf_nonneg y) ?_
      exact PointedCone.subset_hull (mem_localSymOrbit_iff.mpr ⟨σf y hy,
        padVecLinear hpk (gf y hy), ⟨gf y hy, Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩, hgf_eq y hy⟩)
    have hu_C'n : u ∈ C' n := by
      dsimp only [C']
      rw [comap_eq_of_fg_stabilizes_at hC' (stabilizesAt_symConeChainFrom hp _) hfg' h2pn,
        PointedCone.mem_comap, mem_chainConeLimit_iff hC']
      exact ⟨k, by omega, padVecLinear hnk u, hu_C', embedFinLinear_padVecLinear hnk u⟩
    have hle : C' n ≤ C n := by
      have hpn : p ≤ n := by omega
      dsimp only [C']; rw [symConeChainFrom_ge _ hpn, hgen n hpn]
      refine Submodule.span_mono fun y hy ↦ ?_
      rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨z, _, rfl⟩
      exact mem_localSymOrbit_iff.mpr ⟨σ, padVecLinear hpn (gf z.1 z.2),
        ⟨gf z.1 z.2, hgf_mem z.1 z.2, rfl⟩, rfl⟩
    exact hle hu_C'n

private lemma stabilizesAt_of_comap_and_support_bound {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {q : ℕ} (hq : 1 ≤ q)
    (hcomap : ∀ n : ℕ, q ≤ n → C n = (chainConeLimit C).comap (embedFinLinear n))
    (hsupp : ∀ n : ℕ, q ≤ n → ∃ G_n : Set (Fin n → ℝ),
      (∀ u ∈ G_n, localSupportSize u ≤ q) ∧ C n = PointedCone.hull ℝ G_n) :
    StabilizesAtConeChain C q := by
  rw [stabilizesAtConeChain_iff_eq_hull_base hC]
  refine ⟨hq, fun n hqn ↦ ?_⟩
  obtain ⟨G_n, hG_supp, hG_gen⟩ := hsupp n hqn
  refine le_antisymm ?_ (Submodule.span_le.mpr fun y hy ↦ ?_)
  · rw [hG_gen]
    refine Submodule.span_le.mpr fun u hu ↦ ?_
    obtain ⟨σ, w, hσw⟩ :=
      exists_localSymAct_padVecLinear_trunc_of_localSupportSize_le (hG_supp u hu) hqn
    have hw_Cq : w ∈ C q := by
      rw [hcomap q le_rfl, PointedCone.mem_comap, mem_chainConeLimit_iff hC]
      exact ⟨n, hq.trans hqn, localSymAct n σ u,
        (hC.localSymInvariant (hq.trans hqn)).localSymAct_mem σ
          (hG_gen ▸ PointedCone.subset_hull hu),
        by rw [hσw, embedFinLinear_padVecLinear]⟩
    refine PointedCone.subset_hull (mem_localSymOrbit_iff.mpr ⟨σ⁻¹, padVecLinear hqn w,
      ⟨w, hw_Cq, rfl⟩, ?_⟩)
    rw [← hσw, ← localSymAct_mul, inv_mul_cancel, localSymAct_one]
  · rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨u, hu, rfl⟩, rfl⟩
    exact (hC.localSymInvariant (hq.trans hqn)).localSymAct_mem σ (hC.pad_mem hqn hq hu)

private lemma chainConeLimit_eq_hull_symOrbit_of_equiv_gen
    {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)} (hC : IsSymConeChain C) {p : ℕ} (hp : 1 ≤ p)
    {G_p : Set (Fin p → ℝ)}
    (hgen : ∀ n : ℕ, (hpn : p ≤ n) →
      C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G_p))) :
    chainConeLimit C = PointedCone.hull ℝ (symOrbit (embedFinLinear p '' G_p)) := by
  have hsub := (stabilizesAt_of_equiv_gen_from hC hp hgen).1
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ ?_)
  · intro x hx
    rw [mem_chainConeLimit_iff hC] at hx
    rcases hx with ⟨n, hn, u, hu, rfl⟩
    let m := max n p
    have hum : padVecLinear (le_max_left n p) u ∈ C m := hC.pad_mem (le_max_left n p) hn hu
    rw [hgen m (le_max_right n p)] at hum
    have hmem : ∀ z ∈ PointedCone.hull ℝ (localSymOrbit (padVecLinear (le_max_right n p) '' G_p)),
        embedFinLinear m z ∈ PointedCone.hull ℝ (symOrbit (embedFinLinear p '' G_p)) :=
      fun z hz ↦ by
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
          refine PointedCone.subset_hull (mem_symOrbit_iff.mpr
            ⟨embedPerm m σ, embedFinLinear p g, ⟨g, hg, rfl⟩, ?_⟩)
          rw [← embedFinLinear_padVecLinear (le_max_right n p) g, symAct_embedPerm_embedFinLinear]
        | zero => simp only [map_zero]; exact zero_mem _
        | add _ _ _ _ ih1 ih2 => simp only [map_add]; exact add_mem ih1 ih2
        | smul c w _ ih =>
          rw [show embedFinLinear m (c • w) = (c : ℝ) • embedFinLinear m w by
            change embedFinLinear m ((c : ℝ) • w) = _; exact map_smul _ (c : ℝ) w]
          exact PointedCone.smul_mem _ c.2 ih
    rw [← embedFinLinear_padVecLinear (le_max_left n p) u]
    exact hmem _ hum
  · rcases mem_symOrbit_iff.mp hx with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    refine (isSymInvariant_chainConeLimit hC).symAct_mem σ ?_
    rw [SetLike.mem_coe, mem_chainConeLimit_iff hC]
    exact ⟨p, hp, g, hsub hg, rfl⟩

private lemma eq_symConeChainFrom_of_chainConeLimit_eq {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r : ℕ} (hr : 1 ≤ r) {G : Set (Fin r → ℝ)} (hG_sub : G ⊆ C r)
    (hlim : chainConeLimit C = PointedCone.hull ℝ (symOrbit (embedFinLinear r '' G)))
    {n : ℕ} (hrn : r ≤ n)
    (hcomap : symConeChainFrom r G n =
      (chainConeLimit (symConeChainFrom r G)).comap (embedFinLinear n)) :
    C n = symConeChainFrom r G n ∧ C n = (chainConeLimit C).comap (embedFinLinear n) := by
  have hlim_eq : chainConeLimit (symConeChainFrom r G) = chainConeLimit C := by
    rw [chainConeLimit_symConeChainFrom hr G, hlim]
  have hle : symConeChainFrom r G n ≤ C n := by
    rw [symConeChainFrom_ge G hrn]; refine Submodule.span_le.mpr fun y hy ↦ ?_
    rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    exact (hC.localSymInvariant (hr.trans hrn)).localSymAct_mem σ (hC.pad_mem hrn hr (hG_sub hg))
  have hCn_le : C n ≤ (chainConeLimit C).comap (embedFinLinear n) := fun u hu ↦ by
    rw [PointedCone.mem_comap, mem_chainConeLimit_iff hC]; exact ⟨n, hr.trans hrn, u, hu, rfl⟩
  have hEq : C n = symConeChainFrom r G n :=
    le_antisymm (hCn_le.trans (by rw [← hlim_eq, ← hcomap])) hle
  exact ⟨hEq, hEq.trans (hcomap.trans (by rw [hlim_eq]))⟩

private lemma comap_support_bound_of_equiv_gen {D : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hD : IsSymConeChain D) :
    (∃ p : ℕ, 1 ≤ p ∧ ∃ G_p : Finset (Fin p → ℝ), ∀ n : ℕ, (hpn : p ≤ n) →
      D n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' (G_p : Set (Fin p → ℝ))))) →
    ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, q ≤ n →
      (D n = (chainConeLimit D).comap (embedFinLinear n) ∧
        ∃ G_n : Finset (Fin n → ℝ), (∀ u ∈ G_n, localSupportSize u ≤ q) ∧
          D n = PointedCone.hull ℝ (G_n : Set (Fin n → ℝ))) := by
  rintro ⟨p, hp, G_p, hgen⟩
  refine ⟨2 * p, by omega, fun n h2pn ↦ ?_⟩
  obtain ⟨G_n, hGn_supp, hGn_eq⟩ := hull_localSymOrbit_finset_eq (by omega : p ≤ n) G_p
  exact ⟨comap_eq_of_equiv_gen_bound hD hp hgen h2pn, G_n,
    fun u hu ↦ (hGn_supp u hu).trans (by omega), (hgen n (by omega)).trans hGn_eq.symm⟩

/-- **Local-global equivalence for `Sym`-equivariant finite generation**: characterizes when
`chainConeLimit C` is `Sym`-equivariantly finitely generated in terms of stabilization and
support bounds along the chain `C`. -/
theorem local_global_fg_cone_tfae {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) :
    [IsStabilizingConeChain C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → (C n).FG,
     ∃ p : ℕ, 1 ≤ p ∧ ∃ G_p : Finset (Fin p → ℝ), ∀ n : ℕ, (hpn : p ≤ n) →
       C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' (G_p : Set (Fin p → ℝ)))),
     ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, q ≤ n →
       (C n = (chainConeLimit C).comap (embedFinLinear n) ∧
         ∃ G_n : Finset (Fin n → ℝ), (∀ u ∈ G_n, localSupportSize u ≤ q) ∧
           C n = PointedCone.hull ℝ (G_n : Set (Fin n → ℝ))),
     IsSymEquivFG (chainConeLimit C)].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hStab, N, hN1, hFG⟩
    let r := coneStabilityIndex C; let p := max r N
    obtain ⟨G_p, hG_p⟩ := hFG p (le_max_right r N)
    refine ⟨p, hN1.trans (le_max_right r N), G_p, fun n hpn ↦ ?_⟩
    rw [hull_localSymOrbit_pad_eq_of_eq_hull hpn hG_p]
    exact (stabilizesAtConeChain_def C r ▸ stabilizesAt_coneStabilityIndex hStab).2 hpn
      (le_max_left r N)
  tfae_have 2 → 3 := comap_support_bound_of_equiv_gen hC
  tfae_have 3 → 1 := by
    rintro ⟨q, hq, h3⟩; rw [isStabilizingConeChain_def]
    refine ⟨⟨q, stabilizesAt_of_comap_and_support_bound hC hq (fun n hn ↦ (h3 n hn).1)
      fun n hn ↦ let ⟨G_n, hGs, hGg⟩ := (h3 n hn).2; ⟨(G_n : Set _), hGs, hGg⟩⟩,
      q, hq, fun n hn ↦ let ⟨G_n, _, hGg⟩ := (h3 n hn).2; ⟨G_n, hGg.symm⟩⟩
  tfae_have 2 → 4 := by
    rintro ⟨p, hp, G_p, hgen⟩; rw [isSymEquivFG_def]
    exact ⟨G_p.image (embedFinLinear p), by
      rw [Finset.coe_image]; exact chainConeLimit_eq_hull_symOrbit_of_equiv_gen hC hp hgen⟩
  tfae_have 4 → 3 := by
    rw [isSymEquivFG_def]; rintro ⟨G, hG_lim⟩
    have hG_sub : ∀ x ∈ G, ∃ n : ℕ, 1 ≤ n ∧ ∃ u ∈ C n, embedFinLinear n u = x := fun x hx ↦ by
      rw [← mem_chainConeLimit_iff hC, hG_lim]; exact PointedCone.subset_hull (subset_symOrbit _ hx)
    choose nf hnf1 uf huf huf_emb using hG_sub
    let p := max 1 (G.attach.sup fun x ↦ nf x.1 x.2)
    have hp1 : 1 ≤ p := le_max_left 1 _
    have hle_p (x : G) : nf x.1 x.2 ≤ p :=
      (Finset.le_sup (f := fun x : G ↦ nf x.1 x.2) (Finset.mem_attach G x)).trans
        (le_max_right 1 _)
    let gp (x : G) : Fin p → ℝ := padVecLinear (hle_p x) (uf x.1 x.2)
    let G_p : Finset (Fin p → ℝ) := G.attach.image gp
    have hGp_sub : (G_p : Set (Fin p → ℝ)) ⊆ C p := fun y hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, _, rfl⟩
      exact hC.pad_mem (hle_p x) (hnf1 x.1 x.2) (huf x.1 x.2)
    have hlim' : chainConeLimit C =
        PointedCone.hull ℝ (symOrbit (embedFinLinear p '' (G_p : Set (Fin p → ℝ)))) := by
      rw [hG_lim]; congr 2; ext y; constructor
      · intro hy
        refine ⟨gp ⟨y, hy⟩, Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
        dsimp only [gp]; rw [embedFinLinear_padVecLinear, huf_emb y hy]
      · rintro ⟨_, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨⟨x, hx⟩, _, rfl⟩
        dsimp only [gp]; rw [embedFinLinear_padVecLinear, huf_emb x hx]; exact hx
    obtain ⟨q, _, hq⟩ := comap_support_bound_of_equiv_gen (isSymConeChain_symConeChainFrom _)
      ⟨p, hp1, G_p, fun n hpn ↦ symConeChainFrom_ge _ hpn⟩
    refine ⟨max p q, hp1.trans (le_max_left p q), fun n hnQ ↦ ?_⟩
    obtain ⟨hC'n_comap, G_n, hGn_supp, hGn_gen⟩ := hq n ((le_max_right p q).trans hnQ)
    obtain ⟨hCn_eq, hCn_comap⟩ := eq_symConeChainFrom_of_chainConeLimit_eq hC hp1 hGp_sub hlim'
      ((le_max_left p q).trans hnQ) hC'n_comap
    exact ⟨hCn_comap, G_n, fun u hu ↦ (hGn_supp u hu).trans (le_max_right p q),
      hCn_eq.trans hGn_gen⟩
  tfae_finish

/-- `chainConeLimit C` is `Sym`-equivariantly finitely generated iff `C` stabilizes and `C n` is
eventually finitely generated. -/
theorem isSymEquivFG_chainConeLimit_iff {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) :
    IsSymEquivFG (chainConeLimit C) ↔
      IsStabilizingConeChain C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → (C n).FG :=
  (local_global_fg_cone_tfae hC).out 4 1

/-- Explicit `3 * p ^ 2` bound for stabilization of intersections and coordinate-merging along a
`Sym`-invariant cone chain equivariantly generated from dimension `p ≥ 1`. -/
theorem stabilizesAt_of_equiv_fg_bound {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {p : ℕ} (hp : 1 ≤ p) {G_p : Set (Fin p → ℝ)}
    (hgen : ∀ n : ℕ, (hpn : p ≤ n) →
      C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G_p)))
    {n : ℕ} (hn : 3 * p ^ 2 ≤ n) :
    C n = (chainConeLimit C).comap (embedFinLinear n) ∧
      ∀ u ∈ C (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
        0 ≤ localSymAct (n + 1) σ u ⟨n - 1, by omega⟩ *
          localSymAct (n + 1) σ u (Fin.last n) ∧
        mergeLastTwo (by have := one_le_pow₀ (n := 2) hp; omega : 2 ≤ n + 1)
          (localSymAct (n + 1) σ u) ∈ C n := by
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have h2p : 2 * p ≤ n := by omega
  have hcomap := comap_eq_of_equiv_gen_bound hC hp hgen h2p
  refine ⟨hcomap, fun u hu ↦ ?_⟩
  have hpn1 : p ≤ n + 1 := by omega
  have hG_supp : ∀ g ∈ localSymOrbit (padVecLinear hpn1 '' G_p), localSupportSize g ≤ p :=
    fun g hg ↦ by
      rcases mem_localSymOrbit_iff.mp hg with ⟨τ, _, ⟨x, _, rfl⟩, rfl⟩
      rw [localSupportSize_localSymAct, localSupportSize_padVecLinear]; exact localSupportSize_le x
  obtain ⟨σ, hprod, hmerge⟩ := support_reduction_local hp (by omega : 3 * p ^ 2 ≤ n + 1)
    (hC.localSymInvariant (by omega : 1 ≤ n + 1)) hG_supp (hgen (n + 1) hpn1).symm u hu
  rw [show (⟨(n + 1) - 2, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ from
      Fin.ext (by dsimp; omega),
    show (⟨(n + 1) - 1, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp)] at hprod
  refine ⟨σ, hprod, ?_⟩
  rw [hcomap, PointedCone.mem_comap, mem_chainConeLimit_iff hC]
  exact ⟨n + 1, by omega, padVecLinear (Nat.sub_le (n + 1) 1)
      (mergeLastTwo (by omega : 2 ≤ n + 1) (localSymAct (n + 1) σ u)),
    hmerge, embedFinLinear_padVecLinear (Nat.sub_le (n + 1) 1) _⟩

private lemma comap_and_support_bound_of_merge_last_two
    {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)} (hC : IsSymConeChain C) {q : ℕ} (hq : 1 ≤ q)
    (h3 : ∀ (n : ℕ) (hn : q ≤ n), (C n = (chainConeLimit C).comap (embedFinLinear n) ∧
      ∀ u ∈ C (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
        0 ≤ localSymAct (n + 1) σ u ⟨n - 1, by omega⟩ *
          localSymAct (n + 1) σ u (Fin.last n) ∧
        mergeLastTwo (Nat.succ_le_succ (hq.trans hn)) (localSymAct (n + 1) σ u) ∈ C n)) :
    ∀ n : ℕ, q ≤ n → (C n = (chainConeLimit C).comap (embedFinLinear n) ∧
      ∃ G_n : Set (Fin n → ℝ), (∀ u ∈ G_n, localSupportSize u ≤ q) ∧
        C n = PointedCone.hull ℝ G_n) := by
  intro n hqn
  refine ⟨(h3 n hqn).1, {u ∈ C n | localSupportSize u ≤ q}, fun _ hu ↦ hu.2, ?_⟩
  let G_n : Set (Fin n → ℝ) := {u ∈ C n | localSupportSize u ≤ q}
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hu ↦ hu.1)
  intro u hu
  have hmain : ∀ s : ℕ, ∀ x ∈ C n, localSupportSize x = s → x ∈ PointedCone.hull ℝ G_n := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro x hx hs
      by_cases hsq : s ≤ q
      · exact PointedCone.subset_hull ⟨hx, hs.symm ▸ hsq⟩
      · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
        have hqm : q ≤ m := by omega
        have hm1 : 1 ≤ m := hq.trans hqm
        have hmn : m + 1 ≤ n := by simpa [hs] using localSupportSize_le x
        obtain ⟨τ, x₀, hτx₀⟩ :=
          exists_localSymAct_padVecLinear_trunc_of_localSupportSize_le hs.le hmn
        have hx₀_supp : localSupportSize x₀ = m + 1 := by
          rw [← localSupportSize_padVecLinear hmn x₀, ← hτx₀, localSupportSize_localSymAct, hs]
        have hx₀_nz : ∀ i : Fin (m + 1), x₀ i ≠ 0 := fun i hi ↦ by
          classical
          let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ x₀ j ≠ 0
          have hcard := Finset.card_le_card (show S ⊆ Finset.univ.erase i from fun j hj ↦
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hi), Finset.mem_univ j⟩)
          have hScard : S.card = m + 1 := (card_filter_ne_zero_eq x₀).trans hx₀_supp
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin] at hcard; omega
        have hx₀_mem : x₀ ∈ C (m + 1) := by
          rw [(h3 (m + 1) (by omega)).1, PointedCone.mem_comap, mem_chainConeLimit_iff hC]
          exact ⟨n, hq.trans hqn, localSymAct n τ x,
            (hC.localSymInvariant (hq.trans hqn)).localSymAct_mem τ hx,
            by rw [hτx₀, embedFinLinear_padVecLinear]⟩
        obtain ⟨σ, hprod, hmerge⟩ := (h3 m hqm).2 x₀ hx₀_mem
        let x' : Fin (m + 1) → ℝ := localSymAct (m + 1) σ x₀
        have hx'_nz (i : Fin (m + 1)) : x' i ≠ 0 := by
          dsimp only [x']; rw [localSymAct_apply]; exact hx₀_nz (σ.symm i)
        let a : ℝ := x' ⟨m - 1, by omega⟩; let b : ℝ := x' (Fin.last m)
        have hab_ne : a + b ≠ 0 := fun h ↦ by
          have h1 : 0 < a * a := mul_self_pos.mpr (hx'_nz ⟨m - 1, by omega⟩)
          have h2 : a * a + a * b = 0 := by rw [← mul_add, h, mul_zero]
          linarith [show 0 ≤ a * b from hprod]
        have hlam_nonneg : 0 ≤ a / (a + b) := by
          rw [← mul_div_mul_right a (a + b) hab_ne]
          exact div_nonneg (by linarith [mul_self_nonneg a, show 0 ≤ a * b from hprod,
            show a * (a + b) = a * a + a * b by ring]) (mul_self_nonneg _)
        have hmu_nonneg : 0 ≤ b / (a + b) := by
          rw [← mul_div_mul_right b (a + b) hab_ne]
          exact div_nonneg (by linarith [mul_self_nonneg b, show 0 ≤ a * b from hprod,
            show b * (a + b) = a * b + b * b by ring]) (mul_self_nonneg _)
        let lam : ℝ := a / (a + b); let mu : ℝ := b / (a + b)
        have hlam_mu : lam + mu = 1 := by dsimp only [lam, mu]; rw [← add_div, div_self hab_ne]
        let v₀ : Fin m → ℝ := mergeLastTwo (by omega : 2 ≤ m + 1) x'
        let v : Fin (m + 1) → ℝ := padVecLinear (Nat.sub_le (m + 1) 1) v₀
        let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨m - 1, by omega⟩ (Fin.last m)
        let w : Fin (m + 1) → ℝ := localSymAct (m + 1) π v
        have hv_at (k : Fin (m + 1)) : v k = if (k : ℕ) < m - 1 then x' ⟨k, by omega⟩
            else if (k : ℕ) = m - 1 then a + b else 0 := by
          dsimp only [v, v₀]; rw [padVecLinear_mergeLastTwo_apply]; simp only [show (m + 1) - 2 =
            m - 1 by omega, show x' ⟨(m + 1) - 1, by omega⟩ = b from congrArg x' (Fin.ext
              (by simp))]; rfl
        have hx'_eq : x' = lam • v + mu • w := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, localSymAct_apply]
          by_cases hi1 : (i : ℕ) < m - 1
          · have hπi : π.symm i = i := by
              dsimp only [π]; rw [Equiv.symm_swap]
              exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
                (by simp [Fin.ext_iff]; omega)
            rw [hπi, hv_at i]; simp only [hi1, ↓reduceIte]
            calc x' i = (lam + mu) * x' i := by rw [hlam_mu, one_mul]
              _ = lam * x' ⟨i, by omega⟩ + mu * x' ⟨i, by omega⟩ := by ring
          · by_cases hi2 : (i : ℕ) = m - 1
            · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext hi2,
                (by simp [π] : π.symm ⟨m - 1, by omega⟩ = Fin.last m),
                hv_at (Fin.last m), hv_at ⟨m - 1, by omega⟩]
              simp only [Fin.val_last, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega,
                Nat.lt_irrefl, ↓reduceIte, mul_zero, add_zero]; change a = lam * (a + b)
              dsimp only [lam]; rw [div_mul_cancel₀ a hab_ne]
            · rw [show i = Fin.last m from Fin.ext (by simp; omega),
                (by simp [π] : π.symm (Fin.last m) = ⟨m - 1, by omega⟩),
                hv_at ⟨m - 1, by omega⟩, hv_at (Fin.last m)]
              simp only [Fin.val_last, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega,
                Nat.lt_irrefl, ↓reduceIte, mul_zero, zero_add]; change b = mu * (a + b)
              dsimp only [mu]; rw [div_mul_cancel₀ b hab_ne]
        let ρ : Equiv.Perm (Fin n) := τ⁻¹ * embedPermPad hmn σ⁻¹
        let vn : Fin n → ℝ := localSymAct n ρ (padVecLinear hmn v)
        let wn : Fin n → ℝ := localSymAct n ρ (padVecLinear hmn w)
        have hvn_supp : localSupportSize vn < m + 1 := by
          simp only [vn, v, localSupportSize_localSymAct, localSupportSize_padVecLinear]
          exact (localSupportSize_le v₀).trans_lt (Nat.lt_succ_self m)
        have hwn_supp : localSupportSize wn < m + 1 := by
          simp only [wn, w, v, localSupportSize_localSymAct, localSupportSize_padVecLinear]
          exact (localSupportSize_le v₀).trans_lt (Nat.lt_succ_self m)
        have hv_mem : v ∈ C (m + 1) := hC.pad_mem (Nat.sub_le (m + 1) 1) hm1 hmerge
        have hw_mem : w ∈ C (m + 1) :=
          (hC.localSymInvariant (by omega : 1 ≤ m + 1)).localSymAct_mem π hv_mem
        have hx_eq : x = lam • vn + mu • wn := by
          rw [show x = localSymAct n ρ (padVecLinear hmn x') by
            dsimp only [ρ, x']
            rw [localSymAct_mul, localSymAct_embedPermPad_padVecLinear, ← localSymAct_mul,
              inv_mul_cancel, localSymAct_one, ← hτx₀, ← localSymAct_mul, inv_mul_cancel,
              localSymAct_one], hx'_eq, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        exact hx_eq ▸ (PointedCone.hull ℝ G_n).add_mem
          (PointedCone.smul_mem _ hlam_nonneg (ih _ hvn_supp vn
            ((hC.localSymInvariant (hq.trans hqn)).localSymAct_mem ρ
              (hC.pad_mem hmn (by omega) hv_mem)) rfl))
          (PointedCone.smul_mem _ hmu_nonneg (ih _ hwn_supp wn
            ((hC.localSymInvariant (hq.trans hqn)).localSymAct_mem ρ
              (hC.pad_mem hmn (by omega) hw_mem)) rfl))
  exact hmain (localSupportSize u) u hu rfl

/-- **Stabilizing cone chains characterization**: characterizes stabilization of a
`Sym`-invariant cone chain `C` via equivariant generation from a fixed dimension, support-reduction
with coordinate-merging stability, support-bounded generating sets, and global equivariant
generation from a finite dimension. -/
theorem stabilizing_cone_chain_tfae {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) :
    [IsStabilizingConeChain C,
     ∃ p : ℕ, 1 ≤ p ∧ ∃ G_p : Set (Fin p → ℝ), ∀ n : ℕ, (hpn : p ≤ n) →
       C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hpn '' G_p)),
     ∃ (q : ℕ) (hq : 1 ≤ q), ∀ (n : ℕ) (hn : q ≤ n),
       (C n = (chainConeLimit C).comap (embedFinLinear n) ∧
         ∀ u ∈ C (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
           0 ≤ localSymAct (n + 1) σ u ⟨n - 1, by omega⟩ *
             localSymAct (n + 1) σ u (Fin.last n) ∧
           mergeLastTwo (Nat.succ_le_succ (hq.trans hn)) (localSymAct (n + 1) σ u) ∈ C n),
     ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, q ≤ n →
       (C n = (chainConeLimit C).comap (embedFinLinear n) ∧
         ∃ G_n : Set (Fin n → ℝ), (∀ u ∈ G_n, localSupportSize u ≤ q) ∧
           C n = PointedCone.hull ℝ G_n),
     ∃ r : ℕ, 1 ≤ r ∧ ∃ G : Set (Fin r → ℝ),
       G ⊆ C r ∧
       chainConeLimit C = PointedCone.hull ℝ (symOrbit (embedFinLinear r '' G))].TFAE := by
  tfae_have 1 → 2 := fun hStab ↦
    ⟨coneStabilityIndex C, one_le_coneStabilityIndex hStab, (C (coneStabilityIndex C) : Set _),
      fun n hrn ↦ ((stabilizesAtConeChain_iff_eq_hull_base hC).mp
        (stabilizesAt_coneStabilityIndex hStab)).2 hrn⟩
  tfae_have 2 → 3 := fun ⟨p, hp, G_p, hgen⟩ ↦
    ⟨3 * p ^ 2, by have := one_le_pow₀ (n := 2) hp; omega,
      fun n hn ↦ stabilizesAt_of_equiv_fg_bound hC hp hgen hn⟩
  tfae_have 3 → 4 := fun ⟨q, hq, h3⟩ ↦
    ⟨q, hq, comap_and_support_bound_of_merge_last_two hC hq h3⟩
  tfae_have 4 → 1 := fun ⟨q, hq, h4⟩ ↦ isStabilizingConeChain_def C ▸
    ⟨q, stabilizesAt_of_comap_and_support_bound hC hq (fun n hn ↦ (h4 n hn).1)
      (fun n hn ↦ (h4 n hn).2)⟩
  tfae_have 2 → 5 := fun ⟨p, hp, G_p, hgen⟩ ↦
    ⟨p, hp, G_p, (stabilizesAt_of_equiv_gen_from hC hp hgen).1,
      chainConeLimit_eq_hull_symOrbit_of_equiv_gen hC hp hgen⟩
  tfae_have 5 → 4 := by
    rintro ⟨r, hr, G, hG_sub, hlim⟩
    have hr2 : r ≤ 3 * r ^ 2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega
    refine ⟨3 * r ^ 2, hr.trans hr2, fun n hn ↦ ?_⟩
    have hrn : r ≤ n := hr2.trans hn
    obtain ⟨hCn_eq, hCn_comap⟩ := eq_symConeChainFrom_of_chainConeLimit_eq hC hr hG_sub hlim hrn
      (stabilizesAt_of_equiv_fg_bound (isSymConeChain_symConeChainFrom G) hr
        (fun k hrk ↦ symConeChainFrom_ge G hrk) hn).1
    refine ⟨hCn_comap, localSymOrbit (padVecLinear hrn '' G), fun u hu ↦ ?_,
      hCn_eq.trans (symConeChainFrom_ge G hrn)⟩
    rcases mem_localSymOrbit_iff.mp hu with ⟨_, _, ⟨g, _, rfl⟩, rfl⟩
    rw [localSupportSize_localSymAct, localSupportSize_padVecLinear]
    exact (localSupportSize_le g).trans hr2
  tfae_finish

end LocalGlobalTheorems

end Papers.arxiv_2505_11786
