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

public import Papers.arxiv_2505_11786.OrderedDualDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivariant Minkowski–Weyl Theorems

This module formalizes Section 3 of Dinh Van Le's paper (`arXiv:2505.11786v1`): global restricted
equivariant Minkowski–Weyl (`l:dual-orbit`, `p:global-W-M`), local equivariant Minkowski–Weyl for
stabilizing symmetric cone chains (`t:Minkowski-Weyl`, `r:M-W`, `e:dual-cone`), ordered-box and
splicing hulls (`l:simplex`, `l:convex-hull`, `l:Fim`, `l:padding`, `l:dual-cone`), and global
dual concatenation (`c:global-dual-cone`).

## Main declarations

- `dual_orbit_sign`, `global_minkowski_weyl`: global orbit sign lemma and restricted duals.
- `orderedBox_eq_convexHull_binaryOrderedSet`, `orderedInsertSet_eq_convexHull`,
  `F_insertSet_subset_hull`, `F_insertSet_not_subset_hull_without_ordered`,
  `padding_dotProduct_nonneg`: ordered-box hull, splicing inclusions, and rearrangement padding.
- `dropCoord_mem_localDualCone`, `drop_middle_mem_localDualCone`, `localSymOrbit_orderedCone_eq`,
  `ordered_orbit_gen_not_ordered_gen`, `ordered_localDualCone_fg`,
  `local_minkowski_weyl_of_stabilizes_at`, `equivariant_minkowski_weyl`: local equivariant
  Minkowski–Weyl theorem and ordered-orbit remarks.
- `globalDualCone_concat_mem`, `example_dualCone_gen`, `example_dualCone_gen_reduced`,
  `example_globalDualCone_elements`: global dual concatenation and Section 3 examples.

## Formalization Notes

In `l:Fim` (lines 593–600), `A ⊆ OO(ℝ^n)` is omitted in the source text; it is required because
`I_{m-n}(a, b)` is empty when `a > b` (`F_insertSet_not_subset_hull_without_ordered`).
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators

/-! ### Global equivariant Minkowski–Weyl theorem -/

section GlobalEquivariantMW

private def blockSwapFun (M : ℕ) (x : Fin (2 * M)) : Fin (2 * M) :=
  if hx : (x : ℕ) < M then ⟨M + x, by omega⟩ else ⟨(x : ℕ) - M, by omega⟩
private lemma blockSwapFun_invol (M : ℕ) (x : Fin (2 * M)) :
    blockSwapFun M (blockSwapFun M x) = x := by
  ext; dsimp only [blockSwapFun]; by_cases h1 : (x : ℕ) < M
  · simp [h1, show ¬ M + (x : ℕ) < M by omega]
  · have := x.isLt; simp [h1, show (x : ℕ) - M < M by omega]; omega
private def blockSwapPerm (M : ℕ) : Equiv.Perm (Fin (2 * M)) :=
  ⟨blockSwapFun M, blockSwapFun M, blockSwapFun_invol M, blockSwapFun_invol M⟩
private lemma blockSwapPerm_symm_val {M : ℕ} (x : Fin (2 * M)) :
    ((blockSwapPerm M).symm x : ℕ) = if (x : ℕ) < M then M + x else (x : ℕ) - M := by
  change (blockSwapFun M x).val = _; dsimp only [blockSwapFun]; split_ifs <;> rfl
private lemma globalPairing_finsuppToPiLinear_comm (u v : ℕ →₀ ℝ) :
    globalPairing u (finsuppToPiLinear v) = globalPairing v (finsuppToPiLinear u) := by
  classical
  rw [globalPairing_apply, globalPairing_apply,
    Finset.sum_subset (s₂ := u.support ∪ v.support) Finset.subset_union_left
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
    Finset.sum_subset (s₂ := u.support ∪ v.support) Finset.subset_union_right
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [finsuppToPiLinear_apply, mul_comm]

private lemma exists_perm_globalPairing_eq_mul (u v : ℕ →₀ ℝ) (i k : ℕ) :
    ∃ τ : Equiv.Perm.finitary ℕ,
      globalPairing u (finsuppToPiLinear (symAct τ v)) = u i * v k := by
  classical
  let M : ℕ := (u.support ∪ v.support ∪ {i, k}).sup Nat.succ + 1
  have hlt_M : ∀ x ∈ u.support ∪ v.support ∪ {i, k}, x < M := fun x hx ↦
    Nat.lt_of_lt_of_le (Finset.le_sup (f := Nat.succ) hx) (Nat.le_succ _)
  have hiM : i < M := hlt_M i (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hkM : k < M :=
    hlt_M k (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  let τ₀ : Equiv.Perm (Fin (2 * M)) :=
    Equiv.swap ⟨M + k, by omega⟩ ⟨i, by omega⟩ * blockSwapPerm M
  let τ : Equiv.Perm.finitary ℕ := embedPerm (2 * M) τ₀
  refine ⟨τ, ?_⟩
  have hsymm_lt (y : ℕ) (hy : y < 2 * M) :
      ((τ : Equiv.Perm ℕ).symm y) = (τ₀.symm ⟨y, hy⟩ : ℕ) := by
    change ((τ⁻¹ : Equiv.Perm.finitary ℕ) : Equiv.Perm ℕ) y = _
    rw [((embedPerm (2 * M)).map_inv τ₀).symm, embedPerm_apply_lt _ hy]; rfl
  have hval (y : ℕ) (hy : y ∈ u.support) : (symAct τ v) y = if y = i then v k else 0 := by
    have hyM : y < M := hlt_M y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    rw [symAct_apply, hsymm_lt y (by omega), show τ₀.symm ⟨y, by omega⟩ =
        (blockSwapPerm M).symm (Equiv.swap ⟨M + k, by omega⟩ ⟨i, by omega⟩ ⟨y, by omega⟩) by
      dsimp [τ₀]; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]]
    by_cases hyi : y = i
    · subst hyi; rw [Equiv.swap_apply_right, blockSwapPerm_symm_val]
      simp [show ¬ M + k < M by omega]
    · rw [Equiv.swap_apply_of_ne_of_ne
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff, hyi]), blockSwapPerm_symm_val]
      simp only [hyM, ↓reduceIte, hyi]
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ by
        have := hlt_M (M + y) (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)); omega
  have hsum : (∑ y ∈ u.support, u y * finsuppToPiLinear (symAct τ v) y) =
      ∑ y ∈ u.support, if y = i then u i * v k else 0 := Finset.sum_congr rfl fun y hy ↦ by
    rw [finsuppToPiLinear_apply, hval y hy]; split_ifs with hyi <;> simp [hyi]
  rw [globalPairing_apply, hsum]
  by_cases hi : i ∈ u.support <;> simp [hi, Finsupp.notMem_support_iff.mp]

/-- If all `Sym`-orbit pairings of two nonzero vectors `u, v : ℕ →₀ ℝ` are nonnegative, then
either both are coordinatewise nonnegative or both are coordinatewise nonpositive. -/
lemma dual_orbit_sign {u v : ℕ →₀ ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpair : ∀ σ τ : Equiv.Perm.finitary ℕ,
      0 ≤ globalPairing (symAct σ u) (finsuppToPiLinear (symAct τ v))) :
    ((∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i)) ∨ ((∀ i, u i ≤ 0) ∧ (∀ i, v i ≤ 0)) := by
  have half (x y : ℕ →₀ ℝ) (hy : y ≠ 0)
      (hxy : ∀ τ : Equiv.Perm.finitary ℕ, 0 ≤ globalPairing x (finsuppToPiLinear (symAct τ y))) :
      (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0) := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hy (Finsupp.ext hzero)
    obtain ⟨τ₁, hτ₁⟩ := exists_perm_globalPairing_eq_mul x y i k
    obtain ⟨τ₂, hτ₂⟩ := exists_perm_globalPairing_eq_mul x y j k
    have h1 : 0 ≤ x i * y k := hτ₁ ▸ hxy τ₁; have h2 : 0 ≤ x j * y k := hτ₂ ▸ hxy τ₂
    rcases lt_or_gt_of_ne hk with hkn | hkp
    · linarith [mul_neg_of_pos_of_neg hj hkn]
    · linarith [mul_neg_of_neg_of_pos hi hkp]
  have contra (x y : ℕ →₀ ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hx_pos : ∀ i, 0 ≤ x i)
      (hy_neg : ∀ i, y i ≤ 0)
      (hxy : ∀ τ, 0 ≤ globalPairing x (finsuppToPiLinear (symAct τ y))) : False := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
      by_contra h; push Not at h; exact hx (Finsupp.ext fun i ↦ le_antisymm (h i) (hx_pos i))
    obtain ⟨k, hk⟩ : ∃ k, y k < 0 := by
      by_contra h; push Not at h; exact hy (Finsupp.ext fun k ↦ le_antisymm (hy_neg k) (h k))
    obtain ⟨τ, hτ⟩ := exists_perm_globalPairing_eq_mul x y i k
    linarith [hτ ▸ hxy τ, mul_neg_of_pos_of_neg hi hk]
  have hu_sign := half u v hv fun τ ↦ by simpa using hpair 1 τ
  have hv_sign := half v u hu fun σ ↦ by
    rw [globalPairing_finsuppToPiLinear_comm]; simpa using hpair σ 1
  rcases hu_sign with hu_pos | hu_neg <;> rcases hv_sign with hv_pos | hv_neg
  · exact Or.inl ⟨hu_pos, hv_pos⟩
  · exact (contra u v hu hv hu_pos hv_neg fun τ ↦ by simpa using hpair 1 τ).elim
  · exact (contra v u hv hu hv_pos hu_neg fun σ ↦ by
      rw [globalPairing_finsuppToPiLinear_comm]; simpa using hpair σ 1).elim
  · exact Or.inr ⟨hu_neg, hv_neg⟩

private lemma sum_nonneg_single_mem_hull (a : ℝ) {G : Set (ℕ →₀ ℝ)}
    (hG : Finsupp.single 0 a ∈ G) (u : ℕ →₀ ℝ) {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ u.support, c i • Finsupp.single i a) ∈ PointedCone.hull ℝ (symOrbit G) :=
  Submodule.sum_mem _ fun i _ ↦ PointedCone.smul_mem _ (hc i) <| by
    let π := Equiv.swap (⟨0, Nat.zero_lt_succ i⟩ : Fin (i + 1)) ⟨i, Nat.lt_succ_self i⟩
    refine PointedCone.subset_hull (mem_symOrbit_iff.mpr ⟨embedPerm (i + 1) π, _, hG, ?_⟩)
    rw [symAct_single]; congr 1; simpa [π] using embedPerm_apply_lt π (Nat.zero_lt_succ i)

private lemma hull_symOrbit_single_zero_le {C : PointedCone ℝ (ℕ →₀ ℝ)} (a : ℝ)
    (ha : ∀ i, Finsupp.single i a ∈ C) :
    PointedCone.hull ℝ (symOrbit ({Finsupp.single 0 a} : Set (ℕ →₀ ℝ))) ≤ C :=
  Submodule.span_le.mpr fun x hx ↦ by
    rcases mem_symOrbit_iff.mp hx with ⟨σ, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb; subst hb; rw [SetLike.mem_coe, symAct_single]; exact ha _

/-- `nonnegConeGlobal` is `Sym`-equivariantly finitely generated. -/
lemma nonnegConeGlobal_isSymEquivFG : IsSymEquivFG nonnegConeGlobal := by
  rw [isSymEquivFG_def]; refine ⟨{Finsupp.single 0 (1 : ℝ)}, le_antisymm ?_ ?_⟩
  · intro u hu; rw [mem_nonnegConeGlobal_iff] at hu
    rw [show u = ∑ i ∈ u.support, u i • Finsupp.single i (1 : ℝ) by
      conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact sum_nonneg_single_mem_hull 1 (by simp) u hu
  · simpa using hull_symOrbit_single_zero_le (1 : ℝ) fun _ ↦
      mem_nonnegConeGlobal_iff.mpr fun i ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num

/-- `nonposConeGlobal` is `Sym`-equivariantly finitely generated. -/
lemma nonposConeGlobal_isSymEquivFG : IsSymEquivFG nonposConeGlobal := by
  rw [isSymEquivFG_def]; refine ⟨{Finsupp.single 0 (-1 : ℝ)}, le_antisymm ?_ ?_⟩
  · intro u hu; rw [mem_nonposConeGlobal_iff] at hu
    rw [show u = ∑ i ∈ u.support, (-u i) • Finsupp.single i (-1 : ℝ) by
      conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finsupp.smul_single, smul_eq_mul, neg_mul_neg, mul_one]]
    exact sum_nonneg_single_mem_hull (-1) (by simp) u fun i ↦ neg_nonneg.mpr (hu i)
  · simpa using hull_symOrbit_single_zero_le (-1 : ℝ) fun _ ↦
      mem_nonposConeGlobal_iff.mpr fun i ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num

/-- `(⊤ : PointedCone ℝ (ℕ →₀ ℝ))` is `Sym`-equivariantly finitely generated. -/
lemma top_global_isSymEquivFG : IsSymEquivFG (⊤ : PointedCone ℝ (ℕ →₀ ℝ)) := by
  rw [isSymEquivFG_def]
  refine ⟨{Finsupp.single 0 (1 : ℝ), Finsupp.single 0 (-1 : ℝ)}, le_antisymm ?_ le_top⟩; intro u _
  rw [show u = (∑ i ∈ u.support, max (u i) 0 • Finsupp.single i (1 : ℝ)) +
      ∑ i ∈ u.support, max (-u i) 0 • Finsupp.single i (-1 : ℝ) by
    rw [← Finset.sum_add_distrib]; conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add]
    congr 1; rcases le_total (u i) 0 with h | h <;> simp [h]]
  exact add_mem (sum_nonneg_single_mem_hull 1 (by simp) u fun _ ↦ le_max_right _ _)
    (sum_nonneg_single_mem_hull (-1) (by simp) u fun _ ↦ le_max_right _ _)

/-- `(⊥ : PointedCone ℝ (ℕ →₀ ℝ))` is `Sym`-equivariantly finitely generated. -/
lemma bot_global_isSymEquivFG : IsSymEquivFG (⊥ : PointedCone ℝ (ℕ →₀ ℝ)) := by
  rw [isSymEquivFG_def]; refine ⟨∅, le_antisymm bot_le (Submodule.span_le.mpr fun x hx ↦ ?_)⟩
  rcases mem_symOrbit_iff.mp hx with ⟨_, _, ha, _⟩; simp at ha

/-- For any `Sym`-invariant cone `C ⊆ ℕ →₀ ℝ`, `restrictedDual C` is one of `⊥`,
`nonnegConeGlobal`, `nonposConeGlobal`, or `⊤`, and is `Sym`-equivariantly finitely generated. -/
theorem global_minkowski_weyl {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC : IsSymInvariant (C : Set (ℕ →₀ ℝ))) :
    (restrictedDual C = ⊥ ∨ restrictedDual C = nonnegConeGlobal ∨
      restrictedDual C = nonposConeGlobal ∨ restrictedDual C = ⊤) ∧
      IsSymEquivFG (restrictedDual C) := by
  have hpair {u v : ℕ →₀ ℝ} (hu : u ∈ C) (hv : v ∈ restrictedDual C) :
      ∀ σ τ : Equiv.Perm.finitary ℕ,
        0 ≤ globalPairing (symAct σ u) (finsuppToPiLinear (symAct τ v)) := fun σ τ ↦
    (mem_restrictedDual_iff.mp ((symInvariant_restrictedDual hC).symAct_mem τ hv)) _
      (hC.symAct_mem σ hu)
  have hclass : restrictedDual C = ⊥ ∨ restrictedDual C = nonnegConeGlobal ∨
      restrictedDual C = nonposConeGlobal ∨ restrictedDual C = ⊤ := by
    by_cases hbot : C = ⊥; · right; right; right; ext v; rw [mem_restrictedDual_iff]; simp [hbot]
    have hC_ne : ∃ u ∈ C, u ≠ 0 := by
      by_contra hall; push Not at hall; apply hbot; ext u
      exact ⟨fun hu ↦ hall u hu, fun hu ↦ by rw [Submodule.mem_bot] at hu; simp [hu]⟩
    by_cases hpos : (C : Set (ℕ →₀ ℝ)) ⊆ nonnegConeGlobal
    · right; left; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · by_cases hv0 : v = 0; · simp [hv0]
        rcases hC_ne with ⟨u, hu, hu0⟩
        rcases dual_orbit_sign hu0 hv0 (hpair hu hv) with ⟨_, hv_pos⟩ | ⟨hu_neg, _⟩
        · exact mem_nonnegConeGlobal_iff.mpr hv_pos
        · exact absurd (Finsupp.ext fun i ↦ le_antisymm (hu_neg i)
            (mem_nonnegConeGlobal_iff.mp (hpos hu) i)) hu0
      · rw [mem_restrictedDual_iff]; intro u hu; rw [globalPairing_apply]
        simp only [finsuppToPiLinear_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (mem_nonnegConeGlobal_iff.mp (hpos hu) i) (mem_nonnegConeGlobal_iff.mp hv i)
    · by_cases hneg : (C : Set (ℕ →₀ ℝ)) ⊆ nonposConeGlobal
      · right; right; left; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · by_cases hv0 : v = 0; · simp [hv0]
          rcases hC_ne with ⟨u, hu, hu0⟩
          rcases dual_orbit_sign hu0 hv0 (hpair hu hv) with ⟨hu_pos, _⟩ | ⟨_, hv_neg⟩
          · exact absurd (Finsupp.ext fun i ↦ le_antisymm
              (mem_nonposConeGlobal_iff.mp (hneg hu) i) (hu_pos i)) hu0
          · exact mem_nonposConeGlobal_iff.mpr hv_neg
        · rw [mem_restrictedDual_iff]; intro u hu; rw [globalPairing_apply]
          simp only [finsuppToPiLinear_apply]; exact Finset.sum_nonneg fun i _ ↦
            mul_nonneg_of_nonpos_of_nonpos
              (mem_nonposConeGlobal_iff.mp (hneg hu) i) (mem_nonposConeGlobal_iff.mp hv i)
      · left; rw [Set.not_subset] at hpos hneg
        rcases hpos with ⟨u₁, hu₁C, hu₁_not⟩; rcases hneg with ⟨u₂, hu₂C, hu₂_not⟩
        rw [SetLike.mem_coe, mem_nonnegConeGlobal_iff] at hu₁_not
        rw [SetLike.mem_coe, mem_nonposConeGlobal_iff] at hu₂_not; push Not at hu₁_not hu₂_not
        rcases hu₁_not with ⟨i₁, hi₁⟩; rcases hu₂_not with ⟨i₂, hi₂⟩
        let M := (u₁.support ∪ u₂.support).sup Nat.succ + 1
        have hltM : ∀ j ∈ u₁.support ∪ u₂.support, j < M := fun j hj ↦
          Nat.lt_of_lt_of_le (Finset.le_sup (f := Nat.succ) hj) (Nat.le_succ _)
        let σ : Equiv.Perm.finitary ℕ := embedPerm (2 * M) (blockSwapPerm M)
        have hσ : ∀ j ∈ u₁.support, M ≤ (σ : Equiv.Perm ℕ) j := fun j hj ↦ by
          have hjM := hltM j (Finset.mem_union_left _ hj)
          rw [embedPerm_apply_lt (blockSwapPerm M) (show j < 2 * M by omega)]
          dsimp [blockSwapPerm, blockSwapFun]; simp [hjM]
        let u : ℕ →₀ ℝ := symAct σ u₁ + u₂
        have huC : u ∈ C := C.add_mem (hC.symAct_mem σ hu₁C) hu₂C
        have hi₁_neg : u ((σ : Equiv.Perm ℕ) i₁) < 0 := by
          have hge := hσ i₁ (Finsupp.mem_support_iff.mpr hi₁.ne)
          have hu₂_zero : u₂ ((σ : Equiv.Perm ℕ) i₁) = 0 := Finsupp.notMem_support_iff.mp fun h ↦
            by have := hltM _ (Finset.mem_union_right _ h); omega
          simp [u, symAct_apply, hu₂_zero, hi₁]
        have hi₂_pos : 0 < u i₂ := by
          have hu₁_zero : symAct σ u₁ i₂ = 0 := by
            by_contra hnz
            have hge := hσ _ (Finsupp.mem_support_iff.mpr (by simpa [symAct_apply] using hnz))
            rw [Equiv.apply_symm_apply] at hge
            have hi₂M := hltM i₂ (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi₂.ne'))
            omega
          simp [u, hu₁_zero, hi₂]
        have hu0 : u ≠ 0 := fun hzero ↦ by rw [hzero, Finsupp.zero_apply] at hi₂_pos; linarith
        ext v; rw [Submodule.mem_bot]; refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩; by_contra hv0
        rcases dual_orbit_sign hu0 hv0 (hpair huC hv) with ⟨hu_pos, _⟩ | ⟨hu_neg, _⟩
        · linarith [hu_pos ((σ : Equiv.Perm ℕ) i₁)]
        · linarith [hu_neg i₂]
  refine ⟨hclass, ?_⟩; rcases hclass with h | h | h | h <;> rw [h]
  · exact bot_global_isSymEquivFG
  · exact nonnegConeGlobal_isSymEquivFG
  · exact nonposConeGlobal_isSymEquivFG
  · exact top_global_isSymEquivFG

end GlobalEquivariantMW

/-! ### Ordered boxes, splicing convex hulls, and rearrangement padding -/

section OrderedSplicingLemmas

private lemma card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).card = k :=
  (Finset.card_bij (t := (Finset.univ : Finset (Fin k)))
    (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m _ ↦ ⟨⟨m.1, by have := m.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)).trans (by simp)
private lemma downward_closed_fin_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ {i j : Fin n}, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  have hi_lt : (i : ℕ) < n := i.isLt; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) ⊆
        Finset.univ.filter P := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hP (by simp only [Fin.le_def]; have := (Finset.mem_filter.mp hj).2; omega) hi⟩
    have := Finset.card_le_card hsub
    rw [card_filter_lt_fin n (i.1 + 1) (by omega)] at this; omega
  · by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hle; exact hnot (hP (not_lt.mp hle) (Finset.mem_filter.mp hj).2)⟩
    have := Finset.card_le_card hsub; rw [card_filter_lt_fin n i.1 hi_lt.le] at this; omega

/-- For `a ≤ b`, membership in `binaryOrderedSet n a b` is equivalent to `stepVec n t a b`. -/
lemma mem_binaryOrderedSet_iff_exists_stepVec {n : ℕ} {a b : ℝ} (hab : a ≤ b) {w : Fin n → ℝ} :
    w ∈ binaryOrderedSet n a b ↔ ∃ t : ℕ, t ≤ n ∧ w = stepVec n t a b := by
  classical
  refine ⟨fun hw ↦ ?_, fun ⟨t, _, hw⟩ ↦ hw ▸ stepVec_mem_binaryOrderedSet hab⟩
  rw [mem_binaryOrderedSet_iff_of_le hab] at hw; rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, Nat.zero_le n, funext fun i ↦ ?_⟩
    rw [stepVec_apply]; rcases hw.2 i with h | h <;> simp [h]
  · let S := Finset.univ.filter fun i : Fin n ↦ w i = a
    refine ⟨S.card, (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n), ?_⟩
    have hdown : ∀ {i j : Fin n}, i ≤ j → w j = a → w i = a := fun {i j} hij hj ↦ by
      have hle : w i ≤ w j := hw.1 hij
      rcases hw.2 i with h | h; · exact h
      · rw [h, hj] at hle; linarith
    ext i; rw [stepVec_apply]; have hiff := downward_closed_fin_iff hdown i
    split_ifs with h1; · exact hiff.mpr h1
    rcases hw.2 i with h | h; · dsimp only [S] at h1; exact absurd (hiff.mp h) h1
    exact h
private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction hab with | refl => simp | step hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

/-- Every ordered box `orderedBox n a b` (`a ≤ b`) completes `binaryOrderedSet n a b`. -/
theorem orderedBox_eq_convexHull_binaryOrderedSet (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    orderedBox n a b = convexHull ℝ (binaryOrderedSet n a b) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx; rw [mem_orderedBox_iff] at hx; rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show x = stepVec n 0 a a from funext fun i ↦ by
        have := hx.2 i; rw [stepVec_apply]; simp; linarith]
      exact subset_convexHull ℝ _ (stepVec_mem_binaryOrderedSet le_rfl)
    · let S : ℕ → ℝ := fun k ↦
        if hk0 : k = 0 then 1 else if hk : k ≤ n then (b - x ⟨k - 1, by omega⟩) / (b - a) else 0
      let w : Fin (n + 1) → ℝ := fun t ↦ S t.1 - S (t.1 + 1)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hw_nonneg : ∀ t : Fin (n + 1), 0 ≤ w t := fun t ↦ by
        dsimp only [w]; rw [sub_nonneg]; by_cases ht0 : t.1 = 0
        · simp only [S, ht0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          split_ifs with hn0
          · rw [div_le_one hba]; linarith [(hx.2 ⟨0, hn0⟩).1]
          · exact zero_le_one
        · have htn : t.1 ≤ n := Nat.le_of_lt_succ t.isLt
          simp only [S, ht0, ↓reduceDIte, htn, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          split_ifs with htn1
          · refine div_le_div_of_nonneg_right ?_ hba.le
            have hmono := hx.1 (show (⟨t.1 - 1, by omega⟩ : Fin n) ≤ ⟨t.1, by omega⟩
              from Nat.sub_le t.1 1)
            rw [show (⟨t.1 + 1 - 1, by omega⟩ : Fin n) = ⟨t.1, by omega⟩ from Fin.ext (by simp)]
            linarith
          · exact div_nonneg (by linarith [(hx.2 ⟨t.1 - 1, by omega⟩).2]) hba.le
      have hw_sum : ∑ t : Fin (n + 1), w t = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ S t - S (t + 1)), Finset.range_eq_Ico,
          sum_Ico_sub S (Nat.zero_le _)]; simp [S]
      refine mem_convexHull_of_exists_fintype w (fun t ↦ stepVec n t.1 a b) hw_nonneg hw_sum
        (fun t ↦ stepVec_mem_binaryOrderedSet hab) ?_
      ext i; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, stepVec_apply]
      have hsplit : (∑ t : Fin (n + 1), w t * if (i : ℕ) < t.1 then a else b) =
          (∑ t ∈ Finset.Ico 0 (i.1 + 1), (S t - S (t + 1)) * b) +
          ∑ t ∈ Finset.Ico (i.1 + 1) (n + 1), (S t - S (t + 1)) * a := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ (S t - S (t + 1)) * if (i : ℕ) < t then a else b),
          Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _)
            (show (i : ℕ) + 1 ≤ n + 1 by omega)]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun t ht ↦ by simp [show ¬ (i : ℕ) < t by
            rw [Finset.mem_Ico] at ht; omega])
          (Finset.sum_congr rfl fun t ht ↦ by simp [show (i : ℕ) < t by
            rw [Finset.mem_Ico] at ht; omega])
      have hSi : S (i.1 + 1) = (b - x i) / (b - a) := by simp [S, show i.1 + 1 ≤ n from i.isLt]
      rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, sum_Ico_sub S (Nat.zero_le _),
        sum_Ico_sub S (show (i : ℕ) + 1 ≤ n + 1 by omega),
        show S 0 = 1 by simp [S], show S (n + 1) = 0 by simp [S], hSi]
      have hne : b - a ≠ 0 := hba.ne'; field_simp [hne]; ring
  · refine convexHull_min (fun x hx ↦ (mem_binaryOrderedSet_iff.mp hx).1) ?_
    intro x hx y hy c d hc hd hcd; rw [mem_orderedBox_iff] at hx hy ⊢
    refine ⟨fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) hc)
      (mul_le_mul_of_nonneg_left (hy.1 hij) hd), fun i ↦ ⟨?_, ?_⟩⟩
    · simpa [← add_mul, hcd] using add_le_add
        (mul_le_mul_of_nonneg_left (hx.2 i).1 hc) (mul_le_mul_of_nonneg_left (hy.2 i).1 hd)
    · simpa [← add_mul, hcd] using add_le_add
        (mul_le_mul_of_nonneg_left (hx.2 i).2 hc) (mul_le_mul_of_nonneg_left (hy.2 i).2 hd)
private lemma spliceVec_linear_comb {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) (c : ℝ)
    (u₁ u₂ : Fin n → ℝ) (w₁ w₂ : Fin (m - n) → ℝ) :
    spliceVec hkn hnm (c • u₁ + u₂) (c • w₁ + w₂) =
      c • spliceVec hkn hnm u₁ w₁ + spliceVec hkn hnm u₂ w₂ := by
  ext j; by_cases hj1 : (j : ℕ) < k; · simp [spliceVec_apply_lt hkn hnm _ _ hj1]
  by_cases hj2 : (j : ℕ) < k + (m - n)
  · simp [spliceVec_apply_mid hkn hnm _ _ (not_lt.mp hj1) hj2]
  · simp [spliceVec_apply_gt hkn hnm _ _ (not_lt.mp hj2)]
private lemma spliceVec_zero_zero {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) :
    spliceVec hkn hnm 0 0 = 0 := by
  ext j; by_cases hj1 : (j : ℕ) < k; · simp [spliceVec_apply_lt hkn hnm _ _ hj1]
  by_cases hj2 : (j : ℕ) < k + (m - n)
  · simp [spliceVec_apply_mid hkn hnm _ _ (not_lt.mp hj1) hj2]
  · simp [spliceVec_apply_gt hkn hnm _ _ (not_lt.mp hj2)]
/-- For `u ∈ orderedSet n`, `orderedInsertSet` equals `convexHull ℝ` of `F_insertSet`. -/
theorem orderedInsertSet_eq_convexHull {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {u : Fin n → ℝ} (hu : u ∈ orderedSet n) :
    orderedInsertSet hk1 hkn hnm u = convexHull ℝ (F_insertSet hk1 hkn hnm u) := by
  let L : (Fin (m - n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w ↦ spliceVec hkn.le hnm 0 w
      map_add' := fun w₁ w₂ ↦ by
        simpa [spliceVec_zero_zero] using spliceVec_linear_comb hkn.le hnm 1 0 0 w₁ w₂
      map_smul' := fun c w ↦ by
        simpa [spliceVec_zero_zero] using spliceVec_linear_comb hkn.le hnm c 0 0 w 0 }
  let f : (Fin (m - n) → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
    L.toAffineMap + AffineMap.const ℝ (Fin (m - n) → ℝ) (spliceVec hkn.le hnm u 0)
  have hf (w : Fin (m - n) → ℝ) : f w = spliceVec hkn.le hnm u w := by
    change spliceVec hkn.le hnm 0 w + spliceVec hkn.le hnm u 0 = spliceVec hkn.le hnm u w
    simpa [add_comm] using (spliceVec_linear_comb hkn.le hnm 1 u 0 0 w).symm
  rw [show orderedInsertSet hk1 hkn hnm u =
        f '' orderedBox (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩) by
      ext d; simp [mem_orderedInsertSet_iff, hf],
    orderedBox_eq_convexHull_binaryOrderedSet (m - n)
      ((mem_orderedSet_iff.mp hu) (by simp [Fin.le_def])),
    AffineMap.image_convexHull, show f '' binaryOrderedSet (m - n) _ _ = F_insertSet hk1 hkn hnm u
      by ext d; simp [mem_F_insertSet_iff, hf]]

/-- If `A ⊆ orderedSet n` and `u ∈ PointedCone.hull ℝ A`, then `F_insertSet hk1 hkn hnm u` is
contained in the conic hull of `⋃ a ∈ A, F_insertSet hk1 hkn hnm a`. -/
theorem F_insertSet_subset_hull {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {A : Set (Fin n → ℝ)} (hA : A ⊆ orderedSet n) {u : Fin n → ℝ}
    (hu : u ∈ PointedCone.hull ℝ A) :
    F_insertSet hk1 hkn hnm u ⊆ PointedCone.hull ℝ (⋃ a ∈ A, F_insertSet hk1 hkn hnm a) := by
  intro d hd; rcases (mem_F_insertSet_iff _ _ _).mp hd with ⟨w, hw, rfl⟩
  have hu_cone : u ∈ orderedCone n :=
    (Submodule.span_le.mpr fun a ha ↦ mem_orderedCone_iff.mpr (mem_orderedSet_iff.mp (hA ha))) hu
  obtain ⟨t, _, rfl⟩ := (mem_binaryOrderedSet_iff_exists_stepVec
    ((mem_orderedCone_iff.mp hu_cone) (by simp [Fin.le_def]))).mp hw
  rcases PointedCone.mem_hull_set.mp hu with ⟨c, hc_supp, hc_nonneg, hc_sum⟩
  rw [show spliceVec hkn.le hnm u (stepVec (m - n) t (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩)) =
      ∑ a ∈ c.support, c a •
        spliceVec hkn.le hnm a (stepVec (m - n) t (a ⟨k - 1, by omega⟩) (a ⟨k, hkn⟩)) by
    have hu_eval (idx : Fin n) : u idx = ∑ a ∈ c.support, c a * a idx := by
      rw [← hc_sum, Finsupp.sum, Finset.sum_apply]; simp [smul_eq_mul]
    ext j; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj1 : (j : ℕ) < k; · simp only [spliceVec_apply_lt hkn.le hnm _ _ hj1, hu_eval]
    by_cases hj2 : (j : ℕ) < k + (m - n)
    · simp only [spliceVec_apply_mid hkn.le hnm _ _ (not_lt.mp hj1) hj2, stepVec_apply]
      split_ifs <;> simp only [hu_eval]
    · simp only [spliceVec_apply_gt hkn.le hnm _ _ (not_lt.mp hj2), hu_eval]]
  refine Submodule.sum_mem _ fun a ha ↦ PointedCone.smul_mem _ (hc_nonneg a) <|
    PointedCone.subset_hull (Set.mem_iUnion₂.mpr ⟨a, hc_supp ha,
      (mem_F_insertSet_iff hk1 hkn hnm).mpr ⟨stepVec (m - n) t _ _, stepVec_mem_binaryOrderedSet
        ((mem_orderedSet_iff.mp (hA (hc_supp ha))) (by simp [Fin.le_def])), rfl⟩⟩)

/-- Counterexample showing `F_insertSet_subset_hull` fails if `A ⊆ orderedSet n` is omitted. -/
theorem F_insertSet_not_subset_hull_without_ordered :
    (![1, 1] : Fin 2 → ℝ) ∈ PointedCone.hull ℝ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∈
        F_insertSet (k := 1) (n := 2) (m := 3) le_rfl (by omega) (by omega) ![1, 1] ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∉ PointedCone.hull ℝ
        (⋃ a ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)),
          F_insertSet (k := 1) (n := 2) (m := 3) le_rfl (by omega) (by omega) a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] by ext i; fin_cases i <;> norm_num]
    exact add_mem (PointedCone.subset_hull (Set.mem_insert _ _))
      (PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [mem_F_insertSet_iff]; refine ⟨stepVec 1 0 1 1, stepVec_mem_binaryOrderedSet le_rfl, ?_⟩
    ext i; fin_cases i
    · rw [spliceVec_apply_lt _ _ _ _ (by simp)]; simp
    · rw [spliceVec_apply_mid _ _ _ _ (by simp) (by simp)]; simp [stepVec_apply]
    · rw [spliceVec_apply_gt _ _ _ _ (by simp)]; simp
  · intro hmem
    have hzero_hull : PointedCone.hull ℝ
        (⋃ a ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)),
          F_insertSet (k := 1) (n := 2) (m := 3) le_rfl (by omega) (by omega) a) ≤
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).ker.restrictScalars ℝ := by
      rw [Submodule.span_le]; intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hx⟩
      rcases (mem_F_insertSet_iff _ _ _).mp hx with ⟨w, hw, rfl⟩
      rw [mem_binaryOrderedSet_iff, mem_orderedBox_iff] at hw; rcases ha with rfl | rfl
      · exfalso; have h0 := hw.1.2 ⟨0, by omega⟩; simp at h0; linarith
      · change spliceVec (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) ![0, 1] w 0 = 0
        rw [spliceVec_apply_lt _ _ _ _ (by simp)]; simp
    have h0 : (![1, 1, 1] : Fin 3 → ℝ) 0 = 0 := hzero_hull hmem; simp at h0

/-- Concatenation of `u : Fin n → ℝ` and `w : Fin (m - n) → ℝ` into `Fin m → ℝ` for `n ≤ m`. -/
def appendVec {n m : ℕ} (_ : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) : Fin m → ℝ :=
  fun j : Fin m ↦ if hj : (j : ℕ) < n then u ⟨j, hj⟩ else w ⟨(j : ℕ) - n, by omega⟩
@[simp] lemma appendVec_apply_lt {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ)
    {j : Fin m} (hj : (j : ℕ) < n) : appendVec hnm u w j = u ⟨j, hj⟩ := by simp [appendVec, hj]
@[simp] lemma appendVec_apply_ge {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ)
    {j : Fin m} (hj : n ≤ (j : ℕ)) : appendVec hnm u w j = w ⟨(j : ℕ) - n, by omega⟩ := by
  simp [appendVec, not_lt_of_ge hj]
@[simp] lemma appendVec_zero {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℝ) :
    appendVec hnm u 0 = padVecLinear hnm u := by
  ext j; by_cases hj : (j : ℕ) < n
  · rw [appendVec_apply_lt hnm u 0 hj, padVecLinear_apply_lt hnm u hj]
  · simp [appendVec_apply_ge hnm u 0 (not_lt.mp hj), padVecLinear_apply_ge hnm u (not_lt.mp hj)]

/-- Block-insertion permutation on `Fin m` moving the trailing `m - n` coordinates after
position `k`, for `k ≤ n ≤ m`. -/
def splicePerm {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) : Equiv.Perm (Fin m) where
  toFun j := if hj1 : (j : ℕ) < k then ⟨j, by omega⟩
    else if hj2 : (j : ℕ) < n then ⟨j + (m - n), by omega⟩ else ⟨k + ((j : ℕ) - n), by omega⟩
  invFun j := if hj1 : (j : ℕ) < k then ⟨j, by omega⟩
    else if hj2 : (j : ℕ) < k + (m - n) then ⟨n + ((j : ℕ) - k), by omega⟩
    else ⟨(j : ℕ) - (m - n), by omega⟩
  left_inv j := by
    ext; dsimp; by_cases h1 : (j : ℕ) < k; · simp [h1]
    by_cases h2 : (j : ℕ) < n
    · simp [h1, h2, show ¬ (j : ℕ) + (m - n) < k by omega,
        show ¬ (j : ℕ) + (m - n) < k + (m - n) by omega]
    · have := j.isLt; simp [h1, h2, show ¬ k + ((j : ℕ) - n) < k by omega,
        show k + ((j : ℕ) - n) < k + (m - n) by omega]; omega
  right_inv j := by
    ext; dsimp; by_cases h1 : (j : ℕ) < k; · simp [h1]
    by_cases h2 : (j : ℕ) < k + (m - n)
    · simp [h1, h2, show ¬ n + ((j : ℕ) - k) < k by omega,
        show ¬ n + ((j : ℕ) - k) < n by omega]; omega
    · have := j.isLt; simp [h1, h2, show ¬ (j : ℕ) - (m - n) < k by omega,
        show (j : ℕ) - (m - n) < n by omega]; omega
lemma localSymAct_splicePerm_appendVec {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) :
    localSymAct m (splicePerm hkn hnm) (appendVec hnm u w) = spliceVec hkn hnm u w := by
  ext j; rw [localSymAct_apply]; have := j.isLt
  have hsym (x : Fin m) : ((splicePerm hkn hnm).symm x : ℕ) =
      if (x : ℕ) < k then (x : ℕ)
      else if (x : ℕ) < k + (m - n) then n + ((x : ℕ) - k) else (x : ℕ) - (m - n) := by
    change (if hj1 : (x : ℕ) < k then (⟨x, by omega⟩ : Fin m)
      else if hj2 : (x : ℕ) < k + (m - n) then ⟨n + ((x : ℕ) - k), by omega⟩
      else ⟨(x : ℕ) - (m - n), by omega⟩ : Fin m).val = _; split_ifs <;> rfl
  by_cases hj1 : (j : ℕ) < k
  · have hs : ((splicePerm hkn hnm).symm j : ℕ) = j := by rw [hsym]; simp [hj1]
    rw [appendVec_apply_lt hnm u w (by omega), spliceVec_apply_lt hkn hnm u w hj1]
    exact congrArg u (Fin.ext hs)
  · by_cases hj2 : (j : ℕ) < k + (m - n)
    · have hs : ((splicePerm hkn hnm).symm j : ℕ) = n + ((j : ℕ) - k) := by
        rw [hsym]; simp [hj1, hj2]
      rw [appendVec_apply_ge hnm u w (by omega),
        spliceVec_apply_mid hkn hnm u w (not_lt.mp hj1) hj2]; congr 1; ext; dsimp; omega
    · have hs : ((splicePerm hkn hnm).symm j : ℕ) = (j : ℕ) - (m - n) := by
        rw [hsym]; simp [hj1, hj2]
      rw [appendVec_apply_lt hnm u w (by omega), spliceVec_apply_gt hkn hnm u w (not_lt.mp hj2)]
      exact congrArg u (Fin.ext hs)
lemma localSymAct_splicePerm_padVecLinear {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    (u : Fin n → ℝ) :
    localSymAct m (splicePerm hkn hnm) (padVecLinear hnm u) = spliceVec hkn hnm u 0 := by
  rw [← appendVec_zero hnm u, localSymAct_splicePerm_appendVec]
private lemma spliceVec_zero_antitone {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    {a : Fin n → ℝ} (ha : a ∈ nonIncreasingSet n)
    (ha_pos : ∀ i : Fin n, (i : ℕ) < k → 0 ≤ a i) (ha_neg : ∀ i : Fin n, k ≤ (i : ℕ) → a i ≤ 0) :
    spliceVec hkn hnm a 0 ∈ nonIncreasingSet m := by
  rw [mem_nonIncreasingSet_iff] at ha ⊢; intro j₁ j₂ hj; have hjle : (j₁ : ℕ) ≤ j₂ := hj
  by_cases h1a : (j₁ : ℕ) < k <;> by_cases h2a : (j₂ : ℕ) < k
  · rw [spliceVec_apply_lt hkn hnm a 0 h1a, spliceVec_apply_lt hkn hnm a 0 h2a]; exact ha hjle
  · by_cases h2b : (j₂ : ℕ) < k + (m - n)
    · rw [spliceVec_apply_lt hkn hnm a 0 h1a,
        spliceVec_apply_mid hkn hnm a 0 (not_lt.mp h2a) h2b]; exact ha_pos _ h1a
    · rw [spliceVec_apply_lt hkn hnm a 0 h1a, spliceVec_apply_gt hkn hnm a 0 (not_lt.mp h2b)]
      exact ha (show (j₁ : ℕ) ≤ (j₂ : ℕ) - (m - n) by omega)
  · exfalso; omega
  · by_cases h1b : (j₁ : ℕ) < k + (m - n) <;> by_cases h2b : (j₂ : ℕ) < k + (m - n)
    · rw [spliceVec_apply_mid hkn hnm a 0 (not_lt.mp h1a) h1b,
        spliceVec_apply_mid hkn hnm a 0 (not_lt.mp h2a) h2b]; exact le_rfl
    · rw [spliceVec_apply_mid hkn hnm a 0 (not_lt.mp h1a) h1b,
        spliceVec_apply_gt hkn hnm a 0 (not_lt.mp h2b)]; exact ha_neg _ (by dsimp; omega)
    · exfalso; omega
    · rw [spliceVec_apply_gt hkn hnm a 0 (not_lt.mp h1b),
        spliceVec_apply_gt hkn hnm a 0 (not_lt.mp h2b)]
      exact ha (show (j₁ : ℕ) - (m - n) ≤ (j₂ : ℕ) - (m - n) by omega)

/-- Rearrangement padding inequality: if `a ∈ nonIncreasingSet n` changes sign between `k - 1`
and `k`, `b ∈ orderedSet n`, and `0 ≤ a ⬝ᵥ b`, then every `Sym(m)`-permutation of the
zero-padding of `a` pairs nonnegatively with every `d ∈ orderedInsertSet hk1 hkn hnm b`. -/
lemma padding_dotProduct_nonneg {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {a b : Fin n → ℝ} (ha : a ∈ nonIncreasingSet n) (hb : b ∈ orderedSet n)
    (hab : 0 ≤ a ⬝ᵥ b) (ha_left : 0 ≤ a ⟨k - 1, by omega⟩) (ha_right : a ⟨k, hkn⟩ ≤ 0)
    {d : Fin m → ℝ} (hd : d ∈ orderedInsertSet hk1 hkn hnm b) (σ : Equiv.Perm (Fin m)) :
    0 ≤ localSymAct m σ (padVecLinear hnm a) ⬝ᵥ d := by
  rcases (mem_orderedInsertSet_iff _ _ _).mp hd with ⟨w, hw, rfl⟩
  let τ := splicePerm hkn.le hnm; let c : Fin m → ℝ := spliceVec hkn.le hnm a 0
  have ha' : Antitone a := mem_nonIncreasingSet_iff.mp ha
  have hc_anti : Antitone c := mem_nonIncreasingSet_iff.mp (spliceVec_zero_antitone hkn.le hnm ha
    (fun i hi ↦ ha_left.trans (ha' (show (i : ℕ) ≤ k - 1 by omega)))
    (fun i hi ↦ (ha' hi).trans ha_right))
  have hcd : c ⬝ᵥ spliceVec hkn.le hnm b w = a ⬝ᵥ b := by
    simp only [c, spliceVec_dotProduct, zero_dotProduct, add_zero]
  have hrearr : c ⬝ᵥ spliceVec hkn.le hnm b w ≤
      localSymAct m (σ * τ⁻¹) c ⬝ᵥ spliceVec hkn.le hnm b w := by
    simpa [dotProduct, localSymAct_apply] using
      (hc_anti.antivary (mem_orderedSet_iff.mp (spliceVec_monotone hk1 hkn hnm hb hw)))
        |>.sum_mul_le_sum_comp_perm_mul (σ := (σ * τ⁻¹).symm)
  rw [show localSymAct m σ (padVecLinear hnm a) = localSymAct m (σ * τ⁻¹) c by
    rw [show c = spliceVec hkn.le hnm a 0 from rfl,
      ← localSymAct_splicePerm_padVecLinear hkn.le hnm a,
      ← localSymAct_mul, mul_assoc, inv_mul_cancel, mul_one]]
  linarith

end OrderedSplicingLemmas

/-! ### Local equivariant Minkowski–Weyl theorem -/

section LocalEquivariantMW

/-- Dropping coordinate `i` maps `localDualCone (n + 1) (C (n + 1))` into `localDualCone n (C n)`
(`n ≥ 1`). -/
lemma dropCoord_mem_localDualCone {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)} (hC : IsSymConeChain C)
    {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → ℝ} (hv : v ∈ localDualCone (n + 1) (C (n + 1)))
    (i : Fin (n + 1)) : dropCoord i v ∈ localDualCone n (C n) := by
  rw [mem_localDualCone_iff] at hv ⊢; intro u hu; rw [← insertZeroCoord_dotProduct]
  obtain ⟨σ, hσ⟩ := exists_localSymAct_padVecLinear_eq_insertZeroCoord i u; rw [← hσ]
  exact hv _ ((hC.localSymInvariant (by omega : 1 ≤ n + 1)).localSymAct_mem σ
    (hC.pad_mem (Nat.le_succ n) hn hu))

/-- Dropping the middle `n - 2 * r` coordinates of `b : Fin n → ℝ` for `2 * r ≤ n`. -/
def dropMiddleVec {r n : ℕ} (hrn : 2 * r ≤ n) (b : Fin n → ℝ) : Fin (2 * r) → ℝ :=
  fun i : Fin (2 * r) ↦ if (i : ℕ) < r then b ⟨i, by omega⟩ else b ⟨n - 2 * r + i, by omega⟩
@[simp] lemma dropMiddleVec_apply {r n : ℕ} (hrn : 2 * r ≤ n) (b : Fin n → ℝ) (i : Fin (2 * r)) :
    dropMiddleVec hrn b i =
      if (i : ℕ) < r then b ⟨i, by omega⟩ else b ⟨n - 2 * r + i, by omega⟩ := by rfl
lemma dropMiddleVec_monotone {r n : ℕ} (hrn : 2 * r ≤ n) {b : Fin n → ℝ} (hb : b ∈ orderedSet n) :
    dropMiddleVec hrn b ∈ orderedSet (2 * r) := by
  rw [mem_orderedSet_iff] at hb ⊢; intro i j hij; dsimp only [dropMiddleVec]
  split_ifs with hi hj hj2
  · exact hb hij
  · exact hb (show (i : ℕ) ≤ n - 2 * r + j by omega)
  · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hij) hj2) hi
  · exact hb (show n - 2 * r + i ≤ n - 2 * r + j by omega)
lemma mem_orderedInsertSet_dropMiddleVec {r n : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n) {b : Fin n → ℝ}
    (hb : b ∈ orderedSet n) :
    b ∈ orderedInsertSet hr (lt_two_mul_self hr) hrn (dropMiddleVec hrn b) := by
  rw [mem_orderedInsertSet_iff]; have hb' : Monotone b := mem_orderedSet_iff.mp hb
  refine ⟨fun t ↦ b ⟨r + t.1, by omega⟩, mem_orderedBox_iff.mpr
    ⟨fun _ _ ht ↦ hb' (Fin.mk_le_mk.mpr (Nat.add_le_add_left ht r)), fun t ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [dropMiddleVec_apply, show r - 1 < r by omega, ↓reduceIte]
    exact hb' (show r - 1 ≤ r + t.1 by omega)
  · simp only [dropMiddleVec_apply, show ¬ r < r by omega, ↓reduceIte]
    exact hb' (show r + t.1 ≤ n - 2 * r + r by omega)
  · ext j; by_cases hj1 : (j : ℕ) < r
    · rw [spliceVec_apply_lt (lt_two_mul_self hr).le hrn _ _ hj1]; simp [dropMiddleVec_apply, hj1]
    · by_cases hj2 : (j : ℕ) < r + (n - 2 * r)
      · rw [spliceVec_apply_mid (lt_two_mul_self hr).le hrn _ _ (not_lt.mp hj1) hj2]
        dsimp; congr 1; ext; dsimp; omega
      · rw [spliceVec_apply_gt (lt_two_mul_self hr).le hrn _ _ (not_lt.mp hj2)]
        simp only [dropMiddleVec_apply, show ¬ (j : ℕ) - (n - 2 * r) < r by omega, ↓reduceIte]
        congr 1; ext; dsimp; omega
private lemma dropMiddleVec_mem_localDualCone {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r n : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    {b : Fin n → ℝ} (hb : b ∈ localDualCone n (C n)) :
    dropMiddleVec hrn b ∈ localDualCone (2 * r) (C (2 * r)) := by
  induction n, hrn using Nat.le_induction with
  | base => rwa [show dropMiddleVec (le_refl (2 * r)) b = b from funext fun i ↦ by
      simp [dropMiddleVec_apply]]
  | succ m hm ih =>
    rw [show dropMiddleVec (Nat.le_succ_of_le hm) b =
        dropMiddleVec hm (dropCoord ⟨r, by omega⟩ b) by
      ext i; by_cases hi : (i : ℕ) < r
      · simp only [dropMiddleVec_apply, hi, ↓reduceIte, dropCoord_apply]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hi)]; rfl
      · simp only [dropMiddleVec_apply, hi, ↓reduceIte, dropCoord_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
        congr 1; ext; simp only [Fin.val_succ]; omega]
    exact ih (dropCoord_mem_localDualCone hC (by omega : 1 ≤ m) hb ⟨r, by omega⟩)

/-- Dropping the middle `n - 2 * r` coordinates from `b ∈ localDualCone n (C n) ⊓ orderedCone n`
lands in `localDualCone (2 * r) (C (2 * r)) ⊓ orderedCone (2 * r)`. -/
theorem drop_middle_mem_localDualCone {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r n : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    {b : Fin n → ℝ} (hb_dual : b ∈ localDualCone n (C n)) (hb_ord : b ∈ orderedSet n) :
    dropMiddleVec hrn b ∈ localDualCone (2 * r) (C (2 * r)) ⊓ orderedCone (2 * r) :=
  ⟨dropMiddleVec_mem_localDualCone hC hr hrn hb_dual,
    mem_orderedCone_iff.mpr (mem_orderedSet_iff.mp (dropMiddleVec_monotone hrn hb_ord))⟩

lemma isLocalSymInvariant_hull_localSymOrbit {n : ℕ} (A : Set (Fin n → ℝ)) :
    IsLocalSymInvariant (PointedCone.hull ℝ (localSymOrbit A) : Set (Fin n → ℝ)) := by
  rw [isLocalSymInvariant_def]; intro σ u hu
  change u ∈ PointedCone.hull ℝ (localSymOrbit A) at hu
  change localSymAct n σ u ∈ PointedCone.hull ℝ (localSymOrbit A)
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases mem_localSymOrbit_iff.mp hx with ⟨τ, a, ha, rfl⟩
    exact PointedCone.subset_hull
      (mem_localSymOrbit_iff.mpr ⟨σ * τ, a, ha, localSymAct_mul σ τ a⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul c x _ ihx =>
    change localSymAct n σ ((c : ℝ) • x) ∈ PointedCone.hull ℝ (localSymOrbit A)
    rw [map_smul]; exact PointedCone.smul_mem _ c.2 ihx

/-- Every `Sym(n)`-invariant subset `D ⊆ Fin n → ℝ` equals `localSymOrbit (D ∩ orderedSet n)`. -/
lemma localSymOrbit_inter_orderedSet_eq {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsLocalSymInvariant D) : localSymOrbit (D ∩ orderedSet n) = D := by
  ext x; rw [mem_localSymOrbit_iff]
  refine ⟨fun ⟨σ, _, ⟨hyD, _⟩, hyx⟩ ↦ hyx ▸ hD.localSymAct_mem σ hyD, fun hx ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_localSymAct_mem_orderedSet x
  exact ⟨σ⁻¹, localSymAct n σ x, ⟨hD.localSymAct_mem σ hx, hσ⟩,
    by rw [← localSymAct_mul, inv_mul_cancel, localSymAct_one]⟩

/-- Every `Sym(n)`-invariant cone `D` is equivariantly generated by `D ⊓ orderedCone n`. -/
lemma localSymOrbit_orderedCone_eq {n : ℕ} {D : PointedCone ℝ (Fin n → ℝ)}
    (hD : IsLocalSymInvariant (D : Set (Fin n → ℝ))) :
    PointedCone.hull ℝ (localSymOrbit
      ((D ⊓ orderedCone n : PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) = D := by
  have heq : ((D ⊓ orderedCone n : PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      (D : Set (Fin n → ℝ)) ∩ orderedSet n := by
    ext x; simp [mem_orderedCone_iff, mem_orderedSet_iff]
  rw [heq, localSymOrbit_inter_orderedSet_eq hD]; exact Submodule.span_eq D

/-- Any generating set `F` for `D ⊓ orderedCone n` equivariantly generates `D`. -/
lemma hull_localSymOrbit_eq_of_ordered_gen {n : ℕ} {D : PointedCone ℝ (Fin n → ℝ)}
    (hD : IsLocalSymInvariant (D : Set (Fin n → ℝ))) {F : Set (Fin n → ℝ)}
    (hF : PointedCone.hull ℝ F = D ⊓ orderedCone n) :
    PointedCone.hull ℝ (localSymOrbit F) = D := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_
  · rcases mem_localSymOrbit_iff.mp hx with ⟨σ, y, hy, rfl⟩
    exact hD.localSymAct_mem σ (hF ▸ PointedCone.subset_hull hy).1
  · have hx' : x ∈ localSymOrbit ((D : Set (Fin n → ℝ)) ∩ orderedSet n) := by
      rwa [localSymOrbit_inter_orderedSet_eq hD]
    rcases mem_localSymOrbit_iff.mp hx' with ⟨σ, y, ⟨hyD, hyO⟩, rfl⟩
    have hyF : y ∈ PointedCone.hull ℝ F :=
      hF ▸ ⟨hyD, mem_orderedCone_iff.mpr (mem_orderedSet_iff.mp hyO)⟩
    exact (isLocalSymInvariant_hull_localSymOrbit F).localSymAct_mem σ
      (Submodule.span_mono (subset_localSymOrbit F) hyF)

/-- Counterexample to the converse of `hull_localSymOrbit_eq_of_ordered_gen` (`r:M-W`(i)). -/
theorem ordered_orbit_gen_not_ordered_gen :
    (![1, 2, 3] : Fin 3 → ℝ) ∈ orderedSet 3 ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∈
        PointedCone.hull ℝ (localSymOrbit ({(![1, 2, 3] : Fin 3 → ℝ)} : Set (Fin 3 → ℝ))) ⊓
          orderedCone 3 ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∉
        PointedCone.hull ℝ ({(![1, 2, 3] : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_orderedSet_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  · let u : Fin 3 → ℝ := ![1, 2, 3]
    have hu1 : u ∈ localSymOrbit ({u} : Set (Fin 3 → ℝ)) :=
      subset_localSymOrbit _ (Set.mem_singleton _)
    have hu2 : (![3, 2, 1] : Fin 3 → ℝ) ∈ localSymOrbit ({u} : Set (Fin 3 → ℝ)) :=
      mem_localSymOrbit_iff.mpr ⟨Equiv.swap 0 2, u, Set.mem_singleton _, by
        ext i; fin_cases i <;> simp [u, localSymAct_apply, Equiv.swap_apply_def]⟩
    rw [show (![1, 1, 1] : Fin 3 → ℝ) = ((1 / 4 : ℝ) • u + (1 / 4 : ℝ) • ![3, 2, 1]) by
      ext i; fin_cases i <;> simp [u] <;> norm_num]
    exact add_mem (PointedCone.smul_mem _ (by norm_num) (PointedCone.subset_hull hu1))
      (PointedCone.smul_mem _ (by norm_num) (PointedCone.subset_hull hu2))
  · rw [SetLike.mem_coe, mem_orderedCone_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro hmem; rw [PointedCone.mem_hull_singleton] at hmem; rcases hmem with ⟨c, _, hc⟩
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; simp at h0 h1; linarith

/-- If `C_n` is finitely generated, then `localDualCone n C_n ⊓ orderedCone n` is finitely
generated. -/
lemma ordered_localDualCone_fg {n : ℕ} {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : C_n.FG) :
    (localDualCone n C_n ⊓ orderedCone n).FG := inter_orderedCone_fg (localDualCone_fg hC)

/-- Helper extending a generator in `F_insertSet` by one duplicated coordinate so that
`dropCoord r` recovers the original vector. -/
lemma exists_mem_F_insertSet_dropCoord_eq {r n : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    {u : Fin (2 * r) → ℝ} (hu : u ∈ orderedSet (2 * r)) {w : Fin n → ℝ}
    (hw : (∀ h : 2 * r = n, w = h ▸ u) ∧
      (∀ h : 2 * r < n, w ∈ F_insertSet hr (lt_two_mul_self hr) h.le u)) :
    ∃ w' ∈ F_insertSet hr (lt_two_mul_self hr) (Nat.le_trans hrn (Nat.le_succ n)) u,
      dropCoord ⟨r, by omega⟩ w' = w := by
  have hu_le : u ⟨r - 1, by omega⟩ ≤ u ⟨r, lt_two_mul_self hr⟩ :=
    (mem_orderedSet_iff.mp hu) (by simp [Fin.le_def])
  rcases eq_or_lt_of_le hrn with rfl | hlt
  · obtain rfl := hw.1 rfl
    let z := stepVec (2 * r + 1 - 2 * r) 1 (w ⟨r - 1, by omega⟩) (w ⟨r, lt_two_mul_self hr⟩)
    refine ⟨spliceVec (lt_two_mul_self hr).le (Nat.le_succ (2 * r)) w z,
      (mem_F_insertSet_iff hr (lt_two_mul_self hr) (Nat.le_succ (2 * r))).mpr
        ⟨z, stepVec_mem_binaryOrderedSet hu_le, rfl⟩, ?_⟩
    ext j; rw [dropCoord_apply]; by_cases hj : (j : ℕ) < r
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hj),
        spliceVec_apply_lt (lt_two_mul_self hr).le (Nat.le_succ (2 * r)) _ _ (by simpa using hj)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp hj),
        spliceVec_apply_gt (lt_two_mul_self hr).le (Nat.le_succ (2 * r)) _ _ (by simp; omega)]
      congr 1; ext; simp only [Fin.val_succ]; omega
  · rcases (mem_F_insertSet_iff _ _ _).mp (hw.2 hlt) with ⟨z, hz, hwz⟩
    obtain ⟨t, _, rfl⟩ := (mem_binaryOrderedSet_iff_exists_stepVec hu_le).mp hz
    let z' := stepVec (n + 1 - 2 * r) (t + 1) (u ⟨r - 1, by omega⟩) (u ⟨r, lt_two_mul_self hr⟩)
    refine ⟨spliceVec (lt_two_mul_self hr).le (Nat.le_trans hrn (Nat.le_succ n)) u z',
      (mem_F_insertSet_iff hr (lt_two_mul_self hr) (Nat.le_trans hrn (Nat.le_succ n))).mpr
        ⟨z', stepVec_mem_binaryOrderedSet hu_le, rfl⟩, ?_⟩
    rw [← hwz]; ext j; rw [dropCoord_apply]; by_cases hj : (j : ℕ) < r
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hj),
        spliceVec_apply_lt (lt_two_mul_self hr).le (Nat.le_trans hrn (Nat.le_succ n)) _ _
          (by simpa using hj), spliceVec_apply_lt (lt_two_mul_self hr).le hrn _ _ hj]; rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp hj)]
      by_cases hj2 : (j : ℕ) < r + (n - 2 * r)
      · rw [spliceVec_apply_mid (lt_two_mul_self hr).le (Nat.le_trans hrn (Nat.le_succ n)) _ _
            (by simp; omega) (by simp; omega),
          spliceVec_apply_mid (lt_two_mul_self hr).le hrn _ _ (not_lt.mp hj) hj2]
        simp [z', stepVec_apply, show (j : ℕ) + 1 - r < t + 1 ↔ (j : ℕ) - r < t by omega]
      · rw [spliceVec_apply_gt (lt_two_mul_self hr).le (Nat.le_trans hrn (Nat.le_succ n)) _ _
            (by simp; omega),
          spliceVec_apply_gt (lt_two_mul_self hr).le hrn _ _ (not_lt.mp hj2)]
        congr 1; ext; simp only [Fin.val_succ]; omega

/-- Local equivariant Minkowski–Weyl theorem parameterized by any stability index `r ≥ 1` of
a stabilizing `Sym`-invariant cone chain `C`. -/
theorem local_minkowski_weyl_of_stabilizes_at {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) {r : ℕ} (hStab : StabilizesAtConeChain C r)
    {F_2r : Set (Fin (2 * r) → ℝ)} (hF_sub : F_2r ⊆ orderedSet (2 * r))
    (hF_gen : PointedCone.hull ℝ F_2r = localDualCone (2 * r) (C (2 * r)) ⊓ orderedCone (2 * r))
    {n : ℕ} (hn : 2 * r < n) :
    localDualCone n (C n) =
      PointedCone.hull ℝ (localSymOrbit
        (⋃ u ∈ F_2r, F_insertSet (stabilizesAtConeChain_def C r ▸ hStab).1
          (lt_two_mul_self (stabilizesAtConeChain_def C r ▸ hStab).1) hn.le u)) := by
  have hr1 : 1 ≤ r := (stabilizesAtConeChain_def C r ▸ hStab).1
  have hkr : r < 2 * r := lt_two_mul_self hr1; have hr2r : r ≤ 2 * r := by omega
  have hinv_dual := localDualCone_localSymInvariant (hC.localSymInvariant (by omega : 1 ≤ n))
  let F_n : Set (Fin n → ℝ) := ⋃ u ∈ F_2r, F_insertSet hr1 hkr hn.le u
  have hsub_dual : PointedCone.hull ℝ (localSymOrbit F_n) ≤ localDualCone n (C n) := by
    rw [Submodule.span_le]; intro v hv; rcases mem_localSymOrbit_iff.mp hv with ⟨σ, v₀, hv₀, rfl⟩
    rw [SetLike.mem_coe]; refine hinv_dual.localSymAct_mem σ ?_
    rcases Set.mem_iUnion₂.mp hv₀ with ⟨w, hw, hv₀⟩; rw [SetLike.mem_coe, mem_localDualCone_iff]
    intro x hx
    have hCn : C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear (by omega : r ≤ n) ''
        (C r : Set (Fin r → ℝ)))) :=
      (stabilizesAtConeChain_def C r ▸ hStab).2 (by omega : r ≤ n) le_rfl
    rw [hCn] at hx; induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases mem_localSymOrbit_iff.mp hy with ⟨π, _, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨ρ, hρ⟩ := exists_localSymAct_mem_nonIncreasingSet u
      let u' : Fin r → ℝ := localSymAct r ρ u
      have hu'_mem : u' ∈ C r := (hC.localSymInvariant hr1).localSymAct_mem ρ hu
      have hu'_anti : Antitone u' := mem_nonIncreasingSet_iff.mp hρ
      classical
      let j : ℕ := (Finset.univ.filter fun i : Fin r ↦ 0 ≤ u' i).card
      have hjr : j ≤ r := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)
      have hdown : ∀ {a b : Fin r}, a ≤ b → 0 ≤ u' b → 0 ≤ u' a :=
        fun hab hb ↦ hb.trans (hu'_anti hab)
      have hj_pos : ∀ i : Fin r, (i : ℕ) < j → 0 ≤ u' i :=
        fun i hi ↦ (downward_closed_fin_iff hdown i).mpr hi
      have hj_neg : ∀ i : Fin r, j ≤ (i : ℕ) → u' i ≤ 0 := fun i hi ↦ by
        by_contra hlt; push Not at hlt; have := (downward_closed_fin_iff hdown i).mp hlt.le; omega
      let u_tilde : Fin (2 * r) → ℝ := spliceVec hjr hr2r u' 0
      have hu_tilde_left : 0 ≤ u_tilde ⟨r - 1, by omega⟩ := by
        dsimp only [u_tilde]; by_cases h1 : r - 1 < j
        · rw [spliceVec_apply_lt hjr hr2r u' 0 h1]; exact hj_pos _ h1
        · rw [spliceVec_apply_mid hjr hr2r u' 0 (not_lt.mp h1) (by dsimp; omega)]; rfl
      have hu_tilde_right : u_tilde ⟨r, hkr⟩ ≤ 0 := by
        dsimp only [u_tilde]; by_cases h1 : (r : ℕ) < j + (2 * r - r)
        · rw [spliceVec_apply_mid hjr hr2r u' 0 hjr h1]; rfl
        · rw [spliceVec_apply_gt hjr hr2r u' 0 (not_lt.mp h1)]; exact hj_neg _ (by dsimp; omega)
      have hu_tilde_mem : u_tilde ∈ C (2 * r) := by
        dsimp only [u_tilde]; rw [← localSymAct_splicePerm_padVecLinear hjr hr2r u']
        exact (hC.localSymInvariant (by omega : 1 ≤ 2 * r)).localSymAct_mem _
          (hC.pad_mem hr2r hr1 hu'_mem)
      have hpad : localSymAct n π (padVecLinear (by omega : r ≤ n) u) =
          localSymAct n (π * embedPermPad (by omega : r ≤ n) ρ⁻¹ *
              embedPermPad hn.le (splicePerm hjr hr2r)⁻¹) (padVecLinear hn.le u_tilde) := by
        have h1 : padVecLinear (by omega : r ≤ n) u = localSymAct n
            (embedPermPad (by omega : r ≤ n) ρ⁻¹) (padVecLinear (by omega : r ≤ n) u') := by
          rw [localSymAct_embedPermPad_padVecLinear, ← localSymAct_mul, inv_mul_cancel,
            localSymAct_one]
        have h2 : padVecLinear hr2r u' = localSymAct (2 * r) (splicePerm hjr hr2r)⁻¹ u_tilde := by
          dsimp only [u_tilde]; rw [← localSymAct_splicePerm_padVecLinear hjr hr2r u',
            ← localSymAct_mul, inv_mul_cancel, localSymAct_one]
        rw [h1, ← padVecLinear_trans hr2r hn.le u', h2, ← localSymAct_embedPermPad_padVecLinear,
          ← localSymAct_mul, ← localSymAct_mul, mul_assoc]
      rw [hpad]; exact padding_dotProduct_nonneg hr1 hkr hn.le
        (spliceVec_zero_antitone hjr hr2r hρ hj_pos hj_neg) (hF_sub hw)
        ((mem_localDualCone_iff.mp (hF_gen ▸ PointedCone.subset_hull hw).1) u_tilde hu_tilde_mem)
        hu_tilde_left hu_tilde_right (F_insertSet_subset_orderedInsertSet hr1 hkr hn.le hv₀) _
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_dotProduct]; exact add_nonneg ih₁ ih₂
    | smul c _ _ ih => rw [smul_dotProduct]; exact mul_nonneg c.2 ih
  refine le_antisymm ?_ hsub_dual; intro x hx
  obtain ⟨σ, hσ⟩ := exists_localSymAct_mem_orderedSet x
  let b : Fin n → ℝ := localSymAct n σ x
  have hmid : dropMiddleVec hn.le b ∈ PointedCone.hull ℝ F_2r :=
    hF_gen ▸ drop_middle_mem_localDualCone hC hr1 hn.le (hinv_dual.localSymAct_mem σ hx) hσ
  have hb_ins := mem_orderedInsertSet_dropMiddleVec hr1 hn.le hσ
  rw [orderedInsertSet_eq_convexHull hr1 hkr hn.le (dropMiddleVec_monotone hn.le hσ)] at hb_ins
  have hb_hull : b ∈ PointedCone.hull ℝ (localSymOrbit F_n) :=
    Submodule.span_mono (subset_localSymOrbit F_n)
      (((PointedCone.convex _).convexHull_subset_iff.mpr
        ((F_insertSet_subset_hull hr1 hkr hn.le hF_sub hmid).trans
          (Submodule.span_mono subset_rfl))) hb_ins)
  rw [show x = localSymAct n σ⁻¹ b by rw [← localSymAct_mul, inv_mul_cancel, localSymAct_one]]
  exact (isLocalSymInvariant_hull_localSymOrbit F_n).localSymAct_mem σ⁻¹ hb_hull

/-- Local equivariant Minkowski–Weyl theorem for any stabilizing `Sym`-invariant cone chain `C`
with stability index `r = coneStabilityIndex C`. -/
theorem equivariant_minkowski_weyl {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) (hStab : IsStabilizingConeChain C)
    {F_2r : Set (Fin (2 * coneStabilityIndex C) → ℝ)}
    (hF_sub : F_2r ⊆ orderedSet (2 * coneStabilityIndex C))
    (hF_gen : PointedCone.hull ℝ F_2r =
      localDualCone (2 * coneStabilityIndex C) (C (2 * coneStabilityIndex C)) ⊓
        orderedCone (2 * coneStabilityIndex C))
    {n : ℕ} (hn : 2 * coneStabilityIndex C < n) :
    localDualCone n (C n) =
      PointedCone.hull ℝ (localSymOrbit (⋃ u ∈ F_2r,
        F_insertSet (one_le_coneStabilityIndex hStab)
          (lt_two_mul_self (one_le_coneStabilityIndex hStab)) hn.le u)) :=
  local_minkowski_weyl_of_stabilizes_at
    hC (stabilizesAt_coneStabilityIndex hStab) hF_sub hF_gen hn

private lemma F_insertSet_finite {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    (u : Fin n → ℝ) : (F_insertSet hk1 hkn hnm u).Finite := by
  by_cases hm : 0 < m - n
  · by_cases hu : u ⟨k - 1, by omega⟩ ≤ u ⟨k, hkn⟩
    · refine ((Finset.finite_toSet (Finset.range (m - n + 1))).image
        (fun t : ℕ ↦ spliceVec hkn.le hnm u
          (stepVec (m - n) t (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩)))).subset ?_
      rintro d hd; rcases (mem_F_insertSet_iff _ _ _).mp hd with ⟨w, hw, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_binaryOrderedSet_iff_exists_stepVec hu).mp hw
      exact ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)), rfl⟩
    · rw [show F_insertSet hk1 hkn hnm u = ∅ by
        ext d; simp only [Set.mem_empty_iff_false, iff_false]; intro hd
        rcases (mem_F_insertSet_iff _ _ _).mp hd with ⟨_, hw, _⟩
        rw [mem_binaryOrderedSet_iff, mem_orderedBox_iff] at hw; have := hw.1.2 ⟨0, hm⟩; linarith]
      exact Set.finite_empty
  · exact Set.Subsingleton.finite fun x hx y hy ↦ by
      rcases (mem_F_insertSet_iff _ _ _).mp hx with ⟨_, _, rfl⟩
      rcases (mem_F_insertSet_iff _ _ _).mp hy with ⟨_, _, rfl⟩
      congr 1; ext j; exact False.elim (by have := j.isLt; omega)

/-- For a stabilizing `Sym`-invariant cone chain whose `2 * r`-th cone is finitely generated,
there exists a finite `F_2r` generating `localDualCone (2 * r) (C (2 * r)) ⊓ orderedCone (2 * r)`
whose `F_insertSet` images are finite and equivariantly generate `localDualCone n (C n)` for all
`n > 2 * r`. -/
theorem finite_equivariant_dual_generators_of_stabilizes_at
    {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)} (hC : IsSymConeChain C)
    {r : ℕ} (hStab : StabilizesAtConeChain C r) (hfg : (C (2 * r)).FG) :
    ∃ F_2r : Finset (Fin (2 * r) → ℝ),
      (F_2r : Set (Fin (2 * r) → ℝ)) ⊆ orderedSet (2 * r) ∧
      PointedCone.hull ℝ (F_2r : Set (Fin (2 * r) → ℝ)) =
        localDualCone (2 * r) (C (2 * r)) ⊓ orderedCone (2 * r) ∧
      ∀ ⦃n : ℕ⦄ (hn : 2 * r < n),
        (⋃ u ∈ (F_2r : Set (Fin (2 * r) → ℝ)),
          F_insertSet (stabilizesAtConeChain_def C r ▸ hStab).1
            (lt_two_mul_self (stabilizesAtConeChain_def C r ▸ hStab).1) hn.le u).Finite ∧
        localDualCone n (C n) =
          PointedCone.hull ℝ (localSymOrbit (⋃ u ∈ (F_2r : Set (Fin (2 * r) → ℝ)),
            F_insertSet (stabilizesAtConeChain_def C r ▸ hStab).1
              (lt_two_mul_self (stabilizesAtConeChain_def C r ▸ hStab).1) hn.le u)) := by
  obtain ⟨F_2r, hF_gen⟩ := ordered_localDualCone_fg hfg
  have hF_sub : (F_2r : Set (Fin (2 * r) → ℝ)) ⊆ orderedSet (2 * r) := fun u hu ↦ by
    have hmem : u ∈ Submodule.span (Nonneg ℝ) (F_2r : Set (Fin (2 * r) → ℝ)) :=
      PointedCone.subset_hull hu
    rw [hF_gen] at hmem
    exact mem_orderedSet_iff.mpr (mem_orderedCone_iff.mp (Submodule.mem_inf.mp hmem).2)
  exact ⟨F_2r, hF_sub, hF_gen, fun n hn ↦
    ⟨F_2r.finite_toSet.biUnion fun u _ ↦ F_insertSet_finite _ _ _ u,
      local_minkowski_weyl_of_stabilizes_at hC hStab hF_sub hF_gen hn⟩⟩

end LocalEquivariantMW

/-! ### Global dual cone corollary and explicit examples -/

section ExamplesAndGlobalDual

/-- Concatenating `u ∈ OO(C_{2r}^*)` with any monotone sequence `v : ℕ → ℝ` taking values in
`[u_{r-1}, u_r]` yields an element of `globalDualCone` for `G_r ⊆ Fin r → ℝ` (`r ≥ 1`). -/
theorem globalDualCone_concat_mem {r : ℕ} (hr : 1 ≤ r) (G_r : Set (Fin r → ℝ))
    {u : Fin (2 * r) → ℝ}
    (hu : u ∈ localDualCone (2 * r) (symConeChainFrom r G_r (2 * r)) ⊓ orderedCone (2 * r))
    {v : ℕ → ℝ} (hv_mono : Monotone v)
    (hv_bounds : ∀ k : ℕ, u ⟨r - 1, by omega⟩ ≤ v k ∧ v k ≤ u ⟨r, by omega⟩) :
    concatVec u v ∈ globalDualCone (PointedCone.hull ℝ (symOrbit (embedFinLinear r '' G_r))) := by
  rw [mem_globalDualCone_iff]; intro x hx; induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases mem_symOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨n, hn, τ, rfl⟩ := exists_localPerm_of_finitary σ (2 * r + 1)
    have h2rn : 2 * r < n := by omega
    have hrn : r ≤ n := by omega
    rw [← embedFinLinear_padVecLinear hrn g, symAct_embedPerm_embedFinLinear,
      globalPairing_embedFinLinear]
    have hg_mem : localSymAct n τ (padVecLinear hrn g) ∈ symConeChainFrom r G_r n := by
      rw [symConeChainFrom_ge G_r hrn]
      exact PointedCone.subset_hull (mem_localSymOrbit_iff.mpr
        ⟨τ, padVecLinear hrn g, ⟨g, hg, rfl⟩, rfl⟩)
    let w_n : Fin n → ℝ := truncPi n (concatVec u v)
    let w_mid : Fin (n - 2 * r) → ℝ := fun j ↦ v j
    have hw_eq : w_n = appendVec h2rn.le u w_mid := by
      ext j; dsimp only [w_n]; rw [truncPi_apply]; by_cases hj : (j : ℕ) < 2 * r
      · rw [concatVec_apply_lt u v hj, appendVec_apply_lt h2rn.le u w_mid hj]
      · rw [concatVec_apply_ge u v (not_lt.mp hj),
          appendVec_apply_ge h2rn.le u w_mid (not_lt.mp hj)]
    let hC := isSymConeChain_symConeChainFrom G_r
    have hmw := local_minkowski_weyl_of_stabilizes_at hC (stabilizesAt_symConeChainFrom hr G_r)
      (fun z hz ↦ mem_orderedSet_iff.mpr (mem_orderedCone_iff.mp (Submodule.mem_inf.mp hz).2))
      (Submodule.span_eq _) h2rn
    let π := splicePerm (lt_two_mul_self hr).le h2rn.le
    have hw_ins : localSymAct n π w_n ∈ orderedInsertSet hr (lt_two_mul_self hr) h2rn.le u := by
      rw [hw_eq, localSymAct_splicePerm_appendVec]
      exact (mem_orderedInsertSet_iff hr (lt_two_mul_self hr) h2rn.le).mpr
        ⟨w_mid, mem_orderedBox_iff.mpr ⟨fun _ _ hab ↦ hv_mono hab, fun j ↦ hv_bounds j.1⟩, rfl⟩
    rw [orderedInsertSet_eq_convexHull hr (lt_two_mul_self hr) h2rn.le
      (mem_orderedSet_iff.mpr (mem_orderedCone_iff.mp hu.2))] at hw_ins
    have hw_perm_dual : localSymAct n π w_n ∈ localDualCone n (symConeChainFrom r G_r n) :=
      ((PointedCone.convex _).convexHull_subset_iff.mpr fun z hz ↦ by
        rw [hmw]; exact PointedCone.subset_hull (subset_localSymOrbit _
          (Set.mem_iUnion₂.mpr ⟨u, hu, hz⟩))) hw_ins
    have hw_dual : w_n ∈ localDualCone n (symConeChainFrom r G_r n) := by
      rw [show w_n = localSymAct n π⁻¹ (localSymAct n π w_n) by
        rw [← localSymAct_mul, inv_mul_cancel, localSymAct_one]]
      exact (localDualCone_localSymInvariant
        (hC.localSymInvariant (by omega : 1 ≤ n))).localSymAct_mem π⁻¹ hw_perm_dual
    exact (mem_localDualCone_iff.mp hw_dual) _ hg_mem
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact add_nonneg ih₁ ih₂
  | smul c _ _ ih =>
    change 0 ≤ globalPairing ((c : ℝ) • _) (concatVec u v)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 ih

/-- Generating set `G_3 = {(-2, -1, 4), (-3, 1, 3)}` for the Section 3 example. -/
def exampleGen3 : Set (Fin 3 → ℝ) := {![-2, -1, 4], ![-3, 1, 3]}
lemma mem_exampleGen3_iff {x : Fin 3 → ℝ} :
    x ∈ exampleGen3 ↔ x = ![-2, -1, 4] ∨ x = ![-3, 1, 3] := by rfl
/-- Explicit generating set `F_6` of `OO(C_6^*)` for the Section 3 example. -/
def exampleDualF6 : Set (Fin 6 → ℝ) :=
  {![1, 1, 1, 1, 1, 1], ![5, 6, 6, 6, 6, 7], ![3, 3, 3, 3, 3, 4],
    ![3, 3, 3, 3, 4, 4], ![3, 3, 3, 4, 4, 4], ![3, 3, 4, 4, 4, 4], ![3, 4, 4, 4, 4, 4]}
/-- The vector `(5, 6^{(n-2)}, 7)` in `Fin n → ℝ`. -/
def exampleSpikeVec (n : ℕ) : Fin n → ℝ :=
  fun i : Fin n ↦ if (i : ℕ) = 0 then (5 : ℝ) else if (i : ℕ) + 1 = n then 7 else 6
@[simp] lemma exampleSpikeVec_apply (n : ℕ) (i : Fin n) : exampleSpikeVec n i =
    if (i : ℕ) = 0 then (5 : ℝ) else if (i : ℕ) + 1 = n then 7 else 6 := by rfl
/-- The equivariant generating set `F_n` of `C_n^*` for `n ≥ 7` in the Section 3 example. -/
def exampleDualFn (n : ℕ) : Set (Fin n → ℝ) :=
  {(fun _ ↦ 1), exampleSpikeVec n} ∪ {v | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 ∧ v = stepVec n i 3 4}
/-- The reduced equivariant generating set `F_n'` of `C_n^*` (dropping `1^{(n)}`) for `n ≥ 7`. -/
def exampleDualFnPrime (n : ℕ) : Set (Fin n → ℝ) :=
  {exampleSpikeVec n} ∪ {v | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 ∧ v = stepVec n i 3 4}

/-- The stability index of `symConeChainFrom 3 exampleGen3` is `3`. -/
lemma coneStabilityIndex_example : coneStabilityIndex (symConeChainFrom 3 exampleGen3) = 3 := by
  refine le_antisymm
    (coneStabilityIndex_le (stabilizesAt_symConeChainFrom (by omega : 1 ≤ 3) exampleGen3)) ?_
  by_contra hlt; push Not at hlt
  have hex : IsStabilizingConeChain (symConeChainFrom 3 exampleGen3) :=
    isStabilizingConeChain_def _ ▸
      ⟨3, stabilizesAt_symConeChainFrom (by omega : 1 ≤ 3) exampleGen3⟩
  have hStab := stabilizesAt_coneStabilityIndex hex
  let r := coneStabilityIndex (symConeChainFrom 3 exampleGen3); have hrlt : r < 3 := hlt
  have hC3 : symConeChainFrom 3 exampleGen3 3 = PointedCone.hull ℝ (localSymOrbit
      (padVecLinear hrlt.le '' (symConeChainFrom 3 exampleGen3 r : Set (Fin r → ℝ)))) :=
    (stabilizesAtConeChain_def _ r ▸ hStab).2 hrlt.le le_rfl
  have hzero : symConeChainFrom 3 exampleGen3 3 = ⊥ := by
    rw [hC3, symConeChainFrom_lt exampleGen3 hrlt]
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) bot_le
    rcases mem_localSymOrbit_iff.mp hx with ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hz; simp [hz]
  have hmem : (![-2, -1, 4] : Fin 3 → ℝ) ∈ symConeChainFrom 3 exampleGen3 3 := by
    rw [symConeChainFrom_ge exampleGen3 le_rfl]
    exact PointedCone.subset_hull (subset_localSymOrbit _
      ⟨![-2, -1, 4], mem_exampleGen3_iff.mpr (Or.inl rfl), by simp⟩)
  rw [hzero, Submodule.mem_bot] at hmem; have h0 := congr_fun hmem 0; norm_num at h0

lemma exampleDualF6_subset_orderedSet : exampleDualF6 ⊆ orderedSet 6 := by
  intro v hv; dsimp only [exampleDualF6] at hv; rw [mem_orderedSet_iff]; intro i j hij
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)

/-- Explicit generation of `OO(C_6^*)` by `exampleDualF6` for `exampleGen3`. -/
lemma hull_exampleDualF6_eq : PointedCone.hull ℝ exampleDualF6 =
    localDualCone 6 (symConeChainFrom 3 exampleGen3 6) ⊓ orderedCone 6 := by
  let a₁ : Fin 6 → ℝ := ![4, 0, 0, 0, -1, -2]; let a₂ : Fin 6 → ℝ := ![3, 1, 0, 0, 0, -3]
  let π₁ : Equiv.Perm (Fin 6) := ⟨![2, 3, 4, 5, 1, 0], ![5, 4, 0, 1, 2, 3],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  let π₂ : Equiv.Perm (Fin 6) := ⟨![2, 1, 3, 4, 5, 0], ![5, 1, 0, 2, 3, 4],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have ha₁_anti : Antitone a₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [a₁]
  have ha₂_anti : Antitone a₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [a₂]
  have hπ₁ : padVecLinear (by omega : 3 ≤ 6) ![-2, -1, 4] = localSymAct 6 π₁ a₁ := by
    ext i; fin_cases i <;> simp [localSymAct_apply, π₁, a₁]
  have hπ₂ : padVecLinear (by omega : 3 ≤ 6) ![-3, 1, 3] = localSymAct 6 π₂ a₂ := by
    ext i; fin_cases i <;> simp [localSymAct_apply, π₂, a₂]
  have hmem_of (a : Fin 6 → ℝ) (π : Equiv.Perm (Fin 6)) (g : Fin 3 → ℝ) (hg : g ∈ exampleGen3)
      (hπ : padVecLinear (by omega : 3 ≤ 6) g = localSymAct 6 π a) :
      a ∈ symConeChainFrom 3 exampleGen3 6 := by
    rw [symConeChainFrom_ge exampleGen3 (by omega)]
    exact PointedCone.subset_hull (mem_localSymOrbit_iff.mpr ⟨π⁻¹, padVecLinear (by omega) g,
      ⟨g, hg, rfl⟩, by rw [hπ, ← localSymAct_mul, inv_mul_cancel, localSymAct_one]⟩)
  have ha₁_mem := hmem_of a₁ π₁ ![-2, -1, 4] (mem_exampleGen3_iff.mpr (Or.inl rfl)) hπ₁
  have ha₂_mem := hmem_of a₂ π₂ ![-3, 1, 3] (mem_exampleGen3_iff.mpr (Or.inr rfl)) hπ₂
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; intro v hv
    have hv_mono := mem_orderedSet_iff.mp (exampleDualF6_subset_orderedSet hv)
    refine ⟨?_, mem_orderedCone_iff.mpr hv_mono⟩
    rw [SetLike.mem_coe, mem_localDualCone_iff]; intro u hu
    rw [symConeChainFrom_ge exampleGen3 (by omega)] at hu
    have hv_dot : 0 ≤ a₁ ⬝ᵥ v ∧ 0 ≤ a₂ ⬝ᵥ v := by
      dsimp only [exampleDualF6] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [dotProduct, Fin.sum_univ_six, a₁, a₂, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
         norm_num)
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
      rcases mem_exampleGen3_iff.mp hg with rfl | rfl
      · rw [hπ₁, ← localSymAct_mul]; linarith [hv_dot.1, show a₁ ⬝ᵥ v ≤
          localSymAct 6 (σ * π₁) a₁ ⬝ᵥ v by simpa [dotProduct, localSymAct_apply] using
            (ha₁_anti.antivary hv_mono).sum_mul_le_sum_comp_perm_mul (σ := (σ * π₁).symm)]
      · rw [hπ₂, ← localSymAct_mul]; linarith [hv_dot.2, show a₂ ⬝ᵥ v ≤
          localSymAct 6 (σ * π₂) a₂ ⬝ᵥ v by simpa [dotProduct, localSymAct_apply] using
            (ha₂_anti.antivary hv_mono).sum_mul_le_sum_comp_perm_mul (σ := (σ * π₂).symm)]
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [add_dotProduct]; exact add_nonneg ihx ihy
    | smul c _ _ ih => rw [smul_dotProduct]; exact mul_nonneg c.2 ih
  · rintro x ⟨hx_dual, hx_ord⟩
    have ha₁_dot : 0 ≤ 4 * x 0 - x 4 - 2 * x 5 := by
      have h := (mem_localDualCone_iff.mp hx_dual) a₁ ha₁_mem
      simp only [dotProduct, Fin.sum_univ_six] at h
      change 0 ≤ 4 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 + (-1) * x 4 + (-2) * x 5 at h; linarith
    have ha₂_dot : 0 ≤ 3 * x 0 + x 1 - 3 * x 5 := by
      have h := (mem_localDualCone_iff.mp hx_dual) a₂ ha₂_mem
      simp only [dotProduct, Fin.sum_univ_six] at h
      change 0 ≤ 3 * x 0 + 1 * x 1 + 0 * x 2 + 0 * x 3 + 0 * x 4 + (-3) * x 5 at h; linarith
    have hx_mono := mem_orderedCone_iff.mp hx_ord
    have h01 := hx_mono (by decide : (0 : Fin 6) ≤ 1)
    have h12 := hx_mono (by decide : (1 : Fin 6) ≤ 2)
    have h23 := hx_mono (by decide : (2 : Fin 6) ≤ 3)
    have h34 := hx_mono (by decide : (3 : Fin 6) ≤ 4)
    have h45 := hx_mono (by decide : (4 : Fin 6) ≤ 5)
    let c₁ : ℝ := min (x 5 - x 4) (x 1 - x 0); let c₀ : ℝ := 4 * x 0 - 3 * x 5 + c₁
    have hc₀ : 0 ≤ c₀ := by
      dsimp [c₀, c₁]; rcases le_total (x 5 - x 4) (x 1 - x 0) with h | h <;> simp [h] <;> linarith
    rw [show x = c₀ • ![1, 1, 1, 1, 1, 1] + c₁ • ![5, 6, 6, 6, 6, 7] +
        ((x 5 - x 4) - c₁) • ![3, 3, 3, 3, 3, 4] + (x 4 - x 3) • ![3, 3, 3, 3, 4, 4] +
        (x 3 - x 2) • ![3, 3, 3, 4, 4, 4] + (x 2 - x 1) • ![3, 3, 4, 4, 4, 4] +
        ((x 1 - x 0) - c₁) • ![3, 4, 4, 4, 4, 4] by ext i; fin_cases i <;> simp [c₀] <;> ring]
    have hm {c : ℝ} {v : Fin 6 → ℝ} (hc : 0 ≤ c) (hv : v ∈ exampleDualF6) :
        c • v ∈ PointedCone.hull ℝ exampleDualF6 :=
      PointedCone.smul_mem _ hc (PointedCone.subset_hull hv)
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (hm hc₀ (by simp [exampleDualF6]))
      (hm (le_min (sub_nonneg.mpr h45) (sub_nonneg.mpr h01)) (by simp [exampleDualF6])))
      (hm (sub_nonneg.mpr (min_le_left _ _)) (by simp [exampleDualF6])))
      (hm (sub_nonneg.mpr h34) (by simp [exampleDualF6])))
      (hm (sub_nonneg.mpr h23) (by simp [exampleDualF6])))
      (hm (sub_nonneg.mpr h12) (by simp [exampleDualF6])))
      (hm (sub_nonneg.mpr (min_le_right _ _)) (by simp [exampleDualF6]))
private lemma spliceVec_stepVec34 {n : ℕ} (hn : 7 ≤ n) (s t : ℕ) (hs : 1 ≤ s) (hs5 : s ≤ 5)
    (ht : t ≤ n - 6) :
    spliceVec (by omega : 3 ≤ 6) (by omega : 6 ≤ n) (stepVec 6 s 3 4)
        (stepVec (n - 6) t (stepVec 6 s 3 4 ⟨2, by omega⟩) (stepVec 6 s 3 4 ⟨3, by omega⟩)) =
      if s ≤ 2 then stepVec n s 3 4
      else if s = 3 then stepVec n (3 + t) 3 4 else stepVec n (s + (n - 6)) 3 4 := by
  ext j; have := j.isLt; by_cases hj1 : (j : ℕ) < 3
  · rw [spliceVec_apply_lt (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ hj1]
    interval_cases s <;> simp [stepVec_apply, hj1, show (j : ℕ) < 4 by omega,
      show (j : ℕ) < 5 by omega, show (j : ℕ) < 3 + t by omega,
      show (j : ℕ) < 4 + (n - 6) by omega, show (j : ℕ) < 5 + (n - 6) by omega]
  · by_cases hj2 : (j : ℕ) < 3 + (n - 6)
    · rw [spliceVec_apply_mid (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ (not_lt.mp hj1) hj2]
      interval_cases s
      · simp [stepVec_apply, show ¬ (j : ℕ) < 1 by omega]
      · simp [stepVec_apply, show ¬ (j : ℕ) < 2 by omega]
      · simp only [stepVec_apply, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
        exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · simp [stepVec_apply, show (j : ℕ) < 4 + (n - 6) by omega]
      · simp [stepVec_apply, show (j : ℕ) < 5 + (n - 6) by omega]
    · rw [spliceVec_apply_gt (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ (not_lt.mp hj2)]
      interval_cases s <;>
        (simp only [stepVec_apply, ↓reduceIte, Nat.reduceLeDiff, show ¬ 3 ≤ 2 by omega,
          show ¬ 4 ≤ 2 by omega, show ¬ 5 ≤ 2 by omega, show ¬ 4 = 3 by omega,
          show ¬ 5 = 3 by omega]
         exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl))
private lemma F_insertSet_six_const {n : ℕ} (hn : 7 ≤ n) (u : Fin 6 → ℝ) (b : ℝ) (v : Fin n → ℝ)
    (hu : u ⟨2, by omega⟩ = b ∧ u ⟨3, by omega⟩ = b)
    (h_lt : ∀ j : Fin n, (hj : (j : ℕ) < 3) → u ⟨j, by omega⟩ = v j)
    (h_mid : ∀ j : Fin n, 3 ≤ (j : ℕ) → (j : ℕ) < n - 3 → b = v j)
    (h_gt : ∀ j : Fin n, n - 3 ≤ (j : ℕ) →
      u ⟨(j : ℕ) - (n - 6), by have := j.isLt; omega⟩ = v j) :
    F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega) u = {v} := by
  have hval : spliceVec (by omega : 3 ≤ 6) (by omega : 6 ≤ n) u (stepVec (n - 6) 0 b b) = v := by
    ext j; have := j.isLt; by_cases hj1 : (j : ℕ) < 3
    · rw [spliceVec_apply_lt (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ hj1]; exact h_lt j hj1
    · by_cases hj2 : (j : ℕ) < 3 + (n - 6)
      · rw [spliceVec_apply_mid (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ (not_lt.mp hj1) hj2]
        simp only [stepVec_apply, ite_self]; exact h_mid j (by omega) (by omega)
      · rw [spliceVec_apply_gt (by omega : 3 ≤ 6) (by omega : 6 ≤ n) _ _ (not_lt.mp hj2)]
        exact h_gt j (by omega)
  ext d; rw [mem_F_insertSet_iff, hu.1, hu.2, Set.mem_singleton_iff]
  refine ⟨fun ⟨w, hw, hd⟩ ↦ ?_, fun h ↦
    ⟨stepVec (n - 6) 0 b b, stepVec_mem_binaryOrderedSet le_rfl, h ▸ hval⟩⟩
  obtain ⟨t, _, hwt⟩ := (mem_binaryOrderedSet_iff_exists_stepVec le_rfl).mp hw
  have hs0 : stepVec (n - 6) t b b = stepVec (n - 6) 0 b b := by ext i; simp [stepVec_apply]
  rw [← hd, hwt, hs0, hval]

lemma iUnion_F_insertSet_exampleDualF6_eq {n : ℕ} (hn : 7 ≤ n) :
    (⋃ u ∈ exampleDualF6,
      F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega) u) =
      exampleDualFn n := by
  have h1_eq : F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega)
      ![1, 1, 1, 1, 1, 1] = {(fun _ ↦ 1)} :=
    F_insertSet_six_const hn _ 1 _ ⟨rfl, rfl⟩
      (fun j hj ↦ by rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 by omega) with
        h | h | h <;> simp [h])
      (fun _ _ _ ↦ rfl) fun j hj ↦ by
        have := j.isLt
        rcases (show (j : ℕ) - (n - 6) = 3 ∨ (j : ℕ) - (n - 6) = 4 ∨ (j : ℕ) - (n - 6) = 5
          by omega) with h | h | h <;> simp [h]
  have h5_eq : F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega)
      ![5, 6, 6, 6, 6, 7] = {exampleSpikeVec n} :=
    F_insertSet_six_const hn _ 6 _ ⟨rfl, rfl⟩
      (fun j hj ↦ by rw [exampleSpikeVec_apply]; rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨
          (j : ℕ) = 2 by omega) with h | h | h <;>
        simp [h, show ¬ 1 + 1 = n by omega, show ¬ 2 + 1 = n by omega])
      (fun j _ _ ↦ by
        simp [exampleSpikeVec_apply, show (j : ℕ) ≠ 0 by omega, show (j : ℕ) + 1 ≠ n by omega])
      fun j hj ↦ by
        have := j.isLt; rw [exampleSpikeVec_apply]
        rcases (show (j : ℕ) = n - 3 ∨ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 by omega) with
          h | h | h <;> simp [h, show ¬ n - 3 = 0 by omega, show ¬ n - 2 = 0 by omega,
            show ¬ n - 1 = 0 by omega, show ¬ n - 3 + 1 = n by omega,
            show ¬ n - 2 + 1 = n by omega, show n - 1 + 1 = n by omega,
            show n - 3 - (n - 6) = 3 by omega, show n - 2 - (n - 6) = 4 by omega,
            show n - 1 - (n - 6) = 5 by omega]
  have hs (s : ℕ) (hs1 : 1 ≤ s) (hs5 : s ≤ 5) : stepVec 6 s 3 4 =
      if s = 1 then ![3, 4, 4, 4, 4, 4] else if s = 2 then ![3, 3, 4, 4, 4, 4]
      else if s = 3 then ![3, 3, 3, 4, 4, 4] else if s = 4 then ![3, 3, 3, 3, 4, 4]
      else ![3, 3, 3, 3, 3, 4] := by
    interval_cases s <;> (ext j; fin_cases j <;> simp [stepVec_apply])
  have hstep_le (s : ℕ) : stepVec 6 s 3 4 ⟨2, by omega⟩ ≤ stepVec 6 s 3 4 ⟨3, by omega⟩ :=
    ((mem_binaryOrderedSet_iff_of_le (by norm_num : (3 : ℝ) ≤ 4)).mp
      (stepVec_mem_binaryOrderedSet (by norm_num : (3 : ℝ) ≤ 4))).1 (by simp [Fin.le_def])
  have hstep_mem (s t : ℕ) (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (ht : t ≤ n - 6) :
      (if s ≤ 2 then stepVec n s 3 4
        else if s = 3 then stepVec n (3 + t) 3 4 else stepVec n (s + (n - 6)) 3 4) ∈
        F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega)
          (stepVec 6 s 3 4) :=
    (mem_F_insertSet_iff _ _ _).mpr ⟨stepVec (n - 6) t _ _,
      stepVec_mem_binaryOrderedSet (hstep_le s), spliceVec_stepVec34 hn s t hs1 hs5 ht⟩
  have hfwd (s : ℕ) (hs1 : 1 ≤ s) (hs5 : s ≤ 5) {d : Fin n → ℝ}
      (hd : d ∈ F_insertSet (k := 3) (n := 6) (m := n) (by omega) (by omega) (by omega)
        (stepVec 6 s 3 4)) : ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 ∧ d = stepVec n i 3 4 := by
    rcases (mem_F_insertSet_iff _ _ _).mp hd with ⟨w, hw, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_binaryOrderedSet_iff_exists_stepVec (hstep_le s)).mp hw
    rw [spliceVec_stepVec34 hn s t hs1 hs5 ht]; split_ifs with h1 h2
    · exact ⟨s, hs1, by omega, rfl⟩
    · exact ⟨3 + t, by omega, by omega, rfl⟩
    · exact ⟨s + (n - 6), by omega, by omega, rfl⟩
  ext d; rw [Set.mem_iUnion₂]; dsimp only [exampleDualFn]; constructor
  · rintro ⟨u, hu, hd⟩; dsimp only [exampleDualF6] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h1_eq, Set.mem_singleton_iff] at hd; left; simp [hd]
    · rw [h5_eq, Set.mem_singleton_iff] at hd; left; simp [hd]
    · exact Or.inr (hfwd 5 (by omega) (by omega) (by simpa [hs 5] using hd))
    · exact Or.inr (hfwd 4 (by omega) (by omega) (by simpa [hs 4] using hd))
    · exact Or.inr (hfwd 3 (by omega) (by omega) (by simpa [hs 3] using hd))
    · exact Or.inr (hfwd 2 (by omega) (by omega) (by simpa [hs 2] using hd))
    · exact Or.inr (hfwd 1 (by omega) (by omega) (by simpa [hs 1] using hd))
  · rintro ((rfl | rfl) | ⟨i, hi1, hin, rfl⟩)
    · exact ⟨![1, 1, 1, 1, 1, 1], by simp [exampleDualF6], by rw [h1_eq]; exact rfl⟩
    · exact ⟨![5, 6, 6, 6, 6, 7], by simp [exampleDualF6], by rw [h5_eq]; exact rfl⟩
    · by_cases hi12 : i ≤ 2
      · refine ⟨stepVec 6 i 3 4, ?_,
          by simpa [hi12] using hstep_mem i 0 hi1 (by omega) (by omega)⟩
        rw [hs i hi1 (by omega)]; interval_cases i <;> simp [exampleDualF6]
      · by_cases hi_mid : i ≤ n - 3
        · exact ⟨stepVec 6 3 3 4, by simp [hs 3, exampleDualF6],
            by simpa [show 3 + (i - 3) = i by omega] using
              hstep_mem 3 (i - 3) (by omega) (by omega) (by omega)⟩
        · refine ⟨stepVec 6 (i - (n - 6)) 3 4, ?_,
            by simpa [show ¬ i - (n - 6) ≤ 2 by omega, show ¬ i - (n - 6) = 3 by omega,
              show i - (n - 6) + (n - 6) = i by omega] using
                hstep_mem (i - (n - 6)) 0 (by omega) (by omega) (by omega)⟩
          rw [hs (i - (n - 6)) (by omega) (by omega)]
          rcases (show i - (n - 6) = 4 ∨ i - (n - 6) = 5 by omega) with h | h <;>
            simp [h, exampleDualF6]

/-- For `n ≥ 7`, `localDualCone n (symConeChainFrom 3 exampleGen3 n)` is equivariantly generated
by `exampleDualFn n`. -/
theorem example_dualCone_gen {n : ℕ} (hn : 7 ≤ n) :
    localDualCone n (symConeChainFrom 3 exampleGen3 n) =
      PointedCone.hull ℝ (localSymOrbit (exampleDualFn n)) := by
  simpa [iUnion_F_insertSet_exampleDualF6_eq hn] using local_minkowski_weyl_of_stabilizes_at
    (isSymConeChain_symConeChainFrom exampleGen3)
    (stabilizesAt_symConeChainFrom (by omega : 1 ≤ 3) exampleGen3)
    exampleDualF6_subset_orderedSet hull_exampleDualF6_eq (by omega : 2 * 3 < n)

/-- Averaging the `Sym(n)`-orbit of `w` with positive coordinate sum gives `1^{(n)}` (`n ≥ 1`). -/
lemma const_ones_mem_hull_localSymOrbit {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ}
    (hw : 0 < localCoordSum n w) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ PointedCone.hull ℝ (localSymOrbit {w}) := by
  let S : Fin n → ℝ := ∑ σ : Equiv.Perm (Fin n), localSymAct n σ w
  have hS_mem : S ∈ PointedCone.hull ℝ (localSymOrbit {w}) := Submodule.sum_mem _ fun σ _ ↦
    PointedCone.subset_hull (mem_localSymOrbit_iff.mpr ⟨σ, w, Set.mem_singleton _, rfl⟩)
  have hS_inv (π : Equiv.Perm (Fin n)) : localSymAct n π S = S := by
    dsimp only [S]; rw [map_sum, Finset.sum_congr rfl fun σ _ ↦ (localSymAct_mul π σ w).symm]
    exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ ↦ rfl
  have hS_const (j : Fin n) : S j = S ⟨0, hn⟩ := by
    have h1 := congr_fun (hS_inv (Equiv.swap ⟨0, hn⟩ j)) j
    rw [localSymAct_apply, Equiv.symm_swap, Equiv.swap_apply_right] at h1; exact h1.symm
  have hsum_pos : 0 < localCoordSum n S := by
    dsimp only [S]; rw [map_sum]
    simpa [localCoordSum_localSymAct, Finset.sum_const, nsmul_eq_mul] using
      mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := Equiv.Perm (Fin n)))) hw
  have hS_val_pos : 0 < S ⟨0, hn⟩ := by
    rw [localCoordSum_apply, Finset.sum_congr rfl fun j _ ↦ hS_const j, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos (Nat.cast_nonneg n)
  rw [show (fun _ : Fin n ↦ (1 : ℝ)) = (S ⟨0, hn⟩)⁻¹ • S by
    ext j; simp [hS_const j, inv_mul_cancel₀ hS_val_pos.ne']]
  exact PointedCone.smul_mem _ (inv_pos.mpr hS_val_pos).le hS_mem

/-- For `n ≥ 7`, `1^{(n)}` is redundant, so `exampleDualFnPrime n` equivariantly generates
`localDualCone n (symConeChainFrom 3 exampleGen3 n)`. -/
theorem example_dualCone_gen_reduced {n : ℕ} (hn : 7 ≤ n) :
    localDualCone n (symConeChainFrom 3 exampleGen3 n) =
      PointedCone.hull ℝ (localSymOrbit (exampleDualFnPrime n)) := by
  rw [example_dualCone_gen hn]; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; intro x hx; rcases mem_localSymOrbit_iff.mp hx with ⟨σ, u, hu, rfl⟩
    refine (isLocalSymInvariant_hull_localSymOrbit (exampleDualFnPrime n)).localSymAct_mem σ ?_
    dsimp only [exampleDualFn] at hu; rcases hu with (rfl | rfl) | hu
    · let w : Fin n → ℝ := stepVec n 1 3 4
      have hw_mem : w ∈ exampleDualFnPrime n := Set.mem_union_right _ ⟨1, le_rfl, by omega, rfl⟩
      have hw_sum : 0 < localCoordSum n w := by
        rw [localCoordSum_apply]
        refine Finset.sum_pos (fun _ _ ↦ by dsimp [w]; rw [stepVec_apply]; split_ifs <;> norm_num)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine Submodule.span_mono (fun z hz ↦ ?_)
        (const_ones_mem_hull_localSymOrbit (by omega : 1 ≤ n) hw_sum)
      rcases mem_localSymOrbit_iff.mp hz with ⟨π, _, h1, rfl⟩
      rw [Set.mem_singleton_iff] at h1; subst h1
      exact mem_localSymOrbit_iff.mpr ⟨π, w, hw_mem, rfl⟩
    · exact PointedCone.subset_hull (subset_localSymOrbit _ (by simp [exampleDualFnPrime]))
    · exact PointedCone.subset_hull (subset_localSymOrbit _ (Set.mem_union_right _ hu))
  · refine Submodule.span_mono fun x hx ↦ ?_
    rcases mem_localSymOrbit_iff.mp hx with ⟨σ, u, hu, rfl⟩
    refine mem_localSymOrbit_iff.mpr ⟨σ, u, ?_, rfl⟩
    dsimp only [exampleDualFnPrime] at hu; dsimp only [exampleDualFn]
    rcases hu with rfl | hu; · left; simp
    · right; exact hu

lemma box34_mem_example_globalDualCone {w : ℕ → ℝ} (hw : ∀ k : ℕ, 3 ≤ w k ∧ w k ≤ 4) :
    w ∈ globalDualCone (PointedCone.hull ℝ (symOrbit (embedFinLinear 3 '' exampleGen3))) := by
  rw [mem_globalDualCone_iff]; intro x hx; induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases mem_symOrbit_iff.mp hy with ⟨σ, _, ⟨g, hg, rfl⟩, rfl⟩
    have hsum : symAct σ (embedFinLinear 3 g) =
        ∑ i : Fin 3, g i • Finsupp.single ((σ : Equiv.Perm ℕ) i) (1 : ℝ) := by
      rw [embedFinLinear_def, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Finsupp.single (i : ℕ) (g i) = g i • Finsupp.single (i : ℕ) (1 : ℝ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, symAct_single]
    have hterm (i : Fin 3) :
        globalPairing (g i • Finsupp.single ((σ : Equiv.Perm ℕ) i) (1 : ℝ)) w =
          g i * w ((σ : Equiv.Perm ℕ) i) := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, globalPairing_apply,
        Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
        one_mul]
    rw [hsum, map_sum, LinearMap.sum_apply, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
    have h0 := hw ((σ : Equiv.Perm ℕ) 0); have h1 := hw ((σ : Equiv.Perm ℕ) 1)
    have h2 := hw ((σ : Equiv.Perm ℕ) 2)
    rcases mem_exampleGen3_iff.mp hg with rfl | rfl <;> (simp; linarith)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact add_nonneg ih₁ ih₂
  | smul c _ _ ih =>
    change 0 ≤ globalPairing ((c : ℝ) • _) w
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 ih

/-- Concluding Section 3 example: `(1, 1, ...)`, `(5, 6^{(4)}, 7, 6, ...)`, and
`(3^{(i)}, 4^{(6-i)}, v)` (`1 ≤ i ≤ 5`, `v ∈ OO([3, 4]^ℕ)`) lie in `globalDualCone C`. -/
theorem example_globalDualCone_elements :
    let C := PointedCone.hull ℝ (symOrbit (embedFinLinear 3 '' exampleGen3))
    (fun _ : ℕ ↦ (1 : ℝ)) ∈ globalDualCone C ∧
      concatVec ![5, 6, 6, 6, 6, 7] (fun _ ↦ 6) ∈ globalDualCone C ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ 5 → ∀ (v : ℕ → ℝ), Monotone v → (∀ k : ℕ, 3 ≤ v k ∧ v k ≤ 4) →
        concatVec (stepVec 6 i 3 4) v ∈ globalDualCone C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun _ : ℕ ↦ (1 : ℝ)) = concatVec ![1, 1, 1, 1, 1, 1] (fun _ ↦ 1) by
      ext k; by_cases hk : k < 6
      · rw [concatVec_apply_lt _ _ hk]; interval_cases k <;> simp
      · rw [concatVec_apply_ge _ _ (not_lt.mp hk)]]
    exact globalDualCone_concat_mem (by omega : 1 ≤ 3) exampleGen3
      (hull_exampleDualF6_eq ▸ PointedCone.subset_hull (by simp [exampleDualF6]))
      monotone_const (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  · exact globalDualCone_concat_mem (by omega : 1 ≤ 3) exampleGen3
      (hull_exampleDualF6_eq ▸ PointedCone.subset_hull (by simp [exampleDualF6]))
      monotone_const (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  · intro i _ _ v _ hv_bounds; refine box34_mem_example_globalDualCone fun k ↦ ?_
    by_cases hk : k < 6
    · rw [concatVec_apply_lt _ _ hk, stepVec_apply]; split_ifs <;> norm_num
    · rw [concatVec_apply_ge _ _ (not_lt.mp hk)]; exact hv_bounds (k - 6)

end ExamplesAndGlobalDual

end Papers.arxiv_2505_11786
